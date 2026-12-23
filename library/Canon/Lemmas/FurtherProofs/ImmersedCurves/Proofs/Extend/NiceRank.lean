/-
The hat homology modulo two of a based diagram that realises the nice model of a handleslide.
-/
import Canon.Lemmas.FloerApplications.Based.HS.NiceRealisation
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.PolygonCounts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Finger.Proofs.Entries
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromJumps
import Canon.Lemmas.FloerAnalysis.HS.NiceModelRank
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.Extend.HatRank

/-!
# The rank of the nice model of a handleslide

At a path that counts as in a nice diagram an entry of the hat differential modulo two is the
number of the empty bigons and squares between the two generators.  So a based diagram with the
picture of the nice model of a handleslide has its differential, and hat homology of dimension at
least `2 ^ d`.  A diagram with at most `2 ^ d` generators and hat homology of the same dimension
therefore has zero differential at generic paths.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Lemma 9.4.

## Main results

* `FloerTheory.BorderedUniqueness.Extend.hatMatrix_eq_card`: the entries at paths that count polygons.
* `FloerTheory.BorderedUniqueness.Extend.holdsForGenericPath_hatMatrix_eq_zero_of_nice`: zero
  differentials.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer FloerAnalysis FloerAnalysis.NiceModel
open FarFloer.Based hiding MultiDiagram
open FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness.Extend

variable {D : BasedDiagram}
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **An entry is a number of polygons** at a path that counts as in a nice diagram: of a list of
domains of index one that names every empty bigon and square of a hat class once. -/
theorem hatMatrix_eq_card (hJ : HasPolygonCounts D J) {x y : D.Generator} {κ : Type*} [Fintype κ]
    (dom : κ → D.Surface → ℤ) (hw : ∀ k m, dom k (D.w m) = 0)
    (hdom : ∀ k, ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (dom k) ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hpoly : ∀ k, IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 (dom k) ∨
      IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 (dom k))
    (hinj : ∀ k k', EqOn (dom k) (dom k') (offCurves (range ∘ D.lower) (range ∘ D.upper)) → k = k')
    (hall : ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) f,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f → IsHatClass D x y φ →
      (IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 1 x.1 y.1 f ∨
        IsPolygonDomain (range ∘ D.lower) (range ∘ D.upper) 2 x.1 y.1 f) →
      ∃ k, EqOn f (dom k) (offCurves (range ∘ D.lower) (range ∘ D.upper))) :
    hatMatrix D J x y = (Fintype.card κ : ZMod 2) := by
  classical
  choose φ hφ hμ using hdom
  have hone := fun k => (hJ x y (φ k) (((hφ k).isWFree_iff D.w_notMem).2 (hw k)) (hμ k)).1 _ (hφ k)
    (hpoly k)
  choose O hO using fun k => ncard_eq_one.1 (hone k)
  choose ψ hψ hψO using fun k => mem_iUnion₂.1 ((hO k).ge (mem_singleton (O k)))
  have hhat : ∀ k, IsHatClass D x y (ψ k) := fun k =>
    isHatClass_of_isDomain (hφ k) (hμ k) (hw k) (hψ k)
  have hψinj : Injective ψ := fun k k' h => hinj k k' ((hψ k).eqOn (h ▸ hψ k'))
  have hmod : ∀ k, (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 (ψ k)).ncard = 1 := fun k =>
    ncard_eq_one.2 ⟨O k, Subset.antisymm (fun o ho => (hO k).le (mem_iUnion₂.2 ⟨_, hψ k, ho⟩))
      (singleton_subset_iff.2 (hψO k))⟩
  refine (Finger.hatMatrix_apply J).trans ?_
  unfold diskCount
  refine (finsum_eq_sum_of_support_subset _ (s := Finset.univ.image ψ) fun χ hχ => ?_).trans ?_
  · obtain ⟨⟨-, hχ⟩, hne⟩ := ite_ne_right_iff.1 hχ
    obtain ⟨o, ho⟩ := nonempty_of_ncard_ne_zero fun h0 => hne (by erw [h0]; exact Nat.cast_zero)
    obtain ⟨f, hf, hp⟩ := by_contra fun h => (eq_empty_iff_forall_notMem.1
      ((hJ x y χ hχ.2 ((hχ.1 1).2 rfl)).2 h)) o ho
    obtain ⟨k, hk⟩ := hall χ f hf hχ hp
    have hχk : IsDomain (range ∘ D.lower) (range ∘ D.upper) χ (dom k) := fun p hp n => by
      rw [← hk hp]; exact hf p hp n
    obtain rfl : o = O k := (hO k).le (mem_iUnion₂.2 ⟨χ, hχk, ho⟩)
    exact Finset.mem_coe.2 (Finset.mem_image.2
      ⟨k, Finset.mem_univ k, eq_of_mem_unparametrizedModuli (hψO k) ho⟩)
  · rw [Finset.sum_image fun k _ k' _ h => hψinj h]
    refine (Finset.sum_congr rfl fun k _ => (if_pos ⟨((hhat k).1 1).2 rfl, hhat k⟩).trans
      ((congrArg Nat.cast (hmod k)).trans Nat.cast_one)).trans ?_
    rw [Finset.sum_const, nsmul_one, Finset.card_univ]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The differential of a realisation** at a path that counts as in a nice diagram. -/
theorem hatMatrix_realisation (R : NiceRealisation D ι) (hJ : HasPolygonCounts D J)
    (x y : Gen × (ι → Bool)) : hatMatrix D J (R.generator x) (R.generator y) =
      if x.2 = y.2 then matrix x.1 y.1 else 0 := by
  classical
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  obtain ⟨hfin, hcard⟩ := natCast_card_isIndexOne x y
  let κ := {c : Coeff × (ι → ℤ × ℤ) // IsIndexOne x y c}
  have : Fintype κ := hfin.fintype
  rw [← hcard, Nat.card_eq_fintype_card]
  have hclass : ∀ c : κ, ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (R.generator x).1 (R.generator y).1,
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (R.table.spread (ofCoeff c.1)) ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 := fun c => by
    obtain ⟨hd, -, ht, hi⟩ := c.2
    obtain ⟨φ, hφ⟩ := FloerAnalysis.exists_isDomain_of_hasCorners D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses R.two_le_d (x := (R.generator x).1) (y := (R.generator y).1)
      (fun p hp q hq => R.table.spread_constant _ p hp q hq)
      ((R.hasCorners_spread_iff (ofCoeff c.1) x y).2
        ⟨by rw [coeff_ofCoeff]; exact hd, by rw [coeff_ofCoeff]; exact fun l => (ht l).1⟩)
      (R.generator x).2 (R.generator y).2
    obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex φ
    have h4 := R.four_mul_index hφ hμ
    rw [coeff_ofCoeff, hi] at h4
    obtain rfl : μ = 1 := by omega
    exact ⟨φ, hφ, hμ⟩
  refine hatMatrix_eq_card hJ (fun c : κ => R.table.spread (ofCoeff c.1)) (fun c => R.spread_w _)
    hclass (fun c => ?_) (fun c c' h => ?_) fun φ f hf hφ hp => ?_
  · obtain ⟨φ, hφ, hμ⟩ := hclass c
    obtain ⟨-, hn, ht, -⟩ := c.2
    refine Cells.isEmptyPolygon_of_index_one R.isNiceDiagram hφ (R.spread_w _) (fun p _ => ?_)
      (D.maslovIndex_eq_measures _ _ hμ hφ) rfl
    have hnn := (Realisation.nonneg_iff (ofCoeff c.1)).2 ⟨by rw [coeff_ofCoeff]; exact hn,
      by rw [coeff_ofCoeff]; exact fun l => (ht l).2⟩
    rw [RegionTable.spread]
    split_ifs
    exacts [hnn _, le_rfl]
  · refine Subtype.ext ?_
    rw [← coeff_ofCoeff c.1, ← coeff_ofCoeff c'.1]
    refine congrArg coeff (funext fun n => ?_)
    obtain ⟨p, hp⟩ := R.table.region_nonempty n
    have := h (RegionTable.mem_offCurves (R.table.region_mem n) hp)
    rwa [R.table.spread_apply _ hp, R.table.spread_apply _ hp] at this
  · let v := fun n => regionValue f (R.table.region n)
    have heq := R.table.eqOn_spread (fun z hz w hw => hf.eq_of_mem_connectedComponentIn
      (fun k => (D.isClosed_circles k).1) (fun k => (D.isClosed_circles k).2) hz hw)
      (forall_mem_range.2 ((hf.isWFree_iff D.w_notMem).1 hφ.2))
    have hfv : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (R.table.spread v) :=
      fun p hp n => by rw [← heq hp]; exact hf p hp n
    obtain ⟨hd, ht⟩ := (R.hasCorners_spread_iff v x y).1
      (hfv.hasCorners D.isCurveFamily_lower D.isCurveFamily_upper D.crosses)
    obtain ⟨hn, hn'⟩ := (Realisation.nonneg_iff v).1 fun n => by
      obtain ⟨p, hp'⟩ := R.table.region_nonempty n
      have hpo := RegionTable.mem_offCurves (R.table.region_mem n) hp'
      rw [← R.table.spread_apply v hp', ← heq hpo]
      rcases hp with h | h <;> rcases h.2.1 p hpo with h' | h' <;> simp [h']
    have h4 := R.four_mul_index hfv ((hφ.1 1).2 rfl)
    refine ⟨⟨coeff v, hd, hn, fun l => ⟨ht l, hn' l⟩, by omega⟩, ?_⟩
    simp only [ofCoeff_coeff]
    exact heq

/-- Cycles that functionals killing the boundaries tell apart are independent in homology. -/
theorem card_le_finrank_differentialHomology {V κ : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] [Fintype κ] [DecidableEq κ] {d : V →ₗ[ZMod 2] V}
    (L : V →ₗ[ZMod 2] (κ → ZMod 2)) (z : κ → V) (hz : ∀ p, d (z p) = 0) (hL : ∀ v, L (d v) = 0)
    (hLz : ∀ p, L (z p) = Pi.single p 1) :
    Fintype.card κ ≤ Module.finrank (ZMod 2) (differentialHomology d) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S := (LinearMap.range d).comap (LinearMap.ker d).subtype
  let Λ : (↥(LinearMap.ker d) ⧸ S) →ₗ[ZMod 2] (κ → ZMod 2) :=
    S.liftQ (L ∘ₗ (LinearMap.ker d).subtype) fun v ⟨u, hu⟩ => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, ← hu, hL]
  have hind : LinearIndependent (ZMod 2) fun p => S.mkQ ⟨z p, hz p⟩ := by
    refine LinearIndependent.of_comp Λ ?_
    rw [show (⇑Λ ∘ fun p => S.mkQ ⟨z p, hz p⟩) = fun p => Pi.single p (1 : ZMod 2) from
      funext hLz]
    exact Pi.linearIndependent_single_one _ _
  exact hind.fintype_card_le_finrank

omit [DecidableEq ι] in
/-- **The nice model has large homology**: the classes of its cycles are independent. -/
theorem two_pow_le_finrank_differentialHomology
    {d : (Gen × (ι → Bool) →₀ ZMod 2) →ₗ[ZMod 2] (Gen × (ι → Bool) →₀ ZMod 2)}
    (hd : ∀ x y, d (Finsupp.single x 1) y = if x.2 = y.2 then matrix x.1 y.1 else 0) :
    2 ^ (Fintype.card ι + 2) ≤ Module.finrank (ZMod 2) (differentialHomology d) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hcyc, hdual, hpair⟩ := cycle_dual_spec
  let z : Fin 4 × (ι → Bool) → (Gen × (ι → Bool) →₀ ZMod 2) := fun p =>
    ∑ e ∈ cycleSupport p.1, Finsupp.single (e, p.2) 1
  let L : (Gen × (ι → Bool) →₀ ZMod 2) →ₗ[ZMod 2] (Fin 4 × (ι → Bool) → ZMod 2) :=
    LinearMap.pi fun p => ∑ e ∈ dualSupport p.1, Finsupp.lapply (e, p.2)
  have hz : ∀ p, d (z p) = 0 := fun p => by
    ext ⟨e, t⟩
    simp only [z, map_sum, Finsupp.finsetSum_apply, hd, Finsupp.coe_zero, Pi.zero_apply]
    by_cases ht : p.2 = t
    · simp only [ht, if_true]
      exact hcyc p.1 e
    · simp [ht]
  have hL : ∀ v, L (d v) = 0 := fun v => funext fun p => by
    simp only [L, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply, Finsupp.lapply_apply,
      Pi.zero_apply]
    exact functional_comp_eq_zero hd (dualSupport p.1) p.2 (hdual p.1) v
  have hLz : ∀ p, L (z p) = Pi.single p 1 := fun p => funext fun q => by
    simp only [L, z, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply, Finsupp.lapply_apply,
      Finsupp.finsetSum_apply, Pi.single_apply]
    obtain ⟨a, s⟩ := p
    obtain ⟨b, t⟩ := q
    by_cases hst : s = t
    · subst hst
      simp only [Finsupp.single_apply, Prod.mk.injEq, and_true]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, eq_comm (a := b)]
      rw [← hpair a b, Finset.sum_boole]
      congr 2
    · simp [Ne.symm hst, Prod.ext_iff]
  refine le_trans (le_of_eq ?_) (card_le_finrank_differentialHomology L z hz hL hLz)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
  ring

/-- A differential whose homology is as large as the complex is zero. -/
theorem eq_zero_of_finrank_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {d : V →ₗ[ZMod 2] V}
    (h : Module.finrank (ZMod 2) V ≤ Module.finrank (ZMod 2) (differentialHomology d)) : d = 0 :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  LinearMap.ker_eq_top.1 (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _)
    (h.trans (Submodule.finrank_quotient_le
      ((LinearMap.range d).comap (LinearMap.ker d).subtype)))))

/-- **Zero differential next to a nice model.**  A diagram with at most `2 ^ (n + 2)` generators
and hat homology of the dimension of a realisation with `n` thin pairs has zero differential
modulo two at generic paths. -/
theorem holdsForGenericPath_hatMatrix_eq_zero_of_nice {N : BasedDiagram} (R : NiceRealisation N ι)
    (hcard : Nat.card D.Generator ≤ 2 ^ (Fintype.card ι + 2)) (h : HasSameHatRank N D)
    (A : AnalyticData D) : A.HoldsForGenericPath fun J => hatMatrix D J = 0 := by
  classical
  have := D.finite_generator
  have := Fintype.ofFinite D.Generator
  obtain ⟨r, hN, hD⟩ := h
  obtain ⟨A₁⟩ := nonempty_analyticData N
  obtain ⟨O, hO, hcounts⟩ := eventually_iff_exists_mem.1
    (eventually_nhdsWithin_iff.1 (eventually_hasPolygonCounts A₁ R.isNiceDiagram))
  obtain ⟨J₁, hJO, hJp, hJr⟩ :=
    A₁.toNearlySymmetricData.exists_generic_near_complexStructure (hN A₁) hO
  let σ : Gen × (ι → Bool) ≃ N.Generator := Equiv.ofBijective _ R.bijective_generator
  let e : (Gen × (ι → Bool) →₀ ZMod 2) ≃ₗ[ZMod 2] (N.Generator →₀ ZMod 2) := Finsupp.domLCongr σ
  have hle : 2 ^ (Fintype.card ι + 2) ≤ r := by
    refine (two_pow_le_finrank_differentialHomology
      (d := e.symm.toLinearMap ∘ₗ N.hatDifferential J₁ ∘ₗ e.toLinearMap) fun x y => ?_).trans
      ((homologyEquivOfEquiv e (LinearMap.ext fun v => ?_)).finrank_eq.trans hJr).le
    · rw [← hatMatrix_realisation R (hcounts _ hJO hJp) x y]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e, Finsupp.domLCongr_symm,
        Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single,
        Finsupp.equivMapDomain_apply, Equiv.symm_symm]
      rfl
    · simp
  refine NearlySymmetricData.HoldsForGenericPath.mono (hD A) fun J hJ => ?_
  have h0 : D.hatDifferential J = 0 := eq_zero_of_finrank_le (by
    rw [Module.finrank_finsupp_self, hJ, ← Nat.card_eq_fintype_card]
    exact hcard.trans hle)
  funext x y
  exact DFunLike.congr_fun (LinearMap.congr_fun h0 (Finsupp.single x 1)) y

end FloerTheory.BorderedUniqueness.Extend

end FurtherProofs.ImmersedCurves
