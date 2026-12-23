/-
The continuation map over the integers of a based diagram, on a closed set of generators.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.Continuation.GenericExists
import Canon.Lemmas.FloerApplications.Based.CONT.ContinuationPoints
import Canon.Lemmas.FloerApplications.Based.CONT.PositiveOrder
import Canon.Lemmas.FloerApplications.Signs.Counts.UnitTriangular
import Canon.Lemmas.FloerApplications.Signs.Triangular.Matching
import Canon.Lemmas.FloerApplications.Sutured.EndomorphismHomology
import Canon.Lemmas.FurtherNotions.SuturedPaths.Balance

/-!
# Weighted signed complexes of a based diagram

On an admissible based diagram weigh the sign of each orbit of index one that avoids the
basepoints by a sign attached to its class, the weights being multiplicative on a set of classes
that holds those of all orbits and solutions.  Let `S` be a set of generators such that no class
of that set leads into it or out of it.  The signed solutions of index zero of a regular family,
weighted alike, give a chain map between the weighted complexes on `S` of its two ends.  Its
diagonal consists of units and the other entries lower a weight of the generators, so it is an
isomorphism: any two paths regular for the hat complex give the same homology over the integers
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
p.52).

## Main results

* `FurtherNotions.SuturedPaths.RegularJoining.nonempty_cyclesModBoundaries_equiv`: along a regular
  family.
* `FurtherNotions.SuturedPaths.nonempty_cyclesModBoundaries_equiv_of_isHatRegular`: any two regular
  paths.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Continuation
open FarFloer FarFloer.Based FarFloer.Signs

noncomputable section

namespace FurtherNotions.SuturedPaths

/-- Two families of products of sums agree in total when they agree over each value of a map. -/
theorem sum_finsum_mul_finsum_eq {ι C : Type*} [Fintype ι] {A B A' B' : ι → Type*}
    [∀ i, Finite (A i)] [∀ i, Finite (B i)] [∀ i, Finite (A' i)] [∀ i, Finite (B' i)]
    (f : ∀ i, A i → ℤ) (g : ∀ i, B i → ℤ) (f' : ∀ i, A' i → ℤ) (g' : ∀ i, B' i → ℤ)
    (j : ∀ i, A i → B i → C) (j' : ∀ i, A' i → B' i → C)
    (h : ∀ c, ∑ᶠ t : {t : Σ i, A i × B i // j t.1 t.2.1 t.2.2 = c},
        f t.1.1 t.1.2.1 * g t.1.1 t.1.2.2 =
      ∑ᶠ t : {t : Σ i, A' i × B' i // j' t.1 t.2.1 t.2.2 = c},
        f' t.1.1 t.1.2.1 * g' t.1.1 t.1.2.2) :
    ∑ i, (∑ᶠ a, f i a) * ∑ᶠ b, g i b = ∑ i, (∑ᶠ a, f' i a) * ∑ᶠ b, g' i b := by
  classical
  have := fun i => Fintype.ofFinite (A i)
  have := fun i => Fintype.ofFinite (B i)
  have := fun i => Fintype.ofFinite (A' i)
  have := fun i => Fintype.ofFinite (B' i)
  let S : Finset C := (Finset.univ.image fun t : Σ i, A i × B i => j t.1 t.2.1 t.2.2) ∪
    Finset.univ.image fun t : Σ i, A' i × B' i => j' t.1 t.2.1 t.2.2
  simp only [finsum_eq_sum_of_fintype, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  rw [← Fintype.sum_sigma' fun (i : ι) (t : A i × B i) => f i t.1 * g i t.2,
    ← Fintype.sum_sigma' fun (i : ι) (t : A' i × B' i) => f' i t.1 * g' i t.2,
    ← Finset.sum_fiberwise_of_maps_to (t := S)
      (g := fun t : Σ i, A i × B i => j t.1 t.2.1 t.2.2)
      fun t ht => Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht),
    ← Finset.sum_fiberwise_of_maps_to (t := S)
      (g := fun t : Σ i, A' i × B' i => j' t.1 t.2.1 t.2.2)
      fun t ht => Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_subtype (p := fun t : Σ i, A i × B i => j t.1 t.2.1 t.2.2 = c) _ (by simp),
    Finset.sum_subtype (p := fun t : Σ i, A' i × B' i => j' t.1 t.2.1 t.2.2 = c) _ (by simp),
    ← finsum_eq_sum_of_fintype, ← finsum_eq_sum_of_fintype]
  exact h c

/-- A sum over a set outside which the terms vanish. -/
theorem sum_subtype_eq {ι : Type*} [Fintype ι] (S : Set ι) [Fintype S] (f : ι → ℤ)
    (h : ∀ i ∉ S, f i = 0) : ∑ i : S, f i = ∑ i, f i :=
  (Finset.sum_subtype S.toFinset (fun _ => mem_toFinset) f).symm.trans
    (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => h i fun hS => hi (mem_toFinset.2 hS))

variable {D : BasedDiagram}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}

/-- The classes of Whitney discs between two generators. -/
private abbrev Cls (x y : D.Generator) : Type :=
  WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    (x : SymmetricProductSpace D.Surface D.d) (y : SymmetricProductSpace D.Surface D.d)

/-- The weighted signed count of the orbits of index one that avoid the basepoints. -/
abbrev orbitCount (o : CoherentOrientation 𝒥 (Based.TR.lowerTorus D) (Based.TR.upperTorus D))
    (r : ∀ x y : D.Generator, WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) (y : SymmetricProductSpace D.Surface D.d) → ℤˣ)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (x y : D.Generator) : ℤ :=
  ∑ᶠ t : HatOrbit J x y, (r x y t.1.1 : ℤ) * o.diskSign (x := x) (y := y) J t.1.1 t.2.1

/-- The differential of the weighted signed complex on a set of generators. -/
abbrev weightedDifferential
    (o : CoherentOrientation 𝒥 (Based.TR.lowerTorus D) (Based.TR.upperTorus D))
    (r : ∀ x y : D.Generator, WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) (y : SymmetricProductSpace D.Surface D.d) → ℤˣ)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (S : Set D.Generator) : (↥S →₀ ℤ) →ₗ[ℤ] (↥S →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x : ↥S =>
    ∑ᶠ y : ↥S, Finsupp.single y (orbitCount o r J x y)

variable {A : Based.AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- A joining family is constant outside `[-1, 1]`. -/
theorem apply_eq_clamp (h : IsPathJoining K J₀ J₁ 1) (s t : ℝ) :
    K t s = K (max (-1) (min 1 t)) s := by
  rcases le_total t (-1) with h1 | h1
  · rw [min_eq_right (by linarith), max_eq_left h1, h.eq_bot t h1, h.eq_bot (-1) le_rfl]
  rcases le_total t 1 with h2 | h2
  · rw [min_eq_right h2, max_eq_right h1]
  · rw [min_eq_left h2, max_eq_right (by norm_num), h.eq_top t h2, h.eq_top 1 le_rfl]

namespace RegularJoining

variable (H : RegularJoining A p J₀ J₁ K) (h𝒥 : ∀ J, A.IsPath J → J ∈ 𝒥)
  (o : CoherentOrientation 𝒥 (Based.TR.lowerTorus D) (Based.TR.upperTorus D))
  (r : ∀ x y : D.Generator, Cls x y → ℤˣ) {P : ∀ x y : D.Generator, Cls x y → Prop}
  (hmul : ∀ (x y z : D.Generator) (φ : Cls x y) (ψ : Cls y z), P x y φ → P y z ψ →
    r x z (juxtapose φ ψ) = r x y φ * r y z ψ)
  (hP₀ : ∀ (x y : D.Generator) (t : HatOrbit J₀ x y), P x y t.1.1)
  (hP₁ : ∀ (x y : D.Generator) (t : HatOrbit J₁ x y), P x y t.1.1)
  (hPK : ∀ (x y : D.Generator) (t : HatMember K x y), P x y t.1.1)
  {S : Set D.Generator} (hS : ∀ (x y : D.Generator) (φ : Cls x y), P x y φ → (x ∈ S ↔ y ∈ S))
include H

/-- A solution of index zero leaves its generator only downwards in a weight of the
generators. -/
theorem exists_weight_lt : ∃ w : D.Generator → Set D.Generator,
    ∀ (x y : D.Generator), Nonempty (HatMember K x y) → x ≠ y → w y < w x := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨w, hw⟩ := BasedDiagram.exists_weight_lt_of_nonneg_domain H.admissible
    fun x φ f hφ hf => ⟨f, by
      simpa using D.isPeriodicDomain_sub_const hf (c := 0) fun m =>
        ((hf _ (D.w_notMem m) 0).1 ((hφ m 0).2 rfl)).symm, fun p _ => rfl⟩
  refine ⟨w, fun x y ⟨⟨⟨φ, hφ⟩, u, hu⟩⟩ hne => ?_⟩
  obtain ⟨f, hf, hf0⟩ :=
    exists_nonneg_isDomain_continuation A.toNearlySymmetricData H.isPath hu
  refine hw x y φ f hφ.1 hf hf0 ?_
  by_contra h
  simp only [not_exists, not_and, not_not] at h
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨hsm, hex⟩ := Based.Continuation.isSmoothUpToBoundary_and_hasExponentialEnds
    (x := x) (y := y) A H.joins H.isPath hu
  exact hne (Subtype.ext (eq_const_of_continuation A.toNearlySymmetricData G H.isPath
    (apply_eq_clamp H.joins) hu (EN.energy_ball_ne_top hsm hex) hf h).2.symm)

/-- One solution of index zero leads from a generator to itself. -/
theorem natCard_hatMember_self (x : D.Generator) : Nat.card (HatMember K x x) = 1 :=
  natCard_continuation_self A.toNearlySymmetricData H.admissible H.joins.isAlmostComplexFamily
    H.isPath (apply_eq_clamp H.joins) (fun G a b φ u hu => by
      obtain ⟨ha, hb⟩ := ends_mem_tori hu.2.choose
      obtain ⟨hsm, hex⟩ := Based.Continuation.isSmoothUpToBoundary_and_hasExponentialEnds
        (x := ⟨a, ha⟩) (y := ⟨b, hb⟩) A H.joins H.isPath hu
      exact EN.energy_ball_ne_top hsm hex) x

include h𝒥 hmul hP₀ hP₁ hPK hS in
/-- **A regular family gives one homology at its two ends**, on every closed set of generators. -/
theorem nonempty_cyclesModBoundaries_equiv :
    Nonempty (FarFloer.CyclesModBoundaries (weightedDifferential o r J₀ S) ≃ₗ[ℤ]
      FarFloer.CyclesModBoundaries (weightedDifferential o r J₁ S)) := by
  classical
  have : Finite D.Generator := D.finite_generator
  have := Fintype.ofFinite D.Generator
  have := Fintype.ofFinite ↥S
  have := H.finite_hatOrbit_left
  have := H.finite_hatOrbit_right
  have := H.finite_hatMember
  let k : D.Generator → D.Generator → ℤ := fun x y => ∑ᶠ t : HatMember K x y,
    (r x y t.1.1 : ℤ) * memberSign (a := x) (b := y) o K t.1.1 t.2.1
  let F : (↥S →₀ ℤ) →ₗ[ℤ] (↥S →₀ ℤ) :=
    Finsupp.linearCombination ℤ fun x => ∑ᶠ y : ↥S, Finsupp.single y (k x y)
  have hF : ∀ x y, F (Finsupp.single x 1) y = k x y := fun x y => by
    simp [F, FarFloer.finsum_single_apply]
  -- the signed weighted pairs balance
  have htot : ∀ x v, ∑ y, orbitCount o r J₀ x y * k y v = ∑ y, k x y * orbitCount o r J₁ y v := by
    intro x v
    refine sum_finsum_mul_finsum_eq (C := Cls x v) _ _ _ _
      (fun y (s : HatOrbit J₀ x y) (t : HatMember K y v) => juxtapose s.1.1 t.1.1)
      (fun y (s : HatMember K x y) (t : HatOrbit J₁ y v) => juxtapose s.1.1 t.1.1) fun χ => ?_
    calc _ = (r x v χ : ℤ) * _ := ?_
      _ = (r x v χ : ℤ) * _ := congrArg _ (H.finsum_pairs_eq h𝒥 o x v χ)
      _ = _ := ?_
    · rw [mul_finsum]
      refine finsum_congr fun ⟨⟨y, s, t⟩, hst⟩ => ?_
      have e : r x v χ = r x y s.1.1 * r y v t.1.1 :=
        (congrArg (r x v) hst).symm.trans (hmul _ _ _ _ _ (hP₀ x y s) (hPK y v t))
      rw [e, Units.val_mul]
      ring
    · rw [mul_finsum]
      refine finsum_congr fun ⟨⟨y, s, t⟩, hst⟩ => ?_
      have e : r x v χ = r x y s.1.1 * r y v t.1.1 :=
        (congrArg (r x v) hst).symm.trans (hmul _ _ _ _ _ (hPK x y s) (hP₁ y v t))
      rw [e, Units.val_mul]
      ring
  have hbal : ∀ x v : ↥S, ∑ y : ↥S, orbitCount o r J₀ x y * k y v =
      ∑ y : ↥S, k x y * orbitCount o r J₁ y v := by
    intro x v
    have h₀ : ∀ y ∉ S, orbitCount o r J₀ x y * k y v = 0 := fun y hy => by
      have : IsEmpty (HatOrbit J₀ x.1 y) := ⟨fun t => hy ((hS _ _ _ (hP₀ _ _ t)).1 x.2)⟩
      rw [orbitCount, finsum_of_isEmpty, zero_mul]
    have h₁ : ∀ y ∉ S, k x y * orbitCount o r J₁ y v = 0 := fun y hy => by
      have : IsEmpty (HatMember K x.1 y) := ⟨fun t => hy ((hS _ _ _ (hPK _ _ t)).1 x.2)⟩
      rw [show k x y = 0 from finsum_of_isEmpty _, zero_mul]
    rw [sum_subtype_eq S (fun y => orbitCount o r J₀ x y * k y v) h₀,
      sum_subtype_eq S (fun y => k x y * orbitCount o r J₁ y v) h₁]
    exact htot x v
  have hcomm : F ∘ₗ weightedDifferential o r J₀ S = weightedDifferential o r J₁ S ∘ₗ F := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun v => ?_)
    have expand : ∀ (n m : ↥S → ↥S → ℤ),
        (Finsupp.linearCombination ℤ fun a => ∑ᶠ b, Finsupp.single b (m a b))
          ((Finsupp.linearCombination ℤ fun a => ∑ᶠ b, Finsupp.single b (n a b))
            (Finsupp.single x 1)) v = ∑ y, n x y * m y v := fun n m => by
      rw [Finsupp.linearCombination_single, one_smul, finsum_eq_sum_of_fintype, map_sum,
        Finsupp.finsetSum_apply]
      exact Finset.sum_congr rfl fun y _ => by
        rw [Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul,
          FarFloer.finsum_single_apply]
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    rw [expand, expand]
    exact hbal x v
  obtain ⟨w, hw⟩ := H.exists_weight_lt
  have hbij : Function.Bijective F := by
    refine bijective_of_isUnit_acyclic (Equiv.refl _) F (fun x => ?_) fun x hx => ?_
    · obtain ⟨hsub, ⟨t⟩⟩ := Nat.card_eq_one_iff_unique.1 (H.natCard_hatMember_self x)
      have : Unique (HatMember K x.1 x.1) := ⟨⟨t⟩, fun a => Subsingleton.elim a t⟩
      rw [Equiv.refl_apply, hF]
      simp only [k]
      rw [finsum_unique]
      exact (r x x _).isUnit.mul (Int.isUnit_iff.2 (H.memberSign_eq_one_or h𝒥 o _))
    · have hlt : ∀ a b : ↥S, a ≠ b ∧ F (Finsupp.single a 1) (Equiv.refl _ b) ≠ 0 →
          w b < w a := fun a b h => hw a b (by
          by_contra hne
          rw [not_nonempty_iff] at hne
          exact h.2 (by rw [Equiv.refl_apply, hF]; exact finsum_of_isEmpty _))
          fun he => h.1 (Subtype.ext he)
      have key : ∀ a b, Relation.TransGen
          (fun a b => a ≠ b ∧ F (Finsupp.single a 1) (Equiv.refl _ b) ≠ 0) a b →
            w (b : D.Generator) < w (a : D.Generator) := by
        intro a b hab
        induction hab with
        | single h => exact hlt _ _ h
        | tail _ h ih => exact (hlt _ _ h).trans ih
      exact lt_irrefl _ (key x x hx)
  refine nonempty_linearEquiv_of_bijective_homology hcomm (fun a _ ⟨b, hb⟩ => ?_) fun b hb => ?_
  · obtain ⟨c, rfl⟩ := hbij.2 b
    exact ⟨c, hbij.1 ((LinearMap.congr_fun hcomm c).trans hb)⟩
  · obtain ⟨a, rfl⟩ := hbij.2 b
    refine ⟨a, hbij.1 ?_, by rw [sub_self]; exact zero_mem _⟩
    rw [map_zero]
    exact (LinearMap.congr_fun hcomm a).trans hb

end RegularJoining

/-- **Any two paths of the data regular for the hat complex give one homology**, for weights
multiplicative on a set of classes that holds those of all orbits and solutions of paths of the
data, on every set of generators closed under these classes. -/
theorem nonempty_cyclesModBoundaries_equiv_of_isHatRegular (hD : D.IsAdmissible) (hp : 2 < p)
    (hp' : p ≠ ⊤) (h𝒥 : ∀ J, A.IsPath J → J ∈ 𝒥)
    (o : CoherentOrientation 𝒥 (Based.TR.lowerTorus D) (Based.TR.upperTorus D))
    (r : ∀ x y : D.Generator, Cls x y → ℤˣ) {P : ∀ x y : D.Generator, Cls x y → Prop}
    (hmul : ∀ (x y z : D.Generator) (φ : Cls x y) (ψ : Cls y z), P x y φ → P y z ψ →
      r x z (juxtapose φ ψ) = r x y φ * r y z ψ)
    (hP : ∀ J, A.IsPath J → ∀ (x y : D.Generator) (t : HatOrbit J x y), P x y t.1.1)
    (hPK : ∀ L, (∀ t, A.IsPath (L t)) → ∀ (x y : D.Generator) (t : HatMember L x y), P x y t.1.1)
    {S : Set D.Generator} (hS : ∀ (x y : D.Generator) (φ : Cls x y), P x y φ → (x ∈ S ↔ y ∈ S))
    (hJ₀ : A.IsPath J₀) (hJ₁ : A.IsPath J₁) (hr₀ : D.IsHatRegular p J₀)
    (hr₁ : D.IsHatRegular p J₁) :
    Nonempty (FarFloer.CyclesModBoundaries (weightedDifferential o r J₀ S) ≃ₗ[ℤ]
      FarFloer.CyclesModBoundaries (weightedDifferential o r J₁ S)) := by
  obtain ⟨K, h, hK, hreg⟩ := Based.Continuation.exists_genericFamily A hp hp' hJ₀ hJ₁
  have H : RegularJoining A p J₀ J₁ K :=
    ⟨hD, hp, hp', h, hK, hr₀, hr₁, fun x y φ _ u hu => hreg x y φ u hu⟩
  exact H.nonempty_cyclesModBoundaries_equiv h𝒥 o r hmul (hP J₀ hJ₀) (hP J₁ hJ₁) (hPK K hK) hS

end FurtherNotions.SuturedPaths
