import Canon.Lemmas.LanglandsTheory.CartanPosition.Torsor
import Canon.Lemmas.LanglandsTheory.LoopFamilies.FibreFamilies
import Canon.Lemmas.LanglandsTheory.LoopFamilies.Sections

/-!
# The loops of a torsor on a family of discs

A torsor on the discs over an algebra with a point off the centres has a loop at each point of the
algebra: from that point to a point on the disc, one class in the affine Grassmannian.  A family
whose loops lie in a fibre of convolution, each loop met finitely often, has at most half the
dimension of that of a pair of orbits, whether or not the torsor has a point on the whole family.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Proposition 5.1.4.

## Main definitions

* `LanglandsTheory.LoopFamilies.IsLoopAt`: the loops at a point.

## Main results

* `LanglandsTheory.LoopFamilies.IsLoopAt.loopQuotientPoint_eq`: they have one class.
* `LanglandsTheory.LoopFamilies.exists_ringKrullDim_le_of_loops`,
  `LanglandsTheory.LoopFamilies.exists_ringKrullDim_le_of_exists_loop`: semismallness on such families.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
open LanglandsStatement (testScheme testHom hopfGroup)
open LanglandsStatement.PuncturedDiscData (testHom_comp)
open scoped MonObj PowerSeries LaurentSeries

namespace LanglandsTheory.LoopFamilies

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {B R : CommAlgCat.{u} k}

/-- An algebra has at most the dimension of its quotients by primes. -/
theorem ringKrullDim_le_of_forall_quotient {A : Type*} [CommRing A] {d : WithBot ℕ∞}
    (h : ∀ p : Ideal A, p.IsPrime → ringKrullDim (A ⧸ p) ≤ d) : ringKrullDim A ≤ d := by
  refine iSup_le fun l => ?_
  let p := l.head
  let l' : LTSeries (PrimeSpectrum.zeroLocus (p.asIdeal : Set A)) :=
    { length := l.length
      toFun := fun i => ⟨l i, l.head_le i⟩
      step := l.step }
  exact (Order.LTSeries.length_le_krullDim l').trans
    ((ringKrullDim_quotient p.asIdeal).symm.trans_le (h _ p.isPrime))

/-- The punctured discs in the discs. -/
abbrev punctureMap (A : CommAlgCat.{u} k) :
    testScheme (CommAlgCat.of k (A : Type u)⸨X⸩) ⟶ testScheme (CommAlgCat.of k (A : Type u)⟦X⟧) :=
  testHom (CommAlgCat.ofHom (LaurentSeries.ofPowerSeriesAlgHom k A))

/-- The discs of a change of parameters. -/
abbrev discChange {A A' : CommAlgCat.{u} k} (f : A ⟶ A') :
    testScheme (CommAlgCat.of k (A' : Type u)⟦X⟧) ⟶ testScheme (CommAlgCat.of k (A : Type u)⟦X⟧) :=
  testHom (CommAlgCat.ofHom (PowerSeries.mapAlgHom f.hom))

/-- The punctured discs of a change of parameters. -/
abbrev puncturedChange {A A' : CommAlgCat.{u} k} (f : A ⟶ A') :
    testScheme (CommAlgCat.of k (A' : Type u)⸨X⸩) ⟶ testScheme (CommAlgCat.of k (A : Type u)⸨X⸩) :=
  testHom (CommAlgCat.ofHom (LaurentSeries.mapCoeffAlgHom f.hom))

/-- A change of parameters commutes with the puncture. -/
theorem punctureMap_discChange {A A' : CommAlgCat.{u} k} (f : A ⟶ A') :
    punctureMap A' ≫ discChange f = puncturedChange f ≫ punctureMap A := by
  rw [← testHom_comp, ← testHom_comp]
  exact congrArg testHom (CommAlgCat.hom_ext (ofPowerSeriesAlgHom_mapAlgHom k f).symm)

/-- The point of the group on the punctured discs of a loop. -/
abbrev loopMap {A : CommAlgCat.{u} k} (y : LoopGroup k H A) :
    testScheme (CommAlgCat.of k (A : Type u)⸨X⸩) ⟶ hopfGroup k H :=
  (testPointsEquiv (R := CommAlgCat.of k (A : Type u)⸨X⸩) AlgEquiv.refl).symm y

/-- The point of a loop with the parameters changed. -/
theorem puncturedChange_loopMap {A A' : CommAlgCat.{u} k} (f : A ⟶ A') (y : LoopGroup k H A) :
    puncturedChange f ≫ loopMap y = loopMap (pointsMap k H (LaurentSeries.mapCoeffAlgHom f.hom) y) := by
  refine (testPointsEquiv (R := CommAlgCat.of k (A' : Type u)⸨X⸩) AlgEquiv.refl).injective ?_
  rw [MulEquiv.apply_symm_apply, testPointsEquiv_comp (φ := AlgEquiv.refl)
    (ψ := AlgEquiv.refl) (g := LaurentSeries.mapCoeffAlgHom f.hom) (fun _ => rfl),
    MulEquiv.apply_symm_apply]

/-- The point of an arc goes to that of its loop. -/
theorem punctureMap_arc {A : CommAlgCat.{u} k} (c : ArcGroup k H A) :
    punctureMap A ≫
        (testPointsEquiv (R := CommAlgCat.of k (A : Type u)⟦X⟧) AlgEquiv.refl).symm c =
      loopMap (ArcGroup.toLoopGroup k H A c) := by
  refine (testPointsEquiv (R := CommAlgCat.of k (A : Type u)⸨X⸩) AlgEquiv.refl).injective ?_
  rw [MulEquiv.apply_symm_apply, testPointsEquiv_comp (φ := AlgEquiv.refl)
    (ψ := AlgEquiv.refl) (g := LaurentSeries.ofPowerSeriesAlgHom k A) (fun _ => rfl),
    MulEquiv.apply_symm_apply]
  rfl

variable (e : (R : Type u) ≃ₐ[k] (B : Type u)⟦X⟧) (Q : SchemeTorsor (hopfGroup k H) (testScheme R))
  (F : testScheme (CommAlgCat.of k (B : Type u)⸨X⸩) ⟶ Q.tot)

/-- The loops from the point `F` off the centres to points of the torsor on the discs at the
parameters `f`. -/
def IsLoopAt {A : CommAlgCat.{u} k} (f : B ⟶ A) (y : LoopGroup k H A) : Prop :=
  ∃ q : testScheme (CommAlgCat.of k (A : Type u)⟦X⟧) ⟶ Q.tot,
    q ≫ Q.proj = discChange f ≫ testHom (CommAlgCat.ofHom e.toAlgHom) ∧
      lift (puncturedChange f ≫ F) (loopMap y) ≫ Q.act = punctureMap A ≫ q

variable {e Q F}

/-- Loops pass to further parameters. -/
theorem IsLoopAt.map {A A' : CommAlgCat.{u} k} {f : B ⟶ A} {y : LoopGroup k H A}
    (h : IsLoopAt e Q F f y) (g : A ⟶ A') :
    IsLoopAt e Q F (f ≫ g) (pointsMap k H (LaurentSeries.mapCoeffAlgHom g.hom) y) := by
  obtain ⟨q, hq, hy⟩ := h
  have hd : discChange g ≫ discChange f = discChange (f ≫ g) := by
    rw [← testHom_comp]
    exact congrArg testHom (CommAlgCat.hom_ext (AlgHom.ext fun x => PowerSeries.ext fun n => by
      simp [PowerSeries.mapAlgHom_apply]))
  have hp : puncturedChange g ≫ puncturedChange f = puncturedChange (f ≫ g) := by
    rw [← testHom_comp]
    exact congrArg testHom (CommAlgCat.hom_ext (LaurentSeries.mapCoeffAlgHom_comp _ _).symm)
  refine ⟨discChange g ≫ q, ?_, ?_⟩
  · rw [Category.assoc, hq, ← Category.assoc, hd]
  · rw [← Category.assoc (punctureMap A'), punctureMap_discChange, Category.assoc, ← hy,
      ← Category.assoc (puncturedChange g), comp_lift, puncturedChange_loopMap,
      ← Category.assoc, hp]

/-- **A point of the torsor on the discs gives a loop.** -/
theorem exists_isLoopAt
    (hF : F ≫ Q.proj = punctureMap B ≫ testHom (CommAlgCat.ofHom e.toAlgHom))
    {A : CommAlgCat.{u} k} (f : B ⟶ A)
    (q : testScheme (CommAlgCat.of k (A : Type u)⟦X⟧) ⟶ Q.tot)
    (hq : q ≫ Q.proj = discChange f ≫ testHom (CommAlgCat.ofHom e.toAlgHom)) :
    ∃ y, IsLoopAt e Q F f y := by
  obtain ⟨b, hb, -⟩ := existsUnique_lift_act Q (puncturedChange f ≫ F) (punctureMap A ≫ q) (by
    rw [Category.assoc, Category.assoc, hq, hF, ← Category.assoc, ← Category.assoc,
      punctureMap_discChange])
  refine ⟨testPointsEquiv (R := CommAlgCat.of k (A : Type u)⸨X⸩) AlgEquiv.refl b, q, hq, ?_⟩
  rw [loopMap, MulEquiv.symm_apply_apply]
  exact hb

variable [IsAlgClosed k] {z : B ⟶ CommAlgCat.of k k} {y y' : LoopGroup k H k}

/-- **The loops at a rational point have one class.** -/
theorem IsLoopAt.loopQuotientPoint_eq (h : IsLoopAt e Q F z y) (h' : IsLoopAt e Q F z y') :
    loopQuotientPoint k H (CommAlgCat.of k k) y = loopQuotientPoint k H (CommAlgCat.of k k) y' := by
  obtain ⟨q, hq, hy⟩ := h
  obtain ⟨q', hq', hy'⟩ := h'
  obtain ⟨a, ha, -⟩ := existsUnique_lift_act Q q q' (hq.trans hq'.symm)
  obtain ⟨c, rfl⟩ :=
    (testPointsEquiv (R := CommAlgCat.of k k⟦X⟧) (H := H) AlgEquiv.refl).symm.surjective a
  have key : loopMap (A := CommAlgCat.of k k) y' =
      loopMap (A := CommAlgCat.of k k) (y * ArcGroup.toLoopGroup k H k c) :=
    (existsUnique_lift_act Q (puncturedChange z ≫ F)
      (punctureMap (CommAlgCat.of k k) ≫ q') (by
        rw [← hy', Category.assoc (lift _ _), SchemeTorsor.act, Q.act_proj, lift_fst_assoc])).unique
      hy' (by
        rw [loopMap, map_mul, Q.action.act_mul, hy]
        refine Eq.trans ?_ (congrArg (punctureMap (CommAlgCat.of k k) ≫ ·) ha)
        rw [comp_lift_assoc, punctureMap_arc])
  refine loopQuotientPoint_ground_eq_iff.2 ⟨c, ?_⟩
  rw [(testPointsEquiv (R := CommAlgCat.of k k⸨X⸩) (H := H) AlgEquiv.refl).symm.injective key,
    inv_mul_cancel_left]

/-- **A loop of the class of one at a rational point is one there.** -/
theorem IsLoopAt.of_loopQuotientPoint_eq (h : IsLoopAt e Q F z y)
    (hc : loopQuotientPoint k H (CommAlgCat.of k k) y =
      loopQuotientPoint k H (CommAlgCat.of k k) y') :
    IsLoopAt e Q F z y' := by
  obtain ⟨q, hq, hy⟩ := h
  obtain ⟨c, hc⟩ := loopQuotientPoint_ground_eq_iff.1 hc
  obtain rfl : y * ArcGroup.toLoopGroup k H k c = y' := by rw [hc, mul_inv_cancel_left]
  refine ⟨lift q ((testPointsEquiv (R := CommAlgCat.of k k⟦X⟧) AlgEquiv.refl).symm c) ≫ Q.act,
    by rw [Category.assoc, SchemeTorsor.act, Q.act_proj, lift_fst_assoc, hq], ?_⟩
  rw [loopMap, map_mul, Q.action.act_mul, hy, comp_lift_assoc, punctureMap_arc]

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)
  (hG : IsReductive k H) [Algebra.FiniteType k B] [Nontrivial B]

include hG in
/-- **Semismallness on a family of torsors on discs.** If at every rational point the loops lie
in `Gr^a` and take `g₀` back into `Gr^c`, for `g₀` over `Gr^ν`, and each loop is one at finitely
many rational points, then the family has at most half the dimension `⟨2ρ, a + c - ν⟩`. -/
theorem exists_ringKrullDim_le_of_loops {a c ν : Λ →+ ℤ} (ha : P.IsDominant a)
    (hc : P.IsDominant c) (hν : P.IsDominant ν) {g₀ : LoopGroup k H k}
    (hg₀ : loopQuotientPoint k H (CommAlgCat.of k k) g₀ ∈ P.arcOrbit ν)
    (hF : F ≫ Q.proj = punctureMap B ≫ testHom (CommAlgCat.ofHom e.toAlgHom))
    (hloop : ∀ (z : B ⟶ CommAlgCat.of k k) (y : LoopGroup k H k), IsLoopAt e Q F z y →
      loopQuotientPoint k H (CommAlgCat.of k k) y ∈ P.arcOrbit a ∧
        loopQuotientPoint k H (CommAlgCat.of k k) (y⁻¹ * g₀) ∈ P.arcOrbit c)
    (hfin : ∀ y : LoopGroup k H k, {z : B ⟶ CommAlgCat.of k k | IsLoopAt e Q F z y}.Finite) :
    ∃ d : ℕ, 2 * (d : ℤ) ≤ (a + c - ν) P.twoRho ∧ ringKrullDim B ≤ d := by
  have := hG.1
  have key : ∀ p : Ideal B, p.IsPrime →
      ∃ d : ℕ, 2 * (d : ℤ) ≤ (a + c - ν) P.twoRho ∧ ringKrullDim (B ⧸ p) ≤ d := by
    intro p hp
    let B₀ : CommAlgCat.{u} k := CommAlgCat.of k (B ⧸ p)
    let π : B ⟶ B₀ := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k p)
    have : IsDomain B₀ := inferInstanceAs (IsDomain (B ⧸ p))
    have : Algebra.FiniteType k B₀ :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k p) Ideal.Quotient.mk_surjective
    let Q₀ := Q.pullback (discChange π ≫ testHom (CommAlgCat.ofHom e.toAlgHom))
    obtain ⟨B', j, hB', hB'ft, -, hdim, hfib, q, hq⟩ :=
      exists_torsor_point (R := CommAlgCat.of k (B₀ : Type u)⟦X⟧) AlgEquiv.refl Q₀
    have hd : discChange j ≫ discChange π = discChange (π ≫ j) := by
      rw [← testHom_comp]
      exact congrArg testHom (CommAlgCat.hom_ext (AlgHom.ext fun x => PowerSeries.ext fun n => by
        simp [PowerSeries.mapAlgHom_apply]))
    obtain ⟨g, hg⟩ := exists_isLoopAt hF (π ≫ j)
      (q ≫ (SchemeTorsor.MapOver.ofPullback Q _).hom) (by
        rw [Category.assoc, (SchemeTorsor.MapOver.ofPullback Q _).isPullback.w, ← Category.assoc,
          hq, ← hd, Category.assoc]
        rfl)
    have hs := fun z' : B' ⟶ CommAlgCat.of k k => hloop _ _ (hg.map z')
    obtain ⟨d, hd', hle⟩ := exists_ringKrullDim_le_fibre P hG ha hc hν hg₀ g
      (fun z' => (hs z').1) (fun z' x hx => hx ▸ (hs z').2) fun s _ => by
      rcases Set.eq_empty_or_nonempty {z' : B' ⟶ CommAlgCat.of k k |
        loopQuotientPoint k H (CommAlgCat.of k k) ((loopGroupPresheaf k H).map z' g) = s}
        with h0 | ⟨z₁, hz₁⟩
      · exact h0 ▸ Set.finite_empty
      refine ((hfin ((loopGroupPresheaf k H).map z₁ g)).biUnion fun z _ =>
        show {z' : B' ⟶ CommAlgCat.of k k | (π ≫ j) ≫ z' = z}.Finite from ?_).subset
          fun z' hz' => Set.mem_biUnion ((hg.map z').of_loopQuotientPoint_eq
            (hz'.trans hz₁.symm)) rfl
      rcases Set.eq_empty_or_nonempty {z' : B' ⟶ CommAlgCat.of k k | (π ≫ j) ≫ z' = z}
        with h0 | ⟨z₂, hz₂⟩
      · exact h0 ▸ Set.finite_empty
      refine (hfib (j ≫ z₂)).subset fun z' hz' => CommAlgCat.hom_ext (AlgHom.ext fun b => ?_)
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
        ((Eq.trans hz' hz₂.symm : (π ≫ j) ≫ z' = (π ≫ j) ≫ z₂))) b
    exact ⟨d, hd', hdim ▸ hle⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  obtain ⟨d₀, hd₀, -⟩ := key m hm.isPrime
  refine ⟨((a + c - ν) P.twoRho / 2).toNat, by omega,
    ringKrullDim_le_of_forall_quotient fun p hp => ?_⟩
  obtain ⟨d, hd, hle⟩ := key p hp
  exact hle.trans (by exact_mod_cast (by omega : d ≤ ((a + c - ν) P.twoRho / 2).toNat))

include hG in
/-- **Semismallness from one loop at each point.** It suffices that every rational point has one
loop in `Gr^a` that takes `g₀` back into `Gr^c`, and that no loop is one at two points. -/
theorem exists_ringKrullDim_le_of_exists_loop {a c ν : Λ →+ ℤ} (ha : P.IsDominant a)
    (hc : P.IsDominant c) (hν : P.IsDominant ν) {g₀ : LoopGroup k H k}
    (hg₀ : loopQuotientPoint k H (CommAlgCat.of k k) g₀ ∈ P.arcOrbit ν)
    (hF : F ≫ Q.proj = punctureMap B ≫ testHom (CommAlgCat.ofHom e.toAlgHom))
    (hloop : ∀ z : B ⟶ CommAlgCat.of k k, ∃ y : LoopGroup k H k, IsLoopAt e Q F z y ∧
      loopQuotientPoint k H (CommAlgCat.of k k) y ∈ P.arcOrbit a ∧
        loopQuotientPoint k H (CommAlgCat.of k k) (y⁻¹ * g₀) ∈ P.arcOrbit c)
    (hinj : ∀ (z z' : B ⟶ CommAlgCat.of k k) (y : LoopGroup k H k),
      IsLoopAt e Q F z y → IsLoopAt e Q F z' y → z = z') :
    ∃ d : ℕ, 2 * (d : ℤ) ≤ (a + c - ν) P.twoRho ∧ ringKrullDim B ≤ d := by
  refine exists_ringKrullDim_le_of_loops P hG ha hc hν hg₀ hF (fun z y hy => ?_) fun y => ?_
  · obtain ⟨y', hy', hya, hyc⟩ := hloop z
    have h := hy.loopQuotientPoint_eq hy'
    refine ⟨h ▸ hya, ?_⟩
    obtain ⟨b, hb⟩ := loopQuotientPoint_ground_eq_iff.1 h
    rw [show y⁻¹ * g₀ = ArcGroup.toLoopGroup k H k b * (y'⁻¹ * g₀) by rw [hb]; group]
    exact P.arc_mul_mem_arcOrbit c b hyc
  · exact Set.Subsingleton.finite fun z hz z' hz' => hinj z z' y hz hz'

end LanglandsTheory.LoopFamilies

end
