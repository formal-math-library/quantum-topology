/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Polar
import Canon.Lemmas.FurtherProofs.BasicBundle.DiscPlace
import Canon.Lemmas.FurtherProofs.BasicBundle.GluedByWord
import Canon.Lemmas.FurtherProofs.BasicBundle.WordBaseChange
import Canon.Lemmas.FurtherProofs.BundlePicard.DivisorSum
import Canon.Lemmas.FurtherProofs.BundlePicard.Exponents
import Canon.Lemmas.FurtherProofs.BundlePicard.ManyPoints
import Canon.Lemmas.FurtherProofs.BundlePicard.PlaceExpansions
import Canon.Lemmas.FurtherProofs.LoopAtlas.Generation

/-!
# Characters of the group of an affine curve

A character of the points of a simply connected group over the functions on an affine curve that is
algebraic on the families of products of root elements is trivial.

## Main results

* `HopfAlgebra.CellDatum.eq_one_of_regular`
-/

noncomputable section

open AlgebraicSet CurveField CurveField.Complex HopfAlgebra TensorProduct
open AlgebraicGeometry (ArcGroup)
open ClassicalLanglands.Picard (TwoChartCurve)
open LaurentSeries (degreeGE expand)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 1100] HahnSeries.powerSeriesAlgebra

namespace LaurentSeries

variable {A A₀ R S : Type} [CommRing A] [Algebra ℂ A] [CommRing A₀] [Algebra ℂ A₀] [CommRing R]
  [Algebra ℂ R]

/-- The coefficients of a function with parameters in a basis of the parameters. -/
theorem coeff_eq_zero_of_expand (e : A →ₐ[ℂ] LaurentSeries ℂ) {J : Type*} (b : Module.Basis J ℂ R)
    {c : J →₀ A} {n : ℤ} (h : (expand e R (c.sum fun j a => b j ⊗ₜ a)).coeff n = 0) (j : J) :
    (e (c j)).coeff n = 0 := by
  have h1 (r : R) (a : A) : (expand e R (r ⊗ₜ a)).coeff n = (e a).coeff n • r := by
    rw [expand_tmul, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, mul_comm,
      Algebra.smul_def]
    rfl
  rw [Finsupp.sum, map_sum, HahnSeries.coeff_sum] at h
  simp only [h1] at h
  have h2 := linearIndependent_iff.1 b.linearIndependent
    (c.mapRange (fun a => (e a).coeff n) (by rw [map_zero, HahnSeries.coeff_zero])) (by
      rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index fun j => zero_smul ℂ (b j)]
      exact h)
  simpa using DFunLike.congr_fun h2 j

/-- If the functions without pole at some points come from an algebra, then so do those with
parameters. -/
theorem mem_range_map_of_expand {i : A₀ →ₐ[ℂ] A} {ε : S → A →ₐ[ℂ] LaurentSeries ℂ}
    (hi : ∀ a, (∀ s, ε s a ∈ degreeGE 0) → a ∈ i.range) {z : R ⊗[ℂ] A}
    (hz : ∀ s, ∀ n < 0, (expand (ε s) R z).coeff n = 0) :
    z ∈ (Algebra.TensorProduct.map (AlgHom.id ℂ R) i).range := by
  let b := Module.Basis.ofVectorSpace ℂ R
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left b z
  refine sum_mem fun j _ => ?_
  obtain ⟨a, ha⟩ := hi (c j) fun s n hn => coeff_eq_zero_of_expand (ε s) b (hz s n hn) j
  exact ⟨b j ⊗ₜ a, by rw [← ha]; exact Algebra.TensorProduct.map_tmul ..⟩

end LaurentSeries

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y}

section

variable {F A₀ S : Type} [CommRing F] [Algebra ℂ F] [CommRing A₀] [Algebra ℂ A₀]
  {i : A₀ →ₐ[ℂ] F} {ε : S → F →ₐ[ℂ] LaurentSeries ℂ}

/-- The coordinates of loops without pole. -/
theorem coeff_toAlgHom_eq_zero {R : Type} [CommRing R] [Algebra ℂ R]
    {g : Points ℂ H (LaurentSeries R)} (h : g ∈ (ArcGroup.toLoopGroup ℂ H R).range) (a : H) {n : ℤ}
    (hn : n < 0) : (g.toAlgHom a).coeff n = 0 := by
  obtain ⟨δ, rfl⟩ := h
  change (HahnSeries.ofPowerSeries ℤ R (δ.toAlgHom a)).coeff n = 0
  rw [PowerSeries.coeff_coe, if_pos hn]

/-- The product of a word without pole comes from the functions without pole. -/
theorem IsRegularWord.exists_pointsMap_eq (hi : Function.Injective i)
    (hA : ∀ a, (∀ s, ε s a ∈ degreeGE 0) → a ∈ i.range) {w : List (ι × F)}
    (hw : D.IsRegularWord ε w) : ∃ γ, pointsMap ℂ H i γ = D.word w :=
  CellDatum.exists_pointsMap_eq hi _ fun a => hA _ fun s _ hn =>
    coeff_toAlgHom_eq_zero (hw s) a hn

/-- The product of a word without pole with parameters comes from the functions without pole. -/
theorem IsRegularWord.exists_pointsMap_map_eq (hi : Function.Injective i)
    (hA : ∀ a, (∀ s, ε s a ∈ degreeGE 0) → a ∈ i.range) {R : Type} [CommRing R] [Algebra ℂ R]
    {w : List (ι × R ⊗[ℂ] F)} (hw : D.IsRegularWord (fun s => expand (ε s) R) w) :
    ∃ γ, pointsMap ℂ H (Algebra.TensorProduct.map (AlgHom.id ℂ R) i) γ = D.word w :=
  CellDatum.exists_pointsMap_eq
    (Module.Flat.lTensor_preserves_injective_linearMap (M := R) i.toLinearMap hi) _ fun a =>
      LaurentSeries.mem_range_map_of_expand hA fun s _ hn => coeff_toAlgHom_eq_zero (hw s) a hn

/-- A character of the points over the functions without pole, algebraic on the families of
products of root elements, is a character of words. -/
theorem exists_isWordCharacter (hi : Function.Injective i)
    (hA : ∀ a, (∀ s, ε s a ∈ degreeGE 0) → a ∈ i.range) (l : Points ℂ H A₀ →* ℂˣ)
    (hl : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] F))
      (γ : Points ℂ H (R ⊗[ℂ] A₀)),
      pointsMap ℂ H (Algebra.TensorProduct.map (AlgHom.id ℂ R) i) γ = D.word w →
      ∃ u : Rˣ, ∀ y : R →ₐ[ℂ] ℂ, (l (pointsMap ℂ H (evalParam A₀ y) γ) : ℂ) = y u) :
    ∃ φ : List (ι × F) → ℂˣ, D.IsWordCharacter ε φ ∧
      ∀ w γ, pointsMap ℂ H i γ = D.word w → φ w = l γ := by
  classical
  obtain ⟨φ, hφ⟩ : ∃ φ : List (ι × F) → ℂˣ, ∀ w γ, pointsMap ℂ H i γ = D.word w → φ w = l γ := by
    refine ⟨fun w => if h : ∃ γ, pointsMap ℂ H i γ = D.word w then l h.choose else 1,
      fun w γ h => ?_⟩
    have h' : ∃ γ, pointsMap ℂ H i γ = D.word w := ⟨γ, h⟩
    exact (dif_pos h').trans (congrArg l (pointsMap_injective hi (h'.choose_spec.trans h.symm)))
  refine ⟨φ, ⟨fun {w w'} h h' => ?_, fun {w} h => ?_, fun {R} _ _ {w} h => ?_⟩, hφ⟩
  · obtain ⟨γ, hγ⟩ := h.exists_pointsMap_eq hi hA
    obtain ⟨γ', hγ'⟩ := h'.exists_pointsMap_eq hi hA
    rw [hφ w γ hγ, hφ w' γ' hγ', ← map_mul]
    exact hφ _ _ (by
      rw [map_mul, hγ, hγ', word, word, word, List.map_append, List.prod_append])
  · rw [hφ w 1, map_one]
    rw [map_one]
    exact (List.prod_eq_one fun g hg => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg
      rw [h p hp, x_zero]).symm
  · obtain ⟨γ, hγ⟩ := h.exists_pointsMap_map_eq hi hA
    obtain ⟨u, hu⟩ := hl w γ hγ
    refine ⟨u, fun y => (congrArg Units.val (hφ _ _ ?_)).trans (hu y)⟩
    rw [← map_word, ← hγ, pointsMap_pointsMap, pointsMap_pointsMap]
    congr 1
    exact congrArg (pointsMap ℂ H) (Algebra.TensorProduct.ext' fun r a => by simp [evalParam])

end

/-- **Partial fractions**: the inverse of a function with simple zeros is the sum of functions with
one pole each. -/
theorem IsDenseFamily.exists_isDualPair {F S : Type} [Field F] [Algebra ℂ F]
    {ε : S → F →ₐ[ℂ] LaurentSeries ℂ} (hε : IsDenseFamily ε) {f : F} (hf : f ≠ 0) {T : Finset S}
    (hT : T.Nonempty) (h1 : ∀ s ∈ T, ε s f ∈ degreeGE 1 ∧ ε s f⁻¹ ∈ degreeGE (-1))
    (h0 : ∀ s ∉ T, ε s f ∈ degreeGE 0 ∧ ε s f⁻¹ ∈ degreeGE 0) :
    ∃ b : S → F, (∀ s ∈ T, IsDualPair ε s (b s) f) ∧ f * ∑ s ∈ T, b s = 1 := by
  classical
  choose b hb hb' using fun s => hε.exists_sub_mem {s} (fun s => ε s f⁻¹) 0
  simp only [Finset.mem_singleton, forall_eq] at hb hb'
  obtain ⟨s₀, hs₀⟩ := hT
  set r := f⁻¹ - ∑ s ∈ T, b s with hr
  have hr0 (s) : ε s r ∈ degreeGE 0 := by
    by_cases hs : s ∈ T
    · rw [hr, ← Finset.add_sum_erase T b hs, ← sub_sub, map_sub, map_sub, map_sum,
        ← neg_sub (ε s (b s))]
      exact sub_mem (neg_mem (hb s)) (sum_mem fun t ht => hb' t s (Finset.ne_of_mem_erase ht).symm)
    · rw [hr, map_sub, map_sum]
      exact sub_mem (h0 s hs).2 (sum_mem fun t ht => hb' t s fun h => hs (h ▸ ht))
  refine ⟨fun s => b s + if s = s₀ then r else 0, fun s hs => ?_, ?_⟩
  · have hq (s') : ε s' (if s = s₀ then r else 0) ∈ degreeGE 0 := by
      split_ifs
      · exact hr0 s'
      · rw [map_zero]
        exact zero_mem _
    have hc := add_mem (hb s) (hq s)
    have he : ε s (b s + if s = s₀ then r else 0) =
        (ε s (b s) - ε s f⁻¹ + ε s (if s = s₀ then r else 0)) + ε s f⁻¹ := by
      rw [map_add]
      ring
    refine ⟨?_, (h1 s hs).1, ?_, fun s' h => ⟨?_, ?_⟩⟩
    · rw [he]
      exact add_mem (LaurentSeries.degreeGE_anti (by norm_num) hc) (h1 s hs).2
    · have h2 := LaurentSeries.mul_mem_degreeGE hc (h1 s hs).1 0 (by norm_num)
      rw [he, add_mul, ← map_mul, inv_mul_cancel₀ hf, map_one, HahnSeries.coeff_add, h2, zero_add,
        HahnSeries.coeff_one, if_pos rfl]
    · rw [map_add]
      exact add_mem (hb' s s' h) (hq s')
    · by_cases hs' : s' ∈ T
      · exact LaurentSeries.degreeGE_anti zero_le_one (h1 s' hs').1
      · exact (h0 s' hs').1
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' T s₀, if_pos hs₀, hr, add_sub_cancel,
      mul_inv_cancel₀ hf]

variable {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm}

/-- The characters of the points of a simply connected group over the functions regular off one
place that are algebraic on the families of products of root elements are trivial. -/
theorem eq_one_of_place [Algebra.FiniteType ℂ H] [Module.Finite ℤ X]
    [LieAlgebra.IsSimple ℂ (PointDerivation ℂ H)] (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤)
    {ℓ : ℕ} (hℓ : ℓ ≠ 0) (hκ₀ : κ ≠ 0) (N : D.VacuumModule hκ hκs ℓ) {i : ι}
    (hi : ∀ j, j ≠ D.opp i → -1 ≤ D.P.pairing j i) {F A₀ : Type} [Field F] [Algebra ℂ F]
    [IsCurveField ℂ F] [CommRing A₀] [Algebra ℂ A₀] {ψ : A₀ →ₐ[ℂ] F} (hψ : Function.Injective ψ)
    (x : Surface F) (hx : ∀ f, (∀ y ≠ x, f ∈ y.place.ring) ↔ f ∈ ψ.range)
    (l : Points ℂ H A₀ →* ℂˣ)
    (hl : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] F))
      (γ : Points ℂ H (R ⊗[ℂ] A₀)),
      pointsMap ℂ H (Algebra.TensorProduct.map (AlgHom.id ℂ R) ψ) γ = D.word w →
      ∃ u : Rˣ, ∀ y : R →ₐ[ℂ] ℂ, (l (pointsMap ℂ H (evalParam A₀ y) γ) : ℂ) = y u) : l = 1 := by
  classical
  obtain ⟨ε, hε, hord, hpair⟩ := StackVerlinde.Bridge.exists_isDenseFamily x
  have hring (y) (f : F) : ε y f ∈ degreeGE 0 ↔ f ∈ y.1.place.ring := by
    rcases eq_or_ne f 0 with rfl | hf
    · exact iff_of_true (by rw [map_zero]; exact zero_mem _) (zero_mem _)
    · rw [hord y f 0 hf, CurveField.mem_ring_iff _ hf]
  have hA (a : F) (h : ∀ y, ε y a ∈ degreeGE 0) : a ∈ ψ.range :=
    (hx a).1 fun y hy => (hring ⟨y, hy⟩ a).1 (h ⟨y, hy⟩)
  obtain ⟨φ, hφ, hφl⟩ := exists_isWordCharacter hψ hA l hl
  choose n hn using fun s => hφ.exists_exponent i s
  have hn0 (s) : n s = 0 := by
    let j : {y : Surface F // y ≠ x} ↪ Place ℂ F := ⟨fun y => y.1.place, fun _ _ => Subtype.ext⟩
    have h := CurveField.eq_zero_of_forall_sum_eq_zero x.place (Function.extend j n 0)
      (fun f hf h => ?_) s.2
    · exact (j.injective.extend_apply n 0 s).symm.trans h
    have hfin : {s : {y : Surface F // y ≠ x} | ord s.1.place f = 1}.Finite :=
      ((finite_setOf_ord_ne_zero (k := ℂ) f).preimage (f := j) j.injective.injOn).subset
        fun s hs => by
          change ord s.1.place f ≠ 0
          rw [show ord s.1.place f = 1 from hs]
          exact one_ne_zero
    have hT : {y | y ≠ x.place ∧ ord y f = 1} = ↑(hfin.toFinset.map j) := by
      ext y
      simp only [Finset.coe_map, Set.Finite.coe_toFinset, Set.mem_image]
      exact ⟨fun h => ⟨⟨y, h.1⟩, h.2, rfl⟩, fun ⟨s, hs, h⟩ => h ▸ ⟨s.2, hs⟩⟩
    rw [hT, finsum_mem_coe_finset, Finset.sum_map]
    simp only [j.injective.extend_apply]
    rcases hfin.toFinset.eq_empty_or_nonempty with hT | hT
    · rw [hT, Finset.sum_empty]
    have hb := hε.exists_isDualPair hf hT (fun s hs => ?_) fun s hs => ?_
    · obtain ⟨b, hb, hb1⟩ := hb
      exact hφ.sum_exponent (fun w hw => (hφl w 1 (by rw [hw, map_one])).trans (map_one l)) i hn
        hb hb1
    · have hs : ord s.1.place f = 1 := hfin.mem_toFinset.1 hs
      rw [hord s f _ hf, hord s f⁻¹ _ (inv_ne_zero hf), ord_inv, hs]
      exact ⟨le_rfl, le_rfl⟩
    · have hs : ord s.1.place f ≠ 1 := fun h => hs (hfin.mem_toFinset.2 h)
      have := h s.1 s.2
      rw [hord s f _ hf, hord s f⁻¹ _ (inv_ne_zero hf), ord_inv]
      change 0 ≤ ord s.1.place f ∧ ord s.1.place f ≤ 1 at this
      omega
  ext γ
  obtain ⟨w, hw⟩ := D.exists_word_eq (γ := pointsMap ℂ H ψ γ)
    (D.elementary_eq_top hD F ▸ Subgroup.mem_top _)
  have h1 : φ w = 1 := hφ.eq_one hD hℓ hκ₀ N hi hε (fun s => by
    obtain ⟨p, z, hp, hp'⟩ := hpair s
    exact ⟨p, z, hp, hp', fun α β h => by rw [hn s hp α β h, hn0, zpow_zero]⟩) fun s => by
      rw [hw]
      exact mem_range_of_forall_degreeGE fun a => (hring s _).2 ((hx _).2 ⟨γ.toAlgHom a, rfl⟩ _ s.2)
  rw [← hφl w γ hw.symm, h1]
  rfl

variable {C : TwoChartCurve ℂ}

/-- **The characters of the group of an affine curve** that are algebraic on the families of
products of root elements are trivial. -/
theorem eq_one_of_regular [Algebra.FiniteType ℂ H] [Module.Finite ℤ X]
    [LieAlgebra.IsSimple ℂ (PointDerivation ℂ H)] (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤)
    {ℓ : ℕ} (hℓ : ℓ ≠ 0) (hκ₀ : κ ≠ 0) (N : D.VacuumModule hκ hκs ℓ) {i : ι}
    (hi : ∀ j, j ≠ D.opp i → -1 ≤ D.P.pairing j i) (E : C.Disc) (l : Points ℂ H C.A₀ →* ℂˣ)
    (hl : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] FractionRing C.A))
      (γ : Points ℂ H (R ⊗[ℂ] C.A₀)),
      pointsMap ℂ H (Algebra.TensorProduct.map (AlgHom.id ℂ R)
        ((IsScalarTower.toAlgHom ℂ C.A (FractionRing C.A)).comp C.i₀)) γ = D.word w →
      ∃ u : Rˣ, ∀ y : R →ₐ[ℂ] ℂ, (l (pointsMap ℂ H (evalParam C.A₀ y) γ) : ℂ) = y u) : l = 1 := by
  obtain ⟨_, x, -, -, -, -, -, hx⟩ := E.exists_place
  exact eq_one_of_place hD hℓ hκ₀ N hi
    (ψ := (IsScalarTower.toAlgHom ℂ C.A (FractionRing C.A)).comp C.i₀)
    ((IsFractionRing.injective C.A (FractionRing C.A)).comp C.injective₀) x (fun f => hx f) l hl

end HopfAlgebra.CellDatum
