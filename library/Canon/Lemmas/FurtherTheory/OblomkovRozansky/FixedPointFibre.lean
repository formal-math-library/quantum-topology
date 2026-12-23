/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StatementNotions.OblomkovRozansky.ClassesDistinct
import Canon.Lemmas.StatementNotions.OblomkovRozansky.KoszulPresentation

/-!
# Fibres at points where the differentials vanish

At a point where the differentials of two equivariant factorizations vanish, an isomorphism of their
homotopy classes gives an isomorphism of the representations, compatible with the parities and with
the elements that fix the point.  The parities and weights of a Koszul matrix are therefore an
invariant of the homotopy class.

## Main results

* `FurtherTheory.exists_equiv_of_iso`: the isomorphism of the fibres.
* `FurtherTheory.KoszulPresentation.column_smul`: the weights of the columns of a Koszul matrix.
* `FurtherTheory.KoszulPresentation.exists_even_prod`: the even eigenvalues of a Koszul matrix.
-/

noncomputable section

open CategoryTheory MatrixFactorization EquivariantFactorization OblomkovRozansky

namespace FurtherTheory

open OblomkovRozansky.ClassesDistinct

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ}

/-- Where the differential vanishes, a map that is homotopic to the identity is the identity. -/
theorem comp_field_apply_of_homotopic {X Y : MixedFactorization S F} {f : X ⟶ Y} {g : Y ⟶ X}
    (h : homotopic (f ≫ g) (𝟙 X)) {z : S.Point} (hX : X.diff ∅ z = 0) (v : X.carrier) :
    g.field ∅ z (f.field ∅ z v) = v := by
  obtain ⟨k, -, e⟩ := h
  have h0 := congrFun (congrFun (e _ (BorelSpace.single_mem_cochains (S := S) ∅
    (const_mem_regularMaps v))) ∅) z
  simp only [Pi.add_apply, act_apply_empty, total_apply_empty, Pi.sub_apply, comp_field,
    EquivariantFactorization.id_field, Forms.single_apply_self, hX, LinearMap.zero_apply, map_zero,
    add_zero, LinearMap.sub_apply] at h0
  rw [sub_eq_zero] at h0
  refine Eq.trans ?_ (h0.trans ?_)
  · simp [BorelSpace.compField, Forms.mul]
  · rw [BorelSpace.idField, Forms.single_apply_self, LinearMap.id_apply]

/-- At a point where both differentials vanish, isomorphic classes have isomorphic fibres. -/
theorem exists_equiv_of_iso {X Y : MixedFactorization S F}
    (i : (Quotient.functor (homotopic (S := S) (F := F))).obj X ≅
      (Quotient.functor homotopic).obj Y) {z : S.Point} (hX : X.diff ∅ z = 0)
    (hY : Y.diff ∅ z = 0) :
    ∃ φ : X.carrier ≃ₗ[ℂ] Y.carrier, (∀ v, φ (X.sign v) = Y.sign (φ v)) ∧
      ∀ s, strongIncl G n ℓ s • z = z → ∀ v,
        φ (X.rep (strongIncl G n ℓ s) v) = Y.rep (strongIncl G n ℓ s) (φ v) := by
  obtain ⟨f, hf⟩ := (Quotient.functor _).map_surjective i.hom
  obtain ⟨g, hg⟩ := (Quotient.functor _).map_surjective i.inv
  have hfg : homotopic (f ≫ g) (𝟙 X) :=
    (Quotient.functor_map_eq_iff _ _ _).1 (by rw [Functor.map_comp, hf, hg, i.hom_inv_id,
      CategoryTheory.Functor.map_id])
  have hgf : homotopic (g ≫ f) (𝟙 Y) :=
    (Quotient.functor_map_eq_iff _ _ _).1 (by rw [Functor.map_comp, hf, hg, i.inv_hom_id,
      CategoryTheory.Functor.map_id])
  refine ⟨LinearEquiv.ofLinearMap (f.field ∅ z) (g.field ∅ z)
    (LinearMap.ext fun v => comp_field_apply_of_homotopic hgf hY v)
    (LinearMap.ext fun v => comp_field_apply_of_homotopic hfg hX v), fun v => ?_, fun s hs v => ?_⟩
  · simpa using (f.homogeneous.parity ∅ z v).symm
  · simpa [hs] using f.homogeneous.equivariant s ∅ z v

section Presentation

variable {ι : Type} [Fintype ι] [LinearOrder ι] {a b : ι → S.Point → ℂ}
  {χ : ι → StrongGroup G n ℓ → ℂˣ} {X : MixedFactorization S F}

/-- The rows of a Koszul matrix have degree `t`: the entries and the generators determine each
other's weights. -/
theorem KoszulPresentation.column_smul (P : KoszulPresentation a b (weightAction χ) X)
    (s : StrongGroup G n ℓ) (k : ι) (z : S.Point) :
    a k (strongIncl G n ℓ s • z) = s.2.2.2 * (χ k s : ℂ)⁻¹ * a k z ∧
      b k (strongIncl G n ℓ s • z) = s.2.2.2 * χ k s * b k z := by
  obtain ⟨e, -, he, -, hd, -⟩ := P.exists_basis ∅
  have hrep : ∀ A, X.rep (strongIncl G n ℓ s) (e A) = (∏ j ∈ A, (χ j s : ℂ)⁻¹) • e A := fun A => by
    rw [he]
    simp [strongProj_strongIncl]
  have hcoord : ∀ v B, e.repr (X.rep (strongIncl G n ℓ s) v) B =
      (∏ j ∈ B, (χ j s : ℂ)⁻¹) * e.repr v B := fun v B => by
    refine LinearMap.congr_fun (f := e.coord B ∘ₗ X.rep (strongIncl G n ℓ s))
      (g := (∏ j ∈ B, (χ j s : ℂ)⁻¹) • e.coord B) (e.ext fun A => ?_) v
    rcases eq_or_ne A B with rfl | hA
    · simp [hrep]
    · simp [hrep, hA]
  have key : ∀ A B, (∏ j ∈ A, (χ j s : ℂ)⁻¹) *
      e.repr (X.diff ∅ (strongIncl G n ℓ s • z) (e A)) B =
        s.2.2.2 * ((∏ j ∈ B, (χ j s : ℂ)⁻¹) * e.repr (X.diff ∅ z (e A)) B) := fun A B => by
    have h := congrArg (fun v => e.repr v B) (X.homogeneous.equivariant s ∅ z (e A))
    rw [hrep] at h
    simpa [hcoord] using h
  refine ⟨?_, ?_⟩
  · have h := key ∅ {k}
    rw [hd, hd] at h
    simpa [koszulCoeff, Forms.shuffle, mul_assoc] using h
  · have h := key {k} ∅
    rw [hd, hd] at h
    simp only [koszulCoeff, Forms.shuffle] at h
    have hk : (χ k s : ℂ) ≠ 0 := (χ k s).ne_zero
    have h' : (χ k s : ℂ)⁻¹ * b k (strongIncl G n ℓ s • z) = s.2.2.2 * b k z := by simpa using h
    rw [mul_assoc, mul_left_comm, ← h', mul_inv_cancel_left₀ hk]

/-- At a point that an element fixes, an entry vanishes unless its weight is trivial. -/
theorem KoszulPresentation.column_eq_zero (P : KoszulPresentation a b (weightAction χ) X)
    {s : StrongGroup G n ℓ} {z : S.Point} (hz : strongIncl G n ℓ s • z = z) (k : ι) :
    (χ k s ≠ s.2.2.2 → a k z = 0) ∧ (s.2.2.2 * χ k s ≠ 1 → b k z = 0) := by
  have h := P.column_smul s k z
  rw [hz] at h
  refine ⟨fun hk => by_contra fun h0 => hk ?_, fun hk => by_contra fun h0 => hk ?_⟩
  · have h1 := mul_right_cancel₀ h0 ((one_mul _).trans h.1)
    exact Units.ext ((eq_mul_inv_iff_mul_eq₀ (χ k s).ne_zero).1 h1 |>.symm.trans (one_mul _)).symm
  · exact Units.ext (mul_right_cancel₀ h0 ((one_mul _).trans h.2)).symm

omit [LinearOrder ι] in
/-- Where all entries of the matrix vanish, the differential vanishes. -/
theorem KoszulPresentation.diff_eq_zero {ρ : EquivGroup G n ℓ → (ι → ℂ) →ₗ[ℂ] (ι → ℂ)}
    (P : KoszulPresentation a b ρ X) {z : S.Point} (ha : ∀ k, a k z = 0)
    (hb : ∀ k, b k z = 0) : X.diff ∅ z = 0 := by
  refine LinearMap.ext fun w => ?_
  obtain ⟨v, rfl⟩ := P.gens.surjective w
  rw [P.diff_gens, show (fun k => a k z) = 0 from funext ha]
  simp [hb]

/-- The eigenvalues on even vectors are the inverse weights of products of evenly many
generators. -/
theorem KoszulPresentation.exists_even_prod (P : KoszulPresentation a b (weightAction χ) X)
    {h : EquivGroup G n ℓ} {v : X.carrier} (hv : v ≠ 0) (hs : X.sign v = v) {d : ℂ}
    (hd : X.rep h v = d • v) :
    ∃ A : Finset ι, Even A.card ∧ ∏ k ∈ A, (χ k (strongProj G n ℓ h) : ℂ)⁻¹ = d := by
  obtain ⟨e, -, he, hsign, -⟩ := P.exists_basis ∅
  obtain ⟨A, hA⟩ : ∃ A, e.repr v A ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hv (e.repr.injective (Finsupp.ext fun A => by simpa using hno A))
  refine ⟨A, ?_, ?_⟩
  · by_contra hodd
    have h1 : e.coord A ∘ₗ X.sign = -e.coord A := e.ext fun B => by
      rcases eq_or_ne B A with rfl | hB
      · simp [hsign, (Nat.not_even_iff_odd.1 hodd).neg_one_pow]
      · simp [hsign, hB]
    have h2 : e.repr (X.sign v) A = -e.repr v A := LinearMap.congr_fun h1 v
    rw [hs] at h2
    exact hA (by linear_combination (1 / 2 : ℂ) * h2)
  · have h1 : e.coord A ∘ₗ X.rep h =
        (∏ k ∈ A, (χ k (strongProj G n ℓ h) : ℂ)⁻¹) • e.coord A := e.ext fun B => by
      rcases eq_or_ne B A with rfl | hB
      · simp [he]
      · simp [he, hB]
    have h2 : e.repr (X.rep h v) A = (∏ k ∈ A, (χ k (strongProj G n ℓ h) : ℂ)⁻¹) * e.repr v A :=
      LinearMap.congr_fun h1 v
    rw [hd, map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
    exact (mul_right_cancel₀ hA h2).symm

end Presentation

end FurtherTheory
