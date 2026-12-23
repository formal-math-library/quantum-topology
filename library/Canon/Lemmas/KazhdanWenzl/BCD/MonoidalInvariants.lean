import Canon.Lemmas.KazhdanWenzl.BCD.EigenvalueOrbit
import Canon.Lemmas.KazhdanWenzl.BCD.Eigenvalues
import Canon.Lemmas.KazhdanWenzl.BCD.MonoidalImage
import Canon.Lemmas.KazhdanWenzl.BCD.TensorSquare
import Canon.TensorCat.Functor
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The monoidal invariants of the tensor square

Let the tensor square of `X` have an eigen decomposition for the braiding with idempotents `P`,
`Q`. The loop value `d`, the scalars of the partial traces of `P`, `Q` and those of the rotations
of `P`, `Q` by themselves depend on the monoidal structure only.

* `TubaWenzl.EigenDecomposition.invariantEquations`: they give the equations of
  `TubaWenzl.InvariantEquations` for the parameters of the eigenvalues.
* `TubaWenzl.EigenDecomposition.map`: a faithful linear monoidal functor carries an eigen
  decomposition to one with the same idempotents and loop value.
* `TubaWenzl.exists_shared_invariants`: braidings related by such a functor satisfy the equations
  with the same three invariants.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

universe v u v' u'

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] {X : C} [ExactPairing X X]

namespace EigenDecomposition

variable {a b l d : ℂ} {P Q : X ⊗ X ⟶ X ⊗ X}

/-- The scalars of the idempotents exist. -/
theorem exists_scalars (h : EigenDecomposition X a b l d P Q) (hab : a ≠ b) :
    ∃ δ ρ : ℂ, rot (cupcap X) P = δ • 𝟙 _ ∧ rot P P ≫ P = ρ • P :=
  ⟨_, _, ((inv_smul_eq_iff₀ (sub_ne_zero.2 hab)).2 h.rot_cupcap_proj.symm).symm.trans
      (smul_smul _ _ _),
    ((inv_smul_eq_iff₀ (pow_ne_zero 2 (sub_ne_zero.2 hab))).2 h.rot_proj_proj.symm).symm.trans
      (smul_smul _ _ _)⟩

/-- The equations of the invariants for the parameters of the eigenvalues. -/
theorem invariantEquations {q r γ δP δQ ρP ρQ : ℂ}
    (h : EigenDecomposition X (γ * q) (-γ * q⁻¹) (γ * r⁻¹) d P Q) (hγ : γ ^ 4 = 1)
    (hab : γ * q ≠ -γ * q⁻¹) (hδP : rot (cupcap X) P = δP • 𝟙 _)
    (hδQ : rot (cupcap X) Q = δQ • 𝟙 _) (hρP : rot P P ≫ P = ρP • P)
    (hρQ : rot Q Q ≫ Q = ρQ • Q) :
    InvariantEquations q r γ d (d * (δP - δQ)) (d ^ 2 * (ρP + ρQ)) := by
  have hγ0 : γ ≠ 0 := left_ne_zero_of_mul h.left_ne_zero
  have hq : q ≠ 0 := right_ne_zero_of_mul h.left_ne_zero
  have hr : r ≠ 0 := fun e => right_ne_zero_of_mul h.unit_ne_zero (by rw [e, inv_zero])
  have hd := h.d_ne
  have hid : 𝟙 (X ⊗ X) ≠ 0 := fun e => h.left_ne (by
    rw [← Category.comp_id P, e, Limits.comp_zero])
  have eP := h.rot_cupcap_proj
  rw [hδP, smul_smul] at eP
  have eP := smul_left_injective ℂ hid eP
  have eQ := h.swap.rot_cupcap_proj
  rw [hδQ, smul_smul] at eQ
  have eQ := smul_left_injective ℂ hid eQ
  have fP := h.rot_proj_proj
  rw [hρP, smul_smul] at fP
  have fP := smul_left_injective ℂ h.left_ne fP
  have fQ := h.swap.rot_proj_proj
  rw [hρQ, smul_smul] at fQ
  have fQ := smul_left_injective ℂ h.right_ne fQ
  have hadd : q + q⁻¹ ≠ 0 := fun e => hab (by linear_combination γ * e)
  have hl := h.loop_relation hab
  field_simp at hl
  have hloop : (γ ^ 2 * d - 1) * (q - q⁻¹) = r - r⁻¹ := by
    field_simp
    linear_combination hl
  field_simp at hloop eP eQ fP fQ
  refine ⟨hq, hr, hγ, hadd, ?_, ?_, ?_⟩
  · field_simp
    linear_combination hloop
  · field_simp
    apply mul_left_cancel₀ (pow_ne_zero 2 hγ0)
    linear_combination eP + eQ - γ ^ 2 * (γ ^ 2 * d + 1) * hloop -
      (γ ^ 2 * d ^ 2 * r * (1 - q ^ 2) + 2 * d * q * r ^ 2) * hγ
  · field_simp
    apply mul_left_cancel₀ (pow_ne_zero 2 hγ0)
    linear_combination fP + fQ + γ ^ 2 * (q * (1 + r ^ 2) - r * (q ^ 2 - 1)) * hloop -
      (2 * γ ^ 2 * d ^ 2 * q ^ 2 * r ^ 2 +
        d * r * (-q * (1 - q ^ 2) * (1 + r ^ 2) - r * (1 + q ^ 2) ^ 2)) * hγ

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] [BraidedCategory D] (F : C ⥤ D) [F.Monoidal]
  [F.Additive] [F.Linear ℂ] [F.Faithful]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [MonoidalPreadditive D] [MonoidalLinear ℂ D] in
/-- The image of an eigen decomposition, for eigenvalues of the image braiding. -/
theorem map (h : EigenDecomposition X a b l d P Q) {a' b' l' : ℂ}
    (hP : mapSquare F P ≫ (β_ (F.obj X) (F.obj X)).hom = a' • mapSquare F P)
    (hQ : mapSquare F Q ≫ (β_ (F.obj X) (F.obj X)).hom = b' • mapSquare F Q)
    (hE : letI := mapExactPairing F X X
      cupcap (F.obj X) ≫ (β_ (F.obj X) (F.obj X)).hom = l' • cupcap (F.obj X)) :
    letI := mapExactPairing F X X
    EigenDecomposition (F.obj X) a' b' l' d (mapSquare F P) (mapSquare F Q) := by
  let := mapExactPairing F X X
  have hne : ∀ {f : X ⊗ X ⟶ X ⊗ X}, f ≠ 0 → mapSquare F f ≠ 0 := fun hf e =>
    hf (mapSquare_injective F (e.trans (mapSquare_zero F).symm))
  have hsum : mapSquare F P + mapSquare F Q + d⁻¹ • cupcap (F.obj X) = 𝟙 _ := by
    rw [← mapSquare_cupcap F, ← mapSquare_smul, ← mapSquare_add, ← mapSquare_add, h.sum,
      mapSquare_id]
  refine ⟨?_, h.d_ne, ?_, hne h.left_ne, hne h.right_ne, ?_, ?_, ?_, ?_, hsum, ?_⟩
  · change (ε F ≫ F.map (η_ X X) ≫ δ F X X) ≫ μ F X X ≫ F.map (ε_ X X) ≫ η F = _
    simp only [Category.assoc, δ_μ_assoc, ← Functor.map_comp_assoc, h.loop]
    simp
  · rw [← mapSquare_cupcap F]
    exact hne h.cupcap_ne
  · rw [← mapSquare_comp, h.left_idem]
  · rw [← mapSquare_comp, h.right_idem]
  · rw [← mapSquare_comp, h.left_right, mapSquare_zero]
  · rw [← mapSquare_comp, h.right_left, mapSquare_zero]
  · rw [← Category.id_comp (β_ (F.obj X) (F.obj X)).hom, ← hsum]
    simp only [Preadditive.add_comp, Linear.smul_comp, hP, hQ, hE, smul_smul]
    rw [mul_comm l']

end EigenDecomposition

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] [BraidedCategory D]

omit [ExactPairing X X] in
/-- **Shared invariants.** Braidings related by a faithful linear monoidal functor satisfy the
equations of `TubaWenzl.InvariantEquations` with the same invariants. -/
theorem exists_shared_invariants [IsTensor ℂ C] [IsSemisimple C] (F : C ⥤ D) [F.Monoidal]
    [F.Additive] [F.Linear ℂ] [F.Faithful] {A B : C} (hs : HasThreeSummandSquare X A B)
    {q r γ q' r' γ' : ℂ} (hγ : γ ^ 4 = 1) (hγ' : γ' ^ 4 = 1) (hab : γ * q ≠ -γ * q⁻¹)
    (hab' : γ' * q' ≠ -γ' * q'⁻¹)
    (he : HasEigenvalues X A B (γ * q) (-γ * q⁻¹) (γ * r⁻¹))
    (he' : HasEigenvalues (F.obj X) (F.obj A) (F.obj B)
      (γ' * q') (-γ' * q'⁻¹) (γ' * r'⁻¹)) :
    ∃ d G H : ℂ, InvariantEquations q r γ d G H ∧ InvariantEquations q' r' γ' d G H := by
  obtain ⟨p⟩ := hs.nonempty_exactPairing ℂ
  let := p
  let := mapExactPairing F X X
  obtain ⟨d, P, Q, h, -, ⟨rA, sA, hP⟩, rB, sB, hQ⟩ :=
    hs.exists_eigenDecomposition ℂ he.1.2 he.2.1.2 he.2.2.2
  have hR : ∀ {T : D} {c : ℂ},
      rSymbol ℂ (F.obj X) (F.obj X) T = c • LinearMap.id → ∀ t : T ⟶ F.obj X ⊗ F.obj X,
      t ≫ (β_ (F.obj X) (F.obj X)).hom = c • t := fun hc t => by
    simpa [rSymbol] using LinearMap.congr_fun hc t
  have h' := h.map F (a' := γ' * q') (b' := -γ' * q'⁻¹) (l' := γ' * r'⁻¹)
    (by subst hP; simp only [mapSquare, Functor.map_comp, Category.assoc]
        rw [← Category.assoc (F.map sA), hR he'.1.2]; simp)
    (by subst hQ; simp only [mapSquare, Functor.map_comp, Category.assoc]
        rw [← Category.assoc (F.map sB), hR he'.2.1.2]; simp)
    (by simp only [cupcap, Category.assoc]
        rw [hR he'.2.2.2]; simp)
  obtain ⟨δP, ρP, hδP, hρP⟩ := h.exists_scalars hab
  obtain ⟨δQ, ρQ, hδQ, hρQ⟩ := h.swap.exists_scalars hab.symm
  have hrot : ∀ {P : X ⊗ X ⟶ X ⊗ X} {δ : ℂ}, rot (cupcap X) P = δ • 𝟙 _ →
      rot (cupcap (F.obj X)) (mapSquare F P) = δ • 𝟙 _ := fun e => by
    rw [← mapSquare_cupcap F, mapSquare_rot, e, mapSquare_smul, mapSquare_id]
  have hrot' : ∀ {P : X ⊗ X ⟶ X ⊗ X} {ρ : ℂ}, rot P P ≫ P = ρ • P →
      rot (mapSquare F P) (mapSquare F P) ≫ mapSquare F P = ρ • mapSquare F P := fun e => by
    rw [mapSquare_rot, ← mapSquare_comp, e, mapSquare_smul]
  exact ⟨d, _, _, h.invariantEquations hγ hab hδP hδQ hρP hρQ,
    h'.invariantEquations hγ' hab' (hrot hδP) (hrot hδQ) (hrot' hρP) (hrot' hρQ)⟩

end TubaWenzl
