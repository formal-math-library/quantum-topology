/-
The homomorphism of a diagonal exchange.
-/
import Canon.Lemmas.FurtherTheorems.SLnNaturality.FrameRotation
import Canon.Lemmas.FurtherTheorems.SLnNaturality.MinorNonzero
import Canon.Lemmas.FurtherTheorems.SLnNaturality.SquareBasis
import Canon.Lemmas.FurtherTheorems.SLnNaturality.TorusHom
import Canon.Lemmas.QuantumTorus.FractionField

/-!
# The homomorphism of a diagonal exchange

The torus of a square maps to its skew field of fractions so that every arc matrix goes to the arc
matrix between the next sides.  The homomorphism is given by the frame of the square, whose
monomials are minors, and it has the right values on all arcs since these are determined by the
minors.

## Main results

* `FurtherTheorems.SLnNaturality.exists_frameHom`: the homomorphism.
* `FurtherTheorems.SLnNaturality.map_squareArc`: its values at the arc matrices.
-/

noncomputable section

namespace FurtherTheorems.SLnNaturality

open Skein SLnTriangle Surface SLnSkein Matrix QuantumGroup

/-- Subgroups of groups with unique sums have unique sums. -/
instance instUniqueSumsAddSubgroup {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ] (L : AddSubgroup Λ) :
    UniqueSums L :=
  UniqueSums.of_injective_addHom (L.subtype : L →ₙ+ Λ) Subtype.val_injective inferInstance

variable {n : ℕ} {R : Type*} [CommRing R] [IsDomain R] {F : Type*} [Fintype F] (w : Rˣ) {f₁ f₂ : F}
  (k₁ k₂ : Fin 3)

/-- The frame of a square goes to the frame after a quarter turn. -/
theorem exists_frameHom (hn : 2 ≤ n) (hf : f₁ ≠ f₂) :
    ∃ φ : QuantumTorus R w (squareForm n f₁ f₂ k₁ k₂) →ₐ[R]
        QuantumTorus.FractionField R w (squareForm n f₁ f₂ k₁ k₂),
      ∀ a, φ (frameValue R w f₁ f₂ k₁ k₂ 0 a) =
        QuantumTorus.toFractionField w _ (frameValue R w f₁ f₂ k₁ k₂ 1 a) := by
  have hn0 : 0 < n := by omega
  obtain ⟨b, hb⟩ := exists_frameBasis hn hf k₁ k₂
  obtain ⟨φ, hφ⟩ := exists_algHom_of_basis (R := R) (q := w) (ω := squareForm n f₁ f₂ k₁ k₂)
    (fun x y => faceForm_swap _ _) b (fun a => Units.mk0
      (QuantumTorus.toFractionField w (squareForm n f₁ f₂ k₁ k₂) (frameValue R w f₁ f₂ k₁ k₂ 1 a))
      (QuantumTorus.toFractionField_ne_zero (frameValue_one_ne_zero w hn0 hf k₁ k₂ a)))
    fun a a' => by
      simp only [Units.val_mk0]
      rw [← map_mul, ← map_mul, ← map_smul, frameValue_one_mul w k₁ k₂ hn0 hf a a', ← hb, ← hb]
      rfl
  refine ⟨φ, fun a => ?_⟩
  rw [frameValue_zero w k₁ k₂ hn0 hf a, ← Units.val_mk0 (QuantumTorus.toFractionField_ne_zero
    (frameValue_one_ne_zero w hn0 hf k₁ k₂ a)), ← hφ a]
  exact congrArg (fun x => φ (QuantumTorus.e w _ x)) (Subtype.ext (hb a).symm)

/-- **The homomorphism of a diagonal exchange** sends every arc matrix of a square to the arc matrix
between the next sides. -/
theorem map_squareArc (hn : 2 ≤ n) (hf : f₁ ≠ f₂)
    {φ : QuantumTorus R w (squareForm n f₁ f₂ k₁ k₂) →ₐ[R]
      QuantumTorus.FractionField R w (squareForm n f₁ f₂ k₁ k₂)}
    (hφ : ∀ a, φ (frameValue R w f₁ f₂ k₁ k₂ 0 a) =
      QuantumTorus.toFractionField w _ (frameValue R w f₁ f₂ k₁ k₂ 1 a))
    {i j : Fin 4} (hij : i ≠ j) (s t : Fin n) :
    φ (squareArc n R w f₁ f₂ k₁ k₂ i j s t) =
      QuantumTorus.toFractionField w _ (squareArc n R w f₁ f₂ k₁ k₂ (i + 1) (j + 1) s t) := by
  have hn0 : 0 < n := by omega
  set ι := QuantumTorus.toFractionField (R := R) w (squareForm n f₁ f₂ k₁ k₂)
  have hsys := isSquareSystem_squareArc (R := R) w k₁ k₂ hn0 hf
  have hV := hsys.map φ
  have hW := hsys.rotate.map ι
  have hmap : ∀ (ψ : QuantumTorus R w (squareForm n f₁ f₂ k₁ k₂) →ₐ[R]
      QuantumTorus.FractionField R w (squareForm n f₁ f₂ k₁ k₂)) (A : Matrix (Fin n) (Fin n) _)
      {a m : ℕ} (h : a + m ≤ n), flagMinor (qParam n (w ^ n))⁻¹ (ψ.mapMatrix A) h =
        ψ (flagMinor (qParam n (w ^ n))⁻¹ A h) := fun ψ A a m h => (map_qdet ψ _ _).symm
  have hunit : ∀ a, IsUnit (ι (frameValue R w f₁ f₂ k₁ k₂ 1 a)) := fun a =>
    (QuantumTorus.toFractionField_ne_zero (frameValue_one_ne_zero w hn0 hf k₁ k₂ a)).isUnit
  have h0 : φ.mapMatrix (squareArc n R w f₁ f₂ k₁ k₂ 0 1) =
      ι.mapMatrix (squareArc n R w f₁ f₂ k₁ k₂ 1 2) :=
    eq_of_flagMinor (q := (qParam n (w ^ n))⁻¹) (hV.upper 0) (hW.upper 0) (hV.qdet_eq_one 0)
      (hW.qdet_eq_one 0) fun {a m} h hm hmn => by
        rw [hmap, hmap]
        exact ⟨hunit (.left a m hm hmn h), hφ (.left a m hm hmn h)⟩
  have h2 : φ.mapMatrix (squareArc n R w f₁ f₂ k₁ k₂ 2 3) =
      ι.mapMatrix (squareArc n R w f₁ f₂ k₁ k₂ 3 0) :=
    eq_of_flagMinor (q := (qParam n (w ^ n))⁻¹) (hV.upper 2) (hW.upper 2) (hV.qdet_eq_one 2)
      (hW.qdet_eq_one 2) fun {a m} h hm hmn => by
        rw [hmap, hmap]
        exact ⟨hunit (.right a m hm hmn h), hφ (.right a m hm hmn h)⟩
  have hd : ∀ t, φ.mapMatrix (squareArc n R w f₁ f₂ k₁ k₂ 3 0) t t =
      ι.mapMatrix (squareArc n R w f₁ f₂ k₁ k₂ 0 1) t t :=
    diag_eq_of_flagMinor (q := (qParam n (w ^ n))⁻¹) (hV.upper 3) (hW.upper 3) (hV.qdet_eq_one 3)
      (hW.qdet_eq_one 3) fun {l} h hl hln => by
        rw [hmap, hmap]
        exact ⟨hunit (.diagonal l hl hln), hφ (.diagonal l hl hln)⟩
  exact congrFun (congrFun (hV.eq_of_corners hW h0 h2 hd (fun {d} h h0 hdn => by
    rw [hmap]
    exact (hunit (.left 0 d h0 hdn h)).ne_zero) (fun {d} h h0 hdn => by
    rw [hmap]
    exact (hunit (.right 0 d h0 hdn h)).ne_zero) hij) s) t

end FurtherTheorems.SLnNaturality
