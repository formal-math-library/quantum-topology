/-
An exact triangle whose third term has no top part compares the summands of the other two.
-/
import Canon.Lemmas.FurtherProofs.AdmissibleFloer.Triangle

/-!
# Summands in a triangle

Let three spaces with operators `R`, `P` and `T` make up an exact triangle whose maps intertwine the
operators.  If `R` has not the eigenvalue `2g - 2` on one of them, then the simultaneous eigenspaces
for this eigenvalue of the other two are isomorphic, with all the summands of `T`.

## Main results

* `FurtherProofs.AdmissibleFloer.nonempty_doubledEigenPart_equiv_of_exact`.
-/

noncomputable section

open InstantonFloer.Admissible Module

namespace FurtherProofs.AdmissibleFloer

variable {A B C : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C] {a : A →ₗ[ℂ] B} {b : B →ₗ[ℂ] C} {c : C →ₗ[ℂ] A}
  {R P T : A →ₗ[ℂ] A} {R' P' T' : B →ₗ[ℂ] B} {R'' : C →ₗ[ℂ] C}

/-- A map that intertwines `P` and `P'` and is injective on a subspace which `P` preserves carries only
the generalised eigenvectors of this subspace to generalised eigenvectors. -/
theorem apply_mem_maxGenEigenspace_iff_of_injOn (ha : ∀ x, a (P x) = P' (a x)) {S : Submodule ℂ A}
    (hS : ∀ x ∈ S, P x ∈ S) (hinj : ∀ x ∈ S, a x = 0 → x = 0) {z : ℂ} {x : A} (hx : x ∈ S) :
    a x ∈ End.maxGenEigenspace P' z ↔ x ∈ End.maxGenEigenspace P z := by
  refine ⟨fun h => ?_, apply_mem_maxGenEigenspace ha⟩
  have h1 (k : ℕ) : ((P - z • (1 : End ℂ A)) ^ k) x ∈ S ∧
      a (((P - z • (1 : End ℂ A)) ^ k) x) = ((P' - z • (1 : End ℂ B)) ^ k) (a x) := by
    induction k with
    | zero => exact ⟨hx, rfl⟩
    | succ k ih =>
      rw [pow_succ', pow_succ', End.mul_apply, End.mul_apply, ← ih.2]
      exact ⟨S.sub_mem (hS _ ih.1) (S.smul_mem z ih.1), by simp [ha]⟩
  obtain ⟨k, hk⟩ := End.mem_maxGenEigenspace _ _ _ |>.1 h
  exact (End.mem_maxGenEigenspace _ _ _).2 ⟨k, hinj _ (h1 k).1 ((h1 k).2.trans hk)⟩

/-- **Summands in a triangle.**  The triangle is `C → A → B → C` with the maps `c`, `a` and `b`, and
the eigenvalue `2g - 2` does not occur on `C`. -/
theorem nonempty_doubledEigenPart_equiv_of_exact [FiniteDimensional ℂ A] [FiniteDimensional ℂ C]
    (haR : ∀ x, a (R x) = R' (a x)) (haP : ∀ x, a (P x) = P' (a x)) (haT : ∀ x, a (T x) = T' (a x))
    (hb : ∀ x, b (R' x) = R'' (b x)) (hc : ∀ x, c (R'' x) = R (c x))
    (hP : Commute (R : End ℂ A) P) (hT : Commute (R : End ℂ A) T)
    (h : LinearMap.range a = LinearMap.ker b) (h' : LinearMap.range c = LinearMap.ker a) {g : ℤ}
    (hg : End.maxGenEigenspace R'' (2 * (g : ℂ) - 2) = ⊥) (i : ℤ) :
    Nonempty (↥(doubledEigenPart (topEigenspace R P g) T i) ≃ₗ[ℂ]
      ↥(doubledEigenPart (topEigenspace R' P' g) T' i)) := by
  obtain ⟨e, he⟩ := nonempty_equiv_of_exact haR hb hc h h' hg
  have hinj : ∀ x ∈ End.maxGenEigenspace R (2 * (g : ℂ) - 2), a x = 0 → x = 0 := fun x hx h0 => by
    have h1 : e ⟨x, hx⟩ = 0 := Subtype.ext ((he ⟨x, hx⟩).trans h0)
    exact congrArg Subtype.val ((map_eq_zero_iff e e.injective).1 h1)
  have hmem (x : ↥(End.maxGenEigenspace R (2 * (g : ℂ) - 2))) :
      (e x : B) ∈ doubledEigenPart (topEigenspace R' P' g) T' i ↔
        (x : A) ∈ doubledEigenPart (topEigenspace R P g) T i := by
    rw [he]
    refine and_congr (and_congr ⟨fun _ => x.2, fun _ => he x ▸ (e x).2⟩ ?_) ?_
    · exact apply_mem_maxGenEigenspace_iff_of_injOn haP
        (End.mapsTo_maxGenEigenspace_of_comm hP _) hinj x.2
    · exact apply_mem_maxGenEigenspace_iff_of_injOn haT
        (End.mapsTo_maxGenEigenspace_of_comm hT _) hinj x.2
  have hle : doubledEigenPart (topEigenspace R P g) T i ≤
      End.maxGenEigenspace R (2 * (g : ℂ) - 2) := fun x hx => hx.1.1
  have hle' : doubledEigenPart (topEigenspace R' P' g) T' i ≤
      End.maxGenEigenspace R' (2 * (g : ℂ) - 2) := fun x hx => hx.1.1
  exact ⟨(Submodule.comapSubtypeEquivOfLe hle).symm ≪≫ₗ restrictEquiv e hmem ≪≫ₗ
    Submodule.comapSubtypeEquivOfLe hle'⟩

end FurtherProofs.AdmissibleFloer
