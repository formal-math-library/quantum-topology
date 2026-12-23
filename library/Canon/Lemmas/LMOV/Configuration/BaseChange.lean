/-
The Hecke algebra in the coordinates of the skein relation under homomorphisms of the ground ring.
-/
import Canon.Lemmas.Hecke.TraceWeights
import Canon.Lemmas.LMOV.Congruence.Basic

/-!
# Base change of the Hecke algebra of single crossings

A ring homomorphism `f : R → R'` induces `LMOV.Configuration.mapHk f s N` from the Hecke algebra
at `s` to the one at the image of `s`.  It sends crossings to crossings, commutes with the
elements on bundles and with the Ocneanu traces.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace LMOV.Configuration

open Congruence HeckeAlgebraB Braid

variable {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (s : Rˣ)

/-- The ring homomorphism between the Hecke algebras at `s` and at the image of `s`. -/
def mapHk (N : ℕ) : Hk s N →+* Hk (Units.map (f : R →* R') s) N :=
  (congrParam N (show f (((s ^ 2 : Rˣ) : R) - 1) =
      ((Units.map (f : R →* R') s ^ 2 : R'ˣ) : R') - 1 by simp)
    (show f ((s ^ 2 : Rˣ) : R) = ((Units.map (f : R →* R') s ^ 2 : R'ˣ) : R') by simp)).toAlgHom
      |>.toRingHom.comp (mapRingHom f _ _ N)

/-- Generators go to generators. -/
theorem mapHk_T (N : ℕ) (i : Fin (N - 1)) : mapHk f s N (T _ _ i) = T _ _ i := by
  change congrParam N _ _ (mapRingHom f _ _ N (T _ _ i)) = _
  rw [mapRingHom_T, congrParam_apply_T]

/-- Scalars go to their images. -/
theorem mapHk_smul (N : ℕ) (r : R) (x : Hk s N) :
    mapHk f s N (r • x) = f r • mapHk f s N x := by
  change congrParam N _ _ (mapRingHom f _ _ N (r • x)) =
    f r • congrParam N _ _ (mapRingHom f _ _ N x)
  rw [mapRingHom_smul, map_smul]

/-- The scalar `r` goes to the scalar `f r`. -/
theorem mapHk_algebraMap (N : ℕ) (r : R) :
    mapHk f s N (algebraMap R _ r) = algebraMap R' _ (f r) := by
  rw [Algebra.algebraMap_eq_smul_one, mapHk_smul, map_one, ← Algebra.algebraMap_eq_smul_one]

/-- Braids go to braids. -/
theorem mapHk_crossHom (N : ℕ) (β : BraidGroup N) :
    mapHk f s N (crossHom s N β : Hk s N) =
      (crossHom (Units.map (f : R →* R') s) N β : Hk (Units.map (f : R →* R') s) N) := by
  have h : (Units.map (mapHk f s N).toMonoidHom).comp (crossHom s N) =
      crossHom (Units.map (f : R →* R') s) N :=
    BraidGroup.hom_ext fun i => Units.ext (by
      rw [MonoidHom.comp_apply, crossHom, crossHom, BraidGroup.lift_σ, BraidGroup.lift_σ,
        Units.coe_map]
      change mapHk f s N (((s⁻¹ : Rˣ) : R) • T _ _ i) = _
      rw [mapHk_smul, mapHk_T]
      rfl)
  exact congrArg Units.val (DFunLike.congr_fun h β)

/-- The elements on bundles go to elements on bundles. -/
theorem mapHk_slot {l : ℕ} (N p : ℕ) (x : Hk s l) :
    mapHk f s N (slot _ _ N p x) = slot _ _ N p (mapHk f s l x) := by
  by_cases h : p + l ≤ N
  · rw [slot_of_le _ _ h, slot_of_le _ _ h]
    induction x using HeckeAlgebraB.induction_on with
    | scalar r => simp only [AlgHom.commutes, mapHk_algebraMap]
    | gen i => rw [shift_T, incl_T, mapHk_T, mapHk_T, shift_T, incl_T]
    | add x y hx hy => simp only [map_add, hx, hy]
    | mul x y hx hy => simp only [map_mul, hx, hy]
  · rw [slot, dif_neg h, slot, dif_neg h, map_one]

/-- The Ocneanu traces commute with homomorphisms of the ground ring. -/
theorem map_family (param : R) (N : ℕ) (x : Hk s N) :
    f (Induced.family param N x) = Induced.family (f param) N (mapHk f s N x) := by
  cases N with
  | zero =>
    obtain ⟨r, rfl⟩ := Induced.eq_algebraMap_of_le_one (Nat.zero_le 1) x
    rw [mapHk_algebraMap, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      map_smul (Induced.family param 0), map_smul (Induced.family (f param) 0),
      Induced.family_one, Induced.family_one, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  | succ m =>
    exact ((Induced.trGen_congrParam _ _ _ m _).trans (Induced.trGen_mapRingHom f param m _)).symm

end LMOV.Configuration
