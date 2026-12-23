/-
Deformation retractions from operators of degree one.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Homotopy

/-!
# Deformation retractions from operators of degree one

Let `i : B ⟶ M` be a map of complexes in non-negative degrees with a linear left inverse `p` in each
degree, and let `S` be an operator of degree one on `M` that vanishes on the image of `i`.  If
`d S + S d + i p` is bijective, then `B` is a deformation retract of `M`.  Neither `p` nor `S` has
to be compatible with the differentials, and no module has to be projective.

## Main results

* `FurtherProofs.BlobAction.exists_retraction_of_bijective`.
-/

open CategoryTheory

universe u

noncomputable section

namespace FurtherProofs.BlobAction

variable {R : Type u} [CommRing R] {B M : ChainComplex (ModuleCat.{u} R) ℕ}

/-- A deformation retraction from an operator of degree one that is a contraction modulo `B`, up to
an automorphism. -/
theorem exists_retraction_of_bijective (i : B ⟶ M) (p : ∀ n, M.X n →ₗ[R] B.X n)
    (hp : ∀ n b, p n (i.f n b) = b) (S : ∀ n, M.X n →ₗ[R] M.X (n + 1))
    (hS : ∀ n b, S n (i.f n b) = 0) (φ : ∀ n, M.X n ≃ₗ[R] M.X n)
    (h₀ : ∀ x, φ 0 x = (M.d 1 0).hom (S 0 x) + i.f 0 (p 0 x))
    (hφ : ∀ n x, φ (n + 1) x = (M.d (n + 2) (n + 1)).hom (S (n + 1) x) +
      S n ((M.d (n + 1) n).hom x) + i.f (n + 1) (p (n + 1) x)) :
    ∃ r : M ⟶ B, i ≫ r = 𝟙 B ∧ Nonempty (Homotopy (r ≫ i) (𝟙 M)) := by
  have hd : ∀ (m n : ℕ) b, (M.d m n).hom (i.f m b) = i.f n ((B.d m n).hom b) := fun m n b =>
    congr(ModuleCat.Hom.hom $(i.comm m n) b)
  have hdd : ∀ (l m n : ℕ) x, (M.d m n).hom ((M.d l m).hom x) = 0 := fun l m n x =>
    congr(ModuleCat.Hom.hom $(M.d_comp_d l m n) x)
  have hinj : ∀ n, Function.Injective (i.f n).hom := fun n => Function.LeftInverse.injective (hp n)
  -- the automorphism is the identity on the image
  have hφi : ∀ n b, φ n (i.f n b) = i.f n b := by
    rintro (_ | n) b
    · rw [h₀, hS, map_zero, zero_add, hp]
    · rw [hφ, hS, map_zero, zero_add, hd, hS, zero_add, hp]
  let h : ∀ n, M.X n →ₗ[R] M.X (n + 1) := fun n => (φ (n + 1)).symm.toLinearMap ∘ₗ S n
  have hφh : ∀ n x, φ (n + 1) (h n x) = S n x := fun n x => (φ (n + 1)).apply_symm_apply _
  have hhi : ∀ n b, h n (i.f n b) = 0 := fun n b => by
    show (φ (n + 1)).symm (S n (i.f n b)) = 0
    rw [hS, map_zero]
  let r : ∀ n, M.X n →ₗ[R] B.X n := fun n =>
    p n + (B.d (n + 1) n).hom ∘ₗ p (n + 1) ∘ₗ h n - p n ∘ₗ (M.d (n + 1) n).hom ∘ₗ h n
  have hr : ∀ n x, r n x = p n x + (B.d (n + 1) n).hom (p (n + 1) (h n x)) -
    p n ((M.d (n + 1) n).hom (h n x)) := fun _ _ => rfl
  -- the differential of the image under the automorphism
  have key : ∀ n x, φ n ((M.d (n + 1) n).hom (h n x)) = (M.d (n + 1) n).hom (S n x) -
      i.f n ((B.d (n + 1) n).hom (p (n + 1) (h n x))) +
        i.f n (p n ((M.d (n + 1) n).hom (h n x))) := fun n x => by
    have e := congrArg (M.d (n + 1) n).hom (hφ n (h n x))
    rw [hφh, map_add, map_add, hdd, zero_add, hd] at e
    rw [e, add_sub_cancel_right]
    rcases n with _ | n
    · rw [h₀]
    · rw [hφ, hdd, map_zero, add_zero]
  have hir₀ : ∀ x, i.f 0 (r 0 x) = x - (M.d 1 0).hom (h 0 x) := fun x => by
    apply (φ 0).injective
    rw [hφi, map_sub, key, h₀, hr, map_sub, map_add]
    abel
  have hir : ∀ n x, i.f (n + 1) (r (n + 1) x) = x - (M.d (n + 2) (n + 1)).hom (h (n + 1) x) -
      h n ((M.d (n + 1) n).hom x) := fun n x => by
    apply (φ (n + 1)).injective
    rw [hφi, map_sub, map_sub, key, hφ, hr, map_sub, map_add, hφh]
    abel
  refine ⟨ChainComplex.ofHom (fun n => ModuleCat.ofHom (r n)) fun n => ?_, ?_, ⟨?_⟩⟩
  · ext x
    apply hinj n
    show i.f n ((B.d (n + 1) n).hom (r (n + 1) x)) = i.f n (r n ((M.d (n + 1) n).hom x))
    rw [← hd, hir, map_sub, map_sub, hdd, sub_zero]
    rcases n with _ | n
    · rw [hir₀]
    · rw [hir, hdd, map_zero, sub_zero]
  · ext n b
    apply hinj n
    show i.f n (r n (i.f n b)) = i.f n b
    rcases n with _ | n
    · rw [hir₀, hhi, map_zero, sub_zero]
    · rw [hir, hhi, map_zero, sub_zero, hd, hhi, sub_zero]
  refine
    { hom := fun p q => if e : q = p + 1 then
        ModuleCat.ofHom (-h p) ≫ eqToHom (by rw [e]) else 0
      zero := fun p q e => dif_neg fun hq => e (by simp [hq])
      comm := fun n => ?_ }
  rcases n with _ | n
  · rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, dif_pos rfl, eqToHom_refl,
      Category.comp_id]
    ext x
    refine (hir₀ x).trans ?_
    show _ = 0 + (M.d 1 0).hom (-(h 0 x)) + x
    rw [map_neg]
    abel
  · rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, dif_pos rfl, dif_pos rfl]
    simp only [eqToHom_refl, Category.comp_id]
    ext x
    refine (hir n x).trans ?_
    show _ = -(h n ((M.d (n + 1) n).hom x)) + (M.d (n + 2) (n + 1)).hom (-(h (n + 1) x)) + x
    rw [map_neg]
    abel

end FurtherProofs.BlobAction

end
