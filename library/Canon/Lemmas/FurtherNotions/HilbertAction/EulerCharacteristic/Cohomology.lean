/-
The cohomology of the sheaves on the Hilbert schemes of points of the plane.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.EulerCharacteristic.SymmetricFunctions
import Canon.Lemmas.FurtherNotions.HilbertAction.GradedModules

/-!
# The cohomology of the sheaves on the Hilbert schemes

The affine open sets where a set of `n` monomials is a basis of `ℂ[x, y] / I` cover the Hilbert
scheme of `n` points of the plane, and finitely many of them suffice.  The alternating Čech complex
of this cover gives the cohomology of a coherent sheaf.  It is a graded module over the functions
that come from the symmetric product.

## Main definitions

* `Supplements.HilbertKTheory.cohomology i F`: the `i`-th cohomology of `F`.
-/

noncomputable section

open CategoryTheory

namespace Supplements.HilbertKTheory

open Functions Site GradedModule Degree

variable {n : ℕ} {S T U : Finset (Frame n)}

theorem image_card_frames (hS : S.Nonempty) : (S.image Subtype.val).image Finset.card = {n} := by
  rw [Finset.image_image]
  refine Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨hS.image _, fun k hk => ?_⟩
  obtain ⟨B, -, rfl⟩ := Finset.mem_image.1 hk
  exact (Finset.mem_powersetCard.1 B.2).2

/-- The affine open set where the members of `S` are bases, with a degree. -/
abbrev frameSite (S : Finset (Frame n)) (hS : S.Nonempty) (w : ℤ × ℤ) : Site {n} :=
  .mk (S.image Subtype.val) (image_card_frames hS) w

/-- A function from the base on a smaller open set. -/
def frameHom (hS : S.Nonempty) (hT : T.Nonempty) (h : S ⊆ T) {v w : Degree (basePiece n)}
    (f : v ⟶ w) : frameSite S hS v.val ⟶ frameSite T hT w.val :=
  Hom.mk (Finset.image_subset_image h) (baseHom _ (elt f))
    (baseHom_mem_piece (image_card_frames hT) (elt_mem f))

theorem frameHom_id (hS : S.Nonempty) (v : Degree (basePiece n)) :
    frameHom hS hS (subset_refl S) (𝟙 v) = 𝟙 _ :=
  Site.hom_ext (map_one _)

theorem frameHom_comp (hS : S.Nonempty) (hT : T.Nonempty) (hU : U.Nonempty) (h : S ⊆ T)
    (h' : T ⊆ U) {u v w : Degree (basePiece n)} (f : u ⟶ v) (g : v ⟶ w) :
    frameHom hS hU (h.trans h') (f ≫ g) = frameHom hS hT h f ≫ frameHom hT hU h' g :=
  Site.hom_ext <| (map_mul _ _ _).trans <| congr_arg (· * _)
    (res_baseHom _ (image_card_frames hT) (image_card_frames hU) _).symm

open scoped Classical in
/-- The sections of `F` over the intersections of the cover; the empty intersection does not enter
the Čech complex and has the value zero. -/
def frameSystem (F : Site {n} ⥤ ModuleCat.{0} ℂ) :
    Finset (Frame n) ⥤ Degree (basePiece n) ⥤ ModuleCat.{0} ℂ :=
  Functor.curry.obj
    { obj p := ModuleCat.of ℂ (∀ hS : PLift p.1.Nonempty, F.obj (frameSite p.1 hS.down p.2.val))
      map {p p'} f := ModuleCat.ofHom <| LinearMap.pi fun hT =>
        if hS : p.1.Nonempty then
          (F.map (frameHom hS hT.down (leOfHom f.1) f.2)).hom ∘ₗ LinearMap.proj ⟨hS⟩
        else 0
      map_id p := ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun hS => by
        simp [hS.down, frameHom_id]
      map_comp {p p' p''} f g := ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun hU => by
        by_cases hS : p.1.Nonempty
        · have hT := hS.mono (leOfHom f.1)
          simp [hS, hT, frameHom_comp hS hT hU.down (leOfHom f.1) (leOfHom g.1)]
        · by_cases hT : p'.1.Nonempty <;> simp [hS, hT] }

/-- The cohomology of `F`, with its parts of each degree. -/
def cohomology (i : ℕ) (F : Site {n} ⥤ ModuleCat.{0} ℂ) : Degree (basePiece n) ⥤ ModuleCat.{0} ℂ :=
  letI := frameOrder n
  (FinsetComplex.complex (frameSystem F)).homology i

end Supplements.HilbertKTheory

end
