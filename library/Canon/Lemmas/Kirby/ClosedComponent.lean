/-
Closed components of diagrams leave the diagrams around them.
-/
import Canon.Kirby.CobordismCategory
import Canon.Lemmas.Kirby.SignatureBoundary

/-!
# Closed components

A diagram without ends that fills a hole of a larger diagram may be pushed out of it: the
crossings with the strands around it are natural, so up to 2-deformations it stands beside the
larger diagram with the empty diagram in the hole.

## Main results

* `Kirby.KirbyDiagram.Context.homMk_fill_closed`.
-/

open CategoryTheory MonoidalCategory

namespace Kirby

open KirbyDiagram KirbyTangleCat

/-- A separate closed component in a context stands beside the context. -/
theorem KirbyDiagram.Context.homMk_fill_closed {A B : ℕ} (T : Context 0 0 A B)
    (u : KirbyDiagram 0 0) :
    homMk (T.fill u) = homMk ((T.fill (KirbyDiagram.id 0)).tensor u) := by
  induction T with
  | hole => exact (homMk_sound (((TwoDeformation.comp_id _).symm.trans
      (TwoDeformation.zero_tensor u)).trans (.id_comp u))).symm
  | compBelow f T ih =>
    refine Eq.trans ?_ (homMk_sound (.trans (.tensor_congr (.refl _) (.symm (.id_comp u)))
      (.tensor_comp f (T.fill (KirbyDiagram.id 0)) (KirbyDiagram.id 0) u))).symm
    rw [Context.fill, homMk_comp, homMk_comp, ih]
    exact congrArg (· ≫ _) (homMk_sound (.symm (.tensor_zero f)))
  | compAbove T g ih =>
    refine Eq.trans ?_ (homMk_sound (.trans (.tensor_congr (.refl _) (.symm (.comp_id u)))
      (.tensor_comp (T.fill (KirbyDiagram.id 0)) g u (KirbyDiagram.id 0)))).symm
    rw [Context.fill, homMk_comp, homMk_comp, ih]
    exact congrArg (_ ≫ ·) (homMk_sound (.symm (.tensor_zero g)))
  | tensorLeft f T ih =>
    rw [Context.fill, ← tensorHom_homMk, ih, tensorHom_homMk]
    exact (homMk_sound (((TwoDeformation.comp_id _).symm.trans
      (TwoDeformation.tensor_assoc f (T.fill (KirbyDiagram.id 0)) u)).trans (.id_comp _))).symm
  | @tensorRight A B A' B' T g ih =>
    have hg : (homMk u ⊗ₘ homMk g) ≫ (λ_ (KirbyTangleCat.mk B')).hom =
        (λ_ (KirbyTangleCat.mk A')).hom ≫ (homMk g ⊗ₘ homMk u) := by
      have h := BraidedCategory.braiding_naturality (homMk u) (homMk g)
      erw [braiding_tensorUnit_left, braiding_tensorUnit_left] at h
      simp only [KirbyTangleCat.rightUnitor_eq, eqToIso.inv] at h
      erw [Category.comp_id, Category.comp_id] at h
      exact h
    have hg' : (homMk u ⊗ₘ homMk g) = eqToHom (congrArg KirbyTangleCat.mk (Nat.zero_add A')) ≫
        homMk (g.tensor u) ≫ eqToHom (congrArg KirbyTangleCat.mk (Nat.zero_add B').symm) := by
      rw [← Category.assoc]
      exact (comp_eqToHom_iff (congrArg KirbyTangleCat.mk (Nat.zero_add B')) _ _).1 hg
    rw [Context.fill, ← tensorHom_homMk, ih]
    have h := associator_naturality (homMk (T.fill (KirbyDiagram.id 0))) (homMk u) (homMk g)
    rw [hg'] at h
    have h' := associator_naturality (homMk (T.fill (KirbyDiagram.id 0))) (homMk g) (homMk u)
    simp only [KirbyTangleCat.associator_eq, eqToIso.hom, comp_eqToHom_iff, Category.assoc] at h h'
    refine h.trans (Eq.trans ?_ h'.symm)
    conv_lhs => rw [show homMk (T.fill (KirbyDiagram.id 0)) =
      𝟙 _ ≫ homMk (T.fill (KirbyDiagram.id 0)) ≫ 𝟙 _ by simp,
      ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom]
    simp only [KirbyTangleCat.id_tensorHom_eqToHom,
      Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    rfl

end Kirby
