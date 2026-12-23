import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Chains over a change of the base category

Let `G : B' ⥤ B` be faithful and injective on objects and let `L : E' ⥤ E` lie over it.  If every
object of `E` over the image of `G` comes from exactly one of `E'` and every arrow between two of
them over the image of `G` comes from one of `E'`, then the nerve of `E'` is the fibre product of
the nerves, and so are their base changes.

## Main results

* `LanglandsTheory.RanTuples.isPullback_nerveMap`: the fibre product of nerves.
* `LanglandsTheory.RanTuples.chainsLift`, `LanglandsTheory.RanTuples.isPullback_chainsLift`: the map of
  base changes and its square.
-/

universe w v

open CategoryTheory Limits Opposite Simplicial

noncomputable section

namespace LanglandsTheory.RanTuples

variable {B B' E E' : Type w} [Category.{v} B] [Category.{v} B'] [Category.{v} E] [Category.{v} E']
  {G : B' ⥤ B} {p : E ⥤ B} {p' : E' ⥤ B'} {L : E' ⥤ E}

/-- The nerve of a category over a subcategory of the base is the fibre product of nerves. -/
theorem isPullback_nerveMap [G.Faithful] [p.Faithful] (h : L ⋙ p = p' ⋙ G)
    (hG : Function.Injective G.obj) (hL : Function.Injective L.obj)
    (hobj : ∀ (e : E) (b : B'), p.obj e = G.obj b → ∃ a, L.obj a = e)
    (hmap : ∀ (a b : E') (g : p'.obj a ⟶ p'.obj b) (f : L.obj a ⟶ L.obj b),
      p.map f = eqToHom (Functor.congr_obj h a) ≫ G.map g ≫
          eqToHom (Functor.congr_obj h b).symm →
        ∃ t : a ⟶ b, p'.map t = g) [p'.Faithful] :
    IsPullback (nerveMap L) (nerveMap p') (nerveMap p) (nerveMap G) := by
  refine IsPullback.of_forall_isPullback_app fun n => (Types.isPullback_iff _ _ _ _).2
    ⟨?_, ?_, ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun c => ?_
    exact congrArg (fun F => (c : ComposableArrows E' _) ⋙ F) h
  · rintro (c : ComposableArrows E' _) (c' : ComposableArrows E' _) ⟨h₁, h₂⟩
    have h₁' : c ⋙ L = c' ⋙ L := h₁
    have h₂' : c ⋙ p' = c' ⋙ p' := h₂
    refine CategoryTheory.Functor.ext (fun i => hL (Functor.congr_obj h₁' i)) fun i j f =>
      p'.map_injective ?_
    simpa [eqToHom_map] using Functor.congr_hom h₂' f
  · intro (c : ComposableArrows E _) (d : ComposableArrows B' _) hcd
    have hcd' : c ⋙ p = d ⋙ G := hcd
    choose a ha using fun i => hobj (c.obj i) (d.obj i) (Functor.congr_obj hcd' i)
    have hd : ∀ i, p'.obj (a i) = d.obj i := fun i => hG <| by
      rw [← Functor.comp_obj, ← Functor.congr_obj h, Functor.comp_obj, ha]
      exact Functor.congr_obj hcd' i
    have key : ∀ {i j} (f : i ⟶ j), ∃ t : a i ⟶ a j,
        p'.map t = eqToHom (hd i) ≫ d.map f ≫ eqToHom (hd j).symm := by
      intro i j f
      refine hmap _ _ _ (eqToHom (ha i) ≫ c.map f ≫ eqToHom (ha j).symm) ?_
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
        show p.map (c.map f) = _ from Functor.congr_hom hcd' f]
      simp [eqToHom_map]
    choose t ht using @key
    let c' : ComposableArrows E' _ :=
      { obj := a
        map := fun f => t f
        map_id := fun i => p'.map_injective (by simp [ht])
        map_comp := fun f g => p'.map_injective (by simp [ht]) }
    refine ⟨c', ?_, CategoryTheory.Functor.ext hd fun i j f => ht f⟩
    refine CategoryTheory.Functor.ext ha fun i j f => p.map_injective ?_
    have e := Functor.congr_hom h (t f)
    dsimp at e
    change p.map (L.map (t f)) = _
    have e' : p.map (c.map f) = _ := Functor.congr_hom hcd' f
    simp [e, ht, e', eqToHom_map]
    erw [eqToHom_map]
    simp
    rfl

variable {S S' : SSet.{max v w}} {c : S' ⟶ S} {r : S ⟶ nerve B} {r' : S' ⟶ nerve B'}

/-- The map of the base changes of the nerves. -/
def chainsLift (hr : c ≫ r = r' ≫ nerveMap G) (h : L ⋙ p = p' ⋙ G) :
    pullback r' (nerveMap p') ⟶ pullback r (nerveMap p) :=
  pullback.lift (pullback.fst _ _ ≫ c) (pullback.snd _ _ ≫ nerveMap L) (by
    rw [Category.assoc, hr, pullback.condition_assoc, Category.assoc]
    refine congrArg (pullback.snd r' (nerveMap p') ≫ ·) ?_
    ext n z
    exact congrArg (fun F => (z : ComposableArrows E' _) ⋙ F) h.symm)

/-- When the nerves form a fibre product, so do their base changes. -/
theorem isPullback_chainsLift (hr : c ≫ r = r' ≫ nerveMap G) (h : L ⋙ p = p' ⋙ G)
    (hn : IsPullback (nerveMap L) (nerveMap p') (nerveMap p) (nerveMap G)) :
    IsPullback (chainsLift hr h) (pullback.fst r' (nerveMap p')) (pullback.fst r (nerveMap p))
      c := by
  refine IsPullback.of_right (h₁₂ := pullback.snd r (nerveMap p)) (v₁₃ := nerveMap p) ?_
    (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback r (nerveMap p)).flip
  rw [chainsLift, pullback.lift_snd, hr]
  exact (IsPullback.of_hasPullback r' (nerveMap p')).flip.paste_horiz hn

end LanglandsTheory.RanTuples

end
