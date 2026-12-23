/-
Layered A2 webs as framed tangles with a row of vertices.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersCaps
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersRow

/-!
# Layered webs as framed tangles with a row of vertices

The morphism of a layered web in a linear category with framed tangles and vertices is that of one
framed tangle next to a row of new vertices, the same for all categories.

## Main definitions

* `FurtherTheorems.SLnInjective.webSigns`, `FurtherTheorems.SLnInjective.webTangle`: the vertices and the
  framed tangle of a layered web.

## Main results

* `FurtherTheorems.SLnInjective.WebFunctor.row_comp_map_eq_run`: the morphism of a layered web.
-/

open CategoryTheory TangleB Skein.A2Layers

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {m s t : List Bool}

/-- The vertices of a layer. -/
def layerSigns : Kind → List Bool
  | .vert x => [!x]
  | _ => []

/-- The framed tangle of a layer, from the word above it and the edges of its vertex to the word
below it. -/
def layerTangle (k : Kind) (a b : List Bool) (hs : s = a ++ k.cod ++ b)
    (ht : t = a ++ k.dom ++ b) : FT.of (s ++ fans 3 (layerSigns k)) ⟶ FT.of t :=
  match k with
  | .cup x => put (FramedHom.cap' x : FT.of [x, !x] ⟶ FT.of []) a b
      ((List.append_nil s).trans hs) ht
  | .cap x => put (FramedHom.cup x : FT.of [] ⟶ FT.of [x, !x]) a b
      ((List.append_nil s).trans hs) ht
  | .vert x =>
    put (put (front [x, x, x] b) a [] (by simp [hs, Kind.cod] : s = _)
        (rfl : a ++ (b ++ [x, x, x]) ++ [] = _)) [] [!x, !x, !x] rfl rfl ≫
      put (threeCaps x) t [] (by simp [ht, Kind.dom]) (by simp)

/-- The vertices of a list of layers. -/
def webSigns : List Layer → List Bool
  | [] => []
  | k :: l => webSigns l ++ layerSigns k.2

/-- A layer that fits. -/
theorem act_eq_some {k : Layer} (h : act t k = some m) :
    (t.take k.1).length = k.1 ∧ m = t.take k.1 ++ k.2.cod ++ t.drop (k.1 + k.2.dom.length) ∧
      t = t.take k.1 ++ k.2.dom ++ t.drop (k.1 + k.2.dom.length) := by
  obtain ⟨u, v, hu, rfl, rfl⟩ := exists_of_act h
  simp [← hu]

/-- The framed tangle of a list of layers, from the word above it and the edges of its vertices to
the word below it. -/
def webTangle : (l : List Layer) → (t s : List Bool) → exec t l = some s →
    (FT.of (s ++ fans 3 (webSigns l)) ⟶ FT.of t)
  | [], _, _, h => eqToHom (congrArg FT.of ((List.append_nil _).trans (Option.some.inj h).symm))
  | k :: l, t, s, h =>
    have h' := Option.bind_eq_some_iff.1 h
    put (webTangle l (t.take k.1 ++ k.2.cod ++ t.drop (k.1 + k.2.dom.length)) s
        ((act_eq_some h'.choose_spec.1).2.1 ▸ h'.choose_spec.2)) [] (fans 3 (layerSigns k.2))
        (by simp [webSigns, fans]) rfl ≫
      layerTangle k.2 _ _ rfl (act_eq_some h'.choose_spec.1).2.2

namespace WebFunctor

variable {R : Type*} [CommRing R] {p : Rˣ} {A : Type*} [Category A] [Preadditive A] [Linear R A]
  (F : WebFunctor p A)

/-- The morphism of a layer. -/
theorem lay_eq_row_comp_map (k : Kind) (a b : List Bool) (hs : s = a ++ k.cod ++ b)
    (ht : t = a ++ k.dom ++ b) :
    F.lay k a b hs ht = F.row (layerSigns k) s _ rfl ≫ F.map (layerTangle k a b hs ht) := by
  match k with
  | .cup x =>
    exact (congrArg F.map (eqToHom_put (congrArg FT.of (List.append_nil s).symm) _
      ((List.append_nil s).trans hs) ht).symm).trans (F.map_comp _ _)
  | .cap x =>
    exact (congrArg F.map (eqToHom_put (congrArg FT.of (List.append_nil s).symm) _
      ((List.append_nil s).trans hs) ht).symm).trans (F.map_comp _ _)
  | .vert x =>
    refine (Category.assoc ..).symm.trans ((congrArg (· ≫ _)
      (F.create_natural (!x) (rfl : s ++ [!x, !x, !x] = _) rfl _)).trans ?_)
    refine (Category.assoc ..).trans (congrArg₂ (· ≫ ·) (F.singleton_row ..).symm ?_)
    exact (F.map_comp _ _).symm

/-- **A layered web is a framed tangle with a row of vertices.** -/
theorem row_comp_map_eq_run {l : List Layer} (h : exec t l = some s) :
    F.run l t s = F.row (webSigns l) s _ rfl ≫ F.map (webTangle l t s h) := by
  induction l generalizing t with
  | nil =>
    obtain rfl : t = s := Option.some.inj h
    have e : FT.of t = FT.of (t ++ fans 3 []) := congrArg FT.of (List.append_nil t).symm
    have h₁ : F.map (eqToHom e) ≫ F.map (eqToHom e.symm) = 𝟙 (F.obj t) := by
      rw [← F.map_comp, eqToHom_trans, eqToHom_refl, F.map_id]
    exact (F.nil_run t).trans h₁.symm
  | cons k l ih =>
    have h' := Option.bind_eq_some_iff.1 h
    obtain ⟨e₁, e₂, e₃⟩ := act_eq_some h'.choose_spec.1
    have hm := h'.choose_spec.1
    rw [e₂] at hm
    have hl : exec (t.take k.1 ++ k.2.cod ++ t.drop (k.1 + k.2.dom.length)) l = some s :=
      e₂ ▸ h'.choose_spec.2
    have h₁ := F.layer_eq k.2 (t.take k.1) (t.drop (k.1 + k.2.dom.length)) rfl e₃
    rw [e₁] at h₁
    rw [F.cons_run hm, ih hl]
    have h₂ : s ++ fans 3 (webSigns l ++ layerSigns k.2) =
        s ++ fans 3 (webSigns l) ++ fans 3 (layerSigns k.2) := by simp [fans]
    refine (congrArg (_ ≫ ·) (h₁.trans (F.lay_eq_row_comp_map ..))).trans ?_
    rw [Category.assoc, ← Category.assoc (F.map _), F.map_comp_row _ _ h₂ rfl, Category.assoc,
      ← Category.assoc, ← F.append_row _ _ rfl, ← F.map_comp]
    rfl

end WebFunctor

end FurtherTheorems.SLnInjective
