import Canon.Lemmas.HigherCat.RigidifiedHoPullback
import Canon.Lemmas.InfinityCat.PathFibreProduct.RelativeComponents
import Canon.Lemmas.HigherCat.LoopClasses

/-!
# Lifting at one point of a fibre product by paths

At a point of a fibre product by paths of `f : X ⟶ V` and `g : U ⟶ V` the second projection is
onto on the components of relative fibres when `f` is at the first projection of the point, and
conversely when `g` is onto at the second.

## Main results

* `LanglandsSpectral.surjective_relFibre_snd`
* `LanglandsSpectral.surjective_relFibre_of_snd`
-/

universe u

open CategoryTheory Limits Simplicial Opposite HigherCat InfinityCat

noncomputable section

namespace LanglandsSpectral

/-- The second projection of a homotopy fibre product is onto on components when the first leg
is. -/
theorem surjective_mapπ₀_hoPullback_snd {A B C : SSet.{u}} [SSet.KanComplex C] {a : A ⟶ C}
    {b : B ⟶ C} (ha : Function.Surjective (SSet.mapπ₀ a)) :
    Function.Surjective (SSet.mapπ₀ (hoPullback.snd a b)) := by
  intro s
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective s
  obtain ⟨r, hr⟩ := ha (SSet.π₀.mk (b.app _ y))
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective r
  rw [SSet.mapπ₀_mk] at hr
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq C hr
  obtain ⟨v, -, hy, -⟩ := exists_pathClass_eq (a := a) (b := b) (x := x) (y := y) (edgeHom e)
  exact ⟨SSet.π₀.mk v, (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk hy)⟩

/-- The first leg of a homotopy fibre product is onto on components when the second projection
and the second leg are. -/
theorem surjective_mapπ₀_of_hoPullback_snd {A B C : SSet.{u}} {a : A ⟶ C} {b : B ⟶ C}
    (hs : Function.Surjective (SSet.mapπ₀ (hoPullback.snd a b)))
    (hb : Function.Surjective (SSet.mapπ₀ b)) : Function.Surjective (SSet.mapπ₀ a) := by
  intro s
  obtain ⟨t, rfl⟩ := hb s
  obtain ⟨r, rfl⟩ := hs t
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective r
  refine ⟨SSet.mapπ₀ (hoPullback.fst a b) (SSet.π₀.mk v), ?_⟩
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  exact π₀_mk_fst_eq_snd a b v

variable {B K : SSet.{u}} {p : K ⟶ B} {b : B _⦋0⦌} {v : K _⦋0⦌} (hv : p.app _ v = b)
  {X U V : Over B} {f : X ⟶ V} {g : U ⟶ V}
  {x : Δ[0] ⟶ pullback (pathFibreProduct f g).hom (SSet.const (X := Δ[0]) b)}
  (hX : SSet.leftFibrations X.hom) (hU : SSet.leftFibrations U.hom)
  (hV : SSet.leftFibrations V.hom)

include hX hU hV

/-- **The second projection lifts where the first map does.** -/
theorem surjective_relFibre_snd
    (hf : Function.Surjective (SSet.mapπ₀ (relFibre.map hv
      (x ≫ SSet.overFibreMap (pathFibreProduct.fst f g) b) f))) :
    Function.Surjective
      (SSet.mapπ₀ (relFibre.map hv x (pathFibreProduct.snd f g))) := by
  let x₁ := x ≫ SSet.overFibreMap (pathFibreProduct.fst f g) b
  let x₂ := x ≫ SSet.overFibreMap (pathFibreProduct.snd f g) b
  obtain ⟨τ, hτ, e, he, -, hsnd⟩ :=
    pathFibreProduct.exists_relFibreHoPullback_transport (p := p) (v := v) hv (x := x) (x₁ := x₁)
      (x₂ := x₂) rfl rfl hX hU hV (f := f) (g := g) rfl rfl
  have := relFibre.kanComplex hv (x₂ ≫ SSet.overFibreMap g b) hV
  have h := (surjective_mapπ₀_hoPullback_snd (a := relFibre.mapTo hv f rfl ≫ τ)
    (b := relFibre.mapTo hv g rfl) (fun s => ?_)).comp he.bijective_mapπ₀.2
  · intro s
    obtain ⟨t, rfl⟩ := h s
    exact ⟨t, ((congrArg (fun m => SSet.mapπ₀ m t) hsnd.symm).trans
      (SSet.mapπ₀_comp_apply _ _ t))⟩
  · obtain ⟨s', rfl⟩ := hτ.bijective_mapπ₀.2 s
    obtain ⟨t, rfl⟩ := hf s'
    exact ⟨t, SSet.mapπ₀_comp_apply _ _ t⟩

/-- **The first map lifts where the second projection and the second map do.** -/
theorem surjective_relFibre_of_snd
    (hs : Function.Surjective
      (SSet.mapπ₀ (relFibre.map hv x (pathFibreProduct.snd f g))))
    (hg : Function.Surjective (SSet.mapπ₀ (relFibre.map hv
      (x ≫ SSet.overFibreMap (pathFibreProduct.snd f g) b) g))) :
    Function.Surjective (SSet.mapπ₀ (relFibre.map hv
      (x ≫ SSet.overFibreMap (pathFibreProduct.fst f g) b) f)) := by
  let x₁ := x ≫ SSet.overFibreMap (pathFibreProduct.fst f g) b
  let x₂ := x ≫ SSet.overFibreMap (pathFibreProduct.snd f g) b
  obtain ⟨τ, hτ, e, he, -, hsnd⟩ :=
    pathFibreProduct.exists_relFibreHoPullback_transport (p := p) (v := v) hv (x := x) (x₁ := x₁)
      (x₂ := x₂) rfl rfl hX hU hV (f := f) (g := g) rfl rfl
  have h := surjective_mapπ₀_of_hoPullback_snd (a := relFibre.mapTo hv f rfl ≫ τ)
    (b := relFibre.mapTo hv g rfl) (fun s => ?_) hg
  · intro s
    obtain ⟨t, ht⟩ := h (SSet.mapπ₀ τ s)
    exact ⟨t, hτ.bijective_mapπ₀.1 ((SSet.mapπ₀_comp_apply _ _ t).symm.trans ht)⟩
  · obtain ⟨t, rfl⟩ := hs s
    exact ⟨SSet.mapπ₀ e t, ((SSet.mapπ₀_comp_apply _ _ t).symm.trans
      (congrArg (fun m => SSet.mapπ₀ m t) hsnd))⟩

end LanglandsSpectral

end
