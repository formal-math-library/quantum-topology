/-
Spans of weak equivalences carry Morita contexts to Morita contexts.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Pull
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Determined
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Completion
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Contraction
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.AdjointDuals
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.CentralLift

/-!
# Morita contexts along spans

Two linear Gray categories with central functors are compared by a span of weak equivalences of
linear Gray categories.  If the central functors agree at one object, both are Morita contexts as
soon as one is.

## Main results

* `InvertibleContext.of_span`: Morita contexts along spans.
* `InvertibleContext.of_products`: the same if the target consists of images and of products
  through one object.
-/

universe w u

open CategoryTheory HigherFusion TensorCat
open LinearGrayCat.Functor (IsWeakEquivalence)
open ShortProofs.HigherFusion (InvertibleContext)

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k] {n : ℕ} {X Y : CentralCat.{u, u} k (Fin (n + 1)) (SuperVec k).1}

/-- **Spans of weak equivalences carry Morita contexts to Morita contexts** if the central functors
agree at one object. -/
theorem InvertibleContext.of_span (hX : InvertibleContext k X)
    {R : LinearGrayCat.{u, u} k (Fin (n + 1))} {Φ : R ⟶ X.toGrayCat} (hΦ : IsWeakEquivalence Φ)
    {Ψ : R ⟶ Y.toGrayCat} (hΨ : IsWeakEquivalence Ψ) (hR : R.HasDuals) (hY : Y.toGrayCat.HasDuals)
    (hY' : ∀ {i j} (x y : Y.toGrayCat.hom i j), IsLocallyFinite x y) (o : Fin (n + 1))
    {z : CentralCat.{u, u} k (Fin 1) (SuperVec k).1} (θ : X.reindex (fun _ => o) ⟶ z)
    (hθ : IsWeakEquivalence θ.functor) (η : Y.reindex (fun _ => o) ⟶ z)
    (h : (LinearGrayCat.reindexFunctor fun _ => o).map Φ ≫ θ.functor =
      (LinearGrayCat.reindexFunctor fun _ => o).map Ψ ≫ η.functor) : InvertibleContext k Y := by
  have h₁ : InvertibleContext k (CentralCat.mk R (pulledCentral hΦ)) :=
    InvertibleContext.of_isWeakEquivalence hX (pulledHom hΦ) hΦ hR
  have h₀ : IsWeakEquivalence ((LinearGrayCat.reindexFunctor fun _ : Fin 1 => o).map Φ) :=
    ⟨fun _ _ => hΦ.isEquivalence o o, fun _ _ => hΦ.generates o o⟩
  obtain ⟨⟨F, c⟩, hF, -⟩ := Cells.exists_lift
    (CentralCat.reindexHom (fun _ : Fin 1 => o) (pulledHom hΦ) ≫ θ) (h₀.comp hθ).isEquivalence
    (CentralCat.reindexHom (fun _ => o) (pulledHom hΨ) ≫ η)
    (𝟙 (R.reindex fun _ => o)) ((Category.id_comp _).trans h)
  obtain rfl : F = _ := hF
  let Y' : CentralCat.{u, u} k (Fin (n + 1)) (SuperVec k).1 := CentralCat.mk R (pulledCentral hΨ)
  let e : Y'.central.fn o ⋙ LinearGrayCat.Functor.endMap (𝟙 R) o ≅ Y'.central.fn o :=
    CategoryTheory.Functor.rightUnitor _
  let f : Y'.central.fn o ⋙ LinearGrayCat.Functor.endMap (𝟙 R) o ≅ (pulledCentral hΦ).fn o :=
    c.iso 0
  have : NatTrans.IsMonoidal e.hom := CentralCat.id_isMonoidal Y' o
  have : NatTrans.IsMonoidal f.hom := c.isMonoidal 0
  obtain ⟨Θ, hΘ, -⟩ := Cells.exists_hom_of_iso h₁ Y'.central o (e.symm ≪≫ f)
    (inferInstanceAs (NatTrans.IsMonoidal (e.inv ≫ f.hom)))
  have h₂ : InvertibleContext k Y' := InvertibleContext.of_isWeakEquivalence h₁ Θ
    (hΘ ▸ LinearGrayCat.Functor.isWeakEquivalence_id R) hR
  exact InvertibleContext.of_isWeakEquivalence_source h₂ (pulledHom hΨ) hΨ
    (fun _ _ x y => (hY' x y).1) (fun f => (hY' _ _).2 f) hY

/-- Strict 2-functors that are equivalences on 1-morphisms reflect local finiteness. -/
theorem IsLocallyFinite.of_map {k : Type w} [Field k] {B C : LinearTwoCat.{w, u} k} {F : B → C}
    (Φ : LinearTwoFun B C F) (hΦ : ∀ a b, (Φ.map a b).IsEquivalence) {a b : B}
    (h : IsLocallyFinite (F a) (F b)) : IsLocallyFinite a b := by
  obtain ⟨_, _⟩ := Φ.linear a b
  have := hΦ a b
  let e := (Φ.map a b).asEquivalence
  have : e.functor.Additive := inferInstanceAs (Φ.map a b).Additive
  have : e.functor.Linear k := inferInstanceAs ((Φ.map a b).Linear k)
  exact ⟨isFiniteSemisimple_of_isEquivalence e.inverse h.1,
    fun f => hasAdjoints_of_map Φ hΦ (h.2 _)⟩

/-- **Spans carry Morita contexts to Morita contexts** if they agree at one object and all objects
of the target are images or products through this object. -/
theorem InvertibleContext.of_products (hX : InvertibleContext k X)
    {R : LinearGrayCat.{u, u} k (Fin (n + 1))} {Φ : R ⟶ X.toGrayCat} (hΦ : IsWeakEquivalence Φ)
    (hR : R.HasDuals) (Ψ : R ⟶ Y.toGrayCat) (o : Fin (n + 1)) {z : BimoduleContext k 0}
    (θ : X.reindex (fun _ => o) ⟶ z.toCentralCat) (hθ : IsWeakEquivalence θ.functor)
    (η : Y.reindex (fun _ => o) ⟶ z.toCentralCat) (hη : IsWeakEquivalence η.functor)
    (hη' : Function.Surjective (η.functor.obj 0 0))
    (h : (LinearGrayCat.reindexFunctor fun _ => o).map Φ ≫ θ.functor =
      (LinearGrayCat.reindexFunctor fun _ => o).map Ψ ≫ η.functor)
    (hY : ∀ {i j} (y : Y.toGrayCat.hom i j), (∃ a, Ψ.obj i j a = y) ∨
      ∃ (a : R.hom i o) (r : Y.toGrayCat.hom o o) (b : R.hom o j),
        Y.toGrayCat.tensor (Ψ.obj i o a) (Y.toGrayCat.tensor r (Ψ.obj o j b)) = y) :
    InvertibleContext k Y := by
  have h₁ : InvertibleContext k (CentralCat.mk R (pulledCentral hΦ)) :=
    InvertibleContext.of_isWeakEquivalence hX (pulledHom hΦ) hΦ hR
  have h₀ : IsWeakEquivalence ((LinearGrayCat.reindexFunctor fun _ : Fin 1 => o).map Φ) :=
    ⟨fun _ _ => hΦ.isEquivalence o o, fun _ _ => hΦ.generates o o⟩
  have h₂ : IsWeakEquivalence ((LinearGrayCat.reindexFunctor fun _ : Fin 1 => o).map Ψ) :=
    isWeakEquivalence_of_comp_right hη (h ▸ h₀.comp hθ)
  have h₃ := isEquivalence_map_of_corner h₁ Ψ o (h₂.isEquivalence 0 0)
  have h₄ (x : z.toCentralCat.toGrayCat.hom 0 0) : ∃ r : Y.toGrayCat.hom o o,
      η.functor.obj 0 0 r = x := hη' x
  obtain ⟨h₅, h₆⟩ := isLocallyFinite_of_products Ψ h₃ hR
    (fun x y => ⟨h₁.isFiniteSemisimple _ _ x y, fun f => h₁.hasAdjoints f⟩) (o := o) (fun r => by
      obtain ⟨⟨x, hx⟩, y, hy⟩ := z.isInvertible.hasDuals (η.functor.obj 0 0 r)
      obtain ⟨s, rfl⟩ := h₄ x
      obtain ⟨t, rfl⟩ := h₄ y
      exact ⟨⟨s, isDualPair_of_map η.functor hη.isEquivalence hx⟩, t,
        isDualPair_of_map η.functor hη.isEquivalence hy⟩)
    (fun r s => IsLocallyFinite.of_map (η.functor.fn 0 0) (hη.isEquivalence 0 0)
      ⟨z.isInvertible.isFiniteSemisimple _ _ _ _, fun f => z.isInvertible.hasAdjoints f⟩) hY
  refine of_span hX hΦ ⟨h₃, fun i j y => ?_⟩ hR h₅ h₆ o θ hθ η h
  obtain ⟨a, rfl⟩ | ⟨a, r, b, rfl⟩ := hY y
  · exact ⟨1, fun _ => a, fun _ => 𝟙 _, fun _ => 𝟙 _, fun _ => (Bicategory.leftUnitor _).inv,
      fun _ => (Bicategory.leftUnitor _).hom, by simp⟩
  · have h₇ := ((h₂.generates 0 0 r).map (Y.toGrayCat.right (Ψ.obj o j b))).map
      (Y.toGrayCat.left (Ψ.obj i o a))
    have h₈ : (fun t => Y.toGrayCat.tensor (Ψ.obj i o a) (Y.toGrayCat.tensor (Ψ.obj o o t)
        (Ψ.obj o j b))) = fun t => Ψ.obj i j (R.tensor a (R.tensor t b)) :=
      funext fun t => by rw [Ψ.obj_tensor, Ψ.obj_tensor]
    obtain ⟨l, c, h₉⟩ := h₈ ▸ h₇
    exact ⟨l, fun t => R.tensor a (R.tensor (c t) b), h₉⟩

end FurtherProofs.MultifusionClassification
