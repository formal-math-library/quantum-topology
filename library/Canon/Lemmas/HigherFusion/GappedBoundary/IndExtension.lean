import Canon.Lemmas.PrTensor.IndObjects
import Canon.PrTensor.IndCompletion
import Mathlib.CategoryTheory.Whiskering

/-!
# Natural transformations out of an ind-completion
-/

universe u v w

open CategoryTheory CategoryTheory.Limits

namespace HigherFusion.IndExtension

variable {M₀ : Type (u + 1)} [Category.{u} M₀] {M : Type (u + 1)} [Category.{u} M]
  {I : M₀ ⥤ M} (hI : PrTensor.IsIndCompletion I) {N : Type w} [Category.{v} N]

include hI

/-- Transformations out of a functor that preserves filtered colimits agree on an ind-completion
as soon as they agree on the values of the completion functor. -/
theorem hom_ext {G H : M ⥤ N} [PreservesFilteredColimitsOfSize.{u, u} G] {θ θ' : G ⟶ H}
    (h : ∀ x, θ.app (I.obj x) = θ'.app (I.obj x)) : θ = θ' := by
  ext Y
  obtain ⟨J, _, _, F, c, ⟨hc⟩, ⟨e⟩⟩ := hI.exists_isColimit Y
  rw [← cancel_epi (G.map e.hom), θ.naturality, θ'.naturality]
  congr 1
  refine (isColimitOfPreserves G hc).hom_ext fun j => ?_
  change G.map (c.ι.app j) ≫ θ.app c.pt = G.map (c.ι.app j) ≫ θ'.app c.pt
  refine (θ.naturality _).trans (Eq.trans ?_ (θ'.naturality _).symm)
  exact congrArg (· ≫ H.map (c.ι.app j)) (h (F.obj j))

/-- A transformation on the values of the completion functor extends to one on the ind-completion
when its source preserves filtered colimits. -/
theorem exists_natTrans {G H : M ⥤ N} [PreservesFilteredColimitsOfSize.{u, u} G]
    (η : I ⋙ G ⟶ I ⋙ H) : ∃ θ : G ⟶ H, ∀ x, θ.app (I.obj x) = η.app x := by
  have key : ∀ Y : M, ∃ t : G.obj Y ⟶ H.obj Y, ∀ x (a : I.obj x ⟶ Y),
      G.map a ≫ t = η.app x ≫ H.map a := fun Y => by
    obtain ⟨J, _, _, F, c, ⟨hc⟩, ⟨e⟩⟩ := hI.exists_isColimit Y
    let hG := isColimitOfPreserves G hc
    let s : Cocone ((F ⋙ I) ⋙ G) :=
      { pt := H.obj Y
        ι :=
          { app := fun j => η.app (F.obj j) ≫ H.map (c.ι.app j ≫ e.hom)
            naturality := fun j j' f => by
              have h := η.naturality (F.map f)
              dsimp at h ⊢
              rw [Category.comp_id, reassoc_of% h, ← H.map_comp, ← Category.assoc]
              exact congrArg (fun g => η.app (F.obj j) ≫ H.map (g ≫ e.hom)) (c.w f) } }
    refine ⟨G.map e.inv ≫ hG.desc s, fun x a => ?_⟩
    have := hI.isFinitelyPresentable_obj x
    have := hI.full
    obtain ⟨j, p, hp⟩ := IsFinitelyPresentable.exists_hom_of_isColimit (X := I.obj x) hc
      (a ≫ e.inv)
    obtain ⟨b, rfl⟩ := I.map_surjective p
    have ha : a = I.map b ≫ c.ι.app j ≫ e.hom := by
      rw [← Category.assoc, hp, Category.assoc, e.inv_hom_id, Category.comp_id]
    have hb := η.naturality b
    have hs : G.map (c.ι.app j) ≫ hG.desc s = η.app (F.obj j) ≫ H.map (c.ι.app j ≫ e.hom) :=
      hG.fac s j
    dsimp at hb
    rw [← Category.assoc, ← G.map_comp, ← hp, G.map_comp, Category.assoc]
    rw [hs, reassoc_of% hb, ← H.map_comp, ← ha]
  choose t ht using key
  refine ⟨{ app := t, naturality := fun Y Y' f => ?_ }, fun x => by
      simpa using ht (I.obj x) x (𝟙 _)⟩
  obtain ⟨J, _, _, F, c, ⟨hc⟩, ⟨e⟩⟩ := hI.exists_isColimit Y
  rw [← cancel_epi (G.map e.hom)]
  refine (isColimitOfPreserves G hc).hom_ext fun j => ?_
  change G.map (c.ι.app j) ≫ G.map e.hom ≫ G.map f ≫ t Y' =
    G.map (c.ι.app j) ≫ G.map e.hom ≫ t Y ≫ H.map f
  rw [← G.map_comp_assoc, ← G.map_comp_assoc, ht Y' (F.obj j), ← Category.assoc (G.map _),
    ← G.map_comp, ← Category.assoc, ht Y (F.obj j), Category.assoc]
  simp only [Functor.map_comp, Category.assoc]

/-- An isomorphism on the values of the completion functor extends to the ind-completion when both
functors preserve filtered colimits. -/
theorem exists_iso {G H : M ⥤ N} [PreservesFilteredColimitsOfSize.{u, u} G]
    [PreservesFilteredColimitsOfSize.{u, u} H] (η : I ⋙ G ≅ I ⋙ H) :
    ∃ θ : G ≅ H, ∀ x, θ.hom.app (I.obj x) = η.hom.app x := by
  obtain ⟨θ, hθ⟩ := exists_natTrans hI η.hom
  obtain ⟨θ', hθ'⟩ := exists_natTrans hI η.inv
  refine ⟨⟨θ, θ', hom_ext hI fun x => ?_, hom_ext hI fun x => ?_⟩, hθ⟩
  · simp [hθ, hθ']
  · simp [hθ, hθ']

/-- An isomorphism of two functors of two variables on the values of the completion functor extends
to the ind-completion when both preserve filtered colimits in each variable. -/
theorem exists_iso₂ {T S : M ⥤ M ⥤ N} [∀ x, PreservesFilteredColimitsOfSize.{u, u} (T.obj x)]
    [∀ x, PreservesFilteredColimitsOfSize.{u, u} (S.obj x)]
    [∀ y, PreservesFilteredColimitsOfSize.{u, u} (T.flip.obj y)]
    [∀ y, PreservesFilteredColimitsOfSize.{u, u} (S.flip.obj y)]
    (η : ∀ a, I ⋙ T.obj (I.obj a) ≅ I ⋙ S.obj (I.obj a))
    (hη : ∀ {a a' : M₀} (f : a ⟶ a') b, (T.map (I.map f)).app (I.obj b) ≫ (η a').hom.app b =
      (η a).hom.app b ≫ (S.map (I.map f)).app (I.obj b)) :
    ∃ ν : T ≅ S, ∀ a b, (ν.hom.app (I.obj a)).app (I.obj b) = (η a).hom.app b := by
  choose A hA using fun a => exists_iso hI (η a)
  have hAnat : ∀ {a a' : M₀} (f : a ⟶ a'),
      T.map (I.map f) ≫ (A a').hom = (A a).hom ≫ S.map (I.map f) := fun f =>
    hom_ext hI fun b => by simpa [hA] using hη f b
  choose B hB using fun y : M => exists_iso hI (G := T.flip.obj y) (H := S.flip.obj y)
    (NatIso.ofComponents (fun a => (A a).app y)
      fun f => congrArg (fun t => t.app y) (hAnat f))
  have hBnat : ∀ {y y' : M} (g : y ⟶ y'),
      T.flip.map g ≫ (B y').hom = (B y).hom ≫ S.flip.map g := fun g =>
    hom_ext hI fun a => by
      simp only [NatTrans.comp_app, hB]
      exact (A a).hom.naturality g
  refine ⟨NatIso.ofComponents
    (fun x => NatIso.ofComponents (fun y => (B y).app x)
      fun g => congrArg (fun t => t.app x) (hBnat g))
    (fun f => ?_), fun a b => ?_⟩
  · ext y
    exact (B y).hom.naturality f
  · exact (hB (I.obj b) a).trans (hA a b)

end HigherFusion.IndExtension
