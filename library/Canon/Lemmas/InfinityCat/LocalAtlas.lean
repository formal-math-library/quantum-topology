import Canon.Lemmas.DerivedGeometry.MappingPrestack.ConeLocality
import Canon.Lemmas.InfinityCat.LocalityProduct
import Canon.Lemmas.InfinityCat.LocallyContractibleFibres

/-!
# Locality from an atlas

Let `p : E ⟶ W` be a left fibration over `S` and `g` a monomorphism of diagrams in `S`.  If `E`
is local along `g`, `p` is local along every lift of `g` to `W` and every map to `W` from the
source of `g` lifts to `E`, then `W` is local along `g`.  When every map to `W` from the target
lifts to `E` it is enough for `p` that `E` and `E ×_W E` are local along `g`: locality of a
quotient follows from that of an atlas and of its relation.

## Main results

* `InfinityCat.LeftLocalization.restricts_of_atlas`.
* `InfinityCat.LeftLocalization.restricts_lift_of_relation`: locality of the atlas map.
-/

universe u

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.LeftLocalization

variable {S : SSet.{u}} {K K' W E : Over S} (g : K ⟶ K') [Mono g.left]

/-- The atlas map is local along a lift that factors through the atlas, when atlas and relation
are local. -/
theorem restricts_lift_of_relation (hE : SSet.leftFibrations E.hom) (p : E ⟶ W)
    (hp : SSet.leftFibrations p.left) (hgE : Restricts g E)
    (hgR : Restricts g (Over.mk (pullback.snd p.left p.left ≫ E.hom))) (e : K' ⟶ E) :
    Restricts (Over.homMk g.left rfl :
      Over.mk (g.left ≫ (e ≫ p).left) ⟶ Over.mk (e ≫ p).left) (Over.mk p.left) := by
  have hr : SSet.leftFibrations (pullback.snd p.left p.left) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback _ _) hp
  have h := Restricts.lift (W := Over.mk (pullback.snd p.left p.left ≫ E.hom))
    (MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _ hr hE) hE (Over.homMk (pullback.snd p.left p.left) rfl)
    hr hgR hgE e
  exact restricts_congr (i := g.left) (a := (g.left ≫ e.left) ≫ p.left) (b := e.left ≫ p.left)
    (a' := g.left ≫ (e ≫ p).left) (b' := (e ≫ p).left) (Category.assoc _ _ _).symm
    (Category.assoc _ _ _) rfl
    ((restricts_over_pullback_iff (W := Over.mk p.left)
      (Over.homMk g.left rfl : Over.mk (g.left ≫ e.left) ⟶ Over.mk e.left)).1 h)

/-- **Locality from an atlas.** -/
theorem restricts_of_atlas (hW : SSet.leftFibrations W.hom) (p : E ⟶ W)
    (hp : SSet.leftFibrations p.left) (hgE : Restricts g E)
    (hgp : ∀ b : K' ⟶ W, Restricts (Over.homMk g.left rfl :
      Over.mk (g.left ≫ b.left) ⟶ Over.mk b.left) (Over.mk p.left))
    (hlift : ∀ y : K ⟶ W, ∃ e : K ⟶ E, e ≫ p = y) : Restricts g W := by
  refine SSet.leftFibrations.rlp_monomorphisms_of_fibres
    (hW.leftFibrations_precomp g.left (Over.w g)) fun t n u hu => ?_
  let τ : (Δ[0] : SSet.{u}) ⟶ mapOver K.hom W.hom := SSet.const t
  let y : K ⟶ W := Over.homMk (lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
      (K.left ◁ τ) ≫ mapOver.ev K.hom W.hom) (by
    simp only [Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc, lift_fst_assoc,
      Category.id_comp])
  obtain ⟨e, he⟩ := hlift y
  have hy : fst K.left (∂Δ[n] : SSet.{u}) ≫ y.left =
      (K.left ◁ (SSet.const t)) ≫ mapOver.ev K.hom W.hom := by
    simp only [y, Over.homMk_left, ← Category.assoc]
    exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [τ]))
  let U : K'.left ⊗ (∂Δ[n] : SSet.{u}) ⟶ W.left := (K'.left ◁ u) ≫ mapOver.ev K'.hom W.hom
  have hU : U ≫ W.hom = fst _ _ ≫ K'.hom := by
    rw [Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc]
  have hgU : (g.left ▷ _) ≫ U = fst _ _ ≫ e.left ≫ p.left := by
    rw [show e.left ≫ p.left = y.left from congrArg CommaMorphism.left he, hy,
      ← whisker_exchange_assoc, ← mapOver.whiskerLeft_precomp_ev g.left (Over.w g),
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    exact congrArg (fun z => (K.left ◁ z) ≫ _) hu
  -- lift the boundary along the atlas
  have hΦ := restricts_whiskerRight (W := Over.mk p.left) (J := (∂Δ[n] : SSet.{u})) hp g.left U
    fun j => hgp (Over.homMk (lift (𝟙 _) (SSet.const j) ≫ U) (by
      rw [Category.assoc, hU, lift_fst_assoc, Category.id_comp]))
  let G : Over.mk ((g.left ▷ (∂Δ[n] : SSet.{u})) ≫ U) ⟶ Over.mk U := Over.homMk (g.left ▷ _) rfl
  have := hΦ (initial.to (Δ[0] : SSet.{u})) (MorphismProperty.monomorphisms.infer_property _)
  have sv : CommSq (initial.to (mapOver U p.left)) (initial.to (Δ[0] : SSet.{u}))
      (restr G (Over.mk p.left)) (mapOver.curry _ p.left (fst _ _ ≫ fst _ _ ≫ e.left) (by
        rw [Category.assoc, Category.assoc]
        exact congrArg (fst _ _ ≫ ·) hgU.symm)) := ⟨initial.hom_ext _ _⟩
  let Ũ : K'.left ⊗ (∂Δ[n] : SSet.{u}) ⟶ E.left :=
    lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ ((K'.left ⊗ (∂Δ[n] : SSet.{u})) ◁ sv.lift) ≫
      mapOver.ev U p.left
  have hŨ : Ũ ≫ p.left = U := by
    simp only [Ũ, Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc, lift_fst_assoc,
      Category.id_comp]
  have hgŨ : (g.left ▷ _) ≫ Ũ = fst _ _ ≫ e.left := by
    have e₁ : (g.left ▷ (∂Δ[n] : SSet.{u})) ≫ lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) =
        lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
          ((g.left ▷ (∂Δ[n] : SSet.{u})) ▷ (Δ[0] : SSet.{u})) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [Ũ, reassoc_of% e₁]
    rw [← whisker_exchange_assoc]
    refine (congrArg (fun z => _ ≫ _ ◁ sv.lift ≫ z)
      (mapOver.whiskerLeft_precomp_ev G.left (Over.w G) p.left).symm).trans ?_
    rw [← MonoidalCategory.whiskerLeft_comp_assoc]
    refine (congrArg (fun z => lift (𝟙 _) _ ≫ (_ ◁ z) ≫ _) sv.fac_right).trans ?_
    rw [mapOver.whiskerLeft_curry_ev]
    exact (lift_fst_assoc _ _ _).trans (Category.id_comp _)
  -- fill in the atlas
  obtain ⟨w, hw, hwu, hwv⟩ := exists_extension
    (hgE (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _))
    Ũ (fst _ _ ≫ e.left)
    (by rw [← Over.w p, ← Category.assoc, hŨ, hU])
    (by rw [Category.assoc, Over.w e])
    (by rw [hgŨ, whiskerLeft_fst_assoc])
  refine ⟨mapOver.curry K'.hom W.hom (w ≫ p.left) (by rw [Category.assoc, Over.w p, hw]), ?_, ?_⟩
  · refine mapOver.hom_ext _ _ ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      ← Category.assoc, hwu, hŨ]
  · refine mapOver.hom_ext _ _ ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
      whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev, ← Category.assoc, hwv,
      Category.assoc, show e.left ≫ p.left = y.left from congrArg CommaMorphism.left he]
    simp only [y, Over.homMk_left, ← Category.assoc]
    exact congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [τ]))

end InfinityCat.LeftLocalization
