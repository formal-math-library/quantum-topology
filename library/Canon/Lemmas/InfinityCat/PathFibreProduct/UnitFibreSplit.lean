import Canon.Lemmas.InfinityCat.PathFibreProduct.SectionFibre
import Canon.Lemmas.InfinityCat.PathFibreProduct.SliceBase
import Canon.Lemmas.InfinityCat.RigidifiedFibre

/-!
# Splitting off the base of an equivariant map

Let `b : L ⟶ W` be a map of left fibrations over `S` and `e` a point of `W`, and let `a` and `m`
be operations of `W` on `L` and on `W` whose shears `(a, snd)` and `(m, snd)` are equivalences,
such that `b` carries `a` to `m` up to homotopy and `m (e, -)` is homotopic to the identity.  Then
`L` is the product with `W` of the fibre of `b` at `e`, compatibly with `b`: over `W`, the fibre
products by paths of `b × W` with the graphs of `e` and of `m (e, -)` are linked by the two shears.

For `W` with a group structure and `b` the evaluation of a mapping object at a point this is the
rigidification splitting.

## Main results

* `InfinityCat.pathFibreProduct.exists_isEquivalenceOver_unitFibre_prod`
* `InfinityCat.pathFibreProduct.exists_isEquivalenceOver_unitFibre_prod_action`: the splitting
  is the operation restricted to the fibre.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet
open SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat

variable {S : SSet.{u}}

/-- A natural equivalence over a left fibration over the base is one over the base. -/
theorem AreNaturallyEquivalentOver.compBase [Quasicategory S] {C D W : SSet.{u}} {q : D ⟶ W}
    {w : W ⟶ S} (hqw : leftFibrations (q ≫ w)) {F G : C ⟶ D}
    (h : AreNaturallyEquivalentOver q F G) : AreNaturallyEquivalentOver (q ≫ w) F G := by
  obtain ⟨-, H, h₀, h₁, hH, -⟩ := h
  exact areNaturallyEquivalentOver_of_overHomotopy (T := Over.mk ((F ≫ q) ≫ w))
    (Q := Over.mk (q ≫ w)) hqw H h₀ h₁
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ w) hH).trans (Category.assoc _ _ _)))

/-- An equivalence over a left fibration over the base is one over the base. -/
theorem IsEquivalenceOver.compBase [Quasicategory S] {X Y W : SSet.{u}} {p : X ⟶ W} {q : Y ⟶ W}
    {e : X ⟶ Y} {w : W ⟶ S} (hp : leftFibrations (p ≫ w)) (hq : leftFibrations (q ≫ w))
    (h : IsEquivalenceOver p q e) : IsEquivalenceOver (p ≫ w) (q ≫ w) e := by
  obtain ⟨he, g, hg, h₁, h₂⟩ := h
  exact ⟨by rw [reassoc_of% he], g, by rw [reassoc_of% hg], h₁.compBase hp, h₂.compBase hq⟩

/-- A trivial fibration over the base between left fibrations is an equivalence over it. -/
theorem isEquivalenceOver_of_trivialFibration [Quasicategory S] {X Y : Over S}
    (hX : leftFibrations X.hom) (hY : leftFibrations Y.hom) (p : X ⟶ Y)
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p.left) :
    IsEquivalenceOver X.hom Y.hom p.left := by
  obtain ⟨τ, -, hτ⟩ := exists_lift_of_rlp_mono hp (⊥ : Y.left.Subcomplex).ι
    (SSet.Subcomplex.isInitialBot.to X.left) (𝟙 Y.left)
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨H, hH, hH₀, hH₁, -⟩ := LeftStraighten.exists_contraction_of_section hp hτ
  have := hY.innerFibration
  refine ⟨Over.w p, τ, by rw [← Over.w p, reassoc_of% hτ],
    areNaturallyEquivalentOver_of_overHomotopy (T := X) hX H hH₀ hH₁
      (by rw [← Over.w p, reassoc_of% hH]), ?_⟩
  rw [hτ]
  exact CatTransfer.areNaturallyEquivalentOver_rfl _

/-- A map homotopic to the identity is an equivalence over the base. -/
theorem isEquivalenceOver_of_homotopic_id {X : Over S} (hX : leftFibrations X.hom) (f : X ⟶ X)
    (h : AreNaturallyEquivalentOver X.hom f.left (𝟙 X.left)) :
    IsEquivalenceOver X.hom X.hom f.left :=
  ⟨Over.w f, 𝟙 _, Category.id_comp _,
    (Category.comp_id f.left).symm ▸ CatTransfer.areNaturallyEquivalentOver_symm
      (leftFibrations.isCoCartesianFibration hX) h,
    (Category.id_comp f.left).symm ▸ h⟩

namespace pathFibreProduct

variable {L W : Over S}

/-- The shear of an operation of `W`, over `W`. -/
def shearMap (a : Over.mk (pullback.snd L.hom W.hom ≫ W.hom) ⟶ L) :
    overSource L W ⟶ overSource L W :=
  Over.homMk (U := overSource L W) (V := overSource L W)
    (pullback.lift a.left (pullback.snd L.hom W.hom) (Over.w a)) (pullback.lift_snd _ _ _)

theorem shearMap_left_fst (a : Over.mk (pullback.snd L.hom W.hom ≫ W.hom) ⟶ L) :
    (shearMap a).left ≫ pullback.fst L.hom W.hom = a.left :=
  pullback.lift_fst _ _ _

theorem shearMap_left_snd (a : Over.mk (pullback.snd L.hom W.hom ≫ W.hom) ⟶ L) :
    (shearMap a).left ≫ pullback.snd L.hom W.hom = pullback.snd L.hom W.hom :=
  pullback.lift_snd _ _ _

/-- Translation of `W` at the point `e`. -/
def translation (m : Over.mk (pullback.snd W.hom W.hom ≫ W.hom) ⟶ W)
    (e : Over.mk (𝟙 S) ⟶ W) : W ⟶ W :=
  Over.homMk ((graphSection (toBase W ≫ e)).left ≫ m.left) (by
    rw [Category.assoc, Over.w m]
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ W.hom) (graphSection_left_snd _))).trans (Category.id_comp _))

theorem graphSection_shearMap (m : Over.mk (pullback.snd W.hom W.hom ≫ W.hom) ⟶ W)
    (e : Over.mk (𝟙 S) ⟶ W) :
    graphSection (toBase W ≫ e) ≫ shearMap m = graphSection (translation m e) := by
  refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_)
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (shearMap_left_fst m)).trans
      (graphSection_left_fst (translation m e)).symm)
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (shearMap_left_snd m)).trans
      ((graphSection_left_snd _).trans (graphSection_left_snd _).symm))

variable (b : L ⟶ W) (e : Over.mk (𝟙 S) ⟶ W)
  (a : Over.mk (pullback.snd L.hom W.hom ≫ W.hom) ⟶ L)
  (m : Over.mk (pullback.snd W.hom W.hom ≫ W.hom) ⟶ W)

/-- Maps into a product with `W` that agree on `W` are homotopic over `W` when their first
components are homotopic over the base. -/
theorem areNaturallyEquivalentOver_overSource [Quasicategory S] {M : Over S}
    (hM : leftFibrations M.hom) (hW : leftFibrations W.hom) {A : SSet.{u}}
    {F G : A ⟶ pullback M.hom W.hom}
    (h₂ : F ≫ pullback.snd M.hom W.hom = G ≫ pullback.snd M.hom W.hom)
    (h₁ : AreNaturallyEquivalentOver M.hom (F ≫ pullback.fst M.hom W.hom)
      (G ≫ pullback.fst M.hom W.hom)) :
    AreNaturallyEquivalentOver (overSource M W).hom F G := by
  have : Quasicategory W.left := DerivedGeometry.quasicategory_of_leftFibrations hW
  obtain ⟨-, H, h₀, h₁, hH, -⟩ := h₁
  have hH' : H ≫ M.hom =
      (CartesianMonoidalCategory.fst _ _ ≫ F ≫ pullback.snd M.hom W.hom) ≫ W.hom := by
    rw [hH, Category.assoc, Category.assoc, Category.assoc, pullback.condition]
  refine areNaturallyEquivalentOver_of_overHomotopy (T := Over.mk (F ≫ pullback.snd _ _))
    (Q := overSource M W) (MorphismProperty.pullback_snd (P := leftHornInclusions.{u}.rlp) _ _ hM)
    (pullback.lift H (CartesianMonoidalCategory.fst _ _ ≫ F ≫ pullback.snd _ _) hH') ?_ ?_
    (pullback.lift_snd _ _ _)
  · exact pullback.hom_ext
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans h₀))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        (ι₀_fst_assoc _ _)))
  · exact pullback.hom_ext
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans h₁))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((ι₁_fst_assoc _ _).trans h₂)))

/-- Translations at equivalent points are equivalent. -/
theorem areNaturallyEquivalentOver_translation [Quasicategory S] (hW : leftFibrations W.hom)
    (m : Over.mk (pullback.snd W.hom W.hom ≫ W.hom) ⟶ W) {σ τ : Over.mk (𝟙 S) ⟶ W}
    (h : AreNaturallyEquivalentOver W.hom σ.left τ.left) :
    AreNaturallyEquivalentOver W.hom (translation m σ).left (translation m τ).left := by
  have hWW : leftFibrations (overSource W W).hom :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u}.rlp) _ _ hW
  have := hW.innerFibration
  refine CatTransfer.areNaturallyEquivalentOver_comp_right m.left (Over.w m) ?_
  refine (areNaturallyEquivalentOver_overSource hW hW
    ((graphSection_left_snd (toBase W ≫ σ)).trans (graphSection_left_snd _).symm) ?_).compBase
      (w := W.hom) (leftHornInclusions.{u}.rlp.comp_mem _ _ hWW hW)
  rw [graphSection_left_fst, graphSection_left_fst]
  exact CatTransfer.areNaturallyEquivalentOver_comp_left (toBase W).left h

/-- The operations commute with `b` up to homotopy over `W`. -/
theorem areNaturallyEquivalentOver_shearMap [Quasicategory S] (hW : leftFibrations W.hom)
    (hab : AreNaturallyEquivalentOver W.hom (a.left ≫ b.left)
      ((overSourceMap b W).left ≫ m.left)) :
    AreNaturallyEquivalentOver (overSource W W).hom (overSourceMap b W ≫ shearMap m).left
      (shearMap a ≫ overSourceMap b W).left := by
  refine areNaturallyEquivalentOver_overSource hW hW
    ((Over.w (overSourceMap b W ≫ shearMap m)).trans
      (Over.w (shearMap a ≫ overSourceMap b W)).symm) ?_
  have e₁ : (overSourceMap b W ≫ shearMap m).left ≫ pullback.fst W.hom W.hom =
      (overSourceMap b W).left ≫ m.left :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (shearMap_left_fst m))
  have e₂ : (shearMap a ≫ overSourceMap b W).left ≫ pullback.fst W.hom W.hom = a.left ≫ b.left :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (overSourceMap_left_fst b W)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ b.left) (shearMap_left_fst a))))
  rw [e₁, e₂]
  exact CatTransfer.areNaturallyEquivalentOver_symm (leftFibrations.isCoCartesianFibration hW) hab

/-- **Splitting.** If the shears of the operations of `W` on `L` and `W` are equivalences, `b`
commutes with the operations and translation at `e` is homotopic to the identity, then `L` is the
product with `W` of the fibre of `b` at `e`, and `b` is the projection. -/
theorem exists_isEquivalenceOver_unitFibre_prod_action [Quasicategory S] (hL : leftFibrations L.hom)
    (hW : leftFibrations W.hom)
    (ha : IsEquivalenceOver (pullback.snd L.hom W.hom ≫ W.hom)
      (pullback.snd L.hom W.hom ≫ W.hom) (shearMap a).left)
    (hm : IsEquivalenceOver (pullback.snd W.hom W.hom ≫ W.hom)
      (pullback.snd W.hom W.hom ≫ W.hom) (shearMap m).left)
    (hab : AreNaturallyEquivalentOver W.hom (a.left ≫ b.left)
      ((overSourceMap b W).left ≫ m.left))
    (he : AreNaturallyEquivalentOver W.hom (translation m e).left (𝟙 W.left)) :
    ∃ Φ : Over.mk (pullback.snd (pathFibreProduct b e).hom W.hom ≫ W.hom) ⟶ L,
      IsEquivalenceOver (pullback.snd (pathFibreProduct b e).hom W.hom ≫ W.hom) L.hom Φ.left ∧
        AreNaturallyEquivalentOver W.hom (Φ.left ≫ b.left)
            (pullback.snd (pathFibreProduct b e).hom W.hom) ∧
          AreNaturallyEquivalentOver L.hom Φ.left
            ((overSourceMap (fst b e) W).left ≫ a.left) := by
  have : Quasicategory W.left := DerivedGeometry.quasicategory_of_leftFibrations hW
  have := hW.innerFibration
  have hS : leftFibrations (𝟙 S) :=
    MorphismProperty.ContainsIdentities.id_mem (W := leftHornInclusions.{u}.rlp) S
  have h1 : leftFibrations (Over.mk (𝟙 W.left)).hom :=
    MorphismProperty.ContainsIdentities.id_mem (W := leftHornInclusions.{u}.rlp) W.left
  have hLW : leftFibrations (overSource L W).hom :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u}.rlp) _ _ hL
  have hWW : leftFibrations (overSource W W).hom :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u}.rlp) _ _ hW
  let β := overSourceMap b W
  let θ := shearMap a
  let ψ := shearMap m
  let ν := translation m e
  let se := graphSection (toBase W ≫ e)
  have hθ : IsEquivalenceOver (overSource L W).hom (overSource L W).hom θ.left :=
    isEquivalenceOver_changeBase hW hLW hLW θ ha
  have hψ : IsEquivalenceOver (overSource W W).hom (overSource W W).hom ψ.left :=
    isEquivalenceOver_changeBase hW hWW hWW ψ hm
  -- along the shear of `W`
  obtain ⟨e₁, he₁, he₁f⟩ : ∃ e₁ : pathFibreProduct β se ⟶ pathFibreProduct (β ≫ ψ) (graphSection ν),
      IsEquivalenceOver (pathFibreProduct β se).hom
        (pathFibreProduct (β ≫ ψ) (graphSection ν)).hom e₁.left ∧
      e₁ ≫ fst (β ≫ ψ) (graphSection ν) = fst β se := by
    obtain ⟨Q, p, q, hp, hq, hpq⟩ := exists_trivialSpan_postcomp_fst hWW hWW β se ψ hψ
    obtain ⟨e', σ, he', hσp, hσq⟩ := exists_isEquivalenceOver_of_trivialSpan_section
      (leftFibrations_hom _ _ hLW h1 hWW) (leftFibrations_hom _ _ hLW h1 hWW) p q hp hq
    have h : ∃ e₁ : pathFibreProduct β se ⟶ pathFibreProduct (β ≫ ψ) (se ≫ ψ),
        IsEquivalenceOver (pathFibreProduct β se).hom
          (pathFibreProduct (β ≫ ψ) (se ≫ ψ)).hom e₁.left ∧
        e₁ ≫ fst (β ≫ ψ) (se ≫ ψ) = fst β se :=
      ⟨e', he', by rw [← hσq, Category.assoc, ← hpq, ← Category.assoc, hσp, Category.id_comp]⟩
    rwa [show se ≫ ψ = graphSection ν from graphSection_shearMap m e] at h
  -- along the homotopy and the shear of `L`
  obtain ⟨E, u₀, u₁, r, c, n, n', hu₀, hu₁, hr, -, -, hnf, -, hn'f, -, hn, hn'⟩ :=
    exists_isEquivalenceOver_of_areNaturallyEquivalentOver hLW h1 hWW
      (areNaturallyEquivalentOver_shearMap b a m hW hab) (graphSection ν)
  have hE : leftFibrations E.hom :=
    Over.w r ▸ leftHornInclusions.{u}.rlp.comp_mem _ _
      (SSet.leftFibrations.of_rlp_monomorphisms hr) hLW
  have hc : leftFibrations (pathFibreProduct c (graphSection ν)).hom :=
    leftFibrations_hom _ _ hE h1 hWW
  obtain ⟨hn'₀, g, hg, hg₁, hg₂⟩ := hn'
  let n'' : pathFibreProduct c (graphSection ν) ⟶ pathFibreProduct (θ ≫ β) (graphSection ν) :=
    Over.homMk g hg
  have hn'' : IsEquivalenceOver (pathFibreProduct c (graphSection ν)).hom
      (pathFibreProduct (θ ≫ β) (graphSection ν)).hom n''.left :=
    ⟨hg, n'.left, hn'₀,
      CatTransfer.areNaturallyEquivalentOver_symm (leftFibrations.isCoCartesianFibration hc) hg₂,
      CatTransfer.areNaturallyEquivalentOver_symm
        (leftFibrations.isCoCartesianFibration (leftFibrations_hom _ _ hLW h1 hWW)) hg₁⟩
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := exists_map_fst θ β (graphSection ν)
  have hl := isEquivalenceOver_map_fst hLW hLW h1 hWW θ β _ l hl₁ hl₂ hl₃ hθ
  -- the two ends
  let K := pathFibreProduct b e
  have hK : leftFibrations (overSource K W).hom :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u}.rlp) _ _
      (leftFibrations_hom _ _ hL hS hW)
  have hsnd : ∀ g : W ⟶ W, leftFibrations (Over.mk (snd b g).left).hom := fun g ↦
    leftFibrations_snd_of_leftFibrations b g hL hW
  have hP : ∀ g : W ⟶ W, leftFibrations (pathFibreProduct β (graphSection g)).hom := fun g ↦
    leftFibrations_hom _ _ hLW h1 hWW
  let i := (unitFibreIso W b e).hom ≫ (graphFibreIso b (toBase W ≫ e)).inv
  have hi : IsEquivalenceOver (overSource K W).hom (pathFibreProduct β se).hom i.left :=
    isEquivalenceOver_of_overIso hK (hP _)
      (unitFibreIso W b e ≪≫ (graphFibreIso b (toBase W ≫ e)).symm)
  have hj := isEquivalenceOver_of_overIso (hP ν) (hsnd ν) (graphFibreIso b ν)
  let Ψ : overSource K W ⟶ Over.mk (snd b ν).left :=
    (i ≫ e₁ ≫ n ≫ n'' ≫ l) ≫ (graphFibreIso b ν).hom
  have hΨ : IsEquivalenceOver (overSource K W).hom (snd b ν).left Ψ.left :=
    (hi.trans hK (hP ν) ((he₁.trans (hP _) (hP ν) ((hn.trans (leftFibrations_hom _ _ hLW h1 hWW)
      (hP ν) ((hn''.trans hc (hP ν) hl))))))).trans hK (hsnd ν) hj
  -- forgetting the point of `W`
  have hν : IsEquivalenceOver W.hom W.hom ν.left := isEquivalenceOver_of_homotopic_id hW ν he
  have hfst : (MorphismProperty.monomorphisms SSet.{u}).rlp (fst b ν).left :=
    MorphismProperty.of_isPullback (isPullback_mapFirst b ν)
      (rlp_monomorphisms_fst_id_of_isEquivalenceOver hW hW ν hν)
  have hPν : leftFibrations (pathFibreProduct b ν).hom := leftFibrations_hom _ _ hL hW hW
  have hKW : leftFibrations ((overSource K W).hom ≫ W.hom) :=
    leftHornInclusions.{u}.rlp.comp_mem _ _ hK hW
  have hΨ' : IsEquivalenceOver ((overSource K W).hom ≫ W.hom) (pathFibreProduct b ν).hom
      Ψ.left := by
    rw [← Over.w (snd b ν)]
    exact hΨ.compBase hKW (Over.w (snd b ν) ▸ hPν)
  -- before the shear of `L` the map is the product of the inclusion with the identity
  have := hLW.innerFibration
  have := hL.innerFibration
  have hT : AreNaturallyEquivalentOver (overSource L W).hom
      ((i ≫ e₁ ≫ n ≫ n'') ≫ fst (θ ≫ β) (graphSection ν)).left
      (overSourceMap (fst b e) W).left := by
    have h₁ : AreNaturallyEquivalentOver (overSource L W).hom
        (n'' ≫ fst (θ ≫ β) (graphSection ν)).left (fst c (graphSection ν) ≫ r).left := by
      have h := CatTransfer.areNaturallyEquivalentOver_comp_right (r := (overSource L W).hom)
        (fst c (graphSection ν) ≫ r).left (Over.w _) hg₂
      have h' : n' ≫ fst c (graphSection ν) ≫ r = fst (θ ≫ β) (graphSection ν) := by
        rw [← Category.assoc, hn'f, Category.assoc, hu₁, Category.comp_id]
      rw [Category.assoc, ← Over.comp_left, h', Category.id_comp] at h
      exact h
    have h₂ : n ≫ fst c (graphSection ν) ≫ r = fst (β ≫ ψ) (graphSection ν) := by
      rw [← Category.assoc, hnf, Category.assoc, hu₀, Category.comp_id]
    have h₃ : i ≫ fst β se = overSourceMap (fst b e) W := by
      refine Over.OverMorphism.ext ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (graphFibreInv_fst b (toBase W ≫ e))).trans ?_))
      refine pullback.hom_ext ?_ ?_
      · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
          (unitFibreHom_fst W b e))).trans (overSourceMap_left_fst _ _).symm
      · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
          (unitFibreHom_snd W b e))).trans (overSourceMap_left_snd _ _).symm
    have h := CatTransfer.areNaturallyEquivalentOver_comp_left (i ≫ e₁ ≫ n).left h₁
    rw [← Over.comp_left, ← Over.comp_left] at h
    simp only [Category.assoc, h₂, he₁f, h₃] at h ⊢
    exact h
  refine ⟨Over.homMk (Ψ.left ≫ (fst b ν).left) ?_, hΨ'.trans hKW hL
    (isEquivalenceOver_of_trivialFibration hPν hL (fst b ν) hfst), ?_, ?_⟩
  · rw [Category.assoc, Over.w (fst b ν)]
    exact hΨ'.1
  have hh : AreNaturallyEquivalentOver W.hom ((fst b ν).left ≫ b.left)
      ((snd b ν).left ≫ ν.left) :=
    areNaturallyEquivalentOver_of_overHomotopy (T := pathFibreProduct b ν) hW (homotopy b ν)
      (ι₀_homotopy b ν) (ι₁_homotopy b ν) (homotopy_hom b ν)
  have hq := leftFibrations.isCoCartesianFibration hW
  have h := CatTransfer.areNaturallyEquivalentOver_comp_left Ψ.left
    (CatTransfer.areNaturallyEquivalentOver_trans hq hh
      (CatTransfer.areNaturallyEquivalentOver_comp_left (snd b ν).left he))
  rw [Category.comp_id, show Ψ.left ≫ (snd b ν).left = pullback.snd _ W.hom from Over.w Ψ] at h
  rw [← Category.assoc] at h
  exact h
  · have hw : Ψ.left ≫ (fst b ν).left =
        ((i ≫ e₁ ≫ n ≫ n'') ≫ fst (θ ≫ β) (graphSection ν)).left ≫ a.left := by
      have hfg := graphFibreHom_fst b ν
      have hl' := congrArg CommaMorphism.left hl₁
      simp only [Ψ, Over.comp_left, Category.assoc] at hl' hfg ⊢
      rw [show (graphFibreIso b ν).hom.left = (graphFibreHom b ν).left from rfl, hfg,
        reassoc_of% hl', shearMap_left_fst]
    change AreNaturallyEquivalentOver L.hom (Ψ.left ≫ (fst b ν).left) _
    rw [hw]
    exact CatTransfer.areNaturallyEquivalentOver_comp_right (r := L.hom) a.left (Over.w a)
      (hT.compBase (w := W.hom) (leftHornInclusions.{u}.rlp.comp_mem _ _ hLW hW))

/-- **Splitting.** If the shears of the operations of `W` on `L` and `W` are equivalences, `b`
commutes with the operations and translation at `e` is homotopic to the identity, then `L` is the
product with `W` of the fibre of `b` at `e`, and `b` is the projection. -/
theorem exists_isEquivalenceOver_unitFibre_prod [Quasicategory S] (hL : leftFibrations L.hom)
    (hW : leftFibrations W.hom)
    (ha : IsEquivalenceOver (pullback.snd L.hom W.hom ≫ W.hom)
      (pullback.snd L.hom W.hom ≫ W.hom) (shearMap a).left)
    (hm : IsEquivalenceOver (pullback.snd W.hom W.hom ≫ W.hom)
      (pullback.snd W.hom W.hom ≫ W.hom) (shearMap m).left)
    (hab : AreNaturallyEquivalentOver W.hom (a.left ≫ b.left)
      ((overSourceMap b W).left ≫ m.left))
    (he : AreNaturallyEquivalentOver W.hom (translation m e).left (𝟙 W.left)) :
    ∃ Φ : Over.mk (pullback.snd (pathFibreProduct b e).hom W.hom ≫ W.hom) ⟶ L,
      IsEquivalenceOver (pullback.snd (pathFibreProduct b e).hom W.hom ≫ W.hom) L.hom Φ.left ∧
        AreNaturallyEquivalentOver W.hom (Φ.left ≫ b.left)
          (pullback.snd (pathFibreProduct b e).hom W.hom) :=
  let ⟨Φ, hΦ, hp, _⟩ := exists_isEquivalenceOver_unitFibre_prod_action b e a m hL hW ha hm hab he
  ⟨Φ, hΦ, hp⟩

end pathFibreProduct

end InfinityCat
