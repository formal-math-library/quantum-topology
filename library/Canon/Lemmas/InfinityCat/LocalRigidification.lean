import Canon.DerivedGeometry.IntegralTransform
import Canon.InfinityCat.EquivalenceOver
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.DiagonalEquivalence
import Canon.Lemmas.InfinityCat.LeftFibrationVertices
import Canon.Lemmas.InfinityCat.LeftStraighten.PushforwardRetract
import Canon.Lemmas.InfinityCat.LeftStraighten.TrivialOfFibrewise
import Canon.Lemmas.InfinityCat.LocallyContractibleFibres
import Canon.Lemmas.InfinityCat.PathFibreProductMapFirst
import Canon.Lemmas.InfinityCat.PathFibreProductRestriction
import Canon.Lemmas.InfinityCat.PathReplacementFibration
import Canon.Lemmas.InfinityCat.UniversalMapFactor

/-!
# Equivalences of objects over a locally reached base

Let `g : P ⟶ L` be a map over `b : L ⟶ W` of left fibrations local along cones and `π : U ⟶ W`
a map, such that every vertex of `W` is the apex of a cone over whose base it is joined to the
image of `π` by paths in the fibres.  If `g` is an equivalence after taking fibre products by paths
with `π`, then it is an equivalence: the path replacement of `g` is then a trivial fibration
locally, so everywhere.  For `U` the base and `π` a section this is rigidification: a map of
stacks over a stack whose points are all locally trivial is an equivalence when it is one on the
fibres over the trivial point.

## Main results

* `InfinityCat.pathFibreProduct.exists_map_of_areNaturallyEquivalentOver`
* `InfinityCat.pathFibreProduct.exists_map_fst`: the map of fibre products by paths of a map
  over `b`.
* `InfinityCat.pathFibreProduct.isEquivalenceOver_map_fst`,
  `InfinityCat.pathFibreProduct.exists_isEquivalenceOver_of_areNaturallyEquivalentOver`: base
  change of equivalences and invariance under homotopy.
* `InfinityCat.pathFibreProduct.isEquivalenceOver_of_locally`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet
open InfinityCat.LeftLocalization

noncomputable section

namespace InfinityCat.pathFibreProduct

variable {B : SSet.{u}}

/-- A cone that commutes up to natural equivalence over the base gives a map to the fibre product
by paths. -/
theorem exists_map_of_areNaturallyEquivalentOver {T X U V : Over B} {f : X ⟶ V} {g : U ⟶ V}
    (a : T ⟶ X) (b : T ⟶ U)
    (h : AreNaturallyEquivalentOver V.hom (a ≫ f).left (b ≫ g).left) :
    ∃ l : T ⟶ pathFibreProduct f g, l ≫ fst f g = a ∧ l ≫ snd f g = b := by
  obtain ⟨-, H, h₀, h₁, hH, -⟩ := h
  rw [Over.w (a ≫ f)] at hH
  let l : T ⟶ pathFibreProduct f g := Over.homMk
    (pullback.lift (pullback.lift a.left b.left (by rw [Over.w a, Over.w b]))
      (VerticalPath.curry V.hom H hH) (by
        apply pullback.hom_ext
        · rw [Category.assoc, Category.assoc, imagesOfPair, pullback.lift_fst,
            pullback.lift_fst_assoc, VerticalPath.ends_fst, VerticalPath.comp_source,
            VerticalPath.whiskerRight_curry_ev, h₀]
          rfl
        · rw [Category.assoc, Category.assoc, imagesOfPair, pullback.lift_snd,
            pullback.lift_snd_assoc, VerticalPath.ends_snd, VerticalPath.comp_target,
            VerticalPath.whiskerRight_curry_ev, h₁]
          rfl))
    (by
      change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ pullback.fst X.hom U.hom ≫ X.hom = T.hom
      rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc, Over.w a])
  refine ⟨l, ?_, ?_⟩
  · ext1
    change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ pullback.fst X.hom U.hom = _
    rw [pullback.lift_fst_assoc, pullback.lift_fst]
  · ext1
    change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ pullback.snd X.hom U.hom = _
    rw [pullback.lift_fst_assoc, pullback.lift_snd]

/-- A map over `b` is the base change along the first projection of the map of fibre products by
paths that it induces. -/
theorem isPullback_of_fst {P L U W : Over B} (g : P ⟶ L) (b : L ⟶ W) (π : U ⟶ W)
    {m : pathFibreProduct (g ≫ b) π ⟶ pathFibreProduct b π}
    (hm₁ : m ≫ fst b π = fst (g ≫ b) π ≫ g) (hm₂ : m ≫ snd b π = snd (g ≫ b) π)
    (hm₃ : (m.left ▷ Δ[1]) ≫ homotopy b π = homotopy (g ≫ b) π) :
    IsPullback m.left (fst (g ≫ b) π).left (fst b π).left g.left := by
  have hh : ∀ {X : Over B} (f : X ⟶ W),
      ((mapFirst f π).left ▷ Δ[1]) ≫ homotopy (𝟙 W) π = homotopy f π := fun f ↦
    mapFirst_homotopy f π
  have e : m.left ≫ (mapFirst b π).left = (mapFirst (g ≫ b) π).left := by
    refine hom_ext ?_ ?_ ?_
    · rw [Category.assoc]
      change m.left ≫ (mapFirst b π ≫ fst (𝟙 W) π).left = (mapFirst (g ≫ b) π ≫ fst (𝟙 W) π).left
      rw [mapFirst_fst, mapFirst_fst]
      change (m ≫ fst b π ≫ b).left = _
      rw [reassoc_of% hm₁]
    · rw [Category.assoc]
      change m.left ≫ (mapFirst b π ≫ snd (𝟙 W) π).left = (mapFirst (g ≫ b) π ≫ snd (𝟙 W) π).left
      rw [mapFirst_snd, mapFirst_snd]
      exact congrArg CommaMorphism.left hm₂
    · rw [comp_whiskerRight_assoc, hh, hm₃, hh]
  refine IsPullback.of_right ?_ (congrArg CommaMorphism.left hm₁) (isPullback_mapFirst b π)
  rw [e, ← Over.comp_left]
  exact isPullback_mapFirst (g ≫ b) π

/-- A map over `b` induces a map of fibre products by paths with `π`, keeping the path. -/
theorem exists_map_fst {P L U W : Over B} (g : P ⟶ L) (b : L ⟶ W) (π : U ⟶ W) :
    ∃ m : pathFibreProduct (g ≫ b) π ⟶ pathFibreProduct b π,
      m ≫ fst b π = fst (g ≫ b) π ≫ g ∧ m ≫ snd b π = snd (g ≫ b) π ∧
        (m.left ▷ Δ[1]) ≫ homotopy b π = homotopy (g ≫ b) π := by
  have sq := isPullback_mapFirst b π
  have w : (mapFirst (g ≫ b) π).left ≫ (fst (𝟙 W) π).left =
      ((fst (g ≫ b) π).left ≫ g.left) ≫ b.left := by
    rw [← Over.comp_left, mapFirst_fst]
    exact (Category.assoc _ _ _).symm
  let m : pathFibreProduct (g ≫ b) π ⟶ pathFibreProduct b π :=
    Over.homMk (sq.lift (mapFirst (g ≫ b) π).left ((fst (g ≫ b) π).left ≫ g.left) w) (by
      rw [← Over.w (mapFirst b π), sq.lift_fst_assoc]
      exact Over.w _)
  have hm : m.left ≫ (mapFirst b π).left = (mapFirst (g ≫ b) π).left := sq.lift_fst _ _ _
  refine ⟨m, Over.OverMorphism.ext (sq.lift_snd _ _ _), ?_, ?_⟩
  · rw [← mapFirst_snd b π, ← mapFirst_snd (g ≫ b) π, ← Category.assoc,
      show m ≫ mapFirst b π = mapFirst (g ≫ b) π from Over.OverMorphism.ext hm]
  · rw [← mapFirst_homotopy b π, ← comp_whiskerRight_assoc, hm, mapFirst_homotopy]

/-- A left fibration that is an equivalence over the base is a trivial fibration. -/
theorem rlp_monomorphisms_of_isEquivalenceOver {X Y : SSet.{u}} {p : X ⟶ B} {q : Y ⟶ B}
    {f : X ⟶ Y} (hf : leftFibrations f) (hq : leftFibrations q)
    (h : IsEquivalenceOver p q f) : (MorphismProperty.monomorphisms SSet.{u}).rlp f := by
  obtain ⟨hfq, f', hf', h₁, h₂⟩ := h
  obtain ⟨-, Φ, hΦ₀, hΦ₁, hΦ, -⟩ := h₁
  obtain ⟨-, Ψ, hΨ₀, hΨ₁, hΨ, -⟩ :=
    CatTransfer.areNaturallyEquivalentOver_symm (leftFibrations.isCoCartesianFibration hq) h₂
  rw [Category.id_comp] at hΦ hΨ
  exact leftFibrations.rlp_monomorphisms_of_fibrewise_isWeakEquivalence hf hq hfq fun s ↦
    isWeakEquivalence_fibre_of_homotopyInverse f hfq f' hf' Φ hΦ₀ hΦ₁ hΦ Ψ hΨ₀ hΨ₁ hΨ s

/-- The path replacement of an equivalence over the base is a trivial fibration. -/
theorem rlp_monomorphisms_fst_id_of_isEquivalenceOver [Quasicategory B] {P L : Over B}
    (hP : leftFibrations P.hom) (hL : leftFibrations L.hom) (g : P ⟶ L)
    (hg : IsEquivalenceOver P.hom L.hom g.left) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (fst (𝟙 L) g).left := by
  let p := fst (𝟙 L) g
  have hE : leftFibrations (pathFibreProduct (𝟙 L) g).hom := leftFibrations_hom _ _ hL hP hL
  have hp : leftFibrations p.left := leftFibrations_fst_id g hP hL
  have hs : g ≫ 𝟙 L = 𝟙 P ≫ g := by simp
  obtain ⟨hs₁, hs₂, -⟩ := lift_projections (f := 𝟙 L) (g := g) g (𝟙 P) hs
  obtain ⟨H, hHsnd, hH₀, hH₁, -⟩ := LeftStraighten.exists_contraction_of_section
    (trivialFibrations_snd_id g hL) (s := (lift g (𝟙 P) hs).left) hs₂
  obtain ⟨-, g', hg', hg₁, hg₂⟩ := hg
  have hqL := leftFibrations.isCoCartesianFibration hL
  have hqE := leftFibrations.isCoCartesianFibration hE
  have := hE.innerFibration
  have := hL.innerFibration
  let s := (lift g (𝟙 P) hs).left
  have hsE : s ≫ (pathFibreProduct (𝟙 L) g).hom = P.hom := Over.w _
  have hH : AreNaturallyEquivalentOver (pathFibreProduct (𝟙 L) g).hom (𝟙 _)
      ((snd (𝟙 L) g).left ≫ s) :=
    areNaturallyEquivalentOver_of_overHomotopy (T := pathFibreProduct (𝟙 L) g) hE H hH₀ hH₁
      (by rw [← Over.w (snd (𝟙 L) g), reassoc_of% hHsnd])
  refine rlp_monomorphisms_of_isEquivalenceOver hp hL ⟨Over.w p, g' ≫ s, ?_, ?_, ?_⟩
  · rw [Category.assoc, hsE, hg']
  · have hsp : s ≫ p.left = g.left := hs₁
    have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_right
      (r := (pathFibreProduct (𝟙 L) g).hom) (p.left ≫ g' ≫ s)
      (by rw [Category.assoc, Category.assoc, hsE, hg', Over.w p]) hH
    have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_left (snd (𝟙 L) g).left
      (CatTransfer.areNaturallyEquivalentOver_comp_right (r := (pathFibreProduct (𝟙 L) g).hom) s
        hsE hg₁)
    erw [Category.id_comp] at h₁ h₂
    simp only [Category.assoc, reassoc_of% hsp] at h₁ h₂
    exact CatTransfer.areNaturallyEquivalentOver_trans hqE hH
      (CatTransfer.areNaturallyEquivalentOver_trans hqE h₂
        (CatTransfer.areNaturallyEquivalentOver_symm hqE h₁))
  · rw [Category.assoc, hs₁]
    exact hg₂

/-- The base change of the path replacement of `g` along the first projection of the fibre product
with `π` deforms over the base onto that of `g`. -/
theorem exists_deformation_baseChange [Quasicategory B] {P L U W : Over B}
    (hP : leftFibrations P.hom) (hL : leftFibrations L.hom) (hU : leftFibrations U.hom)
    (hW : leftFibrations W.hom) (g : P ⟶ L) (b : L ⟶ W) (π : U ⟶ W)
    (m : pathFibreProduct (g ≫ b) π ⟶ pathFibreProduct b π)
    (hm₁ : m ≫ fst b π = fst (g ≫ b) π ≫ g) (hm₂ : m ≫ snd b π = snd (g ≫ b) π)
    (hm₃ : (m.left ▷ Δ[1]) ≫ homotopy b π = homotopy (g ≫ b) π) :
    ∃ (j : (pathFibreProduct (g ≫ b) π).left ⟶
        pullback (fst (𝟙 L) g).left (fst b π).left)
      (κ : pullback (fst (𝟙 L) g).left (fst b π).left ⟶ (pathFibreProduct (g ≫ b) π).left),
      j ≫ pullback.snd (fst (𝟙 L) g).left (fst b π).left = m.left ∧ j ≫ κ = 𝟙 _ ∧
      AreNaturallyEquivalentOver
        (pullback.snd (fst (𝟙 L) g).left (fst b π).left ≫ (pathFibreProduct b π).hom)
        (𝟙 _) (κ ≫ j) := by
  -- the path replacement
  let E := pathFibreProduct (𝟙 L) g
  let p := fst (𝟙 L) g
  let r := fst b π
  have hE : leftFibrations E.hom := leftFibrations_hom _ _ hL hP hL
  have hp : leftFibrations p.left := leftFibrations_fst_id g hP hL
  have hs : g ≫ 𝟙 L = 𝟙 P ≫ g := by simp
  let s : P ⟶ E := lift g (𝟙 P) hs
  obtain ⟨hs₁, hs₂, -⟩ := lift_projections (f := 𝟙 L) (g := g) g (𝟙 P) hs
  have htriv := trivialFibrations_snd_id g hL
  obtain ⟨H, hHsnd, hH₀, hH₁, hHs⟩ :=
    LeftStraighten.exists_contraction_of_section htriv (s := s.left) hs₂
  have hHh : H ≫ E.hom = CartesianMonoidalCategory.fst _ _ ≫ E.hom := by
    rw [← Over.w (snd (𝟙 L) g), reassoc_of% hHsnd]
  -- the base change of the replacement along the fibre product with `π`
  have hr : leftFibrations r.left :=
    leftHornInclusions.{u}.rlp.comp_mem _ _
      (MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) _ _ hW.leftFibrations_ends)
      (MorphismProperty.pullback_fst (P := leftHornInclusions.{u}.rlp) _ _ hU)
  let Q : Over B := Over.mk (pullback.snd p.left r.left ≫ (pathFibreProduct b π).hom)
  have hQq : leftFibrations (pullback.snd p.left r.left) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u}.rlp) _ _ hp
  have hLπ : leftFibrations (pathFibreProduct b π).hom := leftFibrations_hom _ _ hL hU hW
  have hQ : leftFibrations Q.hom := leftHornInclusions.{u}.rlp.comp_mem _ _ hQq hLπ
  let q := pullback.snd p.left r.left
  let j : (pathFibreProduct (g ≫ b) π).left ⟶ Q.left :=
    pullback.lift ((fst (g ≫ b) π).left ≫ s.left) m.left (by
      rw [Category.assoc, hs₁]
      exact (congrArg CommaMorphism.left hm₁).symm)
  have hjq : j ≫ q = m.left := pullback.lift_snd _ _ _
  have sq := isPullback_of_fst g b π hm₁ hm₂ hm₃
  have hjfst : j ≫ pullback.fst p.left r.left = (fst (g ≫ b) π).left ≫ s.left :=
    pullback.lift_fst _ _ _
  have : Mono j := by
    refine ⟨fun a c h ↦ sq.hom_ext ?_ ?_⟩
    · simpa [hjq] using congrArg (· ≫ q) h
    · have e := congrArg (· ≫ pullback.fst p.left r.left ≫ (snd (𝟙 L) g).left) h
      have e₂ : s.left ≫ (snd (𝟙 L) g).left = 𝟙 _ := hs₂
      simp only [Category.assoc, reassoc_of% hjfst, e₂] at e
      simpa using e
  obtain ⟨L', hL', hL'j, hL'₀⟩ := hr.exists_homotopy_lift j
    ((pullback.fst p.left r.left ▷ Δ[1]) ≫ H ≫ p.left)
    (CartesianMonoidalCategory.fst _ _ ≫ m.left) q
    (by
      rw [← comp_whiskerRight_assoc, hjfst, comp_whiskerRight_assoc, reassoc_of% hHs,
        whiskerRight_fst_assoc, hs₁, Category.assoc]
      exact congrArg (CartesianMonoidalCategory.fst _ _ ≫ ·) (congrArg CommaMorphism.left hm₁))
    (by
      rw [ι₀_comp_assoc, reassoc_of% hH₀]
      exact pullback.condition.symm)
    (by rw [ι₀_fst_assoc, hjq])
  let K : Q.left ⊗ Δ[1] ⟶ Q.left :=
    pullback.lift ((pullback.fst p.left r.left ▷ Δ[1]) ≫ H) L' (by rw [Category.assoc, hL'])
  obtain ⟨κ, hκ₁, hκ₂⟩ : ∃ κ : Q.left ⟶ (pathFibreProduct (g ≫ b) π).left,
      κ ≫ m.left = ι₁ ≫ L' ∧
        κ ≫ (fst (g ≫ b) π).left = pullback.fst p.left r.left ≫ (snd (𝟙 L) g).left := by
    refine ⟨sq.lift (ι₁ ≫ L') (pullback.fst p.left r.left ≫ (snd (𝟙 L) g).left) ?_,
      sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩
    rw [Category.assoc, hL', ι₁_comp_assoc, reassoc_of% hH₁, hs₁, Category.assoc]
  have hK₀ : ι₀ ≫ K = 𝟙 _ := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ι₀_comp_assoc, hH₀]
      simp
    · rw [Category.assoc, pullback.lift_snd, hL'₀]
      simp [q]
  have hK₁ : ι₁ ≫ K = κ ≫ j := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, ι₁_comp_assoc,
        hH₁, reassoc_of% hκ₂]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd, hκ₁]
  have hKh : K ≫ Q.hom = CartesianMonoidalCategory.fst _ _ ≫ Q.hom := by
    have e : Q.hom = pullback.fst p.left r.left ≫ E.hom := by
      change q ≫ (pathFibreProduct b π).hom = _
      rw [← Over.w r, ← Over.w p, ← pullback.condition_assoc]
    rw [e, pullback.lift_fst_assoc, Category.assoc, hHh, whiskerRight_fst_assoc]
    rfl
  have hidQ : AreNaturallyEquivalentOver Q.hom (𝟙 _) (κ ≫ j) :=
    areNaturallyEquivalentOver_of_overHomotopy (T := Q) hQ K hK₀ hK₁ hKh
  refine ⟨j, κ, hjq, sq.hom_ext ?_ ?_, hidQ⟩
  · rw [Category.assoc, hκ₁, ← ι₁_comp_assoc, hL'j, ι₁_fst_assoc, Category.id_comp]
  · rw [Category.assoc, hκ₂, reassoc_of% hjfst, hs₂]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The base change of an equivalence over the base along the first projection of a fibre product
by paths is an equivalence over the base. -/
theorem isEquivalenceOver_map_fst [Quasicategory B] {P L U W : Over B}
    (hP : leftFibrations P.hom) (hL : leftFibrations L.hom) (hU : leftFibrations U.hom)
    (hW : leftFibrations W.hom) (g : P ⟶ L) (b : L ⟶ W) (π : U ⟶ W)
    (m : pathFibreProduct (g ≫ b) π ⟶ pathFibreProduct b π)
    (hm₁ : m ≫ fst b π = fst (g ≫ b) π ≫ g) (hm₂ : m ≫ snd b π = snd (g ≫ b) π)
    (hm₃ : (m.left ▷ Δ[1]) ≫ homotopy b π = homotopy (g ≫ b) π)
    (hg : IsEquivalenceOver P.hom L.hom g.left) :
    IsEquivalenceOver (pathFibreProduct (g ≫ b) π).hom (pathFibreProduct b π).hom m.left := by
  obtain ⟨j, κ, hjq, hjκ, hid⟩ := exists_deformation_baseChange hP hL hU hW g b π m hm₁ hm₂ hm₃
  let p := fst (𝟙 L) g
  let r := fst b π
  let q := pullback.snd p.left r.left
  have hjq : j ≫ q = m.left := hjq
  have hp : leftFibrations p.left := leftFibrations_fst_id g hP hL
  -- the path replacement of an equivalence is a trivial fibration
  have hp' : (MorphismProperty.monomorphisms SSet.{u}).rlp p.left :=
    rlp_monomorphisms_fst_id_of_isEquivalenceOver hP hL g hg
  have hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback p.left r.left) hp'
  -- so the base change is one as well
  have hLπ : leftFibrations (pathFibreProduct b π).hom := leftFibrations_hom _ _ hL hU hW
  have hPπ : leftFibrations (pathFibreProduct (g ≫ b) π).hom := leftFibrations_hom _ _ hP hU hW
  have hQ : leftFibrations (q ≫ (pathFibreProduct b π).hom) :=
    leftHornInclusions.{u}.rlp.comp_mem _ _
      (MorphismProperty.pullback_snd (P := leftHornInclusions.{u}.rlp) _ _ hp) hLπ
  have hqL := leftFibrations.isCoCartesianFibration hLπ
  have := hLπ.innerFibration
  have := hPπ.innerFibration
  have sσ : CommSq (initial.to (pullback p.left r.left))
      (initial.to (pathFibreProduct b π).left) q (𝟙 _) :=
    ⟨initial.hom_ext _ _⟩
  have := hq (initial.to (pathFibreProduct b π).left) (MorphismProperty.monomorphisms.infer_property _)
  let σ := sσ.lift
  have hσ : σ ≫ q = 𝟙 _ := sσ.fac_right
  obtain ⟨G, hGq, hG₀, hG₁, -⟩ := LeftStraighten.exists_contraction_of_section hq hσ
  have hκ : κ ≫ (pathFibreProduct (g ≫ b) π).hom = q ≫ (pathFibreProduct b π).hom := by
    have h := CatTransfer.comp_eq_of_areNaturallyEquivalentOver hid
    rw [Category.id_comp, Category.assoc, reassoc_of% hjq, Over.w m] at h
    exact h
  refine ⟨Over.w m, σ ≫ κ, by rw [Category.assoc, hκ, reassoc_of% hσ], ?_, ?_⟩
  · have h := CatTransfer.areNaturallyEquivalentOver_comp_left j
      (CatTransfer.areNaturallyEquivalentOver_comp_right (r := (pathFibreProduct (g ≫ b) π).hom) κ
        hκ (areNaturallyEquivalentOver_of_overHomotopy
          (T := Over.mk (q ≫ (pathFibreProduct b π).hom))
          (Q := Over.mk (q ≫ (pathFibreProduct b π).hom)) hQ G hG₀ hG₁
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ (pathFibreProduct b π).hom) hGq).trans (Category.assoc _ _ _)))))
    erw [Category.id_comp] at h
    simp only [Category.assoc, reassoc_of% hjq] at h
    rwa [hjκ] at h
  · have h := CatTransfer.areNaturallyEquivalentOver_comp_left σ
      (CatTransfer.areNaturallyEquivalentOver_comp_right (r := (pathFibreProduct b π).hom) q rfl
        hid)
    erw [Category.id_comp] at h
    simp only [Category.assoc, hjq] at h
    rw [hσ] at h
    exact CatTransfer.areNaturallyEquivalentOver_symm hqL (by simpa only [Category.assoc] using h)

/-- **Fibre products by paths along maps that are homotopic over the base are equivalent**, by a
map that keeps the two projections up to natural equivalence. -/
theorem exists_isEquivalenceOver_of_areNaturallyEquivalentOver [Quasicategory B] {X U W : Over B}
    (hX : leftFibrations X.hom) (hU : leftFibrations U.hom) (hW : leftFibrations W.hom)
    {f f' : X ⟶ W} (h : AreNaturallyEquivalentOver W.hom f.left f'.left) (π : U ⟶ W) :
    ∃ (E : Over B) (e : X ⟶ E) (e' : X ⟶ E) (r : E ⟶ X) (c : E ⟶ W)
      (m : pathFibreProduct f π ⟶ pathFibreProduct c π)
      (m' : pathFibreProduct f' π ⟶ pathFibreProduct c π),
      e ≫ r = 𝟙 X ∧ e' ≫ r = 𝟙 X ∧ (MorphismProperty.monomorphisms SSet.{u}).rlp r.left ∧
      e ≫ c = f ∧ e' ≫ c = f' ∧
      m ≫ fst c π = fst f π ≫ e ∧ m ≫ snd c π = snd f π ∧
      m' ≫ fst c π = fst f' π ≫ e' ∧ m' ≫ snd c π = snd f' π ∧
      IsEquivalenceOver (pathFibreProduct f π).hom (pathFibreProduct c π).hom m.left ∧
      IsEquivalenceOver (pathFibreProduct f' π).hom (pathFibreProduct c π).hom m'.left := by
  let E := pathFibreProduct (𝟙 W) f'
  have hE : leftFibrations E.hom := leftFibrations_hom _ _ hW hX hW
  have htriv := trivialFibrations_snd_id f' hW
  obtain ⟨e, he₁, he₂⟩ := exists_map_of_areNaturallyEquivalentOver (f := 𝟙 W) (g := f') f (𝟙 X)
    (by simpa using h)
  have hw : f' ≫ 𝟙 W = 𝟙 X ≫ f' := by simp
  let e' : X ⟶ E := lift f' (𝟙 X) hw
  obtain ⟨he'₁, he'₂, -⟩ := lift_projections (f := 𝟙 W) (g := f') f' (𝟙 X) hw
  -- a section of a trivial fibration is an equivalence over the base
  have hsec : ∀ t : X ⟶ E, t ≫ snd (𝟙 W) f' = 𝟙 X →
      IsEquivalenceOver X.hom E.hom t.left := fun t ht ↦ by
    have ht' : t.left ≫ (snd (𝟙 W) f').left = 𝟙 _ := congrArg CommaMorphism.left ht
    obtain ⟨H, hHs, hH₀, hH₁, -⟩ := LeftStraighten.exists_contraction_of_section htriv ht'
    have := hX.innerFibration
    refine ⟨Over.w t, (snd (𝟙 W) f').left, Over.w _, ?_, ?_⟩
    · rw [ht']
      exact CatTransfer.areNaturallyEquivalentOver_rfl _
    · exact CatTransfer.areNaturallyEquivalentOver_symm
        (leftFibrations.isCoCartesianFibration hE)
        (areNaturallyEquivalentOver_of_overHomotopy (T := E) hE H hH₀ hH₁
          (by rw [← Over.w (snd (𝟙 W) f'), reassoc_of% hHs]))
  have he' : e' ≫ snd (𝟙 W) f' = 𝟙 X := Over.OverMorphism.ext he'₂
  have hce' : e' ≫ fst (𝟙 W) f' = f' := Over.OverMorphism.ext he'₁
  have key : ∀ t : X ⟶ E, t ≫ snd (𝟙 W) f' = 𝟙 X → ∀ f₀ : X ⟶ W, t ≫ fst (𝟙 W) f' = f₀ →
      ∃ m : pathFibreProduct f₀ π ⟶ pathFibreProduct (fst (𝟙 W) f') π,
        m ≫ fst _ π = fst f₀ π ≫ t ∧ m ≫ snd _ π = snd f₀ π ∧
          IsEquivalenceOver (pathFibreProduct f₀ π).hom (pathFibreProduct (fst (𝟙 W) f') π).hom
            m.left := by
    intro t ht f₀ hf₀
    subst hf₀
    obtain ⟨m, hm₁, hm₂, hm₃⟩ := exists_map_fst t (fst (𝟙 W) f') π
    exact ⟨m, hm₁, hm₂,
      isEquivalenceOver_map_fst hX hE hU hW t _ π m hm₁ hm₂ hm₃ (hsec t ht)⟩
  obtain ⟨m, hm₁, hm₂, hm⟩ := key e he₂ f he₁
  obtain ⟨m', hm'₁, hm'₂, hm'⟩ := key e' he' f' hce'
  exact ⟨E, e, e', snd (𝟙 W) f', fst (𝟙 W) f', m, m', he₂, he', htriv, he₁, hce', hm₁, hm₂,
    hm'₁, hm'₂, hm, hm'⟩

/-- **Equivalences are local over a locally reached base.** -/
theorem isEquivalenceOver_of_locally [Quasicategory B] {P L U W : Over B}
    (hP : leftFibrations P.hom) (hL : leftFibrations L.hom) (hU : leftFibrations U.hom)
    (hW : leftFibrations W.hom) (g : P ⟶ L) (b : L ⟶ W) (π : U ⟶ W)
    (m : pathFibreProduct (g ≫ b) π ⟶ pathFibreProduct b π)
    (hm₁ : m ≫ fst b π = fst (g ≫ b) π ≫ g) (hm₂ : m ≫ snd b π = snd (g ≫ b) π)
    (hm₃ : (m.left ▷ Δ[1]) ≫ homotopy b π = homotopy (g ≫ b) π)
    (hm : IsEquivalenceOver (pathFibreProduct (g ≫ b) π).hom (pathFibreProduct b π).hom m.left)
    (hloc : ∀ w : W.left _⦋0⦌, ∃ (K K' : Over B) (g₀ : K ⟶ K') (_ : Mono g₀.left) (b₀ : K' ⟶ W)
      (t : K'.left _⦋0⦌), Restricts g₀ P ∧ Restricts g₀ L ∧
        leftAnodyne (SSet.const t : (Δ[0] : SSet.{u}) ⟶ K'.left) ∧ b₀.left.app _ t = w ∧
        ∀ s : K.left _⦋0⦌, ∃ u : U.left _⦋0⦌, AreNaturallyEquivalentOver W.hom
          (SSet.const (b₀.left.app _ (g₀.left.app _ s)) : (Δ[0] : SSet.{u}) ⟶ W.left)
          (SSet.const (π.left.app _ u))) :
    IsEquivalenceOver P.hom L.hom g.left := by
  obtain ⟨j, κ, hjq, -, hidQ⟩ := exists_deformation_baseChange hP hL hU hW g b π m hm₁ hm₂ hm₃
  let E := pathFibreProduct (𝟙 L) g
  let p := fst (𝟙 L) g
  let r := fst b π
  have hE : leftFibrations E.hom := leftFibrations_hom _ _ hL hP hL
  have hp : leftFibrations p.left := leftFibrations_fst_id g hP hL
  have hs : g ≫ 𝟙 L = 𝟙 P ≫ g := by simp
  let s : P ⟶ E := lift g (𝟙 P) hs
  obtain ⟨hs₁, hs₂, -⟩ := lift_projections (f := 𝟙 L) (g := g) g (𝟙 P) hs
  obtain ⟨H, hHsnd, hH₀, hH₁, -⟩ := LeftStraighten.exists_contraction_of_section
    (trivialFibrations_snd_id g hL) (s := s.left) hs₂
  have hHh : H ≫ E.hom = CartesianMonoidalCategory.fst _ _ ≫ E.hom := by
    rw [← Over.w (snd (𝟙 L) g), reassoc_of% hHsnd]
  let Q : Over B := Over.mk (pullback.snd p.left r.left ≫ (pathFibreProduct b π).hom)
  have hQq : leftFibrations (pullback.snd p.left r.left) :=
    MorphismProperty.pullback_snd (P := leftHornInclusions.{u}.rlp) _ _ hp
  have hLπ : leftFibrations (pathFibreProduct b π).hom := leftFibrations_hom _ _ hL hU hW
  have hQ : leftFibrations Q.hom := leftHornInclusions.{u}.rlp.comp_mem _ _ hQq hLπ
  let q := pullback.snd p.left r.left
  have hjq : j ≫ q = m.left := hjq
  -- so the base change is a trivial fibration
  have hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q := by
    obtain ⟨-, m', hm', hm'₁, hm'₂⟩ := hm
    have hqQ := leftFibrations.isCoCartesianFibration hQ
    have := hQ.innerFibration
    refine rlp_monomorphisms_of_isEquivalenceOver (p := Q.hom) hQq hLπ
      ⟨rfl, m' ≫ j, ?_, ?_, ?_⟩
    · rw [Category.assoc]
      refine Eq.trans (congrArg (m' ≫ ·) ?_) hm'
      change j ≫ q ≫ _ = _
      rw [reassoc_of% hjq, Over.w m]
    · have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_left κ
        (CatTransfer.areNaturallyEquivalentOver_comp_right (r := Q.hom) j
          (by change j ≫ q ≫ _ = _; rw [reassoc_of% hjq, Over.w m]) hm'₁)
      have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_right (r := Q.hom) (q ≫ m' ≫ j)
        (by
          change (q ≫ m' ≫ j) ≫ q ≫ _ = Q.hom
          simp only [Category.assoc, reassoc_of% hjq, Over.w m, hm']
          rfl) hidQ
      simp only [Category.id_comp, Category.assoc, reassoc_of% hjq] at h₁ h₂
      exact CatTransfer.areNaturallyEquivalentOver_trans hqQ hidQ
        (CatTransfer.areNaturallyEquivalentOver_trans hqQ h₁
          (CatTransfer.areNaturallyEquivalentOver_symm hqQ h₂))
    · rw [Category.assoc, hjq]
      exact hm'₂
  -- hence the replacement is one, being one locally
  have hc : ∀ {X : SSet.{u}} (x : X _⦋0⦌), (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X).app _
      (stdSimplex.obj₀Equiv.symm 0) = x := fun x ↦ by simp
  have hp' : (MorphismProperty.monomorphisms SSet.{u}).rlp p.left := by
    refine leftFibrations.rlp_monomorphisms_of_locally hE hL p hp fun y ↦ ?_
    obtain ⟨K, K', g₀, hg₀, b₀, t, hgP, hgL, ht, hb₀, hbase⟩ := hloc (b.left.app _ y)
    have hyt : K'.hom.app _ t = L.hom.app _ y := by
      rw [← Over.w b₀, ← Over.w b]
      exact congrArg (W.hom.app _) hb₀
    have := ht L.hom hL
    have sq : CommSq (SSet.const y : (Δ[0] : SSet.{u}) ⟶ L.left) (SSet.const t) L.hom K'.hom :=
      ⟨by rw [SSet.const_comp, SSet.const_comp, hyt]⟩
    let b₁ : K' ⟶ L := Over.homMk sq.lift sq.fac_right
    have hb₁ : b₁.left.app _ t = y := by
      have h := congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ L.left ↦
        φ.app _ (stdSimplex.obj₀Equiv.symm 0)) sq.fac_left
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
      exact (congrArg (sq.lift.app _) (hc t).symm).trans (h.trans (hc y))
    refine ⟨K, K', g₀, hg₀, b₁, t, Restricts.pathFibreProduct (𝟙 L) g hgL hgP hgL, hgL, ht, hb₁,
      fun x ↦ ?_⟩
    have hqW := leftFibrations.isCoCartesianFibration hW
    have := hW.innerFibration
    have h₁ : AreNaturallyEquivalentOver W.hom (b₁.left ≫ b.left) b₀.left := by
      refine leftFibrations.areNaturallyEquivalentOver_of_vertex hW t ht ?_ ?_
      · rw [Category.assoc, Over.w b, Over.w b₁, Over.w b₀]
      · have e : (b₁.left ≫ b.left).app _ t = b₀.left.app _ t := by
          change b.left.app _ (b₁.left.app _ t) = _
          rw [hb₁, hb₀]
        rw [e]
        exact CatTransfer.areNaturallyEquivalentOver_rfl _
    obtain ⟨u, hu⟩ := hbase x
    have h₂ : AreNaturallyEquivalentOver W.hom
        (SSet.const (b.left.app _ ((g₀.left ≫ b₁.left).app _ x)) : (Δ[0] : SSet.{u}) ⟶ W.left)
        (SSet.const (π.left.app _ u)) := by
      refine CatTransfer.areNaturallyEquivalentOver_trans hqW ?_ hu
      have h := CatTransfer.areNaturallyEquivalentOver_comp_left
        (SSet.const (g₀.left.app _ x) : (Δ[0] : SSet.{u}) ⟶ K'.left) h₁
      rw [SSet.const_comp, SSet.const_comp] at h
      exact h
    have hz : U.hom.app _ u = L.hom.app _ ((g₀.left ≫ b₁.left).app _ x) := by
      have h := CatTransfer.comp_eq_of_areNaturallyEquivalentOver h₂
      rw [SSet.const_comp, SSet.const_comp] at h
      have h' := congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ B ↦
        φ.app _ (stdSimplex.obj₀Equiv.symm 0)) h
      simp only [hc] at h'
      rw [← Over.w π, ← Over.w b]
      exact h'
    let y' := (g₀.left ≫ b₁.left).app _ x
    let T : Over B := Over.mk (SSet.const (L.hom.app _ y') : (Δ[0] : SSet.{u}) ⟶ B)
    let aL : T ⟶ L := Over.homMk (SSet.const y') (SSet.const_comp _ _)
    let aU : T ⟶ U := Over.homMk (SSet.const u)
      ((SSet.const_comp _ _).trans (congrArg SSet.const hz))
    obtain ⟨l, hl, -⟩ := exists_map_of_areNaturallyEquivalentOver (f := b) (g := π) aL aU (by
      simpa [aL, aU, y', SSet.const_comp] using h₂)
    have hl' : l.left ≫ r.left = SSet.const y' := congrArg CommaMorphism.left hl
    change (MorphismProperty.monomorphisms SSet.{u}).rlp
      (pullback.snd p.left (SSet.const y' : (Δ[0] : SSet.{u}) ⟶ L.left))
    rw [← hl']
    refine MorphismProperty.of_isPullback (IsPullback.of_right ?_
      (pullback.lift_snd (f := p.left) (g := r.left) (pullback.fst p.left (l.left ≫ r.left))
        (pullback.snd p.left (l.left ≫ r.left) ≫ l.left)
        (by rw [pullback.condition, Category.assoc])) (IsPullback.of_hasPullback p.left r.left)) hq
    rw [pullback.lift_fst]
    exact IsPullback.of_hasPullback _ _
  -- a section and the trivial fibration give the equivalence
  have sσ : CommSq (initial.to E.left) (initial.to L.left) p.left (𝟙 L.left) :=
    ⟨initial.hom_ext _ _⟩
  have := hp' (initial.to L.left) (MorphismProperty.monomorphisms.infer_property _)
  let σ : L.left ⟶ E.left := sσ.lift
  have hσ : σ ≫ p.left = 𝟙 _ := sσ.fac_right
  obtain ⟨G, hGp, hG₀, hG₁, -⟩ := LeftStraighten.exists_contraction_of_section hp' hσ
  have hqP := leftFibrations.isCoCartesianFibration hP
  have hqL := leftFibrations.isCoCartesianFibration hL
  have := hP.innerFibration
  have := hL.innerFibration
  have := hE.innerFibration
  have hσh : σ ≫ E.hom = L.hom := by rw [← Over.w p, reassoc_of% hσ]
  have hsnd : (snd (𝟙 L) g).left ≫ P.hom = E.hom := Over.w _
  have hsp : s.left ≫ p.left = g.left := hs₁
  refine ⟨Over.w g, σ ≫ (snd (𝟙 L) g).left, by rw [Category.assoc, hsnd, hσh], ?_, ?_⟩
  · have h := CatTransfer.areNaturallyEquivalentOver_comp_left s.left
      (CatTransfer.areNaturallyEquivalentOver_comp_right (r := P.hom) (snd (𝟙 L) g).left hsnd
        (areNaturallyEquivalentOver_of_overHomotopy (T := E) hE G hG₀ hG₁
          (by rw [← Over.w p, reassoc_of% hGp])))
    erw [Category.id_comp] at h
    simp only [Category.assoc, reassoc_of% hsp] at h
    have e : s.left ≫ (snd (𝟙 L) g).left = 𝟙 _ := hs₂
    rwa [e] at h
  · have h := CatTransfer.areNaturallyEquivalentOver_comp_left σ
      (CatTransfer.areNaturallyEquivalentOver_comp_right (r := L.hom) p.left (Over.w p)
        (areNaturallyEquivalentOver_of_overHomotopy (T := E) hE H hH₀ hH₁ hHh))
    erw [Category.id_comp] at h
    simp only [Category.assoc, hsp] at h
    rw [hσ] at h
    exact CatTransfer.areNaturallyEquivalentOver_symm hqL h

end InfinityCat.pathFibreProduct
