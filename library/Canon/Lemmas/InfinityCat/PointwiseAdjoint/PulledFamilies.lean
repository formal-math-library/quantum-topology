import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.FibreInitial
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.LeftBaseChange

/-!
# Families of arrows pulled back along a left fibration of the base

Let `b : B' ⟶ B` be a left fibration and `F` a coCartesian section of `p` over `h`. A family in
the pushforward of the arrows out of `F` pulls back, strictly and naturally, to one for the pulled
back section, as the triples upstairs map to those downstairs. If there is a fibrewise initial
vertex over a vertex of `B'`, a vertex over its image is fibrewise initial exactly when its
pullback is.

## Main results

* `InfinityCat.arrowsPushforward.exists_pulled`, `InfinityCat.arrowsPushforward.pulled_naturality`.
* `InfinityCat.arrowsPushforward.IsPulled.isFibrewiseInitialOver`,
  `InfinityCat.arrowsPushforward.IsPulled.isFibrewiseInitialOver_pulled`.
* `InfinityCat.arrowsPushforward.exists_pulled_edge`: edges pull back.
-/

universe u

open CategoryTheory SSet SSet.ArrowRetraction Simplicial MonoidalCategory
open CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.arrowsPushforward

variable {A B B' N T : SSet.{u}} {p : N ⟶ B} {h : A ⟶ B} {b : B' ⟶ B} {F : A ⟶ N}
  {hF : F ≫ p = h}
  {ω : arrowsFromSection (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF) ⟶
    arrowsFromSection p h F}

variable (ω) in
/-- The vertex `z₁` upstairs is the pullback of `z` at a vertex of the pulled back family. -/
def IsPulled (z : (arrowsPushforward p h F).left _⦋0⦌)
    (z₁ : (arrowsPushforward (pullback.snd p b) (pullback.snd h b)
      (pulledSection p h b F hF)).left _⦋0⦌) : Prop :=
  ∃ (n' : (pullback p b) _⦋0⦌)
    (fz : Over.mk (SSet.yonedaEquiv.symm n' ≫ pullback.fst p b) ⟶ arrowsPushforward p h F)
    (f₁ : Over.mk (SSet.yonedaEquiv.symm n') ⟶
      arrowsPushforward (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF)),
    endsPushforward.adjunctMap f₁ ≫ ω = triplesBaseMap p h b (SSet.yonedaEquiv.symm n') ≫
        endsPushforward.adjunctMap (T := Over.mk _) fz ∧
      fz.left.app _ (stdSimplex.obj₀Equiv.symm 0) = z ∧
      f₁.left.app _ (stdSimplex.obj₀Equiv.symm 0) = z₁

/-- Two vertices of a point are equal as maps from it when their values are. -/
theorem point_hom_ext {X : SSet.{u}} {f g : (Δ[0] : SSet.{u}) ⟶ X}
    (e : f.app _ (stdSimplex.obj₀Equiv.symm 0) = g.app _ (stdSimplex.obj₀Equiv.symm 0)) : f = g :=
  SSet.yonedaEquiv.injective (by
    have hpt : SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) = stdSimplex.obj₀Equiv.symm 0 :=
      SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
    rw [← Category.id_comp f, ← Category.id_comp g, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
      hpt, e])

variable (hω : ω ≫ sectionArrows.proj p (pullback.snd p h ≫ F) (pullback.fst p h) =
    sectionArrows.proj _ _ _ ≫ pairsMap p h b)
  (hωa : sectionArrows.arrow ω = sectionArrows.arrow (𝟙 _) ≫ pullback.fst p b)

include hω hωa in
/-- **Families pull back.** -/
theorem exists_pulled (φ : T ⟶ pullback p b)
    (fz : Over.mk (φ ≫ pullback.fst p b) ⟶ arrowsPushforward p h F) :
    ∃ f₁ : Over.mk φ ⟶
        arrowsPushforward (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF),
      endsPushforward.adjunctMap f₁ ≫ ω =
        triplesBaseMap p h b φ ≫ endsPushforward.adjunctMap (T := Over.mk _) fz := by
  obtain ⟨g, hg, hgω⟩ := exists_lift_arrowsBaseMap hF hω hωa
    (triplesBaseMap p h b φ ≫ endsPushforward.adjunctMap (T := Over.mk _) fz) (tripleEnd φ _)
    (by rw [Category.assoc, endsPushforward.adjunctMap_comp]; exact triplesBaseMap_end _ _ _ _)
  exact ⟨endsPushforward.lift (Over.mk φ) g hg, by rw [endsPushforward.adjunctMap_lift, hgω]⟩

include hωa in
/-- **Pullback of families is natural.** -/
theorem pulled_naturality {T' : SSet.{u}} {φ : T ⟶ pullback p b} {φ' : T' ⟶ pullback p b}
    (j : T' ⟶ T) (hj : j ≫ φ = φ')
    {fz : Over.mk (φ ≫ pullback.fst p b) ⟶ arrowsPushforward p h F}
    {f₁ : Over.mk φ ⟶
      arrowsPushforward (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF)}
    (hf₁ : endsPushforward.adjunctMap f₁ ≫ ω =
      triplesBaseMap p h b φ ≫ endsPushforward.adjunctMap (T := Over.mk _) fz)
    {fz' : Over.mk (φ' ≫ pullback.fst p b) ⟶ arrowsPushforward p h F}
    {f₁' : Over.mk φ' ⟶
      arrowsPushforward (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF)}
    (hf₁' : endsPushforward.adjunctMap f₁' ≫ ω =
      triplesBaseMap p h b φ' ≫ endsPushforward.adjunctMap (T := Over.mk _) fz')
    (he : j ≫ fz.left = fz'.left) : j ≫ f₁.left = f₁'.left := by
  let k : Over.mk φ' ⟶ Over.mk φ := Over.homMk j hj
  let k₂ : Over.mk (φ' ≫ pullback.fst p b) ⟶ Over.mk (φ ≫ pullback.fst p b) :=
    Over.homMk j ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst p b) hj))
  obtain rfl : fz' = k₂ ≫ fz := Over.OverMorphism.ext he.symm
  refine congrArg CommaMorphism.left
    (endsPushforward.hom_ext (arrowsBaseMap_hom_ext hF hωa ?_ ?_) : k ≫ f₁ = f₁')
  · rw [endsPushforward.adjunctMap_naturality, Category.assoc, hf₁, hf₁',
      endsPushforward.adjunctMap_naturality, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ endsPushforward.adjunctMap (T := Over.mk _) fz)
      (arrowTriplesMap_triplesBaseMap p h b j φ hj)
  · rw [endsPushforward.adjunctMap_comp, endsPushforward.adjunctMap_comp]

/-- The values of a pulled back family are the pullbacks of its values. -/
theorem isPulled_app (hω : ω ≫ sectionArrows.proj p (pullback.snd p h ≫ F) (pullback.fst p h) =
      sectionArrows.proj _ _ _ ≫ pairsMap p h b)
    (hωa : sectionArrows.arrow ω = sectionArrows.arrow (𝟙 _) ≫ pullback.fst p b)
    {φ : T ⟶ pullback p b} {fz : Over.mk (φ ≫ pullback.fst p b) ⟶ arrowsPushforward p h F}
    {f₁ : Over.mk φ ⟶
      arrowsPushforward (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF)}
    (hf₁ : endsPushforward.adjunctMap f₁ ≫ ω =
      triplesBaseMap p h b φ ≫ endsPushforward.adjunctMap (T := Over.mk _) fz) (τ : T _⦋0⦌) :
    IsPulled ω (fz.left.app _ τ) (f₁.left.app _ τ) := by
  let j : (Δ[0] : SSet.{u}) ⟶ T := SSet.yonedaEquiv.symm τ
  have hj : j ≫ φ = SSet.yonedaEquiv.symm (φ.app _ τ) := SSet.yonedaEquiv_symm_comp _ _
  let fz' : Over.mk (SSet.yonedaEquiv.symm (φ.app _ τ) ≫ pullback.fst p b) ⟶
      arrowsPushforward p h F :=
    Over.homMk (j ≫ fz.left) (by
      rw [Category.assoc, Over.w fz]
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ pullback.fst p b) hj))
  obtain ⟨f₁', hf₁'⟩ := exists_pulled hω hωa _ fz'
  have hjpt : j.app _ (stdSimplex.obj₀Equiv.symm 0) = τ := by
    simp only [j]
    rw [SSet.yonedaEquiv_symm_zero, const_app_zero]
  refine ⟨_, fz', f₁', hf₁', congrArg (fz.left.app _) hjpt, ?_⟩
  rw [← pulled_naturality hωa j hj hf₁ hf₁' rfl]
  exact congrArg (f₁.left.app _) hjpt

/-- The pullback of a vertex lies over its chosen vertex, with image that of the vertex. -/
theorem IsPulled.app_eq {z : (arrowsPushforward p h F).left _⦋0⦌}
    {z₁ : (arrowsPushforward (pullback.snd p b) (pullback.snd h b)
      (pulledSection p h b F hF)).left _⦋0⦌} (hz : IsPulled ω z z₁) :
    (pullback.fst p b).app _ ((arrowsPushforward (pullback.snd p b) (pullback.snd h b)
        (pulledSection p h b F hF)).hom.app _ z₁) = (arrowsPushforward p h F).hom.app _ z ∧
      b.app _ ((arrowsPushforwardProj (pullback.snd p b) (pullback.snd h b)
        (pulledSection p h b F hF)).app _ z₁) = (arrowsPushforwardProj p h F).app _ z := by
  obtain ⟨n', fz, f₁, -, rfl, rfl⟩ := hz
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have e : (SSet.yonedaEquiv.symm n').app _ pt = n' := by
    rw [SSet.yonedaEquiv_symm_zero, const_app_zero]
  have h₁ : (arrowsPushforward (pullback.snd p b) (pullback.snd h b)
      (pulledSection p h b F hF)).hom.app _ (f₁.left.app _ pt) = n' := by
    rw [← NatTrans.comp_app_apply, Over.w f₁]
    exact e
  have hz : (arrowsPushforward p h F).hom.app _ (fz.left.app _ pt) =
      (pullback.fst p b).app _ n' := by
    rw [← NatTrans.comp_app_apply, Over.w fz]
    exact congrArg ((pullback.fst p b).app _) e
  refine ⟨(congrArg ((pullback.fst p b).app _) h₁).trans hz.symm, ?_⟩
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply, h₁, hz, ← NatTrans.comp_app_apply,
    ← NatTrans.comp_app_apply, pullback.condition]

include hω hωa in
/-- A vertex pulls back to every vertex of `B'` over its image. -/
theorem exists_isPulled (z : (arrowsPushforward p h F).left _⦋0⦌) (y' : B' _⦋0⦌)
    (hy : b.app _ y' = (arrowsPushforwardProj p h F).app _ z) :
    ∃ z₁, IsPulled ω z z₁ ∧ (arrowsPushforwardProj (pullback.snd p b) (pullback.snd h b)
      (pulledSection p h b F hF)).app _ z₁ = y' := by
  let fzm : (Δ[0] : SSet.{u}) ⟶ (arrowsPushforward p h F).left := SSet.yonedaEquiv.symm z
  let φ : (Δ[0] : SSet.{u}) ⟶ pullback p b := pullback.lift (fzm ≫ (arrowsPushforward p h F).hom)
    (SSet.yonedaEquiv.symm y') (by
      rw [SSet.yonedaEquiv_symm_comp y', Category.assoc, SSet.yonedaEquiv_symm_comp, hy])
  let fz : Over.mk (φ ≫ pullback.fst p b) ⟶ arrowsPushforward p h F :=
    Over.homMk fzm (pullback.lift_fst _ _ _).symm
  obtain ⟨f₁, hf₁⟩ := exists_pulled hω hωa φ fz
  refine ⟨_, by
    have := isPulled_app hω hωa hf₁ (stdSimplex.obj₀Equiv.symm 0)
    rwa [show fz.left.app _ (stdSimplex.obj₀Equiv.symm 0) = z by
      change fzm.app _ _ = z
      simp only [fzm]
      rw [SSet.yonedaEquiv_symm_zero, const_app_zero]] at this, ?_⟩
  change (pullback.snd p b).app _ ((f₁.left ≫ _).app _ _) = y'
  rw [Over.w f₁]
  change (φ ≫ pullback.snd p b).app _ _ = y'
  rw [pullback.lift_snd, SSet.yonedaEquiv_symm_zero, const_app_zero]

include hωa in
/-- The pullback of a vertex at a vertex of `B'` is unique. -/
theorem IsPulled.unique {z : (arrowsPushforward p h F).left _⦋0⦌}
    {z₁ z₂ : (arrowsPushforward (pullback.snd p b) (pullback.snd h b)
      (pulledSection p h b F hF)).left _⦋0⦌} (h₁ : IsPulled ω z z₁) (h₂ : IsPulled ω z z₂)
    (e : (arrowsPushforwardProj (pullback.snd p b) (pullback.snd h b)
        (pulledSection p h b F hF)).app _ z₁ = (arrowsPushforwardProj (pullback.snd p b)
        (pullback.snd h b) (pulledSection p h b F hF)).app _ z₂) : z₁ = z₂ := by
  have hn : (arrowsPushforward (pullback.snd p b) (pullback.snd h b)
      (pulledSection p h b F hF)).hom.app _ z₁ = (arrowsPushforward (pullback.snd p b)
      (pullback.snd h b) (pulledSection p h b F hF)).hom.app _ z₂ := by
    refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
    · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h₁.app_eq.1, h₂.app_eq.1]
    · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      exact congrArg _ e
  obtain ⟨n, fz, f₁, hf₁, hfz, rfl⟩ := h₁
  obtain ⟨n₂, fz₂, f₂, hf₂, hfz₂, rfl⟩ := h₂
  have hw : ∀ {m : (pullback p b) _⦋0⦌} (f : Over.mk (SSet.yonedaEquiv.symm m) ⟶
      arrowsPushforward (pullback.snd p b) (pullback.snd h b) (pulledSection p h b F hF)),
      (arrowsPushforward (pullback.snd p b) (pullback.snd h b)
        (pulledSection p h b F hF)).hom.app _ (f.left.app _ (stdSimplex.obj₀Equiv.symm 0)) = m :=
    fun f => by
      rw [← NatTrans.comp_app_apply, Over.w f]
      change (SSet.yonedaEquiv.symm _).app _ _ = _
      rw [SSet.yonedaEquiv_symm_zero, const_app_zero]
  obtain rfl : n = n₂ := (hw f₁).symm.trans (hn.trans (hw f₂))
  refine congrArg (fun φ => φ.app _ (stdSimplex.obj₀Equiv.symm 0)) (?_ : f₁.left = f₂.left)
  rw [← pulled_naturality hωa (𝟙 _) (Category.id_comp _) hf₁ hf₂ (by
    rw [Category.id_comp]
    exact point_hom_ext (hfz.trans hfz₂.symm))]
  exact (Category.id_comp _).symm

include hω hωa in
/-- **A vertex with fibrewise initial pullback is fibrewise initial.** -/
theorem IsPulled.isFibrewiseInitialOver (hb : SSet.leftFibrations b)
    {z : (arrowsPushforward p h F).left _⦋0⦌}
    {z₁ : (arrowsPushforward (pullback.snd p b) (pullback.snd h b)
      (pulledSection p h b F hF)).left _⦋0⦌} (hz : IsPulled ω z z₁)
    (hi : IsFibrewiseInitialOver (arrowsPushforwardProj (pullback.snd p b) (pullback.snd h b)
      (pulledSection p h b F hF)) (𝟙 B') z₁) :
    IsFibrewiseInitialOver (arrowsPushforwardProj p h F) (𝟙 B) z := by
  obtain ⟨n', fz, f₁, hf₁, rfl, rfl⟩ := hz
  exact (isFibrewiseInitialOver_of_pulled hb hF hω hωa n' fz f₁ hf₁ hi).2

include hω hωa in
/-- **Edges pull back, keeping coCartesian images.** -/
theorem exists_pulled_edge (hp : IsCoCartesianFibration p)
    (x : (arrowsPushforward p h F).left _⦋1⦌) (e' : B' _⦋1⦌)
    (he : b.app _ e' = (arrowsPushforwardProj p h F).app _ x) :
    ∃ x₁ : (arrowsPushforward (pullback.snd p b) (pullback.snd h b)
        (pulledSection p h b F hF)).left _⦋1⦌,
      (arrowsPushforwardProj (pullback.snd p b) (pullback.snd h b)
        (pulledSection p h b F hF)).app _ x₁ = e' ∧
      (∀ i, IsPulled ω ((arrowsPushforward p h F).left.δ i x)
        ((arrowsPushforward (pullback.snd p b) (pullback.snd h b)
          (pulledSection p h b F hF)).left.δ i x₁)) ∧
      (IsCoCartesianEdge p ((arrowsPushforward p h F).hom.app _ x) →
        IsCoCartesianEdge (pullback.snd p b) ((arrowsPushforward (pullback.snd p b)
          (pullback.snd h b) (pulledSection p h b F hF)).hom.app _ x₁)) := by
  let xm : (Δ[1] : SSet.{u}) ⟶ (arrowsPushforward p h F).left := SSet.yonedaEquiv.symm x
  let φ : (Δ[1] : SSet.{u}) ⟶ pullback p b := pullback.lift (xm ≫ (arrowsPushforward p h F).hom)
    (SSet.yonedaEquiv.symm e') (by
      rw [SSet.yonedaEquiv_symm_comp e', Category.assoc, SSet.yonedaEquiv_symm_comp, he])
  let fz : Over.mk (φ ≫ pullback.fst p b) ⟶ arrowsPushforward p h F :=
    Over.homMk xm (pullback.lift_fst _ _ _).symm
  obtain ⟨f₁, hf₁⟩ := exists_pulled hω hωa φ fz
  refine ⟨SSet.yonedaEquiv f₁.left, ?_, fun i => ?_, fun hx => ?_⟩
  · rw [← SSet.yonedaEquiv_comp, ← Category.assoc, Over.w f₁]
    change SSet.yonedaEquiv (φ ≫ pullback.snd p b) = e'
    rw [pullback.lift_snd, Equiv.apply_symm_apply]
  · have := isPulled_app hω hωa hf₁ (stdSimplex.obj₀Equiv.symm i.rev)
    rw [← δ_yonedaEquiv_eq_app, ← δ_yonedaEquiv_eq_app] at this
    convert this using 3
    exact (SSet.yonedaEquiv.apply_symm_apply x).symm
  · rw [← Straightening.isCoCartesianEdge_app_iff_of_isPullback hp
      (IsPullback.of_hasPullback p b), ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
    rw [Over.w f₁]
    change IsCoCartesianEdge p (SSet.yonedaEquiv (φ ≫ pullback.fst p b))
    rw [pullback.lift_fst, SSet.yonedaEquiv_comp]
    simp only [xm, Equiv.apply_symm_apply]
    exact hx

include hω hωa in
/-- **The pullback of a fibrewise initial vertex is fibrewise initial**, when some vertex over the
same vertex of `B'` is. -/
theorem IsPulled.isFibrewiseInitialOver_pulled [Quasicategory B] (hb : SSet.leftFibrations b)
    (hp : IsCoCartesianFibration p) (hFe : ∀ e, IsCoCartesianEdge p (F.app _ e))
    {z : (arrowsPushforward p h F).left _⦋0⦌}
    {z₁ z' : (arrowsPushforward (pullback.snd p b) (pullback.snd h b)
      (pulledSection p h b F hF)).left _⦋0⦌} (hz : IsPulled ω z z₁)
    (hzi : IsFibrewiseInitialOver (arrowsPushforwardProj p h F) (𝟙 B) z)
    (hz' : IsFibrewiseInitialOver (arrowsPushforwardProj (pullback.snd p b) (pullback.snd h b)
      (pulledSection p h b F hF)) (𝟙 B') z')
    (e : (arrowsPushforwardProj (pullback.snd p b) (pullback.snd h b)
        (pulledSection p h b F hF)).app _ z' = (arrowsPushforwardProj (pullback.snd p b)
        (pullback.snd h b) (pulledSection p h b F hF)).app _ z₁) :
    IsFibrewiseInitialOver (arrowsPushforwardProj (pullback.snd p b) (pullback.snd h b)
      (pulledSection p h b F hF)) (𝟙 B') z₁ := by
  have := hp.1
  have := hb.innerFibration
  have : Quasicategory B' := quasicategory_of_innerFibration b
  have : Quasicategory N := quasicategory_of_innerFibration p
  have hp' : IsCoCartesianFibration (pullback.snd p b) :=
    hp.of_isPullback (IsPullback.of_hasPullback p b)
  have := hp'.1
  have : Quasicategory (pullback p b) := quasicategory_of_innerFibration (pullback.snd p b)
  have hr : SSet.leftFibrations (arrowsPushforward p h F).hom :=
    leftFibrations_arrowsPushforward hF hFe
  have hr' : SSet.leftFibrations (arrowsPushforward (pullback.snd p b) (pullback.snd h b)
      (pulledSection p h b F hF)).hom := leftFibrations_arrowsPushforward (pulledSection_snd hF)
    fun e => (Straightening.isCoCartesianEdge_app_iff_of_isPullback hp
      (IsPullback.of_hasPullback p b) _).1 (by
        rw [← NatTrans.comp_app_apply, pulledSection_fst, NatTrans.comp_app_apply]
        exact hFe _)
  have := hr'.innerFibration
  have := hr.innerFibration
  have : InnerFibration (arrowsPushforwardProj p h F) :=
    ⟨innerFibrations.comp_mem _ _ hr.innerFibration.mem hp.1.mem⟩
  have : InnerFibration (arrowsPushforwardProj (pullback.snd p b) (pullback.snd h b)
      (pulledSection p h b F hF)) :=
    ⟨innerFibrations.comp_mem _ _ hr'.innerFibration.mem hp'.1.mem⟩
  have : Quasicategory (arrowsPushforward (pullback.snd p b) (pullback.snd h b)
      (pulledSection p h b F hF)).left :=
    quasicategory_of_innerFibration (arrowsPushforward (pullback.snd p b) (pullback.snd h b)
      (pulledSection p h b F hF)).hom
  have : Quasicategory (arrowsPushforward p h F).left :=
    quasicategory_of_innerFibration (arrowsPushforward p h F).hom
  -- a pullback that is initial
  obtain ⟨n₂, fz₂, f₂, hf₂, hn₂, hz₂i⟩ :=
    exists_pulled_isFibrewiseInitialOver hb hp hF hFe hω hωa z' hz'
  let y' := (arrowsPushforwardProj (pullback.snd p b) (pullback.snd h b)
    (pulledSection p h b F hF)).app _ z₁
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hp₂ : IsPulled ω (fz₂.left.app _ pt) (f₂.left.app _ pt) := ⟨n₂, fz₂, f₂, hf₂, rfl, rfl⟩
  have hy₂ : (arrowsPushforwardProj (pullback.snd p b) (pullback.snd h b)
      (pulledSection p h b F hF)).app _ (f₂.left.app _ pt) = y' := by
    change (pullback.snd p b).app _ ((f₂.left ≫ _).app _ pt) = y'
    rw [Over.w f₂]
    change (pullback.snd p b).app _ ((SSet.yonedaEquiv.symm n₂).app _ pt) = y'
    rw [SSet.yonedaEquiv_symm_zero, const_app_zero, hn₂, e]
  obtain ⟨ε, hεi, hεπ⟩ := (hp₂.isFibrewiseInitialOver hω hωa hb hz₂i).exists_edge hzi
    (y := b.app _ y') (hp₂.app_eq.2.symm.trans (congrArg (b.app _) hy₂))
    hz.app_eq.2.symm
  obtain ⟨ε₁, hε₁π, hε₁p, hε₁c⟩ := exists_pulled_edge hω hωa hp ε.edge (B'.σ 0 y')
    (by rw [hεπ, σ_naturality_apply])
  have hsrc : (arrowsPushforward (pullback.snd p b) (pullback.snd h b)
      (pulledSection p h b F hF)).left.δ 1 ε₁ = f₂.left.app _ pt := by
    refine IsPulled.unique hωa ?_ hp₂ ?_
    · have := hε₁p 1
      rwa [ε.src_eq] at this
    · rw [SSet.δ_naturality_apply, hε₁π, hy₂]
      exact δ_comp_σ_succ_apply (i := (0 : Fin 1)) y'
  have htgt : (arrowsPushforward (pullback.snd p b) (pullback.snd h b)
      (pulledSection p h b F hF)).left.δ 0 ε₁ = z₁ := by
    refine IsPulled.unique hωa ?_ hz ?_
    · have := hε₁p 0
      rwa [ε.tgt_eq] at this
    · rw [SSet.δ_naturality_apply, hε₁π]
      exact δ_comp_σ_self_apply (i := (0 : Fin 1)) y'
  have hεr : IsCoCartesianEdge p ((arrowsPushforward p h F).hom.app _ ε.edge) := by
    obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct hεi
    exact isCoCartesianEdge_of_isInvertibleEdge hp.1 (ε.map _) ⟨(I.map _).ofEq rfl⟩
  refine IsFibrewiseInitialOver.of_edge hz₂i (Edge.mk ε₁ hsrc htgt)
    ((isInvertibleEdge_iff_edge _).2 (hr'.isInvertibleEdge_of_map ?_)) hε₁π
  exact (hε₁c hεr).invStruct_of_degenerate (s := y') hε₁π

end InfinityCat.arrowsPushforward
