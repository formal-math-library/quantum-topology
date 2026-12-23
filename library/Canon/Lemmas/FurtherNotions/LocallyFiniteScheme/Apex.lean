import Canon.Lemmas.FoundationalLemmas.Joyal.Isofibration
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.Filtered.DiagramPointsColimit
import Canon.Lemmas.InfinityCat.PathFibreProduct.Invariance

/-!
# Filtered colimits at one point of a family of squares

Over a filtered diagram with a cocone, the paths of a left fibration over the legs that end at one
point are eventually trivial exactly when the colimit is preserved near that point.  For a left
fibration that is local along a family of squares this holds at the apex of a square as soon as it
holds at the other three corners: the points over the squares are those over the cospans, which
are a fibre product of the points at the corners.

## Main results

* `FurtherNotions.LocallyFiniteScheme.eventuallyTrivial_push_iff`
* `FurtherNotions.LocallyFiniteScheme.eventuallyTrivial_apex`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open MorphismProperty SSet SSet.Eventual InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace FurtherNotions.LocallyFiniteScheme

variable {E E' K : SSet.{u}}

/-- A trivial fibration over the base preserves and reflects eventual triviality. -/
theorem eventuallyTrivial_comp_iff_of_rlp [Quasicategory K] {ρ : E ⟶ E'} {π : E' ⟶ K}
    (hρ : (monomorphisms SSet.{u}).rlp ρ) (hρl : leftFibrations ρ) (hπ : leftFibrations π) :
    EventuallyTrivial (ρ ≫ π) (𝟙 K) ↔ EventuallyTrivial π (𝟙 K) := by
  refine ⟨fun h n k u' v hu hv => ?_, fun h => EventuallyTrivial.comp hρl hπ
    (leftHornInclusions.{u}.rlp.id_mem K)
    (EventuallyTrivial.of_rlp fun n => hρ _ (monomorphisms.infer_property _)) h⟩
  obtain ⟨u, -, rfl⟩ := exists_lift_of_rlp_mono hρ (⊥ : (∂Δ[n] : SSet.{u}).Subcomplex).ι
    (Subcomplex.isInitialBot.to E) u' (Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨k', e, H, U, hH, hH₀, hU, hU₀, w, hwi, hw⟩ := h n k u v (by rwa [← Category.assoc]) hv
  exact ⟨k', e, H, U ≫ ρ, hH, hH₀, by rw [Category.assoc, hU], by rw [← hU₀, Category.assoc],
    w ≫ ρ, by rw [reassoc_of% hwi], by rw [Category.assoc, hw]⟩

variable {Y Y' S B : SSet.{u}} {p : Y ⟶ S} {p' : Y' ⟶ B} {g : Y' ⟶ Y} {f : B ⟶ S}
  (w : g ≫ p = p' ≫ f) {h : K ⊗ Δ[1] ⟶ B} (y : Y' _⦋0⦌)

/-- The image of the paths over a cocone under a map of the total spaces. -/
def conePointsPush : conePoints p' h y ⟶ conePoints p (h ≫ f) (g.app _ y) :=
  conePointsMk (conePointsEval (𝟙 _) ≫ g) (conePointsBase p' h y)
    (by rw [Category.assoc, w, ← Category.assoc, conePointsEval_comp, Category.id_comp,
      Category.assoc])
    (by rw [← Category.assoc, ι₁_conePointsEval, const_comp])

/-- The image of a family of paths evaluates to the image of its homotopy. -/
theorem conePointsEval_push {A : SSet.{u}} (a : A ⟶ conePoints p' h y) :
    conePointsEval (a ≫ conePointsPush w y) = conePointsEval a ≫ g := by
  rw [← conePointsEval_naturality, conePointsPush, conePointsEval_mk, ← Category.assoc,
    conePointsEval_naturality, Category.comp_id]

/-- The image of a family of paths lies over the same vertices. -/
@[reassoc]
theorem conePointsPush_base :
    conePointsPush w y ≫ conePointsBase p (h ≫ f) (g.app _ y) = conePointsBase p' h y :=
  conePointsMk_base _ _ _ _

/-- When the total space is, up to a trivial fibration, pulled back from the base, the paths over
a cocone form a trivial fibration over those over its image. -/
theorem rlp_conePointsPush (hend : ι₁ ≫ h = const (p'.app _ y))
    (hr : (monomorphisms SSet.{u}).rlp (pullback.lift g p' w : Y' ⟶ pullback p f)) :
    (monomorphisms SSet.{u}).rlp (conePointsPush (h := h) w y) := by
  intro A A' j hj
  have : Mono j := hj
  refine ⟨fun {r b} sq => ⟨⟨Classical.choice ?_⟩⟩⟩
  let v₁ : Δ[0] ⟶ (Δ[1] : SSet.{u}) := const (stdSimplex.obj₀Equiv.symm 1)
  have : Mono v₁ := mono_of_mono_fac (show v₁ ≫ stdSimplex.isTerminalObj₀.from _ = 𝟙 _ from
    stdSimplex.isTerminalObj₀.hom_ext _ _)
  have ev : ∀ T : SSet.{u}, T ◁ v₁ = fst _ _ ≫ ι₁ := fun T ↦ by
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerLeft_fst, Category.assoc, ι₁_fst, Category.comp_id]
    · rw [whiskerLeft_snd, Category.assoc, ι₁_snd, comp_const, comp_const]
  let t := b ≫ conePointsBase p (h ≫ f) (g.app _ y)
  let β : A' ⊗ Δ[1] ⟶ pullback p f := pullback.lift (conePointsEval b) (t ▷ Δ[1] ≫ h)
    (by rw [conePointsEval_comp, Category.assoc])
  have hrb : r ≫ conePointsBase p' h y = j ≫ t := by
    rw [← reassoc_of% sq.w, conePointsPush_base]
  have hre : conePointsEval r ≫ g = j ▷ Δ[1] ≫ conePointsEval b := by
    rw [← conePointsEval_push w, sq.w, conePointsEval_naturality]
  let po := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) j v₁
  have : Mono po.ι := FoundationalLemmas.Joyal.mono_pushoutProduct j v₁
  have hinl : po.inl ≫ po.ι = A' ◁ v₁ := po.inl_ι
  have hinr : po.inr ≫ po.ι = j ▷ Δ[1] := po.inr_ι
  let top : po.pt ⟶ Y' := po.isPushout.desc (const y) (conePointsEval r) (by
    change j ▷ _ ≫ const y = A ◁ v₁ ≫ _
    rw [ev, Category.assoc, ι₁_conePointsEval, comp_const, comp_const])
  have htl : po.inl ≫ top = const y := po.isPushout.inl_desc _ _ _
  have htr : po.inr ≫ top = conePointsEval r := po.isPushout.inr_desc _ _ _
  obtain ⟨L, hL, hLβ⟩ := exists_lift_of_rlp_mono hr po.ι top β (by
    refine po.isPushout.hom_ext ?_ ?_
    · rw [reassoc_of% htl, reassoc_of% hinl, ev]
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst, Category.assoc,
          ι₁_conePointsEval, comp_const, const_comp]
      · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd, Category.assoc,
          ι₁_comp_assoc, hend, comp_const, comp_const, const_comp]
    · rw [reassoc_of% htr, reassoc_of% hinr]
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst, hre]
      · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd,
          conePointsEval_comp, hrb, comp_whiskerRight_assoc])
  have hLg : L ≫ g = conePointsEval b :=
    (congrArg (L ≫ ·) (pullback.lift_fst g p' w)).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst p f) hLβ).trans
        (pullback.lift_fst _ _ _)))
  have hLp : L ≫ p' = t ▷ Δ[1] ≫ h :=
    (congrArg (L ≫ ·) (pullback.lift_snd g p' w)).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.snd p f) hLβ).trans
        (pullback.lift_snd _ _ _)))
  have hL₁ : ι₁ ≫ L = const y := by
    have h' : (A' ◁ v₁) ≫ L = const y := by rw [← hinl, Category.assoc, hL, htl]
    have h'' := congrArg (lift (𝟙 A') (stdSimplex.isTerminalObj₀.from A') ≫ ·) h'
    rwa [ev, Category.assoc, lift_fst_assoc, Category.id_comp, comp_const] at h''
  refine ⟨⟨conePointsMk L t hLp hL₁, ?_, ?_⟩⟩
  · refine conePoints_hom_ext ?_ ?_
    · rw [← conePointsEval_naturality, conePointsEval_mk, ← hinr, Category.assoc, hL, htr]
    · rw [Category.assoc, conePointsMk_base, hrb]
  · refine conePoints_hom_ext ?_ ?_
    · rw [conePointsEval_push, conePointsEval_mk, hLg]
    · rw [Category.assoc, conePointsPush_base, conePointsMk_base]

/-- Eventual triviality of the paths depends only on the cocone and the point. -/
theorem eventuallyTrivial_congr {h h' : K ⊗ Δ[1] ⟶ S} {z z' : Y _⦋0⦌} (e : h = h') (e' : z = z') :
    EventuallyTrivial (conePointsBase p h z) (𝟙 K) ↔
      EventuallyTrivial (conePointsBase p h' z') (𝟙 K) := by
  subst e e'
  rfl

/-- Eventual triviality of the paths is seen on the image when the total space is pulled back up
to a trivial fibration. -/
theorem eventuallyTrivial_push_iff [Quasicategory K] (hp : leftFibrations p)
    (hend : ι₁ ≫ h = const (p'.app _ y))
    (hr : (monomorphisms SSet.{u}).rlp (pullback.lift g p' w : Y' ⟶ pullback p f)) :
    EventuallyTrivial (conePointsBase p' h y) (𝟙 K) ↔
      EventuallyTrivial (conePointsBase p (h ≫ f) (g.app _ y)) (𝟙 K) := by
  have hw := rlp_conePointsPush (h := h) w y hend hr
  rw [← conePointsPush_base w y]
  refine eventuallyTrivial_comp_iff_of_rlp hw (leftFibrations.of_rlp_monomorphisms hw)
    (leftFibrations_conePointsBase hp ?_)
  rw [reassoc_of% hend, const_comp]
  have := ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) y
  exact congrArg const this.symm

/-- A trivial fibration over the base preserves and reflects eventual triviality of paths. -/
theorem eventuallyTrivial_conePoints_iff_of_rlp [Quasicategory K] {p₁ : Y' ⟶ S} {a : Y' ⟶ Y}
    (ha : a ≫ p = p₁) (hp : leftFibrations p) (hr : (monomorphisms SSet.{u}).rlp a)
    {h : K ⊗ Δ[1] ⟶ S} (y : Y' _⦋0⦌) (hend : ι₁ ≫ h = const (p₁.app _ y)) :
    EventuallyTrivial (conePointsBase p₁ h y) (𝟙 K) ↔
      EventuallyTrivial (conePointsBase p h (a.app _ y)) (𝟙 K) := by
  have w : a ≫ p = p₁ ≫ 𝟙 S := by rw [ha, Category.comp_id]
  refine (eventuallyTrivial_push_iff w y hp hend ?_).trans
    (eventuallyTrivial_congr (Category.comp_id h) rfl)
  have e : pullback.lift a p₁ w ≫ pullback.fst p (𝟙 S) = a := pullback.lift_fst _ _ _
  have e' : a ≫ inv (pullback.fst p (𝟙 S)) = pullback.lift a p₁ w :=
    (IsIso.comp_inv_eq _).2 e.symm
  rw [← e']
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ hr (MorphismProperty.of_isIso _ _)

section Diagrams

variable {L : SSet.{u}} {ψ : L ⊗ B ⟶ S} {W : Over S}

/-- The points over diagrams with an initial vertex are pulled back, up to a trivial fibration,
along the values there. -/
theorem rlp_diagramPointsValue (hW : leftFibrations W.hom) {v : L _⦋0⦌}
    (hv : leftAnodyne (const v : (Δ[0] : SSet.{u}) ⟶ L)) {f : B ⟶ S}
    (hf : lift (const v) (𝟙 B) ≫ ψ = f)
    (w : diagramPointsValue ψ W v ≫ W.hom = (diagramPoints ψ W).hom ≫ f) :
    (monomorphisms SSet.{u}).rlp
      (pullback.lift (diagramPointsValue ψ W v) (diagramPoints ψ W).hom w :
        (diagramPoints ψ W).left ⟶ pullback W.hom f) := by
  have : Mono (const v : (Δ[0] : SSet.{u}) ⟶ L) := mono_of_mono_fac
    (show _ ≫ stdSimplex.isTerminalObj₀.from L = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _)
  let φ := ((const v : (Δ[0] : SSet.{u}) ⟶ L) ▷ B) ≫ ψ
  have e : lift (stdSimplex.isTerminalObj₀.from B) (𝟙 B) ≫ φ = lift (const v) (𝟙 B) ≫ ψ := by
    simp only [φ, ← Category.assoc]
    exact congrArg (· ≫ ψ) (CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const]) (by simp))
  obtain rfl := e.trans hf
  let r := diagramPointsMap (W := W) (const v) (rfl : _ = φ)
  have hr : pullback.lift (diagramPointsValue ψ W v) (diagramPoints ψ W).hom w =
      r.left ≫ (isPullback_diagramPointsPoint (W := W) φ).isoPullback.hom := by
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst, Category.assoc, IsPullback.isoPullback_hom_fst]
      have h₁ : r.left ≫ lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) =
          lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ ((Δ[0] : SSet.{u}) ◁ r.left) :=
        CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
      have h₂ : lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
          ((const v : (Δ[0] : SSet.{u}) ⟶ L) ▷ (diagramPoints ψ W).left) =
            lift (const v) (𝟙 _) :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const]) (by simp)
      have h₃ := diagramPointsEval_map (W := W) (const v) (rfl : _ = φ) (𝟙 _)
      rw [Category.id_comp] at h₃
      rw [reassoc_of% h₁, diagramPointsEval_naturality, Category.comp_id, h₃, reassoc_of% h₂,
        diagramPointsEval, Category.id_comp]
    · rw [pullback.lift_snd, Category.assoc, IsPullback.isoPullback_hom_snd,
        CategoryTheory.Over.w]
  rw [hr]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ (rlp_diagramPointsMap_of_leftAnodyne hW hv rfl)
    (MorphismProperty.of_isIso _ _)

/-- The value of a point over diagrams lies over that of its diagram. -/
theorem diagramPointsValue_comp (v : L _⦋0⦌) : diagramPointsValue ψ W v ≫ W.hom =
    (diagramPoints ψ W).hom ≫ lift (const v) (𝟙 B) ≫ ψ := by
  rw [diagramPointsValue_hom, ← Category.assoc (diagramPoints ψ W).hom, comp_lift, comp_const,
    Category.comp_id]

/-- Paths of points over diagrams with an initial vertex are eventually trivial when those of the
values there are. -/
theorem eventuallyTrivial_diagramPoints_iff [Quasicategory K] (hW : leftFibrations W.hom)
    {v : L _⦋0⦌} (hv : leftAnodyne (const v : (Δ[0] : SSet.{u}) ⟶ L)) {h : K ⊗ Δ[1] ⟶ B}
    (z : (diagramPoints ψ W).left _⦋0⦌) (hend : ι₁ ≫ h = const ((diagramPoints ψ W).hom.app _ z)) :
    EventuallyTrivial (conePointsBase (diagramPoints ψ W).hom h z) (𝟙 K) ↔
      EventuallyTrivial (conePointsBase W.hom (h ≫ lift (const v) (𝟙 B) ≫ ψ)
        ((diagramPointsValue ψ W v).app _ z)) (𝟙 K) :=
  eventuallyTrivial_push_iff (diagramPointsValue_comp v) z hW hend
    (rlp_diagramPointsValue hW hv rfl (diagramPointsValue_comp v))

/-- The values of restricted points are the values. -/
theorem diagramPointsMap_value {L' : SSet.{u}} (a : L' ⟶ L) {ψ' : L' ⊗ B ⟶ S}
    (e : (a ▷ B) ≫ ψ = ψ') (v : L' _⦋0⦌) :
    (diagramPointsMap (W := W) a e).left ≫ diagramPointsValue ψ' W v =
      diagramPointsValue ψ W (a.app _ v) := by
  let r := diagramPointsMap (W := W) a e
  have h₁ : r.left ≫ lift (const v) (𝟙 _) = lift (const v) (𝟙 _) ≫ (L' ◁ r.left) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const]) (by simp)
  have h₂ : lift (const v) (𝟙 (diagramPoints ψ W).left) ≫ (a ▷ (diagramPoints ψ W).left) =
      lift (const (a.app _ v)) (𝟙 _) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [const_comp]) (by simp)
  have h₃ := diagramPointsEval_map (W := W) a e (𝟙 _)
  rw [Category.id_comp] at h₃
  have h₄ : ∀ {M : SSet.{u}} {χ : M ⊗ B ⟶ S} (l : M _⦋0⦌), diagramPointsValue χ W l =
      lift (const l) (𝟙 _) ≫ diagramPointsEval (𝟙 (diagramPoints χ W).left) := fun l => by
    rw [diagramPointsEval, Category.id_comp]
  rw [h₄, h₄, reassoc_of% h₁, diagramPointsEval_naturality, Category.comp_id, h₃,
    reassoc_of% h₂]

/-- Eventual triviality of paths of points over restricted diagrams with an initial vertex. -/
theorem eventuallyTrivial_restrict [Quasicategory K] (hW : leftFibrations W.hom) {L' : SSet.{u}}
    (a : L' ⟶ L) {ψ' : L' ⊗ B ⟶ S} (e : (a ▷ B) ≫ ψ = ψ') {v : L' _⦋0⦌}
    (hv : leftAnodyne (const v : (Δ[0] : SSet.{u}) ⟶ L')) {h : K ⊗ Δ[1] ⟶ B}
    (z : (diagramPoints ψ W).left _⦋0⦌) (hend : ι₁ ≫ h = const ((diagramPoints ψ W).hom.app _ z))
    (hc : EventuallyTrivial (conePointsBase W.hom (h ≫ lift (const (a.app _ v)) (𝟙 B) ≫ ψ)
      ((diagramPointsValue ψ W (a.app _ v)).app _ z)) (𝟙 K)) :
    EventuallyTrivial (conePointsBase (diagramPoints ψ' W).hom h
      ((diagramPointsMap (W := W) a e).left.app _ z)) (𝟙 K) := by
  have hz : (diagramPoints ψ' W).hom.app _ ((diagramPointsMap (W := W) a e).left.app _ z) =
      (diagramPoints ψ W).hom.app _ z := ConcreteCategory.congr_hom
    (NatTrans.congr_app (CategoryTheory.Over.w (diagramPointsMap (W := W) a e)) (op ⦋0⦌)) z
  have e₁ : h ≫ lift (const (a.app _ v)) (𝟙 B) ≫ ψ = h ≫ lift (const v) (𝟙 B) ≫ ψ' := by
    rw [← e, lift_whiskerRight_assoc, const_comp]
  have e₂ : (diagramPointsValue ψ W (a.app _ v)).app (op ⦋0⦌) z =
      (diagramPointsValue ψ' W v).app (op ⦋0⦌)
        ((diagramPointsMap (W := W) a e).left.app (op ⦋0⦌) z) := by
    rw [← diagramPointsMap_value (W := W) a e v, NatTrans.comp_app, ConcreteCategory.comp_apply]
  exact (eventuallyTrivial_diagramPoints_iff hW hv _ (by rw [hz, hend])).2
    ((eventuallyTrivial_congr e₁ e₂).1 hc)

end Diagrams

/-- **Eventual triviality in a pullback.** -/
theorem eventuallyTrivial_of_isPullback [Quasicategory K] {Y₁ Y₂ Y₃ : SSet.{u}}
    {p₁ : Y₁ ⟶ S} {p₂ : Y₂ ⟶ S} {p₃ : Y₃ ⟶ S} {α : Y ⟶ Y₁} {β : Y ⟶ Y₂} {a : Y₁ ⟶ Y₃}
    {b : Y₂ ⟶ Y₃} (sq : IsPullback α β a b) (ha : a ≫ p₃ = p₁) (hb : b ≫ p₃ = p₂)
    (hβ : β ≫ p₂ = p) (hal : leftFibrations a) (hp₂ : leftFibrations p₂)
    (hp₃ : leftFibrations p₃) {h : K ⊗ Δ[1] ⟶ S} {y : Y _⦋0⦌} (hend : ι₁ ≫ h = const (p.app _ y))
    (h₁ : EventuallyTrivial (conePointsBase p₁ h (α.app _ y)) (𝟙 K))
    (h₂ : EventuallyTrivial (conePointsBase p₂ h (β.app _ y)) (𝟙 K))
    (h₃ : EventuallyTrivial (conePointsBase p₃ h (a.app _ (α.app _ y))) (𝟙 K)) :
    EventuallyTrivial (conePointsBase p h y) (𝟙 K) := by
  have hp₁ : leftFibrations p₁ := ha ▸ hal.comp hp₃
  have hα : α ≫ p₁ = p := by rw [← ha, reassoc_of% sq.w, hb, hβ]
  have hβl : leftFibrations β := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq hal
  have hp : leftFibrations p := hβ ▸ hβl.comp hp₂
  have hy₂ : p₂.app _ (β.app _ y) = p.app _ y := by rw [← hβ]; rfl
  have hy₃ : p₃.app _ (a.app _ (α.app _ y)) = p.app _ y := by rw [← hα, ← ha]; rfl
  have hy' : b.app _ (β.app _ y) = a.app _ (α.app _ y) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) y).symm
  let A := conePointsMap (h := h) a ha (y := α.app _ y) rfl
  let β' := conePointsMap (h := h) β hβ (y := y) rfl
  have hsq := isPullback_conePointsMap (h := h) sq ha hb hα hβ (y := y) rfl rfl rfl hy'
  have hπ₂ := leftFibrations_conePointsBase (h := h) hp₂ (by rw [hy₂, hend])
  have hπ₃ := leftFibrations_conePointsBase (h := h) hp₃ (by rw [hy₃, hend])
  have hAl : leftFibrations A := leftFibrations_conePointsMap a ha _ hal
  have tA : EventuallyTrivial A (conePointsBase p₃ h _) := by
    refine EventuallyTrivial.of_comp hAl hπ₃ ?_ h₃
    rw [conePointsMap_base]
    exact h₁
  have hβ'l : leftFibrations β' :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hsq hAl
  have tβ : EventuallyTrivial β' (conePointsBase p₂ h _) :=
    tA.baseChange hsq (conePointsMap_base _ _ _) hβ'l hπ₂ hAl hπ₃
  rw [← conePointsMap_base β hβ (y := y) rfl]
  exact EventuallyTrivial.comp hβ'l hπ₂ ((leftHornInclusions.{u}.rlp).id_mem K)
    (by rwa [Category.comp_id]) h₂

section Squares

variable {L : SSet.{u}} {ψ : L ⊗ B ⟶ S} {W : Over S}
  {D : nerve (AsSmall.{u, 0, 0} WalkingCospan) ⟶ L} [Mono D] {t : L _⦋0⦌}

/-- **Eventual triviality at the apex of a square**, for points of a left fibration that is local
along a family of squares: it follows from that at the other corners. -/
theorem eventuallyTrivial_apex [Quasicategory K] (hW : leftFibrations W.hom)
    (ht : leftAnodyne (const t : (Δ[0] : SSet.{u}) ⟶ L))
    (hloc : ∀ b, Restricts (diagramAt ψ D b) W) {h : K ⊗ Δ[1] ⟶ B}
    (z : (diagramPoints ψ W).left _⦋0⦌) (hend : ι₁ ≫ h = const ((diagramPoints ψ W).hom.app _ z))
    (hc : ∀ j : WalkingCospan, EventuallyTrivial (conePointsBase W.hom
      (h ≫ lift (const (D.app _ (cospanVertex j))) (𝟙 B) ≫ ψ)
        ((diagramPointsValue ψ W (D.app _ (cospanVertex j))).app _ z)) (𝟙 K)) :
    EventuallyTrivial (conePointsBase W.hom (h ≫ lift (const t) (𝟙 B) ≫ ψ)
      ((diagramPointsValue ψ W t).app _ z)) (𝟙 K) := by
  obtain ⟨⟨vl, hvl, al⟩, ⟨vr, hvr, ar⟩, vo, hvo, ao⟩ := exists_leg_vertices.{u}
  let r := diagramPointsRestrict ψ W D
  refine (eventuallyTrivial_diagramPoints_iff hW ht z hend).1
    ((eventuallyTrivial_conePoints_iff_of_rlp (CategoryTheory.Over.w r)
      (leftFibrations_diagramPoints hW) (rlp_diagramPointsRestrict_of_restricts hW hloc) z
        hend).2 ?_)
  have hr : (diagramPoints ((D ▷ B) ≫ ψ) W).hom.app _ (r.left.app _ z) =
      (diagramPoints ψ W).hom.app _ z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (CategoryTheory.Over.w r) (op ⦋0⦌)) z
  have hrm : r = diagramPointsMap (W := W) D rfl := by
    rw [diagramPointsMap, eqToHom_refl, Category.comp_id]
  have key : ∀ c, EventuallyTrivial (conePointsBase W.hom (h ≫ lift (const (D.app _ c)) (𝟙 B) ≫ ψ)
      ((diagramPointsValue ψ W (D.app _ c)).app _ z)) (𝟙 K) →
      EventuallyTrivial (conePointsBase W.hom (h ≫ lift (const c) (𝟙 B) ≫ (D ▷ B) ≫ ψ)
        ((diagramPointsValue ((D ▷ B) ≫ ψ) W c).app _ (r.left.app _ z))) (𝟙 K) := fun c h' => by
    have e₁ : h ≫ lift (const (D.app _ c)) (𝟙 B) ≫ ψ =
        h ≫ lift (const c) (𝟙 B) ≫ (D ▷ B) ≫ ψ := by
      rw [lift_whiskerRight_assoc, const_comp]
    have e₂ : (diagramPointsValue ψ W (D.app _ c)).app (op ⦋0⦌) z =
        (diagramPointsValue ((D ▷ B) ≫ ψ) W c).app (op ⦋0⦌) (r.left.app (op ⦋0⦌) z) := by
      rw [← diagramPointsMap_value (W := W) D rfl c, NatTrans.comp_app, ConcreteCategory.comp_apply,
        hrm]
    exact (eventuallyTrivial_congr e₁ e₂).1 h'
  refine eventuallyTrivial_of_isPullback
    (isPullback_diagramPointsMap_union (ψ := (D ▷ B) ≫ ψ) (W := W) leftLeg_sup_rightLeg
      (by rw [← comp_whiskerRight_assoc, Subcomplex.homOfLE_ι])
      (by rw [← comp_whiskerRight_assoc, Subcomplex.homOfLE_ι]))
    (CategoryTheory.Over.w _) (CategoryTheory.Over.w _) (CategoryTheory.Over.w _)
    (leftFibrations_diagramPointsMap hW _) (leftFibrations_diagramPoints hW)
    (leftFibrations_diagramPoints hW) (by rw [hr, hend]) ?_ ?_ ?_
  · refine eventuallyTrivial_restrict hW _ _ al _ (by rw [hr, hend]) ?_
    exact key vl.1 (by rw [hvl]; exact hc .left)
  · refine eventuallyTrivial_restrict hW _ _ ar _ (by rw [hr, hend]) ?_
    exact key vr.1 (by rw [hvr]; exact hc .right)
  · let m := diagramPointsMap (W := W) leftLeg.ι (rfl : (leftLeg.ι ▷ B) ≫ (D ▷ B) ≫ ψ = _)
    have hm : (diagramPoints ((leftLeg.ι ▷ B) ≫ (D ▷ B) ≫ ψ) W).hom.app (op ⦋0⦌)
        (m.left.app (op ⦋0⦌) (r.left.app (op ⦋0⦌) z)) = (diagramPoints ψ W).hom.app (op ⦋0⦌) z := by
      rw [← hr, ← CategoryTheory.Over.w m, NatTrans.comp_app, ConcreteCategory.comp_apply]
    refine eventuallyTrivial_restrict hW _ _ ao _ (by rw [hm, hend]) ?_
    let c := (Subcomplex.homOfLE (inf_le_left : leftLeg.{u} ⊓ rightLeg ≤ leftLeg)).app (op ⦋0⦌) vo
    have hc' := key c.1 (by rw [show c.1 = vo.1 from rfl, hvo]; exact hc .one)
    have e₁ : h ≫ lift (const c.1) (𝟙 B) ≫ (D ▷ B) ≫ ψ =
        h ≫ lift (const c) (𝟙 B) ≫ (leftLeg.ι ▷ B) ≫ (D ▷ B) ≫ ψ := by
      have h₁ : lift (const c) (𝟙 B) ≫ (leftLeg.ι ▷ B) = lift (const c.1) (𝟙 B) := by
        rw [lift_whiskerRight, const_comp]
        rfl
      rw [reassoc_of% h₁]
    have e₂ : (diagramPointsValue ((D ▷ B) ≫ ψ) W c.1).app (op ⦋0⦌) (r.left.app (op ⦋0⦌) z) =
        (diagramPointsValue ((leftLeg.ι ▷ B) ≫ (D ▷ B) ≫ ψ) W c).app (op ⦋0⦌)
          (m.left.app (op ⦋0⦌) (r.left.app (op ⦋0⦌) z)) := by
      have h₁ := diagramPointsMap_value (W := W) leftLeg.ι
        (rfl : (leftLeg.ι ▷ B) ≫ (D ▷ B) ≫ ψ = _) c
      rw [show c.1 = leftLeg.ι.app (op ⦋0⦌) c from rfl, ← h₁, NatTrans.comp_app,
        ConcreteCategory.comp_apply]
    exact (eventuallyTrivial_congr e₁ e₂).1 hc'

end Squares

end FurtherNotions.LocallyFiniteScheme
