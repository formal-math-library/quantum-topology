import Canon.InfinityCat.Elements
import Canon.Lemmas.InfinityCat.CoherentBottomAction

/-!
# The last stage before a threshold

Let the elements of a finite linear order be marked `0` or `1`, monotonically.  A path from an
element marked `0` has a last vertex marked `0`; its part from that vertex on is a stage at the end
of the path.  This stage grows with the path and is compatible with composition and monotone maps.

## Main definitions and results

* `InfinityCat.lastStage`: the stage of a path.
* `InfinityCat.lastStages`: the chain of stages of a chain of paths.
* `InfinityCat.lastStages_comp_left`, `InfinityCat.lastStages_comp_right`,
  `InfinityCat.lastStages_push`: compatibility with composition and with monotone maps.
-/

universe v

open CategoryTheory SimplicialCategory Simplicial Opposite CoherentNerve
open CoherentNerve.BottomAction (lastZero isGreatest_lastZero lastZero_eq)

namespace InfinityCat

variable {J K : Type v} [LinearOrder J] [LinearOrder K] [Finite J] [Finite K] (t : J →o Fin 2)

/-- The part of a path from its last vertex marked `0` on, as a stage at its end. -/
noncomputable def lastStage {a b : J} (ha : t a = 0) : (SimplicialThickening.mk a ⟶
    SimplicialThickening.mk b) ⥤ Stage (SimplicialThickening.mk b) where
  obj P := ⟨⟨lastZero t ha P⟩,
    { I := P.I ∩ Set.Ici (lastZero t ha P)
      left := ⟨(isGreatest_lastZero t ha P).1.1, le_rfl⟩
      right := ⟨P.right, P.le_right _ (isGreatest_lastZero t ha P).1.1⟩
      left_le := fun _ h => h.2
      le_right := fun _ h => P.le_right _ h.1 }⟩
  map {P Q} f := homOfLE
    ⟨(isGreatest_lastZero t ha Q).2 ⟨f.1.1.1 (isGreatest_lastZero t ha P).1.1,
      (isGreatest_lastZero t ha P).1.2⟩, fun _ hx h => ⟨f.1.1.1 hx.1, h⟩⟩

/-- The chain of the last stages of a chain of paths. -/
noncomputable def lastStages {a b : J} (ha : t a = 0) {d : SimplexCategoryᵒᵖ}
    (v : (Chains a b).obj d) : (nerve (Stage (SimplicialThickening.mk b))).obj d :=
  v ⋙ lastStage t ha

/-- The last stage of a composite is that of the second path, if this starts at a vertex marked
`0`. -/
theorem lastStages_comp_left {a c b : J} (ha : t a = 0) (hc : t c = 0) {d : SimplexCategoryᵒᵖ}
    (v : (Chains a c).obj d) (w : (Chains c b).obj d) :
    lastStages t ha (Chains.comp v w) = lastStages t hc w := by
  refine CategoryTheory.Functor.ext (fun k => ?_) fun _ _ _ => Subsingleton.elim _ _
  have h : lastZero t ha ((Chains.comp v w).obj k) = lastZero t hc (w.obj k) :=
    congrArg (fun f : Fin (d.unop.len + 1) →o J => f k)
      (BottomAction.lastZeros_comp_left t ha hc v w)
  refine Stage.ext_of_mem_iff h fun x => ?_
  change (x ∈ (v.obj k).I ∪ (w.obj k).I ∧ lastZero t ha ((Chains.comp v w).obj k) ≤ x) ↔
    (x ∈ (w.obj k).I ∧ lastZero t hc (w.obj k) ≤ x)
  rw [h]
  refine and_congr_left fun hx => ⟨fun hv => hv.elim (fun hv => ?_) id, Or.inr⟩
  have hcx := ((w.obj k).left_le _ (isGreatest_lastZero t hc (w.obj k)).1.1).trans hx
  rw [le_antisymm ((v.obj k).le_right x hv) hcx]
  exact (w.obj k).left

/-- The last stage of a composite is that of the first path extended by the second path, if this
starts at a vertex marked `1`. -/
theorem lastStages_comp_right {a c b : J} (ha : t a = 0) (hc : t c = 1) {d : SimplexCategoryᵒᵖ}
    (v : (Chains a c).obj d) (w : (Chains c b).obj d) :
    lastStages t ha (Chains.comp v w) = (Stage.act ⟨c⟩ ⟨b⟩).app d (lastStages t ha v, w) := by
  refine CategoryTheory.Functor.ext (fun k => ?_) fun _ _ _ => Subsingleton.elim _ _
  have h : lastZero t ha ((Chains.comp v w).obj k) = lastZero t ha (v.obj k) :=
    congrArg (fun f : Fin (d.unop.len + 1) →o J => f k)
      (BottomAction.lastZeros_comp_right t ha hc v w)
  refine Stage.ext_of_mem_iff h fun x => ?_
  change (x ∈ (v.obj k).I ∪ (w.obj k).I ∧ lastZero t ha ((Chains.comp v w).obj k) ≤ x) ↔
    (x ∈ (v.obj k).I ∧ lastZero t ha (v.obj k) ≤ x) ∨ x ∈ (w.obj k).I
  rw [h, Set.mem_union, or_and_right]
  refine or_congr_right (and_iff_left_of_imp fun hx => ?_)
  exact ((v.obj k).le_right _ (isGreatest_lastZero t ha (v.obj k)).1.1).trans
    ((w.obj k).left_le x hx)

/-- The last stages are compatible with monotone maps. -/
theorem lastStages_push (f : K →o J) {a b : K} (ha : t (f a) = 0) {d : SimplexCategoryᵒᵖ}
    (v : (Chains a b).obj d) :
    lastStages t ha (Chains.push f v) =
      (nerveMap (Stage.functor f ⟨b⟩)).app d (lastStages (t.comp f) ha v) := by
  refine CategoryTheory.Functor.ext (fun k => ?_) fun _ _ _ => Subsingleton.elim _ _
  have h : lastZero t ha ((Chains.push f v).obj k) = f (lastZero (t.comp f) ha (v.obj k)) :=
    congrArg (fun f : Fin (d.unop.len + 1) →o J => f k) (BottomAction.lastZeros_push t f ha v)
  refine Stage.ext_of_mem_iff h fun x => ?_
  change (x ∈ f '' (v.obj k).I ∧ lastZero t ha ((Chains.push f v).obj k) ≤ x) ↔
    x ∈ f '' {y | y ∈ (v.obj k).I ∧ lastZero (t.comp f) ha (v.obj k) ≤ y}
  rw [h]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hxy⟩
    rcases le_total (lastZero (t.comp f) ha (v.obj k)) y with hle | hle
    · exact ⟨y, ⟨hy, hle⟩, rfl⟩
    · exact ⟨_, ⟨(isGreatest_lastZero (t.comp f) ha (v.obj k)).1.1, le_rfl⟩,
        le_antisymm hxy (f.monotone hle)⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy.1, rfl⟩, f.monotone hy.2⟩

end InfinityCat
