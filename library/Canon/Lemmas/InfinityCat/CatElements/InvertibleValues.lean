import Canon.Lemmas.InfinityCat.CatElements.TransportEdges
import Canon.Lemmas.InfinityCat.Straightening.LeftPart

/-!
# Elements with coCartesian edges have invertible values

An edge of stages is composed of one with constant start and one that ends at a shorter stage.  The
value of an element is always invertible at the first, and at the second if the edges of the element
are coCartesian.

## Main results

* `InfinityCat.isInvertibleAt_of_start`, `InfinityCat.isInvertibleAt_of_mem_leftPart`
* `InfinityCat.mem_leftPart_catElements_iff`: the elements with coCartesian edges are those all of
  whose values are invertible.
-/

universe u

open CategoryTheory Simplicial Opposite SSet CoherentNerve

namespace InfinityCat

/-- The edge from a stage to a later one. -/
def StageChains.edge {J : Type u} [LinearOrder J] {j : J} {a b : Stage (SimplicialThickening.mk j)}
    (h : a ≤ b) : (StageChains j).obj (op ⦋1⦌) :=
  ComposableArrows.mk₁ (homOfLE h)

variable {K : SSet.{u}} {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}
  {e : SimplexCategoryᵒᵖ} (x : (catElements p).obj e) {j : Idx.{u} e}

/-- The value of an element at an edge of stages is invertible. -/
def IsInvertibleAt (v : (StageChains j).obj (op ⦋1⦌)) : Prop :=
  ((simplexValue p x.1).obj ⟨j⟩).carrier.IsInvertibleEdge (catValue x j v)

/-- The value of an element at an edge of stages with one start is invertible. -/
theorem isInvertibleAt_of_start (v : (StageChains j).obj (op ⦋1⦌))
    (h : (v.obj 0).start.as = (v.obj 1).start.as) : IsInvertibleAt x v := by
  have hthr : StageChains.Through (v.obj 0).start.as v := fun l => by
    fin_cases l
    · exact (v.obj 0).path.left
    · exact (congrArg (· ∈ (v.obj 1).path.I) h).mpr (v.obj 1).path.left
  rw [IsInvertibleAt, ← StageChains.comp_cutLeft_cutRight hthr, catValue_comp]
  have hs (l : Fin 2) (t : Idx.{u} e) : t ∈ ((StageChains.cutLeft hthr).obj l).path.I ↔
      t = (v.obj 0).start.as := by
    refine ⟨fun ht => le_antisymm ht.2 ?_, ?_⟩
    · fin_cases l
      · exact (v.obj 0).path.left_le _ ht.1
      · exact h.trans_le ((v.obj 1).path.left_le _ ht.1)
    · rintro rfl
      exact ⟨hthr l, le_rfl⟩
  exact CatObj.isInvertibleEdge_act _ (isInvertibleEdge_catValue_of_eq x _
    (stage_ext h (Set.ext fun t => (hs 0 t).trans (hs 1 t).symm)))

/-- If the value at the first part of an edge of stages is invertible, then the values at the second
part and at the edge are invertible together. -/
theorem isInvertibleAt_iff {a b c : Stage (SimplicialThickening.mk j)} (hab : a ≤ b) (hbc : b ≤ c)
    (h : IsInvertibleAt x (StageChains.edge hab)) :
    IsInvertibleAt x (StageChains.edge hbc) ↔
      IsInvertibleAt x (StageChains.edge (hab.trans hbc)) := by
  let T : (StageChains j).obj (op ⦋2⦌) := ComposableArrows.mk₂ (homOfLE hab) (homOfLE hbc)
  have key (i : Fin 3) {v : (StageChains j).obj (op ⦋1⦌)} (hv : (StageChains j).δ i T = v) :
      catValue x j v = ((simplexValue p x.1).obj ⟨j⟩).carrier.δ i (catValue x j T) :=
    (congrArg (catValue x j) hv.symm).trans (catValue_map x j (SimplexCategory.δ i).op T)
  have h₂ := key 2 (v := StageChains.edge hab) (CategoryTheory.Functor.ext
    (fun l => by fin_cases l <;> rfl) fun _ _ _ => Subsingleton.elim _ _)
  have h₁ := key 1 (v := StageChains.edge (hab.trans hbc)) (CategoryTheory.Functor.ext
    (fun l => by fin_cases l <;> rfl) fun _ _ _ => Subsingleton.elim _ _)
  have h₀ := key 0 (v := StageChains.edge hbc) (CategoryTheory.Functor.ext
    (fun l => by fin_cases l <;> rfl) fun _ _ _ => Subsingleton.elim _ _)
  rw [IsInvertibleAt, h₂] at h
  rw [IsInvertibleAt, IsInvertibleAt, h₀, h₁]
  exact ⟨isInvertibleEdge_δ_one _ h, isInvertibleEdge_δ_zero_of_triangle _ h⟩

/-- A stage precedes the constant one. -/
theorem Stage.le_short_self {J : Type u} [LinearOrder J] {j : J}
    (a : Stage (SimplicialThickening.mk j)) : a ≤ Stage.short j le_rfl :=
  Stage.le_iff.2 ⟨a.start_le, fun t ht h => Or.inl (le_antisymm (a.path.le_right t ht) h)⟩

variable {x} in
/-- If the edges of an element are coCartesian, then its value is invertible at the edges of stages
that end at the constant stage. -/
theorem isInvertibleAt_le_short_self (hx : x ∈ (Straightening.leftPart (catElements.proj p)).obj e)
    (a : Stage (SimplicialThickening.mk j)) :
    IsInvertibleAt x (StageChains.edge (Stage.le_short_self a)) := by
  have hs : Stage.short a.start.as a.start_le ≤ a := by
    refine Stage.le_iff.2 ⟨le_rfl, fun t ht _ => ?_⟩
    rcases ht with rfl | rfl
    exacts [a.path.left, a.path.right]
  rw [isInvertibleAt_iff x hs _ (isInvertibleAt_of_start x _ rfl)]
  let f : ⦋1⦌ ⟶ e.unop := SimplexCategory.mkOfLe (n := e.unop.len) a.start.as.down j.down a.start_le
  have hf := isTransportEdge_of_isCoCartesianEdge p (hx f)
  refine CatObj.isInvertibleEdge_congr ((catValue_push f.op x edgeEnd.as transportStep).trans
    (catValue_congr rfl ?_)) hf
  refine StageChains.sigma_ext rfl (fun l => ?_) fun l => ?_
  · fin_cases l <;> rfl
  · fin_cases l
    · exact Set.image_pair _ _ _
    · exact Set.image_singleton.trans (Set.pair_eq_singleton _).symm

variable {x} in
/-- If the edges of an element are coCartesian, then its values at all edges of stages are
invertible. -/
theorem isInvertibleAt_of_mem_leftPart
    (hx : x ∈ (Straightening.leftPart (catElements.proj p)).obj e)
    (v : (StageChains j).obj (op ⦋1⦌)) : IsInvertibleAt x v := by
  obtain ⟨a, b, h, rfl⟩ : ∃ (a b : Stage (SimplicialThickening.mk j)) (h : a ≤ b),
      v = StageChains.edge h :=
    ⟨v.obj 0, v.obj 1, leOfHom (v.map (homOfLE (Fin.zero_le (1 : Fin 2)))),
      CategoryTheory.Functor.ext (fun l => by fin_cases l <;> rfl)
        fun _ _ _ => Subsingleton.elim _ _⟩
  let t : Stage (SimplicialThickening.mk j) :=
    ⟨a.start,
      { I := a.path.I ∪ b.path.I
        left := Or.inl a.path.left
        right := Or.inl a.path.right
        left_le := fun s hs => hs.elim (a.path.left_le s) fun hs => h.1.trans (b.path.left_le s hs)
        le_right := fun s hs => hs.elim (a.path.le_right s) (b.path.le_right s) }⟩
  have hat : a ≤ t := ⟨le_rfl, fun s hs _ => Or.inl hs⟩
  have htb : t ≤ b := ⟨h.1, fun s hs h' => hs.elim (h.2 s · h') id⟩
  refine (isInvertibleAt_iff x hat htb (isInvertibleAt_of_start x _ rfl)).1 ?_
  have hthr : StageChains.Through b.start.as (StageChains.edge htb) := fun l => by
    fin_cases l
    exacts [Or.inr b.path.left, b.path.left]
  have hv : StageChains.cutLeft hthr =
      StageChains.edge (Stage.le_short_self ((StageChains.cutLeft hthr).obj 0)) := by
    refine StageChains.ext (fun l => ?_) fun l => ?_
    · fin_cases l <;> rfl
    · fin_cases l
      · rfl
      · refine Set.ext fun s => ⟨fun hs => Or.inl (le_antisymm hs.2 (b.path.left_le s hs.1)), ?_⟩
        rintro (rfl | rfl) <;> exact ⟨b.path.left, le_rfl⟩
  rw [IsInvertibleAt, ← StageChains.comp_cutLeft_cutRight hthr, catValue_comp, hv]
  exact CatObj.isInvertibleEdge_act _ (isInvertibleAt_le_short_self hx _)

/-- **The edges of an element are coCartesian exactly if its values at the edges of stages are
invertible.** -/
theorem mem_leftPart_catElements_iff :
    x ∈ (Straightening.leftPart (catElements.proj p)).obj e ↔
      ∀ (j : Idx.{u} e) (v : (StageChains j).obj (op ⦋1⦌)), IsInvertibleAt x v :=
  ⟨fun hx _ => isInvertibleAt_of_mem_leftPart hx, fun h f => isCoCartesianEdge_of_isTransportEdge p
    (CatObj.isInvertibleEdge_congr (catValue_push f.op x edgeEnd.as transportStep).symm (h _ _))⟩

end InfinityCat
