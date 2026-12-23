import Canon.Lemmas.InfinityCat.CatElements.StagePairings
import Canon.Lemmas.InfinityCat.CatElements.StageChains
import Canon.Lemmas.InfinityCat.LeftStraighten.PathValues

/-!
# Chains of low stages at a new greatest element

The stages at a new greatest element of a simplex that start at one of its vertices are the
non-empty sets of vertices, ordered by least elements and by inclusion after them.  A chain of
them whose members share a vertex `c` is cut there into a chain of stages at `c` and a chain of
subsets out of `c`.

## Main definitions

* `InfinityCat.TopStages e`, with `TopStages.push`, `TopStages.support`, `TopStages.maxOperator`.
* `InfinityCat.TopStages.left`, `InfinityCat.TopStages.right`: the two parts at a common vertex.
* `InfinityCat.TopStages.retraction`: the operator that retracts a simplex to a support.
* `InfinityCat.TopStages.vertices e`: the chain of the singletons of the vertices.
-/

universe u

open CategoryTheory Simplicial Opposite SSet CoherentNerve
open InfinityCat.LeftStraighten

namespace InfinityCat

/-- The new greatest element, as a vertex of a thickening. -/
abbrev topVertex (e : SimplexCategoryᵒᵖ) : SimplicialThickening (WithTop (Idx.{u} e)) :=
  SimplicialThickening.mk ⊤

/-- Low sets of stages are closed under subsets. -/
theorem Stage.lowSet_mono {J : Type u} [LinearOrder J] {j : SimplicialThickening J}
    ⦃A B : Set (Stage j)⦄ (h : A ⊆ B) (hB : Stage.LowSet B) : Stage.LowSet A :=
  fun a ha => hB a (h ha)

/-- The chains of stages at a new greatest element that start at vertices. -/
abbrev TopStages (e : SimplexCategoryᵒᵖ) : SSet.{u} :=
  chainsWith (Stage.LowSet (j := topVertex.{u} e)) Stage.lowSet_mono

namespace TopStages

variable {e e' e'' : SimplexCategoryᵒᵖ} {d d' : SimplexCategoryᵒᵖ}

open scoped Classical in
/-- The vertices on a path of a chain. -/
noncomputable def pathVertices (v : (TopStages.{u} e).obj d) (k : Fin (d.unop.len + 1)) :
    Finset (Fin (e.unop.len + 1)) :=
  Finset.univ.filter fun x => ((⟨x⟩ : Idx.{u} e) : WithTop (Idx.{u} e)) ∈ (v.1.obj k).path.I

/-- A vertex is in the set of vertices on a path when it is on the path. -/
theorem mem_pathVertices {v : (TopStages.{u} e).obj d} {k : Fin (d.unop.len + 1)}
    {x : Fin (e.unop.len + 1)} :
    x ∈ pathVertices v k ↔ ((⟨x⟩ : Idx.{u} e) : WithTop (Idx.{u} e)) ∈ (v.1.obj k).path.I := by
  simp [pathVertices]

/-- The first vertex of a stage of a chain. -/
noncomputable def first (v : (TopStages.{u} e).obj d) (k : Fin (d.unop.len + 1)) : Idx.{u} e :=
  (v.1.obj k).start.as.untop (v.2 _ ⟨k, rfl⟩).ne

/-- The start of a stage is its first vertex. -/
theorem coe_first (v : (TopStages.{u} e).obj d) (k : Fin (d.unop.len + 1)) :
    (first v k : WithTop (Idx.{u} e)) = (v.1.obj k).start.as :=
  WithTop.coe_untop _ _

/-- The first vertex is on the path. -/
theorem first_mem (v : (TopStages.{u} e).obj d) (k : Fin (d.unop.len + 1)) :
    (first v k : WithTop (Idx.{u} e)) ∈ (v.1.obj k).path.I :=
  (coe_first v k).symm ▸ (v.1.obj k).path.left

/-- The first vertex is least on the path. -/
theorem first_le (v : (TopStages.{u} e).obj d) (k : Fin (d.unop.len + 1)) {x : Idx.{u} e}
    (hx : (x : WithTop (Idx.{u} e)) ∈ (v.1.obj k).path.I) : first v k ≤ x :=
  WithTop.coe_le_coe.1 ((coe_first v k).symm ▸ (v.1.obj k).path.left_le _ hx)

/-- Chains with the same paths are equal. -/
theorem ext {v v' : (TopStages.{u} e).obj d}
    (hI : ∀ k (x : Idx.{u} e), (x : WithTop (Idx.{u} e)) ∈ (v.1.obj k).path.I ↔
      (x : WithTop (Idx.{u} e)) ∈ (v'.1.obj k).path.I) : v = v' := by
  refine Subtype.ext (StageChains.ext (fun k => ?_) fun k => ?_)
  · rw [← coe_first v k, ← coe_first v' k]
    exact congrArg _ (le_antisymm (first_le v k ((hI k _).2 (first_mem v' k)))
      (first_le v' k ((hI k _).1 (first_mem v k))))
  · ext x
    cases x with
    | top => exact iff_of_true (v.1.obj k).path.right (v'.1.obj k).path.right
    | coe x => exact hI k x

/-- The image of a chain under a simplicial operator. -/
def push (φ : e ⟶ e') : TopStages.{u} e' ⟶ TopStages e :=
  Subcomplex.lift ((chainsWith _ _).ι ≫
      nerveMap (Stage.functor (idxMap φ).withTopMap (topVertex e'))) (by
    rintro d _ ⟨v, rfl⟩ _ ⟨k, rfl⟩
    refine lt_top_iff_ne_top.2 fun h => (v.2 _ ⟨k, rfl⟩).ne ?_
    exact WithTop.map_eq_top_iff.1 h)

/-- The vertices on an image are the images of the vertices. -/
theorem mem_push_iff (φ : e ⟶ e') (v : (TopStages.{u} e').obj d) (k : Fin (d.unop.len + 1))
    (x : Idx.{u} e) :
    (x : WithTop (Idx.{u} e)) ∈ (((push φ).app d v).1.obj k).path.I ↔
      ∃ y : Idx.{u} e', (y : WithTop (Idx.{u} e')) ∈ (v.1.obj k).path.I ∧ idxMap φ y = x := by
  change (x : WithTop (Idx.{u} e)) ∈ WithTop.map (idxMap φ) '' (v.1.obj k).path.I ↔ _
  constructor
  · rintro ⟨y, hy, hyx⟩
    cases y with
    | top => exact absurd hyx WithTop.top_ne_coe
    | coe y => exact ⟨y, hy, WithTop.coe_eq_coe.1 hyx⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩

/-- Two successive images. -/
theorem push_push (φ : e ⟶ e') (ψ : e' ⟶ e'') (v : (TopStages.{u} e'').obj d) :
    (push φ).app d ((push ψ).app d v) = (push (φ ≫ ψ)).app d v := by
  refine ext fun k x => ?_
  simp only [mem_push_iff]
  exact ⟨fun ⟨y, ⟨z, hz, hzy⟩, hy⟩ => ⟨z, hz, by rw [← hy, ← hzy]; rfl⟩,
    fun ⟨z, hz, hzx⟩ => ⟨idxMap ψ z, ⟨z, hz, rfl⟩, hzx⟩⟩

/-- The vertices that a chain meets. -/
def support (v : (TopStages.{u} e).obj d) : Set (Idx.{u} e) :=
  {x | ∃ k, (x : WithTop (Idx.{u} e)) ∈ (v.1.obj k).path.I}

/-- The support shrinks under operators. -/
theorem support_map_subset (θ : d ⟶ d') (v : (TopStages.{u} e).obj d) :
    support ((TopStages e).map θ v) ⊆ support v :=
  fun _ ⟨k, hk⟩ => ⟨θ.unop.toOrderHom k, hk⟩

/-- The support of an image is the image of the support. -/
theorem mem_support_push {φ : e ⟶ e'} {v : (TopStages.{u} e').obj d} {x : Idx.{u} e} :
    x ∈ support ((push φ).app d v) ↔ ∃ y ∈ support v, idxMap φ y = x := by
  simp only [support, Set.mem_ofPred_eq, mem_push_iff]
  exact ⟨fun ⟨k, y, hy, hyx⟩ => ⟨y, ⟨k, hy⟩, hyx⟩, fun ⟨y, ⟨k, hy⟩, hyx⟩ => ⟨k, y, hy, hyx⟩⟩

/-- An operator that fixes the support fixes the chain. -/
theorem push_eq (φ : e ⟶ e) (v : (TopStages.{u} e).obj d)
    (h : ∀ x ∈ support v, idxMap φ x = x) : (push φ).app d v = v := by
  refine ext fun k x => (mem_push_iff φ v k x).trans ⟨?_, fun hx => ⟨x, hx, h x ⟨k, hx⟩⟩⟩
  rintro ⟨y, hy, rfl⟩
  rwa [h y ⟨k, hy⟩]

/-- The vertices on the paths are not empty. -/
theorem pathVertices_nonempty (v : (TopStages.{u} e).obj d) (k : Fin (d.unop.len + 1)) :
    (pathVertices v k).Nonempty :=
  ⟨(first v k).down, mem_pathVertices.2 (first_mem v k)⟩

/-- The greatest vertices of the paths, as an operator. -/
noncomputable def maxOperator (v : (TopStages.{u} e).obj d) : e ⟶ d :=
  Quiver.Hom.op (X := d.unop) (Y := e.unop) (SimplexCategory.Hom.mk
    ⟨fun k => (pathVertices v k).max' (pathVertices_nonempty v k), fun a b hab =>
      Finset.max'_le _ _ _ fun x hx => by
        have hs := leOfHom (v.1.map (homOfLE hab))
        rcases le_total x (first v b).down with h | h
        · exact h.trans (Finset.le_max' _ _ (mem_pathVertices.2 (first_mem v b)))
        · exact Finset.le_max' _ _ (mem_pathVertices.2
            (hs.2 _ (mem_pathVertices.1 hx) ((coe_first v b).symm ▸ WithTop.coe_le_coe.2 h)))⟩)

/-- The greatest vertices commute with operators. -/
theorem maxOperator_map (θ : d ⟶ d') (v : (TopStages.{u} e).obj d) :
    maxOperator ((TopStages e).map θ v) = maxOperator v ≫ θ :=
  rfl

/-- The first vertices of the paths, as an operator. -/
noncomputable def firstOperator (v : (TopStages.{u} e).obj d) : e ⟶ d :=
  Quiver.Hom.op (X := d.unop) (Y := e.unop) (SimplexCategory.Hom.mk
    ⟨fun k => (first v k).down, fun a b hab =>
      have h : first v a ≤ first v b := WithTop.coe_le_coe.1
        ((coe_first v a).symm ▸ (coe_first v b).symm ▸ (leOfHom (v.1.map (homOfLE hab))).1)
      h⟩)

/-- The vertices on the paths of an image are the images of those on the paths. -/
theorem pathVertices_push (φ : e ⟶ e') (v : (TopStages.{u} e').obj d) (k : Fin (d.unop.len + 1)) :
    pathVertices ((push φ).app d v) k = (pathVertices v k).image φ.unop.toOrderHom := by
  ext x
  rw [mem_pathVertices, mem_push_iff, Finset.mem_image]
  exact ⟨fun ⟨y, hy, hyx⟩ => ⟨y.down, mem_pathVertices.2 hy, congrArg ULift.down hyx⟩,
    fun ⟨y, hy, hyx⟩ => ⟨⟨y⟩, mem_pathVertices.1 hy, ULift.ext _ _ hyx⟩⟩

/-- The greatest vertices of an image. -/
theorem maxOperator_push (φ : e ⟶ e') (v : (TopStages.{u} e').obj d) :
    maxOperator ((push φ).app d v) = φ ≫ maxOperator v := by
  apply Quiver.Hom.unop_inj
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_))
  change (pathVertices ((push φ).app d v) k).max' (pathVertices_nonempty _ k) =
    φ.unop.toOrderHom ((pathVertices v k).max' (pathVertices_nonempty v k))
  refine le_antisymm (Finset.max'_le _ _ _ fun x hx => ?_) (Finset.le_max' _ _ ?_)
  · rw [pathVertices_push, Finset.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact φ.unop.toOrderHom.monotone (Finset.le_max' _ _ hy)
  · rw [pathVertices_push]
    exact Finset.mem_image_of_mem _ (Finset.max'_mem _ _)

/-! ### The parts at a common vertex -/

variable {c c' : Idx.{u} e} {v : (TopStages.{u} e).obj d}

/-- All the paths of a chain pass through `c`. -/
def Through (c : Idx.{u} e) (v : (TopStages.{u} e).obj d) : Prop :=
  ∀ k, (c : WithTop (Idx.{u} e)) ∈ (v.1.obj k).path.I

/-- Passing through a vertex is kept by operators. -/
theorem Through.map (h : Through c v) (θ : d ⟶ d') : Through c ((TopStages e).map θ v) :=
  fun k => h (θ.unop.toOrderHom k)

/-- Passing through a vertex is kept by images. -/
theorem Through.push (φ : e ⟶ e') {c : Idx.{u} e'} {v : (TopStages.{u} e').obj d}
    (h : Through c v) : Through (idxMap φ c) ((TopStages.push φ).app d v) :=
  fun k => (mem_push_iff φ v k _).2 ⟨c, h k, rfl⟩

/-- The stage at a common vertex below it. -/
noncomputable def leftStage (h : Through c v) (k : Fin (d.unop.len + 1)) :
    Stage (SimplicialThickening.mk c) :=
  ⟨⟨first v k⟩,
    { I := {x | (x : WithTop (Idx.{u} e)) ∈ (v.1.obj k).path.I ∧ x ≤ c}
      left := ⟨first_mem v k, first_le v k (h k)⟩
      right := ⟨h k, le_rfl⟩
      left_le := fun _ hx => first_le v k hx.1
      le_right := fun _ hx => hx.2 }⟩

/-- The part below a common vertex. -/
noncomputable def left (h : Through c v) : (StageChains c).obj d :=
  Monotone.functor (f := leftStage h) fun a b hab => by
    have hs := leOfHom (v.1.map (homOfLE hab))
    have hst : first v a ≤ first v b := WithTop.coe_le_coe.1
      ((coe_first v a).symm ▸ (coe_first v b).symm ▸ hs.1)
    exact ⟨hst, fun x hx hxb =>
      ⟨hs.2 _ hx.1 ((coe_first v b).symm ▸ WithTop.coe_le_coe.2 hxb), hx.2⟩⟩

/-- The part above a common vertex. -/
noncomputable def right (h : Through c v) : (out.{u} c.down).obj d :=
  out.mk (fun k => (pathVertices v k).filter (c.down ≤ ·))
    (fun a b hab x hx => by
      have hs := leOfHom (v.1.map (homOfLE hab))
      rw [Finset.mem_filter, mem_pathVertices] at hx ⊢
      refine ⟨hs.2 _ hx.1 ?_, hx.2⟩
      exact (coe_first v b).symm ▸ WithTop.coe_le_coe.2 ((first_le v b (h b)).trans hx.2))
    (fun k => Finset.mem_filter.2 ⟨mem_pathVertices.2 (h k), le_rfl⟩)
    fun _ _ hx => (Finset.mem_filter.1 hx).2

/-- The part below commutes with operators. -/
theorem left_map (h : Through c v) (θ : d ⟶ d') :
    left (h.map θ) = (StageChains c).map θ (left h) :=
  StageChains.ext (fun _ => rfl) fun _ => rfl

/-- The part above commutes with operators. -/
theorem right_map (h : Through c v) (θ : d ⟶ d') :
    right (h.map θ) = (out.{u} c.down).map θ (right h) :=
  rfl

/-- The first vertices of an image. -/
theorem first_push (φ : e ⟶ e') (v : (TopStages.{u} e').obj d) (k : Fin (d.unop.len + 1)) :
    first ((push φ).app d v) k = idxMap φ (first v k) := by
  refine le_antisymm (first_le _ k ((mem_push_iff φ v k _).2 ⟨_, first_mem v k, rfl⟩)) ?_
  obtain ⟨y, hy, hyx⟩ := (mem_push_iff φ v k _).1 (first_mem ((push φ).app d v) k)
  exact hyx ▸ (idxMap φ).monotone (first_le v k hy)

/-- The first vertices of an image, as operators. -/
theorem firstOperator_push (φ : e ⟶ e') (v : (TopStages.{u} e').obj d) :
    firstOperator ((push φ).app d v) = φ ≫ firstOperator v := by
  apply Quiver.Hom.unop_inj
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k =>
    congrArg ULift.down (first_push φ v k)))

/-- The part below of an image. -/
theorem left_push (φ : e ⟶ e') {c : Idx.{u} e'} {v : (TopStages.{u} e').obj d}
    (h : Through c v) : left (h.push φ) = StageChains.push (idxMap φ) (left h) := by
  refine StageChains.ext (fun k => ?_) fun k => Set.ext fun x => ?_
  · exact first_push φ v k
  · change ((x : WithTop (Idx.{u} e)) ∈ (((push φ).app d v).1.obj k).path.I ∧ x ≤ idxMap φ c) ↔
      x ∈ idxMap φ '' {y | (y : WithTop (Idx.{u} e')) ∈ (v.1.obj k).path.I ∧ y ≤ c}
    rw [mem_push_iff]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hle⟩
      rcases le_total y c with hyc | hcy
      · exact ⟨y, ⟨hy, hyc⟩, rfl⟩
      · exact ⟨c, ⟨h k, le_rfl⟩, le_antisymm ((idxMap φ).monotone hcy) hle⟩
    · rintro ⟨y, ⟨hy, hyc⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, (idxMap φ).monotone hyc⟩

/-- The part above of an image. -/
theorem right_push (φ : e ⟶ e') {c : Idx.{u} e'} {v : (TopStages.{u} e').obj d}
    (h : Through c v) :
    right (h.push φ) = (out.image φ.unop.toOrderHom c.down).app d (right h) := by
  refine out.ext fun k => Finset.ext fun x => ?_
  change x ∈ (pathVertices ((push φ).app d v) k).filter (φ.unop.toOrderHom c.down ≤ ·) ↔
    x ∈ ((pathVertices v k).filter (c.down ≤ ·)).image φ.unop.toOrderHom
  rw [Finset.mem_filter, pathVertices_push, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hle⟩
    rcases le_total c.down y with hcy | hyc
    · exact ⟨y, Finset.mem_filter.2 ⟨hy, hcy⟩, rfl⟩
    · exact ⟨c.down, Finset.mem_filter.2 ⟨mem_pathVertices.2 (h k), le_rfl⟩,
        le_antisymm hle (φ.unop.toOrderHom.monotone hyc)⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hy, hcy⟩ := Finset.mem_filter.1 hy
    exact ⟨⟨y, hy, rfl⟩, φ.unop.toOrderHom.monotone hcy⟩

/-- The greatest vertices of the part above a common vertex. -/
theorem maxMap_right (h : Through c v) :
    (out.maxMap c.down).app d (right h) = stdSimplex.objEquiv.symm (maxOperator v).unop := by
  refine out.stdSimplex_ext fun k => out.maxHom_eq _ ?_ fun l hl => ?_
  · exact Finset.mem_filter.2
      ⟨Finset.max'_mem _ (pathVertices_nonempty v k), Finset.le_max' _ _ (mem_pathVertices.2 (h k))⟩
  · exact Finset.le_max' _ _ (Finset.mem_filter.1 hl).1

/-- The part below a later common vertex is the part below followed by the part between. -/
theorem left_comp (h : Through c v) (h' : Through c' v) (hcc : c ≤ c') :
    left h' = StageChains.comp (left h)
      ((out.toPath c.down c'.down hcc).app d (right h)) := by
  refine StageChains.ext (fun _ => rfl) fun k => Set.ext fun x => ?_
  change ((x : WithTop (Idx.{u} e)) ∈ (v.1.obj k).path.I ∧ x ≤ c') ↔
    ((x : WithTop (Idx.{u} e)) ∈ (v.1.obj k).path.I ∧ x ≤ c) ∨
      x.down ∈ insert c'.down (((pathVertices v k).filter (c.down ≤ ·)).filter (· ≤ c'.down))
  rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_filter, mem_pathVertices]
  constructor
  · rintro ⟨hx, hxc⟩
    exact (le_total x c).imp (⟨hx, ·⟩) fun h₁ =>
      Or.inr ⟨⟨hx, h₁⟩, hxc⟩
  · rintro (⟨hx, hxc⟩ | hx | ⟨⟨hx, -⟩, hxc⟩)
    · exact ⟨hx, hxc.trans hcc⟩
    · obtain rfl : x = c' := ULift.ext _ _ hx
      exact ⟨h' k, le_rfl⟩
    · exact ⟨hx, hxc⟩

/-- The part above a later common vertex is the later part of the part above. -/
theorem right_above (h : Through c v) (h' : Through c' v) (hcc : c ≤ c') :
    (out.above c.down c'.down).app d (right h) = right h' := by
  refine out.ext fun k => Finset.ext fun x => ?_
  change x ∈ insert c'.down (((pathVertices v k).filter (c.down ≤ ·)).filter (c'.down ≤ ·)) ↔
    x ∈ (pathVertices v k).filter (c'.down ≤ ·)
  simp only [Finset.mem_insert, Finset.mem_filter]
  refine ⟨?_, fun hx => Or.inr ⟨⟨hx.1, hcc.trans hx.2⟩, hx.2⟩⟩
  rintro (rfl | ⟨⟨hx, -⟩, hxc⟩)
  · exact ⟨mem_pathVertices.2 (h' k), le_rfl⟩
  · exact ⟨hx, hxc⟩

/-- A later common vertex is in the part above an earlier one. -/
theorem mem_right (h : Through c v) (h' : Through c' v) (hcc : c ≤ c')
    (k : Fin (d.unop.len + 1)) : c'.down ∈ out.mem (right h) k :=
  Finset.mem_filter.2 ⟨mem_pathVertices.2 (h' k), hcc⟩

/-! ### Retractions -/

open scoped Classical in
/-- The vertices that a chain does not meet. -/
noncomputable def outside (v : (TopStages.{u} e).obj d) : Finset (Fin (e.unop.len + 1)) :=
  Finset.univ.filter fun x => (⟨x⟩ : Idx.{u} e) ∉ support v

/-- The first vertex of the first stage is met. -/
theorem first_notMem_outside (v : (TopStages.{u} e).obj d) :
    (first v 0).down ∉ outside v := by
  simp only [outside, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
  exact ⟨0, first_mem v 0⟩

/-- The operator that retracts a simplex to the support of a chain. -/
noncomputable def retraction (v : (TopStages.{u} e).obj d) : e ⟶ e :=
  Quiver.Hom.op (X := e.unop) (Y := e.unop)
    (SimplexCategory.Hom.mk (skipTo (first v 0).down (outside v) (first_notMem_outside v)))

/-- The retraction fixes the support. -/
theorem retraction_fix (v : (TopStages.{u} e).obj d) :
    ∀ x ∈ support v, idxMap (retraction v) x = x := fun x hx =>
  ULift.ext _ _ (skipTo_of_notMem (first v 0).down (outside v) (first_notMem_outside v) (by
    simp only [outside, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    exact hx))

/-- The values of the retraction are met. -/
theorem retraction_mem (v : (TopStages.{u} e).obj d) (x : Idx.{u} e) :
    idxMap (retraction v) x ∈ support v := by
  have h := skipTo_notMem (first v 0).down (outside v) (first_notMem_outside v) x.down
  simp only [outside, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at h
  exact h

/-- A chain is small when it misses a vertex. -/
def Small (v : (TopStages.{u} e).obj d) : Prop :=
  ∃ c, c ∉ support v

/-- Being small is kept by operators. -/
theorem Small.map (h : Small v) (θ : d ⟶ d') : Small ((TopStages e).map θ v) :=
  let ⟨c, hc⟩ := h
  ⟨c, fun hc' => hc (support_map_subset θ v hc')⟩

/-- The retraction of a small chain omits a vertex. -/
theorem not_surjective_retraction (h : Small v) :
    ¬Function.Surjective (idxMap.{u} (retraction v)) := fun hs => by
  obtain ⟨c, hc⟩ := h
  obtain ⟨x, hx⟩ := hs c
  exact hc (hx ▸ retraction_mem v x)

/-- The image under an operator that omits a vertex is small. -/
theorem small_push {φ : e ⟶ e'} (h : ¬Function.Surjective (idxMap.{u} φ))
    (v : (TopStages.{u} e').obj d) : Small ((push φ).app d v) := by
  rw [Function.Surjective, not_forall] at h
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun hmem => hc (let ⟨x, _, hx⟩ := mem_support_push.1 hmem; ⟨x, hx⟩)⟩

/-! ### The vertices -/

/-- The stage from a vertex straight to the greatest element. -/
def vertexStage (x : Idx.{u} e) : Stage (topVertex.{u} e) :=
  Stage.short (x : WithTop (Idx.{u} e)) le_top

/-- The stages from the vertices grow with the vertices. -/
theorem vertexStage_mono :
    Monotone fun k : Fin (e.unop.len + 1) => vertexStage (e := e) (⟨k⟩ : Idx.{u} e) :=
  fun _ _ hab => ⟨WithTop.coe_le_coe.2 (ULift.up_le.2 hab), fun _ ht hbt => ht.elim
    (fun ha => Or.inl (le_antisymm (ha.trans_le (WithTop.coe_le_coe.2 (ULift.up_le.2 hab))) hbt))
    Or.inr⟩

/-- The chain of the singletons of the vertices. -/
def vertices (e : SimplexCategoryᵒᵖ) : (TopStages.{u} e).obj e :=
  ⟨(vertexStage_mono (e := e)).functor, by
    rintro _ ⟨k, rfl⟩
    exact WithTop.coe_lt_top _⟩

/-- The vertices on the chain of singletons. -/
theorem mem_vertices (k : Fin (e.unop.len + 1)) (x : Idx.{u} e) :
    (x : WithTop (Idx.{u} e)) ∈ ((vertices e).1.obj k).path.I ↔ x = ⟨k⟩ :=
  ⟨fun h => h.elim WithTop.coe_eq_coe.1 fun h => absurd h WithTop.coe_ne_top,
    fun h => Or.inl (congrArg _ h)⟩

/-- The first vertices of the chain of singletons. -/
theorem firstOperator_vertices (e : SimplexCategoryᵒᵖ) :
    firstOperator (vertices.{u} e) = 𝟙 e := by
  apply Quiver.Hom.unop_inj
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k =>
    congrArg ULift.down ((mem_vertices k _).1 (first_mem (vertices.{u} e) k))))

/-- The chain of singletons is natural. -/
theorem push_vertices (φ : e ⟶ e') :
    (push φ).app e' (vertices e') = (TopStages e).map φ (vertices e) := by
  refine ext fun k x => ?_
  rw [mem_push_iff]
  refine Iff.trans ?_ (mem_vertices (φ.unop.toOrderHom k) x).symm
  exact ⟨fun ⟨y, hy, hyx⟩ => by rw [← hyx, (mem_vertices k y).1 hy]; rfl,
    fun hx => ⟨⟨k⟩, (mem_vertices k _).2 rfl, hx.symm⟩⟩

/-- The greatest vertices of the chain of singletons. -/
theorem maxOperator_vertices (e : SimplexCategoryᵒᵖ) : maxOperator (vertices.{u} e) = 𝟙 e := by
  apply Quiver.Hom.unop_inj
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => ?_))
  change (pathVertices (vertices.{u} e) k).max' (pathVertices_nonempty _ k) = k
  refine le_antisymm (Finset.max'_le _ _ _ fun x hx => ?_)
    (Finset.le_max' _ _ (mem_pathVertices.2 ((mem_vertices k _).2 rfl)))
  exact (congrArg ULift.down ((mem_vertices k _).1 (mem_pathVertices.1 hx))).le

end TopStages

end InfinityCat
