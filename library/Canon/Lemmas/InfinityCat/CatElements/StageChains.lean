import Canon.InfinityCat.Elements
import Canon.Lemmas.InfinityCat.CatLimits.BotStages

/-!
# Chains of stages

## Main definitions and results

* `InfinityCat.StageChains.comp`, `InfinityCat.StageChains.push`: extension by a chain of paths
  and the image under a monotone map.
* `InfinityCat.StageChains.support`: the vertices that a chain of stages meets; a map that
  fixes them fixes the chain.
* `InfinityCat.StageChains.cutLeft`, `InfinityCat.StageChains.cutRight`: the two parts of a
  chain of stages all whose paths pass through one vertex.
-/

universe u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet CoherentNerve

namespace InfinityCat

/-- The simplicial set of chains of stages at the vertex `j` of the thickening of `J`. -/
abbrev StageChains {J : Type u} [LinearOrder J] (j : J) : SSet.{u} :=
  nerve (Stage (SimplicialThickening.mk j))

namespace StageChains

variable {J K L : Type u} [LinearOrder J] [LinearOrder K] [LinearOrder L] {i j : J}
  {d d' : SimplexCategoryᵒᵖ}

/-- A chain of stages at `i` followed by a chain of paths from `i` to `j`. -/
noncomputable def comp (v : (StageChains i).obj d) (w : (Chains i j).obj d) :
    (StageChains j).obj d :=
  (Stage.act _ _).app d (v, w)

/-- The image of a chain of stages under a monotone map. -/
def push (f : J →o K) (v : (StageChains j).obj d) : (StageChains (f j)).obj d :=
  (nerveMap (Stage.functor f (SimplicialThickening.mk j))).app d v

/-- Chains of stages at one vertex with the same starts and paths are equal. -/
theorem sigma_ext {j' : J} {v : (StageChains j).obj d} {v' : (StageChains j').obj d}
    (hj : j = j') (hstart : ∀ k, (v.obj k).start.as = (v'.obj k).start.as)
    (hI : ∀ k, (v.obj k).path.I = (v'.obj k).path.I) :
    (⟨j, v⟩ : Σ k : J, (StageChains k).obj d) = ⟨j', v'⟩ := by
  subst hj
  congr 1
  refine CategoryTheory.Functor.ext (fun k => ?_) fun _ _ _ => Subsingleton.elim _ _
  exact stage_ext (hstart k) (hI k)

/-- Chains of stages at one vertex with the same starts and paths are equal. -/
theorem ext {v v' : (StageChains j).obj d}
    (hstart : ∀ k, (v.obj k).start.as = (v'.obj k).start.as)
    (hI : ∀ k, (v.obj k).path.I = (v'.obj k).path.I) : v = v' :=
  eq_of_heq (Sigma.mk.inj_iff.1 (sigma_ext rfl hstart hI)).2

theorem comp_id (v : (StageChains j).obj d) (w : (Chains j j).obj d) : comp v w = v := by
  refine ext (fun _ => rfl) fun k => Set.union_eq_self_of_subset_right fun x hx => ?_
  obtain rfl : x = j := le_antisymm ((w.obj k).le_right x hx) ((w.obj k).left_le x hx)
  exact (v.obj k).path.right

/-- The vertices that a chain of stages meets. -/
def support (v : (StageChains j).obj d) : Set J :=
  {x | ∃ k, x ∈ (v.obj k).path.I}

theorem mem_support_self (v : (StageChains j).obj d) : j ∈ support v :=
  ⟨0, (v.obj 0).path.right⟩

theorem le_of_mem_support {v : (StageChains j).obj d} {x : J} (h : x ∈ support v) : x ≤ j :=
  let ⟨k, hk⟩ := h
  (v.obj k).path.le_right _ hk

theorem support_map_subset (θ : d ⟶ d') (v : (StageChains j).obj d) :
    support ((StageChains j).map θ v) ⊆ support v :=
  fun _ ⟨k, hk⟩ => ⟨θ.unop.toOrderHom k, hk⟩

theorem support_subset_support_comp (v : (StageChains i).obj d) (w : (Chains i j).obj d) :
    support v ⊆ support (comp v w) :=
  fun _ ⟨k, hk⟩ => ⟨k, Or.inl hk⟩

theorem mem_support_comp_right (v : (StageChains i).obj d) (w : (Chains i j).obj d)
    {k : Fin (d.unop.len + 1)} {x : J} (hx : x ∈ (w.obj k).I) : x ∈ support (comp v w) :=
  ⟨k, Or.inr hx⟩

theorem image_support_subset (f : J →o K) (v : (StageChains j).obj d) :
    f '' support v ⊆ support (push f v) := by
  rintro _ ⟨x, ⟨k, hk⟩, rfl⟩
  exact ⟨k, x, hk, rfl⟩

theorem support_push_subset (f : J →o K) (v : (StageChains j).obj d) :
    support (push f v) ⊆ f '' support v := by
  rintro _ ⟨k, y, hy, rfl⟩
  exact ⟨y, ⟨k, hy⟩, rfl⟩

/-- A map that fixes the support of a chain of stages fixes the chain. -/
theorem sigma_push_eq (f : J →o J) (v : (StageChains j).obj d)
    (h : ∀ x ∈ support v, f x = x) :
    (⟨f j, push f v⟩ : Σ k : J, (StageChains k).obj d) = ⟨j, v⟩ := by
  refine sigma_ext (h j (mem_support_self v))
    (fun k => h _ ⟨k, (v.obj k).path.left⟩) fun k => ?_
  exact (Set.image_congr fun x hx => h x ⟨k, hx⟩).trans (Set.image_id' _)

/-- Extension by chains of paths commutes with monotone maps. -/
theorem push_comp (f : J →o K) (v : (StageChains i).obj d) (w : (Chains i j).obj d) :
    push f (comp v w) = comp (push f v) (Chains.push f w) :=
  congrArg (fun φ : (StageChains i ⊗ Chains i j : SSet.{u}) ⟶ StageChains (f j) =>
      φ.app d (show (StageChains i ⊗ Chains i j : SSet.{u}).obj d from (v, w)))
    (Stage.act_map f (SimplicialThickening.mk i) (SimplicialThickening.mk j))

/-- The images under two successive maps and under their composite. -/
theorem sigma_push_push (f : J →o K) (g : K →o L) (v : (StageChains j).obj d) :
    (⟨g.comp f j, push (g.comp f) v⟩ : Σ k : L, (StageChains k).obj d) =
      ⟨g (f j), push g (push f v)⟩ :=
  sigma_ext rfl (fun _ => rfl) fun _ => (Set.image_image g f _).symm

/-! ### Cutting -/

variable {c c' : J}

/-- All the paths of a chain of stages pass through `c`. -/
def Through (c : J) (v : (StageChains j).obj d) : Prop :=
  ∀ k, c ∈ (v.obj k).path.I

theorem Through.map {v : (StageChains j).obj d} (h : Through c v) (θ : d ⟶ d') :
    Through c ((StageChains j).map θ v) :=
  fun k => h (θ.unop.toOrderHom k)

theorem Through.le {v : (StageChains j).obj d} (h : Through c v) : c ≤ j :=
  (v.obj 0).path.le_right _ (h 0)

theorem through_comp (v : (StageChains i).obj d) (w : (Chains i j).obj d) :
    Through i (comp v w) :=
  fun k => Or.inl (v.obj k).path.right

variable {v : (StageChains j).obj d}

/-- The part up to `c` of a path of a stage. -/
def leftPart (h : Through c v) (k : Fin (d.unop.len + 1)) :
    Stage (SimplicialThickening.mk c) :=
  ⟨(v.obj k).start,
    { I := {x | x ∈ (v.obj k).path.I ∧ x ≤ c}
      left := ⟨(v.obj k).path.left, (v.obj k).path.left_le _ (h k)⟩
      right := ⟨h k, le_rfl⟩
      left_le := fun _ hx => (v.obj k).path.left_le _ hx.1
      le_right := fun _ hx => hx.2 }⟩

/-- The part up to `c` of a chain of stages through `c`. -/
def cutLeft (h : Through c v) : (StageChains c).obj d :=
  Monotone.functor (f := leftPart h) fun _ _ hab =>
    ⟨(leOfHom (v.map (homOfLE hab))).1,
      fun t ht ht' => ⟨(leOfHom (v.map (homOfLE hab))).2 t ht.1 ht', ht.2⟩⟩

/-- The part from `c` on of a path of a stage. -/
def rightPart (h : Through c v) (k : Fin (d.unop.len + 1)) :
    SimplicialThickening.mk c ⟶ SimplicialThickening.mk j where
  I := {x | x ∈ (v.obj k).path.I ∧ c ≤ x}
  left := ⟨h k, le_rfl⟩
  right := ⟨(v.obj k).path.right, h.le⟩
  left_le _ hx := hx.2
  le_right _ hx := (v.obj k).path.le_right _ hx.1

/-- The part from `c` on of a chain of stages through `c`. -/
def cutRight (h : Through c v) : (Chains c j).obj d where
  obj k := rightPart h k
  map {_ b} f := ⟨⟨⟨fun _ hx => ⟨(leOfHom (v.map f)).2 _ hx.1
    (((v.obj b).path.left_le _ (h b)).trans hx.2), hx.2⟩⟩⟩⟩
  map_id _ := InducedCategory.hom_ext (Subsingleton.elim _ _)
  map_comp _ _ := InducedCategory.hom_ext (Subsingleton.elim _ _)

theorem cutLeft_map (h : Through c v) (θ : d ⟶ d') :
    cutLeft (h.map θ) = (StageChains c).map θ (cutLeft h) :=
  ext (fun _ => rfl) fun _ => rfl

theorem cutRight_map (h : Through c v) (θ : d ⟶ d') :
    cutRight (h.map θ) = (Chains c j).map θ (cutRight h) :=
  Chains.ext fun _ => rfl

theorem comp_cutLeft_cutRight (h : Through c v) : comp (cutLeft h) (cutRight h) = v := by
  refine ext (fun _ => rfl) fun k => ?_
  ext x
  exact ⟨fun hx => hx.elim And.left And.left,
    fun hx => (le_total x c).imp (fun hc => ⟨hx, hc⟩) fun hc => ⟨hx, hc⟩⟩

theorem through_cutLeft (h : Through c v) (h' : Through c' v) (hcc : c ≤ c') :
    Through c (cutLeft h') :=
  fun k => ⟨h k, hcc⟩

theorem cutLeft_cutLeft (h : Through c v) (h' : Through c' v) (hcc : c ≤ c') :
    cutLeft (through_cutLeft h h' hcc) = cutLeft h := by
  refine ext (fun _ => rfl) fun k => ?_
  ext x
  exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, hx.2.trans hcc⟩, hx.2⟩⟩

theorem comp_cutRight_cutRight (h : Through c v) (h' : Through c' v) (hcc : c ≤ c') :
    Chains.comp (cutRight (through_cutLeft h h' hcc)) (cutRight h') = cutRight h := by
  refine Chains.ext fun k => ?_
  ext x
  constructor
  · rintro (hx | hx)
    · exact ⟨hx.1.1, hx.2⟩
    · exact ⟨hx.1, hcc.trans hx.2⟩
  · intro hx
    exact (le_total x c').imp (fun hc => ⟨⟨hx.1, hc⟩, hx.2⟩) fun hc => ⟨hx.1, hc⟩

theorem cutLeft_comp (a : (StageChains i).obj d) (w : (Chains i j).obj d) :
    cutLeft (through_comp a w) = a := by
  refine ext (fun _ => rfl) fun k => ?_
  ext x
  constructor
  · rintro ⟨hx | hx, hxi⟩
    · exact hx
    · obtain rfl : x = i := le_antisymm hxi ((w.obj k).left_le x hx)
      exact (a.obj k).path.right
  · exact fun hx => ⟨Or.inl hx, (a.obj k).path.le_right x hx⟩

theorem cutRight_comp (a : (StageChains i).obj d) (w : (Chains i j).obj d) :
    cutRight (through_comp a w) = w := by
  refine Chains.ext fun k => ?_
  ext x
  constructor
  · rintro ⟨hx | hx, hix⟩
    · obtain rfl : x = i := le_antisymm ((a.obj k).path.le_right _ hx) hix
      exact (w.obj k).left
    · exact hx
  · exact fun hx => ⟨Or.inr hx, (w.obj k).left_le x hx⟩

end StageChains

end InfinityCat
