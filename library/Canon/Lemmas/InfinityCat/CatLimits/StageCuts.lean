import Canon.Lemmas.InfinityCat.CatLimits.BotStages

/-!
# Cutting chains of stages

A chain of stages all of whose paths pass through a vertex `c` is the extension of a chain of
stages at `c` by a chain of paths from `c`.

## Main definitions and results

* `InfinityCat.BotStages.Through c v`: all paths of `v` pass through `c`.
* `InfinityCat.BotStages.cutLeft`, `InfinityCat.BotStages.cutRight`: the two parts.
* `InfinityCat.BotStages.comp_cutLeft_cutRight`: `v` is composed of them.
-/

universe u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet CoherentNerve

namespace InfinityCat.BotStages

variable {e : SimplexCategoryᵒᵖ} {i j : Idx.{u} e} {d d' : SimplexCategoryᵒᵖ}

/-- All the paths of a chain of stages pass through the vertex `c`. -/
def Through (c : Idx.{u} e) (v : (BotStages e j).obj d) : Prop :=
  ∀ k, (↑c : WithBot (Idx.{u} e)) ∈ (v.obj k).path.I

theorem Through.map {c : Idx.{u} e} {v : (BotStages e j).obj d} (h : Through c v) (θ : d ⟶ d') :
    Through c ((BotStages e j).map θ v) :=
  fun k => h (θ.unop.toOrderHom k)

theorem Through.le {c : Idx.{u} e} {v : (BotStages e j).obj d} (h : Through c v) : c ≤ j :=
  WithBot.coe_le_coe.1 ((v.obj 0).path.le_right _ (h 0))

/-- The paths of an extension pass through the vertex at which it is made. -/
theorem through_comp (v : (BotStages e i).obj d) (w : (Chains i j).obj d) :
    Through i (comp v w) :=
  fun k => Or.inl (v.obj k).path.right

variable {c : Idx.{u} e} {v : (BotStages e j).obj d}

/-- The part up to `c` of a path of a stage. -/
def leftPart (h : Through c v) (k : Fin (d.unop.len + 1)) :
    Stage (SimplicialThickening.mk (↑c : WithBot (Idx.{u} e))) :=
  ⟨(v.obj k).start,
    { I := {x | x ∈ (v.obj k).path.I ∧ x ≤ ↑c}
      left := ⟨(v.obj k).path.left, (v.obj k).path.left_le _ (h k)⟩
      right := ⟨h k, le_rfl⟩
      left_le := fun _ hx => (v.obj k).path.left_le _ hx.1
      le_right := fun _ hx => hx.2 }⟩

/-- The part up to `c` of a chain of stages through `c`. -/
def cutLeft (h : Through c v) : (BotStages e c).obj d :=
  Monotone.functor (f := leftPart h) fun _ _ hab =>
    ⟨(leOfHom (v.map (homOfLE hab))).1,
      fun t ht ht' => ⟨(leOfHom (v.map (homOfLE hab))).2 t ht.1 ht', ht.2⟩⟩

/-- The part from `c` on of a path of a stage. -/
def rightPart (h : Through c v) (k : Fin (d.unop.len + 1)) :
    SimplicialThickening.mk c ⟶ SimplicialThickening.mk j where
  I := {x | (↑x : WithBot (Idx.{u} e)) ∈ (v.obj k).path.I ∧ c ≤ x}
  left := ⟨h k, le_rfl⟩
  right := ⟨(v.obj k).path.right, h.le⟩
  left_le _ hx := hx.2
  le_right _ hx := WithBot.coe_le_coe.1 ((v.obj k).path.le_right _ hx.1)

/-- The part from `c` on of a chain of stages through `c`. -/
def cutRight (h : Through c v) : (Chains c j).obj d where
  obj k := rightPart h k
  map {_ b} f := ⟨⟨⟨fun _ hx => ⟨(leOfHom (v.map f)).2 _ hx.1
    (((v.obj b).path.left_le _ (h b)).trans (WithBot.coe_le_coe.2 hx.2)), hx.2⟩⟩⟩⟩
  map_id _ := InducedCategory.hom_ext (Subsingleton.elim _ _)
  map_comp _ _ := InducedCategory.hom_ext (Subsingleton.elim _ _)

/-- Chains of stages at one vertex with the same starts and paths are equal. -/
theorem ext {v v' : (BotStages e j).obj d}
    (hstart : ∀ k, (v.obj k).start.as = (v'.obj k).start.as)
    (hI : ∀ k, (v.obj k).path.I = (v'.obj k).path.I) : v = v' :=
  eq_of_heq (Sigma.mk.inj_iff.1 (sigma_ext rfl hstart hI)).2

theorem cutLeft_map (h : Through c v) (θ : d ⟶ d') :
    cutLeft (h.map θ) = (BotStages e c).map θ (cutLeft h) :=
  ext (fun _ => rfl) fun _ => rfl

theorem cutRight_map (h : Through c v) (θ : d ⟶ d') :
    cutRight (h.map θ) = (Chains c j).map θ (cutRight h) :=
  Chains.ext fun _ => rfl

/-- A chain of stages through `c` is composed of its two parts. -/
theorem comp_cutLeft_cutRight (h : Through c v) : comp (cutLeft h) (cutRight h) = v := by
  refine ext (fun _ => rfl) fun k => ?_
  ext x
  constructor
  · rintro (hx | ⟨y, hy, rfl⟩)
    · exact hx.1
    · exact hy.1
  · intro hx
    rcases le_total x ↑c with hc | hc
    · exact Or.inl ⟨hx, hc⟩
    · obtain ⟨y, rfl, hy⟩ := WithBot.coe_le_iff.1 hc
      exact Or.inr ⟨y, ⟨hx, hy⟩, rfl⟩

variable {c' : Idx.{u} e}

theorem through_cutLeft (h : Through c v) (h' : Through c' v) (hcc : c ≤ c') :
    Through c (cutLeft h') :=
  fun k => ⟨h k, WithBot.coe_le_coe.2 hcc⟩

theorem cutLeft_cutLeft (h : Through c v) (h' : Through c' v) (hcc : c ≤ c') :
    cutLeft (through_cutLeft h h' hcc) = cutLeft h := by
  refine ext (fun _ => rfl) fun k => ?_
  ext x
  exact ⟨fun hx => ⟨hx.1.1, hx.2⟩,
    fun hx => ⟨⟨hx.1, hx.2.trans (WithBot.coe_le_coe.2 hcc)⟩, hx.2⟩⟩

theorem comp_cutRight_cutRight (h : Through c v) (h' : Through c' v) (hcc : c ≤ c') :
    Chains.comp (cutRight (through_cutLeft h h' hcc)) (cutRight h') = cutRight h := by
  refine Chains.ext fun k => ?_
  ext x
  constructor
  · rintro (hx | hx)
    · exact ⟨hx.1.1, hx.2⟩
    · exact ⟨hx.1, hcc.trans hx.2⟩
  · intro hx
    rcases le_total x c' with hc | hc
    · exact Or.inl ⟨⟨hx.1, WithBot.coe_le_coe.2 hc⟩, hx.2⟩
    · exact Or.inr ⟨hx.1, hc⟩

end InfinityCat.BotStages
