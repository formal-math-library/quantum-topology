/-
Homotopy of paths inside a subset, and straight homotopies in real normed spaces.
-/
import Canon.Lemmas.FundamentalGroup.VanKampen
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Homotopy of paths inside a subset

For paths of a space `X` that stay in a set `S`, being homotopic inside `S` is the homotopy of the
restricted paths.  This is a congruence for the composition of paths, it is inherited by larger
sets, and in a convex set any two paths with the same end points are homotopic.

## Main definitions and results

* `Path.HomotopicIn S p q`: the paths `p` and `q` are homotopic inside `S`.
* `Path.HomotopicIn.of_homotopy`: a homotopy with all values in `S` gives homotopy inside `S`.
* `Path.HomotopicIn.of_convex`: paths in a convex subset of `S` are homotopic inside `S`.
* `Path.HomotopicIn.exists_homotopy`: a homotopy with all values in `S`.
-/

open Set
open scoped unitInterval

namespace Path

variable {X : Type*} [TopologicalSpace X] {S T : Set X} {a b c d : X}

/-- The paths `p` and `q` stay in `S` and are homotopic inside `S`. -/
def HomotopicIn (S : Set X) (p q : Path a b) : Prop :=
  ∃ (hp : ∀ t, p t ∈ S) (hq : ∀ t, q t ∈ S), (p.subtypeMk hp).Homotopic (q.subtypeMk hq)

namespace HomotopicIn

variable {p q r : Path a b} {p' q' : Path b c}

/-- The first path stays in the set. -/
theorem mem_left (h : p.HomotopicIn S q) (t : I) : p t ∈ S :=
  h.1 t

/-- The second path stays in the set. -/
theorem mem_right (h : p.HomotopicIn S q) (t : I) : q t ∈ S :=
  h.2.1 t

/-- A path inside the set is homotopic to itself inside the set. -/
theorem refl (hp : ∀ t, p t ∈ S) : p.HomotopicIn S p :=
  ⟨hp, hp, Path.Homotopic.refl _⟩

/-- Homotopy inside a set is symmetric. -/
theorem symm (h : p.HomotopicIn S q) : q.HomotopicIn S p :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Homotopy inside a set is transitive. -/
theorem trans (h : p.HomotopicIn S q) (h' : q.HomotopicIn S r) : p.HomotopicIn S r :=
  ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩

/-- Homotopy inside a set is inherited by larger sets. -/
theorem mono (h : p.HomotopicIn S q) (hST : S ⊆ T) : p.HomotopicIn T q := by
  obtain ⟨hp, hq, hh⟩ := h
  refine ⟨fun t => hST (hp t), fun t => hST (hq t), ?_⟩
  exact Path.Homotopic.of_forall_eq (fun _ => rfl) (fun _ => rfl)
    (hh.map ⟨inclusion hST, continuous_inclusion hST⟩)

/-- Homotopy inside a set is a congruence for composition. -/
theorem hcomp (h : p.HomotopicIn S q) (h' : p'.HomotopicIn S q') :
    (p.trans p').HomotopicIn S (q.trans q') := by
  refine ⟨trans_mem h.1 h'.1, trans_mem h.2.1 h'.2.1, ?_⟩
  rw [subtypeMk_trans p p' h.1 h'.1, subtypeMk_trans q q' h.2.1 h'.2.1]
  exact Path.Homotopic.hcomp h.2.2 h'.2.2

/-- Homotopy inside a set passes to the reversed paths. -/
theorem symm₂ (h : p.HomotopicIn S q) : p.symm.HomotopicIn S q.symm := by
  refine ⟨symm_mem h.1, symm_mem h.2.1, ?_⟩
  rw [subtypeMk_symm p h.1, subtypeMk_symm q h.2.1]
  exact h.2.2.symm₂

/-- Composition inside a set is associative up to homotopy inside the set. -/
theorem assoc {r' : Path c d} (hp : ∀ t, p t ∈ S) (hp' : ∀ t, p' t ∈ S) (hr : ∀ t, r' t ∈ S) :
    ((p.trans p').trans r').HomotopicIn S (p.trans (p'.trans r')) := by
  refine ⟨trans_mem (trans_mem hp hp') hr, trans_mem hp (trans_mem hp' hr), ?_⟩
  rw [subtypeMk_trans _ r' (trans_mem hp hp') hr, subtypeMk_trans p p' hp hp',
    subtypeMk_trans p _ hp (trans_mem hp' hr), subtypeMk_trans p' r' hp' hr,
    ← Path.Homotopic.Quotient.eq]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]

/-- A homotopy all of whose values lie in a set gives homotopy inside the set. -/
theorem of_homotopy (F : p.Homotopy q) (hF : ∀ x, F x ∈ S) : p.HomotopicIn S q := by
  refine ⟨fun t => by simpa using hF (0, t), fun t => by simpa using hF (1, t), ⟨?_⟩⟩
  exact
    { toFun := fun x => ⟨F x, hF x⟩
      continuous_toFun := F.continuous.subtype_mk _
      map_zero_left := fun t => Subtype.ext (F.apply_zero t)
      map_one_left := fun t => Subtype.ext (F.apply_one t)
      prop' := fun t x hx => Subtype.ext (F.eq_fst t hx) }

/-- A homotopy inside a set as a continuous map of the square into the set. -/
theorem exists_homotopy (h : p.HomotopicIn S q) : ∃ F : p.Homotopy q, ∀ x, F x ∈ S := by
  obtain ⟨hp, hq, ⟨G⟩⟩ := h
  exact ⟨{ toFun := fun x => (G x : X)
           continuous_toFun := continuous_subtype_val.comp G.continuous
           map_zero_left := fun t => congrArg Subtype.val (G.apply_zero t)
           map_one_left := fun t => congrArg Subtype.val (G.apply_one t)
           prop' := fun t x hx => congrArg Subtype.val (G.eq_fst t hx) }, fun x => (G x).2⟩

end HomotopicIn

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S K : Set E} {u v w : E}

/-- Two paths with the same end points whose segments between corresponding points lie in a set
are homotopic inside the set. -/
theorem HomotopicIn.of_segment {p q : Path u v} (h : ∀ t, segment ℝ (p t) (q t) ⊆ S) :
    p.HomotopicIn S q := by
  let F : p.Homotopy q :=
    { toFun := fun x => (1 - (x.1 : ℝ)) • p x.2 + (x.1 : ℝ) • q x.2
      continuous_toFun := by fun_prop
      map_zero_left := fun t => by simp
      map_one_left := fun t => by simp
      prop' := fun t x hx => by
        rcases hx with rfl | rfl <;>
          simp [← add_smul] }
  refine HomotopicIn.of_homotopy F fun x => h x.2 ?_
  exact ⟨1 - (x.1 : ℝ), x.1, by linarith [x.1.2.2], x.1.2.1, by ring, rfl⟩

/-- Two paths with the same end points in a convex subset of a set are homotopic inside it. -/
theorem HomotopicIn.of_convex (hK : Convex ℝ K) (hKS : K ⊆ S) {p q : Path u v}
    (hp : ∀ t, p t ∈ K) (hq : ∀ t, q t ∈ K) : p.HomotopicIn S q :=
  HomotopicIn.of_segment fun t => (hK.segment_subset (hp t) (hq t)).trans hKS

/-- A segment lies in every convex set that contains its end points. -/
theorem segment_mem_of_convex (hK : Convex ℝ K) (hu : u ∈ K) (hv : v ∈ K) (t : I) :
    Path.segment u v t ∈ K :=
  hK.segment_subset hu hv (by rw [← Path.range_segment]; exact mem_range_self t)

/-- A bent path and its chord are homotopic inside every set that contains the triangle. -/
theorem HomotopicIn.bend (h : convexHull ℝ {u, v, w} ⊆ S) :
    ((Path.segment u v).trans (Path.segment v w)).HomotopicIn S (Path.segment u w) := by
  have hc := convex_convexHull ℝ ({u, v, w} : Set E)
  have hm : ∀ x ∈ ({u, v, w} : Set E), x ∈ convexHull ℝ ({u, v, w} : Set E) :=
    fun x hx => subset_convexHull ℝ _ hx
  exact HomotopicIn.of_convex hc h
    (trans_mem (segment_mem_of_convex hc (hm u (by simp)) (hm v (by simp)))
      (segment_mem_of_convex hc (hm v (by simp)) (hm w (by simp))))
    (segment_mem_of_convex hc (hm u (by simp)) (hm w (by simp)))

end Normed

end Path
