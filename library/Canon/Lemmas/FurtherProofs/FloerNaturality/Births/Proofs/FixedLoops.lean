/-
Loops such that the pushes along them keep a birth.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.DualDiscs
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.FixedBirths
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.FootPushes

/-!
# Loops that keep a birth

A push of the second new point along a loop changes a dual circle, and maybe its birth. The loops
whose pushes keep the birth form a group up to homotopy. So a loop is one of them when it is made of
the arcs of two dual circles with the same birth, up to loops in a part of the surface that are
known to keep it.

## Main definitions

* `FurtherProofs.FloerNaturality.BendTheory.Arrow.FixesLoop`: the pushes along a loop keep a
  birth.

## Main results

* `FurtherProofs.FloerNaturality.BendTheory.Arrow.FixesLoop.of_curve`: loops on an interval.
-/

noncomputable section

open CategoryTheory Set Topology TopologicalSpace Canon
open scoped unitInterval

universe u v

namespace FurtherProofs.FloerNaturality

/-- A path in a subspace. -/
theorem exists_path_of_mem {X : Type*} [TopologicalSpace X] {U : Opens X} {x y : U}
    {p : Path (x : X) y} (hp : ∀ t, p t ∈ U) : ∃ p' : Path x y, ∀ t, (p' t : X) = p t :=
  ⟨⟨⟨fun t => ⟨p t, hp t⟩, p.continuous.subtype_mk hp⟩, Subtype.ext p.source,
    Subtype.ext p.target⟩, fun _ => rfl⟩

/-- A closed curve is cut at the parameters `s` and `t`. -/
theorem exists_homotopic_of_loop {X : Type*} [TopologicalSpace X] {q : X} (W : C(ℝ, X))
    (h0 : W 0 = q) (h1 : W 1 = q) (s t : ℝ) {l : Path q q} (hl : ∀ u : I, l u = W u) :
    ∃ (z₁ : Path q (W s)) (c : Path (W s) (W t)) (z₂ : Path (W t) q),
      l.Homotopic ((z₁.trans c).trans z₂) ∧ (∀ u, z₁ u ∈ W '' uIcc 0 s) ∧
        (∀ u, c u ∈ W '' uIcc s t) ∧ ∀ u, z₂ u ∈ W '' uIcc t 1 := by
  subst h0
  have hseg : ∀ a b : ℝ, ∀ u, Path.segment a b u ∈ uIcc a b := fun a b u => by
    rw [← segment_eq_uIcc, ← Path.range_segment]
    exact mem_range_self u
  have h := (SimplyConnectedSpace.paths_homotopic (Path.segment (0 : ℝ) 1)
    (((Path.segment 0 s).trans (.segment s t)).trans (.segment t 1))).map W
  refine ⟨(Path.segment 0 s).map W.continuous, (Path.segment s t).map W.continuous,
    ((Path.segment t 1).map W.continuous).cast rfl h1.symm, ?_, fun u => ⟨_, hseg _ _ u, rfl⟩,
    fun u => ⟨_, hseg _ _ u, rfl⟩, fun u => ⟨_, hseg _ _ u, rfl⟩⟩
  refine Path.Homotopic.of_forall_eq (fun u => ?_) (fun u => ?_) h
  · rw [hl]
    exact congrArg W (by simp [Path.segment_apply, AffineMap.lineMap_apply])
  · simp only [Path.trans_apply, Path.map_coe, Function.comp_apply]
    split_ifs <;> rfl

open BasedSurface

variable {F : BasedSurface} {K : Cut F}

/-- The second new point on the surface without the points at rest. -/
def Cut.second (K : Cut F) : K.offFoot := ⟨K.cap.disc₂ 0, mem_offFoot⟩

namespace BendTheory.Arrow

variable {C : Type u} [Category.{v} C] {T : BendTheory C} {F₀ : BasedSurface} {P : T.Pair F₀}
  {x : T.Arrow P K.base} {e : K.Dual} {l l' : Path K.second K.second}

/-- Some push along the loop keeps the birth. -/
def FixesLoop (x : T.Arrow P K.base) (e : K.Dual) (l : Path K.second K.second) : Prop :=
  ∃ (g : Diffeo F F) (h : Diffeo K.base K.base),
    K.IsFootPush (l.map continuous_subtype_val) h ∧ x.Fixes e g h

/-- Homotopic loops. -/
theorem FixesLoop.congr (h : x.FixesLoop e l) (hl : l.Homotopic l') : x.FixesLoop e l' := by
  obtain ⟨g, k, hk, hx⟩ := h
  obtain ⟨H⟩ := hl
  exact ⟨g, k, hk.congr (H.map ⟨_, continuous_subtype_val⟩) fun z => (H z).2, hx⟩

/-- Composites. -/
theorem FixesLoop.trans (h : x.FixesLoop e l) (h' : x.FixesLoop e l') :
    x.FixesLoop e (l.trans l') := by
  obtain ⟨g, k, hk, hx⟩ := h
  obtain ⟨g', k', hk', hx'⟩ := h'
  exact ⟨_, _, (Path.map_trans l l' continuous_subtype_val).symm ▸ hk.trans hk', hx.trans hx'⟩

/-- Inverses. -/
theorem FixesLoop.symm (h : x.FixesLoop e l) : x.FixesLoop e l.symm := by
  obtain ⟨g, k, hk, hx⟩ := h
  exact ⟨_, _, hk.symm, hx.symm⟩

/-- Let the loops `l` and `l'` run along one path `c`: after the path `a` the loop `l` is `δ`
followed by `r₁`, `c` and `r₂`, and `l'` is made of `z₁`, `c` and `z₂`. When `l` and the two loops
that the other paths form keep the birth, so does `l'`. -/
theorem FixesLoop.of_tied {y₁ y₂ z z' : K.offFoot} {a : Path z K.second} {a' : Path z' K.second}
    {δ : Path z z'} {c : Path y₁ y₂} {r₁ : Path z' y₁} {r₂ : Path y₂ K.second}
    {z₁ : Path K.second y₁} {z₂ : Path y₂ K.second} (h : x.FixesLoop e l)
    (h₁ : (a.trans l).Homotopic (δ.trans a')) (h₂ : a'.Homotopic ((r₁.trans c).trans r₂))
    (h₃ : l'.Homotopic ((z₁.trans c).trans z₂))
    (hu : x.FixesLoop e ((z₁.trans r₁.symm).trans (δ.symm.trans a)))
    (hv : x.FixesLoop e (r₂.symm.trans z₂)) : x.FixesLoop e l' := by
  refine ((hu.trans h).trans hv).congr (Path.Homotopic.trans ?_ h₃.symm)
  have key : arrow ((((z₁.trans r₁.symm).trans (δ.symm.trans a)).trans l).trans
      (r₂.symm.trans z₂)) = arrow ((z₁.trans c).trans z₂) := by
    have e1 : arrow a ≫ arrow l = arrow δ ≫ arrow a' := by
      rw [← arrow_trans, ← arrow_trans, arrow_eq h₁]
    have e2 : arrow a' = (arrow r₁ ≫ arrow c) ≫ arrow r₂ := by
      rw [arrow_eq h₂, arrow_trans, arrow_trans]
    simp only [arrow_trans, arrow_symm, Category.assoc]
    rw [reassoc_of% e1, e2]
    simp
  exact Path.Homotopic.Quotient.eq.1 key

/-- **Loops on an interval.** The loops in `R` keep the birth, and so does `l`. After the path `a`
the loop `l` is `δ` followed by a path on the embedded interval `d`. The loop `l'` is the curve `W`,
which is on this interval between the parameters `α` and `β`. If all other parts lie in `R`, then
`l'` keeps the birth. -/
theorem FixesLoop.of_curve {R : Set K.offFoot}
    (hR : ∀ u : Path K.second K.second, (∀ t, u t ∈ R) → x.FixesLoop e u) (hl : x.FixesLoop e l)
    {z z' : K.offFoot} {a : Path z K.second} {a' : Path z' K.second} {δ : Path z z'}
    (h : (a.trans l).Homotopic (δ.trans a')) (ha : ∀ t, a t ∈ R) (hδ : ∀ t, δ t ∈ R) {E : Set ℝ}
    (hE : Convex ℝ E) {d : E → K.offFoot} (hd : IsEmbedding d) (ha' : ∀ t, a' t ∈ range d)
    {W : C(ℝ, K.offFoot)} (hW0 : W 0 = K.second) (hW1 : W 1 = K.second) {α β : ℝ}
    (hWR : ∀ t ∈ uIcc 0 α ∪ uIcc β 1, W t ∈ R) (hWd : ∀ t ∈ uIcc α β, W t ∈ range d)
    {s₀ s₁ s₂ s₃ : E} (h₀ : d s₀ = z') (h₁ : d s₁ = W α) (h₂ : d s₂ = W β) (h₃ : d s₃ = K.second)
    (hdR : ∀ t : E, (t : ℝ) ∈ uIcc (s₀ : ℝ) s₁ ∪ uIcc (s₂ : ℝ) s₃ → d t ∈ R)
    (hl' : ∀ t : I, l' t = W t) : x.FixesLoop e l' := by
  have hseg : ∀ s t : E, ∃ p : Path s t, ∀ u, (p u : ℝ) ∈ uIcc (s : ℝ) t := fun s t => by
    have h : ∀ u, Path.segment (s : ℝ) t u ∈ uIcc (s : ℝ) t := fun u => by
      rw [← segment_eq_uIcc, ← Path.range_segment]
      exact mem_range_self u
    have hE' : uIcc (s : ℝ) t ⊆ E := by
      rw [← segment_eq_uIcc]
      exact hE.segment_subset s.2 t.2
    exact ⟨⟨⟨fun u => ⟨Path.segment (s : ℝ) t u, hE' (h u)⟩,
      (Path.segment (s : ℝ) t).continuous.subtype_mk _⟩, Subtype.ext (Path.segment _ _).source,
      Subtype.ext (Path.segment _ _).target⟩, h⟩
  have : ContractibleSpace E := hE.contractibleSpace ⟨_, s₀.2⟩
  obtain ⟨z₁, c, z₂, hc, hz₁, hcW, hz₂⟩ := exists_homotopic_of_loop W hW0 hW1 α β hl'
  obtain ⟨p₁, hp₁⟩ := hseg s₀ s₁
  obtain ⟨p₂, hp₂⟩ := hseg s₂ s₃
  let r₁ : Path z' (W α) := (p₁.map hd.continuous).cast h₀.symm h₁.symm
  let r₂ : Path (W β) K.second := (p₂.map hd.continuous).cast h₂.symm h₃.symm
  have hr₁ : ∀ t, r₁ t ∈ R := fun t => hdR _ (.inl (hp₁ t))
  have hr₂ : ∀ t, r₂ t ∈ R := fun t => hdR _ (.inr (hp₂ t))
  have htr : ∀ {A : Set K.offFoot} {x y z : K.offFoot} {p : Path x y} {q : Path y z},
      (∀ t, p t ∈ A) → (∀ t, q t ∈ A) → ∀ t, p.trans q t ∈ A := fun hp hq t => by
    rw [Path.trans_apply]
    split_ifs
    exacts [hp _, hq _]
  refine hl.of_tied (c := c) (r₁ := r₁) (r₂ := r₂) h (homotopic_of_mem_range hd _ _ ha' ?_) hc
    (hR _ ?_) (hR _ ?_)
  · refine htr (htr (fun t => ⟨_, rfl⟩) fun t => ?_) fun t => ⟨_, rfl⟩
    obtain ⟨u, hu, h⟩ := hcW t
    exact h ▸ hWd u hu
  · refine htr (htr (fun t => ?_) fun t => hr₁ _) (htr (fun t => hδ _) ha)
    obtain ⟨u, hu, h⟩ := hz₁ t
    exact h ▸ hWR u (.inl hu)
  · refine htr (fun t => hr₂ _) fun t => ?_
    obtain ⟨u, hu, h⟩ := hz₂ t
    exact h ▸ hWR u (.inr hu)

end BendTheory.Arrow

end FurtherProofs.FloerNaturality

end
