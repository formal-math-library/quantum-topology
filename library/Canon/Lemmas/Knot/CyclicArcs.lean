/-
A closed chain of arcs without self-intersection is a simple closed curve.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.LocallyFinite

/-!
# Closed chains of arcs

Let `P (i, s)`, for `i : Fin (n + 1)` and `0 ≤ s ≤ 1`, be a cyclic chain of arcs in a Hausdorff
space: each arc is continuous and the end of the `i`-th arc is the start of the next one, the
indices being taken modulo `n + 1`.  If the chain passes through no point twice, then the set of
its points is the image of a topological embedding of the circle.

This is the topological input for polygonal knots, whose arcs are straight edges.
-/

open Set

namespace Knot

variable {X : Type*} {n : ℕ}

/-- The parametrization of a cyclic chain of arcs `P` by the real line: the point of parameter
`t ≥ 0` lies on the arc of index `⌊t⌋` modulo `n + 1`, at the position `t - ⌊t⌋`. -/
noncomputable def chainCurve (P : Fin (n + 1) × ℝ → X) (t : ℝ) : X :=
  P (Fin.ofNat (n + 1) ⌊t⌋₊, t - ⌊t⌋₊)

/-- On the `i`-th unit interval the curve of a chain of arcs runs along the `i`-th arc, also at
the right end point, where two consecutive arcs meet. -/
theorem chainCurve_eq_on_Icc (P : Fin (n + 1) × ℝ → X) (hglue : ∀ i, P (i, 1) = P (i + 1, 0))
    (i : Fin (n + 1)) {t : ℝ} (ht : t ∈ Icc (i : ℝ) (i + 1)) :
    chainCurve P t = P (i, t - i) := by
  rcases eq_or_lt_of_le ht.2 with h | h
  · subst h
    have h1 : ⌊((i : ℕ) : ℝ) + 1⌋₊ = (i : ℕ) + 1 := by
      have : ((i : ℕ) : ℝ) + 1 = (((i : ℕ) + 1 : ℕ) : ℝ) := by push_cast; exact rfl
      rw [this, Nat.floor_natCast]
    have h2 : Fin.ofNat (n + 1) ((i : ℕ) + 1) = i + 1 := by
      apply Fin.ext
      simp [Fin.ofNat, Fin.val_add]
    unfold chainCurve
    rw [h1, h2]
    have h3 : ((i : ℕ) : ℝ) + 1 - (((i : ℕ) + 1 : ℕ) : ℝ) = 0 := by push_cast; ring
    have h4 : ((i : ℕ) : ℝ) + 1 - ((i : ℕ) : ℝ) = 1 := by ring
    rw [h3, h4, hglue]
  · have h1 : ⌊t⌋₊ = (i : ℕ) := by
      rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) ht.1)]
      exact ⟨ht.1, h⟩
    have h2 : Fin.ofNat (n + 1) (i : ℕ) = i := by
      apply Fin.ext
      simp [Fin.ofNat, Nat.mod_eq_of_lt i.isLt]
    unfold chainCurve
    rw [h1, h2]

/-- The curve of a chain of continuous arcs is continuous on the interval `[0, n + 1]`. -/
theorem continuousOn_chainCurve [TopologicalSpace X] (P : Fin (n + 1) × ℝ → X)
    (hcont : ∀ i, ContinuousOn (fun s => P (i, s)) (Icc 0 1))
    (hglue : ∀ i, P (i, 1) = P (i + 1, 0)) :
    ContinuousOn (chainCurve P) (Icc (0 : ℝ) ((n + 1 : ℕ) : ℝ)) := by
  have hcov : Icc (0 : ℝ) ((n + 1 : ℕ) : ℝ) = ⋃ i : Fin (n + 1), Icc ((i : ℕ) : ℝ) ((i : ℕ) + 1) := by
    ext t
    simp only [mem_Icc, mem_iUnion]
    constructor
    · rintro ⟨h0, h1⟩
      rcases eq_or_lt_of_le h1 with h | h
      · refine ⟨Fin.last n, ?_, ?_⟩
        · rw [h]; push_cast; simp
        · rw [h]; push_cast; simp
      · have hfl : ⌊t⌋₊ < n + 1 := (Nat.floor_lt h0).2 h
        exact ⟨⟨⌊t⌋₊, hfl⟩, Nat.floor_le h0, (Nat.lt_floor_add_one t).le⟩
    · rintro ⟨i, h0, h1⟩
      refine ⟨le_trans (Nat.cast_nonneg _) h0, le_trans h1 ?_⟩
      have : (i : ℕ) + 1 ≤ n + 1 := i.isLt
      exact_mod_cast this
  rw [hcov]
  refine (locallyFinite_of_finite _).continuousOn_iUnion (fun i => isClosed_Icc) fun i => ?_
  have h1 : ContinuousOn (fun t : ℝ => P (i, t - (i : ℕ))) (Icc ((i : ℕ) : ℝ) ((i : ℕ) + 1)) := by
    refine (hcont i).comp (f := fun t : ℝ => t - ((i : ℕ) : ℝ))
      (continuous_id.sub continuous_const).continuousOn ?_
    intro t ht
    exact ⟨sub_nonneg.2 ht.1, sub_le_iff_le_add'.2 ht.2⟩
  exact h1.congr fun t ht => chainCurve_eq_on_Icc P hglue i ht

/-- The curve of a chain of arcs takes the same value at `0` and at `n + 1`. -/
theorem chainCurve_zero_eq (P : Fin (n + 1) × ℝ → X) :
    chainCurve P 0 = chainCurve P ((n + 1 : ℕ) : ℝ) := by
  unfold chainCurve
  rw [Nat.floor_natCast, Nat.floor_zero]
  have h : Fin.ofNat (n + 1) (n + 1) = Fin.ofNat (n + 1) 0 := by
    apply Fin.ext
    simp [Fin.ofNat]
  rw [h]
  simp

/-- A parameter `t` in `[0, n + 1)` is determined by the index of its arc and its position on
that arc. -/
theorem chainCurve_param_mem {t : ℝ} (ht : t ∈ Ico (0 : ℝ) ((n + 1 : ℕ) : ℝ)) :
    ((Fin.ofNat (n + 1) ⌊t⌋₊ : Fin (n + 1)) : ℕ) = ⌊t⌋₊ ∧ t - ⌊t⌋₊ ∈ Ico (0 : ℝ) 1 := by
  have hfl : ⌊t⌋₊ < n + 1 := (Nat.floor_lt ht.1).2 ht.2
  refine ⟨by simp [Fin.ofNat, Nat.mod_eq_of_lt hfl], ?_, ?_⟩
  · exact sub_nonneg.2 (Nat.floor_le ht.1)
  · linarith [Nat.lt_floor_add_one t]

/-- If a chain of arcs passes through no point twice, its curve is injective on `[0, n + 1)`. -/
theorem injOn_chainCurve (P : Fin (n + 1) × ℝ → X)
    (hinj : InjOn P (univ ×ˢ Ico (0 : ℝ) 1)) :
    InjOn (chainCurve P) (Ico (0 : ℝ) ((n + 1 : ℕ) : ℝ)) := by
  intro t ht t' ht' h
  obtain ⟨h1, h2⟩ := chainCurve_param_mem ht
  obtain ⟨h1', h2'⟩ := chainCurve_param_mem ht'
  have h3 := hinj (mk_mem_prod (mem_univ _) h2) (mk_mem_prod (mem_univ _) h2') h
  have h4 : ⌊t⌋₊ = ⌊t'⌋₊ := by
    rw [← h1, ← h1']
    exact congrArg (fun p : Fin (n + 1) × ℝ => (p.1 : ℕ)) h3
  have h5 : t - ⌊t⌋₊ = t' - ⌊t'⌋₊ := congrArg Prod.snd h3
  rw [h4] at h5
  linarith

/-- The points of the curve of a chain of arcs, for parameters in `[0, n + 1)`, are the points
`P (i, s)` with `0 ≤ s < 1`. -/
theorem image_chainCurve (P : Fin (n + 1) × ℝ → X) :
    chainCurve P '' Ico (0 : ℝ) ((n + 1 : ℕ) : ℝ) = P '' (univ ×ˢ Ico (0 : ℝ) 1) := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, mk_mem_prod (mem_univ _) (chainCurve_param_mem ht).2, rfl⟩
  · rintro ⟨⟨i, s⟩, ⟨-, hs⟩, rfl⟩
    have hs' : s ∈ Ico (0 : ℝ) 1 := hs
    have hfl : ⌊((i : ℕ) : ℝ) + s⌋₊ = (i : ℕ) := by
      rw [Nat.floor_eq_iff (by have := hs'.1; positivity)]
      exact ⟨by linarith [hs'.1], add_lt_add_of_le_of_lt le_rfl hs'.2⟩
    refine ⟨(i : ℕ) + s, ⟨by have := hs'.1; positivity, ?_⟩, ?_⟩
    · have : ((i : ℕ) : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast i.isLt
      exact (add_lt_add_of_le_of_lt le_rfl hs'.2).trans_le this
    · unfold chainCurve
      rw [hfl]
      have h2 : Fin.ofNat (n + 1) (i : ℕ) = i := by
        apply Fin.ext
        simp [Fin.ofNat, Nat.mod_eq_of_lt i.isLt]
      rw [h2]
      simp

/-- **A closed chain of arcs without self-intersection is a simple closed curve.**  Let
`P (i, s)`, `i : Fin (n + 1)`, be arcs in a Hausdorff space, each continuous for `0 ≤ s ≤ 1`, the
end `P (i, 1)` of each arc being the start `P (i + 1, 0)` of the next one (indices modulo
`n + 1`).  If `P` is injective on the parameters `(i, s)` with `0 ≤ s < 1`, then the set of these
points is the image of a topological embedding of the circle. -/
theorem exists_circle_embedding_of_chain [TopologicalSpace X] [T2Space X]
    (P : Fin (n + 1) × ℝ → X)
    (hcont : ∀ i, ContinuousOn (fun s => P (i, s)) (Icc 0 1))
    (hglue : ∀ i, P (i, 1) = P (i + 1, 0))
    (hinj : InjOn P (univ ×ˢ Ico (0 : ℝ) 1)) :
    ∃ γ : Circle → X, Topology.IsEmbedding γ ∧ range γ = P '' (univ ×ˢ Ico (0 : ℝ) 1) := by
  have hN : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have : Fact ((0 : ℝ) < ((n + 1 : ℕ) : ℝ)) := ⟨hN⟩
  set T : ℝ := ((n + 1 : ℕ) : ℝ) with hT
  let g : AddCircle T → X := AddCircle.liftIco T 0 (chainCurve P)
  have hg_cont : Continuous g := by
    refine AddCircle.liftIco_zero_continuous ?_ ?_
    · exact chainCurve_zero_eq P
    · exact continuousOn_chainCurve P hcont hglue
  have hg_apply : ∀ t ∈ Ico (0 : ℝ) T, g (t : AddCircle T) = chainCurve P t := by
    intro t ht
    exact AddCircle.liftIco_coe_apply (by rwa [zero_add])
  have hg_inj : Function.Injective g := by
    intro x y hxy
    obtain ⟨a, ha, rfl⟩ := AddCircle.eq_coe_Ico x
    obtain ⟨b, hb, rfl⟩ := AddCircle.eq_coe_Ico y
    rw [hg_apply a ha, hg_apply b hb] at hxy
    rw [injOn_chainCurve P hinj ha hb hxy]
  have hg_range : range g = P '' (univ ×ˢ Ico (0 : ℝ) 1) := by
    rw [← image_chainCurve P]
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨a, ha, rfl⟩ := AddCircle.eq_coe_Ico y
      exact ⟨a, ha, (hg_apply a ha).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(t : AddCircle T), hg_apply t ht⟩
  have hg_emb : Topology.IsEmbedding g := (hg_cont.isClosedEmbedding hg_inj).isEmbedding
  let e : Circle ≃ₜ AddCircle T := (AddCircle.homeomorphCircle hN.ne').symm
  refine ⟨g ∘ e, hg_emb.comp e.isEmbedding, ?_⟩
  rw [range_comp, e.surjective.range_eq, image_univ, hg_range]

end Knot
