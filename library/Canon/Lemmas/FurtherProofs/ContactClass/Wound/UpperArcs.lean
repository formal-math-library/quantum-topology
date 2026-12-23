/-
Admissible position of the lower circles off the upper arcs of the upper circles.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.AdmissiblePosition
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.CircleArcs

/-!
# Admissible position off the upper arcs

The surface of an open book has lower circles `α` and upper circles `a`, one of which, `a μ`, is the
meridian of the binding.  One lower circle `α i₀` bounds the upper half of the surface, and each
other one crosses the parts of the upper circles in the upper half once.  These upper arcs, with a
hook from `α i₀` along the meridian to a basepoint, and the lower circles do not separate the
surface.  So fingers of the lower circles to the basepoint, of any multiplicity, make the diagram
admissible, and the isotopy fixes `α i₀`, the upper arcs and the hook.

## Main definitions and results

* `FurtherProofs.ContactClass.IsUpperArcs`: the upper arcs.
* `FurtherProofs.ContactClass.IsUpperArcs.exists_admissible`: the isotopy.
-/

open Set Filter Function Topology FloerAnalysis HeegaardFloer MOV
open HeegaardFloer.CurveFamily
open Isotopy (IsBand)
open Manifold3 (IsAdmissibleDiagram)
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type} [TopologicalSpace S] {n : ℕ}

/-- The closed set `K` consists of *upper arcs* of the circles `a j` with `j ≠ μ` and is open in
them inside `O`.  A circle `α i` with `i ≠ i₀` meets it at most once, and off the circles `α` it
leads inside `O` to such a crossing. -/
structure IsUpperArcs (α a : Fin n → Circle → S) (μ i₀ : Fin n) (K O : Set S) : Prop where
  isClosed : IsClosed K
  isOpen : IsOpen O
  exists_mem : ∀ p ∈ K, ∃ j, j ≠ μ ∧ p ∈ range (a j)
  mem : ∀ p ∈ O, ∀ j, j ≠ μ → p ∈ range (a j) → p ∈ K
  subsingleton : ∀ i, i ≠ i₀ → (K ∩ range (α i)).Subsingleton
  exists_arc : ∀ p ∈ K, p ∉ (⋃ i, range (α i)) → ∃ P ⊆ ((O ∩ K) \ ⋃ i, range (α i)),
    IsPreconnected P ∧ p ∈ P ∧ ∃ i, i ≠ i₀ ∧ (O ∩ closure P ∩ range (α i)).Nonempty

variable [ChartedSpace ℂ S] [RiemannSurface S] {α a : Fin n → Circle → S} {μ i₀ : Fin n}
  {K O : Set S}

/-- **Admissible position off the upper arcs.**  The band `B` about `a μ` misses the other upper
circles, and a sector of it misses the lower circles and holds a hook from the only crossing of
`α i₀` and `a μ`. -/
theorem IsUpperArcs.exists_admissible [CompactSpace S] [ConnectedSpace S]
    (h : IsUpperArcs α a μ i₀ K O) (hα : IsSystem ∅ α) (ha : IsSystem ∅ a) (hx : Crosses α a)
    {B : ℝ × ℝ → S} (hB : IsBand B) (hBμ : range (a μ) ⊆ range fun s => B (s, 0))
    (hBa : ∀ j, j ≠ μ → ∀ p : ℝ × ℝ, |p.2| < 1 → B p ∉ range (a j)) {x y s₀ t₁ : ℝ}
    (hs₀ : s₀ ∈ Ioo x y) (hxy : y ≤ x + 2 * π) (ht₁ : t₁ ∈ Ioo (0 : ℝ) 1)
    (hx₀ : range (α i₀) ∩ range (a μ) = {B (x, 0)})
    (hfree : ∀ i, ∀ s ∈ Ioo x y, ∀ t : ℝ, |t| < 1 → B (s, t) ∉ range (α i))
    {c₀ : Circle → S} (hc₀ : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c₀)
    (hxc : ∀ i s t, α i s = c₀ t → (conj (velocity (α i) s) * velocity c₀ t).im ≠ 0)
    {P : Set S} (hP : P.Finite) (hPα : ∀ i, Disjoint (range (α i)) P) {U : Set S} (hU : IsOpen U)
    (hwU : B (s₀, t₁) ∈ U) {N : ℕ} (hN : 0 < N) :
    ∃ D : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) (range (α i₀) ∪ K ∪ bandHook B x s₀ t₁ ∪ P),
      Crosses (fun i => D.map 1 ∘ α i) a ∧
      (∀ i s t, D.map 1 (α i s) = c₀ t →
        (conj (velocity (D.map 1 ∘ α i) s) * velocity c₀ t).im ≠ 0) ∧
      IsAdmissibleDiagram univ (fun i => D.map 1 ∘ α i) a {B (s₀, t₁)} ∧
      HasTips (fun i => D.map 1 ∘ α i) i₀ U (B (s₀, t₁)) N := by
  set W := ⋃ i, range (α i)
  have hμ : ∀ p : ℝ × ℝ, |p.2| < 1 → B p ∈ range (a μ) → p.2 = 0 := fun p hp h => by
    obtain ⟨θ, hθ⟩ := hBμ h
    exact (hB.injective p (θ, 0) hp (by simp) hθ.symm).1
  have hKB : ∀ p : ℝ × ℝ, |p.2| < 1 → B p ∉ K := fun p hp hK => by
    obtain ⟨j, hj, hm⟩ := h.exists_mem _ hK
    exact hBa j hj p hp hm
  have hx₀' : B (x, 0) ∈ range (α i₀) := (hx₀.symm.subset rfl).1
  have ht₁' : |t₁| < 1 := by rw [abs_of_pos ht₁.1]; exact ht₁.2
  -- the lower circles, the arcs and the hook do not separate
  obtain ⟨h1, h1d⟩ := isPreconnected_compl_union_arcs (K := K) (O := O)
    (a := fun j : {j // j ≠ μ} => a j) hα.isSmoothEmbedding hα.disjoint
    (fun j => ha.isSmoothEmbedding j) (fun i j hij => ha.disjoint fun e => hij (Subtype.ext e))
    (fun i j => hx i j) hα.isPreconnected_compl h.isClosed
    (fun p hp => by
      obtain ⟨j, hj, hm⟩ := h.exists_mem p hp
      exact mem_iUnion.2 ⟨⟨j, hj⟩, hm⟩) h.isOpen
    (fun p ⟨hp, hm⟩ => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hm
      exact h.mem p hp j j.2 hj) fun p hp hpW => by
    obtain ⟨P, hPO, hP, hpP, i, hi, c, ⟨hcO, hcP⟩, hci⟩ := h.exists_arc p hp hpW
    have hcK : c ∈ K := closure_minimal (fun z hz => (hPO hz).1.2) h.isClosed hcP
    exact ⟨P, hPO, hP, hpP, i, c, ⟨hcO, hcP⟩, (h.subsingleton i hi).eq_singleton_of_mem ⟨hcK, hci⟩⟩
  obtain ⟨h2, h2d⟩ := isPreconnected_compl_union_hook hB h1 h1d hs₀ hxy
    ⟨ht₁.1.le, ht₁.2⟩ (Or.inl (mem_iUnion.2 ⟨i₀, hx₀'⟩)) fun s hs t ht hm => by
    rcases hm with hm | hm
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact hfree i s hs t ht hi
    · exact hKB (s, t) ht hm
  have hαc : ∀ i, IsClosed (range (α i)) := fun i =>
    (isCompact_range (hα.isSmoothEmbedding i).contMDiff.continuous).isClosed
  have hcl := ((((hαc i₀).union h.isClosed).union (isClosed_bandHook hB x s₀ t₁)).union
    hP.isClosed)
  set C := range (α i₀) ∪ K ∪ bandHook B x s₀ t₁ ∪ P
  have hwα : ∀ i, B (s₀, t₁) ∉ range (α i) := fun i => hfree i s₀ hs₀ t₁ ht₁'
  have hwa : ∀ j, B (s₀, t₁) ∉ range (a j) := fun j hj => by
    by_cases h : j = μ
    · exact ht₁.1.ne' (hμ _ ht₁' (h ▸ hj))
    · exact hBa j h _ ht₁' hj
  have hne : ∀ i, α i 1 ≠ α i (-1) := fun i e =>
    Circle.neg_ne_self 1 ((hα.isSmoothEmbedding i).isEmbedding.injective e).symm
  have : Nontrivial S := ⟨_, _, hne i₀⟩
  have hnb := ConnectedSpace.neBot_nhdsWithin_compl_of_nontrivial_of_t1space (X := S)
  have hCW : (C ∪ W)ᶜ = (W ∪ K ∪ bandHook B x s₀ t₁)ᶜ \ P := by
    have e : range (α i₀) ∪ W = W := union_eq_right.2 (subset_iUnion (fun i => range (α i)) i₀)
    rw [show C ∪ W = range (α i₀) ∪ W ∪ K ∪ bandHook B x s₀ t₁ ∪ P by
      change range (α i₀) ∪ K ∪ bandHook B x s₀ t₁ ∪ P ∪ W = _
      ac_rfl, e, compl_union]
    rfl
  have hcut : ∀ i, i ≠ i₀ → ¬range (α i) ⊆ C := fun i hi hC => by
    have hK : range (α i) ⊆ K := fun z hz => by
      rcases hC hz with ((h0 | hK) | ⟨⟨s, t⟩, hst, rfl⟩) | hP
      · exact absurd h0 (disjoint_left.1 (hα.disjoint hi) hz)
      · exact hK
      · rcases hst with ⟨hs, rfl : t = 0⟩ | ⟨rfl : s = s₀, ht⟩
        · rcases hs.1.eq_or_lt with rfl | hlt
          · exact absurd hx₀' (disjoint_left.1 (hα.disjoint hi) hz)
          · exact absurd hz (hfree i s ⟨hlt, hs.2.trans_lt hs₀.2⟩ 0 (by simp))
        · exact absurd hz (hfree i s hs₀ t (by
            rw [abs_of_nonneg ht.1]
            exact ht.2.trans_lt ht₁.2))
      · exact absurd hP (disjoint_left.1 (hPα i) hz)
    exact hne i (h.subsingleton i hi ⟨hK (mem_range_self _), mem_range_self _⟩
      ⟨hK (mem_range_self _), mem_range_self _⟩)
  have hpre : IsPreconnected (C ∪ W)ᶜ := by
    rw [hCW]
    exact Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) (by simp)
      (((isClosed_iUnion_of_finite hαc).union h.isClosed).union
        (isClosed_bandHook hB x s₀ t₁)).isOpen_compl h2
      (fun _ _ => BoundarylessManifold.isInteriorPoint) hP
  have hcw : B (s₀, t₁) ∈ closure Cᶜ := by
    refine closure_mono ?_ ((h2d.sdiff_finite hP) _)
    rw [← hCW]
    exact compl_subset_compl.2 subset_union_left
  have hac : IsClosed (⋃ j, range (a j)) := isClosed_iUnion_of_finite fun j =>
    (isCompact_range (ha.isSmoothEmbedding j).contMDiff.continuous).isClosed
  have hw : B (s₀, t₁) ∈ C :=
    Or.inl (Or.inr (mem_image_of_mem B (Or.inr ⟨rfl, ht₁.1.le, le_rfl⟩)))
  obtain ⟨D, hD, htip⟩ := exists_tips_fixing (b := Sum.elim a fun _ : Unit => c₀)
    hα.isSmoothEmbedding hα.disjoint
    (by
      rintro (j | j)
      exacts [(ha.isSmoothEmbedding j).contMDiff, hc₀])
    (by
      rintro k (j | j) s t e
      exacts [hx k j s t e, hxc k s t e]) hcl
    (fun z hz => Or.inl (Or.inl (Or.inl hz))) hcut hpre ⟨hw, hcw⟩ hwα (hU.sdiff hac)
    ⟨hwU, fun h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact hwa j hj⟩ N
  have hD₀ : D.map 1 ∘ α i₀ = α i₀ := funext fun u =>
    D.map_eq_self 1 _ (Or.inl (Or.inl (Or.inl (mem_range_self u))))
  have hDx : Crosses (fun i => D.map 1 ∘ α i) a := fun i j s t h => hD i (Sum.inl j) s t h
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hDα : IsSystem {B (s₀, t₁)} fun i => D.map 1 ∘ α i := by
    have h := IsSystem.map (avoid := {B (s₀, t₁)}) (γ := α) ⟨hα.isSmoothEmbedding, hα.disjoint,
      fun i => disjoint_singleton_right.2 (hwα i), hα.isPreconnected_compl⟩ (D.map 1)
    rwa [image_singleton, D.map_eq_self 1 _ hw] at h
  refine ⟨D, hDx, fun i s t e => hD i (Sum.inr ()) s t e, ?_, htip.mono sdiff_subset⟩
  exact (htip.mono fun z hz => hz.2).isAdmissibleDiagram hN hDα ⟨ha.isSmoothEmbedding, ha.disjoint,
    fun j => disjoint_singleton_right.2 (hwa j), ha.isPreconnected_compl⟩ hDx (by rwa [hD₀])

end FurtherProofs.ContactClass

end
