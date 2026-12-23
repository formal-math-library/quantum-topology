/-
Functions with values ordered by three classes of the index and a given strict system of charts.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.PrescribedValues
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Rechart.Strict

/-!
# Ordered functions with given strict charts

The indices fall into three classes: at most one, two, at least three.  If no orbit of a
standard pseudo-gradient descends in the class, then it is one of a tame Morse function whose
critical values are distinct and ordered by the class, and for which given strict charts stay
strict.

## Main definitions

* `HandleCalculus.Rechart.HasOrderedValues v i a b`: distinct values ordered by the class.

## Main results

* `HandleCalculus.Rechart.exists_hasOrderedValues`: values refining given ones;
* `HandleCalculus.Rechart.exists_ordered`: the function.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Rechart

/-- Distinct values `v` with those of index at most one below `a`, those of index two between `a`
and `b`, and the others above `b`. -/
structure HasOrderedValues {ι : Type*} (v : ι → ℝ) (i : ι → ℕ) (a b : ℝ) : Prop where
  lt : a < b
  injective : Injective v
  low : ∀ q, i q ≤ 1 → v q < a
  middle : ∀ q, i q = 2 → a < v q ∧ v q < b
  high : ∀ q, 3 ≤ i q → b < v q

/-- Given values are refined to ordered ones: a pair keeps its strict order when the class of
the index does not descend. -/
theorem exists_hasOrderedValues {ι : Type*} [Finite ι] (F : ι → ℝ) (i : ι → ℕ) :
    ∃ (v : ι → ℝ) (a b : ℝ), HasOrderedValues v i a b ∧
      ∀ A B, (2 ≤ i A → 2 ≤ i B) → (3 ≤ i A → 3 ≤ i B) → F A < F B → v A < v B := by
  classical
  cases nonempty_fintype ι
  set c : ι → ℕ := fun q => min (max (i q) 1) 3
  set key : ι → ℕ ×ₗ (ℝ ×ₗ Fin (Fintype.card ι)) := fun q =>
    toLex (c q, toLex (F q, Fintype.equivFin ι q))
  set below : ι → Finset ι := fun q => Finset.univ.filter fun r => key r < key q
  set v : ι → ℝ := fun q => ((below q).card : ℝ)
  have hmono : ∀ A B, key A < key B → v A < v B := fun A B h => by
    refine Nat.cast_lt.2 (Finset.card_lt_card ⟨fun r hr => ?_, fun hsub => ?_⟩)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hr).2.trans h⟩
    · exact lt_irrefl _ (Finset.mem_filter.1
        (hsub (Finset.mem_filter.2 ⟨Finset.mem_univ A, h⟩))).2
  have hinj : Injective key := fun A B h => by
    have h1 := congrArg (fun z => (ofLex (ofLex z).2).2) h
    exact (Fintype.equivFin ι).injective h1
  set upto : ℕ → Finset ι := fun k => Finset.univ.filter fun r => c r ≤ k
  have hle : ∀ k q, c q ≤ k → v q + 1 ≤ ((upto k).card : ℝ) := fun k q hq => by
    have : (below q).card < (upto k).card := by
      refine Finset.card_lt_card ⟨fun r hr => ?_, fun hsub => ?_⟩
      · have h := (Finset.mem_filter.1 hr).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rcases Prod.Lex.toLex_lt_toLex.1 h with h | h
        exacts [h.le.trans hq, h.1.trans_le hq]
      · exact lt_irrefl _ (Finset.mem_filter.1
          (hsub (Finset.mem_filter.2 ⟨Finset.mem_univ q, hq⟩))).2
    show (((below q).card : ℕ) : ℝ) + 1 ≤ _
    exact_mod_cast this
  have hge : ∀ k q, k < c q → ((upto k).card : ℝ) ≤ v q := fun k q hq => by
    refine Nat.cast_le.2 (Finset.card_le_card fun r hr => ?_)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Prod.Lex.toLex_lt_toLex.2
      (Or.inl ((Finset.mem_filter.1 hr).2.trans_lt hq))⟩
  have hc : ∀ q, (i q ≤ 1 → c q = 1) ∧ (i q = 2 → c q = 2) ∧ (3 ≤ i q → c q = 3) := fun q =>
    ⟨fun h => by show min (max (i q) 1) 3 = 1; omega,
      fun h => by show min (max (i q) 1) 3 = 2; omega,
      fun h => by show min (max (i q) 1) 3 = 3; omega⟩
  have h12 : ((upto 1).card : ℝ) ≤ (upto 2).card :=
    Nat.cast_le.2 (Finset.card_le_card fun r hr => Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (Finset.mem_filter.1 hr).2.trans one_le_two⟩)
  refine ⟨v, (upto 1).card - 1 / 2, (upto 2).card - 1 / 4,
    ⟨by linarith, fun A B h => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩,
    fun A B h2 h3 hF => ?_⟩
  · by_contra hne
    rcases (hinj.ne hne).lt_or_gt with hlt | hlt
    · exact (hmono A B hlt).ne h
    · exact (hmono B A hlt).ne h.symm
  · linarith [hle 1 q ((hc q).1 hq).le]
  · exact ⟨by linarith [hge 1 q (by rw [(hc q).2.1 hq]; norm_num)],
      by linarith [hle 2 q ((hc q).2.1 hq).le]⟩
  · linarith [hge 2 q (by rw [(hc q).2.2 hq]; norm_num)]
  · refine hmono A B (Prod.Lex.toLex_lt_toLex.2 ?_)
    have hAB : c A ≤ c B := by
      show min (max (i A) 1) 3 ≤ min (max (i B) 1) 3
      omega
    rcases hAB.eq_or_lt with h | h
    · exact Or.inr ⟨h, Prod.Lex.toLex_lt_toLex.2 (Or.inl hF)⟩
    · exact Or.inl h

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {g : M → ℝ} {V Y : M → EuclideanSpace ℝ (Fin n)}

omit [IsManifold (𝓡 n) ∞ M] in
/-- A strict chart stays strict for a positive multiple of the function shifted near the
centre. -/
theorem IsStrictChart.of_affine {p : M} {i : ℕ}
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (he : IsStrictChart g Y p i e)
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g) {h : M → ℝ} {c ε : ℝ} (hε : 0 < ε)
    (hh : h =ᶠ[𝓝 p] fun x => c + ε * (g x - g p)) : IsStrictChart h Y p i e := by
  refine ⟨he.toIsLinearChart, he.le, fun v hv => ?_⟩
  have h0t : (0 : EuclideanSpace ℝ (Fin n)) ∈ e.target :=
    he.map_center ▸ e.map_source he.mem_source
  have hev : h ∘ e.symm =ᶠ[𝓝 0] fun z => c + ε * ((g ∘ e.symm) z - g p) := by
    have h1 := e.continuousAt_symm h0t
    have hs : e.symm 0 = p := by rw [← he.map_center, e.left_inv he.mem_source]
    rw [ContinuousAt, hs] at h1
    exact h1.eventually hh
  have hd : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      fderiv ℝ (fun z => c + ε * ((g ∘ e.symm) z - g p)) z = ε • fderiv ℝ (g ∘ e.symm) z := by
    filter_upwards [e.open_target.eventually_mem h0t] with z hz
    exact (((((contDiffAt_comp_symm hg he.mem_atlas hz).differentiableAt
      (by simp)).hasFDerivAt.sub_const (g p)).const_mul ε).const_add c).fderiv
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (g ∘ e.symm)) 0 :=
    ((contDiffAt_comp_symm hg he.mem_atlas h0t).fderiv_right (m := 1) le_rfl).differentiableAt
      (by simp)
  rw [hev.fderiv.fderiv_eq, Filter.EventuallyEq.fderiv_eq hd, fderiv_fun_const_smul hd2 ε]
  exact mul_pos hε (he.pos v hv)

variable [T2Space M] [SigmaCompactSpace M] {E : Ends n M}

/-- **An ordered function.**  A standard pseudo-gradient whose orbits do not descend in the class
of the index has a tame Morse function with distinct values ordered by the class, for which given
strict charts stay strict. -/
theorem exists_ordered (hg : E.IsMorse g)
    {i : {p // IsCriticalPoint (𝓡 n) g p} → ℕ}
    {e : {p // IsCriticalPoint (𝓡 n) g p} → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : ∀ q, IsStrictChart g Y q.1 (i q) (e q)) (hV : E.IsGradient g V)
    {φ : ℝ → M → M} (hφ : IsFlowOf φ V)
    (hno : ∀ x (A B : {p // IsCriticalPoint (𝓡 n) g p}),
      2 ≤ i A ∧ i B ≤ 1 ∨ 3 ≤ i A ∧ i B ≤ 2 → Tendsto (fun t => φ t x) atBot (𝓝 A.1) →
        ¬Tendsto (fun t => φ t x) atTop (𝓝 B.1)) :
    ∃ (h : M → ℝ) (a b : ℝ), E.IsMorse h ∧
      (∀ x, IsCriticalPoint (𝓡 n) h x ↔ IsCriticalPoint (𝓡 n) g x) ∧ E.IsGradient h V ∧
      HasOrderedValues (fun q : {p // IsCriticalPoint (𝓡 n) g p} => h q.1) i a b ∧
      ∀ q, IsStrictChart h Y q.1 (i q) (e q) := by
  classical
  have : Finite {p // IsCriticalPoint (𝓡 n) g p} := hg.finite_setOf_isCriticalPoint.to_subtype
  obtain ⟨v, a, b, hv, hmono⟩ :=
    exists_hasOrderedValues (fun q : {p // IsCriticalPoint (𝓡 n) g p} => g q.1) i
  set w : M → ℝ := fun x => if hx : IsCriticalPoint (𝓡 n) g x then v ⟨x, hx⟩ else 0
  have hs := hg.isMorse.1
  obtain ⟨h, hh, hhV, hcrit, ε, hε, hgerm⟩ := hV.exists_prescribed_criticalValues hg hφ w
    fun x A B hA hB hne hbot htop => by
      simp only [w, dif_pos hA, dif_pos hB]
      refine hmono ⟨A, hA⟩ ⟨B, hB⟩ (fun h2 => by_contra fun hB2 =>
          hno x ⟨A, hA⟩ ⟨B, hB⟩ (Or.inl ⟨h2, by omega⟩) hbot htop)
        (fun h3 => by_contra fun hB3 =>
          hno x ⟨A, hA⟩ ⟨B, hB⟩ (Or.inr ⟨h3, by omega⟩) hbot htop) ?_
      have hx : ¬IsCriticalPoint (𝓡 n) g x := fun hx => hne <| by
        have hc : ∀ t, φ t x = x := hV.pseudo.flow_eq_self hφ hx
        simp only [hc] at hbot htop
        exact (tendsto_nhds_unique hbot tendsto_const_nhds).trans
          (tendsto_nhds_unique tendsto_const_nhds htop)
      have h1 := (hV.pseudo.monotone_height hφ hs x).le_of_tendsto
        ((hs.continuous.tendsto _).comp hbot) 0
      have h2 := (hV.pseudo.monotone_height hφ hs x).ge_of_tendsto
        ((hs.continuous.tendsto _).comp htop) 1
      exact h1.trans_lt ((hV.pseudo.strictMono_height hφ hs hx one_pos).trans_le h2)
  refine ⟨h, a, b, hh, hcrit, hhV, ?_, fun q => (he q).of_affine hs hε (hgerm q.1 q.2).2⟩
  have hw : (fun q : {p // IsCriticalPoint (𝓡 n) g p} => h q.1) = v := funext fun q => by
    rw [(hgerm q.1 q.2).1]
    exact dif_pos q.2
  rwa [hw]

end HandleCalculus.Rechart

end
