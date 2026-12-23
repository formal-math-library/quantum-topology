/-
The top generator of the upper circles and their translates after a handle.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.Proofs.TranslateFrame
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.LensDegree
import Canon.Lemmas.FloerTheory.Invariance.Theta.GraphLens
import Canon.Lemmas.FloerAnalysis.HS.OrientedBand

/-!
# The top of the translates

In the frame of the translates after a handle each upper circle but the last bounds one lens with
its translate, from the zero at which the graph rises in the positive band, and the last meets the
circle across the band once.  So the point of all the rises and of the crest is the top generator.

## Main results

* `FloerTheory.AbsoluteGrading.IsTranslateFrame.isTopIntersectionPoint`: the top.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer FloerAnalysis
open FloerAnalysis.Isotopy (IsBand IsBandFamily IsDiagramFamily withCircles)

noncomputable section

namespace FloerTheory.AbsoluteGrading.IsTranslateFrame

variable {E : PointedDiagram} {a b : Fin E.d} {G : ℝ × ℝ → E.Surface} {c : Circle → E.Surface}
  {m : ℕ} {κ ι : Option (Fin m) ≃ Fin E.d} {B : Fin m → ℝ × ℝ → E.Surface}
  {L : Fin m → Fin m → Set ℝ} {φ η : ℝ} {c' : Fin E.d → Circle → E.Surface}
  (h : IsTranslateFrame E a b G c κ ι B L φ η c')

include h

/-- In the oriented band the circles are the core and the graph of the same sine. -/
theorem oriented_iff (j : Fin m) {q : ℝ × ℝ} (hq : |q.2| < 1) {k : Fin E.d} :
    (HS.orientedBand (B j) q ∈ range (E.upper k) → k = ι (some j) ∧ q.2 = 0) ∧
      (HS.orientedBand (B j) q ∈ range (c' k) →
        k = ι (some j) ∧ q.2 = η * Real.sin (q.1 - φ)) := by
  obtain ⟨α, e, hαe, hO⟩ := HS.exists_orientedBand_eq (B j)
  have he : |e * q.2| < 1 := by
    rcases hαe with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simpa using hq
  rw [hO]
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · obtain ⟨rfl, h0⟩ := h.eq_of_mem_upper (p := (q.1 + α, e * q.2)) he hm
    refine ⟨rfl, (mul_eq_zero.1 h0).resolve_left ?_⟩
    rcases hαe with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> norm_num
  · obtain ⟨rfl, h0⟩ := h.eq_of_mem_translate (p := (q.1 + α, e * q.2)) he hm
    refine ⟨rfl, ?_⟩
    rcases hαe with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · simpa using h0
    · simp only [add_sub_right_comm, Real.sin_add_pi] at h0
      linarith

/-- The two circles in the oriented band. -/
theorem range_oriented (j : Fin m) :
    range (E.upper (ι (some j))) = (range fun s => HS.orientedBand (B j) (s, 0)) ∧
      range (c' (ι (some j))) =
        range fun s => HS.orientedBand (B j) (s, η * Real.sin (s - φ)) := by
  obtain ⟨α, e, hαe, hO⟩ := HS.exists_orientedBand_eq (B j)
  rw [h.core, h.graph]
  refine ⟨((Equiv.addRight α).surjective.range_comp fun s => B j (s, 0)).symm.trans
    (congrArg range (funext fun s => by simp [hO])),
    ((Equiv.addRight α).surjective.range_comp fun s => B j (s, η * Real.sin (s - φ))).symm.trans
      (congrArg range (funext fun s => ?_))⟩
  rcases hαe with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · simp [hO]
  · simp [hO, add_sub_right_comm, Real.sin_add_pi]

/-- An upper circle and its translate meet in the two zeros. -/
theorem inter_translate_subset (j : Fin m) :
    range (E.upper (ι (some j))) ∩ range (c' (ι (some j))) ⊆
      {HS.orientedBand (B j) (φ, 0), HS.orientedBand (B j) (φ + π, 0)} := by
  rintro x ⟨hx, hx'⟩
  rw [(h.range_oriented j).2] at hx'
  obtain ⟨u, rfl⟩ := hx'
  obtain ⟨-, h0⟩ := (h.oriented_iff j (q := (u, _)) (h.abs_height_lt u)).1 hx
  simp only at h0
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 ((mul_eq_zero.1 h0).resolve_left h.amplitude.1.ne')
  simp only [h0]
  rcases Int.even_or_odd n with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · left
    rw [show u = φ + i * (2 * π) by push_cast at hn; linarith,
      (HS.isBand_orientedBand (h.bands.isBand j)).periodic_int]
  · right
    rw [show u = φ + π + i * (2 * π) by push_cast at hn; linarith,
      (HS.isBand_orientedBand (h.bands.isBand j)).periodic_int]
    rfl

/-- An upper circle and its translate bound a lens that begins at the rise and misses the
basepoints. -/
theorem exists_isLens (hs : IsDiagramFamily E c') (hx : CurveFamily.Crosses E.upper c')
    (j : Fin m) :
    ∃ R : Set E.Surface,
      HS.IsLens (withCircles (Isotopy.isDiagramFamily_upper E) hs hx) (ι (some j)) R
        (HS.orientedBand (B j) (φ, 0)) (HS.orientedBand (B j) (φ + π, 0)) ∧ ∀ l, E.w l ∉ R := by
  set O := HS.orientedBand (B j)
  have hO : IsBand O := HS.isBand_orientedBand (h.bands.isBand j)
  set f : ℝ → ℝ := fun s => η * Real.sin (s - φ) with hf
  have hd : ∀ s, deriv f s = η * Real.cos (s - φ) := fun s => by
    simp [hf]
  have hstrip : ∀ q : ℝ × ℝ, q.1 ∈ Icc φ (φ + π) → 0 ≤ q.2 → q.2 ≤ f q.1 → |q.2| < 1 :=
    fun q _ h1 h2 => abs_lt.2 ⟨by linarith, by linarith [(abs_lt.1 (h.abs_height_lt q.1)).2]⟩
  refine ⟨_, Theta.isLens_of_graph
    (D := withCircles (Isotopy.isDiagramFamily_upper E) hs hx) (G := O) hO
    (HS.isPositive_orientedBand (h.bands.isBand j)) (by fun_prop) h.abs_height_lt
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by simp) (by simp)
    (fun s hs => mul_pos h.amplitude.1
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hs.1]) (by linarith [hs.2])))
    (by rw [hd]; simpa using h.amplitude.1) (by rw [hd]; simpa using h.amplitude.1)
    (h.range_oriented j).1
    (fun s _ => Eventually.of_forall fun u => (h.range_oriented j).2.superset (mem_range_self u))
    (fun q hq h1 h2 hm => ((h.oriented_iff j (hstrip q hq h1 h2)).2 hm).2)
    (fun q hq h1 h2 k hk => ⟨fun hm => hk ((h.oriented_iff j (hstrip q hq h1 h2)).1 hm).1,
      fun hm => hk ((h.oriented_iff j (hstrip q hq h1 h2)).2 hm).1⟩)
    ⟨(toFinite _).subset (h.inter_translate_subset j),
      (ncard_le_ncard (h.inter_translate_subset j) (toFinite _)).trans
        ((ncard_insert_le _ _).trans (by simp))⟩, ?_⟩
  rintro l ⟨q, ⟨hq, h1, h2⟩, he⟩
  obtain ⟨α, e, hαe, hOeq⟩ := HS.exists_orientedBand_eq (B j)
  have hq' := hstrip q (Ioo_subset_Icc_self hq) h1.le h2.le
  refine h.bands.notMem j (q.1 + α, e * q.2) ?_ (Or.inr ⟨l, (he.symm.trans (hOeq q))⟩)
  rcases hαe with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simpa using hq'

/-- **The top generator** of the upper circles and their translates: the crest and the rises. -/
theorem isTopIntersectionPoint (hs : IsDiagramFamily E c') (l : Fin E.k)
    {Y : Fin E.d → E.Surface}
    (hY0 : Y (ι none) = halfBand G (π / 2, 1 / 2))
    (hY : ∀ j, Y (ι (some j)) = HS.orientedBand (B j) (φ, 0)) :
    IsTopIntersectionPoint (range ∘ E.upper) (range ∘ c') (E.w l)
      (SymmetricProductSpace.mk Y) := by
  classical
  have hYmem : ∀ k, Y k ∈ range (E.upper k) ∩ range (c' k) := fun k => by
    obtain ⟨(- | j), rfl⟩ := ι.surjective k
    · rw [hY0, h.upper_none]; exact h.crest_mem
    · rw [hY, (h.range_oriented j).1, (h.range_oriented j).2]
      exact ⟨⟨φ, rfl⟩, φ, by simp⟩
  refine ⟨⟨⟨Y, fun k => (hYmem k).1, rfl⟩, ⟨Y, fun k => (hYmem k).2, rfl⟩⟩, ?_⟩
  rintro θ' ⟨⟨P, hP, rfl⟩, P', hP', he⟩
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 he
  have hPc : ∀ k, P k ∈ range (E.upper k) ∩ range (c' k) := fun k => by
    refine ⟨hP k, ?_⟩
    obtain ⟨i, hi⟩ : ∃ i, P k ∈ range (c' i) :=
      ⟨σ k, (congrFun hσ k).symm ▸ hP' (σ k)⟩
    have : i = k := by_contra fun hik => disjoint_left.1 (h.disjoint_translate hik) (hP k) hi
    exact this ▸ hi
  have hx : CurveFamily.Crosses E.upper c' :=
    SmallTranslate.crosses_of_isTransversePair h.isTransversePair_upper
  set D := withCircles (Isotopy.isDiagramFamily_upper E) hs hx
  set Q : Finset (Fin E.d) → Fin E.d → E.Surface := fun s k => if k ∈ s then P k else Y k with hQ
  have hQmem : ∀ s k, Q s k ∈ range (E.upper k) ∩ range (c' k) := fun s k => by
    simp only [hQ]
    split_ifs
    exacts [hPc k, hYmem k]
  let g : Finset (Fin E.d) → D.Generator := fun s => ⟨SymmetricProductSpace.mk (Q s),
    ⟨Q s, fun k => (hQmem s k).1, rfl⟩, ⟨Q s, fun k => (hQmem s k).2, rfl⟩⟩
  have hchain : ∀ s, ∃ n : ℕ, D.HasDegreeDifference (g ∅) (g s) n := fun s => by
    induction s using Finset.induction with
    | empty => exact ⟨0, by simpa using PointedDiagram.hasDegreeDifference_self (g ∅)⟩
    | insert k s hk ih =>
      obtain ⟨n, hn⟩ := ih
      by_cases hkP : P k = Y k
      · refine ⟨n, ?_⟩
        rwa [show g (insert k s) = g s from
          Subtype.ext (congrArg SymmetricProductSpace.mk (funext fun i => by
          by_cases hi : i = k
          · subst hi; simp [hQ, hk, hkP]
          · simp [hQ, hi]))]
      obtain ⟨(- | j), rfl⟩ := ι.surjective k
      · have h1 := (h.upper_of_mem_circle (hPc _).1
          (by rw [← h.range_last, ← h.upper_none]; exact (hPc _).2)).2
        exact absurd (h1.trans hY0.symm) hkP
      obtain ⟨R, hR, hw⟩ := h.exists_isLens hs hx j
      have hbot : P (ι (some j)) = HS.orientedBand (B j) (φ + π, 0) :=
        (h.inter_translate_subset j (hPc _)).resolve_left (hY j ▸ hkP)
      refine ⟨n + 1, ?_⟩
      push_cast
      refine hn.trans (hasDegreeDifference_of_lens (D := D)
        (fun i k hik => h.disjoint_translate (Ne.symm hik)) hR hw (P := Q s)
        (fun k => (hQmem s k).1) (by simp [hQ, hk, hY]) rfl ?_)
      refine congrArg SymmetricProductSpace.mk (funext fun i => ?_)
      by_cases hi : i = ι (some j)
      · subst hi; simp [hQ, hbot]
      · simp [hQ, hi]
  obtain ⟨n, φ', μ, nw, hμ, hnw, hn⟩ := hchain Finset.univ
  have key : ∀ {u v u' v' : SymmetricProductSpace E.Surface E.d}, u = u' → v = v' →
      (∃ (φ : WhitneyClass (torus (range ∘ E.upper)) (torus (range ∘ c')) u v) (μ n : ℤ),
        IsMaslovIndex (range ∘ E.upper) (range ∘ c') φ μ ∧
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ E.upper) (range ∘ c') (E.w l) φ n ∧
        0 ≤ degreeDrop μ n) →
      ∃ (φ : WhitneyClass (torus (range ∘ E.upper)) (torus (range ∘ c')) u' v') (μ n : ℤ),
        IsMaslovIndex (range ∘ E.upper) (range ∘ c') φ μ ∧
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ E.upper) (range ∘ c') (E.w l) φ n ∧
        0 ≤ degreeDrop μ n := by
    rintro u v _ _ rfl rfl h'
    exact h'
  refine key (u := (g ∅).1) (v := (g Finset.univ).1)
    (congrArg SymmetricProductSpace.mk (funext fun i => by simp [hQ]))
    (congrArg SymmetricProductSpace.mk (funext fun i => by simp [hQ]))
    ⟨φ', μ, nw l, hμ, hnw l, ?_⟩
  have : Subsingleton (Fin E.k) := by rw [h.k_eq]; infer_instance
  have h1 : maslovDifference μ nw = degreeDrop μ (nw l) := by
    simp only [maslovDifference, degreeDrop]
    rw [Fintype.sum_eq_single l fun i hi => absurd (Subsingleton.elim i l) hi]
  rw [← h1, ← hn]
  positivity

end FloerTheory.AbsoluteGrading.IsTranslateFrame

end
