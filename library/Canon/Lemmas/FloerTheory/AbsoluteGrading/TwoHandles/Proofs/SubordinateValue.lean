/-
The degree of the top generator of two systems that bands and single crossings pair.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.BandSwap
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.ExchangeValue
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.LensDegree
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.OnceSwap
import Canon.Lemmas.FloerTheory.Invariance.Theta.GraphLens

/-!
# The value at the top of a subordinate pair in normal form

Let every circle of a system meet only the circle of the same number of the other system, the
circles of a set `L` of numbers once and each of the others as the core of a band meets the graph
of a small sine.  Diffeomorphisms of the pairs compose to one that exchanges the systems; the top
generator goes to the one with the second corner in every band, which is `d - |L|` degrees lower.
So a degree with the differences of the classes, carried by pointed diffeomorphisms and negated by
the interchange of the systems, is half of that at the top.

## Main results

* `FloerTheory.AbsoluteGrading.exists_bandPairSwap`: one band pair.
* `FloerTheory.AbsoluteGrading.two_mul_eq_of_normalForm`: the value at the top.
-/

open Set Filter Function Manifold3 HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace FloerTheory.AbsoluteGrading

open Isotopy (IsBand IsPositiveAt lensHeight wave)

/-- The wave `(1/4, 0)` is the height of the graph at a lens. -/
theorem wave_quarter_eq_lensHeight (s : ℝ) : wave (1 / 4, 0) s = lensHeight s := by
  simp [wave, lensHeight]
  ring

/-- What the other pairs and the basepoints occupy. -/
def othersOfPair (D : PointedDiagram) (i : Fin D.d) : Set D.Surface :=
  range D.w ∪ (otherCircles D.lower ∅ i ∪ otherCircles D.upper ∅ i)

/-- They form a closed set. -/
theorem isClosed_othersOfPair (D : PointedDiagram) (i : Fin D.d) :
    IsClosed (othersOfPair D i) := by
  refine (finite_range D.w).isClosed.union (IsClosed.union ?_ ?_) <;>
    refine isClosed_empty.union (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite
      fun _ => ?_)
  exacts [(D.isClosed_circles j).1, (D.isClosed_circles j).2]

/-- A circle of another number is among them. -/
theorem subset_othersOfPair {D : PointedDiagram} {i j : Fin D.d} (h : j ≠ i) :
    range (D.lower j) ∪ range (D.upper j) ⊆ othersOfPair D i := by
  rintro x (hx | hx)
  · exact Or.inr (Or.inl (Or.inr (mem_iUnion₂.2 ⟨j, h, hx⟩)))
  · exact Or.inr (Or.inr (Or.inr (mem_iUnion₂.2 ⟨j, h, hx⟩)))

/-- **One band pair**: a lens from the first corner to the second and a diffeomorphism that fixes
the others, exchanges the two circles and exchanges the corners. -/
theorem exists_bandPairSwap {D : PointedDiagram} {i : Fin D.d} {G : ℝ × ℝ → D.Surface}
    (hG : IsBand G) (hoff : ∀ p : ℝ × ℝ, |p.2| < 1 → G p ∉ othersOfPair D i)
    (hl : range (D.lower i) = range fun s => G (s, 0))
    (hu : range (D.upper i) = range fun s => G (s, lensHeight s)) :
    ∃ (R : Set D.Surface) (top bot : D.Surface)
      (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface),
      HS.IsLens D i R top bot ∧ (∀ m, D.w m ∉ R) ∧
      (∀ y, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e y : ℂ →L[ℝ] ℂ).det) ∧
      (∀ y ∈ othersOfPair D i, e y = y) ∧ e '' range (D.lower i) = range (D.upper i) ∧
      e '' range (D.upper i) = range (D.lower i) ∧ e top = bot := by
  wlog hpos : IsPositiveAt G 0 generalizing G
  · refine this hG.flipBand (fun p hp => hoff _ (by simpa using hp)) ?_ ?_
      (hG.isPositive_flipBand.2 hpos)
    · rw [hl, Isotopy.range_flipBand (k := fun _ : ℝ => 0) fun _ => neg_zero]
    · rw [hu, Isotopy.range_flipBand fun u => (Isotopy.lensHeight_add_pi u).symm]
  have hπ := Real.pi_pos
  have hb : ∀ s, |lensHeight s| < 1 := fun s =>
    (Isotopy.abs_lensHeight_lt s).trans (by norm_num)
  have hd : ∀ s, deriv lensHeight s = Real.cos s / 4 := fun s =>
    ((Real.hasDerivAt_sin s).div_const 4).deriv
  have hper : ∀ (k : ℤ) (s : ℝ), lensHeight (s + k * (2 * π)) = lensHeight s := fun k s => by
    simp [lensHeight, Real.sin_add_int_mul_two_pi]
  have hmeet : range (D.lower i) ∩ range (D.upper i) ⊆ {G (0, 0), G (π, 0)} := by
    rw [hl, hu]
    rintro _ ⟨⟨s, rfl⟩, u, hu'⟩
    obtain ⟨h2, k, hk⟩ := hG.injective (u, lensHeight u) (s, 0) (hb u) (by simp) hu'
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 (show Real.sin u = 0 by
      simpa [lensHeight] using h2)
    obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
    · refine Or.inl ?_
      show G (s, 0) = G (0, 0)
      simp only at hk
      push_cast at hn
      rw [show s = (0 : ℝ) + ((m - k : ℤ) : ℝ) * (2 * π) by push_cast; linarith,
        hG.periodic_int]
    · refine Or.inr ?_
      show G (s, 0) = G (π, 0)
      simp only at hk
      push_cast at hn
      rw [show s = π + ((m - k : ℤ) : ℝ) * (2 * π) by push_cast; linarith, hG.periodic_int]
  have hfin : (range (D.lower i) ∩ range (D.upper i)).Finite ∧
      (range (D.lower i) ∩ range (D.upper i)).ncard ≤ 2 :=
    ⟨((finite_singleton _).insert _).subset hmeet,
      (ncard_le_ncard hmeet ((finite_singleton _).insert _)).trans
        ((ncard_insert_le _ _).trans (by simp))⟩
  have hother : ∀ q : ℝ × ℝ, q.1 ∈ Icc 0 π → 0 ≤ q.2 → q.2 ≤ lensHeight q.1 → ∀ j ≠ i,
      G q ∉ range (D.lower j) ∧ G q ∉ range (D.upper j) := fun q _ h0 h1 j hj => by
    have hq := hoff q (by rw [abs_of_nonneg h0]; exact h1.trans_lt ((le_abs_self _).trans_lt (hb _)))
    exact ⟨fun h => hq (subset_othersOfPair hj (Or.inl h)),
      fun h => hq (subset_othersOfPair hj (Or.inr h))⟩
  have hlens := Theta.isLens_of_graph hG hpos (Real.contDiff_sin.div_const 4) hb hπ
      (lt_add_of_nonneg_of_lt (by norm_num) (lt_mul_of_one_lt_left hπ one_lt_two))
    (by simp [lensHeight]) (by simp [lensHeight]) (h := lensHeight)
    (fun s hs => div_pos (Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2) (by norm_num))
    (by rw [hd]; simp) (by rw [hd, Real.cos_pi]; norm_num) hl
    (fun s _ => Eventually.of_forall fun u => hu ▸ mem_range_self u)
    (fun q _ h0 h1 hq => by
      rw [hu] at hq
      obtain ⟨u, hu'⟩ := hq
      obtain ⟨h2, k, hk⟩ := hG.injective (u, lensHeight u) q (hb u)
        (by rw [abs_of_nonneg h0]; exact h1.trans_lt ((le_abs_self _).trans_lt (hb _))) hu'
      simp only at h2 hk
      rw [← h2, show u = q.1 + k * (2 * π) from le_antisymm (sub_le_iff_le_add'.1 hk.le)
          (le_sub_iff_add_le'.1 hk.ge), hper])
    hother hfin
  obtain ⟨e, hdet, hfix, he0, he1⟩ := exists_bandSwap hG (v := (1 / 4, 0)) (by norm_num)
  have himg : e '' range (D.lower i) = range (D.upper i) ∧
      e '' range (D.upper i) = range (D.lower i) := by
    rw [hl, hu, ← range_comp, ← range_comp]
    constructor
    · rw [show (e ∘ fun s => G (s, 0)) = (fun s => G (s, lensHeight s)) ∘ fun s => s + π from
        funext fun s => by rw [comp_apply, he0, wave_quarter_eq_lensHeight, comp_apply]]
      exact Surjective.range_comp (fun v => ⟨v - π, by simp⟩) _
    · rw [show (e ∘ fun s => G (s, lensHeight s)) = (fun s => G (s, 0)) ∘ fun s => s + π from
        funext fun s => by rw [comp_apply, ← wave_quarter_eq_lensHeight, he1, comp_apply]]
      exact Surjective.range_comp (fun v => ⟨v - π, by simp⟩) _
  refine ⟨_, _, _, e, hlens, fun m h => ?_, hdet, fun y hy => hfix y fun p hp h => ?_, himg.1,
    himg.2, ?_⟩
  · obtain ⟨q, ⟨-, h0, h1⟩, hq⟩ := h
    refine hoff q ?_ (hq ▸ Or.inl (mem_range_self m))
    rw [abs_of_pos h0]
    exact h1.trans_le ((le_abs_self _).trans (hb _).le)
  · exact hoff p hp (h ▸ hy)
  · rw [he0, zero_add, wave_quarter_eq_lensHeight, lensHeight, Real.sin_pi, zero_div]

/-- **The value at the top.**  In normal form twice the degree of the top generator is the number
of bands. -/
theorem two_mul_eq_of_normalForm {δ : PointedDegree} {D : PointedDiagram} (hk : D.k = 1)
    (hclasses : ∀ (x y : D.Generator) (m : ℤ),
      IsTorsionAt D x → D.HasDegreeDifference x y m → δ D x - δ D y = m)
    (hdiffeo : ∀ e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface,
      D.IsPointedDiffeomorphism (Duality.dual D) e → ∀ (x : D.Generator)
        (y : (Duality.dual D).Generator) (q : Fin D.d → D.Surface),
        x.1 = SymmetricProductSpace.mk q → y.1 = SymmetricProductSpace.mk (fun i => e (q i)) →
          IsTorsionAt D x → δ (Duality.dual D) y = δ D x)
    (hdual : ∀ x : (Duality.dual D).Generator, IsTorsionAt D (Duality.dualGenerator D x) →
      δ (Duality.dual D) x = -δ D (Duality.dualGenerator D x))
    (hne : ∀ i j, i ≠ j → Disjoint (range (D.lower i)) (range (D.upper j)))
    (L : Finset (Fin D.d))
    (honce : ∀ i ∈ L, (range (D.lower i) ∩ range (D.upper i)).ncard = 1)
    (hband : ∀ i ∉ L, ∃ G : ℝ × ℝ → D.Surface, IsBand G ∧
      (∀ p : ℝ × ℝ, |p.2| < 1 → G p ∉ othersOfPair D i) ∧
      range (D.lower i) = (range fun s => G (s, 0)) ∧
      range (D.upper i) = range fun s => G (s, lensHeight s))
    {θ : D.Generator} (htop : ∀ y, ∃ m : ℤ, 0 ≤ m ∧ D.HasDegreeDifference θ y m)
    (ht : IsTorsionAt D θ) : 2 * δ D θ = (D.d : ℚ) - (L.card : ℚ) := by
  classical
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  -- the diffeomorphisms and lenses of the single pairs
  have hone : ∀ i, ∃ (top bot : D.Surface) (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface),
      range (D.lower i) ∩ range (D.upper i) = {top, bot} ∧
      (∀ y, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e y : ℂ →L[ℝ] ℂ).det) ∧
      (∀ y ∈ othersOfPair D i, e y = y) ∧ e '' range (D.lower i) = range (D.upper i) ∧
      e '' range (D.upper i) = range (D.lower i) ∧ e top = bot ∧ (i ∈ L → top = bot) ∧
      (i ∉ L → ∃ R, HS.IsLens D i R top bot ∧ ∀ m, D.w m ∉ R) := by
    intro i
    by_cases hi : i ∈ L
    · obtain ⟨x, hx⟩ := ncard_eq_one.1 (honce i hi)
      have hoff : ∀ {c : Circle → D.Surface}, (∀ j ≠ i, Disjoint (range c) (range (D.lower j)) ∧
          Disjoint (range c) (range (D.upper j))) → (∀ k, D.w k ∉ range c) →
          Disjoint (range c) (othersOfPair D i) := fun hc hw => by
        simp only [othersOfPair, otherCircles, empty_union, disjoint_union_right,
          disjoint_iUnion_right]
        exact ⟨disjoint_right.2 fun _ ⟨k, hk⟩ => hk ▸ hw k, fun j hj => (hc j hj).1,
          fun j hj => (hc j hj).2⟩
      obtain ⟨e, hdet, hfix, hex, hbc, hcb⟩ := exists_onceSwap (D.lower_isSmoothEmbedding i)
        (D.upper_isSmoothEmbedding i) hx (fun u v h => D.transverse i i u v h)
        (isClosed_othersOfPair D i) ⟨D.w ⟨0, by omega⟩, Or.inl (mem_range_self _)⟩
        (hoff (fun j hj => ⟨D.lower_disjoint hj.symm, hne i j hj.symm⟩) fun k h =>
          D.w_notMem k (Or.inl (mem_iUnion.2 ⟨i, h⟩)))
        (hoff (fun j hj => ⟨(hne j i hj).symm, D.upper_disjoint hj.symm⟩) fun k h =>
          D.w_notMem k (Or.inr (mem_iUnion.2 ⟨i, h⟩)))
      exact ⟨x, x, e, by rw [hx, pair_eq_singleton], hdet, hfix, hbc, hcb, hex, fun _ => rfl,
        fun h => absurd hi h⟩
    · obtain ⟨G, hG, hoff, hl, hu⟩ := hband i hi
      obtain ⟨R, top, bot, e, hR, hw, hdet, hfix, h1, h2, h3⟩ :=
        exists_bandPairSwap hG hoff hl hu
      exact ⟨top, bot, e, hR.inter_eq, hdet, hfix, h1, h2, h3, fun h => absurd h hi,
        fun _ => ⟨R, hR, hw⟩⟩
  choose top bot e hinter hdet hfix hlu hul hetop hL hlens using hone
  have hmt : ∀ i, top i ∈ range (D.lower i) ∩ range (D.upper i) := fun i =>
    hinter i ▸ mem_insert _ _
  have hmb : ∀ i, bot i ∈ range (D.lower i) ∩ range (D.upper i) := fun i =>
    hinter i ▸ mem_insert_of_mem _ rfl
  -- their composite
  have hcomp : ∀ s : Finset (Fin D.d), ∃ E : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface,
      (∀ y, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) E y : ℂ →L[ℝ] ℂ).det) ∧
      (∀ k, E (D.w k) = D.w k) ∧
      (∀ i ∈ s, E '' range (D.lower i) = range (D.upper i) ∧
        E '' range (D.upper i) = range (D.lower i) ∧ E (top i) = bot i) ∧
      ∀ i ∉ s, ∀ y ∈ range (D.lower i) ∪ range (D.upper i), E y = y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞, fun y => ?_, fun _ => rfl, by simp,
        fun _ _ _ _ => rfl⟩
      rw [show ((Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞ : D.Surface → D.Surface)) = id from rfl,
        mfderiv_id]
      show 0 < (ContinuousLinearMap.id ℝ ℂ).det
      simp [ContinuousLinearMap.det]
    | insert i s his ih =>
      obtain ⟨E, hEdet, hEw, hEs, hEo⟩ := ih
      refine ⟨E.trans (e i), fun y => ?_, fun k => ?_, fun j hj => ?_, fun j hj y hy => ?_⟩
      · rw [Diffeomorph.coe_trans, mfderiv_comp y ((e i).mdifferentiable (by simp) _)
          (E.mdifferentiable (by simp) _)]
        exact det_comp_pos (hdet i _) (hEdet y)
      · show e i (E (D.w k)) = D.w k
        rw [hEw, hfix i _ (Or.inl (mem_range_self k))]
      · rw [Diffeomorph.coe_trans, image_comp, image_comp, comp_apply]
        rcases Finset.mem_insert.1 hj with rfl | hj
        · rw [(show EqOn E id (range (D.lower j)) from fun y h => hEo j his y (Or.inl h)).image_eq,
            (show EqOn E id (range (D.upper j)) from fun y h => hEo j his y (Or.inr h)).image_eq,
            image_id, image_id, hEo j his _ (Or.inl (hmt j).1)]
          exact ⟨hlu j, hul j, hetop j⟩
        · obtain ⟨h1, h2, h3⟩ := hEs j hj
          have hji : j ≠ i := fun h => his (h ▸ hj)
          have hsub := subset_othersOfPair hji
          rw [h1, h2, h3, (show EqOn (e i) id (range (D.upper j)) from fun y h =>
              hfix i y (hsub (Or.inr h))).image_eq,
            (show EqOn (e i) id (range (D.lower j)) from fun y h =>
              hfix i y (hsub (Or.inl h))).image_eq, image_id, image_id,
            hfix i _ (hsub (Or.inl (hmb j).1))]
          exact ⟨rfl, rfl, rfl⟩
      · simp only [Finset.mem_insert, not_or] at hj
        show e i (E y) = y
        rw [hEo j hj.2 y hy, hfix i y (subset_othersOfPair hj.1 hy)]
  obtain ⟨E, hEdet, hEw, hEs, -⟩ := hcomp Finset.univ
  have hE : D.IsPointedDiffeomorphism (Duality.dual D) E := by
    refine ⟨fun y _ => hEdet y, congrArg range (funext fun i => ?_),
      congrArg range (funext fun i => ?_), ?_⟩
    · rw [range_comp]; exact (hEs i (Finset.mem_univ i)).1
    · rw [range_comp]; exact (hEs i (Finset.mem_univ i)).2.1
    · rw [← range_comp]; exact congrArg range (funext fun k => hEw k)
  -- the generators with the second corner in a set of bands
  let pick : Finset (Fin D.d) → Fin D.d → D.Surface := fun s i => if i ∈ s then bot i else top i
  have hpick : ∀ s i, pick s i ∈ range (D.lower i) ∩ range (D.upper i) := fun s i => by
    simp only [pick]
    split_ifs
    exacts [hmb i, hmt i]
  let gen : Finset (Fin D.d) → D.Generator := fun s =>
    ⟨SymmetricProductSpace.mk (pick s), ⟨pick s, fun i => (hpick s i).1, rfl⟩,
      ⟨pick s, fun i => (hpick s i).2, rfl⟩⟩
  have hstep : ∀ (s : Finset (Fin D.d)) (i : Fin D.d), i ∉ s → i ∉ L →
      D.HasDegreeDifference (gen s) (gen (insert i s)) 1 := fun s i his hiL => by
    obtain ⟨R, hR, hw⟩ := hlens i hiL
    refine hasDegreeDifference_of_lens hne hR hw (fun k => (hpick s k).1) (by simp [pick, his])
      rfl (congrArg SymmetricProductSpace.mk (funext fun k => ?_))
    by_cases h : k = i <;> simp [pick, h]
  have hchain : ∀ s : Finset (Fin D.d), Disjoint s L →
      D.HasDegreeDifference (gen ∅) (gen s) (s.card : ℤ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => by simpa using D.hasDegreeDifference_self (gen ∅)
    | insert i s his ih =>
      intro h
      rw [Finset.disjoint_insert_left] at h
      rw [Finset.card_insert_of_notMem his, Nat.cast_add_one]
      exact (ih h.2).trans (hstep s i his h.1)
  -- the top generator has the first corner in every band
  obtain ⟨P, hP, hPθ⟩ := θ.2.1
  have hPu : ∀ i, P i ∈ range (D.lower i) ∩ range (D.upper i) := fun i => by
    obtain ⟨Q, hQ, hQθ⟩ := θ.2.2
    obtain ⟨π', hπ'⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hQθ.trans hPθ.symm)
    have hi : P i ∈ range (D.upper (π' i)) := by
      rw [show P i = Q (π' i) from congrFun hπ' i]
      exact hQ _
    refine ⟨hP i, ?_⟩
    by_cases h : π' i = i
    · rwa [h] at hi
    · exact absurd hi (disjoint_left.1 (hne i (π' i) (Ne.symm h)) (hP i))
  set s₀ : Finset (Fin D.d) := Finset.univ.filter fun i => i ∉ L ∧ P i = bot i
  have hPpick : pick s₀ = P := funext fun i => by
    have h := hPu i
    rw [hinter i] at h
    by_cases hi : i ∈ L
    · simp only [pick, s₀, Finset.mem_filter, hi, not_true, false_and, and_false, if_false]
      rcases h with h | h
      · exact h.symm
      · exact (hL i hi).trans h.symm
    · simp only [pick, s₀, Finset.mem_filter, Finset.mem_univ, hi, not_false_eq_true, true_and]
      split_ifs with h'
      · exact h'.symm
      · exact (h.resolve_right h').symm
  have hθ : θ = gen s₀ := Subtype.ext (by
    show θ.1 = SymmetricProductSpace.mk (pick s₀)
    rw [hPpick, hPθ])
  have hs₀ : s₀ = ∅ := by
    by_contra hne'
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hne'
    have hiL : i ∉ L := (Finset.mem_filter.1 hi).2.1
    have h1 := hstep (s₀.erase i) i (Finset.notMem_erase i s₀) hiL
    rw [Finset.insert_erase hi, ← hθ] at h1
    obtain ⟨m, hm, h2⟩ := htop (gen (s₀.erase i))
    have h3 := ht _ (h2.trans h1)
    exact hm.not_gt ((lt_add_of_pos_right _ zero_lt_one).trans_eq h3)
  rw [hs₀] at hθ
  subst hθ
  have hfin : D.HasDegreeDifference (gen ∅) (gen (Finset.univ \ L)) ((Finset.univ \ L).card : ℤ) :=
    hchain _ Finset.sdiff_disjoint
  have h := two_mul_eq_of_exchange hclasses hdiffeo hdual hE (x := gen ∅) rfl
    (congrArg SymmetricProductSpace.mk (funext fun i => ?_)) ht hfin
  · rw [h, Finset.card_sdiff_of_subset (Finset.subset_univ L), Finset.card_univ, Fintype.card_fin,
      Int.cast_natCast, Nat.cast_sub (by simpa using L.card_le_univ)]
  · simp only [pick, Finset.notMem_empty, if_false, (hEs i (Finset.mem_univ i)).2.2]
    by_cases hi : i ∈ L
    · simp [hi, hL i hi]
    · simp [hi]

end FloerTheory.AbsoluteGrading
