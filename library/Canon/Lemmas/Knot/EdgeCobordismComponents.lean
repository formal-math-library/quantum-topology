/-
The components of an edge cobordism of a cube of resolutions run out to the ends.
-/
import Canon.Knot.Cobordism
import Canon.Knot.SaddleCobordism
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Connected.PathConnected

/-!
# The components of an edge cobordism

An edge cobordism is a product outside some balls and a saddle in each of them, and every point of
a saddle is joined inside the saddle to the bottom level.  So every point of a link cobordism
whose surface is an edge cobordism lies in a connected part of its carrier that contains a
vertical half-line: no component is closed.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- The segment from a parameter `(a, b)` of the twisted rectangle that is not a corner to the
middle `(1, 0)` of a side stays away from the corners. -/
theorem segment_to_middle {a b s : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hc : ¬(|a| = 1 ∧ |b| = 1)) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    |(1 - s) * a + s| ≤ 1 ∧ |(1 - s) * b| ≤ 1 ∧
      ¬(|(1 - s) * a + s| = 1 ∧ |(1 - s) * b| = 1) := by
  rw [abs_le] at ha hb
  refine ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, abs_le.2 ⟨by nlinarith, by nlinarith⟩, ?_⟩
  rintro ⟨hA, hB⟩
  rcases h0.eq_or_lt with rfl | hs
  · exact hc ⟨by simpa using hA, by simpa using hB⟩
  · rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - s)] at hB
    have : |b| ≤ 1 := abs_le.2 hb
    nlinarith [abs_nonneg b]

/-- Every point of the saddle model lies in a connected part of it that reaches the level `0`. -/
theorem exists_isPreconnected_saddlePicture (j : ZMod 3)
    {q : EuclideanSpace ℝ (Fin 3) × ℝ} (hq : q ∈ saddlePicture j) :
    ∃ C ⊆ saddlePicture j, IsPreconnected C ∧ q ∈ C ∧ ∃ y, (y, (0 : ℝ)) ∈ C := by
  let f : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ :=
    ![Prod.map (thirdTurn ∘ thirdTurn) id, Prod.map thirdTurn id, id] j
  have hf : Continuous f ∧ ∀ x, (f x).2 = x.2 := by
    fin_cases j
    · exact ⟨(thirdTurn.continuous.comp thirdTurn.continuous).prodMap continuous_id, fun _ => rfl⟩
    · exact ⟨thirdTurn.continuous.prodMap continuous_id, fun _ => rfl⟩
    · exact ⟨continuous_id, fun _ => rfl⟩
  obtain ⟨r, hr, rfl⟩ := hq
  suffices h : ∃ D ⊆ {p | ∃ a b : ℝ, |a| ≤ 1 ∧ |b| ≤ 1 ∧ ¬(|a| = 1 ∧ |b| = 1) ∧
      p = (twistedRectangle a b, saddleHeight a b)} ∪
      Set.range tetraVertex ×ˢ Set.Icc (0 : ℝ) 1, IsPreconnected D ∧ r ∈ D ∧
        ∃ y, (y, (0 : ℝ)) ∈ D by
    obtain ⟨D, hD, hc, hrD, y, hy⟩ := h
    exact ⟨f '' D, Set.image_mono hD, hc.image f hf.1.continuousOn, ⟨r, hrD, rfl⟩,
      (f (y, 0)).1, (y, 0), hy, Prod.ext rfl (hf.2 _)⟩
  rcases hr with ⟨a, b, ha, hb, hc, rfl⟩ | ⟨hv, ht⟩
  · let g : ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun s =>
      (twistedRectangle ((1 - s) * a + s) ((1 - s) * b),
        saddleHeight ((1 - s) * a + s) ((1 - s) * b))
    have hg : ContinuousOn g (Set.Icc 0 1) := by
      refine ContinuousOn.prodMk ?_ ?_
      · refine Continuous.continuousOn ?_
        unfold twistedRectangle
        fun_prop
      · unfold saddleHeight
        refine ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs => ?_
        obtain ⟨hA, hB, hAB⟩ := segment_to_middle ha hb hc hs.1 hs.2
        intro h0
        refine hAB ⟨?_, ?_⟩ <;>
          nlinarith [sq_abs ((1 - s) * a + s), sq_abs ((1 - s) * b),
            abs_nonneg ((1 - s) * a + s), abs_nonneg ((1 - s) * b)]
    refine ⟨g '' Set.Icc 0 1, ?_, isPreconnected_Icc.image g hg, ⟨0, by simp, ?_⟩,
      twistedRectangle 1 0, 1, by simp, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨hA, hB, hAB⟩ := segment_to_middle ha hb hc hs.1 hs.2
      exact Or.inl ⟨_, _, hA, hB, hAB, rfl⟩
    · simp [g]
    · simp [g, saddleHeight]
  · refine ⟨{r.1} ×ˢ Set.Icc (0 : ℝ) 1, fun x hx => Or.inr ⟨?_, hx.2⟩,
      isPreconnected_singleton.prod isPreconnected_Icc, ⟨rfl, ht⟩, r.1, rfl, by simp⟩
    rw [show x.1 = r.1 from hx.1]
    exact hv

/-- The points of the saddle model lie in the closed unit ball at every height. -/
theorem norm_le_one_of_mem_saddlePicture (j : ZMod 3)
    {q : EuclideanSpace ℝ (Fin 3) × ℝ} (hq : q ∈ saddlePicture j) : ‖q.1‖ ≤ 1 := by
  obtain ⟨r, hr, rfl⟩ := hq
  have hnorm : ‖r.1‖ ≤ 1 := by
    have h3 : (√3)⁻¹ ^ 2 * 3 = 1 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rcases hr with ⟨a, b, ha, hb, -, rfl⟩ | ⟨⟨k, hk⟩, -⟩
    · rw [abs_le] at ha hb
      have hv : ‖!₂[a, a * b, b]‖ ^ 2 ≤ 3 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp [Fin.sum_univ_three]
        have ha2 : a ^ 2 ≤ 1 := by nlinarith
        have hb2 : b ^ 2 ≤ 1 := by nlinarith
        have hab : a ^ 2 * b ^ 2 ≤ 1 := mul_le_one₀ ha2 (sq_nonneg b) hb2
        nlinarith
      simp only [twistedRectangle, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith [norm_nonneg (!₂[a, a * b, b]), inv_nonneg.2 (Real.sqrt_nonneg 3)]
    · rw [← hk]
      have hv : ‖(![!₂[1, 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1]] k :
          EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 3 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        fin_cases k <;> simp [Fin.sum_univ_three] <;> norm_num
      simp only [tetraVertex, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith [norm_nonneg ((![!₂[1, 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1]] k :
          EuclideanSpace ℝ (Fin 3))), inv_nonneg.2 (Real.sqrt_nonneg 3)]
  fin_cases j <;> simp [hnorm]

/-- A height preserving homeomorphism that fixes every point outside the open unit ball carries
the points over the closed ball to points over the closed ball. -/
theorem norm_le_one_of_fixed_outside
    (e : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₜ (EuclideanSpace ℝ (Fin 3) × ℝ))
    (he : ∀ q, 1 ≤ ‖q.1‖ → e q = q) {q : EuclideanSpace ℝ (Fin 3) × ℝ} (hq : ‖q.1‖ ≤ 1) :
    ‖(e q).1‖ ≤ 1 := by
  by_contra h
  have h1 : e (e q) = e q := he _ (le_of_not_ge h)
  rw [e.injective h1] at h
  exact h hq

variable {N : ℕ} {n : (Fin N → ZMod 3) → ℕ}
  {K : ∀ v, Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n v)}
  {φ : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {v u : Fin N → ZMod 3} {o : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))}

/-- **No closed component.**  When the surface of a link cobordism is an edge cobordism, every
point of its carrier lies in a connected part of the carrier that contains a vertical
half-line going down from some level or up from some level.  The two links of the cobordism may
be directed in any way. -/
theorem IsEdgeCobordism.exists_isPreconnected {n₀ n₁ : ℕ}
    {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    (T : LinkCobordism L₀ L₁)
    (h : IsEdgeCobordism o K φ v u T.surface) {p : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hp : p ∈ T.carrier) :
    ∃ C ⊆ T.carrier, IsPreconnected C ∧ p ∈ C ∧
      ∃ (y : EuclideanSpace ℝ (Fin 3)) (a : ℝ),
        {y} ×ˢ Set.Iic a ⊆ C ∨ {y} ×ˢ Set.Ici a ⊆ C := by
  obtain ⟨hcube, -, h0, h1, hout, hin, -⟩ := h
  obtain ⟨ε, hε, hbot⟩ := T.bottom'
  have hcarrier : L₀.carrier = (K v).carrier := by
    rw [← h0]
    ext x
    exact ⟨fun hx => ⟨((hbot 0 hε).1 x).2 hx, le_rfl, zero_le_one⟩,
      fun hx => ((hbot 0 hε).1 x).1 hx.1⟩
  rw [hcarrier] at hbot
  obtain ⟨ε', hε', htop⟩ := T.top'
  have hdown : ∀ y, (y, (0 : ℝ)) ∈ T.surface → {y} ×ˢ Set.Iic (0 : ℝ) ⊆ T.carrier := by
    rintro y hy ⟨x, t⟩ ⟨rfl : x = y, ht : t ≤ 0⟩
    refine ((hbot t (by linarith)).1 x).2 ?_
    rw [← h0]
    exact hy
  rcases le_or_gt p.2 0 with hneg | hpos
  · refine ⟨{p.1} ×ˢ Set.Iic p.2, ?_, isPreconnected_singleton.prod isPreconnected_Iic,
      ⟨rfl, Set.self_mem_Iic⟩, p.1, p.2, Or.inl le_rfl⟩
    rintro ⟨x, t⟩ ⟨rfl : x = p.1, ht : t ≤ p.2⟩
    exact ((hbot t (by linarith)).1 _).2 (((hbot p.2 (by linarith)).1 _).1 hp)
  rcases le_or_gt 1 p.2 with hhigh | hlow
  · refine ⟨{p.1} ×ˢ Set.Ici p.2, ?_, isPreconnected_singleton.prod isPreconnected_Ici,
      ⟨rfl, Set.self_mem_Ici⟩, p.1, p.2, Or.inr le_rfl⟩
    rintro ⟨x, t⟩ ⟨rfl : x = p.1, ht : p.2 ≤ t⟩
    exact ((htop t (by linarith)).1 _).2 (((htop p.2 (by linarith)).1 _).1 hp)
  have hps : p ∈ T.surface := ⟨hp, hpos.le, hlow.le⟩
  by_cases hb : p.1 ∈ ⋃ i ∈ {i | v i = u i + 1}, φ i '' Metric.closedBall 0 1
  · simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hb
    obtain ⟨i, hi, hb⟩ := hb
    obtain ⟨e, he2, he1, heq⟩ := hin i hi
    have hmem : p ∈ T.surface ∩ (φ i '' Metric.closedBall 0 1) ×ˢ Set.univ := ⟨hps, hb, trivial⟩
    rw [heq] at hmem
    obtain ⟨_, ⟨q, hq, rfl⟩, rfl⟩ := hmem
    obtain ⟨C, hC, hCc, hqC, y, hy⟩ := exists_isPreconnected_saddlePicture _ hq
    let g : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ :=
      fun x => Prod.map (φ i) id (e x)
    have hg : Continuous g := ((hcube.1 i).1.continuous.prodMap continuous_id).comp e.continuous
    have hsub : g '' C ⊆ T.surface := by
      rintro _ ⟨x, hx, rfl⟩
      have h2 : g x ∈ T.surface ∩ (φ i '' Metric.closedBall 0 1) ×ˢ Set.univ := by
        rw [heq]
        exact ⟨e x, ⟨x, hC hx, rfl⟩, rfl⟩
      exact h2.1
    have hy0 : g (y, 0) = (φ i (e (y, 0)).1, 0) :=
      Prod.ext rfl (he2 (y, 0))
    have hys : (φ i (e (y, 0)).1, (0 : ℝ)) ∈ T.surface := hy0 ▸ hsub ⟨_, hy, rfl⟩
    refine ⟨g '' C ∪ {φ i (e (y, 0)).1} ×ˢ Set.Iic 0,
      Set.union_subset (hsub.trans Set.inter_subset_left) (hdown _ hys),
      (hCc.image g hg.continuousOn).union (φ i (e (y, 0)).1, 0) ⟨_, hy, hy0⟩
        ⟨rfl, show (0 : ℝ) ≤ 0 from le_rfl⟩ (isPreconnected_singleton.prod isPreconnected_Iic),
      Or.inl ⟨q, hqC, rfl⟩, _, 0, Or.inl Set.subset_union_right⟩
  · have hmem : p ∈ T.surface \
        (⋃ i ∈ {i | v i = u i + 1}, φ i '' Metric.closedBall 0 1) ×ˢ Set.univ :=
      ⟨hps, fun hm => hb hm.1⟩
    rw [hout] at hmem
    refine ⟨{p.1} ×ˢ Set.Iic p.2, ?_, isPreconnected_singleton.prod isPreconnected_Iic,
      ⟨rfl, Set.self_mem_Iic⟩, p.1, p.2, Or.inl le_rfl⟩
    rintro ⟨x, t⟩ ⟨rfl : x = p.1, ht : t ≤ p.2⟩
    rcases le_or_gt t 0 with htn | htp
    · exact ((hbot t (by linarith)).1 _).2 hmem.1.1
    · have h2 : (p.1, t) ∈ ((K v).carrier \ ⋃ i ∈ {i | v i = u i + 1},
          φ i '' Metric.closedBall 0 1) ×ˢ Set.Icc (0 : ℝ) 1 :=
        ⟨hmem.1, htp.le, by linarith⟩
      rw [← hout] at h2
      exact h2.1.1

end Knot
