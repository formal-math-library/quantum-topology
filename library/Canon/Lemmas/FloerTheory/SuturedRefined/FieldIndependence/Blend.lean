/-
A gradient-like field changed into a second one near the annuli, away from the discs of its zeros.
-/
import Canon.Lemmas.Manifold.ShearGeneric
import Canon.Lemmas.Sutured.DiagramOfField.Circles
import Canon.Lemmas.Sutured.DiagramOfField.Frames
import Canon.Lemmas.Sutured.DiagramOfField.Push
import Canon.Lemmas.Sutured.DiagramOfField.SuturedFlow
import Canon.Lemmas.Sutured.Moves.IsotopedDiagram
import Canon.Lemmas.Sutured.Spinc.BallForm
import Canon.Lemmas.Sutured.Spinc.Equivalence
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# Two fields made equal near the annuli

Let two gradient-like fields of a sutured manifold without tori have heights whose levels between
`c` and `-c` match.  Near the part of the annuli between these levels both raise the height of
the second, so the second field can be changed to the first there.  The points whose orbit stays
above `c` until the middle, or below `-c` from the middle on, form a closed set in the interior;
outside it nothing that makes the circles or runs between zeros is changed.

## Main results

* `Sutured.IsHeightFlow.mem_interior_of_forall_le`: such a point is interior.
* `Sutured.IsHeightFlow.ascendingTrace_congr`: circles of a field changed away from these points.
* `Sutured.IsGradientLike.exists_blend`: the changed field.
* `Sutured.IsPositiveFrame.replace_first`: positive normals of one surface.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- Determinants with two vectors in the kernel of a linear form are proportional to the values
of the form on the third. -/
theorem spaceDet_mul_comm_of_apply_eq_zero (φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    {w u x y : EuclideanSpace ℝ (Fin 3)} (hx : φ x = 0) (hy : φ y = 0) :
    φ w * spaceDet ![u, x, y] = φ u * spaceDet ![w, x, y] := by
  have hφ : ∀ z : EuclideanSpace ℝ (Fin 3), φ z = z 0 * φ (EuclideanSpace.single 0 1) +
      z 1 * φ (EuclideanSpace.single 1 1) + z 2 * φ (EuclideanSpace.single 2 1) := fun z => by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr z]
    simp [Fin.sum_univ_three, EuclideanSpace.basisFun_apply]
  rw [hφ] at hx hy
  rw [hφ w, hφ u]
  simp [spaceDet, Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply]
  linear_combination
    (u 0 * w 1 * y 2 - u 0 * y 1 * w 2 - w 0 * u 1 * y 2 + w 0 * y 1 * u 2 + y 0 * u 1 * w 2
      - y 0 * w 1 * u 2) * hx -
    (u 0 * w 1 * x 2 - u 0 * x 1 * w 2 - w 0 * u 1 * x 2 + w 0 * x 1 * u 2 + x 0 * u 1 * w 2
      - x 0 * w 1 * u 2) * hy

/-- A linear form that kills the last two vectors of a positive frame and is positive on the first
makes every vector on which it is positive a positive normal of them. -/
theorem IsPositiveFrame.replace_first {o : Manifold.Orientation (𝓡∂ 3) M} {p : M}
    {w u x y : TangentSpace (𝓡∂ 3) p} (h : IsPositiveFrame o p ![w, x, y])
    (φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (hx : φ x = 0) (hy : φ y = 0) (hw : 0 < φ w)
    (hu : 0 < φ u) : IsPositiveFrame o p ![u, x, y] := by
  rw [isPositiveFrame_iff_det] at h ⊢
  have key : φ w * frameDet ![u, x, y] = φ u * frameDet ![w, x, y] :=
    spaceDet_mul_comm_of_apply_eq_zero φ hx hy
  have h1 : 0 < φ w * (o.sign spaceBasis.orientation p * frameDet ![u, x, y]) := by
    rw [mul_left_comm, key, mul_left_comm]
    exact mul_pos hu h
  exact pos_of_mul_pos_right h1 hw.le

namespace IsHeightFlow

variable [T2Space M] [CompactSpace M] {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ}
  {Θ : ℝ → M → M}

/-- A point between the extreme levels whose orbit stays above a level higher than the bottom is
interior, if the zeros between the extreme levels are interior and finitely many. -/
theorem mem_interior_of_forall_le (h : IsHeightFlow v g Θ)
    (hfin : {p | v p = 0 ∧ |g p| < 1}.Finite)
    (hint : ∀ p, v p = 0 → |g p| < 1 → p ∈ (𝓡∂ 3).interior M) {c : ℝ} (hc : -1 < c) {y : M}
    (hy : |g y| < 1) (hlow : ∀ t, c ≤ g (Θ t y)) : y ∈ (𝓡∂ 3).interior M := by
  by_cases hv : v y = 0
  · exact hint y hv hy
  obtain ⟨c₀, hc₀, hc₀c⟩ := exists_between hc
  have hcy : c₀ ≤ g y := hc₀c.le.trans (by simpa [h.map_zero] using hlow 0)
  have hsub : ∀ p, g p ∈ Icc c₀ (g y) → |g p| < 1 := fun p hp =>
    abs_lt.2 ⟨hc₀.trans_le hp.1, hp.2.trans_lt (abs_lt.1 hy).2⟩
  rcases h.exists_time_or_tendsto_atBot hv hcy (hfin.subset fun p hp => ⟨hp.1, hsub p hp.2⟩) with
    ⟨t, ht⟩ | ⟨p, hp0, hpg, hp⟩
  · linarith [hlow t]
  · obtain ⟨t, ht⟩ := (hp.eventually ((Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).mem_nhds
      (hint p hp0 (hsub p hpg)))).exists
    exact (h.mem_interior_iff t y).1 ht

omit [CompactSpace M] in
/-- **Circles of a changed field.**  A field that agrees with the given one near the points below
the middle whose orbit stays above `-s` has the same points of level zero descending to a zero
there. -/
theorem ascendingTrace_congr (h : IsHeightFlow v g Θ)
    {w u : ∀ q : M, TangentSpace (𝓡∂ 3) q} {s : ℝ} (hs : 0 ≤ s)
    (hvw : ∀ q, |g q| ≤ s → v q = w q)
    (hw : ∀ (c : ℝ → M) (t : ℝ), IsMIntegralCurveAt c w t →
      0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (c t) (w (c t))))
    (hu : ∀ (c : ℝ → M) (t : ℝ), IsMIntegralCurveAt c u t →
      0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (c t) (u (c t))))
    (hu1 : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent 1
      fun q => (⟨q, u q⟩ : TangentBundle (𝓡∂ 3) M))
    (hupos : ∀ q ∈ (𝓡∂ 3).interior M, g q = 0 →
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g q (u q)))
    {O : Set M} (hO : IsOpen O) (huO : ∀ q ∈ O, u q = w q)
    (hLO : ∀ y, g y ≤ 0 → (∀ t, -s ≤ g (Θ t y)) → y ∈ O)
    {p : M} (hvp : v p = 0) (hp : -s ≤ g p) (hp0 : g p ≤ 0) :
    ascendingTrace u g p = ascendingTrace w g p := by
  have hgc := h.contMDiff_height.continuous
  have hband : ∀ x, -s ≤ g x → g x ≤ 0 → |g x| ≤ s := fun x h1 h2 =>
    abs_le.2 ⟨h1, h2.trans hs⟩
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  rw [h.ascendingTrace_eq hs hvw hw (hband p hp hp0)]
  ext q
  refine and_congr_right fun hq => and_congr_right fun hq0 => ⟨?_, fun ht => ?_⟩
  swap
  · refine ⟨fun t => Θ t q, fun t ht' => ?_, h.map_zero q, ht⟩
    have h1 : ∀ r, -s ≤ g (Θ r q) := fun r =>
      hp.trans ((h.monotone_height q).le_of_tendsto ((hgc.tendsto p).comp ht) r)
    have h2 : g (Θ t q) ≤ 0 := by
      have := h.monotone_height q (show t ≤ 0 from ht')
      simpa [h.map_zero, hq0] using this
    rw [huO _ (hLO _ h2 fun r => by rw [← h.map_add]; exact h1 _), ← hvw _ (hband _ (h1 t) h2)]
    exact (h.isMIntegralCurve q t).hasMFDerivWithinAt
  rintro ⟨c, hc, hc0, hct⟩
  have hgm : MonotoneOn (fun t => g (c t)) (Iic 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0)
      (hgc.comp_continuousOn hc.continuousOn) (f' := fun t =>
        (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (c t) (u (c t)))) ?_ ?_ <;>
      intro t ht <;> rw [interior_Iic] at ht
    · exact (Manifold.hasDerivAt_comp_of_hasMFDerivAt
        ((h.contMDiff_height (c t)).mdifferentiableAt (by simp))
        (hc.isMIntegralCurveAt (Iic_mem_nhds ht)).hasMFDerivAt).hasDerivWithinAt
    · exact hu c t (hc.isMIntegralCurveAt (Iic_mem_nhds ht))
  have hlo : ∀ t ≤ 0, g p ≤ g (c t) := fun t ht =>
    le_of_tendsto ((hgc.tendsto p).comp hct)
      ((eventually_le_atBot t).mono fun r hr => hgm (hr.trans ht) ht hr)
  have hhi : ∀ t ≤ 0, g (c t) ≤ 0 := fun t ht =>
    (hgm ht self_mem_Iic ht).trans_eq (by simp only [hc0, hq0])
  have hpO : p ∈ O := hLO p hp0 fun t => by rw [h.flow_of_eq_zero hvp]; exact hp
  obtain ⟨T₀, hT₀⟩ := eventually_atBot.1 (hct.eventually (hO.mem_nhds hpO))
  obtain ⟨T, hT, hT0⟩ : ∃ T, (∀ t ≤ T, c t ∈ O) ∧ T ≤ 0 :=
    ⟨min T₀ 0, fun t ht => hT₀ t (ht.trans (min_le_left _ _)), min_le_right _ _⟩
  set y := c T
  have hearly : ∀ r ≤ 0, Θ r y = c (T + r) := by
    intro r hr
    have hcv : IsMIntegralCurveOn c v (Icc (T + r) T) := fun t ht => by
      rw [hvw _ (hband _ (hp.trans (hlo t (ht.2.trans hT0))) (hhi t (ht.2.trans hT0))),
        ← huO _ (hT t ht.2)]
      exact (hc t (show t ≤ 0 from ht.2.trans hT0)).mono fun x hx => hx.2.trans hT0
    have h1 := h.eq_flow_of_Icc hcv (right_mem_Icc.2 (show T + r ≤ T by linarith))
    rw [show T - (T + r) = -r by ring] at h1
    show Θ r (c T) = c (T + r)
    rw [h1, h.flow_flow_neg]
  have hytend : Tendsto (fun r => Θ r y) atBot (𝓝 p) :=
    (hct.comp (tendsto_atBot_add_const_left atBot T tendsto_id)).congr'
      ((eventually_le_atBot 0).mono fun r hr => (hearly r hr).symm)
  have hylow : ∀ r, -s ≤ g (Θ r y) := fun r =>
    hp.trans ((h.monotone_height y).le_of_tendsto ((hgc.tendsto p).comp hytend) r)
  -- as long as the orbit stays below the middle it is the curve
  have key : ∀ τ, 0 ≤ τ → τ ≤ -T → g (Θ τ y) ≤ 0 → c (T + τ) = Θ τ y := by
    intro τ hτ hτ' hτg
    have horb : IsMIntegralCurveOn (fun t => Θ (t + -T) y) u (Icc T (T + τ)) := fun t ht => by
      have hle : g (Θ (t + -T) y) ≤ 0 :=
        (h.monotone_height y (show t + -T ≤ τ by linarith [ht.2])).trans hτg
      rw [huO _ (hLO _ hle fun r => by rw [← h.map_add]; exact hylow _),
        ← hvw _ (hband _ (hylow _) hle)]
      exact ((h.isMIntegralCurve y).comp_add (-T) t).hasMFDerivWithinAt
    have hmem : T + τ ∈ Icc T (T + τ) := right_mem_Icc.2 (by linarith)
    have h1 := Manifold.eqOn_Icc_of_isMIntegralCurveOn
      (hc.mono fun t ht => show t ≤ (0 : ℝ) by linarith [ht.2]) horb
      (fun t _ => hu1.contMDiffAt) (by simp [h.map_zero, y]) hmem
    simpa [show T + τ + -T = τ by ring] using h1
  rcases le_or_gt (g (Θ (-T) y)) 0 with hle | hgt
  · have h1 := key (-T) (by linarith) le_rfl hle
    rw [add_neg_cancel, hc0] at h1
    subst h1
    refine (hytend.comp (tendsto_atBot_add_const_right atBot (-T) tendsto_id)).congr fun r => ?_
    simp [h.map_add]
  obtain ⟨τ, hτ, hτ0⟩ := intermediate_value_Icc (show 0 ≤ -T by linarith)
    (hgc.comp (h.continuous_orbit y)).continuousOn
    (show (0 : ℝ) ∈ Icc (g (Θ 0 y)) (g (Θ (-T) y)) from
      ⟨by rw [h.map_zero]; exact hhi T hT0, hgt.le⟩)
  simp only [comp_apply] at hτ0
  have hτlt : τ < -T := lt_of_le_of_ne hτ.2 fun he => by rw [← he, hτ0] at hgt; exact hgt.false
  have hzero : ∀ t ∈ Icc (T + τ) 0, g (c t) = 0 := fun t ht => by
    refine le_antisymm (hhi t ht.2) ?_
    have := hgm (show T + τ ≤ 0 by linarith) ht.2 ht.1
    simp only [key τ hτ.1 hτ.2 hτ0.le, hτ0] at this
    exact this
  -- the curve cannot rest at the middle level
  have hne : ∀ᶠ t in 𝓝[<] (0 : ℝ), c t ∈ (𝓡∂ 3).interior M :=
    ((hc.continuousOn 0 self_mem_Iic).tendsto.mono_left
      (nhdsWithin_mono _ Iio_subset_Iic_self)).eventually
      ((Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).mem_nhds (hc0.symm ▸ hq))
  obtain ⟨t₁, ht₁i, ht₁⟩ :=
    (hne.and (Ioo_mem_nhdsLT (show T + τ < 0 by linarith))).exists
  have hd : HasDerivAt (fun t => g (c t))
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (c t₁) (u (c t₁))) t₁ :=
    Manifold.hasDerivAt_comp_of_hasMFDerivAt
      ((h.contMDiff_height (c t₁)).mdifferentiableAt (by simp))
      (hc.isMIntegralCurveAt (Iic_mem_nhds ht₁.2)).hasMFDerivAt
  have h0 := hd.unique ((hasDerivAt_const t₁ (0 : ℝ)).congr_of_eventuallyEq
    (eventually_of_mem (Ioo_mem_nhds ht₁.1 ht₁.2) fun t ht => hzero t (Ioo_subset_Icc_self ht)))
  exact absurd h0 (hupos _ ht₁i (hzero t₁ (Ioo_subset_Icc_self ht₁))).ne'

end IsHeightFlow

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}
  {d d' : ℕ} {w w' : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f f' : M → ℝ} {a b : Fin d → M}
  {a' b' : Fin d' → M}

/-- **The second field made the first near the annuli.**  If the levels of the two heights
between `c` and `-c` match on the boundary and the zeros of the second field lie between them,
that field can be changed to the first near this part of the boundary, so that it keeps the
height, the zeros, the points of level zero that descend or ascend to a zero, and the
trajectories between the two levels. -/
theorem IsGradientLike.exists_blend (hgl : IsGradientLike γ w f a b)
    (hgl' : IsGradientLike γ w' f' a' b') (hT : γ.tori = ∅) {c : ℝ} (hc1 : -1 < c) (hc : c < 0)
    (hlo : ∀ i, c < f' (a' i)) (hup : ∀ j, f' (b' j) < -c)
    (hband : ∀ q, c ≤ f q → f q ≤ -c → c ≤ f' q ∧ f' q ≤ -c) :
    ∃ u : ∀ q : M, TangentSpace (𝓡∂ 3) q, IsGradientLike γ u f' a' b' ∧
      (∃ W : Set M, IsOpen W ∧ (𝓡∂ 3).boundary M ∩ {q | c ≤ f q ∧ f q ≤ -c} ⊆ W ∧
        ∀ q ∈ W, u q = w q) ∧
      (∀ q, u q = 0 ↔ w' q = 0) ∧
      (∀ i, ascendingTrace u f' (a' i) = ascendingTrace w' f' (a' i)) ∧
      (∀ j, ascendingTrace (fun q => -u q) (fun q => -f' q) (b' j) =
        ascendingTrace (fun q => -w' q) (fun q => -f' q) (b' j)) ∧
      ∀ r : ℝ → M, IsMIntegralCurve r w' → (∀ t, c ≤ f' (r t) ∧ f' (r t) ≤ -c) →
        IsMIntegralCurve r u := by
  obtain ⟨hws, hfs, -, -, -, -, -, -, hbd⟩ := id hgl
  obtain ⟨hw's, hf's, hinj, hzero, hlz, huz, hlev, -, hbd'⟩ := id hgl'
  have hs : 0 ≤ -c := by linarith
  obtain ⟨v, Θ, h, hvw, hv0⟩ :=
    hgl'.exists_heightFlow hT hs (by linarith) fun q => hgl'.abs_lt_one_of_zero
  have hvz : ∀ q, w' q = 0 → v q = 0 := fun q hq => (hv0 q).2 (Or.inr hq)
  have hzv : ∀ p, v p = 0 → |f' p| < 1 → p ∈ range a' ∪ range b' := fun p hp hlt =>
    (hzero p).1 (((hv0 p).1 hp).resolve_left hlt.not_ge)
  have hfin : {p | v p = 0 ∧ |f' p| < 1}.Finite :=
    ((finite_range a').union (finite_range b')).subset fun p hp => hzv p hp.1 hp.2
  have hint : ∀ p, v p = 0 → |f' p| < 1 → p ∈ (𝓡∂ 3).interior M := fun p hp hlt => by
    rcases hzv p hp hlt with ⟨i, rfl⟩ | ⟨j, rfl⟩
    exacts [(hlz i).1.1, (huz j).1.1]
  have hgc := h.contMDiff_height.continuous
  -- what must not be changed
  let L : Set M := {y | f' y ≤ 0 ∧ ∀ t, c ≤ f' (Θ t y)} ∪ {y | 0 ≤ f' y ∧ ∀ t, f' (Θ t y) ≤ -c}
  have hLc : IsClosed L := by
    refine IsClosed.union ((isClosed_le hgc continuous_const).inter ?_)
      ((isClosed_le continuous_const hgc).inter ?_)
    · show IsClosed {y | ∀ t, c ≤ f' (Θ t y)}
      simp only [ofPred_forall]
      exact isClosed_iInter fun t =>
        isClosed_le continuous_const (hgc.comp (h.continuous_time t))
    · show IsClosed {y | ∀ t, f' (Θ t y) ≤ -c}
      simp only [ofPred_forall]
      exact isClosed_iInter fun t =>
        isClosed_le (hgc.comp (h.continuous_time t)) continuous_const
  have hLi : L ⊆ (𝓡∂ 3).interior M := by
    rintro y (⟨hy, hyt⟩ | ⟨hy, hyt⟩)
    · exact h.mem_interior_of_forall_le hfin hint hc1
        (abs_lt.2 ⟨hc1.trans_le (by simpa [h.map_zero] using hyt 0), by linarith⟩) hyt
    · have h1 : f' y ≤ -c := by simpa [h.map_zero] using hyt 0
      refine h.neg.mem_interior_of_forall_le (c := c) ?_ (fun p hp hlt => ?_) hc1 ?_ fun t => ?_
      · exact hfin.subset fun p hp => ⟨neg_eq_zero.1 hp.1, by simpa using hp.2⟩
      · exact hint p (neg_eq_zero.1 hp) (by simpa using hlt)
      · rw [abs_neg, abs_lt]; constructor <;> linarith
      · linarith [hyt (-t)]
  have hzL : ∀ q, w' q = 0 → q ∈ L := fun q hq => by
    rcases (hzero q).1 hq with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl ⟨(hlz i).2.le,
        fun t => by rw [h.flow_of_eq_zero (hvz _ hq)]; exact (hlo i).le⟩
    · exact Or.inr ⟨(huz j).2.le,
        fun t => by rw [h.flow_of_eq_zero (hvz _ hq)]; exact (hup j).le⟩
  -- where both fields raise the height
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hdc : ∀ {z : ∀ q : M, TangentSpace (𝓡∂ 3) q},
      ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ (fun q => (⟨q, z q⟩ : TangentBundle (𝓡∂ 3) M)) →
      Continuous fun q => (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f' q (z q)) := fun hz =>
    (Manifold.continuous_mfderiv_apply_of_contMDiff (hf's.of_le (by simp))).comp hz.continuous
  let P : Set M := {q | 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f' q (w' q))} ∩
    {q | 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f' q (w q))}
  have hP : IsOpen P :=
    (isOpen_lt continuous_const (hdc hw's)).inter (isOpen_lt continuous_const (hdc hws))
  let K : Set M := (𝓡∂ 3).boundary M ∩ {q | c ≤ f q ∧ f q ≤ -c}
  have hK : IsClosed K := by
    refine IsClosed.inter ?_ ((isClosed_le continuous_const hfs.continuous).inter
      (isClosed_le hfs.continuous continuous_const))
    rw [← ModelWithCorners.compl_interior]
    exact (Brouwer.isOpen_manifoldInterior (𝓡∂ 3)).isClosed_compl
  have hKP : K ⊆ P := by
    rintro q ⟨hqb, hq1, hq2⟩
    obtain ⟨h1, h2⟩ := hband q hq1 hq2
    have hlt : |f' q| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    have hwp := hgl'.mfderiv_pos
      (SuturedManifold.IsBoundaryVector.ne_zero hqb (by simp [hT]) (hbd' q)) hlt.ne
    obtain ⟨i, z, t, ht, he⟩ := hgl'.mem_annulus_of_boundary hT hqb hlt.ne
    obtain ⟨r, hr, hrw⟩ := (hbd q).2.2 i z t (Ioo_subset_Icc_self ht) he
    obtain ⟨r', hr', hrw'⟩ := (hbd' q).2.2 i z t (Ioo_subset_Icc_self ht) he
    refine ⟨hwp, ?_⟩
    have he' : w q = (r / r') • w' q := by
      show (show EuclideanSpace ℝ (Fin 3) from w q) =
        (r / r') • (show EuclideanSpace ℝ (Fin 3) from w' q)
      rw [hrw, hrw', smul_smul, div_mul_cancel₀ r hr'.ne']
    show 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f' q (w q))
    rw [he', map_smul]
    exact mul_pos (div_pos hr hr') hwp
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ 3)
    (n := (⊤ : ℕ∞)) (hP.isClosed_compl.union hLc) hK (by
      refine disjoint_left.2 fun q hq hqK => ?_
      rcases hq with hq | hq
      · exact hq (hKP hqK)
      · exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).1 (hLi hq) hqK.1)
  let O : Set M := interior {q | χ q = 0}
  have hO : Pᶜ ∪ L ⊆ O := subset_interior_iff_mem_nhdsSet.2 hχ0
  have hχP : ∀ q, χ q ≠ 0 → q ∈ P := fun q hq =>
    by_contra fun h => hq (interior_subset (s := {q | χ q = 0}) (hO (Or.inl h)))
  let u : ∀ q : M, TangentSpace (𝓡∂ 3) q := fun q => (1 - χ q) • w' q + χ q • w q
  have huO : ∀ q ∈ O, u q = w' q := fun q hq => by
    have : χ q = 0 := interior_subset (s := {q | χ q = 0}) hq
    simp [u, this]
  have hus : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      fun q => (⟨q, u q⟩ : TangentBundle (𝓡∂ 3) M) :=
    ((contMDiff_const.sub χ.contMDiff).smul_section hw's).add_section
      (χ.contMDiff.smul_section hws)
  have hupos : ∀ q, χ q ≠ 0 → 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f' q (u q)) := by
    intro q hq
    obtain ⟨h1, h2⟩ := hχP q hq
    show 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f' q ((1 - χ q) • w' q + χ q • w q))
    rw [map_add, map_smul, map_smul]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (hχI q).2) h1.le)
      (mul_pos ((hχI q).1.lt_of_ne' hq) h2)
  have hu0 : ∀ q, u q = 0 ↔ w' q = 0 := fun q => by
    refine ⟨fun h0 => ?_, fun h0 => by rw [huO q (hO (Or.inr (hzL q h0))), h0]⟩
    by_cases hq : χ q = 0
    · simpa [u, hq] using h0
    · refine absurd ?_ (hupos q hq).ne'
      rw [h0]
      exact (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f' q).map_zero
  have hgu : IsGradientLike γ u f' a' b' := by
    refine ⟨hus, hf's, hinj, fun q => (hu0 q).trans (hzero q), fun i => ⟨?_, (hlz i).2⟩,
      fun j => ⟨?_, (huz j).2⟩, hlev, fun q he hne => ?_, fun q => ?_⟩
    · exact (hlz i).1.congr_on_open isOpen_interior
        (hO (Or.inr (hzL _ ((hzero _).2 (Or.inl ⟨i, rfl⟩))))) huO
    · exact (huz j).1.congr_on_open isOpen_interior
        (hO (Or.inr (hzL _ ((hzero _).2 (Or.inr ⟨j, rfl⟩))))) huO
    · by_cases hq : χ q = 0
      · rw [show u q = w' q by simp [u, hq]]
        exact hgl'.2.2.2.2.2.2.2.1 q he fun h0 => hne ((hu0 q).2 h0)
      · exact hupos q hq
    · exact (hbd' q).segment (hbd q) (hχI q)
  have hmid : ∀ q ∈ (𝓡∂ 3).interior M, f' q = 0 →
      0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f' q (u q)) := fun q hq hq0 => by
    refine hgu.mfderiv_pos (fun h0 => ?_) (by rw [hq0]; norm_num)
    rcases (hzero q).1 ((hu0 q).1 h0) with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact (hlz i).2.ne hq0
    · exact (huz j).2.ne' hq0
  refine ⟨u, hgu, ⟨interior {q | χ q = 1}, isOpen_interior,
      subset_interior_iff_mem_nhdsSet.2 hχ1, fun q hq => ?_⟩, hu0, fun i => ?_, fun j => ?_,
    fun r hr hrb t => ?_⟩
  · have : χ q = 1 := interior_subset (s := {q | χ q = 1}) hq
    simp [u, this]
  · exact h.ascendingTrace_congr hs hvw (fun r t hr => hgl'.mfderiv_nonneg_of_curve hr)
      (fun r t hr => hgu.mfderiv_nonneg_of_curve hr) (hus.of_le (by simp)) hmid isOpen_interior
      huO (fun y hy hyt => hO (Or.inr (Or.inl ⟨hy, fun t => by linarith [hyt t]⟩)))
      (hvz _ ((hzero _).2 (Or.inl ⟨i, rfl⟩))) (by linarith [hlo i]) (hlz i).2.le
  · refine h.neg.ascendingTrace_congr hs (w := fun q => -w' q) (u := fun q => -u q)
      (fun q hq => congrArg Neg.neg (hvw q (by simpa using hq)))
      (fun r t hr => hgl'.mfderiv_nonneg_of_curve_neg hr)
      (fun r t hr => hgu.mfderiv_nonneg_of_curve_neg hr) (hus.neg_section.of_le (by simp))
      (fun q hq hq0 => ?_) isOpen_interior (fun q hq => congrArg Neg.neg (huO q hq))
      (fun y hy hyt => hO (Or.inr (Or.inr ⟨by linarith, fun t => ?_⟩))) ?_ ?_ ?_
    · rw [show mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun q => -f' q) q =
        -mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f' q from mfderiv_neg]
      show (0 : ℝ) < -(mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f' q (-u q))
      rw [map_neg, neg_neg]
      exact hmid q hq (neg_eq_zero.1 hq0)
    · have := hyt (-t)
      simp only [neg_neg] at this
      linarith
    · show -v (b' j) = 0
      rw [hvz _ ((hzero _).2 (Or.inr ⟨j, rfl⟩)), neg_zero]
    · linarith [hup j]
    · linarith [(huz j).2]
  · have hrv : ∀ t, v (r t) = w' (r t) := fun t =>
      hvw _ (abs_le.2 ⟨by linarith [(hrb t).1], (hrb t).2⟩)
    have heq : ∀ x, r x = Θ x (r 0) := fun x => by
      simpa using h.eq_flow (c := r) (a := -(|x| + 1)) (b := |x| + 1)
        (fun y _ => by rw [hrv y]; exact (hr y).hasMFDerivWithinAt) (s := 0) (t := x)
        ⟨by linarith [abs_nonneg x], by linarith [abs_nonneg x]⟩
        ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    have hL : r t ∈ L := by
      have hθ : ∀ x, Θ x (r t) = r (x + t) := fun x => by
        rw [heq t, ← h.map_add, ← heq (x + t)]
      rcases le_total (f' (r t)) 0 with hle | hle
      · exact Or.inl ⟨hle, fun x => by rw [hθ]; exact (hrb _).1⟩
      · exact Or.inr ⟨hle, fun x => by rw [hθ]; exact (hrb _).2⟩
    rw [huO _ (hO (Or.inr hL))]
    exact hr t

end Sutured

end
