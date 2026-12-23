/-
A low flat arch in a collar between two neighbouring strands of a cable.
-/
import Canon.Lemmas.FurtherNotions.JointFaithful.PushedTurnback
import Canon.Lemmas.FurtherNotions.PointAction.IntervalCharts
import Canon.Lemmas.WRT.CollarArch

/-!
# Low arches

Two neighbouring strands of the cable of a banded point are joined by a flat band in the collar over
the interval of the point, as low as one likes.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.lowArch W P i k δ`: the band, from the strand `k` of the banded point
  `i` to the next, at heights at most `δ`.
-/

open scoped Manifold ContDiff
open BordismB Function Manifold Set Skein TangleB.Curve WRT WRT.CollarArch FurtherNotions.JointFaithful

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- The interval of a cable of two strands, laid on the interval of a cable of `c` strands so that
the two strands are the number `k` and the next. -/
def pairPlace (c k : ℕ) (t : ℝ) : ℝ := -1 + (2 * k + 2) / c + 2 / c * t

/-- The two strands are neighbouring strands of the cable. -/
theorem pairPlace_cableStrand {c : ℕ} {k k' : Fin c} (hk : (k : ℕ) + 1 = k') (t : ℝ) :
    pairPlace c k (cableStrand 2 0 t) = cableStrand c k t ∧
      pairPlace c k (cableStrand 2 1 t) = cableStrand c k' t := by
  have hc : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.pos.ne'
  have hk' : (k' : ℝ) = k + 1 := by exact_mod_cast hk.symm
  rw [(cableStrand_two t).1, (cableStrand_two t).2]
  constructor
  · simp only [pairPlace, cableStrand, cableCentre]
    field_simp
    ring
  · simp only [pairPlace, cableStrand, cableCentre, hk']
    field_simp
    ring

variable {S : ExtendedSurface} {M : ClosedOrientedManifold 2} (W : BordismB M S.surface)
  (P : BandedPoints S) (i : Fin P.count)

/-- **The low arch** from the strand `k` of the banded point `i` to the next strand, in the collar
of `W` at heights at most `δ`. -/
def lowArch (k : ℕ) (δ : ℝ) (q : ℝ × ℝ) : W.carrier :=
  W.outCollar (halfLineMk (δ * height q), P.interval i (pairPlace (P.colour i) k (position q)))

variable {P i} {k k' : Fin (P.colour i)} {δ : ℝ}

/-- The arch stays over the two strands and what is between them. -/
theorem pairPlace_mem (hk : (k : ℕ) + 1 = k') {q : ℝ × ℝ} (hq : q ∈ domain) :
    pairPlace (P.colour i) k (position q) ∈ Icc (cableStrand _ k (-1)) (cableStrand _ k' 1) := by
  have hc : (0 : ℝ) < P.colour i := by exact_mod_cast k.pos
  rw [← (pairPlace_cableStrand hk _).1, ← (pairPlace_cableStrand hk _).2, (cableStrand_two _).1,
    (cableStrand_two _).2]
  have h := position_mem hq
  have h2 : 0 < 2 / (P.colour i : ℝ) := by positivity
  constructor <;> simp only [pairPlace] <;> nlinarith [h.1, h.2]

/-- The ends of the arch are the two strands. -/
theorem lowArch_ends (hk : (k : ℕ) + 1 = k') (t : ℝ) :
    lowArch W P i k δ (0, t) = W.outCollar (halfLineMk 0, P.interval i (cableStrand _ k (-t))) ∧
      lowArch W P i k δ (1, t) =
        W.outCollar (halfLineMk 0, P.interval i (cableStrand _ k' t)) := by
  have h0 : height (0, t) = 0 ∧ position (0, t) = cableStrand 2 0 (-t) := by
    rw [(cableStrand_two _).1]
    simp only [height, position, smoothHump_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num),
      smoothStep_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num)]
    constructor <;> ring
  have h1 : height (1, t) = 0 ∧ position (1, t) = cableStrand 2 1 t := by
    rw [(cableStrand_two _).2]
    simp only [height, position, smoothHump_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num),
      smoothStep_of_ge (show (2 : ℝ) / 3 ≤ 1 by norm_num)]
    constructor <;> ring
  rw [lowArch, lowArch, h0.1, h0.2, h1.1, h1.2, (pairPlace_cableStrand hk _).1,
    (pairPlace_cableStrand hk _).2, mul_zero]
  exact ⟨rfl, rfl⟩

/-- The arch is embedded. -/
theorem injOn_lowArch (hk : (k : ℕ) + 1 = k') (hδ : 0 < δ) : InjOn (lowArch W P i k δ) domain := by
  intro q hq q' hq' h
  have hc : (0 : ℝ) < P.colour i := by exact_mod_cast k.pos
  obtain ⟨h1, h2⟩ := Prod.mk.inj (W.injective_outCollar h)
  have hm : ∀ {q}, q ∈ domain → pairPlace (P.colour i) k (position q) ∈ Icc (-1 : ℝ) 1 :=
    fun hq => ⟨(cableStrand_mem_Icc _ (by simp)).1.trans (pairPlace_mem hk hq).1,
      (pairPlace_mem hk hq).2.trans (cableStrand_mem_Icc _ (by simp)).2⟩
  have h3 := (P.interval_injective i i _ (hm hq) _ (hm hq') h2).2
  have h4 := congrArg halfLineCoord h1
  rw [halfLineCoord_mk_of_nonneg (mul_nonneg hδ.le (height_mem hq).1),
    halfLineCoord_mk_of_nonneg (mul_nonneg hδ.le (height_mem hq').1)] at h4
  refine height_position_injective hq hq' (mul_left_cancel₀ hδ.ne' h4)
    (mul_left_cancel₀ (by positivity : 2 / (P.colour i : ℝ) ≠ 0) ?_)
  simpa [pairPlace] using h3

/-- The arch is smooth and immersed. -/
theorem contMDiffOn_lowArch (hk : (k : ℕ) + 1 = k') (hδ : 0 < δ) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (lowArch W P i k δ) domain ∧
      ∀ q ∈ domain, Function.Injective
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (lowArch W P i k δ) domain q) := by
  obtain ⟨E, hE, -, -, -, hEt⟩ := FurtherNotions.PointAction.exists_intervalCharts P
  have hΨ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
      (W.outCollar ∘ Prod.map id (E i)) := fun x =>
    (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph).prodMap (hE i) x).comp
      _ _ (W.isLocalDiffeomorph_outCollar _)
  set f : ℝ × ℝ → EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 2) := fun q =>
    (halfLineMk (δ * height q), !₂[pairPlace (P.colour i) k (position q), 0]) with hf
  have heq : EqOn (lowArch W P i k δ) ((W.outCollar ∘ Prod.map id (E i)) ∘ f) domain := by
    intro q hq
    have hm : pairPlace (P.colour i) k (position q) ∈ Icc (-1 : ℝ) 1 :=
      ⟨(cableStrand_mem_Icc _ (by simp)).1.trans (pairPlace_mem hk hq).1,
        (pairPlace_mem hk hq).2.trans (cableStrand_mem_Icc _ (by simp)).2⟩
    simp [lowArch, hf, hEt i _ hm]
  have hp : ContDiff ℝ ∞ fun q => pairPlace (P.colour i) k (position q) := by
    have := contDiff_position
    unfold pairPlace
    fun_prop
  have hfs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 1).prod (𝓡 2)) ∞ f domain := by
    refine (contMDiffOn_iff_halfLineCoord_comp.2 ((contDiff_const.mul
      contDiff_height).contMDiff.contMDiffOn.congr fun x hx => halfLineCoord_mk_of_nonneg
        (mul_nonneg hδ.le (height_mem hx).1))).prodMk (ContDiff.contMDiff ?_).contMDiffOn
    refine contDiff_euclidean.2 fun l => ?_
    fin_cases l
    exacts [hp, contDiff_const]
  refine ⟨(hΨ.contMDiff.comp_contMDiffOn hfs).congr heq, fun q hq => ?_⟩
  have hu : UniqueDiffWithinAt ℝ domain q :=
    (uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num)) q hq
  have hfd := (hfs q hq).mdifferentiableWithinAt (by simp)
  rw [mfderivWithin_congr heq (heq hq), mfderiv_comp_mfderivWithin q
    ((hΨ _).mdifferentiableAt (by simp)) hfd hu.uniqueMDiffWithinAt]
  refine ((hΨ (f q)).mfderivToContinuousLinearEquiv (by simp)).injective.comp ?_
  -- the arch seen in the half-plane
  have hL : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
      (fun x : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 2) => (halfLineCoord x.1, x.2 0))
      (f q) := by
    have h1 : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ fun x : EuclideanSpace ℝ (Fin 2) => x 0 :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.contMDiff
    have h2 := ((contMDiff_halfLineCoord (n := ∞)).comp
      (contMDiff_fst (I := 𝓡∂ 1) (J := 𝓡 2) (M := EuclideanHalfSpace 1)
        (N := EuclideanSpace ℝ (Fin 2)))).prodMk_space (h1.comp contMDiff_snd)
    exact (h2 _).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp_mfderivWithin q hL hfd hu.uniqueMDiffWithinAt
  have h2 : HasFDerivWithinAt (fun q => (δ * height q, pairPlace (P.colour i) k (position q)))
      ((δ • fderiv ℝ height q).prod ((2 / (P.colour i : ℝ)) • fderiv ℝ position q)) domain q :=
    (((contDiff_height.differentiable (by simp) q).hasFDerivAt.const_mul δ).prodMk
      (((contDiff_position.differentiable (by simp) q).hasFDerivAt.const_mul _).const_add
        _)).hasFDerivWithinAt
  have h3 : EqOn ((fun x : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 2) =>
      (halfLineCoord x.1, x.2 0)) ∘ f)
      (fun q => (δ * height q, pairPlace (P.colour i) k (position q))) domain := fun x hx =>
    Prod.ext (halfLineCoord_mk_of_nonneg (mul_nonneg hδ.le (height_mem hx).1)) rfl
  rw [mfderivWithin_congr h3 (h3 hq), mfderivWithin_eq_fderivWithin, h2.fderivWithin hu] at h1
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h4 := (DFunLike.congr_fun h1 v).trans
    ((congrArg _ hv).trans (ContinuousLinearMap.map_zero _))
  have h5 : δ * fderiv ℝ height q v = 0 ∧ 2 / (P.colour i : ℝ) * fderiv ℝ position q v = 0 :=
    Prod.mk.inj h4
  exact eq_zero_of_fderiv_eq_zero hq ((mul_eq_zero.1 h5.1).resolve_left hδ.ne')
    ((mul_eq_zero.1 h5.2).resolve_left (div_ne_zero two_ne_zero (Nat.cast_ne_zero.2 k.pos.ne')))

/-- The arch meets the boundary in its ends. -/
theorem lowArch_mem_boundary_iff (hδ : 0 < δ) {q : ℝ × ℝ} (hq : q ∈ domain) :
    lowArch W P i k δ q ∈ (𝓡∂ (2 + 1)).boundary W.carrier ↔ q.1 = 0 ∨ q.1 = 1 := by
  have h0 : halfLineCoord (halfLineMk (δ * height q)) = δ * height q :=
    halfLineCoord_mk_of_nonneg (mul_nonneg hδ.le (height_mem hq).1)
  rw [← height_eq_zero_iff hq, W.boundary_eq]
  constructor
  · rintro (⟨p, -, hp⟩ | ⟨p, hp0, hp⟩)
    · exact (disjoint_left.1 W.disjoint_range ⟨p, hp⟩ ⟨_, rfl⟩).elim
    · rw [W.injective_outCollar hp] at hp0
      exact (mul_eq_zero.1 (h0.symm.trans hp0)).resolve_left hδ.ne'
  · intro h
    exact Or.inr ⟨_, h0.trans (by rw [h, mul_zero]), rfl⟩

/-- Near the boundary the arch is the product of the two strands with the normal coordinate. -/
theorem outCollar_mem_lowArch_iff (hk : (k : ℕ) + 1 = k') (hδ : 0 < δ)
    {q : EuclideanHalfSpace 1 × S.surface.carrier} (hq : halfLineCoord q.1 < δ / 12) :
    W.outCollar q ∈ lowArch W P i k δ '' domain ↔
      ∃ t ∈ Icc (-1 : ℝ) 1, P.interval i (cableStrand _ k t) = q.2 ∨
        P.interval i (cableStrand _ k' t) = q.2 := by
  have hq' : halfLineCoord (halfLineMk (halfLineCoord q.1 / δ)) < 1 / 12 := by
    rw [halfLineCoord_mk_of_nonneg (div_nonneg (halfLineCoord_nonneg _) hδ.le), div_lt_iff₀ hδ]
    linarith
  have h1 := outCollar_mem_arch_iff W (fun t => P.interval i (pairPlace (P.colour i) k t))
    (q := (halfLineMk (halfLineCoord q.1 / δ), q.2)) hq'
  trans W.outCollar (halfLineMk (halfLineCoord q.1 / δ), q.2) ∈
    arch W fun t => P.interval i (pairPlace (P.colour i) k t)
  · refine exists_congr fun x => and_congr_right fun hx => ?_
    rw [lowArch, CollarArch.band, W.injective_outCollar.eq_iff, W.injective_outCollar.eq_iff,
      Prod.ext_iff, Prod.ext_iff]
    refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · show halfLineMk _ = halfLineMk _
      rw [← h, halfLineCoord_mk_of_nonneg (mul_nonneg hδ.le (height_mem hx).1),
        mul_div_cancel_left₀ _ hδ.ne']
    · have h2 := congrArg halfLineCoord h
      rw [halfLineCoord_mk_of_nonneg (height_mem hx).1,
        halfLineCoord_mk_of_nonneg (div_nonneg (halfLineCoord_nonneg _) hδ.le)] at h2
      show halfLineMk _ = q.1
      rw [h2, mul_div_cancel₀ _ hδ.ne', halfLineMk_coord]
  · rw [h1, Fin.exists_fin_two, ← exists_or]
    simp only [← and_or_left, (pairPlace_cableStrand hk _).1, (pairPlace_cableStrand hk _).2]

end FurtherTheorems.GraphLikeBasis
