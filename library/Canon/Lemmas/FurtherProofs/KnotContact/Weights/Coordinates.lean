/-
Coordinates of boundary points with frames.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.FrameAngles
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.NearestFrame

/-!
# Coordinates of boundary points

A point of the cone over a conormal torus, with a frame that is not opposite to its covector, has
three coordinates: two angles of its unit covector, and the angle of the nearest frame over it.
They are unique up to whole turns.

## Main results

* `KnotContact.LinkCoordinates.HasCoordinates.exists_turns`: two triples of coordinates of one point
  differ by whole turns.
* `KnotContact.LinkCoordinates.exists_hasCoordinates`: boundary points have coordinates.
* `KnotContact.LinkCoordinates.exists_hasCoordinates_near`: near points have near coordinates.
-/

open Set Filter Topology Metric Quaternion
open scoped Quaternion

noncomputable section

namespace KnotContact

/-- The conjugate of a unit quaternion times the quaternion is `1`. -/
private theorem star_mul_sphere (p : sphere (0 : ℍ[ℝ]) 1) :
    star (p : ℍ[ℝ]) * (p : ℍ[ℝ]) = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self]
  simp

/-- The quaternion `i` is a square root of `-1`. -/
private theorem imI_mul_imI : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 1, 0, 0⟩ = -1 := by
  ext <;> simp

/-- The product with the inverse of a turn. -/
theorem star_halfTurn_mul (φ : ℝ) (u : ℍ[ℝ]) :
    (star (halfTurn φ : ℍ[ℝ]) * u).re = Real.cos (φ / 2) * u.re + Real.sin (φ / 2) * u.imI ∧
      (star (halfTurn φ : ℍ[ℝ]) * u).imI =
        Real.cos (φ / 2) * u.imI - Real.sin (φ / 2) * u.re := by
  have key (r : ℍ[ℝ]) (hj : r.imJ = 0) (hk : r.imK = 0) :
      (star r * u).re = r.re * u.re + r.imI * u.imI ∧
        (star r * u).imI = r.re * u.imI - r.imI * u.re := by
    constructor <;> simp [hj, hk]
    ring
  exact key _ rfl rfl

/-- Two frames are nowhere near each other if their first vectors are opposite. -/
theorem norm_adPair_add (T g : sphere (0 : ℍ[ℝ]) 1) :
    ‖(adPair g).1 + (adPair T).1‖ ^ 2 =
      4 * ((star (T : ℍ[ℝ]) * g).re ^ 2 + (star (T : ℍ[ℝ]) * g).imI ^ 2) := by
  have key (i : ℍ[ℝ]) (h₀ : i.re = 0) (h₁ : i.imI = 1) (h₂ : i.imJ = 0) (h₃ : i.imK = 0) :
      ‖(g : ℍ[ℝ]) * i * star (g : ℍ[ℝ]) + T * i * star (T : ℍ[ℝ])‖ ^ 2 =
        4 * ((star (T : ℍ[ℝ]) * g).re ^ 2 + (star (T : ℍ[ℝ]) * g).imI ^ 2) := by
    calc _ = ‖star (T : ℍ[ℝ]) * (g * i * star (g : ℍ[ℝ]) + T * i * star (T : ℍ[ℝ])) * g‖ ^ 2 := by
          rw [norm_mul, norm_mul, norm_star, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, one_mul,
            mul_one]
      _ = ‖star (T : ℍ[ℝ]) * g * i * (star (g : ℍ[ℝ]) * g) +
          star (T : ℍ[ℝ]) * T * i * (star (T : ℍ[ℝ]) * g)‖ ^ 2 := by
        congr 2
        noncomm_ring
      _ = _ := by
        rw [star_mul_sphere, star_mul_sphere, mul_one, one_mul, sq,
          ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
        simp [h₀, h₁, h₂, h₃]
        ring
  exact key _ rfl rfl rfl rfl

/-- The frame `T`, turned by the angle `t`, is the nearest one to `g` over its covector. -/
theorem isNearest_iff {T g q : sphere (0 : ℍ[ℝ]) 1} {t : ℝ} (hq : q = T * halfTurn (2 * t)) :
    0 < (star (q : ℍ[ℝ]) * g).re ∧ (star (q : ℍ[ℝ]) * g).imI = 0 ↔
      ∃ r > 0, (star (T : ℍ[ℝ]) * g).re = r * Real.cos t ∧
        (star (T : ℍ[ℝ]) * g).imI = r * Real.sin t := by
  have e : star (q : ℍ[ℝ]) * g = star (halfTurn (2 * t) : ℍ[ℝ]) * (star (T : ℍ[ℝ]) * g) := by
    rw [← mul_assoc, ← star_mul, hq]
    rfl
  obtain ⟨h₁, h₂⟩ := star_halfTurn_mul (2 * t) (star (T : ℍ[ℝ]) * g)
  rw [mul_div_cancel_left₀ t two_ne_zero] at h₁ h₂
  rw [e, h₁, h₂]
  generalize star (T : ℍ[ℝ]) * (g : ℍ[ℝ]) = u
  have h := Real.sin_sq_add_cos_sq t
  constructor
  · rintro ⟨hr, hi⟩
    exact ⟨_, hr, by linear_combination (-u.re) * h - Real.sin t * hi,
      by linear_combination (-u.imI) * h + Real.cos t * hi⟩
  · rintro ⟨r, hr, h₃, h₄⟩
    rw [h₃, h₄]
    exact ⟨by convert hr using 1; linear_combination r * h, by ring⟩

/-- Imaginary quaternions are as far from each other as their vectors. -/
theorem isometry_imQuat : Isometry imQuat := by
  have key (a b : ℍ[ℝ]) (ha : a.re = 0) (hb : b.re = 0) :
      ‖a - b‖ ^ 2 = (a.imI - b.imI) ^ 2 + (a.imJ - b.imJ) ^ 2 + (a.imK - b.imK) ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [ha, hb]
  refine Isometry.of_dist_eq fun v w ↦ ?_
  rw [EuclideanSpace.dist_eq, dist_eq_norm, Fin.sum_univ_three, ← Real.sqrt_sq (norm_nonneg _),
    key _ _ rfl rfl]
  simp [imQuat, Real.dist_eq]

/-- The first vectors of frames are at most twice as far from each other as the frames. -/
theorem dist_adPair_le (g g' : sphere (0 : ℍ[ℝ]) 1) :
    dist (adPair g).1 (adPair g').1 ≤ 2 * dist g g' := by
  have key (i : ℍ[ℝ]) (hi : i * i = -1) :
      ‖(g : ℍ[ℝ]) * i * star (g : ℍ[ℝ]) - g' * i * star (g' : ℍ[ℝ])‖ ≤ 2 * dist g g' := by
    have h : ‖i‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg i) two_ne_zero).1 (by
      rw [← norm_pow, sq, hi, norm_neg, norm_one])
    calc _ = ‖((g : ℍ[ℝ]) - g') * i * star (g : ℍ[ℝ]) + g' * i * star ((g : ℍ[ℝ]) - g')‖ := by
          rw [star_sub]
          noncomm_ring
      _ ≤ _ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_star, norm_star, norm_eq_of_mem_sphere,
          norm_eq_of_mem_sphere, h, Subtype.dist_eq, dist_eq_norm]
        ring
  rw [dist_eq_norm]
  exact key _ imI_mul_imI

namespace LinkCoordinates

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p}
  {x : Phase} {g : sphere (0 : ℍ[ℝ]) 1} {v v' : Fin 3 → ℝ}

/-- The frame with given coordinates in terms of one that has their periods. -/
theorem frameAt_eq (v : Fin 3 → ℝ) :
    S.frameAt v = S.frame (v 0, v 1) * halfTurn (v 0 + v 1) * halfTurn (2 * v 2) := by
  rw [mul_assoc, ← halfTurn_add]
  rfl

/-- The frames have the period `2π` in each coordinate. -/
theorem frameAt_add_turns (v : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    S.frameAt (v + turns n) = S.frameAt v := by
  rw [frameAt_eq, frameAt_eq, S.isTorusFrame.mul_halfTurn_eq (s := v 0) (θ := v 1) (m := n 0)
    (n := n 1) (by simp [turns]; ring) (by simp [turns]; ring)]
  congr 1
  exact (halfTurn_eq_iff.2 ⟨n 2, by simp [turns]; ring⟩).symm

/-- Among the frames over one covector only one is nearest to a given frame. -/
theorem exists_turns_of_torusPoint_eq
    (hv : torusPoint K S.normal (v' 0) (v' 1) = torusPoint K S.normal (v 0) (v 1))
    (h : 0 < (star (S.frameAt v : ℍ[ℝ]) * g).re ∧ (star (S.frameAt v : ℍ[ℝ]) * g).imI = 0)
    (h' : 0 < (star (S.frameAt v' : ℍ[ℝ]) * g).re ∧ (star (S.frameAt v' : ℍ[ℝ]) * g).imI = 0) :
    ∃ n, v' = v + turns n := by
  obtain ⟨m, n, hm, hn⟩ := exists_int_of_torusPoint_eq S.isSeifertNormal hv
  obtain ⟨r, hr, h₁, h₂⟩ := (isNearest_iff (frameAt_eq v)).1 h
  obtain ⟨r', hr', h₁', h₂'⟩ := (isNearest_iff (frameAt_eq v')).1 h'
  rw [S.isTorusFrame.mul_halfTurn_eq hm hn] at h₁' h₂'
  rw [h₁] at h₁'
  rw [h₂] at h₂'
  obtain rfl : r = r' := by
    refine (pow_left_inj₀ hr.le hr'.le two_ne_zero).1 ?_
    linear_combination (r * Real.cos (v 2) + r' * Real.cos (v' 2)) * h₁' +
      (r * Real.sin (v 2) + r' * Real.sin (v' 2)) * h₂' -
      r ^ 2 * Real.sin_sq_add_cos_sq (v 2) + r' ^ 2 * Real.sin_sq_add_cos_sq (v' 2)
  obtain ⟨l, hl⟩ := exists_int_of_cos_sin (mul_left_cancel₀ hr.ne' h₁').symm
    (mul_left_cancel₀ hr.ne' h₂').symm
  refine ⟨![m, n, l], ?_⟩
  ext j
  fin_cases j <;> simp [turns] <;> linarith

/-- On the fibre all coordinates are zero. -/
theorem HasCoordinates.eq_zero (h : S.HasCoordinates x g v) (hx : x.1 = p) : v = 0 := by
  obtain ⟨-, h⟩ | ⟨h, -⟩ := h
  exacts [h, absurd ((Prod.mk.inj h).1.trans hx) (S.ne _)]

/-- Two triples of coordinates of one point differ by whole turns. -/
theorem HasCoordinates.exists_turns (h : S.HasCoordinates x g v) (h' : S.HasCoordinates x g v') :
    ∃ n, v' = v + turns n := by
  obtain ⟨hx, rfl⟩ | ⟨hx, h⟩ := h
  · obtain ⟨-, rfl⟩ | ⟨hx', -⟩ := h'
    · exact ⟨0, by ext; simp [turns]⟩
    · exact absurd ((Prod.mk.inj hx').1.trans hx) (S.ne _)
  · obtain ⟨hx', -⟩ | ⟨hx', h'⟩ := h'
    · exact absurd ((Prod.mk.inj hx).1.trans hx') (S.ne _)
    · exact exists_turns_of_torusPoint_eq (hx'.trans hx.symm) h h'

/-- Near a triple there is at most one triple of coordinates of a point. -/
theorem HasCoordinates.eq_of_dist_le (h : S.HasCoordinates x g v) (h' : S.HasCoordinates x g v')
    (hv : dist v v' ≤ 6) : v = v' := by
  obtain ⟨n, rfl⟩ := h.exists_turns h'
  have hn : n = 0 := funext fun j => by
    have h₁ := (dist_le_pi_dist v (v + turns n) j).trans hv
    rw [Real.dist_eq, Pi.add_apply, sub_add_cancel_left, abs_neg, turns, abs_mul,
      abs_of_pos Real.two_pi_pos] at h₁
    by_contra hj
    have h₂ : (1 : ℝ) ≤ |(n j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    nlinarith [Real.pi_gt_three]
  subst hn
  ext
  simp [turns]

/-- On the torus all turns of coordinates are coordinates. -/
theorem HasCoordinates.add_turns (h : S.HasCoordinates x g v) (hx : x.1 ≠ p) (n : Fin 3 → ℤ) :
    S.HasCoordinates x g (v + turns n) := by
  obtain ⟨hx', -⟩ | ⟨hx', h⟩ := h
  · exact absurd hx' hx
  · refine Or.inr ⟨Eq.trans ?_ hx', by rwa [frameAt_add_turns]⟩
    exact (S.isSeifertNormal.torusPoint_eq_iff.2 ⟨n 0, n 1, by simp [turns]; ring,
      by simp [turns]; ring⟩).symm

/-- Boundary points have coordinates. -/
theorem exists_hasCoordinates (hx : x ∈ conormalCone K ∪ fibreCone p)
    (hg : (adPair g).1 ≠ -imQuat (direction x)) : ∃ v, S.HasCoordinates x g v := by
  obtain ⟨h₀, s, hs, ho⟩ | ⟨hx, -⟩ := hx
  · obtain ⟨a, ha⟩ := exists_torusPoint S.isSeifertNormal (x := unitCovector x)
      ⟨s, hs, by simp [unitCovector, norm_smul, h₀], by
        simp [unitCovector, real_inner_smul_left, ho]⟩
    let T := S.frame a * halfTurn (a.1 + a.2)
    let z : ℂ := ⟨(star (T : ℍ[ℝ]) * g).re, (star (T : ℍ[ℝ]) * g).imI⟩
    have hz : z ≠ 0 := fun hz ↦ by
      have h := norm_adPair_add T g
      rw [show (star (T : ℍ[ℝ]) * g).re = 0 from congrArg Complex.re hz,
        show (star (T : ℍ[ℝ]) * g).imI = 0 from congrArg Complex.im hz, adPair_mul_halfTurn,
        S.isTorusFrame.adPair_eq, ha] at h
      exact hg (eq_neg_of_add_eq_zero_left (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        (h.trans (by simp)))))
    exact ⟨![a.1, a.2, z.arg], Or.inr ⟨ha, (isNearest_iff (frameAt_eq _)).2 ⟨‖z‖,
      norm_pos_iff.2 hz, (Complex.norm_mul_cos_arg z).symm, (Complex.norm_mul_sin_arg z).symm⟩⟩⟩
  · exact ⟨0, Or.inl ⟨hx, rfl⟩⟩

/-- The distance of a frame from those opposite to the covector. -/
theorem HasCoordinates.norm_add (h : S.HasCoordinates x g v) (hx : x.1 ≠ p) :
    ‖(adPair g).1 + imQuat (direction x)‖ = 2 * (star (S.frameAt v : ℍ[ℝ]) * g).re := by
  obtain ⟨hx', -⟩ | ⟨hx', h₁, h₂⟩ := h
  · exact absurd hx' hx
  · refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    have h := norm_adPair_add (S.frameAt v) g
    rw [adPair_frameAt, hx', h₂] at h
    exact h.trans (by ring)

/-- Whole turns move a triple into a cube. -/
theorem exists_add_turns_mem (v : Fin 3 → ℝ) :
    ∃ n, v + turns n ∈ Icc (0 : Fin 3 → ℝ) fun _ => 2 * Real.pi := by
  choose n hn _ using fun j => existsUnique_add_zsmul_mem_Ico Real.two_pi_pos (v j) 0
  refine ⟨n, fun j => ?_, fun j => ?_⟩
  · have h := (hn j).1
    simp only [zsmul_eq_mul] at h
    simp only [Pi.zero_apply, Pi.add_apply, turns]
    linarith
  · have h := (hn j).2
    simp only [zsmul_eq_mul] at h
    simp only [Pi.add_apply, turns]
    linarith

variable (S) in
/-- Near a boundary point with a frame that is not nearly opposite to its covector, boundary points
have coordinates near those of this point. -/
theorem exists_hasCoordinates_near {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ η > 0, ∀ (x x' : Phase) (g g' : sphere (0 : ℍ[ℝ]) 1) (v : Fin 3 → ℝ),
      S.HasCoordinates x g v → x' ∈ conormalCone K ∪ fibreCone p →
      δ ≤ ‖(adPair g).1 + imQuat (direction x)‖ →
      dist (unitCovector x') (unitCovector x) ≤ η → dist g' g ≤ η →
        ∃ v', S.HasCoordinates x' g' v' ∧ dist v' v ≤ ε := by
  -- the point is off the knot
  obtain ⟨d, hd, hK⟩ := ((K.periodic 0).compact_of_continuous (by positivity)
    (K.contDiff 0).continuous).exists_forall_le' (f := fun y => dist y p) (a := 0) (by fun_prop) (by
      rintro _ ⟨s, rfl⟩
      exact dist_pos.2 (S.ne s))
  rw [forall_mem_range] at hK
  -- triples that no turns bring near each other belong to different points or frames
  let A : Set ((Fin 3 → ℝ) × sphere (0 : ℍ[ℝ]) 1) := {q | q.1 ∈ Icc 0 (fun _ => 2 * Real.pi) ∧
    δ / 4 ≤ (star (S.frameAt q.1 : ℍ[ℝ]) * q.2).re ∧ (star (S.frameAt q.1 : ℍ[ℝ]) * q.2).imI = 0}
  let F (q : (Fin 3 → ℝ) × sphere (0 : ℍ[ℝ]) 1) := (torusPoint K S.normal (q.1 0) (q.1 1), q.2)
  have hf : Continuous S.frameAt := (S.isTorusFrame.continuous.comp (by fun_prop)).mul
    (continuous_halfTurn.comp (by fun_prop))
  have hF : Continuous F := (S.isSeifertNormal.continuous_torusPoint.comp
    (f := fun q : (Fin 3 → ℝ) × sphere (0 : ℍ[ℝ]) 1 => (q.1 0, q.1 1)) (by fun_prop)).prodMk
      continuous_snd
  have hA : IsCompact A := by
    have h : Continuous fun q : (Fin 3 → ℝ) × sphere (0 : ℍ[ℝ]) 1 =>
      star (S.frameAt q.1 : ℍ[ℝ]) * q.2 :=
      (continuous_subtype_val.comp (hf.comp continuous_fst)).star.mul
        (continuous_subtype_val.comp continuous_snd)
    exact (isCompact_Icc.prod isCompact_univ).of_isClosed_subset
      ((isClosed_Icc.preimage continuous_fst).inter ((isClosed_le continuous_const
        (Quaternion.continuous_re.comp h)).inter (isClosed_eq (Quaternion.continuous_imI.comp h)
          continuous_const))) fun q hq => ⟨hq.1, mem_univ _⟩
  obtain ⟨a, ha, hFa⟩ := IsCompact.exists_forall_le' (a := 0) (f := fun q => dist (F q.2) (F q.1))
    (s := A ×ˢ A ∩ ⋂ n, {q | ε ≤ dist (q.2.1 + turns n) q.1.1})
    ((hA.prod hA).inter_right (isClosed_iInter fun n => isClosed_le continuous_const
      (by fun_prop))) (by fun_prop) (by
      rintro ⟨⟨v, g⟩, v', g'⟩ ⟨⟨⟨-, hv⟩, -, hv'⟩, h⟩
      refine dist_pos.2 fun he => ?_
      obtain ⟨hvv, (rfl : g' = g)⟩ := Prod.mk.inj he
      obtain ⟨n, (rfl : v' = v + turns n)⟩ := exists_turns_of_torusPoint_eq hvv
        ⟨by linarith [hv.1], hv.2⟩ ⟨by linarith [hv'.1], hv'.2⟩
      refine (mem_iInter.1 h (-n)).not_gt (lt_of_eq_of_lt (dist_eq_zero.2 ?_) hε)
      ext
      simp [turns])
  refine ⟨min (a / 2) (min (d / 2) (δ / 6)), by positivity, fun x x' g g' v hv hx' hg hxx hgg => ?_⟩
  generalize hη : min (a / 2) (min (d / 2) (δ / 6)) = η at hxx hgg
  have ha' : η ≤ a / 2 := hη.symm.trans_le (min_le_left _ _)
  have hd' : η ≤ d / 2 := hη.symm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδ' : η ≤ δ / 6 := hη.symm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hp : dist x'.1 x.1 ≤ η := (le_max_left _ _).trans hxx
  by_cases hx : x.1 = p
  · obtain ⟨-, rfl⟩ | ⟨h, -⟩ := hv
    · refine ⟨0, Or.inl ⟨?_, rfl⟩, by simpa using hε.le⟩
      obtain ⟨-, s, hs, -⟩ | ⟨h, -⟩ := hx'
      · have := hK s
        rw [hs, ← hx] at this
        linarith
      · exact h
    · exact absurd ((Prod.mk.inj h).1.trans hx) (S.ne _)
  obtain ⟨s, hs⟩ : ∃ s, K 0 s = x.1 := by
    obtain ⟨h, -⟩ | ⟨h, -⟩ := hv
    · exact absurd h hx
    · exact ⟨_, (Prod.mk.inj h).1⟩
  have hx₁ : x'.1 ≠ p := fun h => by
    have := hK s
    rw [hs, ← h, dist_comm] at this
    linarith
  have hg' : δ / 2 ≤ ‖(adPair g').1 + imQuat (direction x')‖ := by
    have h₁ := dist_adPair_le g g'
    rw [dist_comm g g'] at h₁
    have h₂ : dist (imQuat (direction x)) (imQuat (direction x')) ≤ η := by
      rw [isometry_imQuat.dist_eq, dist_comm]
      exact (le_max_right _ _).trans hxx
    have h₃ := norm_sub_norm_le ((adPair g).1 + imQuat (direction x))
      ((adPair g').1 + imQuat (direction x'))
    rw [← dist_eq_norm] at h₃
    have := h₃.trans (dist_add_add_le _ _ _ _)
    linarith
  obtain ⟨v₁, hv₁⟩ := exists_hasCoordinates (S := S) hx' (g := g') fun h => by
    rw [h, neg_add_cancel, norm_zero] at hg'
    linarith
  obtain ⟨m, hm⟩ := exists_add_turns_mem v
  obtain ⟨m₁, hm₁⟩ := exists_add_turns_mem v₁
  have hw := hv.add_turns hx m
  have hw₁ := hv₁.add_turns hx₁ m₁
  have hr := hw.norm_add hx
  have hr₁ := hw₁.norm_add hx₁
  obtain ⟨e, -, hi⟩ := hw.resolve_left fun h => hx h.1
  obtain ⟨e₁, -, hi₁⟩ := hw₁.resolve_left fun h => hx₁ h.1
  by_contra! hc
  have h := hFa ((v + turns m, g), v₁ + turns m₁, g') ⟨⟨⟨hm, by linarith, hi⟩, hm₁, by linarith,
    hi₁⟩, mem_iInter.2 fun n => by
      have e : v₁ + turns m₁ + turns n = v₁ + turns (m₁ + n - m) + turns m := by
        ext
        simp only [turns, Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub]
        ring
      rw [mem_ofPred_eq, e, dist_add_right]
      exact (hc _ (hv₁.add_turns hx₁ _)).le⟩
  rw [← e, ← e₁] at hxx
  linarith [h.trans (max_le hxx hgg)]

end LinkCoordinates

end KnotContact
