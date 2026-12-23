/-
Link cobordisms of pairs born and dying between parallels of a cable.
-/
import Canon.FoamCategories.Kirby.AnnularCobordism
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.FoamCategories.Kirby.RotatedCurves

/-!
# Annuli between parallels exist

A rotated family of planar curves that is vertical over the parallels of a cable at the early and
at the late times is a link cobordism.  An explicit strip picture of a cup gives in this way the
annulus born between two neighbouring parallels, and, read backwards, the annulus dying there.
-/

open scoped Manifold ContDiff Topology
open Filter Set
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The places of the parallels increase with their numbers. -/
theorem copyRadius_strictMono : StrictMono copyRadius := by
  intro a b h
  unfold Lasagna.copyRadius
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : (a : ℝ) < b := Nat.cast_lt.2 h
  nlinarith

/-- The place of a parallel is less than `1`. -/
theorem copyRadius_lt_one (j : ℕ) : copyRadius j < 1 := by
  unfold Lasagna.copyRadius
  rw [div_lt_one (by positivity)]
  linarith

/-- Putting in a pair does not change the parity of an old number. -/
theorem parallelSign_skipPair (j l : ℕ) : parallelSign (skipPair j l) = parallelSign l := by
  unfold skipPair
  split_ifs <;> simp [parallelSign, pow_add]

namespace RotatedCurves

variable {T : Knot.Tube L} {X : Type} (C : RotatedCurves T X)

/-- The curves read backwards in time, with the opposite directions. -/
def flip : RotatedCurves T X where
  comp := C.comp
  dir x := -C.dir x
  place := C.place
  time x u := 1 - C.time x u
  dir_sq x := by simpa using C.dir_sq x
  contDiff_place := C.contDiff_place
  contDiff_time x := contDiff_const.sub (C.contDiff_time x)
  regular x u := by simpa [deriv_const_sub] using C.regular x u
  injective x y u v hc hp ht := C.injective x y u v hc hp (by linarith)
  proper x := tendsto_atTop_mono
    (fun u => (by linarith [abs_sub_abs_le_abs_sub (C.time x u) 1, abs_one (α := ℝ),
      abs_sub_comm (C.time x u) 1] : |C.time x u| - 1 ≤ |1 - C.time x u|))
    (tendsto_atTop_add_const_right _ (-1) (C.proper x))

/-- The surface of the curves read backwards is the surface read backwards. -/
theorem carrier_flip : C.flip.carrier = {q | (q.1, 1 - q.2) ∈ C.carrier} := by
  ext q
  constructor
  · rintro ⟨x, r, rfl⟩
    exact ⟨x, (-r.1, r.2), by simp [map, flip]⟩
  · rintro ⟨x, r, h⟩
    refine ⟨x, (-r.1, r.2), Prod.ext ?_ ?_⟩
    · simpa [map, flip] using congrArg Prod.fst h
    · have := congrArg Prod.snd h
      simp only [map, flip] at this ⊢
      linarith

/-- At the time `t` the curves run vertically over the parallels with multiplicities `m`, upwards
along them. -/
def IsVerticalAt (m : Fin n → ℕ) (t : ℝ) : Prop :=
  (∀ a : Parallel m, ∃ x u, C.time x u = t ∧ C.comp x = a.1 ∧ C.place x u = copyRadius a.2 ∧
    deriv (C.place x) u = 0 ∧ deriv (C.time x) u * C.dir x = parallelSign a.2) ∧
  ∀ x u, C.time x u = t → ∃ a : Parallel m, C.comp x = a.1 ∧ C.place x u = copyRadius a.2

/-- Read backwards, vertical curves stay vertical over the same parallels. -/
theorem IsVerticalAt.flip {m : Fin n → ℕ} {t : ℝ} (h : C.IsVerticalAt m t) :
    C.flip.IsVerticalAt m (1 - t) := by
  refine ⟨fun a => ?_, fun x u hu => h.2 x u (by simp only [RotatedCurves.flip] at hu; linarith)⟩
  obtain ⟨x, u, ht, hc, hp, hp', hs⟩ := h.1 a
  exact ⟨x, u, by simp [RotatedCurves.flip, ht], hc, hp, hp',
    by simpa [RotatedCurves.flip, deriv_const_sub] using hs⟩

/-- A surface vertical over parallels is the cylinder over the cable, with its orientation. -/
theorem IsVerticalAt.collar {m : Fin n → ℕ} {t : ℝ} (h : C.IsVerticalAt m t) :
    (∀ x, (x, t) ∈ C.carrier ↔ x ∈ (alternatingCable T m).carrier) ∧
      ∀ k s, C.coframe (alternatingCable T m k s, t) =
        Knot.collarCoframe (deriv (alternatingCable T m k) s) := by
  have hdir : ∀ x, C.dir x ≠ 0 := fun x h0 => by simpa [h0] using C.dir_sq x
  refine ⟨fun p => ⟨?_, ?_⟩, fun k s => ?_⟩
  · rintro ⟨x, q, hq⟩
    obtain ⟨a, hc, hp⟩ := h.2 x q.2 (congrArg Prod.snd hq)
    refine mem_iUnion.2 ⟨Fintype.equivFin _ a, parallelSign a.2 * (C.dir x * q.1), ?_⟩
    rw [show p = (C.map x q).1 from (congrArg Prod.fst hq).symm]
    change parallelCurve T ((Fintype.equivFin _).symm (Fintype.equivFin _ a)) _ = _
    rw [Equiv.symm_apply_apply, parallelCurve, ← mul_assoc, parallelSign_mul_self, one_mul]
    simp [map, hc, hp]
  · intro hp
    obtain ⟨k, s, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨x, u, ht, hc, hpl, -, -⟩ := h.1 ((Fintype.equivFin _).symm k)
    refine ⟨x, (C.dir x * (parallelSign ((Fintype.equivFin (Parallel m)).symm k).2 * s), u), ?_⟩
    refine Prod.ext ?_ ht
    change T (C.comp x) (C.dir x * (C.dir x * _), (C.place x u : ℂ)) = _
    rw [← mul_assoc, C.dir_sq, one_mul, hc, hpl]
    rfl
  · obtain ⟨x, u, ht, hc, hpl, hp', hs⟩ := h.1 ((Fintype.equivFin _).symm k)
    have he : deriv (C.time x) u = parallelSign ((Fintype.equivFin (Parallel m)).symm k).2 *
        C.dir x := by rw [← hs, mul_assoc, C.dir_sq, mul_one]
    have he1 : deriv (C.time x) u = 1 ∨ deriv (C.time x) u = -1 := by
      rw [he]
      exact mul_self_eq_one_iff.1 (by
        rw [mul_mul_mul_comm, parallelSign_mul_self, C.dir_sq, one_mul])
    have hL : ∀ r, alternatingCable T m k r =
        (C.map x (deriv (C.time x) u * r, u)).1 := by
      intro r
      change T ((Fintype.equivFin (Parallel m)).symm k).1 _ =
        T (C.comp x) (C.dir x * (deriv (C.time x) u * r), (C.place x u : ℂ))
      rw [hc, hpl, ← mul_assoc, mul_comm (C.dir x), hs]
    have hmap : HasFDerivAt (C.map x) (fderiv ℝ (C.map x) (deriv (C.time x) u * s, u))
        (deriv (C.time x) u * s, u) :=
      ((C.contDiff_map x).differentiable (by simp) _).hasFDerivAt
    have hd := hmap.fst.comp_hasDerivAt s
      (((hasDerivAt_id s).const_mul (deriv (C.time x) u)).prodMk (hasDerivAt_const s u))
    have hfun : ((alternatingCable T m k : ℝ → EuclideanSpace ℝ (Fin 3))) =
        fun r => (C.map x (deriv (C.time x) u * r, u)).1 := funext hL
    rw [show (alternatingCable T m k s, t) = C.map x (deriv (C.time x) u * s, u) from
      Prod.ext (hL s) ht.symm, C.coframe_vertical x _ hp' he1, hfun]
    have hd' : deriv (fun r => (C.map x (deriv (C.time x) u * r, u)).1) s =
        deriv (C.time x) u • C.angleVel x (deriv (C.time x) u * s, u) := by
      refine hd.deriv.trans ?_
      rw [show ((deriv (C.time x) u * 1, (0 : ℝ)) : ℝ × ℝ) =
        deriv (C.time x) u • ((1, 0) : ℝ × ℝ) by simp, map_smul]
      simp [(C.fderiv_map x _).1]
    rw [hd']

/-- A family vertical over parallels at the early and at the late times is a cobordism between
the two cables. -/
def toCobordism [Finite X] {m m' : Fin n → ℕ}
    (h0 : ∃ ε > 0, ∀ t < ε, C.IsVerticalAt m t)
    (h1 : ∃ ε > 0, ∀ t > 1 - ε, C.IsVerticalAt m' t) :
    Knot.LinkCobordism (alternatingCable T m) (alternatingCable T m') where
  carrier := C.carrier
  coframe := C.coframe
  exists_chart' := C.exists_chart
  isCompact' := C.isCompact_carrier_inter
  bottom' := by
    obtain ⟨ε, hε, h⟩ := h0
    exact ⟨ε, hε, fun t ht => (h t ht).collar⟩
  top' := by
    obtain ⟨ε, hε, h⟩ := h1
    exact ⟨ε, hε, fun t ht => (h t ht).collar⟩

end RotatedCurves

/-- The path of an old strand: it moves to its new place during `[1/8, 1/4]`. -/
def strandPath (m : Fin n → ℕ) (i : Fin n) (j : ℕ) (a : Parallel m) (τ : ℝ) : ℝ :=
  copyRadius a.2 + (copyRadius (if a.1 = i then skipPair j a.2 else a.2) - copyRadius a.2) *
    Real.smoothTransition (8 * τ - 1)

/-- The time along the new arc: `1/2` in the middle, the distance to the middle further out. -/
def arcTime (u : ℝ) : ℝ :=
  1 / 2 + (u - 1 / 2) * Real.smoothTransition (8 * u - 4) +
    (-u - 1 / 2) * Real.smoothTransition (-(8 * u) - 4)

/-- The place along the new arc: it crosses from one new place to the other. -/
def arcPlace (j : ℕ) (u : ℝ) : ℝ :=
  copyRadius j + (copyRadius (j + 1) - copyRadius j) *
    Real.smoothTransition ((u / (3 / 4) + 1) / 2)

theorem contDiff_strandPath (m : Fin n → ℕ) (i : Fin n) (j : ℕ) (a : Parallel m) :
    ContDiff ℝ ∞ (strandPath m i j a) :=
  contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)))

theorem contDiff_arcTime : ContDiff ℝ ∞ arcTime :=
  (contDiff_const.add ((contDiff_id.sub contDiff_const).mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)))).add
    ((contDiff_id.neg.sub contDiff_const).mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).neg.sub contDiff_const)))

theorem contDiff_arcPlace (j : ℕ) : ContDiff ℝ ∞ (arcPlace j) :=
  contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (((contDiff_id.div_const _).add contDiff_const).div_const _)))

theorem strandPath_of_le {m : Fin n → ℕ} {i : Fin n} {j : ℕ} {a : Parallel m} {τ : ℝ}
    (h : τ ≤ 1 / 8) : strandPath m i j a τ = copyRadius a.2 := by
  simp [strandPath, Real.smoothTransition.zero_of_nonpos (show 8 * τ - 1 ≤ 0 by linarith)]

theorem strandPath_of_ge {m : Fin n → ℕ} {i : Fin n} {j : ℕ} {a : Parallel m} {τ : ℝ}
    (h : 1 / 4 ≤ τ) :
    strandPath m i j a τ = copyRadius (if a.1 = i then skipPair j a.2 else a.2) := by
  simp [strandPath, Real.smoothTransition.one_of_one_le (show 1 ≤ 8 * τ - 1 by linarith)]

theorem arcTime_of_ge {u : ℝ} (h : 5 / 8 ≤ u) : arcTime u = u := by
  simp [arcTime, Real.smoothTransition.one_of_one_le (show 1 ≤ 8 * u - 4 by linarith),
    Real.smoothTransition.zero_of_nonpos (show -(8 * u) - 4 ≤ 0 by linarith)]

theorem arcTime_of_le {u : ℝ} (h : u ≤ -(5 / 8)) : arcTime u = -u := by
  simp [arcTime, Real.smoothTransition.one_of_one_le (show 1 ≤ -(8 * u) - 4 by linarith),
    Real.smoothTransition.zero_of_nonpos (show 8 * u - 4 ≤ 0 by linarith)]

theorem half_le_arcTime (u : ℝ) : 1 / 2 ≤ arcTime u := by
  have h : ∀ v : ℝ, 0 ≤ (v - 1 / 2) * Real.smoothTransition (8 * v - 4) := fun v => by
    rcases le_or_gt v (1 / 2) with hv | hv
    · simp [Real.smoothTransition.zero_of_nonpos (show 8 * v - 4 ≤ 0 by linarith)]
    · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)
  have h1 := h u
  have h2 := h (-u)
  rw [mul_neg] at h2
  unfold arcTime
  linarith

/-- Late times are reached only where the arc runs vertically. -/
theorem abs_of_arcTime_gt {u : ℝ} (h : 3 / 4 < arcTime u) : 3 / 4 < |u| := by
  rcases le_or_gt (5 / 8) u with h1 | h1
  · rw [arcTime_of_ge h1] at h; exact h.trans_le (le_abs_self u)
  rcases le_or_gt u (-(5 / 8)) with h2 | h2
  · rw [arcTime_of_le h2] at h; exact h.trans_le (neg_le_abs u)
  exfalso
  have hb : ∀ v : ℝ, v < 5 / 8 → (v - 1 / 2) * Real.smoothTransition (8 * v - 4) ≤ 1 / 8 :=
    fun v hv => by
      rcases le_or_gt v (1 / 2) with h' | h'
      · simp [Real.smoothTransition.zero_of_nonpos (show 8 * v - 4 ≤ 0 by linarith)]
      · exact (mul_le_of_le_one_right (by linarith) (Real.smoothTransition.le_one _)).trans
          (by linarith)
  have b1 := hb u h1
  have b2 := hb (-u) (by linarith)
  rw [mul_neg] at b2
  unfold arcTime at h
  linarith

theorem arcPlace_of_ge {j : ℕ} {u : ℝ} (h : 3 / 4 ≤ u) : arcPlace j u = copyRadius (j + 1) := by
  simp [arcPlace, Real.smoothTransition.one_of_one_le
    (show 1 ≤ (u / (3 / 4) + 1) / 2 by linarith)]

theorem arcPlace_of_le {j : ℕ} {u : ℝ} (h : u ≤ -(3 / 4)) : arcPlace j u = copyRadius j := by
  simp [arcPlace, Real.smoothTransition.zero_of_nonpos
    (show (u / (3 / 4) + 1) / 2 ≤ 0 by linarith)]

theorem arcPlace_mem (j : ℕ) (u : ℝ) :
    arcPlace j u ∈ Icc (copyRadius j) (copyRadius (j + 1)) := by
  have h := sub_pos.2 (copyRadius_strictMono (Nat.lt_succ_self j))
  constructor <;> simp only [arcPlace] <;>
    nlinarith [Real.smoothTransition.nonneg ((u / (3 / 4) + 1) / 2),
      Real.smoothTransition.le_one ((u / (3 / 4) + 1) / 2)]

theorem monotone_arcPlace (j : ℕ) : Monotone (arcPlace j) := fun u v h =>
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone (by linarith))
    (sub_nonneg.2 (copyRadius_strictMono (Nat.lt_succ_self j)).le))

theorem arcPlace_lt {j : ℕ} {u v : ℝ} (hu : -(3 / 4) ≤ u) (hv : v ≤ 3 / 4) (h : u < v) :
    arcPlace j u < arcPlace j v :=
  add_lt_add_right (mul_lt_mul_of_pos_left
    (Real.smoothTransition_lt_of_lt (by linarith) (by linarith) (by linarith))
    (sub_pos.2 (copyRadius_strictMono (Nat.lt_succ_self j)))) _

/-- The arc is embedded. -/
theorem injective_arc (j : ℕ) :
    Function.Injective (fun u => (arcPlace j u, arcTime u)) := by
  intro u v h
  wlog huv : u ≤ v generalizing u v
  · exact (this h.symm (le_of_not_ge huv)).symm
  obtain ⟨hp, ht⟩ := Prod.mk.inj h
  by_contra hne
  have hlt : u < v := lt_of_le_of_ne huv hne
  rcases le_or_gt (3 / 4) u with h1 | h1
  · rw [arcTime_of_ge (by linarith), arcTime_of_ge (by linarith)] at ht
    linarith
  rcases le_or_gt v (-(3 / 4)) with h2 | h2
  · rw [arcTime_of_le (by linarith), arcTime_of_le (by linarith)] at ht
    linarith
  have h3 : arcPlace j (max u (-(3 / 4))) < arcPlace j (min v (3 / 4)) :=
    arcPlace_lt (le_max_right _ _) (min_le_right _ _)
      (max_lt (lt_min hlt h1) (lt_min h2 (by norm_num)))
  have h4 := monotone_arcPlace j (le_max_left u (-(3 / 4)))
  have h5 := monotone_arcPlace j (min_le_left v (3 / 4))
  linarith

theorem deriv_arcTime_of_gt {u : ℝ} (h : 5 / 8 < u) : deriv arcTime u = 1 := by
  have e : arcTime =ᶠ[𝓝 u] id := by
    filter_upwards [Ioi_mem_nhds h] with v hv using arcTime_of_ge (le_of_lt hv)
  rw [e.deriv_eq]; simp

theorem deriv_arcTime_of_lt {u : ℝ} (h : u < -(5 / 8)) : deriv arcTime u = -1 := by
  have e : arcTime =ᶠ[𝓝 u] fun v => -v := by
    filter_upwards [Iio_mem_nhds h] with v hv using arcTime_of_le (le_of_lt hv)
  rw [e.deriv_eq]; simp

theorem deriv_arcPlace_pos {j : ℕ} {u : ℝ} (h : |u| < 3 / 4) : 0 < deriv (arcPlace j) u := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have hd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((u / (3 / 4) + 1) / 2))
      ((u / (3 / 4) + 1) / 2) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have hl := ((((hasDerivAt_id u).div_const (3 / 4)).add_const 1).div_const 2)
  have := (((hd.comp u hl).const_mul (copyRadius (j + 1) - copyRadius j)).const_add
    (copyRadius j))
  have he : deriv (arcPlace j) u = _ := this.deriv
  rw [he]
  exact mul_pos (sub_pos.2 (copyRadius_strictMono (Nat.lt_succ_self j)))
    (mul_pos (Real.deriv_smoothTransition_pos (by linarith) (by linarith)) (by norm_num))

theorem deriv_arc_ne_zero (j : ℕ) (u : ℝ) :
    deriv (arcPlace j) u ≠ 0 ∨ deriv arcTime u ≠ 0 := by
  rcases lt_or_ge |u| (3 / 4) with h | h
  · exact Or.inl (deriv_arcPlace_pos h).ne'
  rcases le_abs.1 h with h' | h'
  · exact Or.inr (by rw [deriv_arcTime_of_gt (by linarith)]; norm_num)
  · exact Or.inr (by rw [deriv_arcTime_of_lt (by linarith)]; norm_num)

/-- Affine interpolation keeps a strict order of both ends. -/
theorem lerp_lt {a b a' b' s : ℝ} (ha : a < a') (hb : b < b') (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    a + (b - a) * s < a' + (b' - a') * s := by
  rcases h1.lt_or_eq with h | h
  · nlinarith [mul_pos (sub_pos.2 h) (sub_pos.2 ha), mul_nonneg h0 (sub_pos.2 hb).le]
  · subst h; linarith

/-- Strands of one component keep their order. -/
theorem strandPath_lt {m : Fin n → ℕ} {i : Fin n} {j : ℕ} {a b : Parallel m} (hc : a.1 = b.1)
    (h : (a.2 : ℕ) < b.2) (τ : ℝ) : strandPath m i j a τ < strandPath m i j b τ := by
  have h1 := copyRadius_strictMono h
  have h2 : copyRadius (if a.1 = i then skipPair j a.2 else a.2) <
      copyRadius (if b.1 = i then skipPair j b.2 else b.2) := by
    refine copyRadius_strictMono ?_
    by_cases hk : b.1 = i
    · rw [if_pos hk, if_pos (hc.trans hk)]
      unfold skipPair
      split_ifs <;> omega
    · rwa [if_neg hk, if_neg (fun e => hk (hc.symm.trans e))]
  exact lerp_lt h1 h2 (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

/-- The arc meets no strand. -/
theorem arcPlace_ne_strandPath {m : Fin n → ℕ} {i : Fin n} {j : ℕ} {a : Parallel m}
    (ha : a.1 = i) (u : ℝ) : arcPlace j u ≠ strandPath m i j a (arcTime u) := by
  rw [strandPath_of_ge ((by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans (half_le_arcTime u)), if_pos ha]
  obtain ⟨hl, hr⟩ := arcPlace_mem j u
  intro he
  rw [he] at hl hr
  have h1 := copyRadius_strictMono.le_iff_le.1 hl
  have h2 := copyRadius_strictMono.le_iff_le.1 hr
  unfold skipPair at h1 h2
  split_ifs at h1 h2 <;> omega

/-- The explicit strands and arc are the strip picture of a birth. -/
theorem isBirthPicture_explicit (m : Fin n → ℕ) (i : Fin n) (j : ℕ) :
    IsBirthPicture m i j (strandPath m i j) (fun u => (arcPlace j u, arcTime u)) := by
  refine ⟨fun a => ⟨contDiff_strandPath m i j a, fun τ => ?_⟩,
    fun a τ h => strandPath_of_le (by linarith), fun a τ h => strandPath_of_ge (by linarith),
    fun a b hc h τ => strandPath_lt hc h τ, (contDiff_arcPlace j).prodMk contDiff_arcTime,
    injective_arc j, fun u h0 => ?_, fun u => ⟨?_, by linarith [half_le_arcTime u]⟩,
    ⟨1, le_rfl, fun u h => ?_, fun u h => ?_⟩, fun a ha u => arcPlace_ne_strandPath ha u⟩
  · have h0 := Lasagna.Strand.copyRadius_pos (a.2 : ℕ)
    have h0' := Lasagna.Strand.copyRadius_pos (if a.1 = i then skipPair j a.2 else a.2)
    have h1 := copyRadius_lt_one (a.2 : ℕ)
    have h1' := copyRadius_lt_one (if a.1 = i then skipPair j a.2 else a.2)
    have s0 := Real.smoothTransition.nonneg (8 * τ - 1)
    have s1 := Real.smoothTransition.le_one (8 * τ - 1)
    exact ⟨by simpa [strandPath] using lerp_lt h0 h0' s0 s1,
      by simpa [strandPath] using lerp_lt h1 h1' s0 s1⟩
  · have h := ((contDiff_arcPlace j).differentiable (by simp) u).hasDerivAt.prodMk
      ((contDiff_arcTime).differentiable (by simp) u).hasDerivAt
    rw [h.deriv, Prod.mk_eq_zero] at h0
    exact (deriv_arc_ne_zero j u).elim (absurd h0.1) (absurd h0.2)
  · exact ⟨(Lasagna.Strand.copyRadius_pos j).trans_le (arcPlace_mem j u).1,
      (arcPlace_mem j u).2.trans_lt (copyRadius_lt_one _)⟩
  · simp [arcPlace_of_le (show u ≤ -(3 / 4) by linarith), arcTime_of_le (show u ≤ -(5 / 8) by linarith)]
  · simp [arcPlace_of_ge (show 3 / 4 ≤ u by linarith), arcTime_of_ge (show 5 / 8 ≤ u by linarith)]

/-- The rotated family of the explicit picture. -/
def pairCurves (T : Knot.Tube L) (m : Fin n → ℕ) (i : Fin n) (j : ℕ) :
    RotatedCurves T (Option (Parallel m)) where
  comp x := x.elim i Sigma.fst
  dir x := x.elim (parallelSign (j + 1)) fun a => parallelSign a.2
  place x := x.elim (arcPlace j) (strandPath m i j)
  time x := x.elim arcTime fun _ => id
  dir_sq x := by cases x <;> exact parallelSign_mul_self _
  contDiff_place x := by
    cases x
    · exact contDiff_arcPlace j
    · exact contDiff_strandPath m i j _
  contDiff_time x := by
    cases x
    · exact contDiff_arcTime
    · exact contDiff_id
  regular x u := by
    cases x
    · exact deriv_arc_ne_zero j u
    · exact Or.inr (by simp)
  injective x y u v hc hp ht := by
    rcases x with _ | a <;> rcases y with _ | b <;> simp only [Option.elim] at hc hp ht
    · exact ⟨rfl, injective_arc j (Prod.ext hp ht)⟩
    · exact absurd (hp.trans (by rw [ht]; rfl)) (arcPlace_ne_strandPath hc.symm u)
    · exact absurd (hp.symm.trans (by rw [← ht]; rfl)) (arcPlace_ne_strandPath hc v)
    · obtain rfl : u = v := ht
      refine ⟨?_, rfl⟩
      rcases lt_trichotomy (a.2 : ℕ) b.2 with h | h | h
      · exact absurd hp (strandPath_lt hc h u).ne
      · exact congrArg some (Sigma.ext hc ((Fin.heq_ext_iff (congrArg m hc)).2 h))
      · exact absurd hp.symm (strandPath_lt hc.symm h u).ne
  proper x := by
    cases x
    · refine (tendsto_norm_cocompact_atTop (E := ℝ)).congr' ?_
      filter_upwards [(tendsto_norm_cocompact_atTop (E := ℝ)).eventually_ge_atTop 1] with u hu
      rcases le_abs.1 (show (1 : ℝ) ≤ |u| from hu) with h | h
      · simp [arcTime_of_ge (show 5 / 8 ≤ u by linarith)]
      · simp [arcTime_of_le (show u ≤ -(5 / 8) by linarith)]
    · exact tendsto_norm_cocompact_atTop (E := ℝ)

/-- The surface of the family is the picture turned around the components. -/
theorem carrier_pairCurves (T : Knot.Tube L) (m : Fin n → ℕ) (i : Fin n) (j : ℕ) :
    (pairCurves T m i j).carrier =
      strandPart T (strandPath m i j) ∪ arcPart T i (fun u => (arcPlace j u, arcTime u)) := by
  ext q
  constructor
  · rintro ⟨x, r, rfl⟩
    rcases x with _ | a
    · exact Or.inr ⟨r.2, _, rfl, rfl⟩
    · exact Or.inl ⟨a, _, rfl⟩
  · rintro (⟨a, t, h⟩ | ⟨u, t, h2, h1⟩)
    · refine ⟨some a, (parallelSign a.2 * t, q.2), Prod.ext ?_ rfl⟩
      simp [RotatedCurves.map, pairCurves, ← mul_assoc, parallelSign_mul_self, h]
    · refine ⟨none, (parallelSign (j + 1) * t, u), Prod.ext ?_ h2.symm⟩
      simp [RotatedCurves.map, pairCurves, ← mul_assoc, parallelSign_mul_self, h1]

/-- Early, the family is vertical over the old parallels. -/
theorem isVerticalAt_pairCurves_early (T : Knot.Tube L) (m : Fin n → ℕ) (i : Fin n) (j : ℕ)
    {t : ℝ} (ht : t < 1 / 8) : (pairCurves T m i j).IsVerticalAt m t := by
  refine ⟨fun a => ⟨some a, t, rfl, rfl, strandPath_of_le ht.le, ?_, by simp [pairCurves]⟩, ?_⟩
  · have e : strandPath m i j a =ᶠ[𝓝 t] fun _ => copyRadius a.2 := by
      filter_upwards [Iio_mem_nhds ht] with v hv using strandPath_of_le (le_of_lt hv)
    exact e.deriv_eq.trans (deriv_const _ _)
  · rintro (_ | a) u hu <;> simp only [pairCurves, Option.elim] at hu
    · linarith [half_le_arcTime u]
    · exact ⟨a, rfl, strandPath_of_le (by rw [id] at hu; linarith)⟩

/-- The parallels after a birth are the old ones and the two new ones. -/
theorem parallel_addPair_cases {m : Fin n → ℕ} {i : Fin n} {j : ℕ} (hj : j ≤ m i)
    (b : Parallel (addPair m i)) :
    (b.1 = i ∧ ((b.2 : ℕ) = j ∨ (b.2 : ℕ) = j + 1)) ∨
      ∃ a : Parallel m, a.1 = b.1 ∧
        (if a.1 = i then skipPair j a.2 else (a.2 : ℕ)) = b.2 := by
  obtain ⟨k, l⟩ := b
  have hl : (l : ℕ) < addPair m i k := l.2
  by_cases hk : k = i
  · subst hk
    simp only [addPair, Pi.add_apply, Pi.single_eq_same] at hl
    by_cases h1 : (l : ℕ) < j
    · exact Or.inr ⟨⟨k, ⟨l, by omega⟩⟩, rfl, by simp [skipPair, h1]⟩
    by_cases h2 : (l : ℕ) < j + 2
    · exact Or.inl ⟨rfl, show (l : ℕ) = j ∨ (l : ℕ) = j + 1 by omega⟩
    · refine Or.inr ⟨⟨k, ⟨(l : ℕ) - 2, by omega⟩⟩, rfl, ?_⟩
      simp only [if_true, skipPair, if_neg (show ¬ (l : ℕ) - 2 < j by omega)]
      omega
  · simp only [addPair, Pi.add_apply, Pi.single_eq_of_ne hk, add_zero] at hl
    exact Or.inr ⟨⟨k, ⟨l, hl⟩⟩, rfl, by simp [hk]⟩

/-- An old parallel keeps a number below the new multiplicity. -/
theorem skipPair_lt_addPair {m : Fin n → ℕ} (i : Fin n) (j : ℕ) (a : Parallel m) :
    (if a.1 = i then skipPair j a.2 else (a.2 : ℕ)) < addPair m i a.1 := by
  obtain ⟨k, l⟩ := a
  dsimp only
  have : (l : ℕ) < m k := l.2
  by_cases hk : k = i
  · subst hk
    rw [if_pos rfl, skipPair]
    simp only [addPair, Pi.add_apply, Pi.single_eq_same]
    split_ifs <;> omega
  · rw [if_neg hk]
    simp [addPair, hk]

/-- Late, the family is vertical over the parallels with the new pair. -/
theorem isVerticalAt_pairCurves_late (T : Knot.Tube L) {m : Fin n → ℕ} {i : Fin n} {j : ℕ}
    (hj : j ≤ m i) {t : ℝ} (ht : 7 / 8 < t) :
    (pairCurves T m i j).IsVerticalAt (addPair m i) t := by
  refine ⟨fun b => ?_, ?_⟩
  · rcases parallel_addPair_cases hj b with ⟨hk, hl | hl⟩ | ⟨a, hk, hl⟩
    · refine ⟨none, -t, ?_, hk.symm, ?_, ?_, ?_⟩
      · simp [pairCurves, arcTime_of_le (show -t ≤ -(5 / 8) by linarith)]
      · simp [pairCurves, hl, arcPlace_of_le (show -t ≤ -(3 / 4) by linarith)]
      · have e : arcPlace j =ᶠ[𝓝 (-t)] fun _ => copyRadius j := by
          filter_upwards [Iio_mem_nhds (show -t < -(3 / 4) by linarith)] with v hv
          exact arcPlace_of_le (le_of_lt hv)
        exact e.deriv_eq.trans (deriv_const _ _)
      · simp [pairCurves, hl, parallelSign, pow_succ,
          deriv_arcTime_of_lt (show -t < -(5 / 8) by linarith)]
    · refine ⟨none, t, ?_, hk.symm, ?_, ?_, ?_⟩
      · simp [pairCurves, arcTime_of_ge (show 5 / 8 ≤ t by linarith)]
      · simp [pairCurves, hl, arcPlace_of_ge (show 3 / 4 ≤ t by linarith)]
      · have e : arcPlace j =ᶠ[𝓝 t] fun _ => copyRadius (j + 1) := by
          filter_upwards [Ioi_mem_nhds (show 3 / 4 < t by linarith)] with v hv
          exact arcPlace_of_ge (le_of_lt hv)
        exact e.deriv_eq.trans (deriv_const _ _)
      · simp [pairCurves, hl, deriv_arcTime_of_gt (show 5 / 8 < t by linarith)]
    · refine ⟨some a, t, rfl, hk, ?_, ?_, ?_⟩
      · exact (strandPath_of_ge (by linarith)).trans (congrArg copyRadius hl)
      · have e : strandPath m i j a =ᶠ[𝓝 t]
            fun _ => copyRadius (if a.1 = i then skipPair j a.2 else a.2) := by
          filter_upwards [Ioi_mem_nhds (show 1 / 4 < t by linarith)] with v hv
          exact strandPath_of_ge (le_of_lt hv)
        exact e.deriv_eq.trans (deriv_const _ _)
      · rw [← hl]
        split_ifs <;> simp [pairCurves, parallelSign_skipPair]
  · rintro (_ | a) u hu <;> simp only [pairCurves, Option.elim] at hu
    · have hi : addPair m i i = m i + 2 := by simp [addPair]
      rcases lt_abs.1 (abs_of_arcTime_gt (show 3 / 4 < arcTime u by linarith)) with h | h
      · exact ⟨⟨i, ⟨j + 1, by omega⟩⟩, rfl, arcPlace_of_ge h.le⟩
      · exact ⟨⟨i, ⟨j, by omega⟩⟩, rfl, arcPlace_of_le (by linarith)⟩
    · exact ⟨⟨a.1, ⟨_, skipPair_lt_addPair i j a⟩⟩, rfl,
        strandPath_of_ge (by rw [id] at hu; linarith)⟩

/-- **An annulus born between parallels exists.** -/
theorem exists_isPairBirth (T : Knot.Tube L) {m : Fin n → ℕ} {i : Fin n} {j : ℕ}
    (hj : j ≤ m i) : ∃ S, IsPairBirth T m i j S :=
  ⟨(pairCurves T m i j).toCobordism
    ⟨1 / 8, by norm_num, fun _ ht => isVerticalAt_pairCurves_early T m i j ht⟩
    ⟨1 / 8, by norm_num, fun _ ht => isVerticalAt_pairCurves_late T hj (by linarith)⟩,
    hj, _, _, isBirthPicture_explicit m i j, carrier_pairCurves T m i j⟩

/-- **An annulus dying between parallels exists.** -/
theorem exists_isPairDeath (T : Knot.Tube L) {m : Fin n → ℕ} {i : Fin n} {j : ℕ}
    (hj : j ≤ m i) : ∃ S, IsPairDeath T m i j S := by
  refine ⟨(pairCurves T m i j).flip.toCobordism ⟨1 / 8, by norm_num, fun t ht => ?_⟩
    ⟨1 / 8, by norm_num, fun t ht => ?_⟩, hj, _, _, isBirthPicture_explicit m i j, ?_⟩
  · simpa using (isVerticalAt_pairCurves_late T hj (t := 1 - t) (by linarith)).flip
  · simpa using (isVerticalAt_pairCurves_early T m i j (t := 1 - t) (by linarith)).flip
  · exact (RotatedCurves.carrier_flip _).trans (by rw [carrier_pairCurves])

end FoamCat.KirbyColour

end
