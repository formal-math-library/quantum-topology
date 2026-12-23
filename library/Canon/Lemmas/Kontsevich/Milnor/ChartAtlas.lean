/-
Charts of the connection of a Wirtinger–KZ family around every point off the string picture.
-/
import Canon.Lemmas.Kontsevich.Milnor.SideConnection

/-!
# An atlas of charts of the connection of a string picture

Let `Θ` solve the Wirtinger–KZ system of the picture `M` of a Morse string link in a slab of
height `h`.  Every point of the slab off the closure of the curve of `M` is the centre of a box
on which the connection of `Θ` has a chart (`StringPicture.IsMorseLike.exists_isChart`): a
primitive with continuous coefficients, across the critical levels and up to the two faces of
the slab, where it solves the planar equations of the faces.
-/

open Set Filter

open scoped ContDiff Topology

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance NilpotentConnection

namespace StringPicture

variable {m : ℕ} {M : StringPicture m} {h : ℝ} {p : Fin m → ℝ}
  {Θ : Fin M.c → ℝ → List (Fin m) → ℂ}

/-! ### The connection on the two faces -/

/-- On the top face the connection form on the level is the planar connection with the
variables as residues: the edges at the top are the first edges of the strings. -/
theorem sliceConnection_top (hΘ : M.IsWirtingerKZ Θ)
    (hM : M.IsMorseLike h (fun i => ((p i : ℝ) : ℂ))) (w : List (Fin m)) (z : ℂ) :
    M.sliceConnection Θ h w z = faceForm p wordGen w z := by
  classical
  refine ContinuousLinearMap.ext fun v => ?_
  have hterm : ∀ f : Fin M.c, (if M.lo f ≤ h ∧ h ≤ M.hi f then
      (M.dir f * Θ f h w / (z - M.endPos f h)) • ContinuousLinearMap.id ℝ ℂ else 0) v =
      if M.IsFirst f then (fun l => -(wordGen l w / (z - (p l : ℂ))) * v) (M.strand f)
        else 0 := by
    intro f
    by_cases hf : M.IsFirst f
    · have h1 := hM.first f hf
      have hlo : M.lo f ≤ h ∧ h ≤ M.hi f :=
        ⟨by rw [← h1.2]; exact (hM.lo_lt_hi f).le, h1.2.ge⟩
      have hdir : M.dir f = -1 := by
        rw [dir, h1.1]
        simp
      have hΘf : Θ f h w = wordGen (M.strand f) w := by
        have := congrFun (hΘ.first f hf) w
        rwa [h1.2] at this
      rw [if_pos hlo, if_pos hf, hdir, hΘf, hM.endPos_of_isFirst hf]
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      ring
    · have hlo : ¬ (M.lo f ≤ h ∧ h ≤ M.hi f) := fun hc =>
        absurd (hM.hi_lt_of_not_isFirst hf) (not_lt.2 hc.2)
      rw [if_neg hlo, if_neg hf]
      rfl
  rw [faceForm_apply]
  simp only [sliceConnection, smul_apply, _root_.sum_apply]
  have hsum : (∑ f, if M.IsFirst f then
      (fun l => -(wordGen l w / (z - (p l : ℂ))) * v) (M.strand f) else 0) =
      ∑ l, -(wordGen l w / (z - (p l : ℂ))) * v := by
    convert hM.sum_isFirst (fun l => -(wordGen l w / (z - (p l : ℂ))) * v)
  rw [Finset.sum_congr rfl fun f _ => hterm f, hsum, smul_eq_mul, ← Finset.sum_mul,
    Finset.sum_neg_distrib]
  ring

/-- On the bottom face the connection form on the level is the planar connection with the
bottom values of the family as residues: the edges at the bottom are the last edges of the
strings. -/
theorem sliceConnection_bottom (hM : M.IsMorseLike h (fun i => ((p i : ℝ) : ℂ)))
    (w : List (Fin m)) (z : ℂ) :
    M.sliceConnection Θ 0 w z = faceForm p (M.bottomValue Θ) w z := by
  classical
  refine ContinuousLinearMap.ext fun v => ?_
  have hterm : ∀ f : Fin M.c, (if M.lo f ≤ 0 ∧ 0 ≤ M.hi f then
      (M.dir f * Θ f 0 w / (z - M.endPos f 0)) • ContinuousLinearMap.id ℝ ℂ else 0) v =
      ∑ l, (if ¬ M.IsTip f ∧ M.strand f = l then Θ f (M.lo f) w else 0) *
        (-(1 / (z - (p l : ℂ))) * v) := by
    intro f
    by_cases hf : M.IsTip f
    · have hlo : ¬ (M.lo f ≤ 0 ∧ 0 ≤ M.hi f) := fun hc =>
        absurd (hM.lo_pos_of_isTip hf) (not_lt.2 hc.1)
      rw [if_neg hlo]
      simp [hf]
    · have h1 := hM.last f hf
      have hlo : M.lo f ≤ 0 ∧ 0 ≤ M.hi f :=
        ⟨h1.2.le, by rw [← h1.2]; exact (hM.lo_lt_hi f).le⟩
      have hdir : M.dir f = -1 := by
        rw [dir, h1.1]
        simp
      rw [if_pos hlo, hdir, hM.endPos_of_not_isTip hf, h1.2]
      simp only [hf, not_false_eq_true, true_and, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      ring
  rw [faceForm_apply]
  simp only [sliceConnection, smul_apply, _root_.sum_apply]
  rw [Finset.sum_congr rfl fun f _ => hterm f, Finset.sum_comm, smul_eq_mul]
  simp only [bottomValue, div_eq_mul_inv, one_mul, Finset.sum_mul]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  ring

/-! ### Boxes off the curve and regular heights -/

/-- A point off the closure of the curve of a string picture is the centre of a box that does
not meet the closure. -/
theorem exists_box_notMem_closure_curve {x₀ : ℂ × ℝ} (hc : x₀ ∉ closure M.curve) :
    ∃ r > 0, ∀ x : ℂ × ℝ, x.1 ∈ Metric.ball x₀.1 r → x.2 ∈ Ioo (x₀.2 - r) (x₀.2 + r) →
      x ∉ closure M.curve := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl x₀ hc
  refine ⟨r, hr, fun x hx1 hx2 => hsub ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  refine ⟨hx1, ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hx2.1, hx2.2]

/-- A point off the closure of the curve is not on an edge. -/
theorem ne_pos_of_notMem_closure_curve {x : ℂ × ℝ} (hx : x ∉ closure M.curve) (f : Fin M.c)
    (hf : M.Alive f x.2) : x.1 ≠ M.pos f x.2 :=
  fun heq => hx (subset_closure ⟨f, hf, heq⟩)

/-- Near a height, no other height is an end of the interval of heights of an edge. -/
theorem exists_forall_ne_lo_hi (M : StringPicture m) (E : ℝ) :
    ∃ ρ > 0, ∀ t ∈ Ioo (E - ρ) (E + ρ), t ≠ E → ∀ f, t ≠ M.lo f ∧ t ≠ M.hi f := by
  obtain ⟨δ, hδ, hal⟩ := M.exists_side_alive E
  refine ⟨δ ^ 2, by positivity, fun t ht hne => ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpos : 0 < E - t := by linarith
    have hv : Real.sqrt (E - t) ∈ Ioo 0 δ := by
      refine ⟨Real.sqrt_pos.2 hpos, ?_⟩
      rw [Real.sqrt_lt' hδ]
      linarith [ht.1]
    have h2 := (hal _ hv).2.2
    rw [Real.sq_sqrt hpos.le] at h2
    simpa using h2
  · have hpos : 0 < t - E := by linarith
    have hv : Real.sqrt (t - E) ∈ Ioo 0 δ := by
      refine ⟨Real.sqrt_pos.2 hpos, ?_⟩
      rw [Real.sqrt_lt' hδ]
      linarith [ht.2]
    have h2 := (hal _ hv).2.1
    rw [Real.sq_sqrt hpos.le] at h2
    simpa using h2

/-! ### Charts at the regular heights -/

/-- A point inside the slab, off the closure of the curve, whose height is not an end of the
interval of heights of an edge, is the centre of a box with a chart. -/
theorem IsMorseLike.exists_isChart_of_regular (hM : M.IsMorseLike h (fun i => ((p i : ℝ) : ℂ)))
    (hΘ : M.IsWirtingerKZ Θ) {x₀ : ℂ × ℝ} (hx₀ : x₀.2 ∈ Ioo 0 h)
    (hreg : ∀ f, x₀.2 ≠ M.lo f ∧ x₀.2 ≠ M.hi f) (hc : x₀ ∉ closure M.curve) :
    ∃ G, ∃ r > 0, M.IsChart Θ h p G (Metric.ball x₀.1 r)
      (Ioo (x₀.2 - r) (x₀.2 + r) ∩ Icc 0 h) := by
  obtain ⟨r₀, hr₀, hoff⟩ := exists_box_notMem_closure_curve hc
  obtain ⟨ρ, hρ, hρreg⟩ := M.exists_forall_ne_lo_hi x₀.2
  obtain ⟨r, hr, hr1, hr2, hr3, hr4⟩ : ∃ r > 0, r ≤ r₀ ∧ r ≤ ρ ∧ r ≤ x₀.2 ∧ r ≤ h - x₀.2 :=
    ⟨min (min r₀ ρ) (min x₀.2 (h - x₀.2)),
      lt_min (lt_min hr₀ hρ) (lt_min hx₀.1 (by linarith [hx₀.2])),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  set S : Set (ℂ × ℝ) := Metric.ball x₀.1 r ×ˢ Ioo (x₀.2 - r) (x₀.2 + r) with hS
  have hSo : IsOpen S := Metric.isOpen_ball.prod isOpen_Ioo
  have hSc : Convex ℝ S := (convex_ball _ _).prod (convex_Ioo _ _)
  have hx₀S : x₀ ∈ S := ⟨Metric.mem_ball_self hr, by linarith, by linarith⟩
  have hregS : ∀ x ∈ S, ∀ f, x.2 ≠ M.lo f ∧ x.2 ≠ M.hi f := by
    intro x hx
    by_cases he : x.2 = x₀.2
    · rw [he]
      exact hreg
    · exact hρreg x.2 ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩ he
  have hoffS : ∀ x ∈ S, ∀ f, M.Alive f x.2 → x.1 ≠ M.pos f x.2 := fun x hx =>
    ne_pos_of_notMem_closure_curve (hoff x (Metric.ball_subset_ball hr1 hx.1)
      ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩)
  have hdiff : ∀ w, ∀ x ∈ S, DifferentiableAt ℝ (M.connection Θ w) x := fun w x hx =>
    M.differentiableAt_connection hM.smooth hΘ w (hregS x hx) (hoffS x hx)
  obtain ⟨G, hG, hnil, -⟩ := exists_isPrimitiveOn (θ := M.connection Θ)
    (dθ := fun w x => fderiv ℝ (M.connection Θ w) x) hSc
    (by rw [hSo.interior_eq]; exact ⟨x₀, hx₀S⟩) hx₀S (fun x _ => M.connection_nil hΘ x)
    (fun w x hx => (hdiff w x hx).continuousAt.continuousWithinAt)
    (fun w x hx => (hdiff w x (interior_subset hx)).hasFDerivAt)
    (fun w x hx u v => M.connection_flat hM.smooth hM.pos_ne hΘ w
      (hregS x (interior_subset hx)) (hoffS x (interior_subset hx)) u v)
  have hsub : Metric.ball x₀.1 r ×ˢ (Ioo (x₀.2 - r) (x₀.2 + r) ∩ Icc 0 h) ⊆ S :=
    prod_mono_right inter_subset_left
  refine ⟨G, r, hr, hnil, fun w => (hG.continuousOn w).mono hsub,
    fun w x hx _ _ => hG.hasFDerivAt w (hSo.mem_nhds (hsub hx)), fun hh => ?_, fun h0 => ?_⟩
  · exact absurd hh.1.2 (by linarith)
  · exact absurd h0.1.1 (by linarith)

/-! ### Charts across a critical level -/

/-- Finitely many positive bounds: a positive number whose square is below a given positive
number and which is below two others. -/
theorem exists_pos_sq_lt {a δ₁ δ₂ : ℝ} (ha : 0 < a) (h₁ : 0 < δ₁) (h₂ : 0 < δ₂) :
    ∃ u > 0, u ≤ δ₁ ∧ u ≤ δ₂ ∧ u ^ 2 < a := by
  refine ⟨min (min δ₁ δ₂) (min 1 (a / 2)), lt_min (lt_min h₁ h₂) (lt_min one_pos (by linarith)),
    (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
  set u := min (min δ₁ δ₂) (min 1 (a / 2)) with hu
  have hu0 : 0 < u := lt_min (lt_min h₁ h₂) (lt_min one_pos (by linarith))
  have hu1 : u ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hu2 : u ≤ a / 2 := (min_le_right _ _).trans (min_le_right _ _)
  nlinarith

/-- A point inside the slab, off the closure of the curve, whose height is an end of the
interval of heights of an edge, is the centre of a box with a chart. -/
theorem IsMorseLike.exists_isChart_of_not_regular
    (hM : M.IsMorseLike h (fun i => ((p i : ℝ) : ℂ))) (hΘ : M.IsWirtingerKZ Θ) {x₀ : ℂ × ℝ}
    (hx₀ : x₀.2 ∈ Ioo 0 h) (hreg : ¬ ∀ f, x₀.2 ≠ M.lo f ∧ x₀.2 ≠ M.hi f)
    (hc : x₀ ∉ closure M.curve) :
    ∃ G, ∃ r > 0, M.IsChart Θ h p G (Metric.ball x₀.1 r)
      (Ioo (x₀.2 - r) (x₀.2 + r) ∩ Icc 0 h) := by
  obtain ⟨z₀, E⟩ := x₀
  simp only at hx₀ hreg ⊢
  obtain ⟨r₀, hr₀, hoff⟩ := exists_box_notMem_closure_curve hc
  simp only at hoff
  obtain ⟨ρ, hρ, hρreg⟩ := M.exists_forall_ne_lo_hi E
  obtain ⟨ψp, δp, hdp⟩ := hM.exists_sideData E (s := 1) (Or.inl rfl)
  obtain ⟨ψm, δm, hdm⟩ := hM.exists_sideData E (s := -1) (Or.inr rfl)
  obtain ⟨u₀, hu₀, hup, hum, husq⟩ := exists_pos_sq_lt
    (a := min (min r₀ ρ) (min E (h - E)))
    (lt_min (lt_min hr₀ hρ) (lt_min hx₀.1 (by linarith [hx₀.2]))) hdp.pos hdm.pos
  have hu1 : u₀ ^ 2 < r₀ := husq.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hu2 : u₀ ^ 2 < ρ := husq.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hu3 : u₀ ^ 2 < E := husq.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hu4 : u₀ ^ 2 < h - E := husq.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hsq : ∀ u ∈ Ico 0 u₀, u ^ 2 < u₀ ^ 2 := fun u hu =>
    pow_lt_pow_left₀ hu.2 hu.1 two_ne_zero
  set B : Set ℂ := Metric.ball z₀ r₀ with hB
  -- the points of the box off the level
  have hregB : ∀ x ∈ B ×ˢ (Ioo (E - u₀ ^ 2) (E + u₀ ^ 2) \ {E}),
      ∀ f, x.2 ≠ M.lo f ∧ x.2 ≠ M.hi f := fun x hx =>
    hρreg x.2 ⟨by linarith [hx.2.1.1], by linarith [hx.2.1.2]⟩ hx.2.2
  have hoffB : ∀ x ∈ B ×ˢ (Ioo (E - u₀ ^ 2) (E + u₀ ^ 2) \ {E}),
      ∀ f, M.Alive f x.2 → x.1 ≠ M.pos f x.2 := fun x hx =>
    ne_pos_of_notMem_closure_curve (hoff x hx.1
      ⟨by linarith [hx.2.1.1], by linarith [hx.2.1.2]⟩)
  -- the two sides
  have hoffm : ∀ z ∈ B, ∀ u ∈ Ico 0 u₀, (z, E + -1 * u ^ 2) ∉ closure M.curve :=
    fun z hz u hu => hoff (z, E + -1 * u ^ 2) hz
      ⟨by have := hsq u hu; simp only; nlinarith [sq_nonneg u],
        by simp only; nlinarith [sq_nonneg u]⟩
  have hoffp : ∀ z ∈ B, ∀ u ∈ Ico 0 u₀, (z, E + 1 * u ^ 2) ∉ closure M.curve :=
    fun z hz u hu => hoff (z, E + 1 * u ^ 2) hz
      ⟨by simp only; nlinarith [sq_nonneg u],
        by have := hsq u hu; simp only; nlinarith [sq_nonneg u]⟩
  obtain ⟨G, hnil, -, hGc, hGp, -⟩ := exists_primitive_box (θ := M.connection Θ)
    (dθ := fun w x => fderiv ℝ (M.connection Θ w) x)
    (θm := M.sideConnection Θ ψm (-1) E) (θp := M.sideConnection Θ ψp 1 E)
    (convex_ball z₀ r₀) Metric.isOpen_ball (Metric.mem_ball_self hr₀) hu₀ (c := E)
    (fun w x hx => (M.differentiableAt_connection hM.smooth hΘ w (hregB x hx)
      (hoffB x hx)).hasFDerivAt)
    (fun w x hx a b => M.connection_flat hM.smooth hM.pos_ne hΘ w (hregB x hx) (hoffB x hx) a b)
    (fun x hx => sideConnection_nil hΘ hdm ⟨hx.2.1, hx.2.2.trans_le hum⟩)
    (fun w => continuousOn_sideConnection hΘ hM hdm hum hoffm w)
    (fun w x hx => sideConnection_eq_pullback hM hdm ⟨hx.2.1, hx.2.2.trans_le hum⟩ w)
    (fun x hx => sideConnection_nil hΘ hdp ⟨hx.2.1, hx.2.2.trans_le hup⟩)
    (fun w => continuousOn_sideConnection hΘ hM hdp hup hoffp w)
    (fun w x hx => sideConnection_eq_pullback hM hdp ⟨hx.2.1, hx.2.2.trans_le hup⟩ w)
    (fun w z _ => by
      rw [sideConnection_comp_inl hΘ hM hdm (Or.inr ⟨rfl, hx₀.1⟩),
        sideConnection_comp_inl hΘ hM hdp (Or.inl ⟨rfl, hx₀.2⟩)])
  obtain ⟨r, hr, hr1, hr2⟩ : ∃ r > 0, r ≤ r₀ ∧ r ≤ u₀ ^ 2 :=
    ⟨min r₀ (u₀ ^ 2), lt_min hr₀ (by positivity), min_le_left _ _, min_le_right _ _⟩
  have hsub : Metric.ball z₀ r ×ˢ (Ioo (E - r) (E + r) ∩ Icc 0 h) ⊆
      B ×ˢ Ioo (E - u₀ ^ 2) (E + u₀ ^ 2) :=
    prod_mono (Metric.ball_subset_ball hr1) fun t ht =>
      ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩
  have hopen : IsOpen (B ×ˢ (Ioo (E - u₀ ^ 2) (E + u₀ ^ 2) \ {E})) :=
    Metric.isOpen_ball.prod (isOpen_Ioo.sdiff isClosed_singleton)
  refine ⟨G, r, hr, hnil, fun w => (hGc w).mono hsub, fun w x hx _ hxreg => ?_, fun hh => ?_,
    fun h0 => ?_⟩
  · have hxE : x.2 ≠ E := fun he => hreg (he ▸ hxreg)
    exact hGp.hasFDerivAt w (hopen.mem_nhds ⟨(hsub hx).1, (hsub hx).2, hxE⟩)
  · exact absurd hh.1.2 (by linarith)
  · exact absurd h0.1.1 (by linarith)

/-! ### Charts at the two faces -/

/-- On one side of a level, around a point of the level off the closure of the curve, the
connection has a primitive with continuous coefficients up to the level, whose restriction to
the level solves the equation of the connection form on the level. -/
theorem IsMorseLike.exists_primitive_side {q : Fin m → ℂ} (hM : M.IsMorseLike h q)
    (hΘ : M.IsWirtingerKZ Θ) {σ E : ℝ} (hs : (σ = 1 ∧ E < h) ∨ (σ = -1 ∧ 0 < E)) {z₀ : ℂ}
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hoff : ∀ x : ℂ × ℝ, x.1 ∈ Metric.ball z₀ r₀ → x.2 ∈ Ioo (E - r₀) (E + r₀) →
      x ∉ closure M.curve) :
    ∃ (G : List (Fin m) → ℂ × ℝ → ℂ) (u₀ : ℝ), 0 < u₀ ∧ u₀ ^ 2 < r₀ ∧ (∀ x, G [] x = 1) ∧
      (∀ w, ContinuousOn (G w)
        (Metric.ball z₀ r₀ ×ˢ {t | 0 ≤ σ * (t - E) ∧ σ * (t - E) < u₀ ^ 2})) ∧
      IsPrimitiveOn (M.connection Θ) G
        (Metric.ball z₀ r₀ ×ˢ {t | 0 < σ * (t - E) ∧ σ * (t - E) < u₀ ^ 2}) ∧
      IsPrimitiveOn (M.sliceConnection Θ E) (fun w z => G w (z, E)) (Metric.ball z₀ r₀) := by
  have hσ : σ = 1 ∨ σ = -1 := hs.imp And.left And.left
  have hσσ : σ * σ = 1 := by
    rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨ψ, δ, hd⟩ := hM.exists_sideData E hσ
  obtain ⟨u₀, hu₀, hle, -, husq⟩ := exists_pos_sq_lt hr₀ hd.pos hd.pos
  have hsq : ∀ u ∈ Ico 0 u₀, u ^ 2 < u₀ ^ 2 := fun u hu =>
    pow_lt_pow_left₀ hu.2 hu.1 two_ne_zero
  have hoff' : ∀ z ∈ Metric.ball z₀ r₀, ∀ u ∈ Ico 0 u₀, (z, E + σ * u ^ 2) ∉ closure M.curve := by
    intro z hz u hu
    refine hoff (z, E + σ * u ^ 2) hz ?_
    have := hsq u hu
    rcases hσ with rfl | rfl
    · exact ⟨by simp only; nlinarith [sq_nonneg u], by simp only; nlinarith [sq_nonneg u]⟩
    · exact ⟨by simp only; nlinarith [sq_nonneg u], by simp only; nlinarith [sq_nonneg u]⟩
  have hreg : ∀ x ∈ Metric.ball z₀ r₀ ×ˢ Ioo 0 u₀,
      ∀ f, (halfChart σ E x).2 ≠ M.lo f ∧ (halfChart σ E x).2 ≠ M.hi f := fun x hx =>
    hd.regular x.2 ⟨hx.2.1, hx.2.2.trans_le hle⟩
  have hne : ∀ x ∈ Metric.ball z₀ r₀ ×ˢ Ioo 0 u₀,
      ∀ f, M.Alive f (halfChart σ E x).2 → (halfChart σ E x).1 ≠ M.pos f (halfChart σ E x).2 :=
    fun x hx => ne_pos_of_notMem_closure_curve (hoff' x.1 hx.1 x.2 ⟨hx.2.1.le, hx.2.2⟩)
  obtain ⟨G, hnil, -, hGc, hGp, hGs⟩ := exists_primitive_halfBox (θ := M.connection Θ)
    (dθ := fun w x => fderiv ℝ (M.connection Θ w) x) (θ' := M.sideConnection Θ ψ σ E)
    (convex_ball z₀ r₀) Metric.isOpen_ball (Metric.mem_ball_self hr₀) hu₀ hσσ (c := E)
    (fun w x hx => (M.differentiableAt_connection hM.smooth hΘ w (hreg x hx)
      (hne x hx)).hasFDerivAt)
    (fun w x hx a b => M.connection_flat hM.smooth hM.pos_ne hΘ w (hreg x hx) (hne x hx) a b)
    (fun x hx => sideConnection_nil hΘ hd ⟨hx.2.1, hx.2.2.trans_le hle⟩)
    (fun w => continuousOn_sideConnection hΘ hM hd hle hoff' w)
    (fun w x hx => sideConnection_eq_pullback hM hd ⟨hx.2.1, hx.2.2.trans_le hle⟩ w)
  exact ⟨G, u₀, hu₀, husq, hnil, hGc, hGp,
    hGs.congr (fun w z _ => (sideConnection_comp_inl hΘ hM hd hs w z).symm) fun _ _ _ => rfl⟩

/-- A point of the top face off the closure of the curve is the centre of a box with a chart. -/
theorem IsMorseLike.exists_isChart_top (hM : M.IsMorseLike h (fun i => ((p i : ℝ) : ℂ)))
    (hΘ : M.IsWirtingerKZ Θ) (hh : 0 < h) {z₀ : ℂ} (hc : (z₀, h) ∉ closure M.curve) :
    ∃ G, ∃ r > 0, M.IsChart Θ h p G (Metric.ball z₀ r) (Ioo (h - r) (h + r) ∩ Icc 0 h) := by
  obtain ⟨r₁, hr₁, hoff₁⟩ := exists_box_notMem_closure_curve hc
  simp only at hoff₁
  obtain ⟨r₀, hr₀, hr₀1, hr₀2⟩ : ∃ r₀ > 0, r₀ ≤ r₁ ∧ r₀ ≤ h :=
    ⟨min r₁ h, lt_min hr₁ hh, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨G, u₀, hu₀, husq, hnil, hGc, hGp, hGs⟩ := hM.exists_primitive_side hΘ
    (σ := -1) (E := h) (Or.inr ⟨rfl, hh⟩) (z₀ := z₀) hr₀ fun x hx1 hx2 =>
      hoff₁ x (Metric.ball_subset_ball hr₀1 hx1) ⟨by linarith [hx2.1], by linarith [hx2.2]⟩
  have hr : 0 < u₀ ^ 2 := by positivity
  have hB : Metric.ball z₀ (u₀ ^ 2) ⊆ Metric.ball z₀ r₀ := Metric.ball_subset_ball husq.le
  have hopen : IsOpen (Metric.ball z₀ r₀ ×ˢ {t : ℝ | 0 < -1 * (t - h) ∧ -1 * (t - h) < u₀ ^ 2}) :=
    Metric.isOpen_ball.prod ((isOpen_Ioo (a := (0 : ℝ)) (b := u₀ ^ 2)).preimage
      (by fun_prop : Continuous fun t : ℝ => -1 * (t - h)))
  refine ⟨G, u₀ ^ 2, hr, hnil, fun w => (hGc w).mono (prod_mono hB fun t ht => ?_),
    fun w x hx hx2 _ => hGp.hasFDerivAt w (hopen.mem_nhds ⟨hB hx.1, ?_, ?_⟩), fun _ => ?_,
    fun h0 => ?_⟩
  · exact ⟨by linarith [ht.2.2], by linarith [ht.1.1]⟩
  · show 0 < -1 * (x.2 - h)
    linarith [hx2.2]
  · show -1 * (x.2 - h) < u₀ ^ 2
    linarith [hx.2.1.1]
  · exact (hGs.congr (fun w z _ => (sliceConnection_top hΘ hM w z).symm)
      fun _ _ _ => rfl).mono hB
  · exact absurd h0.1.1 (by linarith)

/-- A point of the bottom face off the closure of the curve is the centre of a box with a
chart. -/
theorem IsMorseLike.exists_isChart_bottom (hM : M.IsMorseLike h (fun i => ((p i : ℝ) : ℂ)))
    (hΘ : M.IsWirtingerKZ Θ) (hh : 0 < h) {z₀ : ℂ} (hc : (z₀, (0 : ℝ)) ∉ closure M.curve) :
    ∃ G, ∃ r > 0, M.IsChart Θ h p G (Metric.ball z₀ r) (Ioo (0 - r) (0 + r) ∩ Icc 0 h) := by
  obtain ⟨r₁, hr₁, hoff₁⟩ := exists_box_notMem_closure_curve hc
  simp only at hoff₁
  obtain ⟨r₀, hr₀, hr₀1, hr₀2⟩ : ∃ r₀ > 0, r₀ ≤ r₁ ∧ r₀ ≤ h :=
    ⟨min r₁ h, lt_min hr₁ hh, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨G, u₀, hu₀, husq, hnil, hGc, hGp, hGs⟩ := hM.exists_primitive_side hΘ
    (σ := 1) (E := 0) (Or.inl ⟨rfl, hh⟩) (z₀ := z₀) hr₀ fun x hx1 hx2 =>
      hoff₁ x (Metric.ball_subset_ball hr₀1 hx1) ⟨by linarith [hx2.1], by linarith [hx2.2]⟩
  have hr : 0 < u₀ ^ 2 := by positivity
  have hB : Metric.ball z₀ (u₀ ^ 2) ⊆ Metric.ball z₀ r₀ := Metric.ball_subset_ball husq.le
  have hopen : IsOpen (Metric.ball z₀ r₀ ×ˢ {t : ℝ | 0 < 1 * (t - 0) ∧ 1 * (t - 0) < u₀ ^ 2}) :=
    Metric.isOpen_ball.prod ((isOpen_Ioo (a := (0 : ℝ)) (b := u₀ ^ 2)).preimage
      (by fun_prop : Continuous fun t : ℝ => 1 * (t - 0)))
  refine ⟨G, u₀ ^ 2, hr, hnil, fun w => (hGc w).mono (prod_mono hB fun t ht => ?_),
    fun w x hx hx2 _ => hGp.hasFDerivAt w (hopen.mem_nhds ⟨hB hx.1, ?_, ?_⟩), fun hh' => ?_,
    fun _ => ?_⟩
  · exact ⟨by linarith [ht.2.1], by linarith [ht.1.2]⟩
  · show 0 < 1 * (x.2 - 0)
    linarith [hx2.1]
  · show 1 * (x.2 - 0) < u₀ ^ 2
    linarith [hx.2.1.2]
  · exact absurd hh'.1.2 (by linarith)
  · exact (hGs.congr (fun w z _ => (sliceConnection_bottom hM w z).symm)
      fun _ _ _ => rfl).mono hB

/-! ### The atlas -/

/-- **Charts of the connection of a Wirtinger–KZ family.**  Let `Θ` solve the Wirtinger–KZ
system of the picture `M` of a Morse string link in a slab of height `h`.  Every point of the
slab off the closure of the curve of `M` is the centre of a box on which the connection of `Θ`
has a chart. -/
theorem IsMorseLike.exists_isChart (hM : M.IsMorseLike h (fun i => ((p i : ℝ) : ℂ)))
    (hΘ : M.IsWirtingerKZ Θ) (hh : 0 < h) {x₀ : ℂ × ℝ} (hx₀ : x₀.2 ∈ Icc 0 h)
    (hc : x₀ ∉ closure M.curve) :
    ∃ G, ∃ r > 0, M.IsChart Θ h p G (Metric.ball x₀.1 r)
      (Ioo (x₀.2 - r) (x₀.2 + r) ∩ Icc 0 h) := by
  rcases hx₀.1.eq_or_lt with h0 | h0
  · obtain ⟨z₀, E⟩ := x₀
    simp only at h0 ⊢
    subst h0
    exact hM.exists_isChart_bottom hΘ hh hc
  rcases hx₀.2.eq_or_lt with h1 | h1
  · obtain ⟨z₀, E⟩ := x₀
    simp only at h1 ⊢
    subst h1
    exact hM.exists_isChart_top hΘ hh hc
  by_cases hreg : ∀ f, x₀.2 ≠ M.lo f ∧ x₀.2 ≠ M.hi f
  · exact hM.exists_isChart_of_regular hΘ ⟨h0, h1⟩ hreg hc
  · exact hM.exists_isChart_of_not_regular hΘ ⟨h0, h1⟩ hreg hc

end StringPicture

end Milnor

end Kontsevich

end
