/-
Charts of the connection of a string picture form a system of local primitives.
-/
import Canon.Lemmas.Analysis.NilpotentHalfBox
import Canon.Lemmas.Kontsevich.Milnor.ConnectionChart
import Canon.Lemmas.Kontsevich.Milnor.SeriesCoeff

/-!
# Charts of the connection form a system of local primitives

Two charts (`StringPicture.IsChart`) of the connection of a solution of the Wirtinger–KZ system
differ, near every common point, by a constant left factor: this is the uniqueness of the
primitives of a nilpotent connection on a box across a singular level
(`NilpotentConnection.eq_leftMul_box`), applied to a box around the point so small that its
only height which may be a face of the slab or an end of an edge is the height of the point.

Hence an atlas of charts around the points of the complement of a string link is a system of
local primitives (`Topology.LocalPrimitives`) with values in the units of the completed free
algebra, which has a holonomy along every path.

## Main results

* `StringPicture.IsChart.exists_eq_wordMul`: two charts that differ by a constant left factor
  at a point differ by the same factor near the point.
* `exists_localPrimitives`: the system of local primitives of an atlas of charts.
-/

open Set NilpotentConnection GradedCompletion

noncomputable section

namespace Kontsevich

namespace Milnor

open TangleB

variable {m : ℕ}

namespace StringPicture

variable {M : StringPicture m} {Θ : Fin M.c → ℝ → List (Fin m) → ℂ} {p : Fin m → ℝ}

/-- Two charts of the connection of a solution of the Wirtinger–KZ system, on boxes whose
heights are the heights of the slab in an open interval: if the second is the product of a
constant series `a` and the first at a common point `x`, then it is so on a box around `x`. -/
theorem IsChart.exists_eq_wordMul {h : ℝ} (hΘ : M.IsWirtingerKZ Θ) (hh : 0 < h)
    {G G' : List (Fin m) → ℂ × ℝ → ℂ} {B B' : Set ℂ} {J J' : Set ℝ}
    (hG : M.IsChart Θ h p G B J) (hG' : M.IsChart Θ h p G' B' J') (hB : IsOpen B)
    (hB' : IsOpen B') {l u l' u' : ℝ} (hJ : J = Ioo l u ∩ Icc 0 h)
    (hJ' : J' = Ioo l' u' ∩ Icc 0 h) {x : ℂ × ℝ} (hx : x ∈ B ×ˢ J) (hx' : x ∈ B' ×ˢ J')
    (a : List (Fin m) → ℂ) (ha : ∀ w, G' w x = wordMul a (fun v => G v x) w) :
    ∃ ρ > 0, ∀ y ∈ Metric.ball x.1 ρ ×ˢ (Ioo (x.2 - ρ) (x.2 + ρ) ∩ Icc 0 h), ∀ w,
      G' w y = wordMul a (fun v => G v y) w := by
  subst hJ hJ'
  obtain ⟨hxB, hxlu, hx0h⟩ := hx
  obtain ⟨hxB', hxlu', -⟩ := hx'
  -- a ball inside the two plane domains
  obtain ⟨ρ₁, hρ₁, hρ₁B⟩ := Metric.isOpen_iff.1 hB x.1 hxB
  obtain ⟨ρ₂, hρ₂, hρ₂B⟩ := Metric.isOpen_iff.1 hB' x.1 hxB'
  -- an interval that contains no face of the slab and no end of an edge other than `x.2`
  have hfin : (({0, h} ∪ (range M.lo ∪ range M.hi)) \ {x.2} : Set ℝ).Finite :=
    (((finite_singleton h).insert 0).union ((finite_range _).union (finite_range _))).subset
      sdiff_subset
  obtain ⟨ρ₃, hρ₃, hρ₃S⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl x.2
    (fun hc => hc.2 rfl)
  set ρ := min (min ρ₁ ρ₂) (min ρ₃ (min (min (x.2 - l) (u - x.2)) (min (x.2 - l') (u' - x.2))))
    with hρdef
  have hρ : 0 < ρ := by
    simp only [hρdef, lt_min_iff, sub_pos]
    exact ⟨⟨hρ₁, hρ₂⟩, hρ₃, ⟨hxlu.1, hxlu.2⟩, hxlu'.1, hxlu'.2⟩
  have hρle₁ : ρ ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hρle₂ : ρ ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hρle₃ : ρ ≤ ρ₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hρl : ρ ≤ x.2 - l :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hρu : ρ ≤ u - x.2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hρl' : ρ ≤ x.2 - l' :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρu' : ρ ≤ u' - x.2 :=
    (min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨ρ, hρ, ?_⟩
  set B₀ : Set ℂ := Metric.ball x.1 ρ with hB₀
  set J₀ : Set ℝ := Ioo (x.2 - ρ) (x.2 + ρ) ∩ Icc 0 h with hJ₀
  have hB₀B : B₀ ⊆ B := (Metric.ball_subset_ball hρle₁).trans hρ₁B
  have hB₀B' : B₀ ⊆ B' := (Metric.ball_subset_ball hρle₂).trans hρ₂B
  have hJ₀J : J₀ ⊆ Ioo l u ∩ Icc 0 h := fun t ht =>
    ⟨⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩, ht.2⟩
  have hJ₀J' : J₀ ⊆ Ioo l' u' ∩ Icc 0 h := fun t ht =>
    ⟨⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩, ht.2⟩
  have hcJ : x.2 ∈ J₀ := ⟨⟨by linarith, by linarith⟩, hx0h⟩
  -- the heights of the box other than `x.2` are regular heights inside the slab
  have hreg : ∀ t ∈ J₀ \ {x.2}, t ∈ Ioo 0 h ∧ ∀ f, t ≠ M.lo f ∧ t ≠ M.hi f := by
    intro t ht
    have htball : t ∈ Metric.ball x.2 ρ₃ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1.1.1, ht.1.1.2]
    have hnot : ∀ s : ℝ, s ∈ ({0, h} ∪ (range M.lo ∪ range M.hi) : Set ℝ) → t ≠ s := by
      intro s hs hts
      exact hρ₃S htball ⟨hts ▸ hs, ht.2⟩
    refine ⟨⟨lt_of_le_of_ne ht.1.2.1 fun h0 => hnot 0 (Or.inl (Or.inl rfl)) h0.symm,
      lt_of_le_of_ne ht.1.2.2 fun h1 => hnot h (Or.inl (Or.inr rfl)) h1⟩, fun f => ⟨?_, ?_⟩⟩
    · exact hnot _ (Or.inr (Or.inl (mem_range_self f)))
    · exact hnot _ (Or.inr (Or.inr (mem_range_self f)))
  have hJ₀' : ∃ t ∈ J₀, t ≠ x.2 := by
    rcases lt_or_eq_of_le hx0h.2 with hlt | heq
    · refine ⟨min (x.2 + ρ / 2) h, ⟨⟨?_, ?_⟩, ?_, min_le_right _ _⟩, ?_⟩
      · exact lt_min (by linarith) (by linarith)
      · exact (min_le_left _ _).trans_lt (by linarith)
      · exact le_min (by linarith [hx0h.1]) hh.le
      · exact (lt_min (by linarith) hlt).ne'
    · refine ⟨max (x.2 - ρ / 2) 0, ⟨⟨?_, ?_⟩, le_max_right _ _, ?_⟩, ?_⟩
      · exact lt_max_of_lt_left (by linarith)
      · exact max_lt (by linarith) (by linarith)
      · exact max_le (by linarith) hh.le
      · exact (max_lt (by linarith) (by linarith)).ne
  have hP : ∀ {G₁ : List (Fin m) → ℂ × ℝ → ℂ} {B₁ : Set ℂ} {J₁ : Set ℝ},
      M.IsChart Θ h p G₁ B₁ J₁ → B₀ ⊆ B₁ → J₀ ⊆ J₁ →
        IsPrimitiveOn (M.connection Θ) G₁ (B₀ ×ˢ (J₀ \ {x.2})) := by
    intro G₁ B₁ J₁ hG₁ hB₁ hJ₁ w y hy
    exact (hG₁.hasFDerivAt w y ⟨hB₁ hy.1, hJ₁ hy.2.1⟩ (hreg y.2 hy.2).1
      (hreg y.2 hy.2).2).hasFDerivWithinAt
  intro y hy w
  exact eq_leftMul_box (convex_ball x.1 ρ) (ordConnected_Ioo.inter ordConnected_Icc) hcJ hJ₀'
    (fun y _ => M.connection_nil hΘ y) (hP hG hB₀B hJ₀J) (hP hG' hB₀B' hJ₀J')
    (fun v => (hG.continuousOn v).mono (prod_mono hB₀B hJ₀J))
    (fun v => (hG'.continuousOn v).mono (prod_mono hB₀B' hJ₀J'))
    (x₁ := x) ⟨Metric.mem_ball_self hρ, hcJ⟩ a ha w hy

end StringPicture

/-- **The system of local primitives of an atlas of charts.**  Suppose that around every point of
the complement of a string link there is a chart of the connection of a solution of the
Wirtinger–KZ system, on the box of some radius around the point.  Then the charts form a system
of local primitives on the complement, indexed by its points, with values in the units of the
completed free algebra: the open set of a point is its box, and the coefficients of the local
primitive are those of the chart. -/
theorem exists_localPrimitives {M : StringPicture m} {Θ : Fin M.c → ℝ → List (Fin m) → ℂ}
    {T : TangleB m 0} {p : Fin m → ℝ} (hΘ : M.IsWirtingerKZ Θ)
    (hatlas : ∀ q : T.complement, ∃ G, ∃ r > 0, M.IsChart Θ T.height p G
      (Metric.ball (planeLevel q).1 r)
      (Ioo ((planeLevel q).2 - r) ((planeLevel q).2 + r) ∩ Icc 0 T.height)) :
    ∃ c : Topology.LocalPrimitives ↥T.complement ↥T.complement
        (GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m)))ˣ,
      ∀ a : T.complement, ∃ G, ∃ r > 0,
        M.IsChart Θ T.height p G (Metric.ball (planeLevel a).1 r)
          (Ioo ((planeLevel a).2 - r) ((planeLevel a).2 + r) ∩ Icc 0 T.height) ∧
        c.U a = {q : T.complement | planeLevel q ∈ Metric.ball (planeLevel a).1 r ×ˢ
          (Ioo ((planeLevel a).2 - r) ((planeLevel a).2 + r) ∩ Icc 0 T.height)} ∧
        ∀ (q : T.complement) (w : List (Fin m)),
          FreeAlgebra.wordCoeff ℂ w
            (c.g a q : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))) =
              G w (planeLevel q) := by
  choose G r hr hG using hatlas
  -- the series of a chart at a point is a unit
  have hunit : ∀ a q : T.complement, IsUnit (ofSeriesCoeff fun w => G a w (planeLevel q)) :=
    fun a q => FreeAlgebra.isUnit_of_wordCoeffL_one (by
      have h1 := congrFun (seriesCoeff_ofSeriesCoeff fun w => G a w (planeLevel q)) []
      rw [(hG a).nil] at h1
      exact h1)
  have hcoeff : ∀ a q : T.complement,
      seriesCoeff ((hunit a q).unit : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))) =
        fun w => G a w (planeLevel q) := fun a q => by
    rw [IsUnit.unit_spec]
    exact seriesCoeff_ofSeriesCoeff _
  -- the heights of the points of the complement are heights of the slab
  have hmem : ∀ q : T.complement, (planeLevel q).2 ∈ Icc 0 T.height := fun q => q.2.1.2.2
  have hcont : Continuous fun q : T.complement => planeLevel q :=
    continuous_planeLevel.comp continuous_subtype_val
  have hopen : ∀ (z : ℂ) (t ρ : ℝ), IsOpen {q : T.complement |
      planeLevel q ∈ Metric.ball z ρ ×ˢ (Ioo (t - ρ) (t + ρ) ∩ Icc 0 T.height)} := by
    intro z t ρ
    have e : {q : T.complement |
        planeLevel q ∈ Metric.ball z ρ ×ˢ (Ioo (t - ρ) (t + ρ) ∩ Icc 0 T.height)} =
        (fun q : T.complement => planeLevel q) ⁻¹' (Metric.ball z ρ ×ˢ Ioo (t - ρ) (t + ρ)) := by
      ext q
      exact ⟨fun hq => ⟨hq.1, hq.2.1⟩, fun hq => ⟨hq.1, hq.2, hmem q⟩⟩
    rw [e]
    exact (Metric.isOpen_ball.prod isOpen_Ioo).preimage hcont
  refine ⟨{
    U := fun a => {q | planeLevel q ∈ Metric.ball (planeLevel a).1 (r a) ×ˢ
      (Ioo ((planeLevel a).2 - r a) ((planeLevel a).2 + r a) ∩ Icc 0 T.height)}
    g := fun a q => (hunit a q).unit
    isOpen_U := fun a => hopen _ _ _
    exists_mem_U := fun x => ⟨x, Metric.mem_ball_self (hr x),
      ⟨by linarith [hr x], by linarith [hr x]⟩, hmem x⟩
    eventually_eq := ?_ }, fun a => ⟨G a, r a, hr a, hG a, rfl, fun q w => congrFun (hcoeff a q) w⟩⟩
  intro a b x hxa hxb
  set k : (GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m)))ˣ :=
    (hunit b x).unit * ((hunit a x).unit)⁻¹ with hk
  have hkx : (hunit b x).unit = k * (hunit a x).unit := by
    rw [hk, inv_mul_cancel_right]
  have ha : ∀ w, G b w (planeLevel x) =
      wordMul (seriesCoeff (k : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))))
        (fun v => G a v (planeLevel x)) w := by
    intro w
    have h1 := congrArg (fun u : (GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m)))ˣ =>
      seriesCoeff (u : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m)))) hkx
    simp only [Units.val_mul, seriesCoeff_mul, hcoeff] at h1
    exact congrFun h1 w
  obtain ⟨ρ, hρ, hρeq⟩ := (hG a).exists_eq_wordMul hΘ T.height_pos (hG b) Metric.isOpen_ball
    Metric.isOpen_ball rfl rfl hxa hxb _ ha
  refine ⟨{y : T.complement | planeLevel y ∈ Metric.ball (planeLevel x).1 ρ ×ˢ
      (Ioo ((planeLevel x).2 - ρ) ((planeLevel x).2 + ρ) ∩ Icc 0 T.height)},
    (hopen _ _ _).mem_nhds ⟨Metric.mem_ball_self hρ, ⟨by linarith, by linarith⟩, hmem x⟩, ?_⟩
  intro y hy _ _
  have hky : (hunit b y).unit = k * (hunit a y).unit := by
    refine Units.ext (seriesCoeff_injective ?_)
    rw [Units.val_mul, seriesCoeff_mul, hcoeff, hcoeff]
    exact funext fun w => hρeq (planeLevel y) hy w
  change (hunit b y).unit * ((hunit a y).unit)⁻¹ = k
  rw [hky, mul_inv_cancel_right]

end Milnor

end Kontsevich

end
