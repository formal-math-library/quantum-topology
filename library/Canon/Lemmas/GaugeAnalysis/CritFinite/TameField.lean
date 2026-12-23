/-
The weight field of a cylinder datum at a connection, and the gradient as its push forward.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.TameFieldWide
import Canon.Lemmas.GaugeAnalysis.CritFinite.TameWeight
import Canon.Lemmas.GaugeAnalysis.WebEvalDerivative

/-!
# The weight field of a cylinder datum

The carried weights of all holonomy families of a datum at one connection agree, so they form one
field along each solid torus, skew, covariant and smooth.  With one cut of the time axis, fixed by
the datum, the derivative of its cylinder function pairs the direction with this field.

## Main definitions

* `GaugeAnalysis.carriedField`: the field.

## Main results

* `GaugeAnalysis.carriedField_eq_weight`: it agrees with every family.
* `GaugeAnalysis.hasDerivAt_eval_carriedField`: the derivative of the cylinder function.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb InstantonWeb.FlatModel FarTopology.Excision MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

attribute [local instance] starModule_quaternion_real

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S}

/-- The pairing only sees the weight in the regular frames over the point. -/
theorem loopPairing_congr {c : ℝ → M} {Φ Φ' : A.Index → Coord n → End3} {b : FrameOneForm A}
    {t : ℝ} (h : ∀ i x, A.IsRegularPoint i x → A.chart i x = c t → Φ i x = Φ' i x) :
    loopPairing c Φ b t = loopPairing c Φ' b t := by
  simp only [loopPairing]
  split_ifs with hex
  · obtain ⟨-, hl⟩ := hex.choose_spec.choose_spec
    rw [h _ _ hl.self_of_nhds.1 hl.self_of_nhds.2]
  · rfl

variable [IsManifold I ∞ M] {P : BifoldBundle A} {D : CylinderDatum A U w}
  {L : SpinLift P (U \ (S ∪ w))}

namespace HolonomyFamily

variable {Z Z' : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Z']
  [NormedSpace ℝ Z'] {Bf : Z → FrameOneForm A} {Bf' : Z' → FrameOneForm A} {z₀ : Z} {z₀' : Z'}
  {y₀ y₀' : EuclideanSpace ℝ (Fin 2)} (h : HolonomyFamily D L Bf z₀ y₀)
  (h' : HolonomyFamily D L Bf' z₀' y₀')

/-- **The weight of a family in any base frame**: the holonomies read in another frame over the
start of the loops and the transport normalised there give the same carried weight. -/
theorem weight_eq_carriedWeight (k : Fin D.l) {z : Z} (hB : P.IsConnection (Bf z)) {t : ℝ}
    {y : EuclideanSpace ℝ (Fin 2)} (hz : (z, y) ∈ h.dom) {a b : ℝ} (h0 : (0 : ℝ) ∈ Icc a b)
    (ht : t ∈ Icc h.a h.b) (ht' : t ∈ Icc a b) {o : A.Index × Set (Coord n)} {x₀ : Coord n}
    (hr' : A.IsRegularPoint o.1 x₀)
    (ho : (∃ j, D.marked j = true) → o ∈ L.pieces ∧ x₀ ∈ o.2)
    (hc' : ∀ j, A.chart o.1 x₀ = D.q j 0 y) {p : (Fin D.l → ℍ[ℝ]) × (Fin D.l → End3)}
    (hg : ∀ j, (D.marked j = true → IsSpinHolonomy L (Bf z) (fun r => D.q j r y) o x₀ (p.1 j)) ∧
      (D.marked j = false → p.1 j = 1))
    (hH : ∀ j, IsHolonomy P (Bf z) (fun r => D.q j r y) o.1 x₀ (p.2 j))
    {u : ℝ → A.Index → Coord n → End3}
    (hu' : (rotationFrames P).IsTransport (formPotential (Bf z)) (fun r => D.q k r y) a b u)
    (hu1 : u 0 o.1 x₀ = 1) {i : A.Index} {x : Coord n} (hx : A.IsRegularPoint i x)
    (hix : A.chart i x = D.q k t y) :
    carriedWeight (u t) (loopWeight D k p) i x = h.weight k z (t, y) i x := by
  have hy : ‖y‖ ≤ 1 := (h.norm_lt _ hz).le
  have hr := h.regular_base _ hz
  have hc := h.chart_base _ hz
  set T := P.transition h.piece.1 o.1 (h.base y) x₀ with hTdef
  have hcc : A.chart h.piece.1 (h.base y) = A.chart o.1 x₀ := (hc k).trans (hc' k).symm
  have hT := P.isRotation h.piece.1 o.1 _ _ hr hr' hcc
  obtain ⟨s, hs, hsm⟩ : ∃ s, LiftsRotation s T ∧ ((∃ k, D.marked k = true) →
      s = L.lift h.piece o (h.base y) x₀) := by
    by_cases hm : ∃ k, D.marked k = true
    · exact ⟨_, L.liftsRotation _ (h.piece_mem _ hz hm).1 _ (ho hm).1 _
        (h.piece_mem _ hz hm).2 _ (ho hm).2 hcc, fun _ => rfl⟩
    · obtain ⟨s, hs⟩ := ParallelFrame.exists_lifts hT
      exact ⟨s, hs, fun h => absurd h hm⟩
  have hpair : p =
      (fun j => s * (h.pair (z, y)).1 j * star s, fun j => T * (h.pair (z, y)).2 j * star T) := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · cases hm : D.marked j
      · simp [pair, (h.isSpin j _ hz).2 hm, (hg j).2 hm, (ParallelFrame.unit_mul_star hs.1).1]
      · simp only [pair, hsm ⟨j, hm⟩]
        exact isSpinHolonomy_eq_conj D L hB hm hy (h.piece_mem _ hz ⟨j, hm⟩).1 (ho ⟨j, hm⟩).1
          (h.piece_mem _ hz ⟨j, hm⟩).2 (ho ⟨j, hm⟩).2 (hc j) (hc' j)
          ((h.isSpin j _ hz).1 hm) ((hg j).1 hm)
    · exact isHolonomy_eq_conj D hB j hy hr hr' (hc j) (hc' j) (h.isHolonomy_rot j hz) (hH j)
  -- the transports
  have hu := ((h.isFamily k).1 _ hz).1.mono (le_max_left h.a a) (min_le_left h.b b)
  have hu'' := hu'.mono (le_max_right h.a a) (min_le_right h.b b)
  have h0' : (0 : ℝ) ∈ Icc (max h.a a) (min h.b b) :=
    ⟨max_le h.a_neg.le h0.1, le_min (Real.two_pi_pos.trans h.lt_b).le h0.2⟩
  have hu0 : h.transport k (z, y) 0 o.1 x₀ = T := by
    rw [hu.1 0 h0' h.piece.1 o.1 _ hr _ hr' (hc k) (hc' k), h.transport_base k _ hz, mul_one]
    rfl
  have hut : h.transport k (z, y) t i x = u t i x * T := by
    rw [hu''.eq_mul hu (isPotential_formPotential hB) (contMDiff_loop D k y)
      (fun r _ => exists_isRegularPoint A (D.regular_q k r y hy)) h0'
      (⟨max_le ht.1 ht'.1, le_min ht.2 ht'.2⟩ : t ∈ Icc (max h.a a) (min h.b b))
      hr' hx (hc' k) hix (by rw [hu1, star_one, one_mul]), hu1, star_one, one_mul, hu0]
  simp only [weight, carriedWeight, hpair, hut]
  rw [← conjHolonomy_apply s T (h.pair (z, y)), loopWeight_conj D k hs]
  simp only [star_mul, mul_assoc]

/-- **The weights of two families at one connection and point agree.** -/
theorem weight_eq_weight (k : Fin D.l) {z : Z} {z' : Z'} (hzz : Bf' z' = Bf z)
    (hB : P.IsConnection (Bf z)) {p : ℝ × EuclideanSpace ℝ (Fin 2)} (hz : (z, p.2) ∈ h.dom)
    (hz' : (z', p.2) ∈ h'.dom) (ht : p.1 ∈ Icc h.a h.b) (ht' : p.1 ∈ Icc h'.a h'.b)
    {i : A.Index} {x : Coord n} (hx : A.IsRegularPoint i x)
    (hix : A.chart i x = D.q k p.1 p.2) : h'.weight k z' p i x = h.weight k z p i x :=
  h.weight_eq_carriedWeight k hB hz ⟨h'.a_neg.le, (Real.two_pi_pos.trans h'.lt_b).le⟩ ht ht'
    (h'.regular_base _ hz') (h'.piece_mem _ hz') (h'.chart_base _ hz')
    (p := h'.pair (z', p.2)) (fun j => by rw [← hzz]; exact h'.isSpin j _ hz')
    (fun j => by rw [← hzz]; exact h'.isHolonomy_rot j hz')
    (by rw [← hzz]; exact ((h'.isFamily k).1 _ hz').1) (h'.transport_base k _ hz') hx hix

end HolonomyFamily

variable (D) (L) (B : FrameOneForm A)

open Classical in
/-- The weight of the `k`-th loop of a datum at a connection, carried to each point of the torus
over the open disc; `0` where there is no family of transports. -/
def carriedField (k : Fin D.l) (p : ℝ × EuclideanSpace ℝ (Fin 2)) (i : A.Index) (x : Coord n) :
    End3 :=
  if hex : ∃ y₀, ∃ h : HolonomyFamily D L (fun _ : ℝ => B) 0 y₀,
      ((0 : ℝ), p.2) ∈ h.dom ∧ p.1 ∈ Icc h.a h.b then
    hex.choose_spec.choose.weight k 0 p i x
  else 0

/-- The field is skew. -/
theorem star_carriedField (k : Fin D.l) (p : ℝ × EuclideanSpace ℝ (Fin 2)) (i : A.Index)
    (x : Coord n) : star (carriedField D L B k p i x) = -carriedField D L B k p i x := by
  rw [carriedField]
  split_ifs
  · exact HolonomyFamily.star_weight _ _ _ _ _ _
  · simp

variable {D L B}

/-- **The field is the weight of any family at the connection.** -/
theorem carriedField_eq_weight {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {Bf : Z → FrameOneForm A} {z₀ : Z} {y₀ : EuclideanSpace ℝ (Fin 2)}
    (h : HolonomyFamily D L Bf z₀ y₀) (k : Fin D.l) {z : Z} (hzB : Bf z = B)
    (hB : P.IsConnection B) {p : ℝ × EuclideanSpace ℝ (Fin 2)} (hz : (z, p.2) ∈ h.dom)
    (ht : p.1 ∈ Icc h.a h.b) {i : A.Index} {x : Coord n} (hx : A.IsRegularPoint i x)
    (hix : A.chart i x = D.q k p.1 p.2) : carriedField D L B k p i x = h.weight k z p i x := by
  subst hzB
  have hex : ∃ y₀, ∃ h' : HolonomyFamily D L (fun _ : ℝ => Bf z) 0 y₀,
      ((0 : ℝ), p.2) ∈ h'.dom ∧ p.1 ∈ Icc h'.a h'.b := by
    obtain ⟨h', ha, hb⟩ := exists_holonomyFamily_Icc (D := D) (L := L) (Z := ℝ)
      (Bf := fun _ => Bf z) (fun _ => hB)
      (fun i μ => (hB.1 i μ).comp contDiffOn_snd fun r hr => hr.2) 0 (h.norm_lt _ hz) k.pos
      (a₁ := min p.1 0 - 1) (b₁ := max p.1 (2 * Real.pi) + 1)
      (by linarith [min_le_right p.1 0]) (by linarith [le_max_right p.1 (2 * Real.pi)])
    exact ⟨_, h', h'.mem_dom, by rw [ha]; linarith [min_le_left p.1 0],
      by rw [hb]; linarith [le_max_left p.1 (2 * Real.pi)]⟩
  rw [carriedField, dif_pos hex]
  exact h.weight_eq_weight _ k (z' := (0 : ℝ)) rfl hB hz hex.choose_spec.choose_spec.1 ht
    hex.choose_spec.choose_spec.2 hx hix

variable (hB : P.IsConnection B)

include hB in
/-- A family about each point of the tori over the open disc. -/
theorem exists_family_at (hl : 0 < D.l) {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ < 1) (t : ℝ) :
    ∃ h : HolonomyFamily D L (fun _ : ℝ => B) 0 y, h.a < t ∧ t < h.b := by
  obtain ⟨h, ha, hb⟩ := exists_holonomyFamily_Icc (D := D) (L := L) (Z := ℝ)
    (Bf := fun _ => B) (fun _ => hB)
    (fun i μ => (hB.1 i μ).comp contDiffOn_snd fun r hr => hr.2) 0 hy hl
    (a₁ := min t 0 - 1) (b₁ := max t (2 * Real.pi) + 1)
    (by linarith [min_le_right t 0]) (by linarith [le_max_right t (2 * Real.pi)])
  exact ⟨h, by rw [ha]; linarith [min_le_left t 0],
    by rw [hb]; linarith [le_max_left t (2 * Real.pi)]⟩

include hB in
/-- The field changes with the frame like a section of the adjoint bundle. -/
theorem carriedField_change (k : Fin D.l) {p : ℝ × EuclideanSpace ℝ (Fin 2)} (hp : ‖p.2‖ < 1)
    {i j : A.Index} {x z : Coord n} (hx : A.IsRegularPoint i x) (hz : A.IsRegularPoint j z)
    (hix : A.chart i x = D.q k p.1 p.2) (hjz : A.chart j z = D.q k p.1 p.2) :
    carriedField D L B k p j z =
      P.transition i j x z * carriedField D L B k p i x * star (P.transition i j x z) := by
  obtain ⟨h, ha, hb⟩ := exists_family_at (D := D) (L := L) hB k.pos hp p.1
  rw [carriedField_eq_weight h k (z := 0) rfl hB h.mem_dom ⟨ha.le, hb.le⟩ hx hix,
    carriedField_eq_weight h k (z := 0) rfl hB h.mem_dom ⟨ha.le, hb.le⟩ hz hjz]
  exact h.weight_change k h.mem_dom ⟨ha.le, hb.le⟩ hx hz hix hjz

/-- The field is smooth in connection, time and point along smooth families, in smooth lifts. -/
theorem contDiffAt_carriedField {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] {Bf : Z → FrameOneForm A} (hBc : ∀ z, P.IsConnection (Bf z))
    (hBs : IsSmoothFormFamily Bf) (k : Fin D.l) {i : A.Index}
    {δ : Z × (ℝ × EuclideanSpace ℝ (Fin 2)) → Coord n}
    {r₀ : Z × (ℝ × EuclideanSpace ℝ (Fin 2))} (hp : ‖r₀.2.2‖ < 1) (hδ : ContDiffAt ℝ ∞ δ r₀)
    (hl : ∀ᶠ r in 𝓝 r₀, A.IsRegularPoint i (δ r) ∧ A.chart i (δ r) = D.q k r.2.1 r.2.2) :
    ContDiffAt ℝ ∞ (fun r => carriedField D L (Bf r.1) k r.2 i (δ r)) r₀ := by
  obtain ⟨h, ha, hb⟩ := exists_holonomyFamily_Icc (D := D) (L := L) hBc hBs r₀.1 hp k.pos
    (a₁ := min r₀.2.1 0 - 1) (b₁ := max r₀.2.1 (2 * Real.pi) + 1)
    (by linarith [min_le_right r₀.2.1 0]) (by linarith [le_max_right r₀.2.1 (2 * Real.pi)])
  have ht : r₀.2.1 ∈ Ioo h.a h.b := ⟨by rw [ha]; linarith [min_le_left r₀.2.1 0],
    by rw [hb]; linarith [le_max_left r₀.2.1 (2 * Real.pi)]⟩
  refine (h.contDiffAt_weight k ht h.mem_dom hδ hl).congr_of_eventuallyEq ?_
  filter_upwards [hl, continuous_snd.fst.continuousAt.preimage_mem_nhds (Ioo_mem_nhds ht.1 ht.2),
    (continuous_fst.prodMk continuous_snd.snd).continuousAt.preimage_mem_nhds
      (h.isOpen_dom.mem_nhds h.mem_dom)] with r hr hrt hrd
  exact carriedField_eq_weight h k rfl (hBc r.1) hrd (Ioo_subset_Icc_self hrt) hr.1 hr.2

include hB in
/-- The field of one connection is smooth along smooth lifts of the torus. -/
theorem contDiffAt_carriedField_const (k : Fin D.l) {i : A.Index}
    {γ : ℝ × EuclideanSpace ℝ (Fin 2) → Coord n} {p₀ : ℝ × EuclideanSpace ℝ (Fin 2)}
    (hp : ‖p₀.2‖ < 1) (hγ : ContDiffAt ℝ ∞ γ p₀)
    (hl : ∀ᶠ p in 𝓝 p₀, A.IsRegularPoint i (γ p) ∧ A.chart i (γ p) = D.q k p.1 p.2) :
    ContDiffAt ℝ ∞ (fun p => carriedField D L B k p i (γ p)) p₀ :=
  (contDiffAt_carriedField (L := L) (Z := ℝ) (Bf := fun _ => B) (fun _ => hB)
    (fun i μ => (hB.1 i μ).comp contDiffOn_snd fun _ hr => hr.2) k
    (δ := fun r => γ r.2) (r₀ := ((0 : ℝ), p₀)) hp
    (ContDiffAt.comp (g := γ) (f := Prod.snd) ((0 : ℝ), p₀) hγ contDiffAt_snd)
    ((continuous_snd.tendsto' ((0 : ℝ), p₀) p₀ rfl).eventually hl)).comp p₀
    (contDiffAt_const.prodMk contDiffAt_id)

include hB in
/-- **The derivative of the cylinder function pairs the direction with the field**, cut off by one
cut of the time axis fixed by the datum. -/
theorem hasDerivAt_eval_carriedField {η η₀ : ℝ}
    (hη₀ : ∀ k k' t y, |t| ≤ η₀ → ‖y‖ ≤ 1 → D.q k t y = D.q k' t y) (hη : 0 < η)
    (hηπ : η ≤ Real.pi) (hηη₀ : η < η₀) {b : FrameOneForm A} (hb : P.IsOneForm b) :
    HasDerivAt (fun s : ℝ => D.eval L (B + s • b))
      (∑ k, ∫ p : ℝ × EuclideanSpace ℝ (Fin 2), timeCut η p.1 * D.μ p.2 *
        loopPairing (fun r => D.q k r p.2) (carriedField D L B k p) b p.1) 0 := by
  have hBs : IsSmoothFormFamily fun _ : ℝ => B := fun i μ =>
    (hB.1 i μ).comp contDiffOn_snd fun r hr => hr.2
  rcases Nat.eq_zero_or_pos D.l with hl | hl
  · have : IsEmpty (Fin D.l) := by rw [hl]; infer_instance
    obtain ⟨N, Z₀, O, ρ, Φ, -, hz, -, -, -, -, hd⟩ :=
      exists_eval_derivative (Z := ℝ) (fun _ => hB) hBs D L 0
    simpa using hd 0 hz b hb
  obtain ⟨r, hr, hμ⟩ := D.support_μ
  refine (hasDerivAt_eval hB hb).congr_deriv ?_
  set F : Fin D.l → ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun k p => timeCut η p.1 * D.μ p.2 *
    loopPairing (fun r => D.q k r p.2) (carriedField D L B k p) b p.1 with hFdef
  set C : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    Icc (-η) (2 * Real.pi + η) ×ˢ Metric.closedBall 0 r
  have hC : IsCompact C := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hF0 : ∀ k, ∀ p ∉ C, F k p = 0 := fun k p hp => by
    by_cases h1 : p.1 ∈ Icc (-η) (2 * Real.pi + η)
    · simp [F, hμ p.2 (le_of_lt (by
        by_contra hle
        exact hp ⟨h1, mem_closedBall_zero_iff.2 (not_lt.1 hle)⟩))]
    · simp [F, timeCut_eq_zero hη fun h' => h1 (Ioo_subset_Icc_self h')]
  have hFc : ∀ k, Continuous (F k) := fun k =>
    continuous_of_eq_zero_off (isOpen_univ.prod Metric.isOpen_ball) hC
      (O := univ ×ˢ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (fun p hp => ⟨trivial, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hp.2).trans_lt hr)⟩)
      ((((contDiff_timeCut η).continuous.comp continuous_fst).mul
          (D.contDiff_μ.continuous.comp continuous_snd)).continuousOn.mul
        fun p hp => by
          obtain ⟨h, ha, hb'⟩ :=
            exists_family_at (D := D) (L := L) hB hl (mem_ball_zero_iff.1 hp.2) p.1
          set O := {p : ℝ × EuclideanSpace ℝ (Fin 2) |
            p.1 ∈ Ioo h.a h.b ∧ ((0 : ℝ), p.2) ∈ h.dom}
          have hO : IsOpen O := (isOpen_Ioo.preimage continuous_fst).inter
            (h.isOpen_dom.preimage (continuous_const.prodMk continuous_snd))
          refine ((((h.continuousOn_loopPairing hb k).continuousAt
            (hO.mem_nhds ⟨⟨ha, hb'⟩, h.mem_dom⟩))).congr ?_).continuousWithinAt
          filter_upwards [hO.mem_nhds ⟨⟨ha, hb'⟩, h.mem_dom⟩] with p' hp'
          exact loopPairing_congr fun i x hx hix =>
            (carriedField_eq_weight h k rfl hB hp'.2 (Ioo_subset_Icc_self hp'.1) hx hix).symm)
      (hF0 k)
  have hFi : ∀ k, Integrable (F k)
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := fun k =>
    (hFc k).integrable_of_hasCompactSupport (HasCompactSupport.intro hC (hF0 k))
  have hy' : (fun y => deriv (fun s : ℝ => D.value L (B + s • b) y) 0 * D.μ y) =
      fun y => ∑ k, ∫ t, F k (t, y) := funext fun y => by
    rw [← integral_finsetSum _ fun k _ => ?_]
    swap
    · exact ((hFc k).comp (Continuous.prodMk_left y)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (K := Icc (-η) (2 * Real.pi + η)) isCompact_Icc fun t ht =>
          hF0 k (t, y) fun hc => ht hc.1)
    rcases lt_or_ge ‖y‖ 1 with hy | hy
    · obtain ⟨h, ha, hb'⟩ := exists_holonomyFamily_Icc (D := D) (L := L) (Z := ℝ)
        (Bf := fun _ => B) (fun _ => hB) hBs 0 hy hl (a₁ := -η - 1)
        (b₁ := 2 * Real.pi + η + 1) (by linarith) (by linarith)
      rw [h.deriv_value hb (fun _ => hB) (z := 0) h.mem_dom
        (fun k k' t ht => hη₀ k k' t y ht hy.le) hη hηπ hηη₀ (by rw [ha]; linarith)
        (by rw [hb']; linarith), mul_comm, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [F, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases ht : t ∈ Ioo (-η) (2 * Real.pi + η)
      · rw [loopPairing_congr (Φ := carriedField D L B k (t, y)) (Φ' := h.weight k 0 (t, y))
          fun i x hx hix => carriedField_eq_weight h k rfl hB h.mem_dom
            (by rw [ha, hb']; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩) hx hix]
        ring
      · simp [timeCut_eq_zero hη ht]
    · rw [hμ y (hr.le.trans hy), mul_zero]
      simp [F, hμ y (hr.le.trans hy)]
  rw [hy', integral_finsetSum _ fun k _ => (hFi k).integral_prod_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Measure.volume_eq_prod]
  exact (integral_prod_symm _ (hFi k)).symm

end GaugeAnalysis

end
