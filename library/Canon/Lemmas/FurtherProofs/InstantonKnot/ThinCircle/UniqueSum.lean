/-
Connections on a sum along a circle which are joined from gauge equivalent ones.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Filling
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Sum
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.TubeHolonomy

/-!
# Uniqueness of joined connections

A connection on a sum along a circle which is joined from connections on the two sides is unique up
to gauge transformations, if the gauge transformations of the tube which keep the connection on the
closed side extend to this side.

## Main results

* `FurtherProofs.InstantonKnot.CircleSum.IsJoined.isGaugeEquivalentOn`: the given connections
  agree where both sides meet.
* `FurtherProofs.InstantonKnot.CircleSum.IsJoined.isGaugeEquivalent`: uniqueness.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Carries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {u v : M → ℍ[ℝ]} {x : M}
  {a b c : FormSpace}

variable (F) in
/-- The section `u` is a gauge transformation near `x` and carries the connection with the value `a`
at `x` to one with the value `b`. -/
private def Carries (u : M → ℍ[ℝ]) (x : M) (a b : FormSpace) : Prop :=
  F.IsSmoothAt u x ∧ ‖u x‖ = 1 ∧ F.gaugeTransform u (fun _ => a) x = b

private theorem Carries.ne_zero (h : Carries F u x a b) : u x ≠ 0 :=
  norm_ne_zero_iff.1 (h.2.1.trans_ne one_ne_zero)

private theorem Carries.congr (h : Carries F u x a b) (hv : v =ᶠ[𝓝 x] u) : Carries F v x a b :=
  ⟨h.1.congr_of_eventuallyEq hv, (congrArg norm hv.self_of_nhds).trans h.2.1,
    (QuaternionBundle.gaugeTransform_congr hv).trans h.2.2⟩

private theorem Carries.mul (h : Carries F u x a b) (h' : Carries F v x b c) :
    Carries F (u * v) x a c := by
  refine ⟨QuaternionBundle.isSmoothAt_mul h.1 h'.1, ?_, ?_⟩
  · rw [Pi.mul_apply, norm_mul, h.2.1, h'.2.1, one_mul]
  · rw [QuaternionBundle.gaugeTransform_mul_apply h.1.isDiffAt h'.1.isDiffAt h.ne_zero, ← h'.2.2]
    exact QuaternionBundle.gaugeTransform_apply_congr v h.2.2

private theorem Carries.inv (h : Carries F u x a b) : Carries F (fun y => (u y)⁻¹) x b a := by
  have h1 := QuaternionBundle.isSmoothAt_inv h.1 h.ne_zero
  refine ⟨h1, by rw [norm_inv, h.2.1, inv_one], ?_⟩
  rw [← QuaternionBundle.gaugeTransform_apply_congr (A := F.gaugeTransform u fun _ => a) _ h.2.2,
    ← QuaternionBundle.gaugeTransform_mul_apply h.1.isDiffAt h1.isDiffAt h.ne_zero]
  refine (QuaternionBundle.gaugeTransform_congr (w := 1) ?_).trans
    (congrFun (QuaternionBundle.gaugeTransform_one _) x)
  filter_upwards [h.1.continuousAt_norm.eventually_ne (norm_ne_zero_iff.2 h.ne_zero)] with y hy
  exact mul_inv_cancel₀ (norm_ne_zero_iff.1 hy)

private theorem components_congr {A B : M → FormSpace} (G : T.Stretch) (h : A x = B x) :
    G.components A x = G.components B x := by
  simp only [MetricFrame.Stretch.components, h]

private theorem carries_stretch {A B : M → FormSpace} (G : T.Stretch) :
    Carries (F.stretch G) u x (G.components A x) (G.components B x) ↔
      Carries F u x (A x) (B x) := by
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  have h1 : (F.stretch G).gaugeTransform u (fun _ => G.components A x) x =
      G.components (F.gaugeTransform u A) x :=
    (QuaternionBundle.gaugeTransform_apply_congr (B := G.components A) u rfl).trans
      (congrFun (F.gaugeTransform_components G u A) x)
  rw [h1]
  refine ⟨fun h => ?_, fun h => components_congr G h⟩
  have h2 := components_congr G.inv h
  rwa [G.components_inv, G.components_inv] at h2

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] {T' : MetricFrame I' L 4} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph L M} {p : L}

private theorem Carries.comp (h : Carries F u (j p) a b)
    (hj : F'.IsIdentification F.toMetricBundle j) (hp : p ∈ j.source) :
    Carries F' (u ∘ j) p a b := by
  refine ⟨(hj.isSmoothAt_comp_iff hp).2 h.1, h.2.1, ?_⟩
  rw [← h.2.2]
  ext i : 1
  rw [QuaternionBundle.gaugeTransform_apply, QuaternionBundle.gaugeTransform_apply,
    hj.deriv_comp hp h.1.isDiffAt, Function.comp_apply]

end Carries

variable {N : SliceDatum (𝓡 3)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {L : Type*} [TopologicalSpace L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) L] [IsManifold (𝓡 4) ∞ L] {T' : MetricFrame (𝓡 4) L 4}
  {u : ℝ × EuclideanSpace ℝ (Fin 3) → L} {ℓ c ρ r : ℝ}
  {S : CircleSum N.Slice L M u ℓ} {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N}
  {G : T.Stretch} {Q : (M → FormSpace) → M → FormSpace} {F' : QuaternionBundle T'}
  {Q' : (L → FormSpace) → L → FormSpace} {A A' : M → FormSpace} {B' : L → FormSpace}
  {U : FlatTube T' ℓ c (-1) ρ}

namespace CircleSum

/-- The constant connections on a cylinder over gauge equivalent connections are gauge
equivalent. -/
private theorem isGaugeEquivalentOn_liftForm {B₁ B₂ : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : N.bundle.IsGaugeEquivalent B₁ B₂) (s : Set (ℝ × N.Slice)) :
    N.bundle.cylinder.IsGaugeEquivalentOn s (fun q => liftForm (B₁ q.2))
      fun q => liftForm (B₂ q.2) := by
  obtain ⟨g, hg, rfl⟩ := hB
  have h1 : N.bundle.toMetricBundle.cylinder.IsSmooth fun q : ℝ × N.Slice => g q.2 :=
    fun k => (hg.1 k).comp contMDiff_snd.contMDiffOn fun _ hq => hq
  refine ⟨fun q => g q.2, fun q _ => ⟨h1.isSmoothAt q, hg.2 _⟩, fun q _ => PiLp.ext fun i => ?_⟩
  refine Fin.cases ?_ (fun i => ?_) i
  · refine (N.bundle.cylinder.gaugeTransform_apply _ _ q 0).trans ?_
    rw [show N.bundle.cylinder.deriv 0 (fun q => g q.2) q = 0 from
      (MetricBundle.cylinder_deriv_zero (h1.isSmoothAt q).isDiffAt).trans (by simp)]
    simp [liftForm]
  · refine (N.bundle.cylinder.gaugeTransform_apply _ _ q i.succ).trans ?_
    rw [show N.bundle.cylinder.deriv i.succ (fun q => g q.2) q = N.bundle.deriv i g q.2 from
      MetricBundle.cylinder_deriv_succ (h1.isSmoothAt q).isDiffAt i]
    exact (N.bundle.gaugeTransform_apply g B₁ q.2 i).symm

omit [FiniteDimensional ℝ E] in
/-- The connection on the side of the cylinder may be replaced by a gauge equivalent one. -/
theorem IsJoined.congr_left {B₁ B₂ : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : S.IsJoined G F' A B₁ B' r) (hB : N.bundle.IsGaugeEquivalent B₁ B₂) :
    S.IsJoined G F' A B₂ B' r :=
  ⟨h.outer.trans (isGaugeEquivalentOn_liftForm hB _), h.inner⟩

/-- **Connections from which one is joined** are gauge equivalent where both sides meet. -/
theorem IsJoined.isGaugeEquivalentOn (h : S.IsSplit W G Q F' Q') (hu : U.map = u)
    (hr : S.radius 0 ≤ r) (hρ : S.radius 1 ≤ ρ) {B : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : S.IsJoined G F' A B B' r) : F'.IsGaugeEquivalentOn (u '' tubeDomain r (S.radius 1))
      (G.components (S.constant B) ∘ S.inner) B' := by
  subst hu
  obtain ⟨w, hw, hwA⟩ := hA.outer
  have key (p : L) (hp : p ∈ U.map '' tubeDomain r (S.radius 1)) : p ∉ U.core r ∧
      Carries F' ((w ∘ S.outer.symm) ∘ S.inner) p (G.components A (S.inner p))
        (G.components (S.constant B) (S.inner p)) := by
    obtain ⟨v, hv, rfl⟩ := hp
    obtain ⟨h1, h2⟩ := S.inner_mem_target rfl hρ ⟨hr.trans_lt hv.1, hv.2⟩
    refine ⟨fun h3 => hv.1.not_ge ((U.map_mem_core_iff neg_one_lt_zero
      (hv.1.trans (hv.2.trans_le hρ)) ⟨neg_one_lt_zero.trans_le (norm_nonneg _),
        hv.2.trans_le hρ⟩).1 h3), ?_⟩
    set q := S.outer.symm (S.inner (U.map v)) with hq
    have h3 : S.outer q = S.inner (U.map v) := S.outer.right_inv h2
    have h4 : q ∈ S.outerPart := ⟨S.outer.map_target h2, fun p hp hpq =>
      ⟨v, hv.2, (S.inner.injOn hp h1 (hpq.trans h3)).symm⟩⟩
    have h5 : Carries N.bundle.cylinder w q (A (S.outer q)) (liftForm (B q.2)) :=
      ⟨(hw q h4).1, (hw q h4).2, hwA q h4⟩
    rw [h3] at h5
    exact ((carries_stretch G).2 (h5.comp h.isIdentification_outer.symm h2)).comp
      h.isIdentification_inner h1
  refine .trans (.symm ⟨_, fun p hp => ⟨(key p hp).2.1, (key p hp).2.2.1⟩, fun p hp =>
    (key p hp).2.2.2⟩) (hA.inner.mono fun p hp => (key p hp).1)

variable [T2Space M] [CompactSpace L] [T2Space L]

/-- **Connections which are joined from gauge equivalent ones** are gauge equivalent, if the gauge
transformations of the tube which keep `B'` extend. -/
theorem IsJoined.isGaugeEquivalent (h : S.IsSplit W G Q F' Q') (hu : U.map = u) (hℓ : 0 < ℓ)
    (hr : S.radius 0 ≤ r) (hr' : r < S.radius 1) (hρ : S.radius 1 ≤ ρ)
    (hB' : ∀ w : L → ℍ[ℝ], (∀ v ∈ tubeDomain r (S.radius 1), F'.IsSmoothAt w (U.map v) ∧
      ‖w (U.map v)‖ = 1 ∧ F'.gaugeTransform w B' (U.map v) = B' (U.map v)) →
        ∃ g ∈ F'.gaugeGroup, F'.gaugeTransform g B' = B' ∧
          ∀ v ∈ tubeDomain r (S.radius 1), g (U.map v) = w (U.map v))
    {B₁ B₂ : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : S.IsJoined G F' A B₁ B' r)
    (hA' : S.IsJoined G F' A' B₂ B' r) (hB : N.bundle.IsGaugeEquivalent B₁ B₂) :
    F.IsGaugeEquivalent A A' := by
  classical
  subst hu
  have hσ : (-1 : ℝ) < 0 := neg_one_lt_zero
  have hc : c ≠ 0 := U.scale_ne_zero hℓ (v := 0) ⟨by simp, by
    simpa using (S.radius_pos.trans_le hr).trans (hr'.trans_le hρ)⟩
  -- the side of the cylinder
  obtain ⟨b, hb, hbA⟩ := hA.outer.trans ((isGaugeEquivalentOn_liftForm hB _).trans hA'.outer.symm)
  have hout (q : ℝ × N.Slice) (hq : q ∈ S.outerPart) :
      Carries F (b ∘ S.outer.symm) (S.outer q) (A (S.outer q)) (A' (S.outer q)) := by
    have hqs : q ∈ S.outer.source := hq.1
    have h1 : Carries N.bundle.cylinder b (S.outer.symm (S.outer q)) (A (S.outer q))
        (A' (S.outer q)) := by
      rw [S.outer.left_inv hqs]
      exact ⟨(hb q hq).1, (hb q hq).2, hbA q hq⟩
    exact h1.comp h.isIdentification_outer.symm (S.outer.map_source hqs)
  set f := b ∘ S.outer.symm
  -- the part of the sum which is not seen from the other side beyond the shell
  set D : Set L := U.map '' {v | v.2 ∈ Metric.ball 0 (S.radius 1)} with hD
  have hDr {p : L} (hp : p ∉ D) : p ∉ U.core r := by
    rintro ⟨v, hv, rfl⟩
    exact hp ⟨v, mem_ball_zero_iff.2 (lt_of_le_of_lt hv hr'), rfl⟩
  have hrs {p : L} (hp : p ∉ U.core r) : p ∈ S.inner.source := by
    rw [S.source_inner]
    exact fun h1 => hp (U.core_mono hr h1)
  have hV : IsOpen (S.inner '' Dᶜ)ᶜ :=
    ((U.isOpen_image_ball hc hρ).isClosed_compl.isCompact.image_of_continuousOn
      (S.inner.continuousOn.mono fun p hp => hrs (hDr hp))).isClosed.isOpen_compl
  have hVA {x : M} (hx : x ∉ S.inner '' Dᶜ) : Carries F f x (A x) (A' x) := by
    obtain ⟨q, hq, rfl⟩ | ⟨p, hp, rfl⟩ := S.exists_eq x
    · have hqs : q ∈ S.outer.source := by
        rw [S.source_outer]
        exact fun h1 => hq ⟨h1.1.trans (S.strictMono_size.monotone (Fin.zero_le 1)), h1.2.imp
          fun p hp => ⟨hp.1.trans (S.strictMono_size.monotone (Fin.zero_le 1)), hp.2⟩⟩
      refine hout q ⟨hqs, fun p _ hpq => ?_⟩
      obtain ⟨v, hv, rfl⟩ : p ∈ D := not_not.1 fun h1 => hx ⟨p, h1, hpq⟩
      exact ⟨v, mem_ball_zero_iff.1 hv, rfl⟩
    · refine absurd ⟨p, fun h1 => hp ?_, rfl⟩ hx
      obtain ⟨v, hv, rfl⟩ := h1
      exact ⟨v, (mem_ball_zero_iff.1 hv).le, rfl⟩
  -- the closed side
  obtain ⟨a, ha, haA⟩ := hA.inner
  obtain ⟨a', ha', haA'⟩ := hA'.inner
  have hin (p : L) (hp : p ∉ U.core r) : Carries F' a p (G.components A (S.inner p)) (B' p) :=
    ⟨(ha p hp).1, (ha p hp).2, haA p hp⟩
  have hin' (p : L) (hp : p ∉ U.core r) : Carries F' a' p (G.components A' (S.inner p)) (B' p) :=
    ⟨(ha' p hp).1, (ha' p hp).2, haA' p hp⟩
  -- the shell
  have hmem {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : v ∈ tubeDomain r (S.radius 1)) :
      U.map v ∉ U.core r ∧ S.inner (U.map v) ∉ S.inner '' Dᶜ := by
    have hvρ : v ∈ tubeDomain (-1) ρ := ⟨hσ.trans_le (norm_nonneg _), hv.2.trans_le hρ⟩
    have h1 : U.map v ∉ U.core r := fun h1 =>
      not_le_of_gt hv.1 ((U.map_mem_core_iff hσ (hr'.trans_le hρ) hvρ).1 h1)
    refine ⟨h1, ?_⟩
    rintro ⟨p, hp, hpv⟩
    rw [S.inner.injOn (hrs (hDr hp)) (hrs h1) hpv] at hp
    exact hp ⟨v, mem_ball_zero_iff.2 hv.2, rfl⟩
  obtain ⟨g, hg, hgB, hgw⟩ := hB' (fun p => (a p)⁻¹ * f (S.inner p) * a' p) fun v hv => by
    obtain ⟨h1, h2⟩ := hmem hv
    have h3 := ((carries_stretch G).2 (hVA h2)).comp h.isIdentification_inner (hrs h1)
    exact ((hin _ h1).inv.mul h3).mul (hin' _ h1)
  set K : L → ℍ[ℝ] := fun p => a p * g p * (a' p)⁻¹
  have hK (p : L) (hp : p ∉ U.core r) :
      Carries F (K ∘ S.inner.symm) (S.inner p) (A (S.inner p)) (A' (S.inner p)) := by
    have h1 : Carries F' g p (B' p) (B' p) := ⟨hg.1.isSmoothAt p, hg.2 p, congrFun hgB p⟩
    have h2 : Carries F' K (S.inner.symm (S.inner p)) (G.components A (S.inner p))
        (G.components A' (S.inner p)) := by
      rw [S.inner.left_inv (hrs hp)]
      exact ((hin p hp).mul h1).mul (hin' p hp).inv
    exact (carries_stretch G).1
      (h2.comp h.isIdentification_inner.symm (S.inner.map_source (hrs hp)))
  -- the section
  have key (x : M) : Carries F (fun x => if x ∈ S.inner '' Dᶜ then K (S.inner.symm x) else f x) x
      (A x) (A' x) := by
    by_cases hx : x ∈ S.inner '' Dᶜ
    · obtain ⟨p, hp, rfl⟩ := hx
      refine (hK p (hDr hp)).congr ?_
      have hO : IsOpen (S.inner '' (U.core r)ᶜ) := S.inner.isOpen_image_of_subset_source
        (U.isCompact_core hℓ hσ (hr'.trans_le hρ)).isClosed.isOpen_compl fun p hp => hrs hp
      filter_upwards [hO.mem_nhds ⟨p, hDr hp, rfl⟩]
      rintro _ ⟨y, hy, rfl⟩
      by_cases h1 : S.inner y ∈ S.inner '' Dᶜ
      · exact if_pos h1
      · obtain ⟨v, hv, rfl⟩ : y ∈ D := not_not.1 fun h2 => h1 ⟨y, h2, rfl⟩
        have h3 : v ∈ tubeDomain r (S.radius 1) :=
          ⟨not_le.1 fun h3 => hy ⟨v, h3, rfl⟩, mem_ball_zero_iff.1 hv⟩
        refine (if_neg h1).trans ?_
        rw [Function.comp_apply, S.inner.left_inv (hrs hy)]
        show f _ = a _ * g _ * (a' _)⁻¹
        rw [hgw v h3, mul_assoc (a _)⁻¹, mul_inv_cancel_left₀ (hin _ hy).ne_zero,
          mul_inv_cancel_right₀ (hin' _ hy).ne_zero]
    · refine (hVA hx).congr ?_
      filter_upwards [hV.mem_nhds hx] with y hy using if_neg hy
  exact ⟨_, ⟨MetricBundle.isSmooth_iff.2 fun x => (key x).1, fun x => (key x).2.1⟩,
    funext fun x => (key x).2.2⟩

end CircleSum

end FurtherProofs.InstantonKnot
