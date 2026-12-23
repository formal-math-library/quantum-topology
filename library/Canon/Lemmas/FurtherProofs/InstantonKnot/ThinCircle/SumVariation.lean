/-
Approximate solutions on a sum along a circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Perturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.InnerCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.ShellSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.VariationBound

/-!
# Approximate solutions on a sum along a circle

Let a connection on a sum along a thin circle be flat in the tube, up to a small variation along
which it is anti-self-dual.  If it solves the equation up to a small error, then its energy is small
on the other parts of the sum, and on the closed four-manifold it is near the rigid connection, up
to gauge transformations.

## Main definition

* `FurtherProofs.InstantonKnot.thinRatio`: the ratio of the radii for which this holds.

## Main result

* `FurtherProofs.InstantonKnot.CircleSum.exists_energy_add_le`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace selfDual)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {N : SliceDatum (𝓡 3)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H']

section Main

variable {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] {T' : MetricFrame I' L 4} {F' : QuaternionBundle T'} {A : M → FormSpace}
  {X : L → FormSpace} {p : L}

/-- Identifications carry covariant exterior derivatives to covariant exterior derivatives. -/
private theorem covExtDeriv_comp {j : OpenPartialHomeomorph L M} {a : M → FormSpace}
    {b : L → FormSpace} (h : F'.IsIdentification F.toMetricBundle j) (hp : p ∈ j.source)
    (ha : F.forms.IsDiffAt a (j p)) (hX : X =ᶠ[𝓝 p] A ∘ j) (hb : b =ᶠ[𝓝 p] a ∘ j)
    (m q : Fin 4) : F'.covExtDeriv X b m q p = F.covExtDeriv A a m q (j p) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  have h1 : F'.extDeriv b m q p = F.extDeriv a m q (j p) := by
    refine Eq.trans ?_ (h.extDeriv_comp hp ha m q)
    rw [MetricBundle.extDeriv, MetricBundle.extDeriv, MetricBundle.deriv_congr_of_eventuallyEq hb,
      MetricBundle.deriv_congr_of_eventuallyEq hb]
  rw [QuaternionBundle.covExtDeriv, QuaternionBundle.covExtDeriv, h1, hX.eq_of_nhds, hb.eq_of_nhds]
  rfl

namespace CircleSum

variable {u : ℝ × EuclideanSpace ℝ (Fin 3) → L} {ℓ c ρ r₀ r : ℝ} {S : CircleSum N.Slice L M u ℓ}
  {G : T.Stretch} {Q : (M → FormSpace) → M → FormSpace} {Q' : (L → FormSpace) → L → FormSpace}
  {U : FlatTube T' ℓ c (-1) ρ}

omit [FiniteDimensional ℝ E'] in
/-- The complement of the tube lies on the side of the closed four-manifold. -/
private theorem compl_core_subset {U : FlatTube T' ℓ c (-1) ρ} {S : CircleSum N.Slice L M U.map ℓ}
    (hr : S.radius 0 ≤ r) : (U.core r)ᶜ ⊆ S.inner.source := by
  rw [S.source_inner, compl_subset_compl]
  exact image_mono fun v hv => le_trans hv hr

/-- Flat connections on the sum are flat on the closed four-manifold. -/
private theorem IsSplit.curvature_inner_eq_zero [BoundarylessManifold I M]
    [BoundarylessManifold I' L] (h : S.IsSplit W G Q F' Q') (hA : F.IsConnection A)
    (hp : p ∈ S.inner.source) (hX : X =ᶠ[𝓝 p] G.components A ∘ S.inner)
    (h0 : ∀ i j, F.curvature A i j (S.inner p) = 0) (i j : Fin 4) : F'.curvature X i j p = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine (QuaternionBundle.curvature_congr hX i j).trans
    ((QuaternionBundle.curvature_comp (F := F.stretch G) (F' := F') h.isIdentification_inner hp
      (((F.isConnection_components G).2 hA).1.isDiffAt _) i j).trans ?_)
  simp [F.curvature_stretch G (hA.1.isSmoothAt _), PropertyP.rotated, h0]

variable [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [I'.Boundaryless] [MeasurableSpace E'] [BorelSpace E'] [CompactSpace L] [T2Space L]
  [MeasurableSpace L] [BorelSpace L]

/-- The error of the equation off the tube. -/
private theorem IsSplit.setIntegral_equation_le (h : S.IsSplit W G Q F' Q') (hu : U.map = u)
    (hℓ : 0 < ℓ) (hr : S.radius 0 ≤ r) (hr' : r ≤ S.radius 2) (hρ : r < ρ) (hA : F.IsConnection A)
    (hX : F'.IsConnection X) (hXA : ∀ p ∉ U.core r, X =ᶠ[𝓝 p] G.components A ∘ S.inner)
    (hi : Integrable (fun x => ∑ i : Fin 3,
      ‖(F.stretch G).selfDualCurvature (G.components A) i x + Q A x i.succ‖ ^ 2)
        (T.stretch G).volume) :
    ∫ p in (U.core r)ᶜ, ∑ i : Fin 3, ‖F'.selfDualCurvature X i p + Q' X p i.succ‖ ^ 2 ∂T'.volume ≤
      ∫ x, ∑ i : Fin 3,
        ‖(F.stretch G).selfDualCurvature (G.components A) i x + Q A x i.succ‖ ^ 2
          ∂(T.stretch G).volume := by
  subst hu
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hin := compl_core_subset (U := U) hr
  have hA₁ : (F.stretch G).IsConnection (G.components A) := (F.isConnection_components G).2 hA
  refine le_trans (le_of_eq ?_) (setIntegral_le_integral (s := S.inner '' (U.core r)ᶜ) hi
    (.of_forall fun x => Finset.sum_nonneg fun i _ => sq_nonneg _))
  refine Eq.trans (setIntegral_congr_fun
    (U.isCompact_core hℓ (by norm_num) hρ).isClosed.measurableSet.compl fun p hp => ?_)
    (h.isIdentification_inner.toIsIdentification.setIntegral_image hin _).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : F'.selfDualCurvature X i p =
      (F.stretch G).selfDualCurvature (G.components A) i (S.inner p) := by
    refine Eq.trans ?_ (QuaternionBundle.selfDualCurvature_comp (F := F.stretch G) (F' := F')
      h.isIdentification_inner (hin hp) (hA₁.1.isDiffAt _) i)
    simp only [QuaternionBundle.selfDualCurvature, QuaternionBundle.curvature_congr (hXA p hp)]
  rw [h1, h.term_inner hA hX (fun p hp => ((hXA p fun hp' =>
    hp (image_mono (fun v hv => le_trans hv hr') hp')).eq_of_nhds).symm) (hin hp)]

/-- The energy between the sides, with tubes of two radii. -/
private theorem IsSplit.integral_between_le [T2Space M] (h : S.IsSplit W G Q F' Q') (hu : U.map = u)
    (hℓ : 0 < ℓ) (hr : S.radius 0 ≤ r) (hrr : r ≤ r₀) (hρ : r₀ < ρ) (hA : F.IsConnection A)
    (hXA : ∀ p ∉ U.core r, X =ᶠ[𝓝 p] G.components A ∘ S.inner) :
    ∫ x in (S.cylinderPart ∪ S.inner '' (U.core r₀)ᶜ)ᶜ,
        (F.stretch G).energyDensity (G.components A) x ∂(T.stretch G).volume ≤
      (∫ x in (S.cylinderPart ∪ S.inner '' (U.core r)ᶜ)ᶜ,
        (F.stretch G).energyDensity (G.components A) x ∂(T.stretch G).volume) +
        ∫ p in U.core r₀ \ U.core r, F'.energyDensity X p ∂T'.volume := by
  subst hu
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hin := compl_core_subset (U := U) hr
  have hA₁ : (F.stretch G).IsConnection (G.components A) := (F.isConnection_components G).2 hA
  have hm {s : ℝ} (hs : s ≤ r₀) : MeasurableSet (U.core s) :=
    (U.isCompact_core hℓ (by norm_num) (hs.trans_lt hρ)).isClosed.measurableSet
  have hs : U.core r₀ \ U.core r ⊆ (U.core r)ᶜ := fun p hp => hp.2
  set f := (F.stretch G).energyDensity (G.components A)
  have hf : Continuous f := QuaternionBundle.continuous_energyDensity hA₁
  have h1 : ∫ p in U.core r₀ \ U.core r, F'.energyDensity X p ∂T'.volume =
      ∫ x in S.inner '' (U.core r₀ \ U.core r), f x ∂(T.stretch G).volume := by
    refine Eq.trans (setIntegral_congr_fun ((hm le_rfl).diff (hm hrr)) fun p hp => ?_)
      (h.isIdentification_inner.toIsIdentification.setIntegral_image (hs.trans hin) _).symm
    refine Eq.trans ?_ (QuaternionBundle.energyDensity_comp (F := F.stretch G) (F' := F')
      h.isIdentification_inner (hin hp.2) (hA₁.1.isDiffAt _))
    simp only [QuaternionBundle.energyDensity, QuaternionBundle.curvature_congr (hXA p hp.2)]
  have hP : S.cylinderPartᶜ ⊆ {x | W.time x ≤ 1} :=
    fun x hx => (not_lt.1 fun h' => hx (h.mem_cylinderPart h')).trans zero_le_one
  have hint {s : Set M} (hs : s ⊆ S.cylinderPartᶜ) : IntegrableOn f s (T.stretch G).volume :=
    (hf.continuousOn.integrableOn_compact (W.isEndSystem.isCompact_le 1)).mono_set (hs.trans hP)
  have h2 : S.inner '' (U.core r₀ \ U.core r) ⊆ S.cylinderPartᶜ := by
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    exact S.outer_notMem hq (hqp ▸ S.inner.map_source (hin hp.2))
  have h3 : (S.cylinderPart ∪ S.inner '' (U.core r)ᶜ)ᶜ ⊆ S.cylinderPartᶜ :=
    compl_subset_compl.2 subset_union_left
  have h4 : MeasurableSet (S.cylinderPart ∪ S.inner '' (U.core r)ᶜ)ᶜ :=
    (S.isOpen_cylinderPart.union (S.inner.isOpen_image_of_subset_source
      (U.isCompact_core hℓ (by norm_num) (hrr.trans_lt hρ)).isClosed.isOpen_compl
      hin)).measurableSet.compl
  rw [h1, add_comm, ← setIntegral_union (disjoint_right.2 ?_) h4 (hint h2) (hint h3)]
  · refine setIntegral_mono_set (hint (union_subset h2 h3))
      (.of_forall fun x => (F.stretch G).energyDensity_nonneg _ x) (LE.le.eventuallyLE ?_)
    intro x hx
    by_cases hx' : x ∈ S.inner '' (U.core r)ᶜ
    · obtain ⟨p, hp, rfl⟩ := hx'
      exact .inl ⟨p, ⟨not_not.1 fun hp' => hx (.inr ⟨p, hp', rfl⟩), hp⟩, rfl⟩
    · exact .inr fun hx'' => hx''.elim (fun h => hx (.inl h)) hx'
  · rintro x hx ⟨p, hp, rfl⟩
    exact hx (.inr ⟨p, hp.2, rfl⟩)

end CircleSum

end Main

variable [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [MeasurableSpace E'] [BorelSpace E'] (I' : ModelWithCorners ℝ E' H')
  [I'.Boundaryless] (L : Type*) [TopologicalSpace L] [ChartedSpace H' L] [IsManifold I' ∞ L]
  [T2Space L] [CompactSpace L] [MeasurableSpace L] [BorelSpace L]

/-- A tube of the radius `r` is thin in a tube of the radius `r₀` about the same circle if `r` is at
most this multiple of `r₀`.  The constants `η` and `C` are those of a rigid connection. -/
def thinRatio (η C : ℝ) : ℝ :=
  if hη : 0 < η then min (FlatTube.exists_energy_le I' L η C
    |(FlatTube.exists_isShellBound_add I' L).choose| 1 hη one_pos).choose 1 else 1

theorem thinRatio_pos (η C : ℝ) : 0 < thinRatio I' L η C := by
  rw [thinRatio]
  split_ifs with hη
  · exact lt_min (FlatTube.exists_energy_le I' L η C _ 1 hη one_pos).choose_spec.1 one_pos
  · exact one_pos

private theorem exists_choose_eq {α : Type*} {p : α → Prop} (h : ∃ x, p x) :
    ∃ x, h.choose = x ∧ p x := ⟨_, rfl, h.choose_spec⟩

variable (W) in
/-- **Approximate solutions** near a flat connection have small energy off the closed side of the
sum, and there they are near the rigid connection. -/
theorem CircleSum.exists_energy_add_le (η C : ℝ) (hη : 0 < η) : ∃ δ > 0, ∃ C' : ℝ,
    ∀ {T' : MetricFrame I' L 4} {ℓ c ρ r₀ r D s ε : ℝ} {U : FlatTube T' ℓ c (-1) ρ}
      {u : ℝ × EuclideanSpace ℝ (Fin 3) → L} {S : CircleSum N.Slice L M u ℓ} {G : T.Stretch}
      {Q : (M → FormSpace) → M → FormSpace} {F' : QuaternionBundle T'}
      {Q' : (L → FormSpace) → L → FormSpace} {A a : M → FormSpace} {B : L → FormSpace},
      S.IsSplit W G Q F' Q' → U.map = u → U.IsRigid F' Q' B r₀ η C → r₀ ≤ ℓ → 0 < c →
      r₀ < ρ → S.radius 0 < r → r ≤ S.radius 2 → S.radius 2 ≤ r₀ →
      r ≤ thinRatio I' L η C * r₀ →
      F.IsConnection A → F.IsConnection a →
      (∀ p ∈ U.core r₀, p ∉ U.core r → (∀ i j, F.curvature A i j (S.inner p) = 0) ∧
        (∀ i, selfDual (fun i j => (F.stretch G).covExtDeriv (G.components A) (G.components a) i j
          (S.inner p)) i = 0) ∧ (c * r₀) ^ 2 * ‖G.components a (S.inner p)‖ ^ 2 ≤ D) →
      0 ≤ ε → ε ≤ δ → ℓ / r * D ^ 2 * s ^ 4 ≤ ε →
      Integrable (fun x => ∑ i : Fin 3,
        ‖(F.stretch G).selfDualCurvature (G.components (A + s • a)) i x +
          Q (A + s • a) x i.succ‖ ^ 2) (T.stretch G).volume →
      ∫ x, ∑ i : Fin 3, ‖(F.stretch G).selfDualCurvature (G.components (A + s • a)) i x +
          Q (A + s • a) x i.succ‖ ^ 2 ∂(T.stretch G).volume ≤ ε →
      (∀ᶠ R in atTop, W.energy (A + s • a) R ≤ ∫ p, F'.chargeDensity B p ∂T'.volume + ε) →
      (∀ R > 0, (∫ x in {x | W.time x ≤ R} ∩ S.cylinderPart,
          ∑ i : Fin 3, ‖F.curvature (A + s • a) 0 i.succ x‖ ^ 2 ∂T.volume) +
        ∫ x in (S.cylinderPart ∪ S.inner '' (U.core r₀)ᶜ)ᶜ,
          (F.stretch G).energyDensity (G.components (A + s • a)) x ∂(T.stretch G).volume ≤
            C' * ε) ∧
      ∃ X, F'.IsConnection X ∧
        (∀ p ∉ U.core r, X p = G.components (A + s • a) (S.inner p)) ∧
        ∃ u ∈ F'.gaugeGroup, ∫ p in (U.core (16 * r))ᶜ,
          ‖F'.gaugeTransform u X p - B p‖ ^ 4 ∂T'.volume ≤ C' * ε ^ 2 := by
  obtain ⟨K, hK', hK⟩ := exists_choose_eq (FlatTube.exists_isShellBound_add I' L)
  obtain ⟨κ, hκ', hκ, δ, hδ, C₀, h₀⟩ :=
    exists_choose_eq (FlatTube.exists_energy_le I' L η C |K| 1 hη one_pos)
  have hratio : thinRatio I' L η C = min κ 1 := by
    subst hK' hκ'
    exact dif_pos hη
  refine ⟨δ / 2, by positivity, 6 * |C₀| + 3, ?_⟩
  intro T' ℓ c ρ r₀ r D s ε U u S G Q F' Q' A a B h hu hU hℓ hc hρ hr hr₂ hr₂' hrκ hA ha hAa hε hεδ
    hsε hi hint hE
  rw [hratio] at hrκ
  subst hu
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hin := compl_core_subset (U := U) hr.le
  have hr0 : 0 < r := S.radius_pos.trans hr
  have hr₀ : 0 < r₀ := pos_of_mul_pos_right (hr0.trans_le hrκ) (by positivity)
  have hℓ0 : 0 < ℓ := hr₀.trans_le hℓ
  have hrr : r ≤ r₀ := hr₂.trans hr₂'
  have hs : F.IsConnection (A + s • a) := hA.add (ha.const_smul s)
  obtain ⟨A₁, hA₁, hAA₁⟩ := h.exists_inner rfl hc.ne' hr (hrr.trans hρ.le) hA
  obtain ⟨a₁, ha₁, haa₁⟩ := h.exists_inner rfl hc.ne' hr (hrr.trans hρ.le) ha
  have hX : F'.IsConnection (A₁ + s • a₁) := hA₁.add (ha₁.const_smul s)
  have hXA (p : L) (hp : p ∉ U.core r) :
      A₁ + s • a₁ =ᶠ[𝓝 p] G.components (A + s • a) ∘ S.inner := by
    filter_upwards [hAA₁ p hp, haa₁ p hp] with q h1 h2
    simp [h1, h2, G.components_add, G.components_smul]
  have hXA' (p : L) (hp : p ∉ U.core r) :
      (A₁ + s • a₁) p = G.components (A + s • a) (S.inner p) := (hXA p hp).eq_of_nhds
  -- the charge near the circle bounds the energy on the other parts
  have h1 : ∫ p, F'.chargeDensity B p ∂T'.volume =
      ∫ p, F'.chargeDensity (A₁ + s • a₁) p ∂T'.volume := by
    have hq {Y : L → FormSpace} (hY : F'.IsConnection Y) :
        Integrable (F'.chargeDensity Y) T'.volume :=
      (QuaternionBundle.continuous_chargeDensity hY).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    refine sub_eq_zero.1 ((integral_sub (hq hU.isConnection) (hq hX)).symm.trans ?_)
    exact (QuaternionBundle.integral_chargeDensity_sub_eq_zero hX hU.isConnection
      (HasCompactSupport.of_compactSpace _)).2
  rw [h1] at hE
  have h2 {R : ℝ} (hR : 0 < R) := h.integral_add_le rfl hℓ0 hr.le hr₂ (hrr.trans_lt hρ)
    (fun p hp => hU.term_eq_zero hX (U.core_mono hrr hp)) hs hX hXA' hi hint hE hR
  have h3 (R : ℝ) : 0 ≤ ∫ x in {x | W.time x ≤ R} ∩ S.cylinderPart,
      ∑ i : Fin 3, ‖F.curvature (A + s • a) 0 i.succ x‖ ^ 2 ∂T.volume :=
    integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have h4 : 0 ≤ ∫ x in (S.cylinderPart ∪ S.inner '' (U.core r)ᶜ)ᶜ,
      (F.stretch G).energyDensity (G.components (A + s • a)) x ∂(T.stretch G).volume :=
    integral_nonneg fun x => (F.stretch G).energyDensity_nonneg _ x
  have h5 := h.setIntegral_equation_le rfl hℓ0 hr.le hr₂ (hrr.trans_lt hρ) hs hX hXA hi
  -- the shells on which the energy is small
  have hsh : ∀ s', 2 * r ≤ s' → 32 * s' ≤ r₀ → ∀ e ≤ 1,
      ∫ x in U.core (32 * s') \ U.core (s' / 2), F'.energyDensity (A₁ + s • a₁) x ∂T'.volume ≤ e →
      ∃ φ : ℝ → ℝ, U.IsShellBound F' (A₁ + s • a₁) s' φ ∧ (∀ x, φ x ^ 2 ≤ |K| * (e + 2 * ε)) ∧
        s'⁻¹ * ∫ x in (0 : ℝ)..ℓ, φ x ^ 2 ≤ |K| * (e + 2 * ε) := by
    intro s' hs1 hs2 e _ hse
    have he : 0 ≤ e := (integral_nonneg fun x => F'.energyDensity_nonneg _ x).trans hse
    have h6 : K * (e + ℓ / r * D ^ 2 * s ^ 4) ≤ |K| * (e + 2 * ε) :=
      mul_le_mul (le_abs_self K) (by linarith) (by positivity) (abs_nonneg K)
    obtain ⟨φ, hφ, h7, h8⟩ := hK U F' hc hr0 hρ hℓ hA₁ ha₁
      (fun p hp hp' => h.curvature_inner_eq_zero hA (hin hp') (hAA₁ p hp') (hAa p hp hp').1)
      (fun p hp hp' i => (congrArg (selfDual · i) (funext₂ fun m q =>
        covExtDeriv_comp (F := F.stretch G) h.isIdentification_inner (hin hp')
          (((F.isConnection_components G).2 ha).1.isDiffAt _) (hAA₁ p hp') (haa₁ p hp') m q)).trans
            ((hAa p hp hp').2.1 i))
      (fun p hp hp' => (congrArg (fun v => (c * r₀) ^ 2 * ‖v‖ ^ 2)
        (haa₁ p hp').eq_of_nhds).trans_le (hAa p hp hp').2.2) s' hs1 hs2 e hse
    exact ⟨φ, hφ, fun x => (h7 x).trans h6, h8.trans h6⟩
  obtain ⟨h6, h7, v, hv, h8⟩ := h₀ (ε := 2 * ε) hU hℓ0 hc hρ hr0
    (hrκ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr₀.le)) hX (by linarith)
    (by linarith) (h5.trans (hint.trans (by linarith))) (by linarith [h2 one_pos, h3 1]) hsh
  · have h9 : C₀ * (2 * ε) ≤ |C₀| * (2 * ε) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    have h10 : 0 ≤ |C₀| * ε := by positivity
    refine ⟨fun R hR => ?_, A₁ + s • a₁, hX, hXA', v, hv, h8.trans ?_⟩
    · linarith [h2 hR, h.integral_between_le rfl hℓ0 hr.le hrr hρ hs hXA, le_of_abs_le h6]
    · have h11 : C₀ * ε ^ 2 ≤ |C₀| * ε ^ 2 := by gcongr; exact le_abs_self _
      have h12 : 0 ≤ |C₀| * ε ^ 2 := by positivity
      linarith [sq_nonneg ε]

end FurtherProofs.InstantonKnot
