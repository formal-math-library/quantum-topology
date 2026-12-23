/-
Limits of approximate solutions over a cobordism of links have smooth transforms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.EndCut
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SobolevBound
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ExactLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.RoughLimit
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.WeakComposites
import Canon.Lemmas.FurtherProofs.SingularCobordism.EquationNorm
import Canon.Lemmas.FurtherProofs.SingularCobordism.OfficialSolutions
import Canon.Lemmas.FurtherProofs.SingularCobordism.ReadLimits
import Canon.Lemmas.FurtherProofs.SingularCobordism.ReferenceNorm
import Canon.Lemmas.FurtherProofs.SingularCobordism.SmoothForms
import Canon.Lemmas.FurtherProofs.SingularCobordism.SobolevConnections
import Canon.Lemmas.FurtherProofs.SingularCobordism.TameOrbifold
import Canon.Lemmas.FurtherProofs.SingularCobordism.WeakGauge
import Canon.Lemmas.FurtherProofs.SingularForms.CriticalPoints

/-!
# Limits of approximate solutions over a cobordism

Over a cobordism of links let smooth connections which are equal to given critical connections far
out on the ends converge in `L²_k`, with `k ≥ 3`, and let the left side of the perturbed equation of
anti-self-duality tend to zero in `L²`.  Then a gauge transformation carries the limit to a smooth
solution with the same limits on the ends.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.exists_isSolution_of_mem_sobolevSolutions`: the forms over
  the orbifold.
* `SingularInstanton.CobordismData.exists_isInstanton_of_mem_sobolevSolutions`: **solutions of class
  `L²_k`** are smooth up to gauge.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set SingularInstanton MeasureTheory Filter
open Metric (sphere)
open FurtherProofs.InstantonKnot (IsSmoothOver component readPath)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace (continuous_proj lift proj proj_lift)

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I X 4} {F : QuaternionBundle T}
  {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}

/-- Connections which are equal to critical connections far out solve the equation there. -/
private theorem exists_equation_eq_zero {P : Perturbation F}
    (hP : ∀ k, ∃ R, (W.toEnd k).IsSliceTermAfter P.toFun R)
    {B : ∀ k, {B // (N k).term.IsCritical B}} {A : X → FormSpace} (hA : A ∈ W.constant B) :
    ∃ R, ∀ x, R < W.time x → P.equation A x = 0 := by
  obtain ⟨hA, r, hr⟩ := hA
  choose R hR using hP
  obtain ⟨L, hL⟩ := (finite_range R).bddAbove
  refine ⟨max (max L r) 0, fun x hx => ?_⟩
  obtain ⟨h1, h0⟩ := max_lt_iff.1 hx
  obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq h0
  rw [W.isEndSystem.apply_map k p hp] at h1 h0
  obtain ⟨h1, h2⟩ := max_lt_iff.1 h1
  exact (QuaternionBundle.End.IsConstantAfter.equation_eq_zero (e := W.toEnd k)
    ⟨B k, rfl, hr k⟩ (hR k) hA h2 ((hL (mem_range_self k)).trans_lt h1) h0).1

end Ends

section Cobordism

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
  [SigmaCompactSpace X] [Nonempty X] {T : MetricFrame I X 4} {F : QuaternionBundle T}
  {V : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ A₁ A : PairPath} {r : X → ℝ × ℍ[ℝ]} {κ : Type*} [Finite κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {P : ℝ → Form → Form} {Q : Perturbation F}
  {a : X → FormSpace} {B : ∀ k, {B // (N k).term.IsCritical B}} {𝒯 : Set PairPath} {k : ℕ}

/-- **Connections of a Sobolev class which solve the equation** over a cobordism have smooth
transforms over its orbifold. -/
theorem IsCobordism.exists_isSolution_of_mem_sobolevSolutions (h : IsCobordism V G A₀ R F r)
    (hQ : IsPathTermOf F V R A₀ r P Q.toFun)
    (hW : ∀ U : Set X, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hQW : ∀ k, ∃ R, (W.toEnd k).IsSliceTermAfter Q.toFun R)
    (hB : ∀ k, (N k).bundle.IsIrreducible (B k).1) (ha : a ∈ W.constant B)
    (haA : ∀ x, (r x).2 ∈ V (r x).1 → a x = readPath R r (A₁ - A₀) x)
    (h𝒯 : ∀ u ∈ 𝒯, ∃ b, F.IsConnection b ∧ HasCompactSupport b ∧
      ∀ x, (r x).2 ∈ V (r x).1 → b x = readPath R r u x) (hk : 3 ≤ k)
    (hA : A ∈ sobolevSolutions 𝒯 V G P A₁ k) :
    ∃ (b : ℕ → X → FormSpace) (b₀ c : X → FormSpace) (u : X → ℍ[ℝ]), (∀ n, F.IsConnection (b n)) ∧
      TendstoUniformly b b₀ atTop ∧ (∀ᵐ x ∂T.volume, b₀ x = readPath R r (A - A₀) x) ∧
        F.IsSolution Q.toFun c ∧ c ∈ W.near B ∧ F.IsWeakGauge b₀ c u := by
  obtain ⟨⟨ψ, hψ, hc⟩, hs⟩ := hA
  choose b hb hbc hbψ using fun n => h𝒯 (ψ n) (hψ n)
  have hψs (n : ℕ) := h.isSmoothOver_component_of_isConnection (hb n) (hbψ n)
  -- the forms over the orbifold
  obtain ⟨K, hK⟩ := h.exists_sobolevNormSq_le W ha.1 haA (ha.2.imp fun R hR k y s t hs ht =>
    (hR k s y hs).trans (hR k t y ht).symm) k
  have hsub (n m : ℕ) (μ : Fin 4) : IsSmoothOver V (component (ψ n - ψ m) μ) :=
    ((hψs n μ).sub (hψs m μ)).congr fun p hp => μ.cases rfl fun _ => rfl
  have h1 : Tendsto (fun n : ℕ × ℕ => ∫⁻ x, F.forms.orderSize k (b n.1 - b n.2) x ^ 2 ∂T.volume)
      atTop (𝓝 0) := by
    have h2 := ENNReal.Tendsto.const_mul (a := K) hc.1 (.inr ENNReal.coe_ne_top)
    rw [mul_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun n => (hK _ _ ((hb n.1).1.sub (hb n.2).1) (hsub n.1 n.2) fun x hx => ?_).2
    refine sub_eq_iff_eq_add.2 ?_
    rw [hbψ _ _ hx, hbψ _ _ hx, ← InstantonKnot.readPath_add, sub_add_cancel]
  obtain ⟨b₀, hb₀⟩ := W.exists_tendstoUniformly hk (fun n => (hb n).1) h1
  have h2 : Tendsto (fun n : ℕ × ℕ => ∫⁻ x, F.forms.orderSize 2 (b n.1 - b n.2) x ^ 2 ∂T.volume)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) fun n =>
      lintegral_mono fun x => pow_le_pow_left' (MetricBundle.orderSize_le_orderSize (by omega)) 2
  -- the left side of the equation
  have h3 : Tendsto (fun n => eLpNorm (Q.equation (a + b n)) 2 T.volume) atTop (𝓝 0) := by
    have h4 (n : ℕ) (x : X) (hx : (r x).2 ∈ V (r x).1) :
        (a + b n) x = readPath R r (A₁ + ψ n - A₀) x := by
      rw [Pi.add_apply, haA x hx, hbψ n x hx, ← InstantonKnot.readPath_add, sub_add_eq_add_sub]
    have h5 (n : ℕ) : 2 * eLpNorm (Q.equation (a + b n)) 2 T.volume ^ 2 =
        equationNormSq V G P (A₁ + ψ n) :=
      h.eLpNorm_equation_sq (ha.1.add (hb n)) (h4 n)
        (h.isSmoothOver_component_of_isConnection (ha.1.add (hb n)) (h4 n)) hQ
    have h6 := ((ENNReal.Tendsto.const_mul (a := 2⁻¹) (hs ψ hψ hc)
      (.inr (by simp))).ennrpow_const ((2 : ℕ) : ℝ)⁻¹)
    rw [mul_zero, ENNReal.zero_rpow_of_pos (by positivity)] at h6
    refine h6.congr fun n => ?_
    rw [← h5, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul,
      ENNReal.pow_rpow_inv_natCast two_ne_zero]
  obtain ⟨c, u, hcs, hcB, hu⟩ := Q.exists_isSolution_of_tendstoUniformly W hW hB T.finrank_eq ha
    (exists_equation_eq_zero hQW ha) hb hbc hb₀ h2 h3
  refine ⟨fun n => a + b n, a + b₀, c, u, fun n => ha.1.add (hb n), ?_, ?_, hcs, hcB, hu⟩
  · refine Metric.tendstoUniformly_iff.2 fun δ hδ => ?_
    filter_upwards [Metric.tendstoUniformly_iff.1 hb₀ δ hδ] with n hn x
    exact (dist_add_left _ _ _).trans_lt (hn x)
  · filter_upwards [h.ae_tendsto_readPath hc.2, h.ae_mem] with x hx hxV
    rw [Pi.add_apply, haA x hxV, tendsto_nhds_unique (hb₀.tendsto_at x) (hx.congr fun n =>
      (hbψ n x hxV).symm), ← InstantonKnot.readPath_add, add_comm, sub_add_sub_cancel]

end Cobordism

section Data

variable {Z : Set (ℝ × ℍ[ℝ])}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}

/-- The forms over the orbifold of one-forms with compact support over the complement. -/
theorem hasCompactSupport_of_eq_zero {V : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ u : PairPath}
    (h : IsCobordism V G A₀ R F fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (q.1, toQuaternion q.2)) (hu : ∃ L, ∀ t, L < |t| → u t = 0) {b : ConeManifold D → FormSpace}
    (hb : F.IsConnection b) (hbu : ∀ q : ConeManifold D, toQuaternion q.2 ∈ V q.1 →
      b q = readPath R (fun q : ConeManifold D => (q.1, toQuaternion q.2)) u q) :
    HasCompactSupport b := by
  obtain ⟨L, hL⟩ := hu
  have hK : IsCompact {q : ConeManifold D | |q.1| ≤ L} := by
    have h1 : {q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | |q.1| ≤ L} =
        Icc (-L) L ×ˢ univ := by
      ext q
      simp [abs_le]
    exact h1 ▸ isCompact_Icc.prod isCompact_univ
  refine .intro hK fun q hq => ?_
  have h3 := InstantonKnot.MetricBundle.IsSmoothAt.eq_of_dense (F := F.onCover.forms)
    (s := b ∘ proj) (t := 0) (x := lift q) (hb.1.isSmoothAt q)
    (InstantonKnot.MetricBundle.isSmooth_zero.isSmoothAt _) h.dense <| by
      have h4 := (continuous_proj (I := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)))
        (X := ConeManifold D)).continuousAt (x := lift q)
      rw [ContinuousAt, proj_lift] at h4
      have h5 : Continuous fun q : ConeManifold D => |q.1| :=
        continuous_abs.comp (continuous_fst (X := ℝ) (Y := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      filter_upwards [h4.eventually (h5.continuousAt.eventually_const_lt (not_le.1 hq))]
        with y hy hyV
      refine (hbu _ hyV).trans (PiLp.ext fun μ => ?_)
      have h6 (ν : Fin 4) : component u ν (proj y).1 (toQuaternion (proj y).2) = 0 := by
        refine ν.cases ?_ fun k => ?_ <;> simp [component, hL _ hy]
      simp [readPath, h6]
  rwa [Function.comp_apply, proj_lift] at h3

variable [MeasurableSpace (ConeManifold D)] [BorelSpace (ConeManifold D)] {N₁ N₀ : SliceDatum (𝓡 3)}
  [ConnectedSpace N₁.Slice] [ConnectedSpace N₀.Slice]
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N₁.Slice)]
  [CompactSpace (OrbifoldSpace.Cover (𝓡 3) N₀.Slice)]
  {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {R : Gram4} {R₁ R₀ : Gram}
  {M₁ M₀ β₁ β₀ : Form} {r₁ : N₁.Slice → ℍ[ℝ]} {r₀ : N₀.Slice → ℍ[ℝ]} {n₁ n₀ k : ℕ}
  {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {c : CobordismData Z a₁ a₀} {S₁ : SliceTerm N₁.bundle}
  {S₀ : SliceTerm N₀.bundle} {A : PairPath}

/-- **Instantons of class `L²_k`** over a cobordism of links, for `k ≥ 3`: a gauge transformation
carries them to smooth ones with the same limits. -/
theorem _root_.SingularInstanton.CobordismData.IsOverOrbifold.exists_isInstanton
    (h : c.IsOverOrbifold W R R₁ R₀ r₁ r₀ S₁ S₀)
    (hβ₁ : β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (hβ₀ : β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation) (hk : 3 ≤ k)
    (hA : A ∈ c.sobolevSolutions β₁ β₀ k) :
    ∃ A' ∈ sobolevGaugeOrbit c.complement A, c.IsInstanton β₁ β₀ A' := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isConnected_iff_connectedSpace.1
      (isConnected_sphere (by simp [← Module.finrank_eq_rank]) _ zero_le_one)
  have : ConnectedSpace (ConeManifold D) :=
    inferInstanceAs (ConnectedSpace (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  have : SigmaCompactSpace (ConeManifold D) :=
    inferInstanceAs (SigmaCompactSpace (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  have hc (e : Fin 1 ⊕ Fin 1) :
      ConnectedSpace (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) e).Slice := by
    rcases e with e | e <;> assumption
  have hcc (e : Fin 1 ⊕ Fin 1) : CompactSpace (OrbifoldSpace.Cover (𝓡 3)
      (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) e).Slice) := by
    rcases e with e | e <;> assumption
  have hN (e : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) e).term.IsRegular := by
    rcases e with e | e
    · exact h.isSphere₁.isRegular h.isTermOf₁ fun β hβ => (a₁.isAdmissible.1 β hβ).1
    · exact h.isSphere₀.isRegular h.isTermOf₀ fun β hβ => (a₀.isAdmissible.1 β hβ).1
  obtain ⟨Q, hQ, hQW⟩ := h.isCobordism.exists_preservesDecay h.isSphere₁ h.isSphere₀ h.isReadAt₁
    h.isReadAt₀ (fun t ht x hx => (c.model_ends.1 t ht.le x hx).2)
    (fun t ht x hx => (c.model_ends.2 t (le_of_lt ht) x hx).2) h.isTermOf₁ h.isTermOf₀
    h.isTermOf_secondary₁ h.isTermOf_secondary₀
  obtain ⟨a, ha, haA, e₁, e₀⟩ := h.isCobordism.exists_isConnection_reference h.isSphere₁
    h.isSphere₀ h.isReadAt₁ h.isReadAt₀ hβ₁.1 hβ₀.1
  let B : ∀ e, {B // (Sum.elim (fun _ : Fin 1 => N₁) (fun _ : Fin 1 => N₀) e).term.IsCritical B}
    | .inl _ => ⟨_, (h.isSphere₁.isCritical_toForm_iff h.isTermOf₁ hβ₁.1).2 hβ₁.2⟩
    | .inr _ => ⟨_, (h.isSphere₀.isCritical_toForm_iff h.isTermOf₀ hβ₀.1).2 hβ₀.2⟩
  have haB : a ∈ W.constant B := ⟨ha.1, 1, fun e t y ht => by
    rcases e with e | e <;> obtain rfl := Subsingleton.elim e 0
    · exact e₁ t (by linarith [show 1 < -1 * t from ht]) y
    · exact e₀ t (by linarith [show 1 < 1 * t from ht]) y⟩
  have hW (U : Set (ConeManifold D)) (hU : IsClopen U) (hne : U.Nonempty) :
      ∃ y ∈ U, 0 < W.time y := by
    obtain rfl := (isClopen_iff.1 hU).resolve_left hne.ne_empty
    obtain ⟨y⟩ : Nonempty N₁.Slice := inferInstance
    have hy := ((W.endAt (.inl 0)).mem_source_map (-1, y)).2
      (show (0 : ℝ) < -1 * -1 by norm_num)
    exact ⟨_, mem_univ _, by
      rw [W.isEndSystem.apply_map (.inl 0) (-1, y) hy]
      exact (show (0 : ℝ) < -1 * -1 by norm_num)⟩
  obtain ⟨b, b₀, f, u, hb, hb₀, hbA, hf, hfB, hu⟩ :=
    h.isCobordism.exists_isSolution_of_mem_sobolevSolutions hQ hW hQW.exists_isSliceTermAfter
      (fun e φ hφ h0 => (hN e).eq_zero_of_covForm (B e).2 ⟨hφ, .of_compactSpace _, h0⟩) haB haA
      (fun u hu => by
        have hs (μ : Fin 4) : IsSmoothOver c.complement (component u μ) :=
          μ.cases hu.2.1.1 hu.2.1.2.1
        obtain ⟨b, hb, hbu⟩ := h.isStructureOf.exists_isConnection h.isCobordism
          (fun t x hx => hx.2.1) hu.1 hs
        exact ⟨b, hb, hasCompactSupport_of_eq_zero h.isCobordism hu.2.2 hb hbu, hbu⟩) hk hA
  obtain ⟨g, hg, A₁, hA₁, hA₁B, δ, hδ, hd⟩ := W.exists_orderSize_sub_le_exp_of_mem_near hN
    hf.isConnection hfB fun e => (hQW.exists_isSliceTermAfter e).imp fun R hR =>
      hR.isSolutionAfter hf
  obtain ⟨C, hC⟩ := hd 1
  have hgf := Perturbation.isSolution_gaugeTransform hf hg
  refine ⟨_, ?_, c.isInstanton_ofPath h.isStructureOf h.isCobordism h.isSphere₁ h.isSphere₀
    h.isReadAt₁ h.isReadAt₀ hQ hβ₁.1 hβ₀.1 hgf fun B' b' hb' hbB hb₁ hb₀ =>
      h.isCobordism.sub_mem_cobordismSections h.isReadAt₁ h.isReadAt₀ hgf.isConnection hA₁
        (hA₁B (.inl 0)) (hA₁B (.inr 0)) hδ hb' hbB hb₁ hb₀ hQ hQW hC⟩
  exact h.isCobordism.mem_sobolevGaugeOrbit hb hb₀ hgf.isConnection
    (hu.trans (QuaternionBundle.isWeakGauge_gaugeTransform hg)) hbA
      (h.isCobordism.eq_readPath_ofPath _)

end Data

end FurtherProofs.Orbifold

namespace SingularInstanton.CobordismData

open FurtherProofs.Orbifold

/-- **Instantons of class `L²_k`** over a cobordism of links with tame data, for `k ≥ 3`: a gauge
transformation of class `C¹` carries them to smooth ones between the same critical connections. -/
theorem exists_isInstanton_of_mem_sobolevSolutions {n₁ n₀ k : ℕ}
    {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
    {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ β₁ β₀ : Form}
    {a₁ : AuxData Γ₁ M₁} {a₀ : AuxData Γ₀ M₀} {S : Set (ℝ × ℍ[ℝ])} {A : PairPath}
    (c : CobordismData S a₁ a₀) (hs₁ : IsTame Γ₁.complement a₁.metric M₁ c.secondary₁)
    (hs₀ : IsTame Γ₀.complement a₀.metric M₀ c.secondary₀)
    (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (hβ₁ : β₁ ∈ criticalSet Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (hβ₀ : β₀ ∈ criticalSet Γ₀.complement a₀.metric M₀ a₀.perturbation) (hk : 3 ≤ k)
    (hA : A ∈ c.sobolevSolutions β₁ β₀ k) :
    ∃ A' ∈ sobolevGaugeOrbit c.complement A, c.IsInstanton β₁ β₀ A' := by
  obtain ⟨D, T, F, N₁, N₀, _, _, _, _, W, R, R₁, R₀, r₁, r₀, S₁, S₀, h⟩ :=
    c.exists_isOverOrbifold hs₁ hs₀ ha₁ ha₀
  borelize (ConeManifold D)
  exact h.exists_isInstanton hβ₁ hβ₀ hk hA

end SingularInstanton.CobordismData
