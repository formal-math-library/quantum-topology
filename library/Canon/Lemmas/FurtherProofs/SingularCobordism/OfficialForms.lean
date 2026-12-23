/-
Smooth one-forms over the four-orbifold of a cobordism as smooth one-forms on double covers.
-/
import Canon.InstantonFloer.CobordismSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GradientAt
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.Value
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Connection
import Canon.Lemmas.FurtherProofs.SingularCobordism.CoverPoints
import Canon.Lemmas.FurtherProofs.SingularCobordism.Orbifold

/-!
# Smooth one-forms over the four-orbifold of a cobordism

The forms of a connection over the manifold of an orbifold `ℝ × S³` are smooth one-forms with values
in a bundle of quaternions.  In a gauge near a point they have smooth components, and with the map
of a double cover of `ℝ × S³` to the manifold these become smooth one-forms on the double cover.  So
the path of pairs which such a form reads off the singular set is a smooth one-form of the orbifold,
as solutions over a cobordism are.

## Main results

* `FurtherProofs.Orbifold.IsStructureOf.isOrbifoldForm_of_isCoverAt`: the paths of forms over an
  orbifold which is given in any way.
* `FurtherProofs.Orbifold.IsStructureOf.isOrbifoldForm`: the paths of the forms over the orbifold
  with the cone angle `π` along the surface.
-/

open scoped ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter SingularInstanton Manifold Module
open Metric (sphere)
open FurtherProofs.InstantonKnot (component readPath)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

attribute [local instance] fact_finrank_four

/-- A function which is smooth near a closed set agrees near it with a smooth function. -/
private theorem exists_contDiff_eventuallyEq {V F : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Set V}
    (hA : IsClosed A) {f : V → F} (hf : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y) :
    ∃ g, ContDiff ℝ ∞ g ∧ ∀ x ∈ A, g =ᶠ[𝓝 x] f := by
  set W : Set V := {y | ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ f z}
  have hW : IsOpen W := isOpen_setOfPred_eventually_nhds
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, V)
    hW.isClosed_compl hA (disjoint_left.2 fun x hx hxA => hx (hf x hxA)) (n := (⊤ : ℕ∞))
  rw [eventually_nhdsSet_iff_forall] at h0 h1
  refine ⟨fun y => χ y • f y, contDiff_iff_contDiffAt.2 fun y => ?_, fun x hx => ?_⟩
  · by_cases hy : y ∈ W
    · exact χ.contMDiff.contDiff.contDiffAt.smul hy.self_of_nhds
    · refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
      filter_upwards [h0 y hy] with z hz
      rw [hz, zero_smul]
  · filter_upwards [h1 x hx] with y hy
    rw [hy, one_smul]

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] {T : InstantonKnot.MetricFrame I N 4}
  {F : InstantonKnot.QuaternionBundle T} {k : T.Index} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] {Y : V → N} {b : N → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}

variable (F k Y b) in
/-- The components of a one-form in a gauge, along a map. -/
private def pullForm (i : Fin 3) (u : V) : V →L[ℝ] ℝ :=
  let L (m : Fin 4) : V →ₗ[ℝ] ℝ :=
    (T.isLocalFrameOn k).coeff m (Y u) ∘ₗ (mfderiv 𝓘(ℝ, V) I Y u).toLinearMap
  ∑ m, ⟪F.forms.read k b (Y u) m, imUnit i⟫ • (L m).toContinuousLinearMap

private theorem pullForm_apply (i : Fin 3) (u v : V) : pullForm F k Y b i u v =
    ∑ m, ⟪F.forms.read k b (Y u) m, imUnit i⟫ *
      (T.isLocalFrameOn k).coeff m (Y u) (mfderiv 𝓘(ℝ, V) I Y u v) := by
  rw [pullForm, sum_apply]
  rfl

private theorem contDiffAt_pullForm {u : V} (hk : Y u ∈ T.source k)
    (hY : ∀ᶠ v in 𝓝 u, ContMDiffAt 𝓘(ℝ, V) I ∞ Y v) (hb : F.forms.IsSmoothAt b (Y u)) (i : Fin 3) :
    ContDiffAt ℝ ∞ (pullForm F k Y b i) u := by
  obtain ⟨U, hU, hUo, hu⟩ := eventually_nhds_iff.1 hY
  have hYu := (hU u hu)
  refine Riemannian.contDiffAt_clm_apply fun v => ?_
  have h1 : ContMDiffAt 𝓘(ℝ, V) I.tangent ∞
      (fun u => (⟨Y u, mfderiv 𝓘(ℝ, V) I Y u v⟩ : TangentBundle I N)) u := by
    have h2 := (ContMDiffOn.contMDiffOn_tangentMapWithin (m := ∞)
      (fun y hy => (hU y hy).contMDiffWithinAt) (by simp) hUo.uniqueMDiffOn).contMDiffAt
        ((hUo.preimage (FiberBundle.continuous_proj V (TangentSpace 𝓘(ℝ, V)))).mem_nhds
          (x := (⟨u, v⟩ : TangentBundle 𝓘(ℝ, V) V)) hu)
    refine (h2.comp u (f := fun u => (⟨u, v⟩ : TangentBundle 𝓘(ℝ, V) V))
      (contMDiffAt_vectorSpace_iff_contDiffAt.2 contDiffAt_const)).congr_of_eventuallyEq ?_
    filter_upwards [hUo.mem_nhds hu] with y hy
    exact (tangentMapWithin_eq_tangentMap (p := (⟨y, v⟩ : TangentBundle 𝓘(ℝ, V) V))
      (hUo.uniqueMDiffWithinAt hy) ((hU y hy).mdifferentiableAt (by simp))).symm
  have h2 := ((InstantonKnot.MetricBundle.isSmoothAt_iff hk).1 hb).comp u hYu
  simp only [pullForm_apply]
  refine ContDiffAt.sum fun m _ => ContDiffAt.mul (ContDiffAt.inner ℝ ?_ contDiffAt_const)
    (InstantonKnot.contMDiffAt_coeff_comp (T.isLocalFrameOn k) (T.isOpen_source k) hk h1
      m).contDiffAt
  exact (PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) m : (PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) →L[ℝ]
    ℍ[ℝ]).contDiff.contDiffAt.comp u h2.contDiffAt

private theorem value_eq {u : V} (hk : Y u ∈ T.source k) (hb : ∀ m, (b (Y u) m).re = 0) (v : V) :
    T.value (b (Y u)) (Y u) (mfderiv 𝓘(ℝ, V) I Y u v) =
      ∑ i, pullForm F k Y b i u v • (F.turn k (Y u)).symm (imUnit i) := by
  have h1 (m : Fin 4) : ∑ i, ⟪F.forms.read k b (Y u) m, imUnit i⟫ • imUnit i =
      F.forms.read k b (Y u) m := by
    have h2 : ⟪(1 : ℍ[ℝ]), F.forms.read k b (Y u) m⟫ = 0 := by
      rw [InstantonKnot.MetricBundle.read, F.forms_turn_apply, inner_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [inner_smul_right, Quaternion.inner_def, F.re_turn, hb j]
    simpa using sum_inner_smul_mul_imUnit norm_one h2
  refine (F.turn k (Y u)).injective ((F.turn_value hk b _).trans ?_)
  simp only [map_sum, map_smul, LinearIsometryEquiv.apply_symm_apply, pullForm_apply,
    Finset.sum_smul, mul_comm _ ((T.isLocalFrameOn k).coeff _ _ _), ← smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, h1]

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] {T : InstantonKnot.MetricFrame I N 4}
  {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ : PairPath} {F : InstantonKnot.QuaternionBundle T}
  {p : N → ℝ × ℍ[ℝ]} {y : N} {ξ : TangentSpace I y} {c : Fin 4 → ℝ}

omit [FiniteDimensional ℝ E] in
/-- The value of a one-form on a tangent vector with given components. -/
private theorem value_readPath (h : InstantonKnot.IsCobordismReading W G A₀ R F p)
    (hy : (p y).2 ∈ W (p y).1) (hξ : mfderiv I 𝓘(ℝ, ℝ × ℍ[ℝ]) p y ξ =
      (c 0, ∑ a : Fin 3, c a.succ • ((p y).2 * imUnit a))) (u : PairPath) :
    T.value (readPath R p u y) y ξ = formValue u (p y).1 (p y).2 c := by
  have h1 (ν : Fin 4) : c ν = ∑ μ, T.coeff μ y ξ * R (p y).1 (p y).2 μ ν := by
    have h2 : (c 0, ∑ a : Fin 3, c a.succ • ((p y).2 * imUnit a)) =
        ∑ μ, T.coeff μ y ξ • ((R (p y).1 (p y).2 μ 0,
          ∑ a : Fin 3, R (p y).1 (p y).2 μ a.succ • ((p y).2 * imUnit a)) : ℝ × ℍ[ℝ]) := by
      refine hξ.symm.trans ?_
      conv_lhs => rw [← T.sum_coeff_smul y ξ]
      refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun μ _ => ?_)
      exact (map_smul _ _ _).trans (congrArg (T.coeff μ y ξ • ·) (h.mfderiv_frame μ hy))
    refine Fin.cases ?_ (fun a => ?_) ν
    · simpa [Prod.fst_sum] using congrArg Prod.fst h2
    · have h3 := congrArg Prod.snd h2
      simp only [Prod.snd_sum, Prod.smul_snd, Finset.smul_sum, smul_smul] at h3
      rw [Finset.sum_comm] at h3
      simp only [← Finset.sum_smul] at h3
      rw [← inner_sum_smul_mul_imUnit (h.norm_eq_one y) (fun a => c a.succ) a, h3,
        inner_sum_smul_mul_imUnit (h.norm_eq_one y)]
  have h2 : formValue u (p y).1 (p y).2 c = ∑ ν, c ν • component u ν (p y).1 (p y).2 :=
    (Fin.sum_univ_succ fun ν => c ν • component u ν (p y).1 (p y).2).symm
  rw [h2, T.value_apply]
  simp only [h1, readPath, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

omit [FiniteDimensional ℝ E] in
/-- The covariant derivative of a section along a tangent vector with given components. -/
private theorem value_gradient (h : InstantonKnot.IsCobordismReading W G A₀ R F p)
    (hy : (p y).2 ∈ W (p y).1) (hξ : mfderiv I 𝓘(ℝ, ℝ × ℍ[ℝ]) p y ξ =
      (c 0, ∑ a : Fin 3, c a.succ • ((p y).2 * imUnit a))) {s : N → ℍ[ℝ]} (hs : F.IsDiffAt s y) :
    mfderiv I 𝓘(ℝ, ℍ[ℝ]) s y ξ =
      T.value (F.gradient s y) y ξ - ⁅formValue A₀ (p y).1 (p y).2 c, s y⁆ := by
  obtain ⟨k, hk, h1⟩ := h.exists_gauge hy
  have h2 : F.read k s =ᶠ[𝓝 y] s := by
    filter_upwards [(T.isOpen_source k).mem_nhds hk] with z hz using (h1 z hz).2.2.1 _
  have h3 (μ : Fin 4) : F.gradient s y μ =
      Manifold.frameDeriv T.frame μ s y + ⁅readPath R p A₀ y μ, s y⁆ := by
    have h4 := InstantonKnot.MetricBundle.turn_deriv hk hs μ
    rw [(h1 y hk).2.2.1, F.form_apply, (h1 y hk).2.2.2, h2.self_of_nhds, Manifold.frameDeriv,
      h2.mfderiv_eq] at h4
    exact h4
  rw [← value_readPath h hy hξ, T.value_apply, T.value_apply]
  simp only [h3, smul_add, Finset.sum_add_distrib, Ring.lie_def, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, smul_sub, Finset.sum_sub_distrib, add_sub_cancel_right]
  conv_lhs => rw [← T.sum_coeff_smul y ξ]
  exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun μ _ => map_smul _ _ _)

end

variable {S : Set (ℝ × ℍ[ℝ])} {G R : Gram4} {W : ℝ → Set ℍ[ℝ]} {A₀ u : PairPath}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- **Smooth forms over an orbifold** which is `ℝ × S³` with the cone angle `π` along the surface:
the path of pairs which such a form reads off the singular set is smooth on the double covers. -/
theorem IsStructureOf.isOrbifoldForm_of_isCoverAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
    [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 4} {F : QuaternionBundle T}
    {j : X → ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hD : IsStructureOf D S G)
    (hj : ∀ y : Cover I X, D.IsCoverAt I (j ∘ proj) y) (hjs : Function.Surjective j)
    (h : IsCobordism W G A₀ R F (cylinderPoint ∘ j)) (hW : ∀ t, ∀ x ∈ W t, (t, x) ∉ S)
    {a : X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (ha : F.IsConnection a)
    (hu : ∀ q, toQuaternion (j q).2 ∈ W (j q).1 → a q = readPath R (cylinderPoint ∘ j) u q) :
    IsOrbifoldForm S W G A₀ u := by
  intro t₀ x₀ hx₀
  obtain ⟨q, hq⟩ := exists_cylinderPoint_eq (p := (t₀, x₀)) hx₀
  obtain ⟨x, rfl⟩ := hjs q
  set y : Cover I X := lift x
  have hE : finrank ℝ E = 4 := (finrank_eq_card_basis ((T.cover.isLocalFrameOn _).toBasisAt
    (T.cover.mem_source_index y))).trans (by simp)
  obtain ⟨U, ζ, Q, Y, hU, hζ, hQ, hY⟩ := hD.exists_isCoverLiftAt hE (hj y)
    ((congrArg (fun x => cylinderPoint (j x)) (proj_lift x)).trans hq)
  set k := T.cover.index y
  let A : Set (ℝ × ℍ[ℝ] × ℂ) := {t₀} ×ˢ {x₀} ×ˢ {w | w ^ 2 = ζ t₀ x₀}
  have hA : IsClosed A := isClosed_singleton.prod
    (isClosed_singleton.prod (isClosed_eq (by fun_prop) continuous_const))
  have hYA : ∀ v ∈ A, ∀ᶠ u in 𝓝 v,
      IsCoverLiftAt I (j ∘ proj) U ζ Y u ∧ Y u ∈ T.cover.source k := by
    rintro ⟨_, _, w⟩ ⟨rfl, rfl, hw⟩
    obtain ⟨h1, h2⟩ := hY w hw
    exact h2.and (h2.self_of_nhds.contMDiffAt.continuousAt.eventually
      ((T.cover.isOpen_source k).mem_nhds (h1.symm ▸ T.cover.mem_source_index y)))
  let s (i : Fin 3) (z : Cover I X) : ℍ[ℝ] := (F.onCover.turn k z).symm (imUnit i)
  have hs (i : Fin 3) {z} (hz : z ∈ T.cover.source k) : F.onCover.IsSmoothAt (s i) z :=
    (InstantonKnot.MetricBundle.isSmoothAt_iff hz).2 ((contMDiffAt_const (c := imUnit i)
      ).congr_of_eventuallyEq (.of_forall fun z => LinearIsometryEquiv.apply_symm_apply _ _))
  have hs0 (i : Fin 3) z : (s i z).re = 0 := by
    rw [← F.onCover.re_turn (k := k) z, LinearIsometryEquiv.apply_symm_apply, re_imUnit]
  have hΛ {b : Cover I X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
      (hb : ∀ z ∈ T.cover.source k, F.onCover.forms.IsSmoothAt b z) (i : Fin 3) :
      ∃ Λ : ℝ × ℍ[ℝ] × ℂ → (ℝ × ℍ[ℝ] × ℂ) →L[ℝ] ℝ, ContDiff ℝ ∞ Λ ∧
        ∀ v ∈ A, Λ =ᶠ[𝓝 v] pullForm F.onCover k Y b i := by
    refine exists_contDiff_eventuallyEq hA fun v hv => ?_
    filter_upwards [(hYA v hv).eventually_nhds] with u hu
    exact contDiffAt_pullForm hu.self_of_nhds.2 (hu.mono fun _ h => h.1.contMDiffAt)
      (hb _ hu.self_of_nhds.2) i
  have ha' := QuaternionBundle.isConnection_comp_proj_iff.2 ha
  choose Λ hΛs hΛe using hΛ fun z _ => ha'.1.isSmoothAt z
  choose Ω hΩs hΩe using fun i => hΛ fun z hz => (hs i hz).gradient
  obtain ⟨O, hO, hxO, h1⟩ := exists_forall_mem_doubleCover hζ hx₀ hU fun w hw =>
    have h : (t₀, x₀, w) ∈ A := ⟨rfl, rfl, hw⟩
    ((hYA _ h).and (eventually_all.2 fun i => hΛe i _ h)).and
      (eventually_all.2 fun i => eventually_all.2 fun j => hΩe i j _ h)
  refine ⟨U ∩ O, ζ, 3, fun i v => s i (Y v), Λ, Ω, ⟨hU, hxO⟩, hζ.inter hO, ⟨Q, hQ.contDiff,
    hQ.apply_smul, fun t x w hx hw c => hQ.sum_eq c ⟨hx.1, hx.2.1.1, hx.2.2⟩ hw,
    fun t x w hx c z => hQ.pos ⟨hx.1, hx.2.1.1, hx.2.2⟩⟩, hΛs, hΩs, fun t x w hx hxW => ?_⟩
  obtain ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩ := h1 (t, x, w) ⟨hx.1, hx.2.1.2, hx.2.2⟩
  have hxU : (t, x, w) ∈ doubleCover U ζ := ⟨hx.1, hx.2.1.1, hx.2.2⟩
  have h6 := h2.contMDiffAt.mdifferentiableAt (by simp)
  have h7 := h2.proj_eq hxU
  have hw : w ≠ 0 := by
    rintro rfl
    exact hW t x hxW ((hζ.2.2.1 t x hx.1 hx.2.1.1).1 (by simp [← hx.2.2]))
  set z := Y (t, x, w)
  have hzW : toQuaternion (j (proj z)).2 ∈ W (j (proj z)).1 :=
    (congrArg (fun q : ℝ × ℍ[ℝ] => q.2 ∈ W q.1) h7).mpr hxW
  have h8 (i : Fin 3) : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (s i) z := by
    obtain ⟨l, hl, h9⟩ := h.isReading.exists_gauge hzW
    refine (((InstantonKnot.MetricBundle.isSmoothAt_iff hl).1
      (hs i h3)).congr_of_eventuallyEq ?_).mdifferentiableAt (by simp)
    filter_upwards [(T.cover.isOpen_source l).mem_nhds hl] with z hz using ((h9 z hz).2.2.1 _).symm
  refine ⟨fun i => ⟨(LinearIsometryEquiv.norm_map _ _).trans (norm_imUnit i), hs0 i z,
    ((h8 i).comp (t, x, w) h6).differentiableAt⟩, fun c => ?_⟩
  set v := liftVector x c (surfaceDeriv ζ (t, x) c / (2 * w))
  set η : TangentSpace I z := mfderiv 𝓘(ℝ, ℝ × ℍ[ℝ] × ℂ) I Y (t, x, w) v
  have h9 : mfderiv I 𝓘(ℝ, ℝ × ℍ[ℝ]) (cylinderPoint ∘ j ∘ proj) z η =
      (c 0, ∑ a : Fin 3, c a.succ • (toQuaternion (j (proj z)).2 * imUnit a)) := by
    have h10 := mfderiv_comp (t, x, w) (h.isReading.contMDiff.mdifferentiableAt (x := z) (by simp))
      h6
    rw [mfderiv_eq_fderiv] at h10
    refine (congrArg (fun L : ℝ × ℍ[ℝ] × ℂ →L[ℝ] ℝ × ℍ[ℝ] => L v) h10).symm.trans
      ((h2.fderiv_eq hxU (mul_div_cancel₀ _ (by simpa using hw))).trans ?_)
    rw [show toQuaternion (j (proj z)).2 = x from congrArg Prod.snd h7]
  have h10 (u : PairPath) :
      formValue u (j (proj z)).1 (toQuaternion (j (proj z)).2) c = formValue u t x c :=
    congrArg (fun q : ℝ × ℍ[ℝ] => formValue u q.1 q.2 c) h7
  refine ⟨?_, fun i => ?_⟩
  · simp only [h4]
    rw [← value_eq h3 (ha'.2 z) v]
    exact (h10 u).symm.trans ((value_readPath h.isReading hzW h9 u).symm.trans
      (congrArg (fun b => T.cover.value b z η) (hu (proj z) hzW).symm))
  · simp only [h5]
    rw [← value_eq h3 (fun m => InstantonKnot.QuaternionBundle.re_deriv_eq_zero (hs i h3).isDiffAt
      (hs0 i)) v]
    have h11 := mfderiv_comp (t, x, w) (h8 i) h6
    rw [mfderiv_eq_fderiv] at h11
    refine eq_sub_iff_add_eq.1 ((congrArg (fun L : ℝ × ℍ[ℝ] × ℂ →L[ℝ] ℍ[ℝ] => L v) h11).trans
      ((value_gradient h.isReading hzW h9 (hs i h3).isDiffAt).trans ?_))
    exact congrArg (fun q => T.cover.value (F.onCover.gradient (s i) z) z η - ⁅q, s i z⁆) (h10 A₀)

/-- **Smooth forms over the orbifold**: the path of pairs which such a form reads off the singular
set is a smooth one-form of the orbifold. -/
theorem IsStructureOf.isOrbifoldForm
    {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4}
    {F : QuaternionBundle T} (hD : IsStructureOf D S G)
    (h : IsCobordism W G A₀ R F fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (q.1, toQuaternion q.2)) (hW : ∀ t, ∀ x ∈ W t, (t, x) ∉ S)
    {a : ConeManifold D → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (ha : F.IsConnection a)
    (hu : ∀ q : ConeManifold D, toQuaternion q.2 ∈ W q.1 →
      a q = readPath R (fun q : ConeManifold D => (q.1, toQuaternion q.2)) u q) :
    IsOrbifoldForm S W G A₀ u :=
  hD.isOrbifoldForm_of_isCoverAt (X := ConeManifold D) (j := id) ConeManifold.isCoverAt
    Function.surjective_id h hW ha hu

end FurtherProofs.Orbifold
