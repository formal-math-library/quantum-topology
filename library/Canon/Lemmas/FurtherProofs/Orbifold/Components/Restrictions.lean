/-
The perturbed Chern-Simons function over the parts of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Spaces
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.Pointwise
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationProd
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationIntegral
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.Orbifold.Good.NearTerms
import Canon.Lemmas.FurtherProofs.Orbifold.PointIndex.FarOut

/-!
# The perturbed Chern-Simons function over a disjoint union

Let a closed three-orbifold be the disjoint union of finitely many parts, and let the gradient of a
slice term over each part depend on the connection over this part only.  Then critical connections,
instantons and obstructions restrict to the parts, and the indices add up.

## Main definition

* `FurtherProofs.Orbifold.SliceTerm.AreRestrictions`: the restrictions of a slice term.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.AreRestrictions.isRegular`: non-degenerate critical
  connections.
* `FurtherProofs.Orbifold.SliceTerm.AreRestrictions.isRegularWith_empty`: regular instantons.
* `FurtherProofs.Orbifold.SliceTerm.AreRestrictions.surjective_sliceDeriv_iff`,
  `FurtherProofs.Orbifold.SliceTerm.AreRestrictions.index_sliceDeriv`: the linearised equation.
-/

open scoped NNReal Quaternion RealInnerProductSpace Topology
open MeasureTheory Set
open FurtherProofs.InstantonKnot (timeSlice toForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {κ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : κ → Type*} [∀ k, TopologicalSpace (N k)] [∀ k, OrbifoldSpace I' (N k)]

/-- The parts of the cylinder. -/
theorem MetricFrame.AreParts.cylinder {n : ℕ} {T : MetricFrame I M n}
    {T' : ∀ k, MetricFrame I' (N k) n} {j : ∀ k, OpenPartialHomeomorph (N k) M}
    (h : AreParts T' T j) : AreParts (fun k => (T' k).cylinder) T.cylinder
      fun k => (OpenPartialHomeomorph.refl ℝ).prod (j k) where
  isIdentification k := (h.isIdentification k).cylinder
  source_eq k := by simp [h.source_eq]
  existsUnique p := by simpa using h.existsUnique p.2

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] [∀ k, MeasurableSpace (N k)] [∀ k, BorelSpace (N k)] {T : MetricFrame I M 3}
  {T' : ∀ k, MetricFrame I' (N k) 3} {F : QuaternionBundle T} {F' : ∀ k, QuaternionBundle (T' k)}

namespace SliceTerm

/-- The terms `S' k` over the parts of an orbifold are the restrictions of the term `S`. -/
structure AreRestrictions (S' : ∀ k, SliceTerm (F' k)) (S : SliceTerm F)
    (j : ∀ k, OpenPartialHomeomorph (N k) M) : Prop where
  areParts : MetricFrame.AreParts T' T j
  isIdentification (k : κ) : (F' k).IsIdentification F.toMetricBundle (j k)
  toFun_comp (k : κ) {a : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} : F.IsConnection a →
    (S' k).toFun (a ∘ j k) = S.toFun a ∘ j k

namespace AreRestrictions

variable {S' : ∀ k, SliceTerm (F' k)} {S : SliceTerm F} {j : ∀ k, OpenPartialHomeomorph (N k) M}
  (h : AreRestrictions S' S j) {a b : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {k : κ}
include h

private theorem mem_source (x : N k) : x ∈ (j k).source := h.areParts.source_eq k ▸ mem_univ x

variable [I.Boundaryless] [I'.Boundaryless]

theorem isConnection_comp (ha : F.IsConnection a) : (F' k).IsConnection (a ∘ j k) :=
  ⟨MetricBundle.isSmooth_iff.2 fun x => ((h.isIdentification k).forms.isSmoothAt_comp_iff
    (h.mem_source x)).2 (ha.1.isSmoothAt _), fun _ => ha.2 _⟩

/-- The derivatives of the gradients. -/
theorem deriv_comp (ha : F.IsConnection a) (hb : F.IsConnection b) :
    (S' k).deriv (a ∘ j k) (b ∘ j k) = S.deriv a b ∘ j k := by
  funext x
  have h1 := (S' k).hasDerivAt_line (h.isConnection_comp (k := k) ha) (h.isConnection_comp hb) x
  exact h1.unique ((S.hasDerivAt_line ha hb (j k x)).congr_of_eventuallyEq (.of_forall fun s =>
    congrFun (h.toFun_comp k (ha.add (hb.const_smul s))) x))

theorem gradient_comp (ha : F.IsConnection a) :
    (S' k).gradient (a ∘ j k) = S.gradient a ∘ j k := by
  refine funext fun x => PiLp.ext fun i => congrArg₂ (· + ·) ?_ ?_
  · exact QuaternionBundle.curvature_comp (h.isIdentification k) (h.mem_source x)
      (ha.1.isDiffAt _) _ _
  · rw [h.toFun_comp k ha]
    rfl

/-- **Critical connections** restrict to critical ones. -/
theorem isCritical_comp (ha : S.IsCritical a) : (S' k).IsCritical (a ∘ j k) :=
  (S' k).isCritical_iff.2 ⟨h.isConnection_comp ha.1, fun x => by
    rw [h.gradient_comp ha.1, Function.comp_apply, (S.isCritical_iff.1 ha).2]⟩

/-- The restriction of a section. -/
private def restrict (k : κ) (u : SmoothSection F.imaginaryPairs) :
    SmoothSection (F' k).imaginaryPairs :=
  .mk _ (fun x => u (j k x)) (QuaternionBundle.isSmooth_imaginaryPairs.2
    ⟨MetricBundle.isSmooth_iff.2 fun x => ((h.isIdentification k).isSmoothAt_comp_iff
      (f := fun y => (u y).1.fst) (h.mem_source x)).2
        ((QuaternionBundle.isSmooth_imaginaryPairs.1 u.isSmooth).1.isSmoothAt _),
      MetricBundle.isSmooth_iff.2 fun x => ((h.isIdentification k).forms.isSmoothAt_comp_iff
      (f := fun y => (u y).1.snd) (h.mem_source x)).2
        ((QuaternionBundle.isSmooth_imaginaryPairs.1 u.isSmooth).2.isSmoothAt _)⟩)

/-- The Hessian of the restriction. -/
private theorem hessian_restrict [CompactSpace M] [∀ k, CompactSpace (N k)] (ha : F.IsConnection a)
    (u : SmoothSection F.imaginaryPairs) (x : N k) :
    (S' k).hessian (h.isConnection_comp ha) (h.restrict k u) x = S.hessian ha u (j k x) := by
  have h1 : (F' k).hessian (h.isConnection_comp ha).1 (h.restrict k u) x =
      F.hessian ha.1 u (j k x) := by
    refine Subtype.ext ((QuaternionBundle.coe_hessian ..).trans
      (Eq.trans ?_ (QuaternionBundle.coe_hessian ..).symm))
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => congrArg _ ?_) rfl
    have h2 : ((F' k).prod (F' k).forms).IsIdentification (F.prod F.forms) (j k) :=
      fun y hy => (h.isIdentification k y hy).imp fun _ he => he.prod he.forms
    exact h2.deriv_comp (f := fun y => (u y).1) (h.mem_source x)
      (((MetricBundle.isSmooth_restrict _).1 u.isSmooth).isDiffAt _) i
  have h2 : (S' k).hessianTerm (h.isConnection_comp ha) (h.restrict k u) x =
      S.hessianTerm ha u (j k x) := by
    refine Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl ?_))
    exact congrFun (h.deriv_comp ha (isConnection_snd u)) x
  exact congrArg₂ (· + ·) h1 h2

/-- **Non-degenerate critical connections**: the Hessian is injective if it is so over each part. -/
theorem isRegular [CompactSpace M] [∀ k, CompactSpace (N k)] (hr : ∀ k, (S' k).IsRegular) :
    S.IsRegular := by
  intro a ha u hu
  refine DFunLike.ext _ _ fun y => ?_
  obtain ⟨k, hk, -⟩ := h.areParts.existsUnique y
  have h1 : (S' k).hessian (h.isConnection_comp ha.1) (h.restrict k u) = 0 :=
    DFunLike.ext _ _ fun x => (h.hessian_restrict ha.1 u x).trans
      (congrArg (fun w : SmoothSection F.imaginaryPairs => w (j k x)) hu)
  have h2 := congrArg (fun w : SmoothSection (F' k).imaginaryPairs => w ((j k).symm y))
    (hr k _ (h.isCritical_comp ha) _ h1)
  exact (congrArg u ((j k).right_inv hk)).symm.trans h2

/-! ### Instantons -/

variable {A ψ : ℝ × M → FormSpace}

omit [I.Boundaryless] [I'.Boundaryless] in
private theorem isIdentification_cylinder (k : κ) :
    (F' k).cylinder.IsIdentification F.cylinder.toMetricBundle
      ((OpenPartialHomeomorph.refl ℝ).prod (j k)) :=
  (h.isIdentification k).cylinder

omit [I.Boundaryless] [I'.Boundaryless] in
private theorem mem_source_cylinder (p : ℝ × N k) :
    p ∈ ((OpenPartialHomeomorph.refl ℝ).prod (j k)).source :=
  h.areParts.cylinder.source_eq k ▸ mem_univ p

private theorem isConnection_cylinder (hA : F.cylinder.IsConnection A) :
    (F' k).cylinder.IsConnection (A ∘ Prod.map id (j k)) :=
  ⟨MetricBundle.isSmooth_iff.2 fun p => ((h.isIdentification_cylinder k).forms.isSmoothAt_comp_iff
    (h.mem_source_cylinder p)).2 (hA.1.isSmoothAt _), fun _ => hA.2 _⟩

private theorem sliceEnergy_comp_le [CompactSpace M] (hA : F.cylinder.IsConnection A) (t : ℝ) :
    (F' k).sliceEnergy (A ∘ Prod.map id (j k)) t ≤ F.sliceEnergy A t := by
  set f : M → ℝ := fun y => ∑ i : Fin 3, ‖F.cylinder.curvature A 0 i.succ (t, y)‖ ^ 2
  have hf : Continuous f := hA.continuous_sum_sq_curvature_zero.comp (.prodMk_right t)
  have h1 : (F' k).sliceEnergy (A ∘ Prod.map id (j k)) t = ∫ x, f (j k x) ∂(T' k).volume :=
    integral_congr_ae (ae_of_all _ fun x => Finset.sum_congr rfl fun i _ =>
      congrArg (‖·‖ ^ 2) (QuaternionBundle.curvature_comp (h.isIdentification_cylinder k)
        (h.mem_source_cylinder (t, x)) (hA.1.isDiffAt _) 0 i.succ))
  have h2 := (h.areParts.isIdentification k).integral_comp hf.aestronglyMeasurable
  rw [h.areParts.source_eq k, setIntegral_univ] at h2
  rw [h1, h2]
  exact setIntegral_le_integral (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
    (ae_of_all _ fun y => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **Instantons** restrict to instantons. -/
theorem isInstanton_comp [CompactSpace M] [∀ k, CompactSpace (N k)] (hA : S.IsInstanton A) :
    (S' k).IsInstanton (A ∘ Prod.map id (j k)) where
  isConnection := h.isConnection_cylinder hA.isConnection
  selfDualCurvature_add t ht y i := by
    have h1 := hA.selfDualCurvature_add t ht (j k y) i
    have h2 := congrFun (h.toFun_comp k
      (hA.isConnection.isConnectionPath_timeSlice.isConnection t)) y
    have h3 := QuaternionBundle.selfDualCurvature_comp (h.isIdentification_cylinder k)
      (h.mem_source_cylinder (t, y)) (hA.isConnection.1.isDiffAt _) i
    exact (congrArg₂ (· + ·) h3
      (congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i) h2)).trans h1
  integrable := hA.integrable.mono' (h.isConnection_cylinder
    hA.isConnection).continuous_sliceEnergy.aestronglyMeasurable (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (QuaternionBundle.sliceEnergy_nonneg _ t)]
      exact h.sliceEnergy_comp_le hA.isConnection t)

/-- The linearised equations at corresponding forms. -/
private theorem line_deriv_comp [CompactSpace M] [SecondCountableTopology M]
    [∀ k, CompactSpace (N k)] [∀ k, SecondCountableTopology (N k)] {a : ℝ × M → FormSpace}
    (hA : F.cylinder.IsConnection A) (ha : F.cylinder.IsConnection a) (p : ℝ × N k) :
    (F' k).cylinder.deformation (A ∘ Prod.map id (j k)) (a ∘ Prod.map id (j k)) p +
        (S' k).line.deriv (A ∘ Prod.map id (j k)) (a ∘ Prod.map id (j k)) p =
      F.cylinder.deformation A a (p.1, j k p.2) + S.line.deriv A a (p.1, j k p.2) := by
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [QuaternionBundle.deformation_eq, QuaternionBundle.deformation_eq]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => congrArg _ ?_)
    exact (h.isIdentification_cylinder k).forms.deriv_comp (h.mem_source_cylinder p)
      (ha.1.isDiffAt _) i
  · rw [line_deriv, line_deriv]
    exact congrArg _ (congrFun (h.deriv_comp (hA.isConnectionPath_timeSlice.isConnection _)
      (ha.isConnectionPath_timeSlice.isConnection _)) p.2)

/-- **Obstructions** restrict to obstructions. -/
theorem isObstruction_comp [CompactSpace M] [SecondCountableTopology M] [T2Space M]
    [∀ k, CompactSpace (N k)] [∀ k, SecondCountableTopology (N k)] [∀ k, T2Space (N k)]
    (hA : F.cylinder.IsConnection A) (hψ : S.line.IsObstruction A ψ) :
    (S' k).line.IsObstruction (A ∘ Prod.map id (j k)) (ψ ∘ Prod.map id (j k)) where
  isSmooth := MetricBundle.isSmooth_iff.2 fun p => ((h.isIdentification_cylinder
    k).values.isSmoothAt_comp_iff (h.mem_source_cylinder p)).2 (hψ.isSmooth.isSmoothAt _)
  re_eq_zero _ := hψ.re_eq_zero _
  memLp := by
    have h1 := (h.areParts.cylinder.isIdentification k).memLp_indicator_comp hψ.memLp
    rwa [h.areParts.cylinder.source_eq, indicator_univ] at h1
  integral_eq_zero {a} ha hc := by
    set c := (OpenPartialHomeomorph.refl ℝ).prod (j k)
    have hχ := h.areParts.cylinder.isSharedCutoff k
    -- the extension by zero
    set b : ℝ × M → FormSpace := fun y => c.target.indicator (fun _ => (1 : ℝ)) y • a (c.symm y)
    have hb : F.cylinder.IsConnection b := ⟨hχ.symm.isSmooth_smul_comp
      (h.isIdentification_cylinder k).forms.symm ha.1, fun y i => by simp [b, ha.2]⟩
    have hbc : HasCompactSupport b := hχ.symm.hasCompactSupport_smul_comp hc
    have hba : b ∘ Prod.map id (j k) = a := funext fun p => by
      have hp := h.areParts.cylinder.mem_target (k := k) p
      exact (congrArg₂ (· • ·) (indicator_of_mem hp _) (congrArg a (c.left_inv
        (h.mem_source_cylinder p)))).trans (one_smul ℝ _)
    set g : ℝ × M → ℝ := fun y => ⟪ψ y, F.cylinder.deformation A b y + S.line.deriv A b y⟫
    have h1 : ∫ y, g y ∂T.cylinder.volume = 0 := hψ.integral_eq_zero hb hbc
    -- off the part the extension vanishes
    have h2 (y : ℝ × M) (hy : y ∉ c.target) : g y = 0 := by
      obtain ⟨l, hl, -⟩ := h.areParts.existsUnique y.2
      have hlk : l ≠ k := fun h' => hy ⟨mem_univ _, h' ▸ hl⟩
      have h3 : timeSlice b y.1 ∘ j l = 0 := funext fun x => by
        have hx : (y.1, j l x) ∉ c.target := fun h' =>
          hlk ((h.areParts.existsUnique (j l x)).unique (h.areParts.mem_target x) h'.2)
        have h3 : b (y.1, j l x) = 0 := (congrArg (· • a (c.symm (y.1, j l x)))
          (indicator_of_notMem hx _)).trans (zero_smul ℝ _)
        exact PiLp.ext fun i => (congrArg (fun v : FormSpace => v i.succ) h3 :)
      have h4 : b =ᶠ[𝓝 y] 0 := by
        filter_upwards [(h.areParts.cylinder.isClosed_target k).isOpen_compl.mem_nhds hy] with z hz
        exact (congrArg (· • a (c.symm z)) (indicator_of_notMem hz _)).trans (zero_smul ℝ _)
      have h5 : S.deriv (timeSlice A y.1) (timeSlice b y.1) y.2 = 0 := by
        have hAt := hA.isConnectionPath_timeSlice.isConnection y.1
        have h6 := congrFun (h.deriv_comp (k := l) hAt
          (hb.isConnectionPath_timeSlice.isConnection y.1)) ((j l).symm y.2)
        have h7 := (S' l).deriv_smul 0 (h.isConnection_comp (k := l) hAt)
          (h.isConnection_comp (hb.isConnectionPath_timeSlice.isConnection y.1))
        rw [zero_smul, zero_smul] at h7
        rw [h3, h7, Function.comp_apply, (j l).right_inv hl] at h6
        exact h6.symm
      show ⟪ψ y, F.cylinder.deformation A b y + S.line.deriv A b y⟫ = 0
      rw [QuaternionBundle.deformation_eq_zero A h4, line_deriv, h5, map_zero, add_zero,
        inner_zero_right]
    have h3 := (h.areParts.cylinder.isIdentification k).setIntegral_image
      (h.areParts.cylinder.source_eq k).ge g
    rw [← h1, ← setIntegral_eq_integral_of_forall_compl_eq_zero h2, ← c.image_source_eq_target,
      h.areParts.cylinder.source_eq k, h3, setIntegral_univ]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    have h4 := h.line_deriv_comp hA hb p
    rw [hba] at h4
    exact congrArg (⟪ψ (Prod.map id (j k) p), ·⟫) h4

/-- **Regular instantons**: the linearised equation is onto if it is so over each part. -/
theorem isRegularWith_empty [CompactSpace M] [SecondCountableTopology M] [T2Space M]
    [∀ k, CompactSpace (N k)] [∀ k, SecondCountableTopology (N k)] [∀ k, T2Space (N k)]
    (hA : F.cylinder.IsConnection A)
    (hr : ∀ k, (S' k).IsRegularWith ∅ (A ∘ Prod.map id (j k))) : S.IsRegularWith ∅ A := by
  refine fun ψ hψ _ => funext fun y => ?_
  obtain ⟨k, hk, -⟩ := h.areParts.existsUnique y.2
  have h1 := congrFun (hr k _ (h.isObstruction_comp hA hψ) (by simp)) (y.1, (j k).symm y.2)
  exact (congrArg (fun x => ψ (y.1, x)) ((j k).right_inv hk)).symm.trans h1

section Index

variable [Fintype κ] [CompactSpace M] [SecondCountableTopology M] [T2Space M]
  [∀ k, CompactSpace (N k)] [∀ k, SecondCountableTopology (N k)] [∀ k, T2Space (N k)] {C : ℝ≥0}
  {C' : κ → ℝ≥0} (hC : F.cylinder.imaginaryForms.IsEmbedded C)
  (hC' : ∀ k, (F' k).cylinder.imaginaryForms.IsEmbedded (C' k)) (hA : F.cylinder.IsConnection A)
  (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)

omit [I.Boundaryless] [I'.Boundaryless] [CompactSpace M] [SecondCountableTopology M] [T2Space M]
    [∀ k, CompactSpace (N k)] [∀ k, SecondCountableTopology (N k)] [∀ k, T2Space (N k)]
    [Fintype κ] in
private theorem isIdentification_imaginaryForms (k : κ) :
    (F' k).cylinder.imaginaryForms.IsIdentification F.cylinder.imaginaryForms
      ((OpenPartialHomeomorph.refl ℝ).prod (j k)) :=
  (h.isIdentification_cylinder k).forms.restrict _ _

/-- **The linearised equation** over the parts. -/
theorem lpEquiv_sliceDeriv (J : F.cylinder.imaginaryForms.jets) (k : κ)
    (hA' : (F' k).cylinder.IsConnection (A ∘ Prod.map id (j k)))
    (hb' : ∃ K, ∀ x, ‖(A ∘ Prod.map id (j k)) x‖ ≤ K) :
    h.areParts.cylinder.lpEquiv _ (S.line.sliceDeriv hA hb hC 0 J) k =
      (S' k).line.sliceDeriv hA' hb' (hC' k) 0
        (h.areParts.cylinder.jetEquiv h.isIdentification_imaginaryForms J k) := by
  refine MetricBundle.jets_induction (P := fun J => h.areParts.cylinder.lpEquiv _
    (S.line.sliceDeriv hA hb hC 0 J) k = (S' k).line.sliceDeriv hA' hb' (hC' k) 0
      (h.areParts.cylinder.jetEquiv h.isIdentification_imaginaryForms J k))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w _ hJ => Lp.ext ?_) J
  have hJ' := h.areParts.cylinder.isJet_jetEquiv h.isIdentification_imaginaryForms hJ k
  filter_upwards [h.areParts.cylinder.coeFn_lpEquiv (S.line.sliceDeriv hA hb hC 0 J) k,
    (h.areParts.cylinder.isIdentification k).ae_comp (S.line.toForm_sliceDeriv hA hb hC hJ),
    (S' k).line.toForm_sliceDeriv hA' hb' (hC' k) hJ'] with p h1 h2 h3
  refine toForm.injective ?_
  rw [h1, h3]
  exact (h2 (h.mem_source_cylinder p)).trans
    (h.line_deriv_comp hA (QuaternionBundle.isConnection_toForm hJ.isSmooth) p).symm

variable (hA' : ∀ k, (F' k).cylinder.IsConnection (A ∘ Prod.map id (j k)))
  (hb' : ∀ k, ∃ K, ∀ x, ‖(A ∘ Prod.map id (j k)) x‖ ≤ K)

/-- **The linearised equation is onto** if and only if it is so over each part. -/
theorem surjective_sliceDeriv_iff : Function.Surjective (S.line.sliceDeriv hA hb hC 0) ↔
    ∀ k, Function.Surjective ((S' k).line.sliceDeriv (hA' k) (hb' k) (hC' k) 0) := by
  classical
  have h1 := fun J k => h.lpEquiv_sliceDeriv hC hC' hA hb J k (hA' k) (hb' k)
  refine ⟨fun hs k g => ?_, fun hs f => ?_⟩
  · obtain ⟨J, hJ⟩ := hs ((h.areParts.cylinder.lpEquiv _).symm (Pi.single k g))
    exact ⟨_, (h1 J k).symm.trans (by simp [hJ])⟩
  · choose K hK using fun k => hs k (h.areParts.cylinder.lpEquiv _ f k)
    refine ⟨(h.areParts.cylinder.jetEquiv h.isIdentification_imaginaryForms).symm K,
      (h.areParts.cylinder.lpEquiv _).injective (funext fun k => (h1 _ k).trans ?_)⟩
    rw [ContinuousLinearEquiv.apply_symm_apply, hK]

/-- **The index** of the linearised equation is the sum of the indices over the parts. -/
theorem index_sliceDeriv
    (hf : ∀ k, ((S' k).line.sliceDeriv (hA' k) (hb' k) (hC' k) 0).IsFredholm) :
    (S.line.sliceDeriv hA hb hC 0).toLinearMap.index =
      ∑ k, ((S' k).line.sliceDeriv (hA' k) (hb' k) (hC' k) 0).toLinearMap.index := by
  have h1 := FloerAnalysis.isFredholm_piMap _ hf
  rw [← h1.2, ← (FloerAnalysis.isFredholm_equiv_comp h1.1
    (h.areParts.cylinder.jetEquiv h.isIdentification_imaginaryForms)
      (h.areParts.cylinder.lpEquiv _).symm).2]
  refine congrArg (fun D : _ →L[ℝ] _ => D.toLinearMap.index) (ContinuousLinearMap.ext fun J =>
    (ContinuousLinearEquiv.eq_symm_apply _).2 ?_)
  exact funext fun k => h.lpEquiv_sliceDeriv hC hC' hA hb J k (hA' k) (hb' k)

end Index

end AreRestrictions

end SliceTerm

end FurtherProofs.Orbifold
