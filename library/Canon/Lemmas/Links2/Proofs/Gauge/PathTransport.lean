import Canon.Lemmas.Gauge.CheegerChernSimons.Primitive
import Canon.Lemmas.Gauge.Holonomy.PathOrderedExp
import Canon.Lemmas.Links2.Proofs.Gauge.FlatTransport
import Canon.Lemmas.Links2.Proofs.Gauge.LocalGauge
import Canon.Lemmas.Manifold.SmoothLoopRepresentative
import Canon.Published2.GaugeTheory.ParallelTransport
import Canon.Published2.LocalGauges.Transport

/-!
# Parallel transport of flat unitary connections along continuous paths

The proofs define the parallel transport of a flat connection `d + A` along a continuous path by
gauges of `A` near the points of the path (`Canon.IsParallelTransport`).  Officially the parallel
transport is a path transport, a representation of the fundamental groupoid, with the path ordered
exponentials along the smooth paths as its values (`Published2.GaugeTheory.IsParallelTransport`).
For a flat `SU(n)`-connection on a manifold without boundary the official one exists, and along
every continuous path the transport of the proofs is its inverse.

## Main results

* `Published2.Links.ParallelTransport.exists_isParallelTransport`: existence.
* `Published2.Links.ParallelTransport.isParallelTransport_iff_eq_inv`: the transports are inverse.
-/

open Set Filter Canon
open scoped Manifold ContDiff Matrix.Norms.L2Operator Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published2.Links.ParallelTransport

open Matrix (specialUnitaryGroup)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {A : MatrixOneForm I M n} {B : Gauge.Connection I M (specialUnitaryGroup (Fin n) ℂ)}

/-- A gauge of the connection on an open set is a primitive there, a function to the invertible
matrices. -/
private theorem exists_isUnitPrimitiveOn (hB : ∀ x v, B x ![v] = A x v) {U : Set M}
    {h : M → Matrix (Fin n) (Fin n) ℂ} (hh : IsLocalGauge A U h) :
    ∃ g : M → (Matrix (Fin n) (Fin n) ℂ)ˣ, (∀ x ∈ U, (g x : Matrix (Fin n) (Fin n) ℂ) = h x) ∧
      Gauge.IsUnitPrimitiveOn B U g := by
  classical
  have hg := (LocalGauge.isLocalGauge_iff A U h).1 hh
  let g : M → (Matrix (Fin n) (Fin n) ℂ)ˣ := fun x => if hx : IsUnit (h x) then hx.unit else 1
  have hgh : ∀ x ∈ U, (g x : Matrix (Fin n) (Fin n) ℂ) = h x := fun x hx => by
    simp only [g, dif_pos (hh.2.1 x hx), IsUnit.unit_spec]
  have hev : ∀ x ∈ U, (fun y => (g y : Matrix (Fin n) (Fin n) ℂ)) =ᶠ[𝓝 x] h := fun x hx =>
    mem_of_superset (hh.1.mem_nhds hx) hgh
  refine ⟨g, hgh, fun x hx => ?_, fun x hx v => ?_⟩
  · exact (hg.contMDiffOn.contMDiffAt (hh.1.mem_nhds hx)).congr_of_eventuallyEq (hev x hx)
  · have e : A x v = Ring.inverse (h x) * mvfderiv I h x v :=
      congrArg (fun η : TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ => η ![v])
        (hg.eq_pureGauge x hx)
    rw [hB, hgh x hx, e, Ring.mul_inverse_cancel_left _ _ (hh.2.1 x hx), (hev x hx).mfderiv_eq]
    rfl

omit [FiniteDimensional ℝ E] in
/-- Near a point the values of a primitive differ by members of the group. -/
private theorem eventually_inv_mul_mem {U : Set M} (hU : IsOpen U)
    {g : M → (Matrix (Fin n) (Fin n) ℂ)ˣ} (hg : Gauge.IsUnitPrimitiveOn B U g) {x : M}
    (hx : x ∈ U) : ∀ᶠ y in 𝓝 x, ((g x)⁻¹ * g y : (Matrix (Fin n) (Fin n) ℂ)ˣ).1 ∈
      specialUnitaryGroup (Fin n) ℂ := by
  have hdet : Differentiable ℝ fun X : Matrix (Fin n) (Fin n) ℂ => X.det := by
    have he : ∀ i j, ContDiff ℝ 1 fun X : Matrix (Fin n) (Fin n) ℂ => X i j := fun i j =>
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).contDiff
    simp only [Matrix.det_apply']
    exact (ContDiff.sum fun σ _ =>
      contDiff_const.mul (contDiff_prod fun i _ => he (σ i) i)).differentiable (by simp)
  let Φ : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ × ℂ := fun X => (X * star X, X.det)
  have hΦ : Differentiable ℝ Φ := (differentiable_id.mul differentiable_id.star).prodMk hdet
  have hmul : ∀ (X : Matrix (Fin n) (Fin n) ℂ) {Y}, Y ∈ specialUnitaryGroup (Fin n) ℂ →
      Φ (X * Y) = Φ X := fun X Y hY => by
    have h1 := Matrix.mem_specialUnitaryGroup_iff.1 hY
    refine Prod.ext ?_ ?_
    · show X * Y * star (X * Y) = X * star X
      rw [star_mul, mul_assoc, ← mul_assoc Y, Matrix.mem_unitaryGroup_iff.1 h1.1, one_mul]
    · show (X * Y).det = X.det
      rw [Matrix.det_mul, h1.2, mul_one]
  have key := Manifold.eventually_eq_of_mfderiv_eq_zero (I := I) hU (s := fun y => Φ (g y))
    (fun y hy => ((hΦ _).hasFDerivAt.hasMFDerivAt.comp y (hg.hasMFDerivAt hy)).mdifferentiableAt)
    (fun y hy => ?_) hx
  · filter_upwards [key] with y hy
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hy
    change (g y : Matrix (Fin n) (Fin n) ℂ) * star (g y : Matrix (Fin n) (Fin n) ℂ) =
      g x * star (g x : Matrix (Fin n) (Fin n) ℂ) at h1
    change (g y : Matrix (Fin n) (Fin n) ℂ).det = (g x : Matrix (Fin n) (Fin n) ℂ).det at h2
    refine Matrix.mem_specialUnitaryGroup_iff.2 ⟨Matrix.mem_unitaryGroup_iff.2 ?_, ?_⟩
    · rw [Units.val_mul, star_mul, mul_assoc, ← mul_assoc (g y).1, h1, ← mul_assoc, ← mul_assoc,
        Units.inv_mul, one_mul, ← star_mul, Units.inv_mul, star_one]
    · rw [Units.val_mul, Matrix.det_mul, h2, ← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
  · refine ContinuousLinearMap.ext fun v => ?_
    have hd := ((hΦ _).hasFDerivAt.hasMFDerivAt.comp y (hg.hasMFDerivAt hy)).mfderiv
    refine (congrArg (fun L : TangentSpace I y →L[ℝ] Matrix (Fin n) (Fin n) ℂ × ℂ => L v)
      hd).trans ?_
    change fderiv ℝ Φ (g y) (NormedSpace.fromTangentSpace (g y : Matrix (Fin n) (Fin n) ℂ)
      (mfderiv I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)
        (fun z => (g z : Matrix (Fin n) (Fin n) ℂ)) y v)) = 0
    rw [hg.deriv_eq y hy v]
    let +nondep : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := .restrictScalars ℚ ℝ _
    have hc : HasDerivAt (fun t : ℝ => (g y : Matrix (Fin n) (Fin n) ℂ) *
        NormedSpace.exp (t • B y ![v])) ((g y : Matrix (Fin n) (Fin n) ℂ) * B y ![v]) 0 := by
      simpa using (hasDerivAt_exp_smul_const (B y ![v]) (0 : ℝ)).const_mul
        (g y : Matrix (Fin n) (Fin n) ℂ)
    have h1 := (hΦ (g y)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc
      (by simp [NormedSpace.exp_zero])
    have h2 : (Φ ∘ fun t : ℝ => (g y : Matrix (Fin n) (Fin n) ℂ) * NormedSpace.exp (t • B y ![v])) =
        fun _ => Φ (g y) := funext fun t => hmul _ (B.mem_lieAlgebra' y _ t)
    rw [h2] at h1
    exact h1.unique (hasDerivAt_const _ _)

variable [BoundarylessManifold I M]

/-- The members of the group as invertible matrices. -/
private def toUnits : specialUnitaryGroup (Fin n) ℂ →* (Matrix (Fin n) (Fin n) ℂ)ˣ :=
  (specialUnitaryGroup (Fin n) ℂ).subtype.toHomUnits

/-- Different members of the group are different matrices. -/
private theorem toUnits_injective : Function.Injective (toUnits (n := n)) := fun _ _ h =>
  Subtype.ext (congrArg Units.val h)

/-- Primitives near the points of the manifold give a flat structure with values in the group. -/
private theorem exists_localGauges (hA : IsFlatConnection A) (hB : ∀ x v, B x ![v] = A x v) :
    ∃ L : LocalGauges M M (specialUnitaryGroup (Fin n) ℂ), ∀ i, ∃ (U : Set M)
      (g : M → (Matrix (Fin n) (Fin n) ℂ)ˣ), IsOpen U ∧ Gauge.IsUnitPrimitiveOn B U g ∧
        ∀ y (hy : y ∈ L.baseSet i), y ∈ U ∧ toUnits (L.gauge i ⟨y, hy⟩) = (g i)⁻¹ * g y := by
  choose U h hh hx using exists_isLocalGauge hA
  choose g _ hg using fun x => exists_isUnitPrimitiveOn hB (hh x)
  have hV := fun x => _root_.mem_nhds_iff.1 (inter_mem ((hh x).1.mem_nhds (hx x))
    (eventually_inv_mul_mem (hh x).1 (hg x) (hx x)))
  choose V hVU hV hxV using hV
  let L : LocalGauges M M (specialUnitaryGroup (Fin n) ℂ) :=
    { baseSet := V
      isOpen_baseSet := hV
      exists_mem_baseSet := fun x => ⟨x, hxV x⟩
      gauge := fun i y => ⟨_, (hVU i y.2).2⟩
      isLocallyConstant := fun i j => (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
        have h1 := ((hg j).mono inter_subset_right).eventually_mul_inv_eq ((hh i).1.inter (hh j).1)
          ((hg i).mono inter_subset_left) ⟨(hVU i x.2.1).1, (hVU j x.2.2).1⟩
        filter_upwards [continuous_subtype_val.continuousAt.eventually h1] with y hy
        have key : ∀ z : ↥(V i ∩ V j), toUnits (⟨_, (hVU i z.2.1).2⟩ * ⟨_, (hVU j z.2.2).2⟩⁻¹) =
            (g i i)⁻¹ * (g i z * (g j z)⁻¹) * g j j := fun z => by
          have e : ∀ (u : (Matrix (Fin n) (Fin n) ℂ)ˣ) (hu : u.1 ∈ specialUnitaryGroup (Fin n) ℂ),
            toUnits ⟨u.1, hu⟩ = u := fun u hu => Units.ext rfl
          rw [map_mul, map_inv, e, e]
          group
        exact toUnits_injective ((key y).trans
          ((congrArg (fun u => (g i i)⁻¹ * u * g j j) hy).trans (key x).symm)) }
  exact ⟨L, fun i => ⟨U i, g i, (hh i).1, hg i, fun y hy => ⟨(hVU i hy).1, Units.ext rfl⟩⟩⟩

/-- The transport of the proofs along a path is given by a section along it. -/
private theorem isParallelTransport_iff_of_section (hA : IsFlatConnection A)
    (hB : ∀ x v, B x ![v] = A x v) {x y : M} {γ : Path x y}
    {s : unitInterval → (Matrix (Fin n) (Fin n) ℂ)ˣ} (hs0 : s 0 = 1)
    (hs : ∀ t (U : Set M) (g : M → (Matrix (Fin n) (Fin n) ℂ)ˣ), IsOpen U →
      Gauge.IsUnitPrimitiveOn B U g → γ t ∈ U →
        ∀ᶠ t' in 𝓝 t, s t' = s t * ((g (γ t))⁻¹ * g (γ t'))) (P : Matrix (Fin n) (Fin n) ℂ) :
    Canon.IsParallelTransport A γ P ↔ P = ((s 1)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) := by
  constructor
  · rintro ⟨u, hu0, rfl, hu⟩
    have hc : IsLocallyConstant fun t => (s t : Matrix (Fin n) (Fin n) ℂ) * u t := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
      obtain ⟨U, h, hh, ht, hev⟩ := hu t
      obtain ⟨g, hgh, hg⟩ := exists_isUnitPrimitiveOn hB hh
      filter_upwards [hev, hs t U g hh.1 hg ht,
        γ.continuous.continuousAt.eventually (hh.1.mem_nhds ht)] with t' h1 h2 h3
      rw [← hgh _ ht, ← hgh _ h3] at h1
      rw [h2]
      simp [mul_assoc, h1]
    have h1 := hc.apply_eq_of_preconnectedSpace 1 0
    simp only [hs0, hu0, Units.val_one, one_mul] at h1
    exact (Units.inv_eq_of_mul_eq_one_right h1).symm
  · rintro rfl
    refine ⟨fun t => ((s t)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ), by simp [hs0], rfl, fun t => ?_⟩
    obtain ⟨U, h, hh, ht⟩ := exists_isLocalGauge hA (γ t)
    obtain ⟨g, hgh, hg⟩ := exists_isUnitPrimitiveOn hB hh
    refine ⟨U, h, hh, ht, ?_⟩
    filter_upwards [hs t U g hh.1 hg ht,
      γ.continuous.continuousAt.eventually (hh.1.mem_nhds ht)] with t' h2 h3
    rw [← hgh _ ht, ← hgh _ h3, h2]
    simp [mul_assoc]

/-- A path transport with values that are inverse to the transports of the proofs. -/
private theorem exists_pathTransport (hA : IsFlatConnection A) (hB : ∀ x v, B x ![v] = A x v) :
    ∃ τ : PathTransport M (specialUnitaryGroup (Fin n) ℂ), ∀ {x y : M} (γ : Path x y)
      (P : Matrix (Fin n) (Fin n) ℂ), Canon.IsParallelTransport A γ P ↔
        P = ((τ.toFun γ)⁻¹ : specialUnitaryGroup (Fin n) ℂ) := by
  obtain ⟨L, hL⟩ := exists_localGauges hA hB
  refine ⟨L.transport, fun {x y} γ P => ?_⟩
  set s := (L.exists_isParallel γ).choose
  have hs := (L.isParallel_iff γ s).1 (L.exists_isParallel γ).choose_spec
  refine (isParallelTransport_iff_of_section hA hB (s := fun t => toUnits ((s 0)⁻¹ * s t)) (by simp)
    (fun t U g hU hg ht => ?_) P).trans (by rw [← map_inv]; rfl)
  obtain ⟨i, hi⟩ := L.exists_mem_baseSet (γ t)
  obtain ⟨V, k, hV, hk, hLk⟩ := hL i
  filter_upwards [hs t, γ.continuous.continuousAt.eventually (L.eventually_cocycle_eq hi),
    γ.continuous.continuousAt.eventually ((hk.mono inter_subset_right).eventually_mul_inv_eq
      (hU.inter hV) (hg.mono inter_subset_left) ⟨ht, (hLk _ hi).1⟩)] with t' h1 ⟨hi', h2⟩ h3
  rw [mul_inv_eq_iff_eq_mul.1 h3, h1, h2]
  simp only [map_mul, map_inv, (hLk _ hi).2, (hLk _ hi').2]
  group

/-- The inverse of a member of the group is its inverse as a matrix. -/
private theorem inv_coe_inv (a : specialUnitaryGroup (Fin n) ℂ) :
    ((a⁻¹ : specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)⁻¹ = a :=
  Matrix.inv_eq_left_inv (congrArg Subtype.val (mul_inv_cancel a))

/-- **Existence of the transport**: every flat `SU(n)`-connection on a manifold without boundary has
an official parallel transport. -/
theorem exists_isParallelTransport (hA : IsFlatConnection A) (hB : ∀ x v, B x ![v] = A x v) :
    ∃ τ, GaugeTheory.IsParallelTransport B (specialUnitaryGroup (Fin n) ℂ).subtype τ := by
  obtain ⟨τ, hτ⟩ := exists_pathTransport hA hB
  refine ⟨τ, fun γ hγ => ?_⟩
  have h := (isParallelTransport_iff hA hB γ hγ _).1 ((hτ γ _).2 rfl)
  rwa [inv_coe_inv] at h

/-- **Transport along continuous paths.**  Let `B` be an official flat `SU(n)`-connection on a
manifold without boundary, with the matrix of one-forms `A`, and let `τ` be its official parallel
transport.  Along every continuous path the transport of the proofs is `P` exactly when `P` is the
inverse of the official one. -/
theorem isParallelTransport_iff_eq_inv (hA : IsFlatConnection A) (hB : ∀ x v, B x ![v] = A x v)
    {τ : PathTransport M (specialUnitaryGroup (Fin n) ℂ)}
    (hτ : GaugeTheory.IsParallelTransport B (specialUnitaryGroup (Fin n) ℂ).subtype τ) {x y : M}
    (γ : Path x y) (P : Matrix (Fin n) (Fin n) ℂ) :
    Canon.IsParallelTransport A γ P ↔ P = ((τ.toFun γ)⁻¹ : specialUnitaryGroup (Fin n) ℂ) := by
  obtain ⟨τ', hτ'⟩ := exists_pathTransport hA hB
  obtain ⟨f, δ, hf, -, hδ, hh⟩ := Manifold.exists_contMDiff_path_homotopic (I := I) γ
  have hδs : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ δ.extend (Icc 0 1) :=
    hf.contMDiffOn.congr fun t ht => (δ.extend_apply ht).trans (hδ _)
  have h := (isParallelTransport_iff hA hB δ hδs _).1 ((hτ' δ _).2 rfl)
  rw [inv_coe_inv] at h
  have e : τ.toFun δ = τ'.toFun δ := Subtype.ext ((hτ δ hδs).unique h)
  rw [hτ', ← τ'.map_homotopic hh, ← e, τ.map_homotopic hh]

end Published2.Links.ParallelTransport
