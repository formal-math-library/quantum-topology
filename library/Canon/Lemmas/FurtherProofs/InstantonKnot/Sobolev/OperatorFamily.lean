/-
Smooth families of operators of order one between bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.FieldFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.CoordinateMatrix

/-!
# Smooth families of operators of order one

Let operators of order one between two bundles carry each smooth section to a smooth family of
sections.  Then their coefficients are smooth families of fields of linear maps, so the operators
depend smoothly on the parameter on spaces of sections.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.isFieldFamily_of_operator`: the coefficients.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The entries of the inverse of a smooth field of invertible matrices are smooth. -/
theorem contMDiffAt_matrix_inv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : M → Matrix ι ι ℝ} {x : M} (hA : ∀ i j, ContMDiffAt I 𝓘(ℝ) ∞ (fun y => A y i j) x)
    (h0 : (A x).det ≠ 0) (i j : ι) : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => (A y)⁻¹ i j) x :=
  ContDiffAt.comp_contMDiffAt (f := fun y => fun i j => A y i j)
    ((PropertyP.contDiffOn_matrix_inv_apply (A := Matrix.of)
      (s := {A | (Matrix.of A).det ≠ 0}) (fun i j => (contDiff_apply_apply ℝ ℝ i j).contDiffOn)
        (fun _ hA => hA) i j).contDiffAt
          ((isOpen_ne.preimage continuous_id.matrix_det).mem_nhds h0))
    (contMDiffAt_pi_space.2 fun i => contMDiffAt_pi_space.2 fun j => hA i j)

/-- A vector from the values of an invertible matrix. -/
private theorem sum_inv_smul {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module ℝ W]
    {B : Matrix ι ι ℝ} (hB : IsUnit B.det) (G : ι → W) (l : ι) :
    ∑ j, B⁻¹ j l • ∑ i, B i j • G i = G l := by
  simp only [Finset.smul_sum, smul_smul, mul_comm (B⁻¹ _ _)]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.mul_nonsing_inv B hB, Matrix.one_apply,
    ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

variable [IsManifold I ∞ M] {n : ℕ}

/-- Functions with given derivatives at a point. -/
private theorem exists_frameDeriv_gauge_eq [FiniteDimensional ℝ E] [T2Space M]
    (T : MetricFrame I M n) {k : T.Index} {x₀ : M} (hx : x₀ ∈ T.source k) :
    ∃ f : Fin n → M → ℝ, (∀ j, ContMDiff I 𝓘(ℝ) ∞ (f j)) ∧
      ∀ i j, frameDeriv (T.gauge k) i (f j) x₀ = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
  set b := (T.isLocalFrameOn_gauge k).toBasisAt hx
  obtain ⟨φ⟩ : Nonempty (SmoothBumpFunction I x₀) := inferInstance
  set L : TangentSpace I x₀ →L[ℝ] E := mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x₀
  have hL : L.IsInvertible := isInvertible_mfderiv_extChartAt (mem_extChartAt_source x₀)
  let ℓ (j : Fin n) : E →L[ℝ] ℝ := (b.coord j ∘ₗ L.inverse.toLinearMap).toContinuousLinearMap
  refine ⟨fun j y => φ y • ℓ j (extChartAt I x₀ y), fun j => φ.contMDiff_smul
    ((ℓ j).contMDiff.comp_contMDiffOn contMDiffOn_extChartAt), fun i j => ?_⟩
  have h1 : (fun y => φ y • ℓ j (extChartAt I x₀ y)) =ᶠ[𝓝 x₀] ℓ j ∘ extChartAt I x₀ := by
    filter_upwards [φ.eventuallyEq_one] with y hy
    rw [hy, Pi.one_apply, one_smul]
    rfl
  have h2 : mfderiv I 𝓘(ℝ) (fun y => φ y • ℓ j (extChartAt I x₀ y)) x₀ = (ℓ j).comp L := by
    rw [h1.mfderiv_eq, mfderiv_comp x₀ (ℓ j).mdifferentiableAt
      (mdifferentiableAt_extChartAt (mem_chart_source H x₀)), (ℓ j).mfderiv_eq]
    rfl
  have h3 : L.inverse (L (T.gauge k i x₀)) = T.gauge k i x₀ := by
    obtain ⟨e, he⟩ := hL
    rw [← he]
    simp
  have h4 : b.coord j (T.gauge k i x₀) = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
    refine (congrArg (b.coord j) ((T.isLocalFrameOn_gauge k).toBasisAt_coe hx i).symm).trans ?_
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
  unfold frameDeriv
  rw [h2]
  exact (congrArg (b.coord j) h3).trans h4

namespace MetricBundle

variable {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {F : MetricBundle T V}
  {F' : MetricBundle T W} {K : Set M}
  {A : P → M → V →L[ℝ] W} {Z : P → M → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W}

/-- The symbol of the operators. -/
private theorem isSmoothFamily_symbol (h : ∀ w, F.IsSmooth w →
      F'.IsSmoothFamily univ fun p x => A p x (w x) + Z p x (F.gradient w x)) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) {w : M → V} (hw : F.IsSmooth w) :
    F'.IsSmoothFamily univ fun p x => Z p x (T.tensorDeriv V f x (w x)) := fun k => by
  have h1 : F.IsSmooth fun x => f x • w x := fun k =>
    (hf.contMDiffOn.smul (hw k)).congr fun x _ => map_smul _ _ _
  refine ((h _ h1 k).sub ((hf.comp contMDiff_snd).contMDiffOn.smul (h w hw k))).congr
    fun z _ => ?_
  have h2 := F.gradient_smul (hf.mdifferentiableAt (by simp)) (hw.isDiffAt z.2)
  show F'.turn k z.2 _ = F'.turn k z.2 _ - f z.2 • F'.turn k z.2 _
  rw [← map_smul, ← map_sub]
  refine congrArg _ ?_
  simp only [h2, map_smul, map_add, smul_add]
  abel

variable [FiniteDimensional ℝ E]

/-- The symbol in a gauge. -/
private def gaugeSymbol (F : MetricBundle T V) (F' : MetricBundle T W)
    (Z : P → M → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W) (k : T.Index) (z : P × M) :
    (PiLp 2 fun _ : Fin n => V) →L[ℝ] W :=
  (F'.turn k z.2 : W →L[ℝ] W) ∘L Z z.1 z.2 ∘L ((F.forms.turn k z.2).symm :
    (PiLp 2 fun _ : Fin n => V) →L[ℝ] PiLp 2 fun _ : Fin n => V)

private theorem contMDiffAt_gaugeSymbol [T2Space M] (h : ∀ w, F.IsSmooth w →
      F'.IsSmoothFamily univ fun p x => A p x (w x) + Z p x (F.gradient w x)) {k : T.Index}
    {z₀ : P × M} (hz : z₀.2 ∈ T.source k) (l : Fin n) (v : V) :
    ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, W) ∞
      (fun z => gaugeSymbol F F' Z k z (WithLp.toLp 2 (Pi.single l v))) z₀ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨w, hw, h1⟩ := F.exists_read_eventuallyEq hz v
  obtain ⟨f, hf, h2⟩ := exists_frameDeriv_gauge_eq T hz
  let B (x : M) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => frameDeriv (T.gauge k) i (f j) x
  have hB (i j : Fin n) : ContMDiffAt I 𝓘(ℝ) ∞ (fun x => B x i j) z₀.2 :=
    contMDiffAt_frameDeriv (((T.isLocalFrameOn_gauge k).contMDiffOn i).contMDiffAt
      ((T.isOpen_source k).mem_nhds hz)) (hf j).contMDiffAt
  have h3 : (B z₀.2).det ≠ 0 := by
    rw [show B z₀.2 = 1 from Matrix.ext h2, Matrix.det_one]
    exact one_ne_zero
  have h4 (j : Fin n) := (isSmoothFamily_symbol h (hf j) hw k).contMDiffAt
    ((isOpen_univ.prod (T.isOpen_source k)).mem_nhds (x := z₀) ⟨mem_univ _, hz⟩)
  have h5 (j : Fin n) : ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ) ∞ (fun z : P × M => (B z.2)⁻¹ j l) z₀ :=
    (contMDiffAt_matrix_inv_apply hB h3 j l).comp z₀ contMDiffAt_snd
  refine (contMDiffAt_finsetSum fun j (_ : j ∈ Finset.univ) =>
    (h5 j).smul (h4 j)).congr_of_eventuallyEq ?_
  have h6 : ContinuousAt (fun x => (B x).det) z₀.2 :=
    (continuous_id.matrix_det (A := fun B : Matrix (Fin n) (Fin n) ℝ => B)).continuousAt.comp
      (continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => (hB i j).continuousAt)
  filter_upwards [continuousAt_snd.eventually h1,
    continuousAt_snd.eventually (h6.eventually_ne h3)] with z h7 h8
  refine (sum_inv_smul h8.isUnit (fun i => gaugeSymbol F F' Z k z (WithLp.toLp 2 (Pi.single i v)))
    l).symm.trans (Finset.sum_congr rfl fun j _ => congrArg _ ?_)
  simp only [← map_smul, ← map_sum]
  refine congrArg (fun a => F'.turn k z.2 (Z z.1 z.2 a)) ((F.forms.turn k z.2).symm_apply_eq.2 ?_)
  have h9 : F.turn k z.2 (w z.2) = v := h7
  have h10 (i : Fin n) : B z.2 i j = ∑ m, T.turn k z.2 i m * frameDeriv T.frame m (f j) z.2 :=
    (map_sum (mfderiv I 𝓘(ℝ) (f j) z.2) _ _).trans
      (Finset.sum_congr rfl fun _ _ => map_smul _ _ _)
  refine PiLp.ext fun i => ?_
  rw [F.forms_turn_apply]
  simp [h9, h10, Finset.sum_smul, smul_smul, Pi.single_apply]

/-- **The coefficients** of operators of order one which carry each smooth section to a smooth
family are smooth families of fields. -/
theorem isFieldFamily_of_operator [T2Space M] (hK : IsCompact K) (hA : ∀ p, ∀ x ∉ K, A p x = 0)
    (hZ : ∀ p, ∀ x ∉ K, Z p x = 0) (h : ∀ w, F.IsSmooth w →
      F'.IsSmoothFamily univ fun p x => A p x (w x) + Z p x (F.gradient w x)) :
    F.IsFieldFamily F' K A ∧ F.forms.IsFieldFamily F' K Z := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h1 : F.forms.IsFieldFamily F' K Z := by
    refine ⟨hK, fun p x hx => hZ p x hx, fun {a} ha k => ?_⟩
    have h2 : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, (PiLp 2 fun _ : Fin n => V) →L[ℝ] W) ∞
        (gaugeSymbol F F' Z k) (univ ×ˢ T.source k) := by
      refine fun z hz => (contMDiffAt_clm_of_apply (I := 𝓘(ℝ, P).prod I) fun c =>
        (contMDiffAt_finsetSum fun l (_ : l ∈ Finset.univ) => contMDiffAt_gaugeSymbol h hz.2 l
          (c l)).congr_of_eventuallyEq (.of_forall fun y => ?_)).contMDiffWithinAt
      show _ = ∑ l, gaugeSymbol F F' Z k y (WithLp.toLp 2 (Pi.single l (c l)))
      rw [← map_sum, ← WithLp.toLp_sum, Finset.univ_sum_single]
    refine (h2.clm_apply ((ha k).comp contMDiffOn_snd fun z hz => hz.2)).congr fun z hz => ?_
    exact congrArg (fun a => F'.turn k z.2 (Z z.1 z.2 a))
      ((F.forms.turn k z.2).symm_apply_apply _).symm
  refine ⟨⟨hK, fun p x hx => hA p x hx, fun {w} hw => ?_⟩, h1⟩
  refine ((h w hw).sub (h1.isSmoothFamily (isSmooth_gradient hw))).congr fun p _ x => ?_
  exact (add_sub_cancel_right _ _).symm

end MetricBundle

end FurtherProofs.InstantonKnot
