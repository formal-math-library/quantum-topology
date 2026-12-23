/-
The form of a diagram in a chart of the compactified configurations.
-/
import Canon.Lemmas.Jacobi.Invariance.Closed
import Canon.Lemmas.Jacobi.Invariance.Directions
import Canon.Lemmas.Jacobi.Invariance.KnotChart

/-!
# The form of a diagram in a chart

In a small enough chart all moved directions are smooth in the parameter and the coordinates.
Their product of solid angle forms is the density of the moved configurations times the Jacobian,
and so is the part of it that goes with the differential of a function.

## Main definitions

* `Jacobi.Invariance.EdgeChart`

## Main results

* `Jacobi.Invariance.exists_edgeChart`
* `Jacobi.Invariance.EdgeChart.movedDensity_chart`
* `Jacobi.Invariance.EdgeChart.movedWeightTerm_chart`
* `Jacobi.Invariance.EdgeChart.form_closed`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped ContDiff Topology Classical

noncomputable section

namespace Jacobi.Invariance

open Convergence (Space Config pairForm pairForm_apply configBasis)
open Compactification (BlowupSpace)

variable {Γ : CurveFamily} {u₀ : ℝ} {t s : ℕ}

/-- A part of a knot chart about one of its points. -/
theorem KnotChart.exists_restrict (K : KnotChart Γ u₀ t s) {z : BlowupSpace t s}
    (hz : z ∈ compactified Γ u₀ t s) (hzK : z ∈ K.O) {W : Set (BlowupSpace t s)} (hW : IsOpen W)
    (hzW : z ∈ W) : ∃ L : KnotChart Γ u₀ t s, z ∈ L.O ∧ L.O ⊆ W ∧ ∀ x ∈ L.U, L.e x ∈ L.O ∩ W ∨
      x ∉ orthant (HalfEdge (Fin t) (Fin s)) ∧ L.e x ∈ W := by
  obtain ⟨hU, -⟩ := K.g_mem z ⟨hz, hzK⟩
  have hopen : IsOpen (K.U ∩ K.e ⁻¹' (W ∩ K.O)) :=
    K.contDiffOn_e.continuousOn.isOpen_inter_preimage K.isOpen_U (hW.inter K.isOpen_O)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hopen.mem_nhds
    ⟨hU, by rw [mem_preimage, K.e_g z ⟨hz, hzK⟩]; exact ⟨hzW, hzK⟩⟩)
  set B := Metric.ball (K.g z) δ
  set O := K.O ∩ W ∩ (K.O ∩ K.g ⁻¹' B)
  have hO : IsOpen O := (K.isOpen_O.inter hW).inter
    (K.contDiffOn_g.continuousOn.isOpen_inter_preimage K.isOpen_O Metric.isOpen_ball)
  refine ⟨{
    g := K.g
    e := K.e
    O := O
    U := B
    isOpen_O := hO
    isOpen_U := Metric.isOpen_ball
    convex_U := convex_ball _ _
    contDiffOn_g := K.contDiffOn_g.mono fun y hy => hy.1.1
    contDiffOn_e := K.contDiffOn_e.mono fun x hx => (hball hx).1
    g_mem := fun y hy => ⟨hy.2.2.2, (K.g_mem y ⟨hy.1, hy.2.1.1⟩).2⟩
    e_g := fun y hy => K.e_g y ⟨hy.1, hy.2.1.1⟩
    e_mem := fun x hx hxp => ?_
    interior_iff := fun x hx hxp => K.interior_iff x (hball hx).1 hxp
    ε := K.ε
    ε_eq := K.ε_eq
    sign := fun c hc hcO => K.sign c hc hcO.1.1 }, ⟨⟨hzK, hzW⟩, hzK, Metric.mem_ball_self hδ⟩,
    fun y hy => hy.1.2, fun x hx => ?_⟩
  · obtain ⟨⟨hC, hO'⟩, hg⟩ := K.e_mem x (hball hx).1 hxp
    exact ⟨⟨hC, ⟨hO', (hball hx).2.1⟩, hO', by rw [mem_preimage, hg]; exact hx⟩, hg⟩
  · by_cases hxp : x ∈ orthant (HalfEdge (Fin t) (Fin s))
    · obtain ⟨⟨hC, hO'⟩, hg⟩ := K.e_mem x (hball hx).1 hxp
      exact Or.inl ⟨⟨⟨hO', (hball hx).2.1⟩, hO', by rw [mem_preimage, hg]; exact hx⟩,
        (hball hx).2.1⟩
    · exact Or.inr ⟨hxp, (hball hx).2.1⟩

/-- A knot chart with the moved directions of the edges of a diagram. -/
structure EdgeChart (V : Variation Γ u₀) (D : Diagram (Fin t) (Fin s))
    extends KnotChart Γ u₀ t s where
  /-- The moved directions. -/
  G : HalfEdge (Fin t) (Fin s) → ℝ × BlowupSpace t s → Space
  /-- Where they are smooth. -/
  W : Set (BlowupSpace t s)
  isOpen_W : IsOpen W
  subset_W : O ⊆ W
  e_mem_W : ∀ x ∈ U, e x ∈ W
  contDiffOn_G : ∀ h, ContDiffOn ℝ ∞ (G h) (V.J ×ˢ W)
  G_ne_zero : ∀ h, ∀ u ∈ V.J, ∀ z ∈ compactified Γ u₀ t s, z ∈ O → G h (u, z) ≠ 0
  G_value : ∀ h u c, Function.Injective (Diagram.knotPosition (Γ.curve u₀) c) →
    blow Γ u₀ c ∈ W → G h (u, blow Γ u₀ c) =
      ‖Diagram.knotPosition (Γ.curve u₀) c (Diagram.vertexOf (D.pair h)) -
        Diagram.knotPosition (Γ.curve u₀) c (Diagram.vertexOf h)‖⁻¹ • V.edgeDiff D h (u, c)

/-- Charts with moved directions exist. -/
theorem exists_edgeChart (V : Variation Γ u₀) {D : Diagram (Fin t) (Fin s)} (hD : D.IsLoopFree)
    {z : BlowupSpace t s} (hz : z ∈ compactified Γ u₀ t s) :
    ∃ K : EdgeChart V D, z ∈ K.O := by
  obtain ⟨K, hzK⟩ := exists_knotChart hz
  choose W hW hzW G hG hG0 hval using fun h : HalfEdge (Fin t) (Fin s) =>
    V.exists_direction (hD h).symm hz
  obtain ⟨L, hzL, hLW, hLe⟩ := K.exists_restrict hz hzK (isOpen_iInter_of_finite hW)
    (mem_iInter.2 hzW)
  refine ⟨⟨L, G, ⋂ h, W h, isOpen_iInter_of_finite hW, hLW, fun x hx => ?_,
    fun h => (hG h).mono (prod_mono_right (iInter_subset _ h)),
    fun h u hu y hy hyO => hG0 h u hu y hy (mem_iInter.1 (hLW hyO) h),
    fun h u c hc hcW => hval h u c hc (mem_iInter.1 hcW h)⟩, hzL⟩
  rcases hLe x hx with h | h <;> exact h.2

/-- The value of the product of direction forms of given differences on given vectors. -/
def formValue (D : Diagram (Fin t) (Fin s)) {T : Finset (HalfEdge (Fin t) (Fin s))}
    (hT : D.IsEdgeDirection T) {M : Type*} [AddCommGroup M] [Module ℝ M]
    (y : HalfEdge (Fin t) (Fin s) → Space) (L : HalfEdge (Fin t) (Fin s) → M →ₗ[ℝ] Space)
    (w : HalfEdge (Fin t) (Fin s) → M) : ℝ :=
  ((2 : ℝ) ^ T.card)⁻¹ * pairForm (Convergence.pair_involutive D)
    (Convergence.mem_iff_pair_notMem hT) y L w

/-- The part of the form of the moved configurations that goes with the differential of a
function. -/
def movedWeightTerm (V : Variation Γ u₀) (D : Diagram (Fin t) (Fin s))
    {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T) (P : Config t s → ℝ)
    (c : Config t s) : ℝ :=
  ∑ b, fderiv ℝ P c (configBasis b) *
    formValue D hT (fun h => V.edgeDiff D h (u₀, c))
      (fun h => (fderiv ℝ (V.edgeDiff D h) (u₀, c) : ℝ × Config t s →ₗ[ℝ] Space))
      (Function.update (fun b => ((0 : ℝ), (configBasis b : Config t s))) b (1, 0))

namespace EdgeChart

variable {V : Variation Γ u₀} {D : Diagram (Fin t) (Fin s)} (K : EdgeChart V D)
  {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T)

/-- The moved direction of an edge in the coordinates. -/
def dir (h : HalfEdge (Fin t) (Fin s)) (q : ℝ × (HalfEdge (Fin t) (Fin s) → ℝ)) : Space :=
  K.G h (q.1, K.e q.2)

theorem contDiffOn_dir (h : HalfEdge (Fin t) (Fin s)) :
    ContDiffOn ℝ ∞ (K.dir h) (V.J ×ˢ K.U) :=
  (K.contDiffOn_G h).comp (contDiff_fst.contDiffOn.prodMk
    (K.contDiffOn_e.comp contDiff_snd.contDiffOn fun _ hq => hq.2))
    fun q hq => ⟨hq.1, K.e_mem_W _ hq.2⟩

theorem isOpen_dom : IsOpen (V.J ×ˢ K.U) := V.isOpen_J.prod K.isOpen_U

theorem dir_ne_zero (h : HalfEdge (Fin t) (Fin s)) {u : ℝ} (hu : u ∈ V.J)
    {x : HalfEdge (Fin t) (Fin s) → ℝ} (hx : x ∈ K.U)
    (hxp : x ∈ orthant (HalfEdge (Fin t) (Fin s))) : K.dir h (u, x) ≠ 0 :=
  K.G_ne_zero h u hu _ (K.e_mem x hx hxp).1.1 (K.e_mem x hx hxp).1.2

/-- The coordinate vectors, at rest in the parameter. -/
def frame (b : HalfEdge (Fin t) (Fin s)) : ℝ × (HalfEdge (Fin t) (Fin s) → ℝ) :=
  (0, Pi.single b 1)

/-- The form in the coordinates. -/
def form (q : ℝ × (HalfEdge (Fin t) (Fin s) → ℝ)) : ℝ :=
  formValue D hT (fun h => K.dir h q)
    (fun h => (fderiv ℝ (K.dir h) q : ℝ × (HalfEdge (Fin t) (Fin s) → ℝ) →ₗ[ℝ] Space)) frame

/-- The form with the parameter in the place of a coordinate. -/
def flux (j : HalfEdge (Fin t) (Fin s)) (q : ℝ × (HalfEdge (Fin t) (Fin s) → ℝ)) : ℝ :=
  formValue D hT (fun h => K.dir h q)
    (fun h => (fderiv ℝ (K.dir h) q : ℝ × (HalfEdge (Fin t) (Fin s) → ℝ) →ₗ[ℝ] Space))
    (Function.update frame j (1, 0))

/-- Where the form is smooth. -/
def nonsingular : Set (ℝ × (HalfEdge (Fin t) (Fin s) → ℝ)) :=
  (V.J ×ˢ K.U) ∩ ⋂ h, {q | q ∈ V.J ×ˢ K.U → K.dir h q ≠ 0}

theorem isOpen_nonsingular : IsOpen K.nonsingular := by
  have he : K.nonsingular = ⋂ h : Option (HalfEdge (Fin t) (Fin s)),
      h.elim (V.J ×ˢ K.U) fun h => (V.J ×ˢ K.U) ∩ K.dir h ⁻¹' {x | x ≠ 0} := by
    ext q
    simp only [nonsingular, mem_inter_iff, mem_iInter, Option.forall, Option.elim_none,
      Option.elim_some, mem_preimage, mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1, fun a => ⟨h.1, h.2 a h.1⟩⟩, fun h => ⟨h.1, fun a _ => (h.2 a).2⟩⟩
  rw [he]
  refine isOpen_iInter_of_finite fun h => ?_
  cases h with
  | none => exact K.isOpen_dom
  | some h =>
    exact (K.contDiffOn_dir h).continuousOn.isOpen_inter_preimage K.isOpen_dom isOpen_ne

theorem mem_nonsingular {u : ℝ} (hu : u ∈ V.J) {x : HalfEdge (Fin t) (Fin s) → ℝ} (hx : x ∈ K.U)
    (hxp : x ∈ orthant (HalfEdge (Fin t) (Fin s))) : (u, x) ∈ K.nonsingular :=
  ⟨⟨hu, hx⟩, mem_iInter.2 fun h _ => K.dir_ne_zero h hu hx hxp⟩

/-- The product of the forms is smooth. -/
theorem contDiffAt_formValue {q : ℝ × (HalfEdge (Fin t) (Fin s) → ℝ)} (hq : q ∈ K.nonsingular)
    (w : HalfEdge (Fin t) (Fin s) → ℝ × (HalfEdge (Fin t) (Fin s) → ℝ)) :
    ContDiffAt ℝ ∞ (fun q => formValue D hT (fun h => K.dir h q)
      (fun h => (fderiv ℝ (K.dir h) q : ℝ × (HalfEdge (Fin t) (Fin s) → ℝ) →ₗ[ℝ] Space)) w) q := by
  simp only [formValue, pairForm_apply, ContinuousLinearMap.coe_coe,
    Convergence.solidAngleForm_eq]
  refine contDiffAt_const.mul (ContDiffAt.sum fun σ _ => contDiffAt_const.mul
    (contDiffAt_prod fun h _ => ?_))
  have hd : ContDiffAt ℝ ∞ (K.dir h) q :=
    (K.contDiffOn_dir h).contDiffAt (K.isOpen_dom.mem_nhds hq.1)
  have hD : ∀ v, ContDiffAt ℝ ∞ (fun q => fderiv ℝ (K.dir h) q v) q := fun v =>
    (hd.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have h0 : K.dir h q ≠ 0 := mem_iInter.1 hq.2 h hq.1
  have hc : ∀ {f : ℝ × (HalfEdge (Fin t) (Fin s) → ℝ) → Space}, ContDiffAt ℝ ∞ f q →
      ∀ i, ContDiffAt ℝ ∞ (fun y => f y i) q := fun hf i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp q hf
  refine ContDiffAt.div ?_ (contDiffAt_const.mul ((hd.norm ℝ h0).pow 3))
    (mul_ne_zero (by positivity) (pow_ne_zero 3 (norm_ne_zero_iff.2 h0)))
  simp only [Convergence.tripleDet]
  exact (((hc hd 0).mul (((hc (hD _) 1).mul (hc (hD _) 2)).sub ((hc (hD _) 2).mul (hc (hD _) 1)))
    ).sub ((hc (hD _) 0).mul (((hc hd 1).mul (hc (hD _) 2)).sub ((hc hd 2).mul (hc (hD _) 1))))
    ).add ((hc (hD _) 0).mul (((hc hd 1).mul (hc (hD _) 2)).sub ((hc hd 2).mul (hc (hD _) 1))))

theorem contDiffOn_form : ContDiffOn ℝ ∞ (K.form hT) K.nonsingular := fun _ hq =>
  (K.contDiffAt_formValue hT hq _).contDiffWithinAt

theorem contDiffOn_flux (j : HalfEdge (Fin t) (Fin s)) :
    ContDiffOn ℝ ∞ (K.flux hT j) K.nonsingular := fun _ hq =>
  (K.contDiffAt_formValue hT hq _).contDiffWithinAt

/-- **Closedness in a chart.** -/
theorem form_closed {q : ℝ × (HalfEdge (Fin t) (Fin s) → ℝ)} (hq : q ∈ K.nonsingular) :
    fderiv ℝ (K.form hT) q (1, 0) = ∑ j, fderiv ℝ (K.flux hT j) q (frame j) := by
  have hline : ∀ (f : ℝ × (HalfEdge (Fin t) (Fin s) → ℝ) → ℝ) (a),
      DifferentiableAt ℝ f q → deriv (fun r : ℝ => f (q + r • a)) 0 = fderiv ℝ f q a := by
    intro f a hf
    have h1 : HasDerivAt (fun r : ℝ => q + r • a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add q
    exact (HasFDerivAt.comp_hasDerivAt_of_eq (f := fun r : ℝ => q + r • a) (0 : ℝ)
      hf.hasFDerivAt h1 (by simp)).deriv
  have hd : DifferentiableAt ℝ (K.form hT) q :=
    (K.contDiffAt_formValue hT hq _).differentiableAt (by simp)
  have hd' : ∀ j, DifferentiableAt ℝ (K.flux hT j) q := fun j =>
    (K.contDiffAt_formValue hT hq _).differentiableAt (by simp)
  rw [← hline _ _ hd, Finset.sum_congr rfl fun j _ => (hline _ (frame j) (hd' j)).symm]
  simp only [form, flux, formValue, deriv_const_mul_field']
  rw [← Finset.mul_sum, Convergence.pairForm_closed _ _
    (fun h => ((K.contDiffOn_dir h).contDiffAt (K.isOpen_dom.mem_nhds hq.1)).of_le
      (WithTop.coe_le_coe.2 le_top : (((2 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ _))
    (fun h _ => mem_iInter.1 hq.2 h hq.1)]

/-- The products of the forms of the directions and of the moved differences agree. -/
theorem formValue_dir {u : ℝ} {c : Config t s} (hu : u ∈ V.J)
    (hc : c ∈ chartConfigs K.toCornerChart) (hD : D.IsLoopFree)
    (w : HalfEdge (Fin t) (Fin s) → ℝ × Config t s) :
    formValue D hT (fun h => V.edgeDiff D h (u, c))
        (fun h => (fderiv ℝ (V.edgeDiff D h) (u, c) : ℝ × Config t s →ₗ[ℝ] Space)) w =
      formValue D hT (fun h => K.dir h (u, K.g (blow Γ u₀ c)))
        (fun h => (fderiv ℝ (K.dir h) (u, K.g (blow Γ u₀ c)) :
          ℝ × (HalfEdge (Fin t) (Fin s) → ℝ) →ₗ[ℝ] Space))
        (fun b => ((w b).1, configVec (fderiv ℝ
          (fun c => configVec.symm (K.g (blow Γ u₀ c))) c (w b).2))) := by
  obtain ⟨hφ, -⟩ := chart_derivative K.toCornerChart hc
  set φ : Config t s → Config t s := fun c => configVec.symm (K.g (blow Γ u₀ c)) with hφdef
  set Φ : ℝ × Config t s → ℝ × (HalfEdge (Fin t) (Fin s) → ℝ) :=
    fun p => (p.1, configVec (φ p.2)) with hΦdef
  have hΦ : HasFDerivAt Φ ((ContinuousLinearMap.fst ℝ ℝ (Config t s)).prod
      ((configVec (t := t) (s := s)).toContinuousLinearMap.comp ((fderiv ℝ φ c).comp
        (ContinuousLinearMap.snd ℝ ℝ (Config t s))))) (u, c) :=
    hasFDerivAt_fst.prodMk (HasFDerivAt.comp (f := fun p : ℝ × Config t s => φ p.2) (u, c)
      configVec.hasFDerivAt (HasFDerivAt.comp (f := Prod.snd) (g := φ) (u, c)
        (hφ.differentiableAt (by simp)).hasFDerivAt hasFDerivAt_snd))
  have hΦc : Φ (u, c) = (u, K.g (blow Γ u₀ c)) := by simp [Φ, φ]
  have hx := K.g_mem _ ⟨blow_mem hc.1, hc.2⟩
  simp only [formValue, pairForm_apply]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun σ _ => congrArg (_ * ·)
    (Finset.prod_congr rfl fun h _ => ?_))
  set P := V.edgeDiff D h
  set n : ℝ × Config t s → ℝ := fun p => ‖Diagram.knotPosition (Γ.curve u₀) p.2
      (Diagram.vertexOf (D.pair h)) - Diagram.knotPosition (Γ.curve u₀) p.2 (Diagram.vertexOf h)‖⁻¹
  have hne : Diagram.knotPosition (Γ.curve u₀) c (Diagram.vertexOf (D.pair h)) -
      Diagram.knotPosition (Γ.curve u₀) c (Diagram.vertexOf h) ≠ 0 :=
    sub_ne_zero.2 fun e => hD h (hc.1 e)
  have hn : DifferentiableAt ℝ n (u, c) :=
    ((((Variation.contDiff_position (Γ := Γ) (u₀ := u₀) (Diagram.vertexOf (D.pair h))).sub
      (Variation.contDiff_position (Diagram.vertexOf h))).differentiable (by simp) (u, c)).norm ℝ
        hne).inv (norm_ne_zero_iff.2 hne)
  have hP : DifferentiableAt ℝ P (u, c) := (V.contDiff_edgeDiff D h).differentiable (by simp) _
  have hG : DifferentiableAt ℝ (K.dir h) (Φ (u, c)) := by
    rw [hΦc]
    exact ((K.contDiffOn_dir h).contDiffAt (K.isOpen_dom.mem_nhds ⟨hu, hx.1⟩)).differentiableAt
      (by simp)
  have hev : (fun p => n p • P p) =ᶠ[𝓝 (u, c)] fun p => K.dir h (Φ p) := by
    filter_upwards [((isOpen_chartConfigs K.toCornerChart).preimage continuous_snd).mem_nhds hc]
      with p hp
    simp only [dir, Φ, φ, ContinuousLinearEquiv.apply_symm_apply]
    rw [K.e_g _ ⟨blow_mem hp.1, hp.2⟩, K.G_value h p.1 p.2 hp.1 (K.subset_W hp.2)]
  have huniq := (hG.hasFDerivAt.comp (u, c) hΦ).unique
    ((hn.hasFDerivAt.smul hP.hasFDerivAt).congr_of_eventuallyEq hev.symm)
  have hval : K.dir h (u, K.g (blow Γ u₀ c)) = n (u, c) • P (u, c) := by
    rw [← hΦc]
    exact hev.self_of_nhds.symm
  have happ : ∀ v : ℝ × Config t s,
      fderiv ℝ (K.dir h) (u, K.g (blow Γ u₀ c)) (v.1, configVec (fderiv ℝ φ c v.2)) =
        n (u, c) • fderiv ℝ P (u, c) v + fderiv ℝ n (u, c) v • P (u, c) := fun v => by
    rw [← hΦc]
    simpa using DFunLike.congr_fun huniq v
  simp only [ContinuousLinearMap.coe_coe, happ, hval]
  exact (Convergence.solidAngleForm_rescale (inv_pos.2 (norm_pos_iff.2 hne)) _ _ _ _ _).symm

/-- A linear map between the frames multiplies the product of forms by its determinant. -/
theorem formValue_det {q : ℝ × (HalfEdge (Fin t) (Fin s) → ℝ)}
    (r : (HalfEdge (Fin t) (Fin s) → ℝ) →ₗ[ℝ] ℝ) (A : Config t s →ₗ[ℝ] Config t s) :
    formValue D hT (fun h => K.dir h q)
        (fun h => (fderiv ℝ (K.dir h) q : ℝ × (HalfEdge (Fin t) (Fin s) → ℝ) →ₗ[ℝ] Space))
        (fun b => (r (configVec (A (configBasis b))), configVec (A (configBasis b)))) =
      LinearMap.det A * formValue D hT (fun h => K.dir h q)
        (fun h => (fderiv ℝ (K.dir h) q : ℝ × (HalfEdge (Fin t) (Fin s) → ℝ) →ₗ[ℝ] Space))
        (fun b => (r (Pi.single b 1), Pi.single b 1)) := by
  set j : Config t s →ₗ[ℝ] ℝ × (HalfEdge (Fin t) (Fin s) → ℝ) :=
    (r.prod LinearMap.id).comp (configVec (t := t) (s := s)).toContinuousLinearMap.toLinearMap with hj
  have e : ∀ (B : Config t s →ₗ[ℝ] Config t s),
      formValue D hT (fun h => K.dir h q)
          (fun h => (fderiv ℝ (K.dir h) q : ℝ × (HalfEdge (Fin t) (Fin s) → ℝ) →ₗ[ℝ] Space))
          (fun b => j (B (configBasis b))) =
        formValue D hT (fun h => K.dir h q)
          (fun h => ((fderiv ℝ (K.dir h) q : ℝ × (HalfEdge (Fin t) (Fin s) → ℝ) →ₗ[ℝ] Space).comp
            j).comp B) configBasis := fun B => by
    simp [formValue, pairForm_apply]
  have e1 := e LinearMap.id
  simp only [LinearMap.id_apply, LinearMap.comp_id] at e1
  have hb : ∀ b, j (configBasis b) = (r (Pi.single b 1), Pi.single b 1) := fun b => by
    simp [j, configVec_configBasis]
  rw [← funext hb, e1]
  refine (e A).trans ?_
  simp only [formValue, Convergence.pairForm_comp]
  ring

/-- **The form in a chart is the moved density.** -/
theorem movedDensity_chart {u : ℝ} {c : Config t s} (hu : u ∈ V.J)
    (hc : c ∈ chartConfigs K.toCornerChart) (hD : D.IsLoopFree) :
    V.movedDensity D hT (u, c) =
      chartJacobian Γ u₀ K.g c * K.form hT (u, K.g (blow Γ u₀ c)) := by
  have h := K.formValue_det hT (q := (u, K.g (blow Γ u₀ c))) 0
    (fderiv ℝ (fun c => configVec.symm (K.g (blow Γ u₀ c))) c).toLinearMap
  simp only [LinearMap.zero_apply] at h
  exact (K.formValue_dir hT hu hc hD _).trans h

/-- The part with the differential of a function, in a chart. -/
theorem movedWeightTerm_chart {P : BlowupSpace t s → ℝ} (hP : ContDiff ℝ ∞ P) {c : Config t s}
    (hc : c ∈ chartConfigs K.toCornerChart) (hD : D.IsLoopFree) :
    movedWeightTerm V D hT (fun c => P (blow Γ u₀ c)) c =
      chartJacobian Γ u₀ K.g c *
        ∑ j, fderiv ℝ (fun x => P (K.e x)) (K.g (blow Γ u₀ c)) (Pi.single j 1) *
          K.flux hT j (u₀, K.g (blow Γ u₀ c)) := by
  obtain ⟨hφ, -⟩ := chart_derivative K.toCornerChart hc
  set φ : Config t s → Config t s := fun c => configVec.symm (K.g (blow Γ u₀ c)) with hφdef
  have hx := K.g_mem _ ⟨blow_mem hc.1, hc.2⟩
  set x := K.g (blow Γ u₀ c) with hxdef
  set r := fderiv ℝ (fun x => P (K.e x)) x
  have hdP : ∀ v, fderiv ℝ (fun c => P (blow Γ u₀ c)) c v = r (configVec (fderiv ℝ φ c v)) := by
    intro v
    have hev : (fun c => P (blow Γ u₀ c)) =ᶠ[𝓝 c] fun c => P (K.e (configVec (φ c))) := by
      filter_upwards [(isOpen_chartConfigs K.toCornerChart).mem_nhds hc] with y hy
      simp only [φ, ContinuousLinearEquiv.apply_symm_apply]
      rw [K.e_g _ ⟨blow_mem hy.1, hy.2⟩]
    have hin : HasFDerivAt (fun c => configVec (φ c))
        ((configVec (t := t) (s := s)).toContinuousLinearMap.comp (fderiv ℝ φ c)) c :=
      configVec.hasFDerivAt.comp c (hφ.differentiableAt (by simp)).hasFDerivAt
    have hout : DifferentiableAt ℝ (fun x => P (K.e x)) (configVec (φ c)) := by
      simp only [φ, ContinuousLinearEquiv.apply_symm_apply]
      exact ((hP.contDiffAt).comp x
        (K.contDiffOn_e.contDiffAt (K.isOpen_U.mem_nhds hx.1))).differentiableAt (by simp)
    rw [hev.fderiv_eq]
    refine (DFunLike.congr_fun (HasFDerivAt.comp (g := fun x => P (K.e x))
      (f := fun c => configVec (φ c)) c hout.hasFDerivAt hin).fderiv v).trans ?_
    simp [φ, r, x]
  have hsum : ∀ {M : Type} [AddCommGroup M] [Module ℝ M] (y : HalfEdge (Fin t) (Fin s) → Space)
      (L : HalfEdge (Fin t) (Fin s) → M →ₗ[ℝ] Space) (v : HalfEdge (Fin t) (Fin s) → M)
      (a : HalfEdge (Fin t) (Fin s) → ℝ) (U : M),
      formValue D hT y L (fun b => v b + a b • U) = formValue D hT y L v +
        ∑ b, a b * formValue D hT y L (Function.update v b U) := by
    intro M _ _ y L v a U
    simp only [formValue, Convergence.alternatingMap_add_smul, mul_add, Finset.mul_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun b _ => by ring)
  have hconf : movedWeightTerm V D hT (fun c => P (blow Γ u₀ c)) c =
      formValue D hT (fun h => V.edgeDiff D h (u₀, c))
          (fun h => (fderiv ℝ (V.edgeDiff D h) (u₀, c) : ℝ × Config t s →ₗ[ℝ] Space))
          (fun b => (r (configVec (fderiv ℝ φ c (configBasis b))), configBasis b)) -
        formValue D hT (fun h => V.edgeDiff D h (u₀, c))
          (fun h => (fderiv ℝ (V.edgeDiff D h) (u₀, c) : ℝ × Config t s →ₗ[ℝ] Space))
          (fun b => ((0 : ℝ), configBasis b)) := by
    have he : (fun b => (r (configVec (fderiv ℝ φ c (configBasis b))),
        (configBasis b : Config t s))) = fun b => ((0 : ℝ), (configBasis b : Config t s)) +
          fderiv ℝ (fun c => P (blow Γ u₀ c)) c (configBasis b) • ((1 : ℝ), (0 : Config t s)) :=
      funext fun b => by simp [hdP]
    rw [he, hsum, add_sub_cancel_left]
    rfl
  have hchart : ∑ j, r (Pi.single j 1) * K.flux hT j (u₀, x) =
      formValue D hT (fun h => K.dir h (u₀, x))
          (fun h => (fderiv ℝ (K.dir h) (u₀, x) :
            ℝ × (HalfEdge (Fin t) (Fin s) → ℝ) →ₗ[ℝ] Space))
          (fun b => (r (Pi.single b 1), Pi.single b 1)) - K.form hT (u₀, x) := by
    have he : (fun b => (r (Pi.single b 1), (Pi.single b 1 : HalfEdge (Fin t) (Fin s) → ℝ))) =
        fun b => frame b + r (Pi.single b 1) • ((1 : ℝ), (0 : HalfEdge (Fin t) (Fin s) → ℝ)) :=
      funext fun b => by simp [frame]
    rw [he, hsum, form, add_sub_cancel_left]
    rfl
  rw [hconf, hchart, mul_sub, K.formValue_dir hT V.mem_J hc hD,
    K.formValue_dir hT V.mem_J hc hD]
  refine congrArg₂ (· - ·) (K.formValue_det hT r.toLinearMap (fderiv ℝ φ c).toLinearMap) ?_
  have h0 := K.formValue_det hT (q := (u₀, x)) 0 (fderiv ℝ φ c).toLinearMap
  simp only [LinearMap.zero_apply] at h0
  exact h0

end EdgeChart

end Jacobi.Invariance
