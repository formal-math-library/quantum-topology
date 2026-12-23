/-
Every bordism is a compact cobordism with half-cylinders attached.
-/
import Canon.Lemmas.Manifold.CutAlongModel.Faces
import Canon.Lemmas.Manifold.OutwardOfNegative
import Canon.Lemmas.Manifold.RegularCut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.SliceSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ExistsOrientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrientedCylinder
import Canon.Manifold.ModelChangeEuclidean

/-!
# The cobordism in a bordism

The complement of the ends of a bordism beyond the times `-1` and `1` is a compact oriented manifold
with boundary, and the two slices at these times are its oriented boundary.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsPositive.preservesAt`: maps with positive matrices
  preserve orientations.
* `FurtherProofs.InstantonKnot.Bordism.exists_cobordism`: the cobordism.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Manifold ComplementaryLemmas

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Maps with positive matrices preserve orientations. -/
theorem MetricFrame.IsPositive.preservesAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n}
    {T' : MetricFrame I' N n} {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' N}
    {j : OpenPartialHomeomorph N M} (h : T'.IsPositive T j) (hT' : T'.IsOriented o')
    (hT : T.IsOriented o) {x : N} (hx : x ∈ j.source) : o'.PreservesAt o j x := by
  obtain ⟨hn', h1'⟩ := hT'
  obtain ⟨hn, h1⟩ := hT
  obtain ⟨B, hB, hB'⟩ := h.exists_matrix x hx
  obtain ⟨b, hb, hbo⟩ := exists_basis_of_frameSign_eq_one (h1' x)
  obtain ⟨c, hc, hco⟩ := exists_basis_of_frameSign_eq_one (h1 (j x))
  refine Orientation.preservesAt_of_basis_det_pos hn' hn (b.reindex (finCongr hn'))
    (c.reindex (finCongr hn)) ?_ ?_ ?_
  · rw [← hbo]
    congr 1
    ext i
    simp
  · rw [← hco]
    congr 1
    ext i
    simp
  · have h2 : (fun i => mfderiv I' I j x (b.reindex (finCongr hn') i)) =
        fun i => ∑ l, B i l • c.reindex (finCongr hn) l := by
      funext i
      rw [Basis.reindex_apply, hb]
      refine (hB' i).trans (Finset.sum_congr rfl fun l _ => ?_)
      rw [Basis.reindex_apply, hc]
      rfl
    rw [h2, Basis.det_apply]
    have h3 : (c.reindex (finCongr hn)).toMatrix (fun i => ∑ l, B i l • c.reindex (finCongr hn) l) =
        B.transpose := by
      ext i k
      simp [Basis.toMatrix_apply, Finsupp.single_apply]
    rw [h3, Matrix.det_transpose]
    exact hB

/-- The face of a compact part at an end. -/
private theorem isOrientedFace_end {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {M : Type}
    [TopologicalSpace M] [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
    [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {o : Manifold.Orientation (𝓡 3) Y} {oM : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) M}
    {oW : Manifold.Orientation (𝓡∂ 4) W} {f : W → M} {i : Y → W}
    {e : OpenPartialHomeomorph (ℝ × Y) M} {s : ℝ} (hs : s * s = 1)
    (hes : e.source = {p | 0 < s * p.1})
    (he : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ e e.source)
    (he' : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ e.symm e.target)
    (heo : ∀ p ∈ e.source, (Manifold3.realLine.prod o).PreservesAt oM e p)
    (hf : ContMDiff (𝓡∂ 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ f) (ho : oW.Preserves oM f)
    (hi : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ i) (hb : ∀ y, (𝓡∂ 4).IsBoundaryPoint (i y))
    (hfi : ∀ y, f (i y) = e (s, y)) (hr : ∀ w, f w ∈ e.target → s * (e.symm (f w)).1 ≤ 1) :
    (0 < s → IsOrientedFace (𝓡 3) o.toFun univ i oW) ∧
      (s < 0 → IsOrientedFace (𝓡 3) (-o).toFun univ i oW) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let τ : ℝ → ℝ := fun t => s * Real.exp (s * t)
  have hτ (t : ℝ) : HasDerivAt τ (Real.exp (s * t)) t := by
    refine ((((hasDerivAt_id t).const_mul s).exp).const_mul s).congr_deriv ?_
    simp only [id_eq, mul_one]
    linear_combination Real.exp (s * t) * hs
  have hτ0 : τ 0 = s := by simp [τ]
  have hτs (p : ℝ × Y) : Prod.map τ id p ∈ e.source := by
    rw [hes]
    show 0 < s * (s * Real.exp (s * p.1))
    rw [← mul_assoc, hs, one_mul]
    exact Real.exp_pos _
  have hm (p : ℝ × Y) :
      MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (Prod.map τ id) p :=
    MDifferentiableAt.prodMap (hτ p.1).differentiableAt.mdifferentiableAt mdifferentiableAt_id
  have hed (p : ℝ × Y) (hp : p ∈ e.source) :
      MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) e p :=
    (he.contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt hn
  have hed' (z : M) (hz : z ∈ e.target) :
      MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) e.symm z :=
    (he'.contMDiffAt (e.open_target.mem_nhds hz)).mdifferentiableAt hn
  let β : ℝ × Y → M := e ∘ Prod.map τ id
  have hβ : MDifferentiable (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) β := fun p =>
    (hed _ (hτs p)).comp p (hm p)
  have hβi (y : Y) : β (0, y) = f (i y) := by
    rw [hfi]
    exact congrArg e (Prod.ext hτ0 rfl)
  have hβo (y : Y) : (lineOrientation.prod o).PreservesAt oM β ((0 : ℝ), y) := by
    refine Orientation.PreservesAt.comp (heo _ (hτs _)) ?_ (hed _ (hτs _)) (hm _)
    exact Orientation.PreservesAt.prodMap
      (Orientation.preservesAt_ofModel_of_hasDerivAt_pos (hτ 0) (Real.exp_pos _) _)
      (Orientation.preservesAt_id o y) (hτ 0).differentiableAt.mdifferentiableAt
      mdifferentiableAt_id
  have key := isOrientedFace_of_line hf ho (by simp) hi hb hβ hβi hβo (fun a => 0 < s * a) ?_
  · exact ⟨fun h => key.1 fun a ha => (mul_pos_iff_of_pos_left h).1 ha,
      fun h => key.2 fun a ha => neg_of_mul_pos_right ha h.le⟩
  intro y v hv
  obtain ⟨A, hA, -⟩ := hβo y
  have hyt : f (i y) ∈ e.target := by
    rw [← hβi]
    exact e.map_source (hτs _)
  -- the time as a function on the compact part, which is least at the end
  let g : M → ℝ := fun z => 1 - s * (e.symm z).1
  have hg : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) g (f (i y)) :=
    ((contDiff_const.sub (contDiff_const.mul contDiff_id)).differentiable
      (f := fun t : ℝ => 1 - s * t) one_ne_zero _).mdifferentiableAt.comp _
        (mdifferentiableAt_fst.comp _ (hed' _ hyt))
  have hgβ (a : ℝ) (u : EuclideanSpace ℝ (Fin 3)) : (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) g
      (f (i y)) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) β ((0 : ℝ), y) (a, u)) : ℝ) =
        -(s * a) := by
    have h1 := mfderiv_comp_apply (I' := 𝓘(ℝ, ℝ).prod (𝓡 3)) ((0 : ℝ), y) ((hβi y).symm ▸ hg)
      (hβ ((0 : ℝ), y)) (a, u)
    have h2 : g ∘ β = (fun t => 1 - s * τ t) ∘ Prod.fst := funext fun p => by
      show 1 - s * (e.symm (e (Prod.map τ id p))).1 = _
      rw [e.left_inv (hτs p)]
      rfl
    have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => 1 - s * τ t) 0 _ :=
      (((hτ 0).const_mul s).const_sub 1).hasFDerivAt.hasMFDerivAt
    have h4 := (h3.comp ((0 : ℝ), y) (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3)
      ((0 : ℝ), y))).mfderiv
    rw [← hβi y, ← h1, h2, h4]
    show a * -(s * Real.exp (s * 0)) = -(s * a)
    rw [mul_zero, Real.exp_zero]
    ring
  classical
  let F : W → ℝ := fun w => if f w ∈ e.target then g (f w) else 0
  have hF : F =ᶠ[𝓝 (i y)] g ∘ f := by
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hyt)]
      with w hw using if_pos hw
  have hF' (w : TangentSpace (𝓡∂ 4) (i y)) := (DFunLike.congr_fun hF.mfderiv_eq w).trans
    (mfderiv_comp_apply (I' := 𝓘(ℝ, ℝ).prod (𝓡 3)) (i y) hg (hf.mdifferentiableAt hn) w)
  have hF0 (w : W) : F (i y) ≤ F w := by
    have h1 : F (i y) = 0 := by
      show (if f (i y) ∈ e.target then 1 - s * (e.symm (f (i y))).1 else 0) = 0
      rw [if_pos hyt, ← hβi]
      show 1 - s * (e.symm (e (Prod.map τ id (0, y)))).1 = 0
      rw [e.left_inv (hτs _)]
      show 1 - s * τ 0 = 0
      rw [hτ0, hs, sub_self]
    rw [h1]
    by_cases hw : f w ∈ e.target
    · exact (sub_nonneg.2 (hr w hw)).trans_eq (if_pos hw).symm
    · exact (if_neg hw).ge
  have hval (w : TangentSpace (𝓡∂ 4) (i y)) (a : ℝ) (u : EuclideanSpace ℝ (Fin 3))
      (hw : (mfderiv (𝓡∂ 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) f (i y) w : ℝ × EuclideanSpace ℝ (Fin 3)) =
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) β ((0 : ℝ), y) (a, u)) :
      (mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ) F (i y) w : ℝ) = -(s * a) :=
    (hF' w).trans ((congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) g (f (i y))) hw).trans
      (hgβ a u))
  obtain ⟨⟨a, u⟩, hau⟩ := A.surjective (mfderiv (𝓡∂ 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) f (i y) v)
  refine ⟨a, u, ?_, hau.symm.trans (hA (a, u))⟩
  have h1 := (isOutwardPointing_iff_mfderiv_neg (hb y) ((hg.comp _
    (hf.mdifferentiableAt hn)).congr_of_eventuallyEq hF) hF0 (fun h0 => ?_) v).1 hv
  · rw [hval v a u (hau.symm.trans (hA (a, u)))] at h1
    exact neg_neg_iff_pos.1 h1
  · obtain ⟨C, hC, -⟩ := ho (i y)
    obtain ⟨w, hw⟩ := C.surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) β
      ((0 : ℝ), y) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))))
    have h1 := hval w 1 0 ((hC w).symm.trans hw)
    rw [h0] at h1
    have h2 : -(s * 1) = 0 := h1.symm
    rw [mul_one, neg_eq_zero] at h2
    rw [h2, mul_zero] at hs
    exact zero_ne_one hs

/-- The compact part is cut out by a regular function near an end. -/
private theorem exists_regular_end {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {M : Type}
    [TopologicalSpace M] [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
    [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] {M' : Type} [TopologicalSpace M']
    [ChartedSpace (EuclideanHalfSpace 4) M'] [IsManifold (𝓡∂ 4) ∞ M']
    (δ : M ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓡∂ 4⟯ M') {K : Set M}
    {e : OpenPartialHomeomorph (ℝ × Y) M} {s : ℝ} (hs : s * s = 1)
    (hes : e.source = {p | 0 < s * p.1})
    (he : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ e e.source)
    (he' : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ e.symm e.target)
    (hK : ∀ p ∈ e.source, e p ∈ K ↔ s * p.1 ≤ 1) (y : Y) :
    (∃ (h : M' → ℝ) (O : Set M'), O ∈ 𝓝 (δ (e (s, y))) ∧ ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ h O ∧
      h (δ (e (s, y))) = 0 ∧ mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ) h (δ (e (s, y))) ≠ 0 ∧
        ∀ z ∈ O, z ∈ δ.symm ⁻¹' K ↔ 0 ≤ h z) ∧ δ.symm ⁻¹' K ∉ 𝓝 (δ (e (s, y))) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hy : ((s, y) : ℝ × Y) ∈ e.source := by
    rw [hes]
    exact one_pos.trans_eq hs.symm
  have hs0 : s ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hs
    exact zero_ne_one hs
  -- the line along the end
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 4) (fun t : ℝ => δ (e (t, y))) s :=
    (δ.contMDiff.mdifferentiableAt hn).comp s (((he.contMDiffAt
      (e.open_source.mem_nhds hy)).mdifferentiableAt hn).comp s
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const))
  have hs' : ∀ᶠ t in 𝓝 s, ((t, y) : ℝ × Y) ∈ e.source :=
    (Continuous.prodMk_left y).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hy)
  have hO : δ.symm ⁻¹' e.target ∈ 𝓝 (δ (e (s, y))) :=
    (e.open_target.preimage δ.symm.continuous).mem_nhds (by
      show δ.symm (δ (e (s, y))) ∈ e.target
      rw [δ.symm_apply_apply]
      exact e.map_source hy)
  have hh : ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ (fun z => 1 - s * (e.symm (δ.symm z)).1)
      (δ.symm ⁻¹' e.target) :=
    (contMDiff_iff_contDiff.2 (contDiff_const.sub (contDiff_const.mul contDiff_id)) :
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => 1 - s * t).comp_contMDiffOn
        (contMDiff_fst.comp_contMDiffOn (he'.comp δ.symm.contMDiff.contMDiffOn fun _ h => h))
  refine ⟨⟨_, _, hO, hh, ?_, fun h0 => ?_, fun z hz => ?_⟩, fun h0 => ?_⟩
  · show 1 - s * (e.symm (δ.symm (δ (e (s, y))))).1 = 0
    rw [δ.symm_apply_apply, e.left_inv hy, hs, sub_self]
  · have h1 : (fun z => 1 - s * (e.symm (δ.symm z)).1) ∘ (fun t : ℝ => δ (e (t, y))) =ᶠ[𝓝 s]
        fun t => 1 - s * t := by
      filter_upwards [hs'] with t ht
      show 1 - s * (e.symm (δ.symm (δ (e (t, y))))).1 = _
      rw [δ.symm_apply_apply, e.left_inv ht]
    have h2 := mfderiv_comp_apply s ((hh.contMDiffAt hO).mdifferentiableAt hn) hγ (1 : ℝ)
    have h3 := (((hasDerivAt_id s).const_mul s).const_sub 1).hasFDerivAt.hasMFDerivAt.mfderiv
    have h4 : (1 : ℝ) * -(s * 1) = 0 :=
      (congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) (h1.mfderiv_eq.trans h3)).symm.trans
        (h2.trans (congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ =>
          L (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (fun t : ℝ => δ (e (t, y))) s (1 : ℝ))) h0))
    exact hs0 (by linarith)
  · show δ.symm z ∈ K ↔ 0 ≤ 1 - s * (e.symm (δ.symm z)).1
    rw [sub_nonneg, ← hK _ (e.map_target hz), e.right_inv hz]
  · have h1 : IsLocalMax (fun t => s * t) s := by
      filter_upwards [hs', hγ.continuousAt.preimage_mem_nhds h0] with t ht ht'
      rw [hs]
      refine (hK _ ht).1 ?_
      have h1 : δ.symm (δ (e (t, y))) ∈ K := ht'
      rwa [δ.symm_apply_apply] at h1
    have h2 := h1.hasDerivAt_eq_zero ((hasDerivAt_id s).const_mul s)
    exact hs0 (by rwa [mul_one] at h2)

/-- **Every bordism has a compact part**: it is a compact oriented cobordism with half-cylinders
attached. -/
theorem Bordism.exists_cobordism {N N' : FloerSlice}
    (X : Bordism (fun _ : Unit => N) fun _ : Unit => N') :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
      (_ : ChartedSpace (EuclideanHalfSpace 4) W) (_ : IsManifold (𝓡∂ 4) ∞ W)
      (oW : Manifold.Orientation (𝓡∂ 4) W) (j : N.Space ⊕ N'.Space → W) (f : W → X.Space),
      X.IsCompletion oW j f := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let δ : X.Space ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓡∂ 4⟯ RealProdOverHalfSpace 3 X.Space :=
    RealProdOverHalfSpace.diffeomorph 3 X.Space ∞
  let K₀ : Set X.Space := (X.incoming () '' {p | p.1 < -1} ∪ X.outgoing () '' {p | 1 < p.1})ᶜ
  let K : Set (RealProdOverHalfSpace 3 X.Space) := δ.symm ⁻¹' K₀
  have hd : Disjoint (X.incoming ()).target (X.outgoing ()).target :=
    X.disjoint (i := .inl ()) (j := .inr ()) Sum.inl_ne_inr
  have hsi : (X.incoming ()).source = {p | 0 < -1 * p.1} := by
    rw [X.source_incoming]
    ext p
    simp
  have hso : (X.outgoing ()).source = {p | 0 < 1 * p.1} := by
    rw [X.source_outgoing]
    ext p
    simp
  have hi' : {p : ℝ × N.Space | p.1 < -1} ⊆ (X.incoming ()).source := fun p hp => by
    rw [X.source_incoming]
    exact lt_trans (show p.1 < -1 from hp) neg_one_lt_zero
  have ho' : {p : ℝ × N'.Space | 1 < p.1} ⊆ (X.outgoing ()).source := fun p hp => by
    rw [X.source_outgoing]
    exact one_pos.trans (show 1 < p.1 from hp)
  have hi : ∀ p ∈ (X.incoming ()).source, X.incoming () p ∈ K₀ ↔ -1 * p.1 ≤ 1 := fun p hp => by
    show ¬ (_ ∨ _) ↔ _
    rw [(X.incoming ()).injOn.mem_image_iff hi' hp, or_iff_left, mem_ofPred_eq, not_lt, neg_one_mul,
      neg_le]
    rintro ⟨q, hq, hqp⟩
    exact disjoint_left.1 hd ((X.incoming ()).map_source hp)
      (hqp ▸ (X.outgoing ()).map_source (ho' hq))
  have ho : ∀ p ∈ (X.outgoing ()).source, X.outgoing () p ∈ K₀ ↔ 1 * p.1 ≤ 1 := fun p hp => by
    show ¬ (_ ∨ _) ↔ _
    rw [(X.outgoing ()).injOn.mem_image_iff ho' hp, or_iff_right, mem_ofPred_eq, not_lt, one_mul]
    rintro ⟨q, hq, hqp⟩
    exact disjoint_left.1 hd ((X.incoming ()).map_source (hi' hq))
      (hqp ▸ (X.outgoing ()).map_source hp)
  have h1 := exists_regular_end δ (by norm_num) hsi (X.agreesAlong_incoming ()).isPositive.1
    (X.agreesAlong_incoming ()).isPositive.2 hi
  have h2 := exists_regular_end δ (by norm_num) hso (X.agreesAlong_outgoing ()).isPositive.1
    (X.agreesAlong_outgoing ()).isPositive.2 ho
  have hK : ∀ x ∈ K, K ∈ 𝓝 x ∨ (∃ y, x = δ (X.incoming () (-1, y))) ∨
      ∃ y, x = δ (X.outgoing () (1, y)) := by
    intro x hx
    by_cases hxi : δ.symm x ∈ X.incoming () '' {p | p.1 ≤ -1}
    · obtain ⟨⟨t, y⟩, ht : t ≤ -1, hty⟩ := hxi
      have hp : ((t, y) : ℝ × N.Space) ∈ (X.incoming ()).source := by
        rw [X.source_incoming]
        exact lt_of_le_of_lt ht neg_one_lt_zero
      have h3 : t = -1 := le_antisymm ht
        (neg_le.1 ((neg_one_mul t).symm.trans_le ((hi _ hp).1 (hty ▸ hx))))
      exact .inr (.inl ⟨y, by rw [← h3, hty, δ.apply_symm_apply]⟩)
    by_cases hxo : δ.symm x ∈ X.outgoing () '' {p | 1 ≤ p.1}
    · obtain ⟨⟨t, y⟩, ht : 1 ≤ t, hty⟩ := hxo
      have hp : ((t, y) : ℝ × N'.Space) ∈ (X.outgoing ()).source := by
        rw [X.source_outgoing]
        exact lt_of_lt_of_le one_pos ht
      have h3 : t = 1 := le_antisymm ((one_mul t).symm.trans_le ((ho _ hp).1 (hty ▸ hx))) ht
      exact .inr (.inr ⟨y, by rw [← h3, hty, δ.apply_symm_apply]⟩)
    refine .inl (Filter.mem_of_superset ((((X.isClosed_incoming ()).union
      (X.isClosed_outgoing ())).isOpen_compl.preimage δ.symm.continuous).mem_nhds
        (not_or.2 ⟨hxi, hxo⟩)) ?_)
    exact preimage_mono (compl_subset_compl.2 (union_subset_union
      (image_mono fun p (hp : p.1 < -1) => hp.le) (image_mono fun p (hp : 1 < p.1) => hp.le)))
  obtain ⟨_, _, hval, hbij, hbd, hlift⟩ := exists_manifold_cut (K := K) fun x hx => by
    obtain h | ⟨y, rfl⟩ | ⟨y, rfl⟩ := hK x hx
    · exact .inl h
    · exact .inr ⟨BoundarylessManifold.isInteriorPoint, (h1 y).1⟩
    · exact .inr ⟨BoundarylessManifold.isInteriorPoint, (h2 y).1⟩
  -- the cobordism and its orientation
  let f : K → X.Space := fun w => δ.symm w.1
  have hf : ContMDiff (𝓡∂ 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ f := δ.symm.contMDiff.comp hval
  have hfb (w : K) : Bijective (mfderiv (𝓡∂ 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) f w) := by
    have h3 := mfderiv_comp (I' := 𝓡∂ 4) w (δ.symm.contMDiff.mdifferentiableAt hn)
      (hval.mdifferentiableAt hn)
    exact h3 ▸ ((δ.symm.isLocalDiffeomorph w.1).bijective_mfderiv hn).comp (hbij w)
  have hc : IsCompact K₀ := (congrArg (fun S => IsCompact Sᶜ) (congrArg₂ (· ∪ ·) (iSup_unique _)
    (iSup_unique _))).mp (X.isCompact 1 zero_le_one)
  have : CompactSpace K := isCompact_iff_compactSpace.1
    (δ.symm.toHomeomorph.isCompact_preimage.2 hc)
  obtain ⟨oX, hoX⟩ := X.frame.exists_orientation (by simp)
  let oW := oX.comap f (hf.of_le (by simp)) hfb
  have hoW : oW.Preserves oX f := Orientation.preserves_comap _ _ _ _
  have hyi (y : N.Space) : ((-1, y) : ℝ × N.Space) ∈ (X.incoming ()).source := by
    rw [X.source_incoming]
    exact neg_one_lt_zero (R := ℝ)
  have hyo (y : N'.Space) : ((1, y) : ℝ × N'.Space) ∈ (X.outgoing ()).source := by
    rw [X.source_outgoing]
    exact one_pos (α := ℝ)
  have hji (y : N.Space) : δ (X.incoming () (-1, y)) ∈ K := by
    show δ.symm (δ _) ∈ K₀
    rw [δ.symm_apply_apply]
    exact (hi _ (hyi y)).2 (by norm_num)
  have hjo (y : N'.Space) : δ (X.outgoing () (1, y)) ∈ K := by
    show δ.symm (δ _) ∈ K₀
    rw [δ.symm_apply_apply]
    exact (ho _ (hyo y)).2 (by norm_num)
  let ji : N.Space → K := fun y => ⟨_, hji y⟩
  let jo : N'.Space → K := fun y => ⟨_, hjo y⟩
  have hji' : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ ji := fun y => hlift (δ.contMDiff.comp
    ((X.agreesAlong_incoming ()).isPositive.1.comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id) hyi) y)
  have hjo' : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ jo := fun y => hlift (δ.contMDiff.comp
    ((X.agreesAlong_outgoing ()).isPositive.1.comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id) hyo) y)
  have hFi := (isOrientedFace_end (by norm_num) hsi (X.agreesAlong_incoming ()).isPositive.1
    (X.agreesAlong_incoming ()).isPositive.2 (fun p hp => (X.agreesAlong_incoming
      ()).isPositive.preservesAt N.isOriented.cylinder hoX hp) hf hoW hji' (fun y =>
        (hbd _).2 (.inr (h1 y).2)) (fun y => δ.symm_apply_apply _) (fun w hw =>
          (hi _ ((X.incoming ()).map_target hw)).1
            (by rw [(X.incoming ()).right_inv hw]; exact w.2))).2 (by norm_num)
  have hFo := (isOrientedFace_end (by norm_num) hso (X.agreesAlong_outgoing ()).isPositive.1
    (X.agreesAlong_outgoing ()).isPositive.2 (fun p hp => (X.agreesAlong_outgoing
      ()).isPositive.preservesAt N'.isOriented.cylinder hoX hp) hf hoW hjo' (fun y =>
        (hbd _).2 (.inr (h2 y).2)) (fun y => δ.symm_apply_apply _) (fun w hw =>
          (ho _ ((X.outgoing ()).map_target hw)).1
            (by rw [(X.outgoing ()).right_inv hw]; exact w.2))).1 (by norm_num)
  refine ⟨K, inferInstance, inferInstance, inferInstance, _, ‹_›, oW, Sum.elim ji jo, f, ?_⟩
  refine ⟨⟨hji'.sumElim hjo', OrientedFace.isBoundary_sum hFi hFo (fun y y' h => ?_)
    (fun y y' h => ?_) (disjoint_left.2 ?_) (Subset.antisymm ?_ fun w hw => ?_)⟩, hf,
    δ.symm.injective.comp Subtype.val_injective, ⟨oX, hoX, hoW⟩, fun y => δ.symm_apply_apply _,
    fun y => δ.symm_apply_apply _, ?_⟩
  · exact congrArg Prod.snd ((X.incoming ()).injOn (hyi y) (hyi y')
      (δ.injective (congrArg Subtype.val h)))
  · exact congrArg Prod.snd ((X.outgoing ()).injOn (hyo y) (hyo y')
      (δ.injective (congrArg Subtype.val h)))
  · rintro _ ⟨y, rfl⟩ ⟨y', h⟩
    have h3 : X.outgoing () (1, y') = X.incoming () (-1, y) :=
      δ.injective (congrArg Subtype.val h)
    exact disjoint_left.1 hd ((X.incoming ()).map_source (hyi y))
      (h3 ▸ (X.outgoing ()).map_source (hyo y'))
  · rintro _ (⟨y, rfl⟩ | ⟨y, rfl⟩)
    · exact (hbd _).2 (.inr (h1 y).2)
    · exact (hbd _).2 (.inr (h2 y).2)
  · obtain h | h := (hbd w).1 hw
    · exact absurd BoundarylessManifold.isInteriorPoint
        (((𝓡∂ 4).isBoundaryPoint_iff_not_isInteriorPoint _).1 h)
    · obtain h' | ⟨y, hy⟩ | ⟨y, hy⟩ := hK w w.2
      · exact absurd h' h
      · exact .inl ⟨y, Subtype.ext hy.symm⟩
      · exact .inr ⟨y, Subtype.ext hy.symm⟩
  · exact ((range_comp δ.symm Subtype.val).trans (congrArg _ Subtype.range_val)).trans
      (image_preimage_eq _ δ.symm.surjective)

end FurtherProofs.InstantonKnot
