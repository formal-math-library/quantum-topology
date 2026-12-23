/-
Generic chords of a piece of a surface.
-/
import Canon.Lemmas.GordonLitherland.Loops.Pieces
import Canon.Lemmas.GordonLitherland.Setup
import Canon.Lemmas.Knot.GordonLitherland.TangentCone
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Generic chords

A chord of a piece of `F` crosses the circles `c` transversally, outside a given finite set, when
one of its ends avoids a null set of the plane depending on the other end.  At such a crossing
the velocity of the chord is not tangent to the second surface, so there are finitely many.

## Main results

* `Knot.GordonLitherland.SurfacePiece.exists_null_forall_isTransverseChord`
* `Knot.GordonLitherland.IsCrossedPair.fderiv_crossing_ne_zero`,
  `Knot.GordonLitherland.IsCrossedPair.notMem_tangentConeAt_of_crossing`
* `Knot.GordonLitherland.IsCrossedPair.finite_chord_crossings`
-/

open Set Topology Filter MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace Knot.GordonLitherland

/-- The critical values of a differentiable map of the plane to itself form a null set. -/
theorem volume_image_eq_zero {G : ℝ × ℝ → ℝ × ℝ} {A : Set (ℝ × ℝ)}
    (hG : ∀ z ∈ A, DifferentiableAt ℝ G z) (h : ∀ z ∈ A, (fderiv ℝ G z).det = 0) :
    volume (G '' A) = 0 :=
  addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (fun z hz => (hG z hz).hasFDerivAt.hasFDerivWithinAt) h

/-- A linear map of the plane that kills a nonzero vector has determinant zero. -/
theorem det_eq_zero_of_apply_eq_zero {D : ℝ × ℝ →L[ℝ] ℝ × ℝ} {v : ℝ × ℝ} (hv : v ≠ 0)
    (h : D v = 0) : D.det = 0 := by
  by_contra hd
  exact hv ((D.toContinuousLinearEquivOfDetNeZero hd).injective
    (by simpa [ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply] using h))

/-- A line of the plane is null. -/
theorem volume_line_eq_zero (a v : ℝ × ℝ) : volume (range fun r : ℝ => a + r • v) = 0 := by
  have e : (range fun r : ℝ => a + r • v) = (fun z : ℝ × ℝ => a + z.2 • v) '' univ := by
    ext b; simp
  rw [e]
  refine volume_image_eq_zero (fun z _ => by fun_prop) fun z _ =>
    det_eq_zero_of_apply_eq_zero (v := (1, 0)) (by simp) ?_
  have : HasFDerivAt (fun z : ℝ × ℝ => a + z.2 • v)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v) z :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.smul_const v).const_add a
  rw [this.fderiv]
  simp

/-- A smooth curve in the plane is null. -/
theorem volume_curve_eq_zero {γ : ℝ → ℝ × ℝ} {A : Set ℝ} (hγ : ∀ s ∈ A, DifferentiableAt ℝ γ s) :
    volume (γ '' A) = 0 := by
  have e : γ '' A = (fun z : ℝ × ℝ => γ z.1) '' {z | z.1 ∈ A} := by
    ext b
    exact ⟨fun ⟨s, hs, e⟩ => ⟨(s, 0), hs, e⟩, fun ⟨z, hz, e⟩ => ⟨z.1, hz, e⟩⟩
  rw [e]
  refine volume_image_eq_zero (fun z hz => (hγ _ hz).comp z differentiableAt_fst) fun z hz =>
    det_eq_zero_of_apply_eq_zero (v := (0, 1)) (by simp) ?_
  have hd : HasFDerivAt (fun z : ℝ × ℝ => γ z.1)
      ((fderiv ℝ γ z.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) z :=
    (hγ _ hz).hasFDerivAt.comp z hasFDerivAt_fst
  rw [hd.fderiv]
  simp

/-- A velocity of a curve whose chart coordinate is constant has that coordinate zero. -/
theorem fderiv_chart_velocity_eq_zero {ψ : OpenPartialHomeomorph E3 E3}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3) {δ : ℝ → E3} {u : ℝ} {v : E3}
    (hδ : HasDerivAt δ v u) (hq : δ u ∈ ψ.source) {k : Fin 3} {a : ℝ}
    (hconst : ∀ᶠ s in 𝓝 u, δ s ∈ ψ.source → ψ (δ s) k = a) : fderiv ℝ ψ (δ u) v k = 0 := by
  have hd : HasDerivAt (fun s => ψ (δ s) k) (fderiv ℝ ψ (δ u) v k) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt u
      ((differentiableAt_chart hψ hq).hasFDerivAt.comp_hasDerivAt u hδ)
  refine hd.unique ((hasDerivAt_const u a).congr_of_eventuallyEq ?_)
  filter_upwards [hconst, hδ.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hq)]
    with s hs hs' using hs hs'

variable {n m : ℕ} {L : Link (𝓡 3) E3 n} {c : Link (𝓡 3) E3 m} {F S : Set E3}

/-- The components of a link are smooth. -/
theorem link_contDiff (L : Link (𝓡 3) E3 n) (i : Fin n) : ContDiff ℝ ∞ (L i) :=
  contMDiff_iff_contDiff.1 (L.contMDiff i)

/-- The components of a link have non-zero velocity. -/
theorem link_deriv_ne_zero (L : Link (𝓡 3) E3 n) (i : Fin n) (t : ℝ) : deriv (L i) t ≠ 0 :=
  fun h => L.mfderiv_ne_zero i t (by
    rw [mfderiv_eq_fderiv]
    refine ContinuousLinearMap.ext_ring ?_
    change fderiv ℝ (L i) t 1 = 0
    rw [fderiv_apply_one_eq_deriv, h])

/-- The carrier of a link is compact. -/
theorem link_isCompact_carrier (L : Link (𝓡 3) E3 n) : IsCompact L.carrier :=
  isCompact_iUnion fun i => (L.periodic i).compact_of_continuous Real.two_pi_pos.ne'
    (link_contDiff L i).continuous

/-- A curve of `F` through a crossing point, not tangent to the circle, crosses `S`. -/
theorem IsCrossedPair.fderiv_crossing_ne_zero (h : IsCrossedPair L c F S)
    {ψ : OpenPartialHomeomorph E3 E3} (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3)
    (hF : ψ '' (ψ.source ∩ F) = ψ.target ∩ {y : E3 | y 0 = 0})
    (hS : ψ '' (ψ.source ∩ S) = ψ.target ∩ {y : E3 | y 1 = 0}) {δ : ℝ → E3} {u : ℝ} {v : E3}
    (hδ : HasDerivAt δ v u) (hδF : ∀ᶠ s in 𝓝 u, δ s ∈ F) (hq : δ u ∈ ψ.source)
    (hqc : δ u ∈ c.carrier)
    (hv : ∀ j t, c j t = δ u → ∀ κ : ℝ, v ≠ κ • deriv (c j) t) :
    fderiv ℝ ψ (δ u) v 1 ≠ 0 := by
  intro h1
  obtain ⟨j, t, ht⟩ : ∃ j t, c j t = δ u := by
    simpa [Link.carrier] using hqc
  have hcarr : ∀ s, c j s ∈ F ∩ S := fun s => by
    rw [h.inter_eq]
    exact Or.inr (mem_iUnion.2 ⟨j, mem_range_self s⟩)
  have h0 : fderiv ℝ ψ (δ u) v 0 = 0 := fderiv_chart_velocity_eq_zero hψ hδ hq
    (hδF.mono fun s hs hs' => (hF.subset (mem_image_of_mem ψ ⟨hs', hs⟩)).2)
  have hc := ((link_contDiff c j).differentiable (by simp) t).hasDerivAt
  have hc0 := fderiv_chart_velocity_eq_zero (k := 0) (a := 0) hψ hc (by rwa [ht])
    (Eventually.of_forall fun s hs => (hF.subset (mem_image_of_mem ψ ⟨hs, (hcarr s).1⟩)).2)
  have hc1 := fderiv_chart_velocity_eq_zero (k := 1) (a := 0) hψ hc (by rwa [ht])
    (Eventually.of_forall fun s hs => (hS.subset (mem_image_of_mem ψ ⟨hs, (hcarr s).2⟩)).2)
  rw [ht] at hc0 hc1
  set A := fderiv ℝ ψ (δ u)
  have hinj : Function.Injective A := fun x y e => by
    rw [← fderiv_chart_symm_comp hψ hq x, ← fderiv_chart_symm_comp hψ hq y]
    exact congrArg _ e
  have hc2 : A (deriv (c j) t) 2 ≠ 0 := fun h2 => link_deriv_ne_zero c j t (hinj (by
    ext i; fin_cases i <;> simp [hc0, hc1, h2]))
  refine hv j t ht (A v 2 / A (deriv (c j) t) 2) (hinj ?_)
  ext i
  fin_cases i <;> simp [h0, h1, hc0, hc1, hc2]

/-- A curve of `F` through a crossing point, not tangent to the circle, leaves the tangent plane
of `S`. -/
theorem IsCrossedPair.notMem_tangentConeAt_of_crossing (h : IsCrossedPair L c F S) {δ : ℝ → E3}
    {u : ℝ} {v : E3} (hδ : HasDerivAt δ v u) (hδF : ∀ᶠ s in 𝓝 u, δ s ∈ F)
    (hqc : δ u ∈ c.carrier) (hv : ∀ j t, c j t = δ u → ∀ κ : ℝ, v ≠ κ • deriv (c j) t) :
    v ∉ tangentConeAt ℝ S (δ u) := by
  intro hcone
  obtain ⟨ψ, hψ, hq, hF, hS⟩ := h.exists_chart_crossing _ hqc
  have hqS : δ u ∈ S := ((h.inter_eq.symm.subset (Or.inr hqc)) : δ u ∈ F ∩ S).2
  refine h.fderiv_crossing_ne_zero hψ hF hS hδ hδF hq hqc hv
    (fderiv_chart_apply_eq_zero_of_mem_tangentConeAt hψ hq (fun q hq' => ?_) hcone)
  rw [(hS.subset (mem_image_of_mem ψ hq')).2, (hS.subset (mem_image_of_mem ψ ⟨hq, hqS⟩)).2]

namespace SurfacePiece

variable (P : SurfacePiece F L.carrier) (c : Link (𝓡 3) E3 m)

/-- The chord from `a` to `b` meets the circles transversally in the surface and outside `Q`. -/
def IsTransverseChord (a b : ℝ × ℝ) (Q : Set E3) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, P.param (a + s • (b - a)) ∈ c.carrier →
    P.param (a + s • (b - a)) ∉ Q ∧
      ∀ j t, c j t = P.param (a + s • (b - a)) → ∀ κ : ℝ,
        fderiv ℝ P.param (a + s • (b - a)) (b - a) ≠ κ • deriv (c j) t

variable {P c} {a b : ℝ × ℝ} {Q : Set E3}

/-- Reversing a chord keeps it transverse. -/
theorem IsTransverseChord.symm (h : P.IsTransverseChord c a b Q) :
    P.IsTransverseChord c b a Q := by
  intro s hs hc
  have e : b + s • (a - b) = a + (1 - s) • (b - a) := by module
  rw [e] at hc ⊢
  obtain ⟨h1, h2⟩ := h (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ hc
  refine ⟨h1, fun j t ht κ e' => h2 j t ht (-κ) ?_⟩
  rw [neg_smul, ← e', ← map_neg, neg_sub]

/-- A chord of a piece stays in the piece. -/
theorem chord_mem (ha : a ∈ P.K) (hb : b ∈ P.K) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    a + s • (b - a) ∈ P.K :=
  P.convex.add_smul_sub_mem ha hb hs

/-- A chord between interior points stays in the interior. -/
theorem chord_mem_interior (ha : a ∈ interior P.K) (hb : b ∈ interior P.K) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : a + s • (b - a) ∈ interior P.K :=
  P.convex.interior.add_smul_sub_mem ha hb hs

/-- A smooth curve of the surface in coordinates. -/
theorem hasDerivAt_param {l : ℝ → ℝ × ℝ} {s : ℝ} {v : ℝ × ℝ} (hl : HasDerivAt l v s)
    (hls : l s ∈ P.K) :
    HasDerivAt (fun r => P.param (l r)) (fderiv ℝ P.param (l s) v) s :=
  ((P.contDiffAt_param _ hls).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hl

/-- **Generic chords.**  From a point of the interior off the circles all chords to points outside
some null set are transverse. -/
theorem exists_null_forall_isTransverseChord (ha : a ∈ interior P.K)
    (hac : P.param a ∉ c.carrier) (hQ : Q.Finite) :
    ∃ N : Set (ℝ × ℝ), volume N = 0 ∧ ∀ b ∈ interior P.K, b ∉ N →
      P.param b ∉ c.carrier ∧ b ≠ a ∧ P.IsTransverseChord c a b Q := by
  let γ : Fin m → ℝ → ℝ × ℝ := fun j s => P.coord (c j s)
  let A : Fin m → Set ℝ := fun j => {s | c j s ∈ P.V}
  have hγ : ∀ j, ∀ s ∈ A j, DifferentiableAt ℝ (γ j) s := fun j s hs =>
    DifferentiableAt.comp s ((P.contDiffAt_coord _ hs).differentiableAt (by simp))
      ((link_contDiff c j).differentiable (by simp) s)
  let G : Fin m → ℝ × ℝ → ℝ × ℝ := fun j z => a + z.2 • (γ j z.1 - a)
  let crit : Fin m → Set (ℝ × ℝ) := fun j => {z | z.1 ∈ A j ∧ (fderiv ℝ (G j) z).det = 0}
  refine ⟨(⋃ j, G j '' crit j) ∪ (⋃ j, γ j '' A j) ∪
      (⋃ q ∈ Q, range fun r : ℝ => a + r • (P.coord q - a)) ∪ {a}, ?_, ?_⟩
  · refine measure_union_null (measure_union_null (measure_union_null
      (measure_iUnion_null fun j => volume_image_eq_zero (fun z hz => ?_) fun z hz => hz.2)
      (measure_iUnion_null fun j => volume_curve_eq_zero (hγ j)))
      ((measure_biUnion_null_iff hQ.countable).2 fun q _ => volume_line_eq_zero _ _)) ?_
    · have h1 : DifferentiableAt ℝ (fun z : ℝ × ℝ => γ j z.1) z :=
        (hγ j _ hz.1).comp z differentiableAt_fst
      exact (differentiableAt_snd.smul (h1.sub_const a)).const_add a
    · exact measure_mono_null (by simp) (volume_line_eq_zero a 0)
  intro b hb hbN
  simp only [mem_union, mem_iUnion, mem_singleton_iff, not_or, not_exists] at hbN
  obtain ⟨⟨⟨hcrit, hcurve⟩, hline⟩, hba⟩ := hbN
  have hbK := interior_subset hb
  have haK := interior_subset ha
  refine ⟨fun hc => ?_, hba, fun s hs hc => ?_⟩
  · obtain ⟨j, t, ht⟩ : ∃ j t, c j t = P.param b := by simpa [Link.carrier] using hc
    exact hcurve j ⟨t, show c j t ∈ P.V by rw [ht]; exact (P.param_mem b hbK).1,
      show P.coord (c j t) = b by rw [ht, P.coord_param b hbK]⟩
  have hyK : a + s • (b - a) ∈ P.K := chord_mem haK hbK hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hac (by simpa using hc)
  refine ⟨fun hqQ => hline _ hqQ ⟨s⁻¹, ?_⟩, fun j t ht κ hκ => ?_⟩
  · change a + s⁻¹ • (P.coord (P.param (a + s • (b - a))) - a) = b
    rw [P.coord_param _ hyK, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs0, one_smul,
      add_sub_cancel]
  have hy := hyK
  set y := a + s • (b - a) with hy_def
  have htA : t ∈ A j := show c j t ∈ P.V by rw [ht]; exact (P.param_mem y hy).1
  have hγt : γ j t = y := show P.coord (c j t) = y by rw [ht, P.coord_param y hy]
  -- the coordinates undo the parametrisation
  have hinv : fderiv ℝ P.coord (c j t) (fderiv ℝ P.param y (b - a)) = b - a := by
    have hyi : y ∈ interior P.K := chord_mem_interior ha hb hs
    have he : (fun x => P.coord (P.param x)) =ᶠ[𝓝 y] id := by
      filter_upwards [mem_interior_iff_mem_nhds.1 hyi] with x hx using P.coord_param x hx
    have hd := ((P.contDiffAt_coord _ (P.param_mem y hy).1).differentiableAt
      (by simp)).hasFDerivAt.comp y
        ((P.contDiffAt_param y hy).differentiableAt (by simp)).hasFDerivAt
    have := (hd.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id y)
    rw [ht]
    exact DFunLike.congr_fun this (b - a)
  have hd : deriv (γ j) t = fderiv ℝ P.coord (c j t) (deriv (c j) t) :=
    ((P.contDiffAt_coord _ htA).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((link_contDiff c j).differentiable (by simp) t).hasDerivAt |>.deriv
  rw [hκ, map_smul, ← hd] at hinv
  have hκ0 : κ ≠ 0 := fun e => hba (sub_eq_zero.1 (by simpa [e] using hinv.symm))
  refine hcrit j ⟨(t, s⁻¹), ⟨htA, ?_⟩, ?_⟩
  · have hG : HasFDerivAt (G j) ((s⁻¹ : ℝ) • ((ContinuousLinearMap.smulRight
        (1 : ℝ →L[ℝ] ℝ) (deriv (γ j) t)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (γ j t - a)) (t, s⁻¹) := by
      have h1 : HasFDerivAt (fun z : ℝ × ℝ => γ j z.1 - a) ((ContinuousLinearMap.smulRight
          (1 : ℝ →L[ℝ] ℝ) (deriv (γ j) t)).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (t, s⁻¹) :=
        (HasFDerivAt.comp (g := γ j) (f := fun z : ℝ × ℝ => z.1) (t, s⁻¹)
          (hγ j t htA).hasDerivAt.hasFDerivAt (hasFDerivAt_fst (𝕜 := ℝ))).sub_const a
      exact ((hasFDerivAt_snd (𝕜 := ℝ) (p := (t, s⁻¹))).smul h1).const_add a
    rw [hG.fderiv]
    refine det_eq_zero_of_apply_eq_zero (v := (s * κ, -s⁻¹))
      (fun e => inv_ne_zero hs0 (by simpa using congrArg Prod.snd e)) ?_
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, hγt, hy_def,
      add_sub_cancel_left]
    rw [smul_smul, smul_smul, ← hinv, smul_smul, ← add_smul]
    exact smul_eq_zero.2 (Or.inl (by field_simp; ring))
  · change a + s⁻¹ • (γ j t - a) = b
    rw [hγt, hy_def, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs0, one_smul, add_sub_cancel]

end SurfacePiece

/-- A transverse chord meets the circles at finitely many times. -/
theorem IsCrossedPair.finite_chord_crossings (h : IsCrossedPair L c F S)
    (P : SurfacePiece F L.carrier) {a b : ℝ × ℝ} (ha : a ∈ interior P.K) (hb : b ∈ interior P.K)
    {Q : Set E3} (hab : P.IsTransverseChord c a b Q) :
    {s ∈ Icc (0 : ℝ) 1 | P.param (a + s • (b - a)) ∈ c.carrier}.Finite := by
  set l : ℝ → ℝ × ℝ := fun r => a + r • (b - a) with hl_def
  have hcont : ContinuousOn (fun r => P.param (l r)) (Icc 0 1) :=
    P.continuousOn_param.comp (by fun_prop) fun r hr =>
      SurfacePiece.chord_mem (interior_subset ha) (interior_subset hb) hr
  have hcl : IsClosed (Icc (0 : ℝ) 1 ∩ (fun r => P.param (l r)) ⁻¹' c.carrier) :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc (link_isCompact_carrier c).isClosed
  refine (isCompact_Icc.of_isClosed_subset hcl inter_subset_left).finite
    (isDiscrete_iff_nhdsNE.2 fun s hs => ?_)
  obtain ⟨hs, hsc⟩ := hs
  rw [← disjoint_iff, disjoint_principal_right]
  obtain ⟨ψ, hψ, hq, hF, hS⟩ := h.exists_chart_crossing _ hsc
  have hint := SurfacePiece.chord_mem_interior ha hb hs
  have hld : HasDerivAt l (b - a) s := by
    have := ((hasDerivAt_id s).smul_const (b - a)).const_add a
    rwa [one_smul] at this
  have hδ := SurfacePiece.hasDerivAt_param (P := P) hld (interior_subset hint)
  have hδF : ∀ᶠ r in 𝓝 s, P.param (l r) ∈ F := by
    filter_upwards [hld.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.1 hint)] with r hr
    exact (P.param_mem _ hr).2
  have hne := h.fderiv_crossing_ne_zero hψ hF hS hδ hδF hq hsc (hab s hs hsc).2
  have hd : HasDerivAt (fun r => ψ (P.param (l r)) 1)
      (fderiv ℝ ψ (P.param (l s)) (fderiv ℝ P.param (l s) (b - a)) 1) s :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt s
      ((differentiableAt_chart hψ hq).hasFDerivAt.comp_hasDerivAt s hδ)
  filter_upwards [hd.eventually_ne (c := 0) hne,
    nhdsWithin_le_nhds (hδ.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hq))]
    with r hr hr' hmem
  have hrS : P.param (l r) ∈ S := (h.inter_eq.symm.subset (Or.inr hmem.2) : _ ∈ F ∩ S).2
  exact hr (hS.subset (mem_image_of_mem ψ ⟨hr', hrS⟩)).2

end Knot.GordonLitherland
