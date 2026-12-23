/-
Maps of the plane onto a torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.DiscGauge

/-!
# The plane over a torus

A torus is given by a map of the plane which is a local diffeomorphism and identifies two points if
they differ by integers.  After an exchange of the two coordinates of the plane such a map keeps the
orientation.

## Main definitions

* `FurtherProofs.Orbifold.TorusRing.planeFrame`: the coordinate fields of the plane.
* `FurtherProofs.Orbifold.TorusRing.IsTorusMap φ`: the maps of the plane onto tori.
* `FurtherProofs.Orbifold.TorusRing.KeepsOrientation T φ`: maps which keep the orientation.

## Main result

* `FurtherProofs.Orbifold.TorusRing.keepsOrientation_or`: each map of the plane onto a
  torus keeps the orientation, or does so after an exchange of the coordinates.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Module Function

noncomputable section

namespace FurtherProofs.Orbifold.TorusRing

/-- The frame of the coordinate fields of the plane. -/
def planeFrame : InstantonKnot.MetricFrame 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) 2 :=
  .ofFrame (e := fun i _ => Basis.finTwoProd ℝ i)
    ⟨fun _ => (Basis.finTwoProd ℝ).linearIndependent, fun _ => (Basis.finTwoProd ℝ).span_eq.ge,
      fun _ => contMDiffOn_vectorSpace_iff_contDiffOn.2 contDiffOn_const⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : InstantonKnot.MetricFrame I N 2} {φ : ℝ × ℝ → N}

variable (I) in
/-- The map `φ` of the plane onto a surface is a local diffeomorphism and identifies two points if
they differ by integers. -/
structure IsTorusMap (φ : ℝ × ℝ → N) : Prop where
  surjective : Surjective φ
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) I ∞ φ
  eq_iff {z w : ℝ × ℝ} : φ z = φ w ↔ ∃ m n : ℤ, w = z + ((m : ℝ), (n : ℝ))

omit [IsManifold I ∞ N] in
/-- The coordinates of the plane may be exchanged. -/
theorem IsTorusMap.comp_swap (h : IsTorusMap I φ) : IsTorusMap I fun z => φ z.swap where
  surjective := h.surjective.comp Prod.swap_surjective
  isLocalDiffeomorph z := IsLocalDiffeomorphAt.comp (g := φ)
    (hf := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toDiffeomorph.isLocalDiffeomorph z)
    (hg := h.isLocalDiffeomorph z.swap)
  eq_iff := h.eq_iff.trans
    ⟨fun ⟨m, n, h⟩ => ⟨n, m, Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)⟩,
      fun ⟨m, n, h⟩ => ⟨n, m, Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)⟩⟩

/-- The map `φ` is a local diffeomorphism which keeps the orientation. -/
def KeepsOrientation (T : InstantonKnot.MetricFrame I N 2) (φ : ℝ × ℝ → N) : Prop :=
  ∀ z, ∃ j : OpenPartialHomeomorph (ℝ × ℝ) N, z ∈ j.source ∧ (∀ w ∈ j.source, j w = φ w) ∧
    planeFrame.IsPositive T j

/-- The exchange of the coordinates reverses the orientation. -/
private theorem not_isPositive_swap {j : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)} {z : ℝ × ℝ}
    (hz : z ∈ j.source) (hj : j =ᶠ[𝓝 z] Prod.swap) : ¬planeFrame.IsPositive planeFrame j := by
  intro h
  obtain ⟨B, hB, hB'⟩ := h.exists_matrix z hz
  have h1 : j =ᶠ[𝓝 z] ContinuousLinearEquiv.prodComm ℝ ℝ ℝ := hj
  have h2 (i : Fin 2) : (Basis.finTwoProd ℝ i).swap = ∑ l, B i l • Basis.finTwoProd ℝ l := by
    rw [h1.mfderiv_eq, mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv] at hB'
    exact hB' i
  have h3 := h2 0
  have h4 := h2 1
  simp only [Fin.sum_univ_two, Basis.finTwoProd_zero, Basis.finTwoProd_one, Prod.swap_prod_mk,
    Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add,
    Prod.mk.injEq] at h3 h4
  rw [Matrix.det_fin_two, ← h3.1, ← h3.2, ← h4.1, ← h4.2] at hB
  norm_num at hB

/-- Near each point one of the two maps keeps the orientation. -/
private theorem exists_isPositive (hφ : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) I ∞ φ) (z : ℝ × ℝ) :
    ∃ j : OpenPartialHomeomorph (ℝ × ℝ) N, (z ∈ j.source ∧ (∀ w ∈ j.source, j w = φ w) ∧
      planeFrame.IsPositive T j) ∨ (z.swap ∈ j.source ∧ (∀ w ∈ j.source, j w = φ w.swap) ∧
        planeFrame.IsPositive T j) := by
  obtain ⟨Φ, hz, hΦ⟩ := hφ z
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 Φ.open_source z hz
  set j := Φ.toOpenPartialHomeomorph.restrOpen _ (Metric.isOpen_ball (x := z) (ε := ε))
  have hs : j.source = Metric.ball z ε := inter_eq_right.2 hb
  have hz' : z ∈ j.source := hs ▸ Metric.mem_ball_self hε
  have hj : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ j j.source := Φ.contMDiffOn_toFun.mono inter_subset_left
  have hj' : ContMDiffOn I 𝓘(ℝ, ℝ × ℝ) ∞ j.symm j.target :=
    Φ.contMDiffOn_invFun.mono inter_subset_left
  have hjφ (w) (hw : w ∈ j.source) : j w = φ w := (hΦ hw.1).symm
  have hc : IsPreconnected j.source := hs ▸ (convex_ball z ε).isPreconnected
  obtain ⟨B, hB, hB'⟩ := InstantonKnot.MetricFrame.exists_det_ne_zero (T := T) (T' := planeFrame)
    hj hj' hz'
  obtain hB | hB := hB.lt_or_gt
  · let e := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
    refine ⟨e.toHomeomorph.toOpenPartialHomeomorph.trans j, .inr ⟨⟨mem_univ _, hz'⟩,
      fun w hw => hjφ _ hw.2, InstantonKnot.MetricFrame.isPositive_of_isPreconnected
        (x := z.swap) (B := B.submatrix ![1, 0] id) (hj.comp e.contDiff.contMDiff.contMDiffOn
          fun w hw => hw.2) ?_ ?_ ⟨mem_univ _, hz'⟩ ?_ fun i => ?_⟩⟩
    · exact e.symm.contDiff.contMDiff.comp_contMDiffOn (hj'.mono inter_subset_left)
    · have h1 : (e.toHomeomorph.toOpenPartialHomeomorph.trans j).source = e '' j.source := by
        ext w
        exact ⟨fun hw => ⟨w.swap, hw.2, w.swap_swap⟩, fun ⟨v, hv, h⟩ => ⟨mem_univ _, h ▸ hv⟩⟩
      exact h1 ▸ hc.image e e.continuous.continuousOn
    · rw [Matrix.det_fin_two] at hB ⊢
      have h1 := neg_pos.2 hB
      simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, id]
      linarith
    · have h1 := mfderiv_comp z.swap (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := I) (f := e)
        (g := j) ((hj.contMDiffAt (j.open_source.mem_nhds hz')).mdifferentiableAt (by simp))
          e.differentiable.differentiableAt.mdifferentiableAt
      rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv] at h1
      refine (congrArg (fun L : ℝ × ℝ →L[ℝ] E => L (Basis.finTwoProd ℝ i)) h1).trans ?_
      have h2 : e (Basis.finTwoProd ℝ i) = Basis.finTwoProd ℝ (![1, 0] i : Fin 2) := by
        fin_cases i <;> simp [e]
      exact (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I j z) h2).trans (hB' _)
  · exact ⟨j, .inl ⟨hz', hjφ, InstantonKnot.MetricFrame.isPositive_of_isPreconnected hj hj' hc hz'
      hB hB'⟩⟩

/-- **Orientations.**  A map of the plane onto a torus keeps the orientation, or it does so after an
exchange of the coordinates. -/
theorem keepsOrientation_or (hφ : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) I ∞ φ) :
    KeepsOrientation T φ ∨ KeepsOrientation T fun z => φ z.swap := by
  let U : Set (ℝ × ℝ) := {z | ∃ j : OpenPartialHomeomorph (ℝ × ℝ) N, z ∈ j.source ∧
    (∀ w ∈ j.source, j w = φ w) ∧ planeFrame.IsPositive T j}
  let V : Set (ℝ × ℝ) := {z | ∃ j : OpenPartialHomeomorph (ℝ × ℝ) N, z ∈ j.source ∧
    (∀ w ∈ j.source, j w = φ w.swap) ∧ planeFrame.IsPositive T j}
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 fun z ⟨j, hz, h⟩ =>
    Filter.mem_of_superset (j.open_source.mem_nhds hz) fun w hw => ⟨j, hw, h⟩
  have hV : IsOpen V := isOpen_iff_mem_nhds.2 fun z ⟨j, hz, h⟩ =>
    Filter.mem_of_superset (j.open_source.mem_nhds hz) fun w hw => ⟨j, hw, h⟩
  have hUV : univ ⊆ U ∪ Prod.swap ⁻¹' V := fun z _ => by
    obtain ⟨j, h | h⟩ := exists_isPositive (T := T) hφ z
    exacts [.inl ⟨j, h⟩, .inr ⟨j, h⟩]
  have hd : Disjoint U (Prod.swap ⁻¹' V) := by
    refine disjoint_left.2 fun z ⟨j, hz, hj, hp⟩ ⟨i, hz', hi, hp'⟩ => ?_
    have h1 : i z.swap = j z := (hi _ hz').trans (hj z hz).symm
    refine not_isPositive_swap (j := i.trans j.symm) (z := z.swap)
      ⟨hz', (congrArg (· ∈ j.target) h1).mpr (j.map_source hz)⟩ ?_ (hp'.trans hp.symm)
    filter_upwards [i.open_source.mem_nhds hz',
      continuous_swap.continuousAt.eventually_mem (j.open_source.mem_nhds hz)] with w hw hw'
    exact (congrArg j.symm ((hi w hw).trans (hj _ hw').symm)).trans (j.left_inv hw')
  rcases isPreconnected_univ.subset_or_subset hU (hV.preimage continuous_swap) hd hUV with h | h
  · exact .inl fun z => h (mem_univ z)
  · exact .inr fun z => h (mem_univ z.swap)

end FurtherProofs.Orbifold.TorusRing
