/-
Parallel frames of the adjoint bundle given by primitives with values in the group.
-/
import Canon.Lemmas.Gauge.MilnorTorsion.Transport
import Canon.Lemmas.Gauge.Stabilizer
import Canon.Lemmas.Gauge.TorsionExistence.StarFrames

/-!
# The frames of primitives

Let `h` be a primitive of a flat connection of a compact group `G` of unitary matrices, with values
in `G`, and `v` an orthonormal basis of the Lie algebra.  The functions `h⁻¹ v_j h` are a parallel
frame of the adjoint bundle.  So potentials of the transport on the open stars of a triangulation
give a system of frames, whose transition matrices are the adjoint matrices of the factors by which
the potentials differ.

## Main results

* `Gauge.IsUnitPrimitiveOn.isParallelFrameOn`: the frame of a primitive.
* `Gauge.IsUnitTransport.isUnitPrimitiveOn_of_isPotentialOn`: potentials are primitives.
* `Gauge.isFrameSystem_of_isUnitPrimitiveOn`: the system of frames of potentials.
-/

open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator
open Set Gauge.IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

universe u

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] {G : Submonoid 𝔸}
  {A : Connection I M G} {U : Set M} {h : M → 𝔸ˣ}

/-- The conjugates `h⁻¹ X h` of a constant by a primitive are smooth and parallel. -/
theorem IsUnitPrimitiveOn.conj_spec (hh : IsUnitPrimitiveOn A U h) (X : 𝔸) {x : M} (hx : x ∈ U) :
    ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ (fun y => (h y)⁻¹.1 * X * (h y).1) x ∧
      ∀ w : TangentSpace I x, NormedSpace.fromTangentSpace ((h x)⁻¹.1 * X * (h x).1)
        (mfderiv I 𝓘(ℝ, 𝔸) (fun y => (h y)⁻¹.1 * X * (h y).1) x w) =
          (h x)⁻¹.1 * X * (h x).1 * A x ![w] - A x ![w] * ((h x)⁻¹.1 * X * (h x).1) := by
  have hm : ContDiff ℝ ∞ fun p : 𝔸 × 𝔸 => p.1 * X * p.2 :=
    (contDiff_fst.mul contDiff_const).mul contDiff_snd
  refine ⟨hm.comp_contMDiffAt ((hh.inv_spec hx).1.prodMk_space (hh.contMDiffAt x hx)), fun w => ?_⟩
  have hd := (((hh.inv_spec hx).1.mdifferentiableAt (by simp)).hasMFDerivAt.mul'
    (hasMFDerivAt_const (I := I) (I' := 𝓘(ℝ, 𝔸)) X x)).mul' (hh.hasMFDerivAt hx)
  refine (congrArg (fun L : TangentSpace I x →L[ℝ] 𝔸 => L w) hd.mfderiv).trans ?_
  change (h x)⁻¹.1 * X * NormedSpace.fromTangentSpace (h x).1
      (mfderiv I 𝓘(ℝ, 𝔸) (fun y => (h y).1) x w) +
    ((h x)⁻¹.1 * (0 : 𝔸) + NormedSpace.fromTangentSpace (h x)⁻¹.1
      (mfderiv I 𝓘(ℝ, 𝔸) (fun y => (h y)⁻¹.1) x w) * X) * (h x).1 = _
  rw [hh.deriv_eq x hx w, (hh.inv_spec hx).2 w]
  noncomm_ring

end General

variable {n r : ℕ} {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)}
  {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)}

/-- Conjugation by an element of the group keeps the Lie algebra. -/
theorem units_conj_mem_span (a : G.units) {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ Submodule.span ℝ (lieAlgebra G)) :
    a.1.1 * X * a.1⁻¹.1 ∈ Submodule.span ℝ (lieAlgebra G) :=
  units_conj_mem_span_lieAlgebra a.1 ((Submonoid.mem_units_iff _ _).1 a.2).1
    ((Submonoid.mem_units_iff _ _).1 a.2).2 hX

/-- An invariant inner product is invariant under conjugation by elements of the group. -/
theorem IsReidemeisterTorsion.IsInvariantInnerProduct.units_conj
    (hB : IsInvariantInnerProduct G B) (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ) (a : G.units)
    {X Y : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ Submodule.span ℝ (lieAlgebra G))
    (hY : Y ∈ Submodule.span ℝ (lieAlgebra G)) :
    B (a.1.1 * X * a.1⁻¹.1) (a.1.1 * Y * a.1⁻¹.1) = B X Y := by
  have ha := ((Submonoid.mem_units_iff _ _).1 a.2).1
  have hs : star a.1.1 = a.1⁻¹.1 :=
    (Units.inv_eq_of_mul_eq_one_right (Matrix.mem_unitaryGroup_iff.1 (hG ha))).symm
  rw [← hs]
  exact hB.2.2 _ ha X hX Y hY

/-- An orthonormal basis of the Lie algebra conjugated by an element of the group is orthonormal and
spans the Lie algebra. -/
theorem IsReidemeisterTorsion.IsInvariantInnerProduct.conj_basis
    (hB : IsInvariantInnerProduct G B) (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    {v : Module.Basis (Fin r) ℝ (Submodule.span ℝ (lieAlgebra G))}
    (hv : ∀ i j, B (v i) (v j) = if i = j then 1 else 0) (a : G.units) :
    (∀ i j, B (a.1.1 * v i * a.1⁻¹.1) (a.1.1 * v j * a.1⁻¹.1) = if i = j then 1 else 0) ∧
      ∀ Y ∈ Submodule.span ℝ (lieAlgebra G),
        ∑ i, B (a.1.1 * v i * a.1⁻¹.1) Y • (a.1.1 * v i * a.1⁻¹.1) = Y := by
  have h1 := fun i j => (hB.units_conj hG a (v i).2 (v j).2).trans (hv i j)
  refine ⟨h1, fun Y hY => ?_⟩
  set Z : Submodule.span ℝ (lieAlgebra G) := ⟨a.1⁻¹.1 * Y * a.1.1, by
    have h := units_conj_mem_span a⁻¹ hY
    rwa [Subgroup.coe_inv, inv_inv] at h⟩
  have hZ : ∑ i, v.repr Z i • (a.1.1 * v i * a.1⁻¹.1) = Y := by
    have h2 : ∑ i, v.repr Z i • (v i : Matrix (Fin n) (Fin n) ℂ) = a.1⁻¹.1 * Y * a.1.1 := by
      refine Eq.trans ?_ (congrArg Subtype.val (v.sum_repr Z))
      rw [Submodule.coe_sum]
      rfl
    have h3 := congrArg (fun W => a.1.1 * W * a.1⁻¹.1) h2
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc] at h3
    rw [h3, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc, Units.mul_inv, mul_one]
  conv_rhs => rw [← hZ]
  exact Finset.sum_congr rfl fun i _ => by rw [← hZ, bilin_sum_smul h1]

/-- **Orthonormal bases.**  The Lie algebra has an orthonormal basis for every invariant inner
product. -/
theorem IsReidemeisterTorsion.IsInvariantInnerProduct.exists_basis
    (hB : IsInvariantInnerProduct G B) :
    ∃ (r : ℕ) (v : Module.Basis (Fin r) ℝ (Submodule.span ℝ (lieAlgebra G))),
      ∀ i j, B (v i) (v j) = if i = j then 1 else 0 := by
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨w, hw⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (B := B.restrict (Submodule.span ℝ (lieAlgebra G))) ⟨fun X Y => hB.1 X X.2 Y Y.2⟩
  have hpos : ∀ i, 0 < B (w i) (w i) := fun i => hB.2.1 _ (w i).2 fun h =>
    w.ne_zero i (Subtype.ext h)
  refine ⟨_, w.unitsSMul fun i => (Units.mk0 _ (Real.sqrt_pos.2 (hpos i)).ne')⁻¹, fun i j => ?_⟩
  simp only [Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0,
    Submodule.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  split_ifs with h
  · subst h
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hpos i).le, inv_mul_cancel₀ (hpos i).ne']
  · have h0 : B (w i) (w j) = 0 := hw h
    rw [h0, mul_zero, mul_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {A : Connection I M G} {U : Set M} {h : M → G.units}

/-- **The frame of a primitive.**  A primitive `h` with values in the group gives from an
orthonormal basis `v` of the Lie algebra the parallel frame `h⁻¹ v_j h`. -/
theorem IsUnitPrimitiveOn.isParallelFrameOn (hh : IsUnitPrimitiveOn A U fun y => (h y).1)
    (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ) (hB : IsInvariantInnerProduct G B)
    {v : Module.Basis (Fin r) ℝ (Submodule.span ℝ (lieAlgebra G))}
    (hv : ∀ i j, B (v i) (v j) = if i = j then 1 else 0) :
    IsParallelFrameOn A B U fun j y => (h y).1⁻¹.1 * v j * (h y).1.1 := by
  have hc := fun y => hB.conj_basis hG hv (h y)⁻¹
  simp only [Subgroup.coe_inv, inv_inv] at hc
  refine ⟨fun j x hx => (hh.conj_spec (v j) hx).1, fun j x _ => ?_,
    fun j x hx w => (hh.conj_spec (v j) hx).2 w, fun x _ => (hc x).1, fun x _ => (hc x).2⟩
  have h1 := units_conj_mem_span (h x)⁻¹ (v j).2
  rwa [Subgroup.coe_inv, inv_inv] at h1

/-- A flat connection of a compact group has near every point an orthonormal parallel frame. -/
theorem hasLocalFrames_of_isFlat [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ) (hc : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ)))
    (hB : IsInvariantInnerProduct G B)
    {v : Module.Basis (Fin r) ℝ (Submodule.span ℝ (lieAlgebra G))}
    (hv : ∀ i j, B (v i) (v j) = if i = j then 1 else 0) (hA : A.IsFlat) : HasLocalFrames A B r :=
  fun x => by
    obtain ⟨U, h, hU, hxU, hh⟩ := exists_isUnitPrimitiveOn_units hG hc A hA x
    exact ⟨U, hU, hxU, _, hh.isParallelFrameOn hG hB hv⟩

variable {τ : PathTransport M G.units}

/-- A potential of the transport on an open set is a primitive of the connection. -/
theorem IsUnitTransport.isUnitPrimitiveOn_of_isPotentialOn [FiniteDimensional ℝ E]
    [BoundarylessManifold I M] [LocallyPathConnectedSpace M]
    (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (hc : IsCompact (G : Set (Matrix (Fin n) (Fin n) ℂ))) (hA : A.IsFlat)
    (hτ : IsUnitTransport A (τ.map G.units.subtype)) (hU : IsOpen U) (hh : τ.IsPotentialOn U h) :
    IsUnitPrimitiveOn A U fun y => (h y).1 := by
  have key : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧ IsUnitPrimitiveOn A W fun y => (h y).1 := by
    intro x hx
    obtain ⟨V, f, hV, hxV, hf⟩ := exists_isUnitPrimitiveOn_units hG hc A hA x
    set W := pathComponentIn (U ∩ V) x
    have hW : IsOpen W := (hU.inter hV).pathComponentIn x
    have hfp : τ.IsPotentialOn V f := fun a b γ hγ => Subtype.ext (hτ hV hf γ hγ)
    obtain ⟨c, hc⟩ := (hfp.mono (pathComponentIn_subset.trans inter_subset_right)
      : τ.IsPotentialOn W f).exists_const_mul (hh.mono (pathComponentIn_subset.trans
        inter_subset_left)) (isPathConnected_pathComponentIn ⟨hx, hxV⟩)
    have h1 := (hf.mono (pathComponentIn_subset.trans inter_subset_right :
      W ⊆ V)).const_mul (c : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    have hev : ∀ y ∈ W, (fun z => (h z).1.1) =ᶠ[𝓝 y] fun z => (c.1 * (f z).1).1 := fun y hy => by
      filter_upwards [hW.mem_nhds hy] with z hz
      rw [hc z hz]
      rfl
    refine ⟨W, hW, mem_pathComponentIn_self ⟨hx, hxV⟩,
      fun y hy => (h1.contMDiffAt y hy).congr_of_eventuallyEq (hev y hy), fun y hy w => ?_⟩
    have h2 := h1.deriv_eq y hy w
    rw [(hev y hy).mfderiv_eq, (hev y hy).eq_of_nhds]
    exact h2
  choose W hWo hxW hW using key
  exact ⟨fun x hx => (hW x hx).contMDiffAt x (hxW x hx),
    fun x hx => (hW x hx).deriv_eq x (hxW x hx)⟩

/-- **The frames of primitives on the open stars.**  Let `h s` be primitives with values in the
group on the open stars of the faces `s` of a triangulation, and `h s' = k s s' * h s` on the open
star of a face `s'` containing `s`.  The functions `(h s)⁻¹ v_j (h s)` are a system of frames, with
the adjoint matrices of the `k s s'` as transition matrices. -/
theorem isFrameSystem_of_isUnitPrimitiveOn [I.Boundaryless] (hG : G ≤ Matrix.unitaryGroup (Fin n) ℂ)
    (hB : IsInvariantInnerProduct G B)
    {v : Module.Basis (Fin r) ℝ (Submodule.span ℝ (lieAlgebra G))}
    (hv : ∀ i j, B (v i) (v j) = if i = j then 1 else 0) (T : TriangulationB M)
    {h : Finset (Fin T.numVertices) → M → G.units}
    (hh : ∀ s ∈ faces T, IsUnitPrimitiveOn A (openStarB T s) fun y => (h s y).1)
    {k : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → G.units}
    (hk : ∀ s ∈ faces T, ∀ s' ∈ faces T, s ⊆ s' → ∀ x ∈ openStarB T s', h s' x = k s s' * h s x) :
    IsFrameSystem A B T
      (fun s j => (openStarB T s).indicator fun y => (h s y).1⁻¹.1 * v j * (h s y).1.1)
      (fun s s' => Matrix.of fun i j => B (v i) ((k s s').1.1 * v j * (k s s').1⁻¹.1)) := by
  have hF := fun s hs => (hh s hs).isParallelFrameOn hG hB hv
  refine ⟨fun s hs => ?_, fun s hs s' hs' hss x hx j => ?_⟩
  · have horth : ∀ x ∈ openStarB T s, ∀ i j,
        B ((openStarB T s).indicator (fun y => (h s y).1⁻¹.1 * v i * (h s y).1.1) x)
          ((openStarB T s).indicator (fun y => (h s y).1⁻¹.1 * v j * (h s y).1.1) x) =
        if i = j then 1 else 0 := fun x hx i j => by
      rw [indicator_of_mem hx, indicator_of_mem hx]
      exact (hF s hs).orthonormal x hx i j
    refine ⟨?_, le_antisymm ?_ fun f hf => ?_, horth⟩
    · obtain ⟨x, hx⟩ := openStar_nonempty T hs
      refine Fintype.linearIndependent_iff.2 fun a ha i => ?_
      have h2 := bilin_sum_smul (horth x hx) a i
      have h3 := congrFun ha x
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at h3
      rw [h3, map_zero] at h2
      exact h2.symm
    · rw [Submodule.span_le, range_subset_iff]
      exact fun i => (hF s hs).indicator_mem_parallelSections (isOpen_openStar T s) Subset.rfl i
    · obtain ⟨c, rfl⟩ := (hF s hs).exists_eq_sum_smul (isOpen_openStar T s)
        (isPreconnected_openStar T hs) Subset.rfl hf
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · simp only [indicator_of_mem hx, indicator_of_mem (openStar_anti T hss hx), Matrix.of_apply]
    have hkx := hk s hs s' hs' hss x hx
    have h1 := (hF s' hs').sum_smul_eq x hx _ ((hF s hs).mem_span j x (openStar_anti T hss hx))
    refine h1.symm.trans (Finset.sum_congr rfl fun i _ => congrArg (· • _) ?_)
    have h2 := hB.units_conj hG (h s' x) ((hF s' hs').mem_span i x hx)
      ((hF s hs).mem_span j x (openStar_anti T hss hx))
    rw [← h2]
    have e1 : (h s' x).1.1 * ((h s' x).1⁻¹.1 * v i * (h s' x).1.1) * (h s' x).1⁻¹.1 = v i := by
      simp [mul_assoc]
    have e2 : (h s' x).1.1 * ((h s x).1⁻¹.1 * v j * (h s x).1.1) * (h s' x).1⁻¹.1 =
        (k s s').1.1 * v j * (k s s').1⁻¹.1 := by
      rw [hkx]
      simp [mul_assoc]
    rw [e1, e2]

end Gauge
