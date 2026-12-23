/-
Cylinders over the orbifolds of two complex functions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrientedCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Basic

/-!
# Cylinders of Hopf maps

On the product of the line with an orbifold, the square roots of two complex functions which do not
depend on the time are those on the slice.  So cylinders over the orbifolds and bundles of Hopf maps
are of this kind as well.  The frame of the cylinder is positive if that of the slice is.

## Main results

* `FurtherProofs.Orbifold.IsHopfMap.cylinder`
* `FurtherProofs.Orbifold.IsHopfSpace.cylinder`
* `FurtherProofs.Orbifold.QuaternionBundle.IsHopfBy.cylinder`
* `FurtherProofs.Orbifold.MetricFrame.IsOver.cylinder`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Module

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- **Cylinders of Hopf maps.** -/
theorem IsHopfMap.cylinder {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ψ : M → ℂ × ℂ}
    (h : IsHopfMap I ψ) : IsHopfMap (𝓘(ℝ, ℝ).prod I) fun p : ℝ × M => ψ p.2 := by
  have key {f : M → ℂ} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) {p : ℝ × M}
      (hp : Surjective (mfderiv I 𝓘(ℝ, ℂ) f p.2)) :
      Surjective (mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) (fun p : ℝ × M => f p.2) p) := by
    have h1 := ((hf.mdifferentiable (by simp) p.2).hasMFDerivAt.comp p
      (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := I) p)).mfderiv
    exact (congrArg (fun L : ℝ × E →L[ℝ] ℂ => Surjective L) h1).mpr (hp.comp Prod.snd_surjective)
  exact ⟨h.contMDiff.comp contMDiff_snd, fun p => h.ne_zero p.2,
    fun hp => key (contDiff_fst.contMDiff.comp h.contMDiff) (h.surjective_fst hp),
    fun hp => key (contDiff_snd.contMDiff.comp h.contMDiff) (h.surjective_snd hp)⟩

section Deriv

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {N' : Type*} [TopologicalSpace N']
  [ChartedSpace H N'] {f : N → N'} {z : ℝ × N}

/-- The derivative of a map of cylinders. -/
private theorem mfderiv_map_id (hf : MDifferentiableAt I I f z.2) :
    mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) (Prod.map id f) z =
      (ContinuousLinearMap.id ℝ ℝ).prodMap (mfderiv I I f z.2) := by
  rw [mfderiv_prodMap mdifferentiableAt_id hf, mfderiv_id]
  rfl

/-- A map of cylinders together with a function on the slice is an immersion if the map of the
slices together with this function is one. -/
private theorem injective_mfderiv_cylinder {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r : N → V} (hf : MDifferentiableAt I I f z.2) (hr : MDifferentiableAt I 𝓘(ℝ, V) r z.2)
    (h : Injective (mfderiv I (I.prod 𝓘(ℝ, V)) (fun y => (f y, r y)) z.2)) :
    Injective (mfderiv (𝓘(ℝ, ℝ).prod I) ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, V))
      (fun p : ℝ × N => (Prod.map id f p, r p.2)) z) := by
  have h1 : HasMFDerivAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) (fun p : ℝ × N => r p.2) z
      ((mfderiv I 𝓘(ℝ, V) r z.2).comp (ContinuousLinearMap.snd ℝ ℝ E)) :=
    hr.hasMFDerivAt.comp z (hasMFDerivAt_snd z)
  rw [mfderiv_prodMk hf hr] at h
  rw [mfderiv_prodMk (mdifferentiableAt_id.prodMap' hf) h1.mdifferentiableAt, mfderiv_map_id hf,
    h1.mfderiv]
  rintro ⟨a, v⟩ ⟨b, w⟩ hvw
  have h2 : mfderiv I I f z.2 v = mfderiv I I f z.2 w := congrArg (fun q => q.1.2) hvw
  have h3 : mfderiv I 𝓘(ℝ, V) r z.2 v = mfderiv I 𝓘(ℝ, V) r z.2 w := congrArg (fun q => q.2) hvw
  exact Prod.ext (congrArg (fun q => q.1.1) hvw) (h (Prod.ext h2 h3))

/-- A continuous map is differentiable at a point where it takes a frame to a basis. -/
private theorem mdifferentiableAt_of_basis (hf : ContinuousAt f z.2) {ι : Type*} [Finite ι]
    {e : ι → E} (b : Basis ι ℝ E) (h : ∀ i, b i = mfderiv I I f z.2 (e i)) :
    MDifferentiableAt I I f z.2 := by
  by_contra h1
  have h2 (i : ι) : b i = 0 := (h i).trans (by rw [mfderiv_zero_of_not_mdifferentiableAt h1]; rfl)
  have : IsEmpty ι := ⟨fun i => b.ne_zero i (h2 i)⟩
  have : Subsingleton E := b.repr.toEquiv.subsingleton
  exact h1 ((mdifferentiableAt_iff _ _).2
    ⟨hf, (hasFDerivAt_of_subsingleton _ _).differentiableAt.differentiableWithinAt⟩)

end Deriv

variable [FiniteDimensional ℝ E]

section Root

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {ψ : X → ℂ × ℂ}

/-- Square roots on the cylinder. -/
theorem IsRoot.cylinder {W : Set (Cover I X)} {r : Cover I X → ℂ × ℂ} (h : IsRoot I ψ W r) :
    IsRoot (𝓘(ℝ, ℝ).prod I) (fun p : ℝ × X => ψ p.2) (Prod.snd ⁻¹' W)
      fun p : ℝ × Cover I X => r p.2 where
  isOpen := h.isOpen.preimage continuous_snd
  contMDiffOn := h.contMDiffOn.comp contMDiff_snd.contMDiffOn fun _ hp => hp
  sq_eq hp := h.sq_eq hp

end Root

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [OrbifoldSpace I M] {ψ : M → ℂ × ℂ}
  {n : ℕ}

/-- **The cylinder over the orbifold of a Hopf map.** -/
theorem IsHopfSpace.cylinder (h : IsHopfSpace I ψ) :
    IsHopfSpace (𝓘(ℝ, ℝ).prod I) fun p : ℝ × M => ψ p.2 where
  contMDiff_proj := contMDiff_id.prodMap h.contMDiff_proj
  mem_regular_iff {y} := ⟨fun hy => h.mem_regular_iff.1 hy.2, fun hy =>
    ⟨mem_univ _, h.mem_regular_iff.2 hy⟩⟩
  exists_isRoot y := by
    obtain ⟨W, r, hy, hr, hi⟩ := h.exists_isRoot y.2
    exact ⟨_, _, hy, hr.cylinder, fun z hz => injective_mfderiv_cylinder
      (h.contMDiff_proj.mdifferentiable (by simp) _)
      ((hr.contMDiffOn.contMDiffAt (hr.isOpen.mem_nhds hz)).mdifferentiableAt (by simp)) (hi _ hz)⟩

variable [IsManifold I ∞ M] {T : MetricFrame I M n}

omit [ChartedSpace H M] [IsManifold I ∞ M] in
/-- **The cylinder over the bundle of a Hopf map.** -/
theorem QuaternionBundle.IsHopfBy.cylinder {F : QuaternionBundle T} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hF : F.IsHopfBy ψ U) : F.cylinder.IsHopfBy (fun p => ψ p.2) fun p => U p.2 where
  map_mul p := hF.map_mul p.2
  exists_frame p := by
    obtain ⟨W, r, V, hp, hr, hV, h⟩ := hF.exists_frame p.2
    exact ⟨_, _, fun q => V q.2, hp, hr.cylinder,
      fun v q hq => ContMDiffAt.comp q (hV v q.2 hq) contMDiffAt_snd,
      fun q hq hq' => h q.2 hq (hq'.imp (congrArg Prod.snd) And.right)⟩

/-- **The frame of the cylinder is positive.** -/
theorem MetricFrame.IsOver.cylinder {o : Manifold.Orientation I M} (hT : T.IsOver o) :
    T.cylinder.IsOver (Manifold3.realLine.prod o) := by
  obtain ⟨rfl, h1⟩ := hT
  have hn : finrank ℝ (ℝ × E) = finrank ℝ E + 1 := by rw [finrank_prod, finrank_self, add_comm]
  refine ⟨hn, fun p hp => ?_⟩
  let o' : _root_.Orientation ℝ E (Fin (finrank ℝ E)) := o.toFun (proj p.2)
  let v : Fin (finrank ℝ E) → E := fun i => mfderiv I I proj p.2 (T.cover.frame i p.2)
  have h2 : Manifold.frameSign o' v = 1 := h1 p.2 hp.2
  obtain ⟨b, hb, -⟩ := InstantonKnot.exists_basis_of_frameSign_eq_one h2
  have hd : MDifferentiableAt I I (proj : Cover I M → M) p.2 :=
    mdifferentiableAt_of_basis continuous_proj.continuousAt b fun i => congrFun hb i
  have h3 (j : Fin (finrank ℝ E + 1)) : mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I)
      (Prod.map id proj) p (T.cylinder.cover.frame j p) =
        Fin.cons (α := fun _ => ℝ × E) (1, 0) (fun j => (0, v j)) j := by
    rw [mfderiv_map_id hd]
    exact Fin.cases (Prod.ext rfl (map_zero (mfderiv I I proj p.2))) (fun _ => rfl) j
  exact (congrArg (Manifold.frameSign _) (funext fun i => h3 (Fin.cast hn i))).trans
    (InstantonKnot.frameSign_cons h2 hn)

end FurtherProofs.Orbifold

end
