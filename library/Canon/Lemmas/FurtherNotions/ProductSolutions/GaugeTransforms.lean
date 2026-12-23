/-
Gauge transformations over the cylinder over an orbifold as gauge transformations over the product
cobordism.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.Cylinder
import Canon.Lemmas.FurtherProofs.SingularCobordism.Descent

/-!
# Gauge transformations over the product cobordism

The product cobordism of a link with an arc is the cylinder over an orbifold.  Connections which a
gauge transformation over this cylinder carries to each other lie in one orbit over the cobordism.

## Main results

* `FurtherProofs.InstantonKnot.IsCobordismReading.deriv_comp`: covariant derivatives.
* `FurtherProofs.Orbifold.IsSphere.mem_cobordismGaugeOrbit`: **orbits**.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter Manifold SingularInstanton
open FurtherProofs.InstantonKnot (IsSmoothOver component readPath)

noncomputable section

namespace FurtherProofs

/-- **The covariant derivative of a function** over a cobordism. -/
theorem InstantonKnot.IsCobordismReading.deriv_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] {T : InstantonKnot.MetricFrame I N 4}
    {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ : PairPath} {F : InstantonKnot.QuaternionBundle T}
    {p : N → ℝ × ℍ[ℝ]} {y : N} (h : InstantonKnot.IsCobordismReading W G A₀ R F p)
    {g : ℝ → ℍ[ℝ] → ℍ[ℝ]} (hg : IsSmoothOver W g) (hy : (p y).2 ∈ W (p y).1) (μ : Fin 4) :
    F.deriv μ (fun z => g (p z).1 (p z).2) y = ∑ ν, R (p y).1 (p y).2 μ ν •
      (surfaceDeriv g (p y) (Pi.single ν 1) +
        ⁅component A₀ ν (p y).1 (p y).2, g (p y).1 (p y).2⁆) := by
  obtain ⟨k, hk, h1⟩ := h.exists_gauge hy
  have h2 : F.read k (fun z => g (p z).1 (p z).2) =ᶠ[𝓝 y] fun z => g (p z).1 (p z).2 := by
    filter_upwards [(T.isOpen_source k).mem_nhds hk] with z hz using (h1 z hz).2.2.1 _
  have h3 : F.IsSmoothAt (fun z => g (p z).1 (p z).2) y :=
    (InstantonKnot.MetricBundle.isSmoothAt_iff hk).2
      ((h.contMDiffAt_comp hg hy).congr_of_eventuallyEq h2)
  have h4 := InstantonKnot.MetricBundle.turn_deriv hk h3.isDiffAt μ
  have h5 : Manifold.frameDeriv T.frame μ (F.read k fun z => g (p z).1 (p z).2) y =
      Manifold.frameDeriv T.frame μ (fun z => g (p z).1 (p z).2) y :=
    congrArg (fun L : TangentSpace I y →L[ℝ] ℍ[ℝ] => L (T.frame μ y)) h2.mfderiv_eq
  rw [(h1 y hk).2.2.1, F.form_apply, (h1 y hk).2.2.2, h2.eq_of_nhds] at h4
  rw [h4, h5, h.frameDeriv_comp hg hy, InstantonKnot.surfaceDeriv_eq_sum, Ring.lie_def]
  simp only [smul_add, Finset.sum_add_distrib]
  refine congrArg (_ + ·) ?_
  simp only [Ring.lie_def, smul_sub, Finset.sum_sub_distrib]
  show (∑ ν, R (p y).1 (p y).2 μ ν • component A₀ ν (p y).1 (p y).2) * _ -
    _ * (∑ ν, R (p y).1 (p y).2 μ ν • component A₀ ν (p y).1 (p y).2) = _
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]

open Orbifold OrbifoldSpace in
/-- **Gauge transformations over the cylinder** over the orbifold carry connections over the product
cobordism to others of the same orbit. -/
theorem Orbifold.IsSphere.mem_cobordismGaugeOrbit {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
    [TopologicalSpace X] [OrbifoldSpace I X] {T : Orbifold.MetricFrame I X 3}
    {F : Orbifold.QuaternionBundle T} {V : Set ℍ[ℝ]} {G R : Gram} {M : Form} {r : X → ℍ[ℝ]}
    (h : Orbifold.IsSphere V G M R F r) {A A' : PairPath}
    {B B' : ℝ × X → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
    (hB : ∀ p, r p.2 ∈ V → B p = readPath (fun _ x => productGram (R x)) (Prod.map id r)
      (A - fun _ => (0, M)) p)
    (hB' : ∀ p, r p.2 ∈ V → B' p = readPath (fun _ x => productGram (R x)) (Prod.map id r)
      (A' - fun _ => (0, M)) p)
    (e : F.cylinder.IsGaugeEquivalent B B') : A' ∈ cobordismGaugeOrbit (fun _ => V) A := by
  obtain ⟨u, hu, rfl⟩ := e
  have hR := h.isCobordismReading_cylinder
  let g (t : ℝ) : ℍ[ℝ] → ℍ[ℝ] := Function.extend r (fun x => u (t, x)) 0
  have hg (t : ℝ) (x : X) : g t (r x) = u (t, x) := h.injective.extend_apply _ _ _
  have hgu : (fun z : Cover (𝓘(ℝ, ℝ).prod I) (ℝ × X) => g ((Prod.map id r ∘ proj) z).1
      ((Prod.map id r ∘ proj) z).2) = u ∘ proj := funext fun z => hg _ _
  have hs : IsSmoothOver (fun _ => V) g := by
    refine hR.isSmoothOver_of_isSmoothAt (fun t q hq => ?_) fun y _ => ?_
    · obtain ⟨x, rfl⟩ := h.subset_range hq
      exact ⟨lift (t, x), congrArg (Prod.map id r) (proj_lift _)⟩
    · rw [hgu]
      exact InstantonKnot.MetricBundle.IsSmooth.isSmoothAt hu.1 y
  refine ⟨g, hs, fun t q hq => ?_, fun t q hq => ?_⟩
  · obtain ⟨x, rfl⟩ := h.subset_range hq
    rw [hg, hu.2]
  obtain ⟨x, rfl⟩ := h.subset_range hq
  have h0 : g t (r x) ≠ 0 := norm_ne_zero_iff.1 (by rw [hg, hu.2]; exact one_ne_zero)
  set Q := productGram (R (r x))
  have hdet : Q.det ≠ 0 := (hR.det_pos (t := t) hq).ne'
  -- the difference of the two sides on the frame
  let d (ν : Fin 4) : ℍ[ℝ] := component A' ν t (r x) - ((g t (r x))⁻¹ * component A ν t (r x) *
    g t (r x) + (g t (r x))⁻¹ * surfaceDeriv g (t, r x) (Pi.single ν 1))
  have hd (μ : Fin 4) : ∑ ν, Q μ ν • d ν = 0 := by
    have hp : (Prod.map id r ∘ proj) (lift (t, x) : Cover (𝓘(ℝ, ℝ).prod I) (ℝ × X)) = (t, r x) :=
      congrArg (Prod.map id r) (proj_lift _)
    have h1 := congrArg (fun v : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] => v μ) (hB' (t, x) hq)
    have h2 := hR.deriv_comp hs (y := lift (t, x)) (by rwa [hp]) μ
    rw [hgu, hp] at h2
    have h3 : F.cylinder.deriv μ u (t, x) = _ := h2
    have h4 (C : PairPath) : readPath (fun _ x => productGram (R x)) (Prod.map id r)
        (C - fun _ => (0, M)) (t, x) μ =
          ∑ ν, Q μ ν • (component C ν t (r x) - component (fun _ => (0, M)) ν t (r x)) := by
      show ∑ ν, Q μ ν • component (C - fun _ => (0, M)) ν t (r x) = _
      exact Finset.sum_congr rfl fun ν _ => congrArg (Q μ ν • ·) (Fin.cases rfl (fun _ => rfl) ν)
    rw [h4, Orbifold.QuaternionBundle.gaugeTransform_apply, hB _ hq, h4, h3, ← hg] at h1
    have h5 (ν : Fin 4) : d ν = (component A' ν t (r x) - component (fun _ => (0, M)) ν t (r x)) -
        ((g t (r x))⁻¹ * (component A ν t (r x) - component (fun _ => (0, M)) ν t (r x)) *
          g t (r x) + (g t (r x))⁻¹ * (surfaceDeriv g (t, r x) (Pi.single ν 1) +
            ⁅component (fun _ => (0, M)) ν t (r x), g t (r x)⁆)) := by
      simp only [d, Ring.lie_def, mul_add, mul_sub, sub_mul, inv_mul_cancel_left₀ h0, ← mul_assoc]
      abel
    have h6 := sub_eq_zero.2 h1.symm
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib] at h6
    refine (Finset.sum_congr rfl fun ν _ => ?_).trans h6
    rw [h5, smul_sub (Q μ ν) (component A' ν t (r x) - _), smul_add (Q μ ν), mul_smul_comm,
      smul_mul_assoc, mul_smul_comm]
  have hd0 (ν : Fin 4) : d ν = 0 := by
    have h1 : ∑ μ, Q⁻¹ ν μ • ∑ κ, Q μ κ • d κ = d ν := by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, ← Matrix.mul_apply,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)]
      simp [Matrix.one_apply]
    rw [← h1]
    simp [hd]
  refine ⟨?_, fun a => ?_⟩
  · have h1 := sub_eq_zero.1 (hd0 0)
    rwa [InstantonKnot.surfaceDeriv_single_zero] at h1
  · have h1 := sub_eq_zero.1 (hd0 a.succ)
    rwa [InstantonKnot.surfaceDeriv_single_succ] at h1

end FurtherProofs
