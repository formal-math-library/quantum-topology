/-
Product ends on which automorphisms do not depend on the time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.IsometryMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Model
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExistsBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Bordism
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.StaticTurns

/-!
# Models with symmetries

A bordism with symmetries has metrics and connections which are products on ends where the
symmetries do not depend on the time.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.exists_of_agreesAlong`: bundles with the
  same sections.
* `FurtherProofs.Orbifold.Bordism.Model.exists_isTurn`: automorphisms of the bundle of a model.
* `FurtherProofs.Orbifold.Bordism.IsSymmetry.exists_model`: **models with symmetries**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot.MetricFrame (derivMatrix_comp derivMatrix_eq_one)

section Bundles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M]

/-- Bundles with the same sections have the same automorphisms. -/
theorem QuaternionBundle.IsBundleMap.exists_of_agreesAlong {n : ℕ} {T T' : MetricFrame I M n}
    {F : QuaternionBundle T} {F' : QuaternionBundle T'} {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (h : F.IsBundleMap F (.refl M) V 1 b)
    (hF : F.AgreesAlong F'.toMetricBundle (.refl M)) :
    ∃ b', F'.IsBundleMap F' (.refl M) V 1 b' := by
  refine exists_isBundleMap_of_derivMatrix
    (MetricBundle.AgreesAlong.refl F'.toMetricBundle).isPositive h.map_mul fun x _ => ?_
  obtain ⟨d, R, hd⟩ := hF.isCovered x (mem_univ x)
  obtain ⟨e, W, C, c, he⟩ := h.exists_lift (mem_univ x)
  have h1 : F.toMetricBundle.IsCoveredLift F.toMetricBundle (.refl M) V x e W :=
    ⟨he.toIsLift, he.isBundleMap.isCovered, fun hy hy' => (he.apply_eq hy hy').1⟩
  have h2 := hd.symm.trans (h1.trans hd)
  refine ⟨_, _, h2.congr fun y hy => ⟨mem_univ _, rfl, ?_⟩, ?_⟩
  · exact LinearIsometryEquiv.ext fun p => rfl
  · have hx : d.symm (lift x) = lift x := hd.symm.apply_lift
    have hx' : e (lift x) = lift x := he.apply_lift
    have h3 : MDifferentiableAt I I d.symm (lift x) :=
      (hd.symm.contMDiffAt hd.symm.lift_mem_source).mdifferentiableAt (by simp)
    have h4 : MDifferentiableAt I I e (d.symm (lift x)) :=
      hx.symm ▸ (he.contMDiffAt he.lift_mem_source).mdifferentiableAt (by simp)
    have h5 : MDifferentiableAt I I d (d.symm (lift x)) :=
      hx.symm ▸ (hd.contMDiffAt hd.lift_mem_source).mdifferentiableAt (by simp)
    have h6 : T.cover.derivMatrix T.cover e (d.symm (lift x)) = 1 := hx.symm ▸ he.derivMatrix_eq
    have h7 : e (d.symm (lift x)) = d.symm (lift x) := by rw [hx, hx']
    show T'.cover.derivMatrix T'.cover (d ∘ (e ∘ d.symm)) (lift x) = 1
    rw [derivMatrix_comp (T' := T.cover) (by rwa [Function.comp_apply, h7]) (h4.comp _ h3),
      derivMatrix_comp (T' := T.cover) h4 h3, h6, mul_one, Function.comp_apply, h7,
      ← derivMatrix_comp h5 h3]
    exact derivMatrix_eq_one (d.eventually_right_inverse hd.symm.lift_mem_source)

end Bundles

namespace Bordism

open SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {ι κ : Type} {N : ι → 𝒮} {N' : κ → 𝒮} {X : Bordism N N'}

/-- **Automorphisms of the bundle of a model** which do not depend on the time far out. -/
theorem Model.exists_isTurn (m : X.Model) {V : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hV : ∃ b, X.bundle.IsBundleMap X.bundle (.refl X.Space) V 1 b) {R : ℝ}
    (h : ∀ e (y : (slice N N' e).Slice), ∃ v, ∀ t, R < endSign ι κ e * t →
      V ((m.ends.endAt e).map (t, y)) = v) : ∃ b, m.bundle.IsTurn m.bundle V b := by
  obtain ⟨b, hb⟩ := hV
  obtain ⟨b', hb'⟩ := hb.exists_of_agreesAlong m.agreesAlong
  exact ⟨b', m.ends.isTurn hb' h⟩

/-- **Models with symmetries**: on the ends these do not depend on the time. -/
theorem IsSymmetry.exists_model [Finite ι] [Finite κ] {Γ : Type*}
    {U : Γ → X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {u : ∀ e, (slice N N' e).Symmetries Γ}
    (hX : X.IsSymmetry U u) : ∃ m : X.Model, m.ends.IsSymmetry U (fun g e => (u e).isTurn g) 0 := by
  choose r hr using hX.exists_incoming
  choose r' hr' using hX.exists_outgoing
  obtain ⟨ρ, hρ⟩ := (finite_range r).bddAbove
  obtain ⟨ρ', hρ'⟩ := (finite_range r').bddAbove
  obtain ⟨m, h1, h2⟩ := X.exists_model (max ρ ρ')
  refine ⟨m, le_rfl, fun g e p hp => ?_, fun g e => (u e).isFreeSymmetry g⟩
  obtain i | k := e
  · have hp' : 0 < -1 * p.1 := hp
    obtain ⟨t, ht, h⟩ := h1 i p (by linarith)
    rw [h]
    exact hr i g (t, p.2) (by linarith [hρ ⟨i, rfl⟩, le_max_left ρ ρ'])
  · have hp' : 0 < 1 * p.1 := hp
    obtain ⟨t, ht, h⟩ := h2 k p (by linarith)
    rw [h]
    exact hr' k g (t, p.2) (by linarith [hρ' ⟨k, rfl⟩, le_max_right ρ ρ'])

end Bordism

end FurtherProofs.Orbifold
