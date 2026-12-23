/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPullback
import Canon.Lemmas.KTheory.Sections.Product
import Canon.Lemmas.KTheory.Spinors.RotationPlanes
import Canon.Lemmas.FurtherProofs.PushForward.FreeCircle
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Classes that vanish at the fixed points of a circle

A class of a twisting times a representation vanishes if it is zero at the vectors that are fixed by
a circle which moves nothing but the representation.

## Main results

* `KTheory.exists_norm_smul_eq`: coordinates of a representation that are moved by isometries.
* `KTheory.exists_homeomorph_fixed_prod`: the lines that a circle moves split off.
* `KTheory.CompactOperatorBundle.k0Map_eq_zero_of_fixed`: the class vanishes.
-/

noncomputable section

open MeasureTheory Module Topology
open scoped ZeroAtInfty

namespace KTheory

/-- An injective map of a finite-dimensional space to an inner product space gives orthonormal
coordinates. -/
theorem exists_norm_eq_norm_apply {V E : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Φ : V →ₗ[ℝ] E}
    (hΦ : Function.Injective Φ) :
    ∃ R : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ V)), ∀ v, ‖R v‖ = ‖Φ v‖ := by
  let R := LinearEquiv.ofInjective Φ hΦ
  let b := (stdOrthonormalBasis ℝ (LinearMap.range Φ)).reindex (finCongr R.finrank_eq.symm)
  exact ⟨R.trans b.repr.toLinearEquiv, fun v => b.repr.norm_map (R v)⟩

section representation

variable {T V : Type*} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] [DistribMulAction T V]
  [SMulCommClass T ℝ V] [ContinuousSMul T V]

variable (T V) in
/-- **Isometric coordinates.**  A representation of a compact commutative group has coordinates that
are moved by isometries. -/
theorem exists_norm_smul_eq :
    ∃ R : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ V)), ∀ (g : T) v, ‖R (g • v)‖ = ‖R v‖ := by
  let : MeasurableSpace T := borel T
  have : BorelSpace T := ⟨rfl⟩
  let μ := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts T)
  let R₀ : V ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ V)) := toEuclidean
  let o : V →ₗ[ℝ] C(T, EuclideanSpace ℝ (Fin (finrank ℝ V))) :=
    { toFun := fun v => ⟨fun g => R₀ (g • v), by fun_prop⟩
      map_add' := fun v w => by ext1 g; simp
      map_smul' := fun r v => by ext1 g; simp [smul_comm g r v] }
  have ho : Function.Injective ((ContinuousMap.toLp 2 μ ℝ).toLinearMap ∘ₗ o) :=
    (ContinuousMap.toLp_injective μ).comp fun v w h => by
      simpa [o] using DFunLike.congr_fun h (1 : T)
  obtain ⟨R, hR⟩ := exists_norm_eq_norm_apply ho
  refine ⟨R, fun g v => (hR _).trans (Eq.trans ?_ (hR v).symm)⟩
  have h : (o (g • v) : T → _) = o v ∘ (· * g) := funext fun h => by simp [o, mul_smul]
  show ‖ContinuousMap.toLp 2 μ ℝ (o (g • v))‖ = ‖ContinuousMap.toLp 2 μ ℝ (o v)‖
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp μ _),
    eLpNorm_congr_ae (ContinuousMap.coeFn_toLp μ _), h,
    eLpNorm_comp_measurePreserving (map_continuous (o v)).aestronglyMeasurable
      (measurePreserving_mul_right μ g)]

/-- **The planes of a representation of a connected compact commutative group.** -/
theorem exists_smul_coordinates [PreconnectedSpace T] :
    ∃ (k n : ℕ) (χ : Fin n → (T →ₜ* Circle)) (e : V ≃L[ℝ] (Fin k → ℝ) × (Fin n → ℂ)),
      ∀ (g : T) v, e (g • v) = ((e v).1, fun i => (χ i g : ℂ) * (e v).2 i) := by
  obtain ⟨R, hR⟩ := exists_norm_smul_eq T V
  let ρ : T →* End ℝ (EuclideanSpace ℝ (Fin (finrank ℝ V))) :=
    (R.conjRingEquiv : End ℝ V →* _).comp (DistribMulAction.toModuleEnd ℝ V)
  have hρ : ∀ g v, ρ g (R v) = R (g • v) := fun g v => by simp [ρ]
  obtain ⟨k, n, χ, L, hL, -⟩ := Spinors.exists_turn_coordinates (ρ := ρ)
    (fun g x => by
      obtain ⟨v, rfl⟩ := R.surjective x
      rw [hρ, hR])
    (fun x => by
      obtain ⟨v, rfl⟩ := R.surjective x
      simp only [hρ]
      exact R.toLinearMap.continuous_of_finiteDimensional.comp
        (continuous_id.smul continuous_const))
  exact ⟨k, n, χ, (R.trans L).toContinuousLinearEquiv, fun g v => by
    simpa [hρ] using hL g (R v)⟩

end representation

section circle

variable {K V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [IsMulCommutative K] [ConnectedSpace K] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
  [DistribMulAction (K × Circle) V] [SMulCommClass (K × Circle) ℝ V] [ContinuousSMul (K × Circle) V]

open scoped IsMulCommutative in
variable (K V) in
/-- **The lines that a circle moves split off**, and the circle fixes the rest. -/
theorem exists_homeomorph_fixed_prod :
    ∃ (V₀ : Type) (_ : TopologicalSpace V₀) (_ : MulAction (K × Circle) V₀)
      (_ : ContinuousSMul (K × Circle) V₀) (n : ℕ) (χ : Fin n → ((K × Circle) →ₜ* Circle))
      (e : V ≃ₜ V₀ × ∀ i, WeightLine (χ i)),
      (∀ (g : K × Circle) v, e (g • v) = g • e v) ∧ (∀ i, ∃ s : Circle, χ i (1, s) ≠ 1) ∧
        ∀ (s : Circle) (v : V₀), ((1, s) : K × Circle) • v = v := by
  classical
  obtain ⟨k, n, χ, e, he⟩ := exists_smul_coordinates (T := K × Circle) (V := V)
  let p : Fin n → Prop := fun i => ∃ s : Circle, χ i (1, s) ≠ 1
  let ε : Fin (Fintype.card {i // p i}) ≃ {i // p i} := (Fintype.equivFin _).symm
  refine ⟨WithTrivialAction (K × Circle) (Fin k → ℝ) × ∀ i : {i // ¬p i}, WeightLine (χ i),
    inferInstance, inferInstance, inferInstance, _, fun i => χ (ε i),
    { toFun := fun v => ((.mk (e v).1, fun i => (WeightLine.toComplex _).symm ((e v).2 i)),
        fun i => (WeightLine.toComplex _).symm ((e v).2 (ε i)))
      invFun := fun w => e.symm (w.1.1.out, fun i => if h : p i then
        WeightLine.toComplex _ (w.2 (ε.symm ⟨i, h⟩)) else WeightLine.toComplex _ (w.1.2 ⟨i, h⟩))
      left_inv := fun v => e.symm_apply_eq.2 (Prod.ext rfl (funext fun i => ?_))
      right_inv := fun w => ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }, fun g v => ?_, fun i => (ε i).2, fun s v => ?_⟩
  · by_cases h : p i
    · simp [h]
    · simp [h]
  · refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) (funext fun i => ?_)
    · exact (congrArg Prod.fst (e.apply_symm_apply _) :)
    · simp [i.2]
    · have h1 : p (ε i) := (ε i).2
      simp only [ContinuousLinearEquiv.apply_symm_apply, h1, dif_pos]
      exact (WeightLine.toComplex _).symm_apply_eq.2
        (congrArg (fun j => WeightLine.toComplex _ (w.2 j)) (ε.symm_apply_apply i))
  · refine Continuous.prodMk (Continuous.prodMk ?_ ?_) ?_
    · exact continuous_fst.comp e.continuous
    · exact continuous_pi fun i => (WeightLine.toComplex _).symm.continuous.comp
        ((continuous_apply _).comp (continuous_snd.comp e.continuous))
    · exact continuous_pi fun i => (WeightLine.toComplex _).symm.continuous.comp
        ((continuous_apply _).comp (continuous_snd.comp e.continuous))
  · refine e.symm.continuous.comp (Continuous.prodMk ?_ (continuous_pi fun i => ?_))
    · exact continuous_fst.comp continuous_fst
    · split_ifs with h
      · exact (WeightLine.toComplex _).continuous.comp ((continuous_apply _).comp continuous_snd)
      · exact (WeightLine.toComplex _).continuous.comp
          ((continuous_apply _).comp (continuous_snd.comp continuous_fst))
  · refine Prod.ext (Prod.ext ?_ (funext fun i => ?_)) (funext fun i => ?_)
    · simp [he]
    · exact (WeightLine.toComplex _).injective (by simp [he])
    · exact (WeightLine.toComplex _).injective (by simp [he])
  · refine Prod.ext rfl (funext fun i => (WeightLine.toComplex _).injective ?_)
    have h1 : χ i (1, s) = 1 := not_not.1 fun h => i.2 ⟨s, h⟩
    simp [h1]

end circle

namespace CompactOperatorBundle

section curry

variable {G B H P V V₀ W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace B] [MulAction G B] [ContinuousSMul G B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G B H P)
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [TopologicalSpace V₀] [MulAction G V₀] [ContinuousSMul G V₀]
  [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] [LocallyCompactSpace W]

/-- **One factor of a product as a parameter.**  Sections over a product with a space that is itself
a product are functions on the last factor. -/
theorem exists_curry_homeomorph {e : V ≃ₜ V₀ × W} (he : ∀ (g : G) v, e (g • v) = g • e v) :
    ∃ (ψ : (τ.prodSpace V).Sections →ₙₐ[ℂ] C₀(W, (τ.prodSpace V₀).Sections))
      (θ : C₀(W, (τ.prodSpace V₀).Sections) →ₙₐ[ℂ] (τ.prodSpace V).Sections),
      (τ.prodSpace V).sectionsAction.IsEquivariant
        ((τ.prodSpace V₀).sectionsAction.zeroAtInftySpace W) ψ ∧
      ((τ.prodSpace V₀).sectionsAction.zeroAtInftySpace W).IsEquivariant
        (τ.prodSpace V).sectionsAction θ ∧
      (∀ s w q, ψ s w q = s (q.1, e.symm (q.2, w))) ∧ ∀ s, θ (ψ s) = s := by
  let f : B × V ≃ₜ (B × V₀) × W :=
    ((Homeomorph.refl B).prodCongr e).trans (Homeomorph.prodAssoc B V₀ W).symm
  have hF : IsBundleMap (τ.prodSpace V) ((τ.prodSpace V₀).prodSpace W) f
      fun q => ((q.1, (e q.2).1), (e q.2).2) :=
    { continuous_map := by fun_prop
      proj_map := fun _ => rfl
      map_act := fun _ _ => rfl
      map_smul := fun g q => Prod.ext (Prod.ext rfl (congrArg Prod.fst (he g q.2) :))
        (congrArg Prod.snd (he g q.2) :) }
  have he' : ∀ (g : G) w, e.symm (g • w) = g • e.symm w := fun g w =>
    e.symm_apply_eq.2 (by rw [he, e.apply_symm_apply])
  have hF' : IsBundleMap ((τ.prodSpace V₀).prodSpace W) (τ.prodSpace V) f.symm
      fun q => (q.1.1, e.symm (q.1.2, q.2)) :=
    { continuous_map := by fun_prop
      proj_map := fun _ => rfl
      map_act := fun _ _ => rfl
      map_smul := fun g q => Prod.ext rfl (he' g (q.1.2, q.2)) }
  refine ⟨_, _, isEquivariant_curry.comp
    (hF'.isEquivariant_pullback f.symm.isHomeomorph.isProperMap),
    (hF.isEquivariant_pullback f.isHomeomorph.isProperMap).comp isEquivariant_uncurry,
    fun _ _ _ => rfl, fun s => Sections.ext fun q => ?_⟩
  exact congrArg s (Prod.ext rfl (e.symm_apply_apply q.2))

end curry

/-- **Classes that vanish at the fixed points of a circle vanish.**  The circle moves only `V`. -/
theorem k0Map_eq_zero_of_fixed {K B H P V A : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [IsMulCommutative K] [ConnectedSpace K]
    [TopologicalSpace B] [MulAction (K × Circle) B] [ContinuousSMul (K × Circle) B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace P] [MulAction (K × Circle) P] (τ : CompactOperatorBundle (K × Circle) B H P)
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] [DistribMulAction (K × Circle) V]
    [SMulCommClass (K × Circle) ℝ V] [ContinuousSMul (K × Circle) V]
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    (α : AlgAction (K × Circle) A) (hP : ∀ (s : Circle) (p : P), ((1, s) : K × Circle) • p = p)
    (φ : A →ₙₐ[ℂ] (τ.prodSpace V).Sections)
    (hφ : α.IsEquivariant (τ.prodSpace V).sectionsAction φ)
    (h₀ : ∀ a p v, (∀ s : Circle, ((1, s) : K × Circle) • v = v) → φ a (p, v) = 0) (y : α.k0) :
    AlgAction.k0Map φ hφ y = 0 := by
  obtain ⟨V₀, _, _, _, n, χ, e, he, hχ, hV₀⟩ := exists_homeomorph_fixed_prod K V
  obtain ⟨ψ, θ, hψ, hθ, hψs, hθψ⟩ := τ.exists_curry_homeomorph he
  have hσ : ∀ (s : Circle) a, (τ.prodSpace V₀).sectionsAction.toFun (1, s) a = a := fun s a => by
    have h1 : ((1, s) : K × Circle)⁻¹ = (1, s⁻¹) := Prod.ext inv_one rfl
    refine Sections.ext fun q => congrArg a ?_
    rw [h1]
    exact Prod.ext (hP s⁻¹ q.1) (hV₀ s⁻¹ q.2)
  have h1 : AlgAction.k0Map ψ hψ (AlgAction.k0Map φ hφ y) = 0 := by
    refine eq_zero_of_map_evalZero _ hσ χ hχ (ZeroAtInftyContinuousMap.evalHom _) (fun _ => rfl)
      ((τ.prodSpace V₀).sectionsAction.isEquivariant_evalHom_of_fixed fun g => funext fun i =>
        smul_lineOrigin (χ i) g) ?_
    refine (congrArg _ (AlgAction.k0Map_k0Map hφ hψ y)).trans
      (AlgAction.k0Map_comp_eq_zero _ _ (fun a => Sections.ext fun q => ?_) y)
    refine (hψs _ _ q).trans (h₀ a q.1 _ fun s => e.injective ?_)
    rw [he, e.apply_symm_apply]
    exact Prod.ext (hV₀ s q.2) (funext fun i => smul_lineOrigin (χ i) _)
  exact (AlgAction.k0Map_eq_id (hθ.comp hψ) hθψ _).symm.trans
    ((AlgAction.k0Map_k0Map hψ hθ _).symm.trans ((congrArg _ h1).trans (map_zero _)))

end CompactOperatorBundle

end KTheory
