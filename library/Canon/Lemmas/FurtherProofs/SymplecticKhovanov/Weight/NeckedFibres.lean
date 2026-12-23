/-
Functions that stay holomorphic for a structure with necks.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.HolomorphicPlanes
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckedStructure

/-!
# The fibres of a structure with necks

Let a part of the tangent vectors of the fibres be complex linear for a suspension and for the
structures of two necks, and let the fibres of the necks move in the other directions.  Then this
part is complex linear for the structure with these necks.

## Main results

* `SeidelSmith.neckedStructure_apply_fst`: complex linear parts.
* `SymplecticKhovanov.isHolomorphicFunction_neckedStructure`: the coordinates of the planes.
* `SymplecticKhovanov.neckedStructure_apply_target`: the part in the target.
-/

open HeegaardFloer FloerAnalysis Function SeidelSmith Set SymplecticKhovanov
open FloerAnalysis.GLUB (flatPath)
open scoped ContDiff Manifold

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W] (ℓ : (Fin d → ℂ) →ₗ[ℂ] W)

/-- The part `ℓ` of the vectors of the fibres is complex linear for a structure with a drift in the
other directions. -/
theorem drift_apply_fst {n : ℕ} {M B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
    [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B] {φ : B → ℝ} {Y : M → Fin d → ℂ}
    {A : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)} {s : ℝ} {p : M × B}
    (hA : ∀ v : Fin (d + n) → ℂ, ℓ ((joinEquiv d n).symm (A s p v)).1 =
      Complex.I • ℓ ((joinEquiv d n).symm v).1) (hY : ℓ (Y p.1) = 0) (v : Fin (d + n) → ℂ) :
    ℓ ((joinEquiv d n).symm (drift φ Y A s p v)).1 = Complex.I • ℓ ((joinEquiv d n).symm v).1 := by
  have h1 (v : Fin (d + n) → ℂ) :
      ℓ ((joinEquiv d n).symm (flatPath (driftField φ Y) s p v)).1 = 0 := by
    obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d n).surjective v
    refine (congrArg (fun v => ℓ ((joinEquiv d n).symm v).1)
      (shearMap_joinEquiv ((timeDeriv (n := n) φ p.2).smulRight (Y p.1)) a t)).trans ?_
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearMap.smulRight_apply]
    exact (LinearMap.map_smul_of_tower ℓ _ _).trans (by rw [hY, smul_zero])
  have h2 (v : Fin (d + n) → ℂ) : ℓ ((joinEquiv d n).symm (flatPath A s p v)).1 =
      Complex.I • ℓ ((joinEquiv d n).symm v).1 := hA v
  have h3 : ℓ ((joinEquiv d n).symm (flatPath A s p v + (flatPath (driftField φ Y) s p
      (flatPath A s p v) - flatPath A s p (flatPath (driftField φ Y) s p v)))).1 =
        Complex.I • ℓ ((joinEquiv d n).symm v).1 := by
    rw [map_add, map_sub, Prod.fst_add, Prod.fst_sub, map_add, map_sub, h1, h2, h2, h1, smul_zero,
      sub_zero, add_zero]
  exact h3

/-- The same for changed parts on the fibres. -/
theorem changeFibres_apply_fst {n : ℕ} {M B : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B]
    {J J' : B → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
    {A : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)} {s : ℝ} {p : M × B}
    (hA : ∀ v : Fin (d + n) → ℂ, ℓ ((joinEquiv d n).symm (A s p v)).1 =
      Complex.I • ℓ ((joinEquiv d n).symm v).1)
    (hJ : ∀ a : Fin d → ℂ, ℓ (J' p.2 s p.1 a) = ℓ (J p.2 s p.1 a)) (v : Fin (d + n) → ℂ) :
    ℓ ((joinEquiv d n).symm (changeFibres J J' A s p v)).1 =
      Complex.I • ℓ ((joinEquiv d n).symm v).1 := by
  obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d n).surjective v
  have h1 (K : B → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) : ((joinEquiv d n).symm
      (flatPath (shearedPath (n := n) K) s p (joinEquiv d n (a, t)))).1 =
        flatPath (K p.2) s p.1 a := by
    refine (congrArg (fun v => ((joinEquiv d n).symm v).1) (shearedMap_joinEquiv _ 0 a t)).trans ?_
    rw [ContinuousLinearEquiv.symm_apply_apply, zero_apply, add_zero]
    rfl
  have h2 : ℓ (flatPath (J' p.2) s p.1 a) = ℓ (flatPath (J p.2) s p.1 a) := hJ a
  have h3 : ℓ ((joinEquiv d n).symm (flatPath A s p (joinEquiv d n (a, t)) +
      (flatPath (shearedPath (n := n) J') s p (joinEquiv d n (a, t)) -
        flatPath (shearedPath (n := n) J) s p (joinEquiv d n (a, t))))).1 =
          ℓ ((joinEquiv d n).symm (flatPath A s p (joinEquiv d n (a, t)))).1 := by
    rw [map_add, map_sub, Prod.fst_add, Prod.fst_sub, map_add, map_sub, h1, h1, h2, sub_self,
      add_zero]
  exact h3.trans (hA _)

variable {P : Type*} [TopologicalSpace P] [ChartedSpace (Fin d → ℂ) P]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ P] {Z : Type*} [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [Nonempty Z] {j : Z → P}

/-- **The structure with necks** is complex linear in the part `ℓ` of the vectors of the fibres if
the given structures are so. -/
theorem neckedStructure_apply_fst (hj : Manifold.IsChartExtension (Fin d → ℂ) j)
    {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z} {N : Bool → NeckData d Z} {a r : ℝ}
    {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (P × PlanePair)} {s : ℝ} {p : P × PlanePair}
    (hA : ∀ v : Fin (d + (1 + 1)) → ℂ, ℓ ((joinEquiv d (1 + 1)).symm (A s p v)).1 =
      Complex.I • ℓ ((joinEquiv d (1 + 1)).symm v).1)
    (hJ : ∀ m, j m = p.1 → ∀ v : Fin d → ℂ, ℓ (J (bend p.2) s m v) = Complex.I • ℓ v)
    (hN : ∀ m, j m = p.1 → ∀ b, ℓ ((N b).velocity m) = 0 ∧
      ∀ v : Fin d → ℂ, ℓ ((N b).fibres a r b (bend p.2) s m v) = Complex.I • ℓ v)
    (v : Fin (d + (1 + 1)) → ℂ) :
    ℓ ((joinEquiv d (1 + 1)).symm (neckedStructure hj J N a r A s p v)).1 =
      Complex.I • ℓ ((joinEquiv d (1 + 1)).symm v).1 := by
  have hY (b : Bool) : ℓ (extend j (N b).velocity 0 p.1) = 0 := by
    by_cases h : ∃ m, j m = p.1
    · obtain ⟨m, hm⟩ := h
      rw [← hm, hj.isOpenEmbedding.injective.extend_apply]
      exact (hN m hm b).1
    · rw [extend_apply' _ _ _ h, Pi.zero_apply, map_zero]
  refine drift_apply_fst ℓ (drift_apply_fst ℓ (changeFibres_apply_fst ℓ hA fun v => ?_) (hY _))
    (hY _) v
  have h1 (q : P) (K K' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z)
      (h : ∀ m, j m = q → ℓ (K s m v) = ℓ (K' s m v)) :
      ℓ (hj.extendPath K s q v) = ℓ (hj.extendPath K' s q v) := by
    by_cases hq : q ∈ range j
    · obtain ⟨m, rfl⟩ := hq
      rw [hj.extendPath_apply, hj.extendPath_apply]
      exact h m rfl
    · rw [hj.extendPath_of_notMem hq, hj.extendPath_of_notMem hq]
  refine h1 p.1 _ _ fun m hm => ?_
  have h2 (K K' : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z)
      (hK : ℓ (K (bend p.2) s m v) = Complex.I • ℓ v)
      (hK' : ℓ (K' (bend p.2) s m v) = Complex.I • ℓ v) :
      ℓ (insertFamily K K' (bend p.2) s m v) = Complex.I • ℓ v := by
    have h3 (x y : Fin d → ℂ) : ℓ (x + y - Complex.I • v) = ℓ x + ℓ y - Complex.I • ℓ v := by
      rw [map_sub, map_add, map_smul]
    exact (h3 _ _).trans ((congrArg₂ (fun x y => x + y - Complex.I • ℓ v) hK hK').trans
      (add_sub_cancel_right _ _))
  exact (h2 _ _ (h2 _ _ (hJ m hm v) ((hN m hm _).2 v)) ((hN m hm _).2 v)).trans (hJ m hm v).symm

end SeidelSmith

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d N : ℕ} {M X : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [Nonempty M] {j : M → X}
  (hj : Manifold.IsChartExtension (Fin d → ℂ) j)
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))}
  {D : Bool → NeckData (d + N) (M × (Fin N → ℂ))} {a r : ℝ}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}

/-- **The coordinate of a plane** stays holomorphic where the necks do not move it. -/
theorem isHolomorphicFunction_neckedStructure {S : Set ℂ} {k : Fin N}
    (hA : IsHolomorphicFunction (d := d + N + (1 + 1)) A {p | p.1.2 k ∈ S} fun p => p.1.2 k)
    (hJ : ∀ t, CoversPlanes S (J t)) (hD : ∀ b t, CoversPlanes S ((D b).fibres a r b t))
    (hY : ∀ b, ∀ p : M × (Fin N → ℂ), p.2 k ∈ S →
      ((joinEquiv d N).symm ((D b).velocity p)).2 k = 0) :
    IsHolomorphicFunction (d := d + N + (1 + 1))
      (neckedStructure (isChartExtension_prodMap hj) J D a r A) {p | p.1.2 k ∈ S}
        fun p => p.1.2 k where
  isOpen := hA.isOpen
  contMDiffOn := hA.contMDiffOn
  holomorphic s hs p hp v := by
    let ℓ : (Fin (d + N) → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun v => ((joinEquiv d N).symm v).2 k
        map_add' := fun v w => by rw [map_add]; rfl
        map_smul' := fun c v => congrFun (congrArg Prod.snd (joinEquiv_symm_smul c v)) k }
    have h1 (v : Fin (d + N + (1 + 1)) → ℂ) : derivAt (fun p : (X × (Fin N → ℂ)) × PlanePair =>
        p.1.2 k) p v = ℓ ((joinEquiv (d + N) (1 + 1)).symm v).1 := by
      obtain ⟨⟨w, t⟩, rfl⟩ := (joinEquiv (d + N) (1 + 1)).surjective v
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact (derivAt_comp_fst (f := fun q : X × (Fin N → ℂ) => q.2 k) w t
        ((contMDiff_plane k).mdifferentiableAt (by simp))).trans (derivAt_plane p.1 k w)
    refine (h1 _).trans ((neckedStructure_apply_fst ℓ (isChartExtension_prodMap hj) (fun v =>
      (h1 _).symm.trans ((hA.holomorphic s hs p hp v).trans (congrArg (Complex.I * ·) (h1 v))))
        (fun m hm w => hJ _ s hs m k ?_ w) (fun m hm b => ⟨hY b m ?_, hD b _ s hs m k ?_⟩) v).trans
          (congrArg (Complex.I * ·) (h1 v).symm)) <;>
    exact (congrFun (congrArg Prod.snd hm) k : m.2 k = p.1.2 k) ▸ hp

/-- **The part in the target** of the vectors stays complex linear where the necks do not move
it. -/
theorem neckedStructure_apply_target {s : ℝ} {p : (X × (Fin N → ℂ)) × PlanePair}
    (hA : ∀ v : Fin (d + N + (1 + 1)) → ℂ,
      ((joinEquiv d N).symm ((joinEquiv (d + N) (1 + 1)).symm (A s p v)).1).1 =
        Complex.I • ((joinEquiv d N).symm ((joinEquiv (d + N) (1 + 1)).symm v).1).1)
    (hJ : ∀ m : M × (Fin N → ℂ), j m.1 = p.1.1 → ∀ v : Fin (d + N) → ℂ,
      ((joinEquiv d N).symm (J (bend p.2) s m v)).1 = Complex.I • ((joinEquiv d N).symm v).1)
    (hD : ∀ m : M × (Fin N → ℂ), j m.1 = p.1.1 → ∀ b,
      ((joinEquiv d N).symm ((D b).velocity m)).1 = 0 ∧ ∀ v : Fin (d + N) → ℂ,
        ((joinEquiv d N).symm ((D b).fibres a r b (bend p.2) s m v)).1 =
          Complex.I • ((joinEquiv d N).symm v).1)
    (v : Fin (d + N + (1 + 1)) → ℂ) :
    ((joinEquiv d N).symm ((joinEquiv (d + N) (1 + 1)).symm
      (neckedStructure (isChartExtension_prodMap hj) J D a r A s p v)).1).1 =
        Complex.I • ((joinEquiv d N).symm ((joinEquiv (d + N) (1 + 1)).symm v).1).1 := by
  let ℓ : (Fin (d + N) → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun v => ((joinEquiv d N).symm v).1
      map_add' := fun v w => by rw [map_add]; rfl
      map_smul' := fun c v => congrArg Prod.fst (joinEquiv_symm_smul c v) }
  exact neckedStructure_apply_fst ℓ (isChartExtension_prodMap hj) hA
    (fun m hm => hJ m (congrArg Prod.fst hm)) (fun m hm => hD m (congrArg Prod.fst hm)) v

end SymplecticKhovanov
