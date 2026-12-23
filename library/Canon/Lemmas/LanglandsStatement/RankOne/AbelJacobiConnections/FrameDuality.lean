import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.GenericPoint

/-!
# Invariant forms are dual to invariant derivations

On a chart `Spec B` of a group scheme the pullback of a covector at the identity takes on the
invariant derivation of a tangent vector the constant value of the covector on the vector. So
`d a = ∑ Dᵢ a • wᵢ` for the pullbacks `wᵢ` of a basis and the invariant derivations `Dᵢ` of the
dual tangent vectors.

## Main results

* `AlgebraicGeometry.invariantDerivation_cotangentPullback`: the value.
* `AlgebraicGeometry.sum_invariantDerivation_smul_cotangentPullback`: the differential in these
  forms.
-/

noncomputable section

open CategoryTheory Opposite CartesianMonoidalCategory MonObj TrivSqZeroExt TensorProduct

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {B₀ : Type u} [CommRing B₀] [Algebra k B₀] [Algebra B₀ k]
  [IsScalarTower k B₀ k] {n : ℕ} (b : Module.Basis (Fin n) k (k ⊗[B₀] Ω[B₀⁄k]))
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  (j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B₀)) ⟶ G) [IsOpenImmersion j₀.left]
  (h₀ : chartPoint k B₀ j₀ = 1) {B : Type u} [CommRing B] [Algebra k B]
  (j : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B)) ⟶ G) [IsOpenImmersion j.left]

/-- An invariant derivation takes on the pullback of a covector the value of the covector on its
tangent vector. -/
theorem invariantDerivation_cotangentPullback (i : Fin n) (v : k ⊗[B₀] Ω[B₀⁄k]) :
    (invariantDerivation j (tangentOfDerivation j₀ h₀ (cotangentCoord b i))).liftKaehlerDifferential
        (cotangentPullback j₀ h₀ j v) = algebraMap k B (b.repr v i) := by
  let := symmetricModule B Ω[B⁄k]
  have := isCentralScalar_symmetricModule B Ω[B⁄k]
  let δ := invariantDerivation j (tangentOfDerivation j₀ h₀ (cotangentCoord b i))
  let l := δ.liftKaehlerDifferential.restrictScalars k
  have hl : ∀ (a : B) m, l (a • m) = AlgHom.id k B a • l m := fun a m =>
    map_smul δ.liftKaehlerDifferential a m
  have e₁ : (thickeningMap (AlgHom.id k B) l hl).comp (universalDeformation B) =
      derivationLift (A := B) δ :=
    AlgHom.ext fun r => TrivSqZeroExt.ext
      (by simp [thickeningMap, universalDeformation, derivationLift])
      (by simp [thickeningMap, universalDeformation, derivationLift, l,
        Derivation.liftKaehlerDifferential_comp_D])
  have e₂ : (thickeningMap (AlgHom.id k B) l hl).comp (inlAlgHom k B Ω[B⁄k]) =
      inlAlgHom k B B :=
    AlgHom.ext fun r => TrivSqZeroExt.ext (by simp [thickeningMap]) (by simp [thickeningMap])
  have e₃ : tangentPoint (tangentOfDerivation j₀ h₀ (cotangentCoord b i))
      (dualNumberMap (Algebra.ofId k B)) =
        (cotangentLiftEquiv (A := B) j₀ h₀ (Algebra.linearMap k B ∘ₗ b.coord i)).1 := by
    rw [tangentPoint, tangentOfDerivation, sqZeroLiftEquiv_apply, ← Category.assoc,
      cotangentLiftEquiv_apply, ← Functor.map_comp, ← op_comp, ← CommAlgCat.ofHom_comp]
    congr 4
    exact AlgHom.ext fun c => TrivSqZeroExt.ext
      (by simp [dualNumberMap, derivationLift, cotangentHom])
      (by simp [dualNumberMap, derivationLift, cotangentHom, cotangentCoord, cotangentClass])
  have key : (cotangentLiftEquiv (A := B) j₀ h₀ (l ∘ₗ cotangentPullback j₀ h₀ j)).1 =
      (cotangentLiftEquiv (A := B) j₀ h₀ (Algebra.linearMap k B ∘ₗ b.coord i)).1 := by
    refine mul_left_cancel (a := sqZeroProj k B B ≫ j) ?_
    rw [← e₃, ← invariantDerivation_spec j]
    have h := congrArg (fun g => specMap (thickeningMap (AlgHom.id k B) l hl) ≫ g)
      (universalDeformation_comp j₀ h₀ j)
    simp only [MonObj.comp_mul, thickeningMap_cotangentLift, ← Category.assoc, ← specMap_comp,
      e₁, e₂] at h
    exact h.symm
  exact LinearMap.congr_fun ((cotangentLiftEquiv (A := B) j₀ h₀).injective (Subtype.ext key)) v

/-- The differential of a function in the pullbacks of a basis of covectors. -/
theorem sum_invariantDerivation_smul_cotangentPullback (a : B) :
    ∑ i, invariantDerivation j (tangentOfDerivation j₀ h₀ (cotangentCoord b i)) a •
      cotangentPullback j₀ h₀ j (b i) = KaehlerDifferential.D k B a := by
  classical
  have hspan : KaehlerDifferential.D k B a ∈
      Submodule.span B (Set.range fun i => cotangentPullback j₀ h₀ j (b i)) := by
    refine ((span_range_cotangentPullback j₀ h₀ j).ge.trans (Submodule.span_le.2 ?_))
      (Submodule.mem_top (R := B))
    rintro _ ⟨x, rfl⟩
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, ← algebraMap_smul B]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun B |>.1 hspan
  rw [← hc]
  refine Finset.sum_congr rfl fun i _ => congrArg (· • _) ?_
  have h := congrArg (invariantDerivation j
    (tangentOfDerivation j₀ h₀ (cotangentCoord b i))).liftKaehlerDifferential hc
  simpa [Derivation.liftKaehlerDifferential_comp_D, invariantDerivation_cotangentPullback,
    Finsupp.single_apply, eq_comm] using h

end AlgebraicGeometry

end
