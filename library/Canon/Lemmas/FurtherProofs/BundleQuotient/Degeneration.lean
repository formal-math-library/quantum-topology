/-
Closures of orbits in a fibre of the quotient, and families in them.
-/
import Canon.Lemmas.LanglandsTheory.CartanPosition.Section
import Canon.Lemmas.FurtherProofs.BundleQuotient.IntegralExtension
import Canon.Lemmas.FurtherProofs.BundleQuotient.Orbit

/-!
# Degenerations in an affine scheme with a group action

For a linearly reductive group two orbits with the same image in the quotient have closures that
meet.  For a connected group every point of the closure of an orbit is reached over an integral
scheme: there is a family of points that lies in the orbit over a non-empty open part.

## Main results

* `RightComodule.IsAlgebraCoaction.exists_isOrbitLimit`: a common point of two closures.
* `RightComodule.IsAlgebraCoaction.IsOrbitLimit.exists_family`: the family.
-/

noncomputable section

open TensorProduct BundleQuotient

universe u

namespace RightComodule.IsAlgebraCoaction

variable {k H B K : Type u} [Field k] [CommRing H] [Bialgebra k H] [CommRing B] [Algebra k B]
  [Field K] [Algebra k K] {P : RightComodule k H B} {hP : P.IsAlgebraCoaction}

/-- The average of a function over the orbit of `x` is the value of its average at `x`. -/
theorem lift_lTensor_reynolds (hP : P.IsAlgebraCoaction) (μ : H →ₗ[k] k) (x : B →ₐ[k] K)
    (a : K ⊗[k] B) :
    Algebra.TensorProduct.lift (AlgHom.id K K) x (fun _ _ ↦ Commute.all _ _)
      ((P.reynolds μ).lTensor K a) = TensorProduct.rid k K (μ.lTensor K (hP.orbitMap x a)) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul c b =>
    rw [LinearMap.lTensor_tmul, Algebra.TensorProduct.lift_tmul, orbitMap_tmul, reynolds_apply]
    induction P.coact b using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, mul_add, ha, hb]
    | tmul b h => simp

/-- Closures of orbits with the same image in the quotient have a common point. -/
theorem exists_isOrbitLimit [IsAlgClosed K] [Algebra.FiniteType k B] (hP : P.IsAlgebraCoaction)
    {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) {x y : B →ₐ[k] K}
    (h : ∀ b ∈ P.invariants, x b = y b) :
    ∃ z, hP.IsOrbitLimit x z ∧ hP.IsOrbitLimit y z := by
  set I := RingHom.ker (hP.orbitMap x) ⊔ RingHom.ker (hP.orbitMap y)
  have hxy (a : K ⊗[k] B) :
      Algebra.TensorProduct.lift (AlgHom.id K K) x (fun _ _ ↦ Commute.all _ _)
        ((P.reynolds μ).lTensor K a) =
      Algebra.TensorProduct.lift (AlgHom.id K K) y (fun _ _ ↦ Commute.all _ _)
        ((P.reynolds μ).lTensor K a) := by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul c b => simp [h _ (P.reynolds_mem_invariants hμ b)]
  have hI : I ≠ ⊤ := fun htop ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Submodule.mem_sup.1 (htop ▸ Submodule.mem_top : (1 : K ⊗[k] B) ∈ I)
    have h₁ := hP.lift_lTensor_reynolds μ x 1
    rw [← hab, map_add, map_add, hxy b, hP.lift_lTensor_reynolds, hP.lift_lTensor_reynolds,
      RingHom.mem_ker.1 ha, RingHom.mem_ker.1 hb, hab, map_one] at h₁
    simp [Algebra.TensorProduct.one_def, hμ.map_one] at h₁
  have : Nontrivial ((K ⊗[k] B) ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have : Algebra.FiniteType K ((K ⊗[k] B) ⧸ I) :=
    .of_surjective (Ideal.Quotient.mkₐ K I) Ideal.Quotient.mk_surjective
  obtain ⟨p⟩ := LanglandsTheory.exists_algHom_of_finiteType (k := K) (B := (K ⊗[k] B) ⧸ I)
  let q := p.comp (Ideal.Quotient.mkₐ K I)
  let z : B →ₐ[k] K := (q.restrictScalars k).comp Algebra.TensorProduct.includeRight
  have hq : Algebra.TensorProduct.lift (AlgHom.id K K) z (fun _ _ ↦ Commute.all _ _) = q :=
    Algebra.TensorProduct.ext (by ext) (by ext; simp [z])
  have hqI (b : K ⊗[k] B) (hb : b ∈ I) : q b = 0 :=
    (congrArg p (Ideal.Quotient.eq_zero_iff_mem.2 hb)).trans (map_zero p)
  exact ⟨z, fun b hb ↦ by rw [hq, hqI b (Ideal.mem_sup_left hb)],
    fun b hb ↦ by rw [hq, hqI b (Ideal.mem_sup_right hb)]⟩

/-- A point of the closure of an orbit of a connected group is reached over an integral scheme: the
family `f` is `x g` on a non-empty open part and `z` at the point `t`. -/
theorem IsOrbitLimit.exists_family [Algebra.FiniteType k H] [IsAlgClosed K] [IsDomain (K ⊗[k] H)]
    {x z : B →ₐ[k] K} (h : hP.IsOrbitLimit x z) :
    ∃ (T : Type u) (_ : CommRing T) (_ : IsDomain T) (_ : Algebra k T) (_ : Algebra K T)
      (_ : IsScalarTower k K T) (f : B →ₐ[k] T) (t : T →ₐ[K] K) (s : T)
      (g : H →ₐ[k] Localization.Away s),
      s ≠ 0 ∧ (t.restrictScalars k).comp f = z ∧
        (IsScalarTower.toAlgHom k T (Localization.Away s)).comp f =
          (Algebra.TensorProduct.lift ((IsScalarTower.toAlgHom k K (Localization.Away s)).comp x) g
            fun _ _ ↦ Commute.all _ _).comp hP.algHom := by
  let I := RingHom.ker (hP.orbitMap x)
  obtain ⟨T, _, _, _, f, s, g, hf, hfin, hs, hg⟩ := exists_finite_algHom_away
    (Ideal.kerLiftAlg (hP.orbitMap x)) (Ideal.kerLiftAlg_injective (hP.orbitMap x))
  obtain ⟨t, ht⟩ := exists_algHom_comp_eq_of_isIntegral (f := f) (z := Ideal.Quotient.liftₐ I
    (Algebra.TensorProduct.lift (AlgHom.id K K) z fun _ _ ↦ Commute.all _ _) h) hfin.to_isIntegral
    (((RingHom.injective_iff_ker_eq_bot f).1 hf).trans_le bot_le)
  let : Algebra k T := Algebra.compHom T (algebraMap k K)
  have : IsScalarTower k K T := .of_algebraMap_eq fun _ ↦ rfl
  have hx : (g.restrictScalars k).comp (Algebra.TensorProduct.map x (AlgHom.id k H)) =
      Algebra.TensorProduct.lift ((IsScalarTower.toAlgHom k K (Localization.Away s)).comp x)
        ((g.restrictScalars k).comp Algebra.TensorProduct.includeRight)
        fun _ _ ↦ Commute.all _ _ :=
    Algebra.TensorProduct.ext (AlgHom.ext fun b ↦ by simpa using g.commutes (x b)) (by ext; simp)
  refine ⟨T, inferInstance, inferInstance, inferInstance, inferInstance, this,
    (f.restrictScalars k).comp (((Ideal.Quotient.mkₐ K I).restrictScalars k).comp
      Algebra.TensorProduct.includeRight), t, s,
    (g.restrictScalars k).comp Algebra.TensorProduct.includeRight, hs, AlgHom.ext fun b ↦ ?_, ?_⟩
  · exact (AlgHom.congr_fun ht (Ideal.Quotient.mk I (1 ⊗ₜ b))).trans
      ((Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) _ _).trans (one_mul _))
  · rw [← hx]
    refine AlgHom.ext fun b ↦ (hg (Ideal.Quotient.mk I (1 ⊗ₜ b))).symm.trans (congrArg g ?_)
    exact (hP.orbitMap_tmul x 1 b).trans (one_mul _)

end RightComodule.IsAlgebraCoaction
