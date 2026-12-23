/-
The obstructions to extend stable maps to the deformations of their domains are natural.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.DomainObstruction
import Canon.Lemmas.GromovWitten.VirtualClass.MarkValue

/-!
# Obstructions to extend stable maps, as a homomorphism

The obstructions to extend a stable map to the deformations of its domain are given by the values of
regular differentials on tangent vectors at the ends of covers.  So they respect the torus, the
isomorphisms of stable maps and limits.

## Main result

* `GromovWitten.FixedMaps.isHom_domainObstruction`
-/

open Filter Function Set Topology RiemannSurface StableMappingClass.Moduli
  GromovWitten.TorusKnotBrane Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

variable (Γ m) in
/-- **The obstruction to extend a stable map to a deformation of its domain** respects the torus,
the isomorphisms of stable maps and limits. -/
theorem isHom_domainObstruction (t : ℂ) : (NaturalRepresentation.movingDeformations Γ m t).IsHom
    (.obstructions Γ m t t 2) (domainObstruction t) := by
  have h1 (A : AssembledMap Γ m) (s : CurveEnd Γ m) x : A.isAssembly.endVector s
      (deformationAction ⟨A.torusField t, (A.isRotation t).mem⟩ x) =
        endWeight Γ t s.1 * A.isAssembly.endVector s x :=
    congrFun (A.isAssembly.defCoordinates_deformationAction (A.isRotation t) x) ⟨false, s, ()⟩
  have hf := domainObstruction_apply (Γ := Γ) (m := m) t
  refine ⟨fun A x => LinearMap.ext fun θ => ?_, fun {A A'} I x => LinearMap.ext fun θ => ?_,
    fun {A D h} H x x₀ hx ψ hψ θ θ₀ hθ => ?_⟩
  · refine (hf A _ θ).trans (Eq.trans ?_ (congrArg Neg.neg (hf A x _)).symm)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : (Γ.degree s.1.1 : ℕ) = 1
    · have h2 (E : OpenPartialHomeomorph _ ℂ) (y) : coefficient E y (A.isAssembly.regularEquiv
          (formAction A.map.mdifferentiable A.map.toFun_node (A.isTorusField t) (-t) (-2) θ)
            ⟨_, s.2⟩).1 = frameWeight t (-t) (-2) s.1.2 *
              coefficient E y (A.isAssembly.regularEquiv θ ⟨_, s.2⟩).1 := by
        rw [← isRight_slotVertex (Γ := Γ) (m := m)]
        exact (congrArg (fun ω : regularOneForms _ => coefficient E y ω.1)
          (A.isAssembly.regularCoordinates_formAction (.inr (by norm_num)) (A.isTorusField t)
            (A.isRotation t).eq_zero (-t) θ ⟨_, s.2⟩)).trans (map_smul _ _ _)
      refine (congrArg (fun u => endDerivative Γ s.1 * (u * _)) (h1 A s x.1)).trans (Eq.trans ?_
        (congrArg (fun u => -(endDerivative Γ s.1 * (A.isAssembly.endVector s x.1 * u)))
          (h2 _ _)).symm)
      rw [endWeight, hs, frameWeight]
      split_ifs <;> push_cast <;> ring
    · rw [endDerivative, if_neg hs, zero_mul, zero_mul, neg_zero]
  · refine (hf A' _ θ).trans (Eq.trans ?_ (hf A x _).symm)
    refine Finset.sum_congr rfl fun s _ => congrArg _ ?_
    obtain rfl | ht := eq_or_ne t 0
    · have h2 (A : AssembledMap Γ m) (x : LinearMap.range (deformationAction
          ⟨A.torusField 0, (A.isRotation 0).mem⟩)) : A.isAssembly.endVector s x.1 = 0 := by
        obtain ⟨_, y, rfl⟩ := x
        rw [h1, endWeight, neg_zero, ite_self, zero_div, zero_mul]
      exact (mul_eq_zero_of_left (h2 A' _) _).trans (mul_eq_zero_of_left (h2 A x) _).symm
    · have h2 := congrFun (A.isAssembly.defEquiv_map A'.isAssembly ht (A.isRotation t)
        (A'.isRotation t) I.isIso I.isNodalIso I.domain_curve I.domain_cover (x := x)
          (x' := (NaturalRepresentation.movingDeformations Γ m t).map I x) rfl) ⟨false, s, ()⟩
      have h3 := A.isAssembly.regularCoordinates_pullForms A'.isAssembly (.inr (by norm_num))
        I.isIso (v := ⟨_, s.2⟩) (I.isNodalIso _) (I.domain_curve _ s.2) θ
      exact (congrArg₂ (fun u (ω : regularOneForms (A'.part _).node) => u * coefficient _ _ ω.1) h2
        h3.symm).trans (mul_coefficient_regularMap (I.isNodalIso _) _ _)
  · refine (Tendsto.congr (fun k => (hf (D (ψ k)) (x (ψ k)) (θ k)).symm) ?_).trans_eq
      (congrArg 𝓝 (hf A x₀ θ₀).symm)
    exact tendsto_finsetSum _ fun s _ => (tendsto_mul_coefficient ((H _).comp hψ)
      ((hx.1 s).comp hψ) ((tendsToLineForm_iff_of_neg (by norm_num) fun v _ => (H v).comp hψ).1 hθ
        ⟨_, s.2⟩)).const_mul _

end GromovWitten.FixedMaps
