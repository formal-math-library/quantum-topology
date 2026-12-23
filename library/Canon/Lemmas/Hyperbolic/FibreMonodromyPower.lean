/-
The powers of the monodromy in the group of a hyperbolic mapping torus.
-/
import Canon.Lemmas.Hyperbolic.FibreMonodromy
import Canon.Lemmas.Topology.MappingTorus.Quotient

/-!
# The monodromy is independent of the fibre

In a complete hyperbolic structure of a mapping torus the isometry that induces the monodromy on
the holonomy of the fibre has no power, other than the zeroth, in the image of that holonomy:
the mapping torus has a degree over the circle, which vanishes on the loops of the fibre and is
`-1` on the loop that induces the monodromy.

* `Hyperbolic.IsHolonomyAlong.pslIsometry_mem`: the values of the holonomy along the fibre lie
  in the group of the structure.
* `Hyperbolic.exists_degree`: the holonomy on all loops is injective and there is a
  degree homomorphism.
* `Hyperbolic.IsHolonomyAlong.exists_monodromy_conj_infinite`: the statement above.
-/

open Filter Topology

noncomputable section

universe u

namespace Hyperbolic

variable {S : Type u} [TopologicalSpace S] {φ : S ≃ₜ S}

/-- The values of the holonomy along the fibre lie in the group of the structure. -/
theorem IsHolonomyAlong.pslIsometry_mem {K : CompleteStructure (MappingTorusB φ)} {x₀ : S}
    {q₀ : UpperHalfSpace}
    {r : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : IsHolonomyAlong K q₀ r) (c : FundamentalGroup S x₀) : pslIsometry (r c) ∈ K.Γ := by
  induction c using Quotient.inductionOn with
  | h γ => exact (h.2 γ).1

/-- A homomorphism on the loops of the mapping torus that sends each loop to the inverse of the
deck transformation of its lift is injective. -/
theorem injective_of_lift_end {K : CompleteStructure (MappingTorusB φ)} {x₀ : S}
    {q₀ : UpperHalfSpace} (hq : K.proj q₀ = fibreInclusion φ x₀)
    {R : FundamentalGroup (MappingTorusB φ) (fibreInclusion φ x₀) →*
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hR : ∀ u : Path (fibreInclusion φ x₀) (fibreInclusion φ x₀),
      pslIsometry (R (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk u))) ∈ K.Γ ∧
      ∀ L : C(unitInterval, UpperHalfSpace), L 0 = q₀ → (∀ t, K.proj (L t) = u t) →
        L 1 = (pslIsometry (R (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk u))))⁻¹ q₀) :
    Function.Injective R := by
  refine (injective_iff_map_eq_one R).2 fun g hg => ?_
  induction g using Quotient.inductionOn with
  | h u =>
    have hp := K.proj_isQuotientCoveringMap
    have h0 : u.toContinuousMap 0 = K.proj q₀ := u.source.trans hq.symm
    set L := hp.isCoveringMap.liftPath u.toContinuousMap q₀ h0
    have hL0 : L 0 = q₀ := hp.isCoveringMap.liftPath_zero _ _ h0
    have hL : ∀ t, K.proj (L t) = u t := fun t =>
      congrFun (hp.isCoveringMap.liftPath_lifts _ _ h0) t
    have h1 := (hR u).2 L hL0 hL
    rw [show R (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk u)) = 1 from hg,
      map_one pslIsometry, inv_one] at h1
    have hend : K.proj (L 1) = fibreInclusion φ x₀ := by rw [hL, u.target]
    refine hp.fundamentalGroupToMulOpposite_injective ⟨q₀, hq⟩
      (Eq.trans ?_ (map_one (hp.fundamentalGroupToMulOpposite ⟨q₀, hq⟩)).symm)
    refine IsQuotientCoveringMap.fundamentalGroupToMulOpposite_eq_one_iff _ |>.2 ?_
    refine (hp.isCoveringMap.monodromy_eq_of_map_eq (ey := ⟨L 1, hend⟩)
      (Path.Homotopic.Quotient.mk (⟨L, hL0, rfl⟩ : Path q₀ (L 1))) ?_).trans (Subtype.ext ?_)
    · exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hL))
    · exact h1

/-- The degree over the circle: a homomorphism on the loops of the mapping torus that vanishes on
the loops of the fibre and is `-1` on each loop that comes down from the base point and follows a
path of the fibre. -/
theorem exists_degree (φ : S ≃ₜ S) (x₀ : S) :
    ∃ f : FundamentalGroup (MappingTorusB φ) (fibreInclusion φ x₀) →* Multiplicative ℤ,
      (∀ c, f (FundamentalGroup.map (fibreInclusion φ) x₀ c) = 1) ∧
      ∀ δ : Path (φ x₀) x₀, f (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (((upwardHomotopy φ).evalAt x₀).symm.trans (δ.map (fibreInclusion φ).continuous)))) =
        Multiplicative.ofAdd (-1 : ℤ) := by
  let _ := MappingTorusB.shiftAction φ
  have hq : IsAddQuotientCoveringMap (MappingTorusB.mk φ) ℤ :=
    (MappingTorusB.isPresentation_mk φ).isAddQuotientCoveringMap
  let e : MappingTorusB.mk φ ⁻¹' {fibreInclusion φ x₀} := ⟨(x₀, 0), rfl⟩
  refine ⟨(MulOpposite.opMulEquiv (M := Multiplicative ℤ)).symm.toMonoidHom.comp
    (hq.fundamentalGroupToMulOpposite e), fun c => ?_, fun δ => ?_⟩
  · induction c using Quotient.inductionOn with
    | h γ =>
      have h1 : hq.fundamentalGroupToMulOpposite e (FundamentalGroup.map (fibreInclusion φ) x₀
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) = 1 := by
        refine hq.fundamentalGroupToMulOpposite_eq_one_iff.2 ?_
        exact hq.isCoveringMap.monodromy_eq_of_map_eq (ey := e) (Path.Homotopic.Quotient.mk
          (γ.map (f := fun x : S => (x, (0 : ℝ))) (by fun_prop))) rfl
      rw [MonoidHom.comp_apply]
      exact (congrArg _ h1).trans (map_one _)
  · set w := ((upwardHomotopy φ).evalAt x₀).symm.trans (δ.map (fibreInclusion φ).continuous)
    let P₁ : Path ((x₀, 0) : S × ℝ) (x₀, -1) :=
      { toFun := fun t => (x₀, -(t : ℝ))
        source' := by simp
        target' := by simp }
    let P₂ : Path ((x₀, -1) : S × ℝ) (φ.symm x₀, -1) :=
      { toFun := fun t => (φ.symm (δ t), -1)
        source' := by simp
        target' := by simp }
    have hend : MappingTorusB.mk φ (φ.symm x₀, -1) = fibreInclusion φ x₀ := by
      rw [← MappingTorusB.mk_apply_add_one φ, Homeomorph.apply_symm_apply]
      show MappingTorusB.mk φ (x₀, (-1 : ℝ) + 1) = MappingTorusB.mk φ (x₀, 0)
      rw [neg_add_cancel]
    have h1 : hq.fundamentalGroupToMulOpposite e
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk w)) =
        MulOpposite.op (Multiplicative.ofAdd (-1 : ℤ)) := by
      refine hq.fundamentalGroupToMulOpposite_apply_eq_Iff.2 ?_
      refine Eq.trans ?_ (congrArg Subtype.val (hq.isCoveringMap.monodromy_eq_of_map_eq
        (ey := ⟨_, hend⟩) (Path.Homotopic.Quotient.mk (P₁.trans P₂)) ?_)).symm
      · show MappingTorusB.shift φ (-1) (x₀, 0) = (φ.symm x₀, -1)
        rw [MappingTorusB.shift_apply, zpow_neg_one, Int.cast_neg, Int.cast_one, zero_add]
        rfl
      · refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
        show MappingTorusB.mk φ ((P₁.trans P₂) t) = w t
        simp only [w, Path.trans_apply]
        split_ifs with ht
        · show MappingTorusB.mk φ (x₀, -(2 * (t : ℝ))) =
            MappingTorusB.mk φ (φ x₀, 1 - 2 * (t : ℝ))
          rw [← MappingTorusB.mk_apply_add_one φ x₀, sub_eq_neg_add]
        · show MappingTorusB.mk φ (φ.symm (δ _), -1) = MappingTorusB.mk φ (δ _, 0)
          rw [← MappingTorusB.mk_apply_add_one φ, Homeomorph.apply_symm_apply, neg_add_cancel]
    rw [MonoidHom.comp_apply]
    exact congrArg (MulOpposite.opMulEquiv (M := Multiplicative ℤ)).symm h1

/-- The holonomy along the fibre composed with the automorphism induced by the monodromy is
conjugate to the holonomy by an element `A` of the group of the structure, and no power of `A`
other than the zeroth is in the image of the holonomy. -/
theorem IsHolonomyAlong.exists_monodromy_conj_infinite {K : CompleteStructure (MappingTorusB φ)}
    (hK : K.Γ ≤ orientationPreserving) {x₀ : S} {q₀ : UpperHalfSpace}
    {r : FundamentalGroup S x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : IsHolonomyAlong K q₀ r) (δ : Path (φ x₀) x₀) :
    ∃ A, pslIsometry A ∈ K.Γ ∧
      (∀ c, r (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
        (FundamentalGroup.map (φ : C(S, S)) x₀ c)) = A * r c * A⁻¹) ∧
      ∀ (m : ℤ) (c : FundamentalGroup S x₀), A ^ m = r c → m = 0 ∧ c = 1 := by
  obtain ⟨R, hR, hloop⟩ := exists_loopHolonomy K hK h.1
  refine ⟨_, (hloop _).1, h.monodromy_loop hR δ, fun m c hm => ?_⟩
  rw [h.unique hR, ← map_zpow] at hm
  have h1 := injective_of_lift_end h.1 hloop hm
  obtain ⟨f, hf, hfδ⟩ := exists_degree φ x₀
  have h2 := congrArg f h1
  rw [map_zpow, hfδ, hf, ← ofAdd_zsmul] at h2
  have hm0 : m = 0 := by
    have h3 : m • (-1 : ℤ) = 0 := Multiplicative.ofAdd.injective h2
    simpa using h3
  subst hm0
  refine ⟨rfl, hR.injective (((map_one _).trans ?_).symm)⟩
  rw [MonoidHom.comp_apply, ← h1, zpow_zero, map_one]

end Hyperbolic

end
