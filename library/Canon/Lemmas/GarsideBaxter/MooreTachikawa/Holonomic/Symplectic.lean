/-
Cotangent bundles, slice bundles and symplectic spaces are holonomic.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Slice
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.OrbitTangent
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Interface

/-!
# Holonomic symplectic algebras

Where the Hamiltonian vectors span all tangent vectors at every point, an algebra is holonomic.
This is so for an affine space with a constant symplectic form and for the cotangent bundle of a
group, and it passes to the symplectic subvarieties that the tangent extensions of functions
describe, as the bundle of a slice.

## Main results

* `GarsideBaxter.MooreTachikawa.IsHolonomic.of_tangent`: symplectic subvarieties.
* `GarsideBaxter.MooreTachikawa.isHolonomic_cotangent`: the cotangent bundle of a group.
* `GarsideBaxter.MooreTachikawa.isHolonomic_sliceBundle`: the bundle of a slice.
-/

noncomputable section

open TensorProduct HopfAlgebra Coalgebra ComplexAlgebraicGroup

namespace GarsideBaxter.MooreTachikawa

/-- A quotient in which every function has a tangent extension is holonomic with the algebra. -/
theorem IsHolonomic.of_tangent {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    {P : PoissonAlgebra ℂ A} {Q : PoissonAlgebra ℂ B} (hP : IsHolonomic P) (π : A →ₐ[ℂ] B)
    (htan : ∀ z, ∃ a, π a = z ∧ ∀ b, π b = 0 → π (P.bracket a b) = 0)
    (hQ : ∀ a, (∀ b, π b = 0 → π (P.bracket a b) = 0) →
      ∀ b, π (P.bracket a b) = Q.bracket (π a) (π b)) :
    IsHolonomic Q := by
  intro K _ _ _ φ δ hδ hker
  let VP := Submodule.span K (Set.range fun h ↦ (φ.comp π).toLinearMap ∘ₗ P.bracket h)
  let VQ := Submodule.span K (Set.range fun h ↦ φ.toLinearMap ∘ₗ Q.bracket h)
  let back : (B →ₗ[ℂ] K) →ₗ[K] A →ₗ[ℂ] K :=
    { toFun := fun v ↦ v ∘ₗ π.toLinearMap, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  -- a Hamiltonian vector is one of the quotient up to one that vanishes on tangent extensions
  have hmem : back δ ∈ VP := hP K (φ.comp π) (back δ) (fun a b ↦ by simp [back, hδ (π a) (π b)])
    fun a ha ↦ hker _ ha
  obtain ⟨w, hw, hwδ⟩ : ∃ w ∈ VQ, ∀ a, (∀ b, π b = 0 → π (P.bracket a b) = 0) →
      back δ a = w (π a) := by
    generalize back δ = u at hmem ⊢
    induction hmem using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨h, rfl⟩ := hv
      refine ⟨_, Submodule.subset_span ⟨π h, rfl⟩, fun a ha ↦ ?_⟩
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply]
      rw [P.bracket_swap, map_neg, map_neg, hQ a ha h, Q.bracket_swap (π h), map_neg]
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨u', hu', hu⟩ := hu
      obtain ⟨v', hv', hv⟩ := hv
      exact ⟨u' + v', add_mem hu' hv', fun a ha ↦ by simp [hu a ha, hv a ha]⟩
    | smul t v _ hv =>
      obtain ⟨v', hv', hv⟩ := hv
      exact ⟨t • v', Submodule.smul_mem _ t hv', fun a ha ↦ by simp [hv a ha]⟩
  have key : δ = w := LinearMap.ext fun z ↦ by
    obtain ⟨a, rfl, ha⟩ := htan z
    exact hwδ a ha
  exact key ▸ hw

variable {G : ComplexAlgebraicGroup}

/-- At a point with values in a field the left-invariant derivatives of the functions on the
group take all the linear values on the Lie algebra. -/
theorem span_leftInvariant_eq_top {K : Type} [Field K] [Algebra ℂ K] (g : G.functions →ₐ[ℂ] K)
    {r : ℕ} (b : Module.Basis (Fin r) ℂ G.LieAlg) :
    Submodule.span K (Set.range fun f : G.functions ↦
      fun j ↦ g (PointDerivation.leftInvariant (b j) f)) = ⊤ := by
  classical
  by_contra hne
  obtain ⟨L, hL, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  refine hL (LinearMap.pi_ext fun j t ↦ ?_)
  let c : Fin r → K := fun j ↦ L (Pi.single j 1)
  suffices hc : ∀ j, c j = 0 by
    rw [show Pi.single j t = t • Pi.single j (1 : K) by simp [← Pi.single_smul], map_smul,
      show L (Pi.single j 1) = 0 from hc j, smul_zero, LinearMap.zero_apply]
  have hzero : ∀ f, ∑ j, c j * g (PointDerivation.leftInvariant (b j) f) = 0 := fun f ↦ by
    refine Eq.trans ?_ (hker (Submodule.subset_span ⟨f, rfl⟩) :)
    show _ = L fun j ↦ g (PointDerivation.leftInvariant (b j) f)
    conv_rhs => rw [pi_eq_sum_univ' (fun j ↦ g (PointDerivation.leftInvariant (b j) f)), map_sum]
    simp [c, mul_comm]
  -- translating back to the unit
  have hcounit : ∀ f, ∑ j, c j * algebraMap ℂ K (PointDerivation.toForm ℂ G.functions (b j) f) =
      0 := fun f ↦ by
    have hinv : ∀ (ξ : G.LieAlg), (LinearMap.mul' ℂ K ∘ₗ TensorProduct.map
        (g.toLinearMap ∘ₗ antipode ℂ) (g.toLinearMap ∘ₗ
          (PointDerivation.leftInvariant ξ).toLinearMap)) (comul f) =
        algebraMap ℂ K (PointDerivation.toForm ℂ G.functions ξ f) := fun ξ ↦
      congrArg (fun u : WithConv (G.functions →ₗ[ℂ] K) ↦ u.ofConv f)
        ((congrArg _ (toConv_leftInvariant g ξ)).trans <| (mul_assoc _ _ _).symm.trans <|
          (congrArg (· * _) (toConv_comp_antipode_mul g).1).trans (one_mul _))
    simp only [← hinv, LinearMap.comp_apply]
    induction comul (R := ℂ) f using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, mul_add, Finset.sum_add_distrib, hu, hv, add_zero]
    | tmul u v =>
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, Derivation.coeFn_coe]
      rw [Finset.sum_congr rfl fun j _ ↦ mul_left_comm (c j) _ _, ← Finset.mul_sum, hzero, mul_zero]
  intro j
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun φ ↦ ?_
  have hli := b.linearIndependent
  rw [Fintype.linearIndependent_iff] at hli
  refine hli (fun j ↦ φ (c j)) (PointDerivation.ext fun f ↦ ?_) j
  have h := congrArg φ (hcounit f)
  rw [map_sum, map_zero] at h
  simp only [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul] at h
  simpa [mul_comm] using h

/-- The cotangent bundle of a group is holonomic. -/
theorem isHolonomic_cotangent
    {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G))}
    {e : G.CotangentFunctions ≃ₐ[ℂ] T.carrier} (hT : T.IsCotangentTrivialization e) :
    IsHolonomic T.poisson := by
  classical
  intro K _ _ _ φ δ hδ _
  let base : G.functions →ₐ[ℂ] T.carrier :=
    e.toAlgHom.comp Algebra.TensorProduct.includeLeft
  let g : G.functions →ₐ[ℂ] K := φ.comp base
  let H : T.carrier → T.carrier →ₗ[ℂ] K := fun h ↦ φ.toLinearMap ∘ₗ T.poisson.bracket h
  let V := Submodule.span K (Set.range H)
  have hgen : Algebra.adjoin ℂ (Set.range (fun f ↦ e (baseFunction f)) ∪
      Set.range (fun η ↦ e (fibreFunction η))) = ⊤ := by
    rw [show Set.range (fun f ↦ e (baseFunction f)) ∪ Set.range (fun η ↦ e (fibreFunction η)) =
        e.toAlgHom '' (Set.range (baseFunction (G := G)) ∪ Set.range (fibreFunction (G := G))) by
      rw [Set.image_union, ← Set.range_comp, ← Set.range_comp]; rfl,
      Algebra.adjoin_image, adjoin_cotangentFunctions, Algebra.map_top]
    exact (AlgHom.range_eq_top _).mpr e.surjective
  -- on the group a tangent vector is Hamiltonian
  obtain ⟨r, ξ, c, hc⟩ := exists_leftInvariant_combination g (δ ∘ₗ base.toLinearMap)
    fun x y ↦ by simpa [g] using hδ (base x) (base y)
  let δ' : T.carrier →ₗ[ℂ] K := δ + ∑ j, c j • H (e (fibreFunction (ξ j)))
  suffices hδ'V : δ' ∈ V by
    rw [show δ = δ' - ∑ j, c j • H (e (fibreFunction (ξ j))) by simp [δ']]
    exact V.sub_mem hδ'V (V.sum_mem fun j _ ↦ V.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩))
  have hfb : ∀ η f, H (e (fibreFunction η)) (e (baseFunction f)) =
      -g (PointDerivation.leftInvariant η f) := fun η f ↦ by
    simp only [H, LinearMap.comp_apply, hT.bracket_fibre_base, AlgHom.toLinearMap_apply, map_neg]
    rfl
  have hδ'base : ∀ f, δ' (e (baseFunction f)) = 0 := fun f ↦ by
    simp only [δ', LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, hfb,
      smul_eq_mul, mul_neg, Finset.sum_neg_distrib, ← hc]
    exact add_neg_cancel (δ (e (baseFunction f)))
  -- along the fibre it is one of a function on the group
  let b := Module.finBasis ℂ G.LieAlg
  have hu : (fun j ↦ δ' (e (fibreFunction (b j)))) ∈ Submodule.span K (Set.range fun f :
      G.functions ↦ fun j ↦ g (PointDerivation.leftInvariant (b j) f)) :=
    (span_leftInvariant_eq_top g b).symm ▸ Submodule.mem_top
  obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hu
  let w : T.carrier →ₗ[ℂ] K := d.sum fun f t ↦ t • H (e (baseFunction f))
  have hbf : ∀ f η, H (e (baseFunction f)) (e (fibreFunction η)) =
      g (PointDerivation.leftInvariant η f) := fun f η ↦ by
    have := hfb η f
    simp only [H, LinearMap.comp_apply, AlgHom.toLinearMap_apply] at this ⊢
    rw [T.poisson.bracket_swap, map_neg, this, neg_neg]
  have hwb : ∀ f, w (e (baseFunction f)) = 0 := fun f ↦ by
    simp [w, H, hT.bracket_base, Finsupp.sum]
  have hwf : ∀ η, w (e (fibreFunction η)) = δ' (e (fibreFunction η)) := by
    let W : (T.carrier →ₗ[ℂ] K) → G.LieAlg →ₗ[ℂ] K := fun u ↦
      u ∘ₗ e.toLinearMap ∘ₗ
        TensorProduct.mk ℂ G.functions (SymmetricAlgebra ℂ G.LieAlg) 1 ∘ₗ
          SymmetricAlgebra.ι ℂ G.LieAlg
    refine fun η ↦ LinearMap.congr_fun (show W w = W δ' from b.ext fun j ↦ ?_) η
    refine Eq.trans ?_ (congrFun hd j)
    show w (e (fibreFunction (b j))) = _
    simp [w, Finsupp.sum, hbf, Finset.sum_apply]
  have hwV : w ∈ V := V.sum_mem fun f _ ↦ V.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)
  have htanV : ∀ u ∈ V, IsTangentAt φ u := fun u ↦ isTangentAt_of_mem_span
  have htanδ' : IsTangentAt φ δ' := fun x y ↦ by
    have hS := htanV _ (V.sum_mem (t := Finset.univ) fun j _ ↦
      V.smul_mem (c j) (Submodule.subset_span ⟨e (fibreFunction (ξ j)), rfl⟩)) x y
    simp only [δ', LinearMap.add_apply, hδ x y]
    linear_combination hS
  rw [htanδ'.eq_of_adjoin (htanV w hwV) hgen]
  · exact hwV
  · rintro _ (⟨f, rfl⟩ | ⟨η, rfl⟩)
    · exact (hδ'base f).trans (hwb f).symm
    · exact (hwf η).symm

/-- The bundle of a slice is holonomic. -/
theorem isHolonomic_sliceBundle {S : Set (Module.Dual ℂ (PointDerivation ℂ G.functions))}
    {Z : HamiltonianAlgebra fun _ : Unit ↦ G} (hZ : HamiltonianAlgebra.IsSliceBundle S Z) :
    IsHolonomic Z.poisson :=
  let ⟨_, _, _, π, hT, _, _, htan, hQ, _, _⟩ := isSliceBundle_iff.1 hZ
  (isHolonomic_cotangent hT).of_tangent π htan hQ

end GarsideBaxter.MooreTachikawa
