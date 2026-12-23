import Canon.Lemmas.LanglandsSpectral.LS.ParabolicOfOrbit

/-!
# Orbit functions and their equations over algebras

The orbit functions of a linear form are an equivariant map from the Lie algebra to the functions
on the group, so a point of the group with values in an algebra translates linear forms with
values in it.  The vectors whose orbit functions vanish on a subgroup are kept by that subgroup.
The rank of the bracket with a vector is read on a determinant, which compares the ranks of two
nilpotent vectors as soon as a point over some algebra moves one of them into the weights at least
two of the other.

## Main results

* `LanglandsSpectral.comul_orbitFunction`: equivariance.
* `LanglandsSpectral.lift_map_coact_eq_zero`: the equations are kept by the subgroup.
* `LanglandsSpectral.exists_det_traceForm`: the rank as a determinant.
* `LanglandsSpectral.exists_adjoint_eq_of_point`: comparison of two orbits.
-/

noncomputable section

open Coalgebra WithConv HopfAlgebra Module
open scoped TensorProduct

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

namespace LanglandsSpectral

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- The orbit functions are equivariant. -/
theorem comul_orbitFunction (l : Dual k (PointDerivation k H)) (η : PointDerivation k H) :
    comul (R := k) (orbitFunction k H l η) =
      (orbitFunction k H l).rTensor H (show PointDerivation k H ⊗[k] H from
        (adjointComodule k H).toRightComodule.coact η) := by
  let ρ : PointDerivation k H →ₗ[k] PointDerivation k H ⊗[k] H :=
    (adjointComodule k H).toRightComodule.coact
  have h1 : ∀ z : PointDerivation k H ⊗[k] H, comul (R := k)
      (TensorProduct.lid k H (l.rTensor H z)) = (TensorProduct.lid k (H ⊗[k] H))
        (l.rTensor (H ⊗[k] H) ((comul (R := k) (A := H)).lTensor _ z)) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => simp
  have h2 : ∀ z : (PointDerivation k H ⊗[k] H) ⊗[k] H, (TensorProduct.lid k (H ⊗[k] H))
      (l.rTensor (H ⊗[k] H) (TensorProduct.assoc k _ H H z)) =
        ((TensorProduct.lid k H).toLinearMap ∘ₗ l.rTensor H).rTensor H z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      induction a using TensorProduct.induction_on with
      | zero => simp
      | add a a' ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
      | tmul a a' => simp [TensorProduct.smul_tmul']
  calc comul (R := k) (orbitFunction k H l η)
      = (TensorProduct.lid k (H ⊗[k] H))
          (l.rTensor (H ⊗[k] H) ((comul (R := k) (A := H)).lTensor _ (ρ η))) := h1 _
    _ = ((TensorProduct.lid k H).toLinearMap ∘ₗ l.rTensor H).rTensor H (ρ.rTensor H (ρ η)) := by
      rw [← h2]
      exact congrArg (fun z => (TensorProduct.lid k (H ⊗[k] H)) (l.rTensor (H ⊗[k] H) z))
        ((adjointComodule k H).toRightComodule.assoc_rTensor_coact η).symm
    _ = (orbitFunction k H l).rTensor H (ρ η) :=
      (LinearMap.rTensor_comp_apply H _ ρ (ρ η)).symm

/-- At the unit an orbit function takes the value of the form. -/
theorem counit_orbitFunction (l : Dual k (PointDerivation k H)) (η : PointDerivation k H) :
    counit (R := k) (orbitFunction k H l η) = l η :=
  (apply_orbitFunction l 1 η).trans (congrArg l (DFunLike.congr_fun
    (map_one (adjointComodule k H).toRightComodule.convAction) η))

variable {T : Type w} [CommRing T] [Algebra k T]

/-- A product of points at an orbit function. -/
theorem mul_apply_orbitFunction (l : Dual k (PointDerivation k H))
    (g h : WithConv (H →ₐ[k] T)) (η : PointDerivation k H) :
    (g * h).ofConv (orbitFunction k H l η) = TensorProduct.lift ((LinearMap.mul k T).compl₁₂
      (g.ofConv.toLinearMap ∘ₗ orbitFunction k H l) h.ofConv.toLinearMap)
      (show PointDerivation k H ⊗[k] H from
        (adjointComodule k H).toRightComodule.coact η) := by
  rw [AlgHom.convMul_apply, comul_orbitFunction]
  generalize (show PointDerivation k H ⊗[k] H from
    (adjointComodule k H).toRightComodule.coact η) = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a b => simp

variable {H' : Type u} [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H')

/-- The vectors whose orbit functions vanish on a subgroup pair to zero with the form. -/
theorem apply_eq_zero_of_map_orbitFunction {l : Dual k (PointDerivation k H)}
    {η : PointDerivation k H} (hη : π (orbitFunction k H l η) = 0) : l η = 0 := by
  rw [← counit_orbitFunction l η, ← CoalgHomClass.counit_comp_apply π, hη, map_zero]

/-- **The equations are kept by the subgroup**: a linear form with values in an algebra that
kills the vectors whose orbit functions vanish on the subgroup still does so after translation by
one of its points. -/
theorem lift_map_coact_eq_zero (l : Dual k (PointDerivation k H))
    {χ : PointDerivation k H →ₗ[k] T}
    (hχ : ∀ η, π (orbitFunction k H l η) = 0 → χ η = 0) (u : H' →ₐ[k] T)
    {η : PointDerivation k H} (hη : π (orbitFunction k H l η) = 0) :
    TensorProduct.lift ((LinearMap.mul k T).compl₁₂ χ (u.comp (π : H →ₐ[k] H')).toLinearMap)
      (show PointDerivation k H ⊗[k] H from
        (adjointComodule k H).toRightComodule.coact η) = 0 := by
  let π₀ : H →ₗ[k] H' := (π : H →ₐ[k] H').toLinearMap
  let o : PointDerivation k H →ₗ[k] H' := π₀ ∘ₗ orbitFunction k H l
  let z : PointDerivation k H ⊗[k] H := (adjointComodule k H).toRightComodule.coact η
  have hz : o.rTensor H' (π₀.lTensor _ z) = 0 := by
    have h : TensorProduct.map π₀ π₀ (comul (R := k) (orbitFunction k H l η)) = 0 :=
      (CoalgHomClass.map_comp_comul_apply π _).trans (by rw [hη, map_zero])
    rw [comul_orbitFunction] at h
    rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor]
    exact (DFunLike.congr_fun (TensorProduct.map_comp π₀ π₀ (orbitFunction k H l) LinearMap.id)
      z).trans h
  have hex := (Module.Flat.rTensor_exact H' (o.exact_subtype_ker_map) (π₀.lTensor _ z)).1 hz
  obtain ⟨y, hy⟩ := hex
  change TensorProduct.lift ((LinearMap.mul k T).compl₁₂ χ (u.toLinearMap ∘ₗ π₀)) z = 0
  have hfac : ∀ x : PointDerivation k H ⊗[k] H,
      TensorProduct.lift ((LinearMap.mul k T).compl₁₂ χ (u.toLinearMap ∘ₗ π₀)) x =
        TensorProduct.lift ((LinearMap.mul k T).compl₁₂ χ u.toLinearMap)
          (π₀.lTensor _ x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => simp
  rw [hfac, ← hy]
  clear hy
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  | tmul a b => simp [hχ _ (show π (orbitFunction k H l a) = 0 from a.2)]

variable [IsAlgClosed k] [CharZero k] {M : FDComod k H}
  (hnd : (LieModule.traceForm k (PointDerivation k H) M).Nondegenerate)

include hnd in
omit [IsAlgClosed k] [CharZero k] in
/-- **The rank of the bracket as a determinant.** -/
theorem exists_det_traceForm (v : PointDerivation k H) :
    ∃ ω : Fin (finrank k (LinearMap.range (LieAlgebra.ad k (PointDerivation k H) v))) →
        Fin (finrank k (LinearMap.range (LieAlgebra.ad k (PointDerivation k H) v))) →
          PointDerivation k H,
      (Matrix.of fun i j =>
          LieModule.traceForm k (PointDerivation k H) M v (ω i j)).det = 1 ∧
        ∀ y : PointDerivation k H,
          finrank k (LinearMap.range (LieAlgebra.ad k (PointDerivation k H) y)) <
              finrank k (LinearMap.range (LieAlgebra.ad k (PointDerivation k H) v)) →
            (Matrix.of fun i j =>
              LieModule.traceForm k (PointDerivation k H) M y (ω i j)).det = 0 := by
  classical
  set B := LieModule.traceForm k (PointDerivation k H) M with hB
  let ad := LieAlgebra.ad k (PointDerivation k H)
  let n := finrank k (LinearMap.range (ad v))
  let r := Module.finBasis k (LinearMap.range (ad v))
  choose f hf using fun i => (r i).2
  obtain ⟨G, hG⟩ := (r.equivFun : LinearMap.range (ad v) →ₗ[k] Fin n → k).exists_extend
  -- the entries are linear in the vector, hence given by the form
  have hω : ∀ i j, ∃ ω : PointDerivation k H, ∀ y, B y ω = G ⁅y, f j⁆ i := fun i j => by
    let l : Dual k (PointDerivation k H) :=
      LinearMap.proj i ∘ₗ G ∘ₗ (LinearMap.applyₗ (f j)) ∘ₗ ad.toLinearMap
    obtain ⟨ω, hω⟩ := (LinearMap.BilinForm.toDual B hnd).surjective l
    refine ⟨ω, fun y => ?_⟩
    rw [hB, LieModule.traceForm_comm]
    exact (LinearMap.BilinForm.toDual_def hnd (m := ω) (n := y)).symm.trans
      (LinearMap.congr_fun hω y)
  choose ω hω using hω
  refine ⟨ω, ?_, fun y hy => ?_⟩
  · convert Matrix.det_one (R := k) (n := Fin n) using 2
    ext i j
    rw [Matrix.of_apply, hω, show ⁅v, f j⁆ = ((r j : LinearMap.range (ad v)) :
        PointDerivation k H) from hf j,
      show G (r j : PointDerivation k H) = r.equivFun (r j) from LinearMap.congr_fun hG (r j),
      Matrix.one_apply]
    simp [eq_comm]
  · let F : (Fin n → k) →ₗ[k] PointDerivation k H := Fintype.linearCombination k f
    have hmat : (Matrix.of fun i j => B y (ω i j)) = LinearMap.toMatrix' (G ∘ₗ ad y ∘ₗ F) := by
      ext i j
      rw [Matrix.of_apply, hω, LinearMap.toMatrix'_apply]
      refine congrArg (fun z => G ⁅y, z⁆ i) ?_
      simp [F, Fintype.linearCombination_apply]
    by_contra hdet
    rw [hmat] at hdet
    have hsurj : Function.Surjective (G ∘ₗ ad y ∘ₗ F) := by
      have hu := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
      intro x
      obtain ⟨z, hz⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hu x
      exact ⟨z, (LinearMap.toMatrix'_mulVec _ _).symm.trans hz⟩
    have hle : n ≤ finrank k (LinearMap.range (ad y)) := by
      have h1 : (⊤ : Submodule k (Fin n → k)) ≤ (LinearMap.range (ad y)).map G := fun x _ => by
        obtain ⟨z, hz⟩ := hsurj x
        exact ⟨ad y (F z), ⟨_, rfl⟩, hz⟩
      have h2 := (Submodule.finrank_mono h1).trans (Submodule.finrank_map_le G _)
      rwa [finrank_top, Module.finrank_fin_fun] at h2
    exact absurd hy (not_lt.2 hle)

/-- A determinant of orbit functions of a form vanishes if it does so on the orbit. -/
theorem det_orbitFunction_eq_zero {e : PointDerivation k H} {n : ℕ}
    {ω : Fin n → Fin n → PointDerivation k H}
    (hω : ∀ y : PointDerivation k H,
      finrank k (LinearMap.range (LieAlgebra.ad k (PointDerivation k H) y)) < n →
        (Matrix.of fun i j => LieModule.traceForm k (PointDerivation k H) M y (ω i j)).det = 0)
    (he : finrank k (LinearMap.range (LieAlgebra.ad k (PointDerivation k H) e)) < n) :
    (Matrix.of fun i j => orbitFunction k H
      (LieModule.traceForm k (PointDerivation k H) M e) (ω i j)).det = 0 := by
  have := isReduced_of_charZero (k := k) (H := H)
  refine OpenOrbit.eq_zero_of_forall_point (k := k) _ fun g => ?_
  rw [AlgHom.map_det]
  rw [← finrank_range_ad_adjoint (toConv g)⁻¹ e] at he
  refine Eq.trans ?_ (hω _ he)
  congr 1
  ext i j
  rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply]
  refine (point_orbitFunction (LieModule.traceForm k (PointDerivation k H) M e) (toConv g)
    (ω i j)).trans ?_
  conv_lhs => rw [← Representation.self_inv_apply (lieAdjointRepresentation k H) (toConv g) e]
  exact traceForm_lieAdjointRepresentation M (toConv g) _ _

include hnd in
/-- **Comparison of two orbits**: a point over an algebra at which the orbit functions of `e`
satisfy the equations of `e'` makes the rank of `e` at most that of `e'`, with equality only for
conjugate vectors. -/
theorem exists_adjoint_eq_of_point {e e' f' : PointDerivation k H}
    (he' : e' ∈ nilpotentCone k H) (hf' : ⁅⁅e', f'⁆, e'⁆ = (2 : k) • e') [Nontrivial T]
    (g : H →ₐ[k] T)
    (hg : ∀ η ∈ (LieModule.traceForm k (PointDerivation k H) M).orthogonal
      (weightAtLeast k ⁅e', f'⁆ 2),
        g (orbitFunction k H (LieModule.traceForm k (PointDerivation k H) M e) η) = 0) :
    finrank k (LinearMap.range (LieAlgebra.ad k (PointDerivation k H) e)) ≤
        finrank k (LinearMap.range (LieAlgebra.ad k (PointDerivation k H) e')) ∧
      (finrank k (LinearMap.range (LieAlgebra.ad k (PointDerivation k H) e')) ≤
        finrank k (LinearMap.range (LieAlgebra.ad k (PointDerivation k H) e)) →
          ∃ a : WithConv (H →ₐ[k] k), lieAdjointRepresentation k H a e' = e) := by
  set B := LieModule.traceForm k (PointDerivation k H) M with hB
  set V := weightAtLeast k ⁅e', f'⁆ 2 with hV
  let J : Ideal H := Ideal.span (orbitFunction k H (B e) '' (B.orthogonal V : Set _))
  have hJ : J ≤ RingHom.ker g := Ideal.span_le.2 (Set.image_subset_iff.2 hg)
  obtain ⟨m, hm, hJm⟩ := J.exists_le_maximal fun h =>
    RingHom.ker_ne_top g (top_le_iff.1 (h ▸ hJ))
  obtain ⟨y, hy⟩ := OpenOrbit.exists_ker_eq (k := k) m
  have hx : lieAdjointRepresentation k H (toConv y)⁻¹ e ∈ V :=
    (forall_orthogonal_iff hnd (toConv y) e V).1 fun η hη =>
      (point_orbitFunction (B e) (toConv y) η).symm.trans (RingHom.mem_ker.1
        (hy ▸ hJm (Ideal.subset_span (Set.mem_image_of_mem _ hη))))
  obtain ⟨h1, h2⟩ := exists_adjoint_eq_of_finrank_range_le hnd he' hf' hx
  rw [finrank_range_ad_adjoint] at h1 h2
  refine ⟨h1, fun h => ?_⟩
  obtain ⟨a, ha⟩ := h2 h
  exact ⟨toConv y * a, by rw [map_mul, Module.End.mul_apply, ha, Representation.self_inv_apply]⟩

end LanglandsSpectral
