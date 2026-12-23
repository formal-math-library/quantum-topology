/-
Slices in the space of subspaces up to a finite group.
-/
import Canon.Lemmas.GromovWitten.FrameBundle.Compact
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Slices in the space of subspaces up to a group

The elements of a finite group that preserve the image of an injective map `F : ℂ^v → W` act on
`ℂ^v`, and `F` has a left inverse `R` that respects this action.  The maps `F + A` with `R A = 0`
are a slice: near `F` each subspace is the image of exactly one of them.

## Main definitions

* `GromovWitten.rangeStabilizer`: the elements that preserve the image.
* `GromovWitten.rangeRep`: their action on the coordinates.
* `GromovWitten.sliceRep`: their action on the slice.

## Main results

* `GromovWitten.exists_slice`: the slice.
-/

open Set Topology Filter

noncomputable section

namespace GromovWitten

/-- Every neighbourhood of `0` contains an open convex one that a finite group preserves. -/
theorem exists_invariant_nhds {M G : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M] [Group G]
    [Finite G] (a : G →* (M →L[ℂ] M)) {N : Set M} (hN : N ∈ 𝓝 0) :
    ∃ U ⊆ N, IsOpen U ∧ Convex ℝ U ∧ 0 ∈ U ∧ ∀ g, ∀ x ∈ U, a g x ∈ U := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨⋂ g, a g ⁻¹' Metric.ball 0 ε, fun x hx => h ?_, isOpen_iInter_of_finite fun g =>
    Metric.isOpen_ball.preimage (a g).continuous, convex_iInter fun g =>
      (convex_ball 0 ε).linear_preimage ((a g).restrictScalars ℝ).toLinearMap,
    mem_iInter.2 fun g => ?_, fun g x hx => mem_iInter.2 fun g' => ?_⟩
  · have h2 := mem_iInter.1 hx 1
    rwa [mem_preimage, map_one] at h2
  · rw [mem_preimage, map_zero]
    exact Metric.mem_ball_self hε
  · have h2 := mem_iInter.1 hx (g' * g)
    rwa [mem_preimage, map_mul] at h2

variable {W Γ : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [Group Γ]
  (ρ : Γ →* (W ≃L[ℂ] W)) {v : ℕ} (F : InjectiveMap W v)

/-- The elements of the group that preserve the image of an injective map. -/
def rangeStabilizer : Subgroup Γ where
  carrier := {γ | ∃ A : (Fin v → ℂ) ≃L[ℂ] (Fin v → ℂ), ∀ y, ρ γ (F.1 y) = F.1 (A y)}
  one_mem' := ⟨1, fun y => by rw [map_one]; rfl⟩
  mul_mem' := by
    rintro γ γ' ⟨A, hA⟩ ⟨A', hA'⟩
    refine ⟨A * A', fun y => ?_⟩
    rw [map_mul]
    exact (congrArg (ρ γ) (hA' y)).trans (hA (A' y))
  inv_mem' := by
    rintro γ ⟨A, hA⟩
    refine ⟨A.symm, fun y => ?_⟩
    rw [map_inv]
    exact (ρ γ).symm_apply_eq.2 ((congrArg F.1 (A.apply_symm_apply y)).symm.trans (hA _).symm)

/-- Their action on the coordinates. -/
def rangeRep : rangeStabilizer ρ F →* ((Fin v → ℂ) ≃L[ℂ] (Fin v → ℂ)) where
  toFun γ := γ.2.choose
  map_one' := ContinuousLinearEquiv.ext <| funext fun y => F.2 <| by
    refine ((1 : rangeStabilizer ρ F).2.choose_spec y).symm.trans ?_
    exact DFunLike.congr_fun (map_one ρ) (F.1 y)
  map_mul' γ γ' := ContinuousLinearEquiv.ext <| funext fun y => F.2 <| by
    refine ((γ * γ').2.choose_spec y).symm.trans ?_
    refine (DFunLike.congr_fun (map_mul ρ γ.1 γ'.1) (F.1 y)).trans ?_
    exact (congrArg (ρ γ.1) (γ'.2.choose_spec y)).trans (γ.2.choose_spec _)

variable {F}

theorem rho_apply (γ : rangeStabilizer ρ F) (y : Fin v → ℂ) :
    ρ γ (F.1 y) = F.1 (rangeRep ρ F γ y) :=
  γ.2.choose_spec y

variable (F)

/-- **A left inverse** that respects the action. -/
theorem exists_invariant_leftInverse [FiniteDimensional ℂ W] [Finite Γ] :
    ∃ R : W →L[ℂ] (Fin v → ℂ), (∀ y, R (F.1 y) = y) ∧
      ∀ γ x, R (ρ γ.1 x) = rangeRep ρ F γ (R x) := by
  obtain ⟨R, hR⟩ := exists_leftInverse F
  have := Fintype.ofFinite (rangeStabilizer ρ F)
  have hc : (Fintype.card (rangeStabilizer ρ F) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  let S : W →L[ℂ] (Fin v → ℂ) := (Fintype.card (rangeStabilizer ρ F) : ℂ)⁻¹ •
    ∑ γ : rangeStabilizer ρ F, ((rangeRep ρ F γ⁻¹ : (Fin v → ℂ) →L[ℂ] (Fin v → ℂ)).comp
      (R.comp (ρ γ.1 : W →L[ℂ] W)))
  have hS : ∀ x, S x = (Fintype.card (rangeStabilizer ρ F) : ℂ)⁻¹ •
      ∑ γ : rangeStabilizer ρ F, rangeRep ρ F γ⁻¹ (R (ρ γ.1 x)) := fun x => by
    simp [S]
  refine ⟨S, fun y => ?_, fun γ x => ?_⟩
  · rw [hS, Finset.sum_congr rfl fun γ _ => show rangeRep ρ F γ⁻¹ (R (ρ γ.1 (F.1 y))) = y by
      rw [rho_apply, hR, map_inv]
      exact (rangeRep ρ F γ).symm_apply_apply y, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hc]
  · rw [hS, hS, map_smul, map_sum]
    refine congrArg _ (Fintype.sum_equiv (Equiv.mulRight γ) _ _ fun δ => ?_)
    have h1 : rangeRep ρ F δ⁻¹ = rangeRep ρ F γ * rangeRep ρ F (δ * γ)⁻¹ := by
      rw [← map_mul, mul_inv_rev, mul_inv_cancel_left]
    rw [h1]
    refine congrArg (fun z => rangeRep ρ F γ (rangeRep ρ F (δ * γ)⁻¹ (R z))) ?_
    exact (DFunLike.congr_fun (map_mul ρ δ.1 γ.1) x).symm

/-- The maps whose values a left inverse sends to zero. -/
def sliceSubmodule (R : W →L[ℂ] (Fin v → ℂ)) : Submodule ℂ ((Fin v → ℂ) →L[ℂ] W) where
  carrier := {A | ∀ y, R (A y) = 0}
  add_mem' hA hB y := (map_add R _ _).trans
    ((congrArg₂ (· + ·) (hA y) (hB y)).trans (add_zero 0))
  zero_mem' _ := map_zero R
  smul_mem' c _ hA y := (map_smul R c _).trans ((congrArg (c • ·) (hA y)).trans (smul_zero c))

/-- The maps whose values a left inverse sends to zero, as a space. -/
def SliceSpace (R : W →L[ℂ] (Fin v → ℂ)) : Type :=
  sliceSubmodule R

variable {R : W →L[ℂ] (Fin v → ℂ)}

instance : NormedAddCommGroup (SliceSpace R) :=
  inferInstanceAs (NormedAddCommGroup (sliceSubmodule R))

instance : NormedSpace ℂ (SliceSpace R) :=
  inferInstanceAs (NormedSpace ℂ (sliceSubmodule R))

instance [FiniteDimensional ℂ W] : FiniteDimensional ℂ (SliceSpace R) :=
  inferInstanceAs (FiniteDimensional ℂ (sliceSubmodule R))

variable (R) in
/-- The maps of the slice as linear maps. -/
def sliceVal : SliceSpace R →L[ℂ] ((Fin v → ℂ) →L[ℂ] W) :=
  (sliceSubmodule R).subtypeL

/-- The dimension of the slice. -/
theorem finrank_sliceSpace [FiniteDimensional ℂ W] (hR : ∀ y, R (F.1 y) = y) :
    Module.finrank ℂ (SliceSpace R) = v * (Module.finrank ℂ W - v) := by
  have hd : ∀ (M : Type) [NormedAddCommGroup M] [NormedSpace ℂ M] [FiniteDimensional ℂ M],
      Module.finrank ℂ ((Fin v → ℂ) →L[ℂ] M) = v * Module.finrank ℂ M := fun M _ _ _ => by
    rw [← LinearEquiv.finrank_eq (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := Fin v → ℂ)
      (F' := M)), Module.finrank_linearMap, Module.finrank_fin_fun]
  let T : ((Fin v → ℂ) →L[ℂ] W) →ₗ[ℂ] ((Fin v → ℂ) →L[ℂ] (Fin v → ℂ)) :=
    { toFun A := R.comp A
      map_add' A B := R.comp_add A B
      map_smul' c A := R.comp_smul c A }
  have hk : LinearMap.ker T = sliceSubmodule R := Submodule.ext fun A => DFunLike.ext_iff
  have hs : LinearMap.range T = ⊤ := LinearMap.range_eq_top.2 fun B =>
    ⟨F.1.comp B, ContinuousLinearMap.ext fun y => hR (B y)⟩
  have h := T.finrank_range_add_finrank_ker
  rw [hk, hs, finrank_top, hd, hd, Module.finrank_fin_fun] at h
  rw [Nat.mul_sub, ← h, Nat.add_sub_cancel_left]
  rfl

variable {F} in
/-- The action on the slice. -/
def sliceRep (hR : ∀ γ x, R (ρ γ.1 x) = rangeRep ρ F γ (R x)) :
    rangeStabilizer ρ F →* (SliceSpace R →L[ℂ] SliceSpace R) where
  toFun γ := (((ContinuousLinearMap.compL ℂ (Fin v → ℂ) W W (ρ γ.1 : W →L[ℂ] W)).comp
    ((ContinuousLinearMap.compL ℂ (Fin v → ℂ) (Fin v → ℂ) W).flip
      (rangeRep ρ F γ⁻¹ : (Fin v → ℂ) →L[ℂ] (Fin v → ℂ)))).comp
        (sliceVal R)).codRestrict (sliceSubmodule R) fun A y =>
      (hR γ _).trans ((congrArg _ (A.2 _)).trans (map_zero _))
  map_one' := ContinuousLinearMap.ext fun A => Subtype.ext <| ContinuousLinearMap.ext fun y => by
    refine (DFunLike.congr_fun (map_one ρ) _).trans (congrArg A.1 ?_)
    rw [inv_one, map_one]
    rfl
  map_mul' γ γ' := ContinuousLinearMap.ext fun A => Subtype.ext <| ContinuousLinearMap.ext fun y =>
      by
    refine (DFunLike.congr_fun (map_mul ρ γ.1 γ'.1) _).trans
      (congrArg (fun z => ρ γ.1 (ρ γ'.1 (A.1 z))) ?_)
    rw [mul_inv_rev, map_mul]
    rfl

variable {F}

/-- The action on the slice, on vectors. -/
theorem sliceRep_apply (hR : ∀ γ x, R (ρ γ.1 x) = rangeRep ρ F γ (R x)) (γ : rangeStabilizer ρ F)
    (A : SliceSpace R) (y : Fin v → ℂ) :
    (sliceRep ρ hR γ A).1 (rangeRep ρ F γ y) = ρ γ.1 (A.1 y) := by
  refine congrArg (fun z => ρ γ.1 (A.1 z)) ?_
  rw [map_inv]
  exact (rangeRep ρ F γ).symm_apply_apply y

/-- Near `0` the elements that move one map of the slice to another one preserve the image. -/
theorem exists_nhds_slice (hR : ∀ y, R (F.1 y) = y) (γ : Γ) : ∃ N ∈ 𝓝 (0 : SliceSpace R),
    ∀ A ∈ N, ∀ A' ∈ N, ∀ C : (Fin v → ℂ) ≃L[ℂ] (Fin v → ℂ),
      (∀ y, ρ γ (F.1 y + A.1 y) = F.1 (C y) + A'.1 (C y)) → γ ∈ rangeStabilizer ρ F := by
  by_cases hγ : γ ∈ rangeStabilizer ρ F
  · exact ⟨univ, univ_mem, fun _ _ _ _ _ _ => hγ⟩
  let T : SliceSpace R → ((Fin v → ℂ) →L[ℂ] W) := fun A =>
    (ρ γ : W →L[ℂ] W).comp (F.1 + sliceVal R A)
  let Φ : SliceSpace R × SliceSpace R → ((Fin v → ℂ) →L[ℂ] W) := fun p =>
    T p.1 - (F.1 + sliceVal R p.2).comp (R.comp (T p.1))
  have hΦ : Continuous Φ := by fun_prop
  have h0 : Φ (0, 0) ≠ 0 := fun h0 => hγ <| by
    have h1 : ∀ y, ρ γ (F.1 y) = F.1 (R (ρ γ (F.1 y))) := fun y => by
      simpa [Φ, T, sub_eq_zero] using DFunLike.congr_fun h0 y
    obtain ⟨A, hA⟩ := exists_equiv (A := R.comp ((ρ γ : W →L[ℂ] W).comp F.1))
      fun y y' h => F.2 ((ρ γ).injective ((h1 y).trans ((congrArg F.1 h).trans (h1 y').symm)))
    exact ⟨A, fun y => (h1 y).trans (congrArg F.1 (hA y).symm)⟩
  obtain ⟨N, hN, N', hN', h⟩ := mem_nhds_prod_iff.1 (hΦ.continuousAt.eventually_ne h0)
  refine ⟨N ∩ N', inter_mem hN hN', fun A hA A' hA' C hC => absurd ?_ (h (mk_mem_prod hA.1 hA'.2))⟩
  refine ContinuousLinearMap.ext fun y => sub_eq_zero.2 ?_
  have h1 : R (ρ γ (F.1 y + A.1 y)) = C y := by
    rw [hC, map_add, hR, A'.2, add_zero]
  exact (hC y).trans (congrArg (fun z => F.1 z + A'.1 z) h1.symm)

/-- **The slice**: an open convex neighbourhood of `0`, invariant under the elements that preserve
the image of `F`.  These elements relate its maps to each other, and no others do. -/
theorem exists_slice [Finite Γ] (hR : ∀ y, R (F.1 y) = y)
    (hρ : ∀ γ x, R (ρ γ.1 x) = rangeRep ρ F γ (R x)) :
    ∃ N : Set (SliceSpace R), IsOpen N ∧ Convex ℝ N ∧ 0 ∈ N ∧
      (∀ γ, ∀ A ∈ N, sliceRep ρ hρ γ A ∈ N) ∧ ∀ A ∈ N, ∀ A' ∈ N, ∀ (γ : Γ)
        (C : (Fin v → ℂ) ≃L[ℂ] (Fin v → ℂ)),
          (∀ y, ρ γ (F.1 y + A.1 y) = F.1 (C y) + A'.1 (C y)) ↔
            ∃ h : γ ∈ rangeStabilizer ρ F,
              rangeRep ρ F ⟨γ, h⟩ = C ∧ sliceRep ρ hρ ⟨γ, h⟩ A = A' := by
  choose N hN h using exists_nhds_slice ρ hR
  obtain ⟨U, hU, hUo, hUc, h0, hUi⟩ := exists_invariant_nhds (M := SliceSpace R) (sliceRep ρ hρ)
    (N := ⋂ γ, N γ) (iInter_mem.2 hN)
  refine ⟨U, hUo, hUc, h0, hUi, fun A hA A' hA' γ C => ⟨fun hC => ?_, ?_⟩⟩
  · have hγ := h γ A (mem_iInter.1 (hU hA) γ) A' (mem_iInter.1 (hU hA') γ) C hC
    have h2 : rangeRep ρ F ⟨γ, hγ⟩ = C := ContinuousLinearEquiv.ext <| funext fun y => by
      have h3 : R (F.1 y + A.1 y) = y := by rw [map_add, hR, A.2, add_zero]
      have h4 : R (F.1 (C y) + A'.1 (C y)) = C y := by rw [map_add, hR, A'.2, add_zero]
      rw [← h4, ← hC, hρ ⟨γ, hγ⟩, h3]
    refine ⟨hγ, h2, Subtype.ext (ContinuousLinearMap.ext fun y => ?_)⟩
    obtain ⟨y, rfl⟩ := (rangeRep ρ F ⟨γ, hγ⟩).surjective y
    have h3 := hC y
    rw [map_add, ← h2] at h3
    rw [sliceRep_apply]
    exact add_left_cancel ((congrArg (· + ρ γ (A.1 y)) (rho_apply ρ ⟨γ, hγ⟩ y)).symm.trans h3)
  · rintro ⟨hγ, rfl, rfl⟩ y
    rw [map_add, sliceRep_apply]
    exact congrArg (· + _) (rho_apply ρ ⟨γ, hγ⟩ y)

end GromovWitten
