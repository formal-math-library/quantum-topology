import Canon.LambdaLattice.Basic
import Canon.Lemmas.LambdaLattice.Basic
import Canon.Lemmas.TensorTower.Torus

/-!
# The torus λ-lattice

The torus-invariant parts of the algebras of intervals of sites in the infinite tensor power of
`M_2(ℂ)` form a standard λ-lattice of modulus `2`, with the trace, the conditional expectations
and the Jones projections of the tensor power. It lies between the Temperley-Lieb lattice and the
tensor lattice of modulus `2`, and it is the standard invariant of the subfactor
`{diag (x, θ x)} ⊆ M_2(R)` of index `4` given by an automorphism `θ` no power of which is inner.

## Main definitions

* `LambdaLattice.torusLattice`: the torus λ-lattice.
-/

open Module TensorTower

namespace LambdaLattice

/-- The algebra `A i j` of the torus lattice, inside the union of these algebras. -/
noncomputable def torusAlg (i j : ℕ) : StarSubalgebra ℂ torusTop :=
  (torus i j).comap torusTop.subtype

/-- The algebra `A i j` is a copy of `torus i j`. -/
noncomputable def torusAlgEquiv (i j : ℕ) : torusAlg i j ≃ₗ[ℂ] torus i j where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, torus_le_torusTop i j y.2⟩, y.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The image of `A i j` under right multiplication by `e`, transported to the tensor power. -/
theorem finrank_map_mulRight_torusAlg (i j : ℕ) (e : torusTop) :
    finrank ℂ ((torusAlg i j).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ e)) =
      finrank ℂ ((torus i j).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ e.1)) := by
  have hinj : Function.Injective (torusTop.subtype.toAlgHom.toLinearMap) :=
    Subtype.val_injective
  have hmap : ((torusAlg i j).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ e)).map
      (torusTop.subtype.toAlgHom.toLinearMap) =
      (torus i j).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ e.1) := by
    ext z
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x.1, hx, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨⟨w, torus_le_torusTop i j hw⟩ * e, ⟨⟨w, torus_le_torusTop i j hw⟩, hw, rfl⟩, rfl⟩
  rw [← hmap]
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq

/-- The `j`-th Jones projection, as an element of the union of the torus-invariant parts. -/
noncomputable def torusJones (j : ℕ) : torusTop := ⟨jones 2 j, jones_mem_torusTop j⟩

/-- The trace of the torus lattice: the restriction of the trace of the tensor power. -/
noncomputable def torusTr : torusTop →ₗ[ℂ] ℂ :=
  TensorTower.tr.comp torusTop.subtype.toAlgHom.toLinearMap

/-- The conditional expectation onto `A i j`: the restriction of the conditional expectation of
the tensor power onto the algebra of the sites `i, …, j - 1`. -/
noncomputable def torusCond (i j : ℕ) : torusTop →ₗ[ℂ] torusTop where
  toFun x := ⟨intervalCond i j x.1, torus_le_torusTop i j (by
    obtain ⟨k, hk⟩ := x.2
    exact intervalCond_mem_torus i j 0 k hk)⟩
  map_add' x y := Subtype.ext (map_add (intervalCond i j) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (intervalCond i j) c x.1)

/-- The torus λ-lattice: `A i j` is the torus-invariant part of the algebra of the sites
`i, …, j - 1` of the infinite tensor power of `M_2(ℂ)`. -/
noncomputable def torusLattice : LambdaLattice torusTop where
  alg := torusAlg
  tr := torusTr
  cond := torusCond
  e := torusJones
  modulus := 2
  alg_eq_bot i j h := by
    refine le_antisymm (fun x hx => ?_) bot_le
    have hx' : x.1 ∈ torus i j := hx
    rw [torus_eq_bot i j (by omega), StarSubalgebra.mem_bot] at hx'
    obtain ⟨c, hc⟩ := hx'
    exact StarSubalgebra.mem_bot.2 ⟨c, Subtype.ext hc⟩
  alg_mono i j k l hk hl x hx := torus_mono i j k l hk hl hx
  alg_finite i j := by
    let f : torus i j →ₗ[ℂ] interval 2 i j :=
      ⟨⟨fun x => ⟨x.1, torus_le_interval i j x.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have hf : Function.Injective f := fun x y h =>
      Subtype.ext (congrArg (fun z : interval 2 i j => (z : TensorTower 2)) h)
    have : FiniteDimensional ℂ (torus i j) := Module.Finite.of_injective f hf
    exact Module.Finite.equiv (torusAlgEquiv i j).symm
  exists_mem_alg x := x.2
  tr_one := show TensorTower.tr (1 : TensorTower 2) = 1 from TensorTower.tr_one
  tr_mul_comm x y := show TensorTower.tr (x.1 * y.1) = TensorTower.tr (y.1 * x.1) from
    TensorTower.tr_mul_comm x.1 y.1
  tr_star_mul_self_pos x hx :=
    show ∃ r : ℝ, 0 < r ∧ TensorTower.tr (star x.1 * x.1) = r from
      TensorTower.tr_star_mul_self_pos x.1 (fun h => hx (Subtype.ext h))
  cond_mem i j x := by
    obtain ⟨k, hk⟩ := x.2
    exact intervalCond_mem_torus i j 0 k hk
  tr_cond_mul i j x y hy :=
    show TensorTower.tr (intervalCond i j x.1 * y.1) = TensorTower.tr (x.1 * y.1) from
      tr_intervalCond_mul i j x.1 y.1 (torus_le_interval i j hy)
  cond_cond i j k l hik hkj hjl x :=
    Subtype.ext (intervalCond_intervalCond i j k l hik hkj hjl x.1)
  e_zero := Subtype.ext jones_zero
  e_mem j hj := jones_mem_torus (by omega) le_rfl
  e_isStarProjection j hj :=
    ⟨Subtype.ext (isStarProjection_jones j hj).isIdempotentElem,
      Subtype.ext (isStarProjection_jones j hj).isSelfAdjoint⟩
  e_mul_comm i j hi hij := Subtype.ext (jones_mul_comm i j hi hij)
  modulus_pos := by norm_num
  e_mul_e_succ_mul_e j hj := by
    refine Subtype.ext ?_
    show jones 2 j * jones 2 (j + 1) * jones 2 j = ((((2 : ℝ) : ℂ))⁻¹ ^ 2) • jones 2 j
    simpa using jones_mul_jones_succ_mul_jones (n := 2) j hj
  e_succ_mul_e_mul_e_succ j hj := by
    refine Subtype.ext ?_
    show jones 2 (j + 1) * jones 2 j * jones 2 (j + 1) = ((((2 : ℝ) : ℂ))⁻¹ ^ 2) • jones 2 (j + 1)
    simpa using jones_succ_mul_jones_mul_jones_succ (n := 2) j hj
  e_mul_mul_e i j hij x hx :=
    Subtype.ext (jones_mul_mul_jones i j hij x.1 (torus_le_interval i j hx))
  e_mul_mul_e' i j hi hij x hx :=
    Subtype.ext (jones_mul_mul_jones' i j hi hij x.1 (torus_le_interval i j hx))
  finrank_alg_succ i j _ := by
    rw [(torusAlgEquiv i j).finrank_eq, (torusAlgEquiv (i + 1) (j + 1)).finrank_eq,
      finrank_torus_succ]
  finrank_alg_mul_e i j hij := by
    rw [finrank_map_mulRight_torusAlg, (torusAlgEquiv i j).finrank_eq]
    exact finrank_torus_mul_jones i j hij
  cond_e i j hij := by
    refine Subtype.ext ?_
    show intervalCond i j (jones 2 j) = ((((2 : ℝ) : ℂ))⁻¹ ^ 2) • (1 : TensorTower 2)
    simpa using intervalCond_jones (n := 2) i j hij
  cond_e' j k hj hjk := by
    refine Subtype.ext ?_
    show intervalCond j k (jones 2 j) = ((((2 : ℝ) : ℂ))⁻¹ ^ 2) • (1 : TensorTower 2)
    simpa using intervalCond_jones' (n := 2) j k hj hjk

/-- The trace of the torus lattice. -/
theorem torusLattice_tr (x : torusTop) : torusLattice.tr x = TensorTower.tr x.1 := rfl

/-- The torus lattice has modulus `2`, that is, index `4`. -/
theorem torusLattice_modulus : torusLattice.modulus = 2 := rfl

end LambdaLattice
