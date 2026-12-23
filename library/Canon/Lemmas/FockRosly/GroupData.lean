/-
The data of the quantum group of `GL₁`.
-/
import Canon.Lemmas.LinearAlgebraicGroup.Connected
import Canon.Lie.Root
import Canon.Lie.StandardRMatrix
import Canon.LinearAlgebraicGroup.LieAlgebra
import Canon.LinearAlgebraicGroup.Torus

/-!
# The data of the quantum group of `GL₁`

The group `GL₁` is connected reductive and its own maximal torus, it has no roots and the empty
families are Chevalley generators. The same families serve for a group whose Lie algebra is zero,
with the trivial subgroup in place of the torus.

## Main results

* `LinearAlgebraicGroup.isRootBase_and_isChevalleyGenerators_one`: the empty base and generators.
* `LinearAlgebraicGroup.isMaximalTorus_and_isRootBase_one`: the three properties.
* `LinearAlgebraicGroup.groupData_one`: with connectedness and reductivity.
* `LinearAlgebraicGroup.isChevalleyGenerators_of_lieAlgebra_eq_bot`: zero Lie algebra.
-/

noncomputable section

namespace LinearAlgebraicGroup

attribute [local instance] LieRing.ofAssociativeRing

/-- For a subgroup of `GL₁` whose Lie algebra is everything the empty family is a base of the
roots and gives Chevalley generators. -/
theorem isRootBase_and_isChevalleyGenerators_one (T : Subgroup (GL (Fin 1) ℂ))
    (hT : ∀ x : lieAlgebra (⊤ : Subgroup (GL (Fin 1) ℂ)),
      x ∈ lieSubalgebra (⊤ : Subgroup (GL (Fin 1) ℂ)) T)
    (e f : Empty → lieAlgebra (⊤ : Subgroup (GL (Fin 1) ℂ))) :
    (lieSubalgebra (⊤ : Subgroup (GL (Fin 1) ℂ)) T).IsRootBase (fun i : Empty => i.elim) ∧
      (lieSubalgebra (⊤ : Subgroup (GL (Fin 1) ℂ)) T).IsChevalleyGenerators
        (fun i : Empty => i.elim) e f := by
  have hcomm : ∀ x y : lieAlgebra (⊤ : Subgroup (GL (Fin 1) ℂ)), ⁅x, y⁆ = 0 := fun x y =>
    Subtype.ext (Matrix.ext fun i j => by
      rw [LieSubalgebra.coe_bracket, Ring.lie_def]
      simp [Matrix.mul_apply, Subsingleton.elim i 0, Subsingleton.elim j 0, mul_comm])
  have hbase : (lieSubalgebra (⊤ : Subgroup (GL (Fin 1) ℂ)) T).IsRootBase
      (fun i : Empty => i.elim) := by
    have : IsLieAbelian (lieSubalgebra (⊤ : Subgroup (GL (Fin 1) ℂ)) T) :=
      ⟨fun x y => Subtype.ext (hcomm _ _)⟩
    refine ⟨⟨inferInstance, le_antisymm (fun x _ => hT x) (LieSubalgebra.le_normalizer _)⟩,
      fun i => i.elim, linearIndependent_empty_type, fun β hβ => ?_⟩
    obtain ⟨hβ, x, -, hx, h⟩ := hβ
    exact absurd (LinearMap.ext fun y =>
      (smul_eq_zero.mp ((h y).symm.trans (hcomm _ x))).resolve_right hx) hβ
  exact ⟨hbase, hbase, fun i => i.elim, fun i => i.elim,
    eq_top_iff.mpr fun x _ => LieSubalgebra.subset_lieSpan (Or.inl (Or.inl (hT x)))⟩

/-- `GL₁` is a maximal torus of itself, has the empty base of roots and the empty Chevalley
generators. -/
theorem isMaximalTorus_and_isRootBase_one (e f : Empty → lieAlgebra (⊤ : Subgroup (GL (Fin 1) ℂ))) :
    IsMaximalTorus (⊤ : Subgroup (GL (Fin 1) ℂ)) ⊤ ∧
      (lieSubalgebra (⊤ : Subgroup (GL (Fin 1) ℂ)) ⊤).IsRootBase (fun i : Empty => i.elim) ∧
      (lieSubalgebra (⊤ : Subgroup (GL (Fin 1) ℂ)) ⊤).IsChevalleyGenerators
        (fun i : Empty => i.elim) e f :=
  ⟨⟨closed_connected_diagonalisable_top, le_rfl, fun _ _ _ h => top_le_iff.mp h⟩,
    isRootBase_and_isChevalleyGenerators_one ⊤ (fun x => x.2) e f⟩

/-- The group `GL₁` is reductive: its only unipotent element is the identity. -/
theorem isReductive_top_one : IsReductive (⊤ : Subgroup (GL (Fin 1) ℂ)) := by
  refine ⟨isClosed_zariski_top, fun N _ _ _ _ hu => (Subgroup.eq_bot_iff_forall N).2 fun u hu' => ?_⟩
  obtain ⟨k, hk⟩ := hu u hu'
  have h : ((u : Matrix (Fin 1) (Fin 1) ℂ) - 1) =
      Matrix.diagonal fun _ => (u : Matrix (Fin 1) (Fin 1) ℂ) 0 0 - 1 := Matrix.ext fun i j => by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp
  rw [h, Matrix.diagonal_pow] at hk
  have h0 : (u : Matrix (Fin 1) (Fin 1) ℂ) 0 0 - 1 = 0 :=
    eq_zero_of_pow_eq_zero (n := k) (by simpa using congrFun (congrFun hk 0) 0)
  exact Units.ext (Matrix.ext fun i j => by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simpa using sub_eq_zero.mp h0)

/-- The data of the quantum group of the connected reductive group `GL₁`. -/
theorem groupData_one (e f : Empty → lieAlgebra (⊤ : Subgroup (GL (Fin 1) ℂ))) :
    IsReductive (⊤ : Subgroup (GL (Fin 1) ℂ)) ∧
      @IsConnected _ (zariskiTopology (Fin 1) ℂ)
        ((⊤ : Subgroup (GL (Fin 1) ℂ)) : Set (GL (Fin 1) ℂ)) ∧
      IsMaximalTorus (⊤ : Subgroup (GL (Fin 1) ℂ)) ⊤ ∧
      (lieSubalgebra (⊤ : Subgroup (GL (Fin 1) ℂ)) ⊤).IsChevalleyGenerators
        (fun i : Empty => i.elim) e f :=
  ⟨isReductive_top_one, isConnected_zariski_top, (isMaximalTorus_and_isRootBase_one e f).1,
    (isMaximalTorus_and_isRootBase_one e f).2.2⟩

/-- For a group with zero Lie algebra the empty families are Chevalley generators of the empty
base with respect to the trivial subgroup. -/
theorem isChevalleyGenerators_of_lieAlgebra_eq_bot {n : Type*} [Fintype n] [DecidableEq n]
    {G : Subgroup (GL n ℂ)} (hG : lieAlgebra G = ⊥) (e f : Empty → lieAlgebra G) :
    (lieSubalgebra G ⊥).IsChevalleyGenerators (fun i : Empty => i.elim) e f := by
  have h0 : ∀ x : lieAlgebra G, x = 0 := fun x => Subtype.ext (by
    have h := x.2
    simp only [hG, LieSubalgebra.mem_bot] at h
    exact h)
  have hmem : ∀ x : lieAlgebra G, x ∈ lieSubalgebra G ⊥ := fun x => by
    rw [h0 x]
    exact zero_mem _
  have : IsLieAbelian (lieSubalgebra G ⊥) :=
    ⟨fun x y => Subtype.ext (h0 _)⟩
  refine ⟨⟨⟨inferInstance, le_antisymm (fun x _ => hmem x) (LieSubalgebra.le_normalizer _)⟩,
    fun i => i.elim, linearIndependent_empty_type, fun β hβ => ?_⟩, fun i => i.elim,
    fun i => i.elim, eq_top_iff.mpr fun x _ => LieSubalgebra.subset_lieSpan (Or.inl (Or.inl (hmem x)))⟩
  obtain ⟨-, x, -, hx, -⟩ := hβ
  exact absurd (h0 x) hx

end LinearAlgebraicGroup
