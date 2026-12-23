import Canon.Lemmas.SharedLemmasB.Proofs.DrinfeldJimbo
import Canon.Lemmas.Links.Proofs.QuantumGroup.Basic

/-!
# The defining relations of a quantum group, by matrices and by root data

The relations `QuantumGroup.DrinfeldJimbo.Rel k A P C` are written with integer matrices: the Gram
matrix `A` of the simple roots, the pairings `P` of a finite basis of a lattice with the simple
roots and the coordinates `C` of the torus elements `K_i`; the parameter is the variable `v` of
`k(v)`. The relations `Canon.RootDatum.freeRel` are written with a root datum on any lattice and
with any unit of any field as parameter.

Where both make sense they are the same relations: after the renaming of the generators by a basis
of the lattice, the differences of the two sides are the same elements of the free algebra. For any
lattice and any parameter the same holds with the relations of `QuantumGroup.Uq`.

## Main definitions

* `Published.Links.DefiningRelations.freeEquiv`: the renaming of the generators.

## Main results

* `Published.Links.DefiningRelations.relators_eq`: the two lists of relations agree.
* `Published.Links.DefiningRelations.mk_eq_mk_iff`: the two relations identify the same elements of
  the free algebra.
* `Published.Links.DefiningRelations.exists_rootDatum_iff`: the matrices that come from root data.
* `Published.Links.DefiningRelations.uq_relators_eq`: the relations of `QuantumGroup.Uq`.
-/

noncomputable section

open QuantumGroup (ratParam)
open QuantumGroup.DrinfeldJimbo (Generator)
open SharedLemmasB.DrinfeldJimbo (gram pairing rootCoords)
open scoped Matrix

namespace Published.Links.DefiningRelations

variable {I κ X : Type*} {D : Canon.CartanDatum I} [AddCommGroup X] (R : Canon.RootDatum D X)
  [Fintype κ] (b : Module.Basis κ ℤ X) (k : Type*) [Field k]

/-- The renaming of the generators, as an isomorphism of free algebras: the torus element with
coordinates `μ` in the basis `b` becomes the torus element of `∑ m, μ m • b m`. -/
def freeEquiv : FreeAlgebra (RatFunc k) (Generator I κ) ≃ₐ[RatFunc k]
    R.QuantumGroupFree (RatFunc k) :=
  AlgEquiv.ofAlgHom
    (FreeAlgebra.lift (RatFunc k) fun
      | .E i => FreeAlgebra.ι _ (.inl i)
      | .F i => FreeAlgebra.ι _ (.inr (.inl i))
      | .K μ => FreeAlgebra.ι _ (.inr (.inr (b.equivFun.symm μ))))
    (FreeAlgebra.lift (RatFunc k) fun
      | .inl i => FreeAlgebra.ι _ (.E i)
      | .inr (.inl i) => FreeAlgebra.ι _ (.F i)
      | .inr (.inr γ) => FreeAlgebra.ι _ (.K (b.equivFun γ)))
    (FreeAlgebra.hom_ext (funext fun x => by
      rcases x with i | i | γ <;>
        simp [-Module.Basis.equivFun_apply, -Module.Basis.equivFun_symm_apply]))
    (FreeAlgebra.hom_ext (funext fun x => by
      rcases x with i | i | μ <;>
        simp [-Module.Basis.equivFun_apply, -Module.Basis.equivFun_symm_apply]))

@[simp]
theorem freeEquiv_E (i : I) :
    freeEquiv R b k (FreeAlgebra.ι _ (.E i)) = FreeAlgebra.ι _ (.inl i) := by
  simp [freeEquiv]

@[simp]
theorem freeEquiv_F (i : I) :
    freeEquiv R b k (FreeAlgebra.ι _ (.F i)) = FreeAlgebra.ι _ (.inr (.inl i)) := by
  simp [freeEquiv]

@[simp]
theorem freeEquiv_K (μ : κ → ℤ) : freeEquiv R b k (FreeAlgebra.ι _ (.K μ)) =
    FreeAlgebra.ι _ (.inr (.inr (b.equivFun.symm μ))) := by
  simp [freeEquiv]

variable [DecidableEq I]

open SharedLemmasB.DrinfeldJimbo (vecMul_pairing gram_self_div_two rootCoords_apply
  serre_eq_quantumSerre)

omit [DecidableEq I] in
/-- The renaming carries the quantum Serre elements to quantum Serre elements. -/
theorem freeEquiv_serre (x : I → FreeAlgebra (RatFunc k) (Generator I κ)) (i j : I) :
    freeEquiv R b k (QuantumGroup.DrinfeldJimbo.serre k (gram D) x i j) =
      D.quantumSerre (ratParam k) (fun l => freeEquiv R b k (x l)) i j := by
  rw [serre_eq_quantumSerre]
  exact D.map_quantumSerre _ (freeEquiv R b k).toAlgHom x i j

/-- **The two lists of relations agree.** For a root datum with a finite basis of its lattice, the
relations `QuantumGroup.DrinfeldJimbo.Rel` of its matrices and the relations
`Canon.RootDatum.freeRel` at the variable of `k(v)` say that the same elements of the free algebra
vanish: the differences of the two sides are equal after the renaming of the generators. -/
theorem relators_eq :
    {z | ∃ x y, QuantumGroup.DrinfeldJimbo.Rel k (gram D) (pairing R b) (rootCoords R b) x y ∧
      freeEquiv R b k (x - y) = z} = {z | ∃ x y, R.freeRel (ratParam k) x y ∧ x - y = z} := by
  ext z
  constructor
  · rintro ⟨x, y, h, rfl⟩
    cases h with
    | K_zero => exact ⟨_, _, .K_zero, by simp⟩
    | K_add μ ν =>
      exact ⟨_, _, .K_add (b.equivFun.symm μ) (b.equivFun.symm ν), by
        simp [Finset.sum_add_distrib, add_smul]⟩
    | K_E μ i => exact ⟨_, _, .K_mul_E (b.equivFun.symm μ) i, by simp [vecMul_pairing]⟩
    | K_F μ i => exact ⟨_, _, .K_mul_F (b.equivFun.symm μ) i, by simp [vecMul_pairing]⟩
    | E_F i j =>
      rcases eq_or_ne i j with rfl | h
      · exact ⟨_, _, .E_mul_F_self i, by simp [gram_self_div_two, rootCoords_apply]⟩
      · exact ⟨_, _, .E_mul_F_ne i j h, by simp [h]⟩
    | serre_E i j h => exact ⟨_, _, .serre_E i j h, by simp [freeEquiv_serre]⟩
    | serre_F i j h => exact ⟨_, _, .serre_F i j h, by simp [freeEquiv_serre]⟩
  · rintro ⟨x, y, h, rfl⟩
    cases h with
    | K_zero => exact ⟨_, _, .K_zero, by simp⟩
    | K_add γ δ => exact ⟨_, _, .K_add (b.equivFun γ) (b.equivFun δ), by
        simp [Finset.sum_add_distrib, add_smul, b.sum_repr]⟩
    | K_mul_E γ i => exact ⟨_, _, .K_E (b.equivFun γ) i, by simp [vecMul_pairing, b.sum_repr]⟩
    | K_mul_F γ i => exact ⟨_, _, .K_F (b.equivFun γ) i, by simp [vecMul_pairing, b.sum_repr]⟩
    | E_mul_F_self i => exact ⟨_, _, .E_F i i, by simp [gram_self_div_two, rootCoords_apply]⟩
    | E_mul_F_ne i j h => exact ⟨_, _, .E_F i j, by simp [h]⟩
    | serre_E i j h => exact ⟨_, _, .serre_E i j h, by simp [freeEquiv_serre]⟩
    | serre_F i j h => exact ⟨_, _, .serre_F i j h, by simp [freeEquiv_serre]⟩

/-- Two elements of the free algebra are identified by the relations of the matrices exactly when
the relations of the root datum identify their images. -/
theorem mk_eq_mk_iff (x y : FreeAlgebra (RatFunc k) (Generator I κ)) :
    RingQuot.mkAlgHom (RatFunc k)
        (QuantumGroup.DrinfeldJimbo.Rel k (gram D) (pairing R b) (rootCoords R b)) x =
      RingQuot.mkAlgHom (RatFunc k) _ y ↔
    RingQuot.mkAlgHom (RatFunc k) (R.freeRel (ratParam k)) (freeEquiv R b k x) =
      RingQuot.mkAlgHom (RatFunc k) _ (freeEquiv R b k y) := by
  have h : (SharedLemmasB.DrinfeldJimbo.equiv R b k).toAlgHom.comp (RingQuot.mkAlgHom (RatFunc k) _) =
      (Canon.QuantumGroup.mk R (ratParam k)).comp (freeEquiv R b k).toAlgHom := by
    refine FreeAlgebra.hom_ext (funext fun s => ?_)
    rcases s with i | i | μ
    · simp [SharedLemmasB.DrinfeldJimbo.equiv_E, Canon.QuantumGroup.E]
    · simp [SharedLemmasB.DrinfeldJimbo.equiv_F, Canon.QuantumGroup.F]
    · simp [SharedLemmasB.DrinfeldJimbo.equiv_K, Canon.QuantumGroup.K]
  exact (SharedLemmasB.DrinfeldJimbo.equiv R b k).injective.eq_iff.symm.trans
    (iff_of_eq (congrArg₂ _ (DFunLike.congr_fun h x) (DFunLike.congr_fun h y)))

omit [DecidableEq I] in
/-- The matrices that come from a root datum of `D` on a lattice with basis `b` are those for which
the pairings with the root `i` are divisible by `d i` and the coordinates `C` pair with them to the
Gram matrix. -/
theorem exists_rootDatum_iff (P : Matrix κ I ℤ) (C : Matrix I κ ℤ) :
    (∃ R : Canon.RootDatum D X, pairing R b = P ∧ rootCoords R b = C) ↔
      (∀ m i, (D.d i : ℤ) ∣ P m i) ∧ C * P = gram D := by
  have hd (i) : (D.d i : ℤ) ≠ 0 := by exact_mod_cast (D.d_pos i).ne'
  constructor
  · rintro ⟨R, rfl, rfl⟩
    refine ⟨fun m i => ⟨_, rfl⟩, ?_⟩
    ext i j
    have h := vecMul_pairing R b (rootCoords R b i) j
    rw [rootCoords_apply, LinearEquiv.symm_apply_apply, R.coroot_root, ← D.symmetrizable] at h
    exact h
  · rintro ⟨hP, hC⟩
    classical
    choose c hc using hP
    refine ⟨⟨fun i => b.equivFun.symm (C i), fun i => b.constr ℤ fun m => c m i, fun i j => ?_⟩,
      ?_, ?_⟩
    · have h := congrFun₂ hC j i
      refine mul_left_cancel₀ (hd i) ?_
      rw [D.symmetrizable i j]
      refine Eq.trans ?_ h
      simp [Matrix.mul_apply, hc, Finset.mul_sum, mul_left_comm]
    · ext m i
      simp [pairing, hc]
    · ext i m
      simp [rootCoords, Finsupp.single_apply]

omit [Fintype κ] [DecidableEq I] in
/-- For every lattice and every unit `q` of a field, the relations `Canon.RootDatum.freeRel` and the
relations of `QuantumGroup.Uq` for the lattice data of the root datum say that the same elements of
the free algebra vanish. -/
theorem uq_relators_eq (q : kˣ) :
    {z | ∃ x y, QuantumGroup.Uq.Rel k q (Published.Links.QuantumGroup.latticeDatum R) x y ∧
      x - y = z} = {z | ∃ x y, R.freeRel q x y ∧ x - y = z} := by
  have serre (x : I → FreeAlgebra k (I ⊕ I ⊕ X)) (i j : I) :=
    QuantumGroup.qSerre_eq_quantumSerre (CartanDatum.cartanDatumEquiv.symm D) q x i j
  ext z
  constructor
  · rintro ⟨x, y, h, rfl⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨μ, ν, rfl, rfl⟩ | ⟨μ, i, rfl, rfl⟩ | ⟨μ, i, rfl, rfl⟩ |
      ⟨i, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl⟩
    · exact ⟨_, _, .K_zero, rfl⟩
    · exact ⟨_, _, .K_add μ ν, rfl⟩
    · exact ⟨_, _, .K_mul_E μ i, by simp⟩
    · exact ⟨_, _, .K_mul_F μ i, by simp⟩
    · exact ⟨_, _, .E_mul_F_self i, rfl⟩
    · exact ⟨_, _, .E_mul_F_ne i j hij, by simp⟩
    · exact ⟨_, _, .serre_E i j hij, congrArg (· - 0) (serre _ i j).symm⟩
    · exact ⟨_, _, .serre_F i j hij, congrArg (· - 0) (serre _ i j).symm⟩
  · rintro ⟨x, y, h, rfl⟩
    cases h with
    | K_zero => exact ⟨_, _, .inl ⟨rfl, rfl⟩, rfl⟩
    | K_add γ δ => exact ⟨_, _, .inr (.inl ⟨γ, δ, rfl, rfl⟩), rfl⟩
    | K_mul_E γ i => exact ⟨_, _, .inr (.inr (.inl ⟨γ, i, rfl, rfl⟩)), by simp⟩
    | K_mul_F γ i => exact ⟨_, _, .inr (.inr (.inr (.inl ⟨γ, i, rfl, rfl⟩))), by simp⟩
    | E_mul_F_self i => exact ⟨_, _, .inr (.inr (.inr (.inr (.inl ⟨i, rfl, rfl⟩)))), rfl⟩
    | E_mul_F_ne i j h =>
      exact ⟨_, _, .inr (.inr (.inr (.inr (.inr (.inl ⟨i, j, h, rfl, rfl⟩))))), by simp⟩
    | serre_E i j h =>
      have e := (serre (fun l => FreeAlgebra.ι k (.inl l)) i j).symm
      exact ⟨_, 0, .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, j, h, e, rfl⟩)))))), rfl⟩
    | serre_F i j h =>
      have e := (serre (fun l => FreeAlgebra.ι k (.inr (.inl l))) i j).symm
      exact ⟨_, 0, .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨i, j, h, e, rfl⟩)))))), rfl⟩

end Published.Links.DefiningRelations
