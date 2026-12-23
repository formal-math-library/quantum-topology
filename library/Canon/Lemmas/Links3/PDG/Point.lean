/-
Morphisms of p-complexes with zero differential in the derived category of a field.
-/
import Canon.Lemmas.PDG.Derived.GroundField
import Canon.Lemmas.PDG.Derived.Regular
import Canon.Lemmas.PDG.Morita.GroundAlg
import Canon.Lemmas.PDG.Morita.TensorFunctor

/-!
# p-complexes with zero differential in the derived category of a field

For use in tests and refutations: over a p-DG algebra that is its ground field two morphisms between
p-complexes with zero differentials that agree in the derived category are equal, and such a complex
is isomorphic there only to complexes that receive a nonzero morphism from it.  The pieces of the
square of the field lie in degree zero.
-/

noncomputable section

open CategoryTheory TensorProduct

namespace Published3.PDG.Point

universe u

open _root_.PDG

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {δ : ℤ} {A : PDG.Alg k p δ}
  (hA : Function.Bijective (algebraMap k A.carrier)) {M N : PDG.Mod A}

/-- Without differentials homotopic morphisms are equal. -/
theorem eq_of_homotopic (hM : M.d = 0) (hN : N.d = 0) {f g : M ⟶ N}
    (h : (toHomotopy A).map f = (toHomotopy A).map g) : f = g := by
  obtain ⟨a, -, ha⟩ := (functor_map_eq_iff f g).1 h
  have hp := (Fact.out : p.Prime).two_le
  refine PDG.Mod.hom_ext fun m => sub_eq_zero.1 ((ha m).trans (Finset.sum_eq_zero fun i _ => ?_))
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [hM, zero_pow (by omega), LinearMap.zero_apply, map_zero, map_zero]
  · rw [hN, zero_pow hi.ne', LinearMap.zero_apply]

include hA in
/-- Without differentials morphisms that agree in the derived category of a field are equal. -/
theorem eq_of_derived (hM : M.d = 0) (hN : N.d = 0) {f g : M ⟶ N}
    (h : (derivedQ A).map ((toHomotopy A).map f) = (derivedQ A).map ((toHomotopy A).map g)) :
    f = g :=
  have := Ground.isEquivalence_derivedQ hA
  eq_of_homotopic hM hN ((derivedQ A).map_injective h)

include hA in
/-- A nonzero complex without differential is not isomorphic, in the derived category of a field, to
a complex to which it has only the zero morphism. -/
theorem isEmpty_iso (hM : M.d = 0) {m : M.carrier} (hm : m ≠ 0) (h0 : ∀ f : M ⟶ N, f = 0) :
    IsEmpty (toDerived M ≅ toDerived N) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨e⟩ := Ground.nonempty_iso_of_toDerived_iso hA e
  obtain ⟨f, hf⟩ := (toHomotopy A).map_surjective e.hom
  obtain ⟨g, hg⟩ := (toHomotopy A).map_surjective e.inv
  have h : (toHomotopy A).map (𝟙 M) = (toHomotopy A).map (f ≫ g) := by
    rw [CategoryTheory.Functor.map_comp, hf, hg, e.hom_inv_id, CategoryTheory.Functor.map_id]
  have h1 := eq_of_homotopic hM hM h
  rw [h0 f, Limits.zero_comp] at h1
  exact hm (congrArg (fun φ : M ⟶ M => φ.toLinearMap m) h1)

/-- A tensor product of complexes without differentials has no differential. -/
theorem tensorMod_d_eq_zero [CharP k p] {B : PDG.Alg k p δ} {M : PDG.Mod A} {V : PDG.Mod B}
    (hM : M.d = 0) (hV : V.d = 0) : (M.tensorMod V).d = 0 := by
  have h : TensorProduct.map M.d (LinearMap.id : V.carrier →ₗ[k] _) +
      TensorProduct.map (LinearMap.id : M.carrier →ₗ[k] _) V.d = 0 := by
    rw [hM, hV, TensorProduct.map_zero_left, TensorProduct.map_zero_right, add_zero]
  exact h

include hA in
/-- Without differentials a morphism that in the derived category of a field is its negative has
this property itself. -/
theorem neg_eq_of_derived (hM : M.d = 0) (hN : N.d = 0) [CharP k p] {f : M ⟶ N}
    (h : -(derivedQ A).map ((toHomotopy A).map f) = (derivedQ A).map ((toHomotopy A).map f)) :
    -f = f :=
  eq_of_derived hA hM hN (by
    rw [← h, CategoryTheory.Functor.map_neg, CategoryTheory.Functor.map_neg])

omit [Fact p.Prime] in
/-- A nonzero element has one degree. -/
theorem degree_unique (X : PDG.Mod A) {i j : ℤ} {x : X.carrier} (hi : x ∈ X.grading i)
    (hj : x ∈ X.grading j) (hx : x ≠ 0) : i = j := by
  by_contra hij
  exact hx (Submodule.disjoint_def.1
    (X.isInternal.submodule_iSupIndep.pairwiseDisjoint hij) x hi hj)

variable (k p δ)

/-- The ground field as a p-complex. -/
abbrev point : PDG.Mod (Ground.alg k p δ) :=
  PDG.Mod.regular (Ground.alg k p δ)

/-- The unit of the ground field has degree zero. -/
theorem one_mem : (show (point k p δ).carrier from (1 : k)) ∈ (point k p δ).grading 0 :=
  (Ground.alg k p δ).isPDGAlgebra.graded.one_mem

omit [Fact p.Prime] in
/-- The element `1 ⊗ 1` of the square of the ground field is not zero. -/
theorem one_tmul_one_ne_zero : (1 : k) ⊗ₜ[k] (1 : k) ≠ 0 := fun h => by
  simpa using congrArg (TensorProduct.lid k k) h

/-- The square of the ground field lies in degree zero. -/
theorem eq_zero_of_mem {n : ℤ} (hn : n ≠ 0) {x : k ⊗[k] k}
    (hx : x ∈ Submodule.tensorGrading (Ground.alg k p δ).grading (Ground.alg k p δ).grading n) :
    x = 0 := by
  have h : ∀ {a : ℤ} (_ : a ≠ 0) {v : k} (_ : v ∈ (Ground.alg k p δ).grading a), v = 0 :=
    fun {a} ha {v} hv => by
      change v ∈ (if a = 0 then (⊤ : Submodule k k) else ⊥) at hv
      rwa [if_neg ha, Submodule.mem_bot] at hv
  refine Submodule.tensorGrading_induction (p := fun x => x = 0) rfl (fun a b hab v hv w hw => ?_)
    (fun s t hs ht => by rw [hs, ht, add_zero]) (fun c t ht => by rw [ht, smul_zero]) hx
  rcases eq_or_ne a 0 with rfl | ha
  · rw [h (by omega) hw, TensorProduct.tmul_zero]
  · rw [h ha hv, TensorProduct.zero_tmul]

variable [CharP k p]

/-- A shift of one factor changes the square of the ground field. -/
theorem shift_tensorMod_ne :
    ((point k p δ).shift 1).tensorMod (point k p δ) ≠ (point k p δ).tensorMod (point k p δ) := by
  intro h
  have h1 : ∃ x ∈ (((point k p δ).shift 1).tensorMod (point k p δ)).grading 1, x ≠ 0 := by
    refine ⟨(1 : k) ⊗ₜ[k] (1 : k), ?_, one_tmul_one_ne_zero k⟩
    exact Submodule.tmul_mem_tensorGrading (a := 1) (b := 0) (P := ((point k p δ).shift 1).grading)
      (Q := (point k p δ).grading) (one_mem k p δ) (one_mem k p δ)
  rw [h] at h1
  obtain ⟨x, hx, h0⟩ := h1
  exact h0 (eq_zero_of_mem k p δ one_ne_zero hx)

/-- The square of the ground field has no differential. -/
theorem tensorMod_d : ((point k p δ).tensorMod (point k p δ)).d = 0 :=
  tensorMod_d_eq_zero rfl rfl

omit [CharP k p] in
/-- With one factor shifted the square of the ground field lies in degree one. -/
theorem mem_shift (x : k ⊗[k] k) : x ∈ Submodule.tensorGrading
    (fun i => (Ground.alg k p δ).grading (i - 1)) (Ground.alg k p δ).grading 1 := by
  have h : ∀ a : k, a ∈ (Ground.alg k p δ).grading 0 := fun a => by
    change a ∈ (if (0 : ℤ) = 0 then (⊤ : Submodule k k) else ⊥)
    rw [if_pos rfl]
    exact Submodule.mem_top
  induction x using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | tmul a b =>
    have h1 : ∀ i : ℤ, i = 0 → a ∈ (Ground.alg k p δ).grading i := fun i hi => hi ▸ h a
    have h2 := Submodule.tmul_mem_tensorGrading (P := fun i => (Ground.alg k p δ).grading (i - 1))
      (h1 (1 - 1) (sub_self 1)) (h b)
    rwa [add_zero] at h2

/-- In the derived category the square of the ground field is not isomorphic to its version with one
factor shifted. -/
theorem isEmpty_shift_tensorMod_iso :
    IsEmpty (toDerived (((point k p δ).shift 1).tensorMod (point k p δ)) ≅
      toDerived ((point k p δ).tensorMod (point k p δ))) := by
  refine isEmpty_iso (Ground.bijective_algebraMap k p δ) ?_ (m := (1 : k) ⊗ₜ[k] (1 : k))
    (one_tmul_one_ne_zero k) fun f => PDG.Mod.hom_ext fun x => ?_
  · exact tensorMod_d_eq_zero rfl rfl
  · rw [PDG.Mod.zero_toLinearMap, LinearMap.zero_apply]
    have h1 := f.map_mem 1 x (mem_shift k p δ x)
    generalize f.toLinearMap x = y at h1
    exact eq_zero_of_mem k p δ one_ne_zero h1

end Published3.PDG.Point
