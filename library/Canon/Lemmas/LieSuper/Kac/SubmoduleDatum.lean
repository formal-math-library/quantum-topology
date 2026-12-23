/-
Chevalley generators of a graded subspace of a superalgebra.
-/
import Canon.Lemmas.LieSuper.Kac.Defs
import Canon.Lemmas.LieSuper.OfSubmodule

/-!
# Chevalley generators of a graded subspace of a superalgebra

Chevalley generators of the Lie superalgebra `LieSuperalgebraB.ofSubmodule` of a graded subspace
of a superalgebra that is closed under the supercommutator, from elements of the superalgebra that
satisfy the relations of Chevalley generators for the supercommutator.
-/

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A]
  (𝒜 : ZMod 2 → Submodule K A) [GradedAlgebra 𝒜]

/-- Elements `e i`, `f i` of a graded subspace `S` of a superalgebra, closed under the
supercommutator, that satisfy the relations of Chevalley generators for the supercommutator, with
`h i = [e i, f i]`, are Chevalley generators of the Lie superalgebra `S`, provided every subspace
of the superalgebra that contains the `e i`, `f i` and is stable under the supercommutators with
them contains `S`. -/
theorem exists_cartanDatum_ofSubmodule (S : Submodule K A)
    (hcl : ∀ x ∈ S, ∀ y ∈ S, LieSuper.superCommutator 𝒜 x y ∈ S)
    (hgr : S ≤ (S ⊓ 𝒜 0) ⊔ (S ⊓ 𝒜 1)) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ K) (p : κ → ZMod 2) (e f : κ → A) (he : ∀ i, e i ∈ S) (hf : ∀ i, f i ∈ S)
    (hep : ∀ i, e i ∈ 𝒜 (p i)) (hfp : ∀ i, f i ∈ 𝒜 (p i))
    (hef : ∀ i j, i ≠ j → LieSuper.superCommutator 𝒜 (e i) (f j) = 0)
    (hhh : ∀ i j, LieSuper.superCommutator 𝒜 (LieSuper.superCommutator 𝒜 (e i) (f i))
      (LieSuper.superCommutator 𝒜 (e j) (f j)) = 0)
    (hhe : ∀ i j, LieSuper.superCommutator 𝒜 (LieSuper.superCommutator 𝒜 (e i) (f i)) (e j) =
      M i j • e j)
    (hhf : ∀ i j, LieSuper.superCommutator 𝒜 (LieSuper.superCommutator 𝒜 (e i) (f i)) (f j) =
      -M i j • f j)
    (hli : LinearIndependent K fun i => LieSuper.superCommutator 𝒜 (e i) (f i))
    (hdet : M.det ≠ 0)
    (hgen : ∀ N : Submodule K A, (∀ i, e i ∈ N) → (∀ i, f i ∈ N) →
      (∀ i, ∀ X ∈ N, LieSuper.superCommutator 𝒜 (e i) X ∈ N) →
      (∀ i, ∀ X ∈ N, LieSuper.superCommutator 𝒜 (f i) X ∈ N) → S ≤ N) :
    ∃ d : (ofSubmodule 𝒜 S hcl hgr).CartanDatum κ, d.A = M ∧ d.p = p := by
  let e' : κ → S := fun i => ⟨e i, he i⟩
  let f' : κ → S := fun i => ⟨f i, hf i⟩
  refine ⟨{ A := M
            p := p
            h := fun i => (ofSubmodule 𝒜 S hcl hgr).bracket (e' i) (f' i)
            e := e'
            f := f'
            e_mem := hep
            f_mem := hfp
            bracket_e_f := fun i => rfl
            bracket_e_f_ne := fun i j hij => Subtype.ext (hef i j hij)
            bracket_h_h := fun i j => Subtype.ext (hhh i j)
            bracket_h_e := fun i j => Subtype.ext (hhe i j)
            bracket_h_f := fun i j => Subtype.ext (hhf i j)
            linearIndependent_h := LinearIndependent.of_comp S.subtype hli
            det_ne_zero := hdet
            lieSpan_eq_top := ?_ }, rfl, rfl⟩
  refine eq_top_iff.2 fun x _ => (Submodule.mem_sInf).2 fun N hN => ?_
  have hS : S ≤ N.map S.subtype :=
    hgen _ (fun i => Submodule.mem_map.2 ⟨e' i, hN.1 (Or.inl ⟨i, rfl⟩), rfl⟩)
      (fun i => Submodule.mem_map.2 ⟨f' i, hN.1 (Or.inr ⟨i, rfl⟩), rfl⟩)
      (fun i X hX => by
        obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hX
        exact Submodule.mem_map.2 ⟨_, hN.2 _ (Or.inl ⟨i, rfl⟩) y hy, rfl⟩)
      (fun i X hX => by
        obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hX
        exact Submodule.mem_map.2 ⟨_, hN.2 _ (Or.inr ⟨i, rfl⟩) y hy, rfl⟩)
  obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.1 (hS x.2)
  have hyx' : y = x := Subtype.ext hyx
  exact hyx' ▸ hy

end LieSuperalgebraB
