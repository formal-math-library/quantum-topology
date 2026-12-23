/-
A fusion vertex and a splitting vertex joined by their root edges.
-/
import Canon.Lemmas.LatticeConjectures.Modular.QTrace
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.Product

/-!
# A fusion vertex and a splitting vertex joined along their roots

The two vertices of a tetrahedron in the dual cellulation are a fusion vertex and a splitting
vertex with the inner edge as their common root. Summed over the junctions on that edge, the
product of their kernels is the entry of one morphism: the strings are pushed into the old
coupon from the legs below, taken along the inner edge and pushed out to the legs above.

## Main results

* `LatticeConjectures.FuseFamily.transpose_kernel_mul_kernel`: the product of the two kernels.
* `LatticeConjectures.FuseFamily.sum_kernelEntry_mul_kernelEntry`: the sum over the junctions on
  the root edge of the products of the entries.
* `LatticeConjectures.Modular.qdim_mul_apply`: an entry as a quantum trace against two summands.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u

namespace LatticeConjectures

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {Zr X₁ X₂ Y₁ Y₂ : T.Obj}

/-- The kernels of a fusion vertex and of a splitting vertex with a common root multiply to the
morphism that takes the legs of the first through the two old states to the legs of the second. -/
theorem FuseFamily.transpose_kernel_mul_kernel (ν : FuseFamily Zr X₁ X₂)
    (μ : SplitFamily Zr Y₁ Y₂) {a b a' b' c : M} (ψ : T.V a b c) (ψ' : T.V a' b' c) (u : M) :
    (ν.kernel a b c ψ u).transpose * μ.kernel a' b' c ψ' u =
      (ν.app (simpleObj T a) (simpleObj T b) ≫
        Zr ◁ (adjointHom (splitting ψ) ≫ splitting ψ') ≫
          μ.app (simpleObj T a') (simpleObj T b')) u := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← Category.assoc, Obj.comp_apply]
  simp only [FuseFamily.kernel, SplitFamily.kernel, Matrix.transpose_transpose]

/-- **The two vertices of a coupon.** Summed over the junctions on the inner edge, the products of
the entries of a fusion vertex and of a splitting vertex are the entries of one morphism, and
vanish unless the new channels agree. -/
theorem FuseFamily.sum_kernelEntry_mul_kernelEntry (ν : FuseFamily Zr X₁ X₂)
    (μ : SplitFamily Zr Y₁ Y₂) {a b a' b' c u u' : M} (ψ : T.V a b c) (ψ' : T.V a' b' c)
    {a₁ b₁ a₂ b₂ : M} (i : T.V a₁ b₁ u) (i' : T.V a₂ b₂ u')
    (x₁ : (X₁ ⊗ simpleObj T a).carrier a₁) (x₂ : (X₂ ⊗ simpleObj T b).carrier b₁)
    (y₁ : (Y₁ ⊗ simpleObj T a').carrier a₂) (y₂ : (Y₂ ⊗ simpleObj T b').carrier b₂) :
    ∑ j : Junction T Zr,
        kernelEntry ν.kernel ⟨a, b, c, ψ⟩
            (⟨a₁, b₁, u, i⟩, j, ⟨a₁, a, x₁⟩, ⟨b₁, b, x₂⟩) *
          kernelEntry μ.kernel ⟨a', b', c, ψ'⟩
            (⟨a₂, b₂, u', i'⟩, j, ⟨a₂, a', y₁⟩, ⟨b₂, b', y₂⟩) =
      if h : u' = u then
        (ν.app (simpleObj T a) (simpleObj T b) ≫
          Zr ◁ (adjointHom (splitting ψ) ≫ splitting ψ') ≫
            μ.app (simpleObj T a') (simpleObj T b')) u
          ⟨(a₁, b₁), (x₁, x₂), i⟩ ⟨(a₂, b₂), (y₁, y₂), h ▸ i'⟩
      else 0 := by
  classical
  split_ifs with h
  · subst h
    refine Eq.trans ?_
      (congrFun (congrFun (transpose_kernel_mul_kernel ν μ ψ ψ' u') _) _)
    refine Eq.trans ?_ Matrix.mul_apply.symm
    refine (Finset.sum_of_injOn (fun x : (Zr ⊗ simpleObj T c).carrier u' =>
      (⟨u', c, x⟩ : Junction T Zr)) ?_ (fun _ _ => Finset.mem_univ _) ?_ fun x _ => ?_).symm
    · intro x _ x' _ hxx
      simpa using hxx
    · rintro ⟨w, c₀, x⟩ - hx
      by_contra h0
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
      obtain ⟨⟨e1, -, -⟩, e2, -, -⟩ := labels_of_kernelEntry_ne_zero h1
      obtain rfl : w = u' := e1
      obtain rfl : c₀ = c := e2
      exact hx ⟨x, by simp, rfl⟩
    · exact (congrArg₂ (· * ·)
        (kernelEntry_kernelTarget ν.kernel (y := ⟨a, b, c, ψ⟩) ⟨u', x, (a₁, b₁), (x₁, x₂), i⟩)
        (kernelEntry_kernelTarget μ.kernel (y := ⟨a', b', c, ψ'⟩)
          ⟨u', x, (a₂, b₂), (y₁, y₂), i'⟩)).symm
  · refine Finset.sum_eq_zero fun j _ => ?_
    by_contra h0
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h0
    exact h ((labels_of_kernelEntry_ne_zero h2).1.1.symm.trans
      (labels_of_kernelEntry_ne_zero h1).1.1)

namespace Modular

/-- An entry of a morphism, times the dimension of its label, is the quantum trace against the two
summands. -/
theorem qdim_mul_apply {X Y : T.Obj} {u : M} (f : X ⟶ Y) (x : X.carrier u) (y : Y.carrier u) :
    (T.qdim u : ℂ) * f u x y = qtrace (f ≫ coordinate y ≫ component x) := by
  rw [← Category.assoc, qtrace_comp_comm, component_comp_comp_coordinate,
    qtrace_smul_id_simpleObj, mul_comm]

end Modular

end LatticeConjectures
