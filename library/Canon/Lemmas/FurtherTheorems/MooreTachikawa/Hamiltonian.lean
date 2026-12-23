/-
Hamiltonian actions of groups on moment algebras.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Averaging
import Canon.Lemmas.Hopf.ReductiveLinearlyReductive
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Product
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Stages

/-!
# Hamiltonian symmetries

Some of the symmetries of a moment algebra, with some of the moments, may form a Hamiltonian action
of an algebraic group.  The functions they fix then preserve the ideal of these moments, and for a
reductive group the Reynolds operator is a projection onto them.

## Main definitions

* `FurtherTheorems.MooreTachikawa.MomentAlgebra.IsHamiltonian`: the property.

## Main results

* `FurtherTheorems.MooreTachikawa.MomentAlgebra.IsHamiltonian.hasAverage`: the projection.
* `FurtherTheorems.MooreTachikawa.MomentAlgebra.IsHamiltonian.bracket_mem`: fixed functions preserve
  the ideal of the moments.
-/

noncomputable section

open TensorProduct HopfAlgebra WithConv

namespace FurtherTheorems.MooreTachikawa.MomentAlgebra

variable {S R S' R' : Type} [Monoid S] [AddCommGroup R] [Module ℂ R] [Monoid S'] [AddCommGroup R']
  [Module ℂ R'] {ad : S →* Module.End ℂ R} {ad' : S' →* Module.End ℂ R'} {M : MomentAlgebra ad}
  {N : MomentAlgebra ad'} {K : ComplexAlgebraicGroup}

variable (M) in
/-- The symmetries `f` and the moments `m` form a Hamiltonian action of the group `K`. -/
def IsHamiltonian (f : WithConv K.Point → S) (m : K.LieAlg → R) : Prop :=
  ∃ d : HamiltonianAction M.poisson K, (∀ g, d.act g.ofConv = M.act (f g)) ∧
    ∀ ξ, d.comoment ξ = M.moment (m ξ)

/-- The trivial action. -/
theorem isHamiltonian_one : M.IsHamiltonian (fun _ : WithConv K.Point ↦ 1) fun _ ↦ 0 :=
  ⟨.trivial M.poisson K, fun g ↦ AlgHom.ext fun x ↦ by simp, fun ξ ↦ by simp⟩

/-- Two actions of a group give the diagonal action on the product. -/
theorem IsHamiltonian.tensor {f : WithConv K.Point → S} {m : K.LieAlg → R}
    {f' : WithConv K.Point → S'} {m' : K.LieAlg → R'} (h : M.IsHamiltonian f m)
    (h' : N.IsHamiltonian f' m') :
    (M.tensor N).IsHamiltonian (fun g ↦ (f g, f' g)) fun ξ ↦ (m ξ, m' ξ) := by
  obtain ⟨d, hd, hm⟩ := h
  obtain ⟨d', hd', hm'⟩ := h'
  exact ⟨d.tensor d', fun g ↦ (d.tensor_act d' g.ofConv).trans
    (congrArg₂ Algebra.TensorProduct.map (hd g) (hd' g)), fun ξ ↦ by simp [hm, hm']⟩

/-- The symmetries of a reductive group are averaged. -/
theorem IsHamiltonian.hasAverage {f : WithConv K.Point → S} {m : K.LieAlg → R}
    (h : M.IsHamiltonian f m) (hK : IsReductive ℂ K.functions) {t : Set S}
    (ht : Set.range f = t) : M.HasAverage t := by
  subst ht
  obtain ⟨d, hd, -⟩ := h
  have := hK.1
  have : Nontrivial K.functions :=
    (Bialgebra.counitAlgHom ℂ K.functions).toRingHom.domain_nontrivial
  obtain ⟨μ, hμ⟩ := RightComodule.exists_isNormalizedIntegral hK.hasStableComplements
  obtain ⟨E, h₁, h₂, h₃, h₄⟩ := GarsideBaxter.MooreTachikawa.exists_averaging
    (d := fun _ : Unit ↦ d) (fun _ ↦ hμ) (fun k l hkl ↦ (hkl rfl).elim) (S := M.fixed (Set.range f))
    fun x ↦ by
      rw [mem_fixed, Set.forall_mem_range]
      exact ⟨fun hx _ g ↦ (DFunLike.congr_fun (hd (toConv g)) x).trans (hx _),
        fun hx g ↦ (DFunLike.congr_fun (hd g) x).symm.trans (hx () _)⟩
  refine ⟨E, h₁, h₂, fun W hW ↦ h₃ W fun _ g x hx ↦ ?_, fun W hW x hx ↦
    h₄ W (fun _ g x hx ↦ ?_) x fun _ g ↦ ?_⟩
  · exact DFunLike.congr_fun (hd (toConv g)) x ▸ hW _ ⟨_, rfl⟩ x hx
  · exact DFunLike.congr_fun (hd (toConv g)) x ▸ hW _ ⟨_, rfl⟩ x hx
  · exact DFunLike.congr_fun (hd (toConv g)) x ▸ hx _ ⟨_, rfl⟩

/-- The functions fixed by the symmetries preserve the ideal of the moments. -/
theorem IsHamiltonian.bracket_mem [Algebra.Smooth ℂ K.functions] {f : WithConv K.Point → S}
    {m : K.LieAlg → R} (h : M.IsHamiltonian f m) {x y : M.carrier}
    (hx : x ∈ M.fixed (Set.range f)) (hy : y ∈ M.momentIdeal (Set.range m)) :
    M.poisson.bracket x y ∈ M.momentIdeal (Set.range m) := by
  obtain ⟨d, hd, hm⟩ := h
  refine M.poisson.bracket_mem_span ?_ hy
  rintro _ ⟨_, ⟨ξ, rfl⟩, rfl⟩
  rw [← hm, M.poisson.bracket_swap, d.bracket_comoment_eq_infinitesimal,
    RightComodule.infinitesimal_of_mem_invariants _ (HamiltonianAction.isPointDerivation_toForm ξ)
      (d.mem_invariants fun g ↦ (DFunLike.congr_fun (hd (toConv g)) x).trans
        (mem_fixed.1 hx _ ⟨_, rfl⟩)), neg_zero]
  exact Ideal.zero_mem _

end FurtherTheorems.MooreTachikawa.MomentAlgebra
