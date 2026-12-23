import Canon.Lemmas.Links.Proofs.TwistedDouble.SecondFamily

/-!
# The second family of sector data for a semidirect product of two cyclic groups

Let `G` be the semidirect product of `ZMod q` by `ZMod p` for two primes, in the coordinates of a
`TensorCat.MignardSchauenburg.Frame`. The sector datum `TensorCat.MignardSchauenburg.Frame.jSector`
of two elements `x` and `y` of `ZMod q` consists of basis vectors with degrees in `G` and of a
monomial matrix for each element of `G`. These are the degrees and the matrices of the module
`Published.TwistedDouble.inducedModule` over the twisted quantum double `D^ω G` that is induced from
the centralizer of `(x, 0)`, for every 3-cocycle `ω` inflated from the quotient `ZMod p`.

## Main results

* `Published.Links.SecondSector.exists_basis`: the case `x ≠ 0`, where the centralizer acts by the
  character `(z, 0) ↦ exp (2πi y z / q)`.
* `Published.Links.SecondSector.exists_basis_one`: the case `x = 0`, where the centralizer is `G`
  and acts by the matrices of the sector datum. By `Published.Links.InducedMonomial.toMatrix_ind`
  this is the representation induced from the character `z ↦ exp (2πi y z / q)` of `ZMod q`.
-/

open CategoryTheory groupCohomology TensorCat.MignardSchauenburg TwistedQuantumDouble

noncomputable section

namespace Published.Links.SecondSector

open Published.TwistedDouble Published.Links.SecondFamily

/-- A module isomorphic to that of a sector datum has a basis in which the twisted quantum double
acts by the matrices of the datum: the element `e (g, x)` by the rows of degree `g` of the matrix of
`x`, times a root of unity. -/
theorem exists_basis_of_iso {p : ℕ} [NeZero p] {G : Type} [Group G] [Fintype G] [DecidableEq G]
    {π : G →* Multiplicative (ZMod p)} {S : Sector π} {u : ℕ}
    {hω : IsNormalizedMulCocycle₃ fun a b c => (inflCocycle π u).1 a b c}
    {M : RepObj (onTriples (inflCocycle π u)) hω} (e : centerModule hω (S.obj u) ≅ M) :
    ∃ b : Module.Basis S.ι ℂ M, ∀ (g x : G) (j : S.ι), M.op g x (b j) =
      ∑ i, (if S.deg i = g then (Sector.phase u S.k x π : ℂ) * S.N x i j else 0) • b i := by
  let E : (S.ι → ℂ) ≃ₗ[ℂ] M :=
    { e.hom.1 with
      invFun := e.inv.1
      left_inv := LinearMap.congr_fun (congrArg Subtype.val e.hom_inv_id)
      right_inv := LinearMap.congr_fun (congrArg Subtype.val e.inv_hom_id) }
  refine ⟨(Pi.basisFun ℂ S.ι).map E, fun g x j => ?_⟩
  have h (f : S.ι → ℂ) : E f = ∑ i, f i • (Pi.basisFun ℂ S.ι).map E i := by
    simp only [Module.Basis.map_apply, ← map_smul, ← map_sum]
    exact congrArg E ((Pi.basisFun ℂ S.ι).sum_equivFun f).symm
  rw [Module.Basis.map_apply, Pi.basisFun_apply]
  refine (RepObj.map_op e.hom g x (Pi.single j 1 : S.ι → ℂ)).symm.trans ((h _).trans ?_)
  refine Finset.sum_congr rfl fun i _ => congrArg (· • _) ?_
  refine (op_sector S hω g x (Pi.single j 1 : S.ι → ℂ) i).trans ?_
  refine if_congr Iff.rfl (congrArg (_ * ·) ?_) rfl
  refine (Fintype.sum_eq_single j fun i' hi' => ?_).trans ?_
  · rw [Pi.single_eq_of_ne hi', mul_zero]
  · rw [Pi.single_eq_same, mul_one]

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  (F : Frame G p q) (y : ZMod q) {u : ℕ}
  (hω : IsNormalizedMulCocycle₃ fun a b c => (inflCocycle F.proj u).1 a b c)

/-- **The second family of sector data, for `x ≠ 0`.** The module
`Published.TwistedDouble.inducedModule` over `D^ω G` that is induced from the character
`(z, 0) ↦ exp (2πi y z / q)` of the centralizer of `(x, 0)` has a basis in which `e (g, h)` acts by
the rows of degree `g` of the matrix of `h` in `TensorCat.MignardSchauenburg.Frame.jSector x y`. -/
theorem exists_basis {x : ZMod q} (hx : x ≠ 0) :
    ∃ b : Module.Basis (ZMod p) ℂ (inducedModule (F.elem x 0)
        (lineRep (character F x y) (character_mul F hx y u)) hω),
      ∀ (g h : G) (j : ZMod p), (inducedModule (F.elem x 0)
          (lineRep (character F x y) (character_mul F hx y u)) hω).op g h (b j) =
        ∑ i, (if (F.jSector x y).deg i = g then (F.jSector x y).N h i j else 0) • b i := by
  obtain ⟨e⟩ := nonempty_iso_inducedModule F hx y hω
  obtain ⟨b, hb⟩ := exists_basis_of_iso e
  refine ⟨b, fun g h j => (hb g h j).trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  rw [Sector.phase_zero, Units.val_one, one_mul]

/-- **The second family of sector data, for `x = 0`.** The module
`Published.TwistedDouble.inducedModule` over `D^ω G` that is induced from the representation of `G`,
the centralizer of `1`, by the matrices of `TensorCat.MignardSchauenburg.Frame.jSector 0 y` has a
basis in which `e (g, h)` acts by the rows of degree `g` of the matrix of `h`. -/
theorem exists_basis_one :
    ∃ b : Module.Basis (ZMod p) ℂ (inducedModule 1 (unitRep (F.jSector 0 y) hω) hω),
      ∀ (g h : G) (j : ZMod p), (inducedModule 1 (unitRep (F.jSector 0 y) hω) hω).op g h (b j) =
        ∑ i, (if (F.jSector 0 y).deg i = g then (F.jSector 0 y).N h i j else 0) • b i := by
  obtain ⟨e⟩ := nonempty_iso_inducedModule_one F y hω
  obtain ⟨b, hb⟩ := exists_basis_of_iso e
  refine ⟨b, fun g h j => (hb g h j).trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  rw [Sector.phase_zero, Units.val_one, one_mul]

end Published.Links.SecondSector
