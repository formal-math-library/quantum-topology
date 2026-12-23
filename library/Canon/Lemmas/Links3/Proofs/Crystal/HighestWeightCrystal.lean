/-
The crystal of an integrable highest weight module in the two parts of the library.
-/
import Canon.Crystal.WeightLatticeCrystal
import Canon.Lemmas.Crystal.TorusIntegrable
import Canon.Lemmas.Links3.Proofs.Crystal.HighestWeightLattice
import Canon.Lemmas.Links3.Proofs.Crystal.NegativeCrystal
import Canon.Lemmas.QuantumGroup.IntegrableWeightLattice
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.InducedCrystal

/-!
# The crystal `B(λ)` in the two parts of the library

For a dominant weight `lam` of a weight lattice, the isomorphism of the two highest weight modules
takes the lattice `L(lam)` onto the lattice `L(lam)`, and the set of classes
`Canon.QuantumGroup.highestWeightCrystalSet` in `L(lam) / q L(lam)` onto the crystal
`QuantumGroup.IntegrableModule.crystal`.  The weights and the operators of the crystal
`Canon.QuantumGroup.highestWeightCrystal` on that set come from the weight spaces and Kashiwara's
operators of the official module.

## Main definitions and results

* `reductionEquiv`: the isomorphism of the quotients `L(lam) / q L(lam)`.
* `image_highestWeightCrystalSet`: it takes the one crystal onto the other.
* `exists_crystal_equiv`: the weights and the operators.
-/

noncomputable section

open QuantumGroup QuantumGroup.IntegrableModule
open scoped Pointwise

namespace Published3.Links.HighestWeightCrystal

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P]
  (W : WeightLattice C P) (lam : P) (hlam : W.IsDominant lam)

/-! ### The set -/

/-- The lattice `L(lam)` in the quotient of the quantum group. -/
abbrev otherLattice : Submodule Crystal.regularAtZero
    (Canon.QuantumGroup.HighestWeightModule C.toOther (labels W lam)) :=
  Canon.QuantumGroup.highestWeightCrystalLattice C.toOther (labels W lam)

/-- The isomorphism of the lattices `L(lam)` in the two forms of the module. -/
def latticeEquiv : otherLattice W lam ≃ₗ[Crystal.regularAtZero] crystalLattice W lam hlam :=
  ((HighestWeightLattice.ofOther W lam hlam).restrictScalars Crystal.regularAtZero).ofSubmodules
    (otherLattice W lam) (crystalLattice W lam hlam) <| by
    ext y
    obtain ⟨x, rfl⟩ := (HighestWeightLattice.ofOther W lam hlam).surjective y
    refine ((HighestWeightLattice.ofOther W lam hlam).injective.mem_set_image).trans ?_
    exact (HighestWeightLattice.ofOther_mem_crystalLattice_iff W lam hlam x).symm

/-- The isomorphism of the lattices takes `q L(lam)` onto `q L(lam)`. -/
theorem map_span_smul_top :
    Submodule.map (latticeEquiv W lam hlam).toLinearMap
        (Ideal.span {NegativeCrystal.qZero} • ⊤ :
          Submodule Crystal.regularAtZero (otherLattice W lam)) =
      Submodule.comap (crystalLattice W lam hlam).subtype
        ((RatFunc.X : RatFunc ℚ) • crystalLattice W lam hlam) := by
  rw [← NegativeCrystal.span_qZero_smul_top, Submodule.map_smul'', Submodule.map_top,
    LinearEquiv.range]

/-- The isomorphism of the quotients `L(lam) / q L(lam)` in the two forms of the module: it takes
the class of `x` to the class of the image of `x`. -/
def reductionEquiv :
    Canon.CrystalLattice.Reduction
        (Canon.QuantumGroup.highestWeightCrystalLattice C.toOther (labels W lam)) ≃+
      (crystalLattice W lam hlam ⧸ Submodule.comap (crystalLattice W lam hlam).subtype
        ((RatFunc.X : RatFunc ℚ) • crystalLattice W lam hlam)) :=
  (Submodule.Quotient.equiv (M := otherLattice W lam)
    (Ideal.span {NegativeCrystal.qZero} • ⊤) _ (latticeEquiv W lam hlam)
    (map_span_smul_top W lam hlam)).toAddEquiv

/-- The isomorphism of the modules takes the monomials in the operators `f̃_i`, applied to the
highest weight vector, to each other. -/
theorem ofOther_foldr (w : List I) :
    HighestWeightLattice.ofOther W lam hlam
        (w.foldr (fun i => (Canon.QuantumGroup.highestWeightModule_isIntegrable C.toOther
          (labels W lam)).kashiwaraF i) (Canon.QuantumGroup.highestWeightVector C.toOther _)) =
      (w.map (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam))).prod (vector W lam hlam) := by
  induction w with
  | nil => exact HighestWeightLattice.ofOther_vector W lam hlam
  | cons i w ih =>
    rw [List.foldr_cons, HighestWeightLattice.ofOther_kashiwaraF, ih, List.map_cons, List.prod_cons,
      Module.End.mul_apply]

/-- The isomorphism of the quotients takes the crystal `B(lam)` of the quotient of the quantum group
onto the official one. -/
theorem image_highestWeightCrystalSet :
    reductionEquiv W lam hlam ''
      Canon.QuantumGroup.highestWeightCrystalSet C.toOther (labels W lam) = crystal W lam hlam := by
  ext b
  constructor
  · rintro ⟨_, ⟨h0, w, rfl⟩, rfl⟩
    exact ⟨(map_ne_zero_iff _ (reductionEquiv W lam hlam).injective).2 h0, w,
      latticeEquiv W lam hlam ⟨_, Canon.CrystalLattice.foldr_mem_wordLattice _ _ w⟩,
      ofOther_foldr W lam hlam w, rfl⟩
  · rintro ⟨h0, w, x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := (latticeEquiv W lam hlam).surjective x
    refine ⟨Canon.CrystalLattice.reduce y,
      ⟨(map_ne_zero_iff _ (reductionEquiv W lam hlam).injective).1 h0, w, ?_⟩, rfl⟩
    exact congrArg Canon.CrystalLattice.reduce (Subtype.ext
      ((HighestWeightLattice.ofOther W lam hlam).injective
        ((ofOther_foldr W lam hlam w).trans hx.symm)))

/-! ### Weights and operators -/

/-- The simple roots and simple coroots of a weight lattice. -/
abbrev rootDatum : Canon.RootDatum C.toOther P := C.rootDatum W.root W.coroot W.coroot_root

/-- The vector `f̃_{i₁} ⋯ f̃_{iᵣ} u_lam` has the weight `lam - α_{i₁} - ⋯ - α_{iᵣ}`. -/
theorem prod_kashiwaraF_mem_weightSpace (w : List I) :
    (w.map (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam))).prod (vector W lam hlam) ∈
      weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
        (IntegrableModule W lam hlam) (AddMonoidHom.eval
          (lam - (rootDatum W).natRootHom (Canon.NegativeHalf.wordWeight w))) := by
  induction w with
  | nil =>
    have h := weightSpace_le W lam hlam 0 (vector_mem_weightSpace C (labels W lam))
    rwa [show (rootDatum W).natRootHom (Canon.NegativeHalf.wordWeight []) = 0 by
      simp [Canon.NegativeHalf.wordWeight, Canon.RootDatum.natRootHom]]
  | cons i w ih =>
    have h := Uq.kashiwaraF_mem_weightSpace i (LusztigAlgebraB.mk0_X_pow_zpow_ne_one C i)
      (isTypeOne_torus W lam hlam) (exists_torus_E_pow_smul_eq_zero W lam hlam i)
      (exists_torus_F_pow_smul_eq_zero W lam hlam i) ih
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, Canon.NegativeHalf.wordWeight_cons,
      Canon.RootDatum.natRootHom_single_add, add_comm, ← sub_sub, map_sub]
    exact h

/-- A map of the crystal that is induced by an operator on the quotient of the quantum group is
induced by the corresponding operator on the official module. -/
theorem isInducedMap {φ : Module.End (RatFunc ℚ)
      (Canon.QuantumGroup.HighestWeightModule C.toOther (labels W lam))}
    {Φ : Module.End (RatFunc ℚ) (IntegrableModule W lam hlam)}
    (hφ : ∀ v, HighestWeightLattice.ofOther W lam hlam (φ v) =
      Φ (HighestWeightLattice.ofOther W lam hlam v))
    {o : Canon.QuantumGroup.highestWeightCrystalSet C.toOther (labels W lam) →
      Option (Canon.QuantumGroup.highestWeightCrystalSet C.toOther (labels W lam))}
    (ho : Canon.CrystalLattice.IsInducedMap φ _ _ o)
    (b : Canon.QuantumGroup.highestWeightCrystalSet C.toOther (labels W lam))
    (x : crystalLattice W lam hlam) (hx : Submodule.Quotient.mk x = reductionEquiv W lam hlam b) :
    ∃ y : crystalLattice W lam hlam, (y : IntegrableModule W lam hlam) = Φ x ∧
      Submodule.Quotient.mk y = (o b).elim 0 fun c => reductionEquiv W lam hlam c := by
  obtain ⟨x, rfl⟩ := (latticeEquiv W lam hlam).surjective x
  obtain ⟨h, hb⟩ := ho b x ((reductionEquiv W lam hlam).injective hx)
  refine ⟨latticeEquiv W lam hlam ⟨φ x, h⟩, hφ x,
    (congrArg (reductionEquiv W lam hlam) hb).trans ?_⟩
  cases o b with
  | none => exact map_zero _
  | some c => rfl

variable (h : ∀ η, Canon.QuantumGroup.IsCrystalDegree C.toOther η)

/-- **The crystal `B(lam)`.**  There is a bijection `ψ` onto the official crystal such that, for
every element `b`,

* `ψ b` is the class of a vector of `L(lam)` that has the weight of `b`;
* Kashiwara's operators `ẽ_i`, `f̃_i` of the official module take every vector of `L(lam)` with the
  class `ψ b` to a vector with the class `ψ (ẽ_i b)`, `ψ (f̃_i b)`, or zero if `ẽ_i b`, `f̃_i b` is
  zero. -/
theorem exists_crystal_equiv :
    ∃ ψ : Canon.QuantumGroup.highestWeightCrystalSet C.toOther (labels W lam) ≃ crystal W lam hlam,
      ∀ b,
        (∃ x : crystalLattice W lam hlam, (x : IntegrableModule W lam hlam) ∈
            weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
              (IntegrableModule W lam hlam)
              (AddMonoidHom.eval ((Canon.QuantumGroup.highestWeightCrystal (rootDatum W) h
                ⟨lam, hlam⟩).wt b)) ∧
          Submodule.Quotient.mk x = (ψ b).1) ∧
        ∀ (i : I) (x : crystalLattice W lam hlam), Submodule.Quotient.mk x = (ψ b).1 →
          (∃ y : crystalLattice W lam hlam,
            (y : IntegrableModule W lam hlam) = W.kashiwaraE (IntegrableModule W lam hlam) i x ∧
            Submodule.Quotient.mk y =
              ((Canon.QuantumGroup.highestWeightCrystal (rootDatum W) h ⟨lam, hlam⟩).e i b).elim 0
                fun c => (ψ c).1) ∧
          ∃ y : crystalLattice W lam hlam,
            (y : IntegrableModule W lam hlam) = W.kashiwaraF (IntegrableModule W lam hlam) i x ∧
            Submodule.Quotient.mk y =
              ((Canon.QuantumGroup.highestWeightCrystal (rootDatum W) h ⟨lam, hlam⟩).f i b).elim 0
                fun c => (ψ c).1 := by
  have hi := (Canon.QuantumGroup.hasOrthonormalWords_module h (labels W lam)).crystal_isInduced
    (R := rootDatum W) (μ₀ := lam) (W := fun μ => (weightSpace
      (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) W.torusDatum
      (IntegrableModule W lam hlam) (AddMonoidHom.eval μ)).comap
        (HighestWeightLattice.ofOther W lam hlam).toLinearMap) fun w => by
      have hw := prod_kashiwaraF_mem_weightSpace W lam hlam w
      rw [← ofOther_foldr] at hw
      exact hw
  refine ⟨((reductionEquiv W lam hlam).toEquiv.image _).trans
      (Equiv.setCongr (image_highestWeightCrystalSet W lam hlam)), fun b => ⟨?_, fun i x hx =>
    ⟨isInducedMap W lam hlam (HighestWeightLattice.ofOther_kashiwaraE W lam hlam i) (hi.2.1 i) b x
      hx, isInducedMap W lam hlam (HighestWeightLattice.ofOther_kashiwaraF W lam hlam i)
        (hi.2.2.1 i) b x hx⟩⟩⟩
  obtain ⟨x, hx, hb⟩ := hi.1 b
  exact ⟨latticeEquiv W lam hlam x, hx, congrArg (reductionEquiv W lam hlam) hb⟩

end Published3.Links.HighestWeightCrystal
