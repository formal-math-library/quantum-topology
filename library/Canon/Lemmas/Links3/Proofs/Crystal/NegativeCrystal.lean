import Canon.Lemmas.Links3.Proofs.Crystal.KashiwaraHalf

/-!
# The crystal of the negative half

The crystal `B(∞)` is the set of the non-zero classes `f̃_{i₁} ⋯ f̃_{i_l} 1` in `L(∞) / q L(∞)`.
The isomorphism `QuantumGroup.LusztigAlgebraB.ofOther` of the two forms of the negative half of a
quantum group induces an isomorphism of the quotients, which takes `Canon.NegativeHalf.crystalSet`
onto `QuantumGroup.LusztigAlgebraB.crystal`.

## Main results

* `Published3.Links.NegativeCrystal.reductionEquiv`: the isomorphism of the quotients.
* `Published3.Links.NegativeCrystal.image_crystalSet`: it takes the crystal onto the crystal.
-/

noncomputable section

open QuantumGroup
open scoped Pointwise

namespace Published3.Links.NegativeCrystal

/-- The element `q` of the ring of rational functions regular at `q = 0`. -/
abbrev qZero : Crystal.regularAtZero := Canon.qZero

/-- The elements of an `A₀`-lattice `L` that lie in `q L`. -/
theorem span_qZero_smul_top {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
    (L : Submodule Crystal.regularAtZero M) :
    (Ideal.span {qZero} • ⊤ : Submodule Crystal.regularAtZero L) =
      Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L) := by
  ext x
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists,
    Submodule.mem_comap, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, -, rfl⟩
    exact ⟨y, y.2, rfl⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨⟨y, hy⟩, trivial, Subtype.ext h⟩

variable {I : Type*} (C : CartanDatum I)

/-- The lattice `L(∞)` in the algebra presented by the quantum Serre relations. -/
abbrev otherLattice : Submodule Crystal.regularAtZero (Canon.NegativeHalf C.toOther) :=
  Canon.NegativeHalf.crystalLattice C.toOther

/-- The isomorphism of the lattices `L(∞)` in the two forms of the negative half. -/
def latticeEquiv : otherLattice C ≃ₗ[Crystal.regularAtZero] LusztigAlgebraB.crystalLattice C :=
  ((LusztigAlgebraB.ofOther C).toLinearEquiv.restrictScalars Crystal.regularAtZero).ofSubmodules
    (otherLattice C) (LusztigAlgebraB.crystalLattice C) <| by
    ext y
    obtain ⟨x, rfl⟩ := (LusztigAlgebraB.ofOther C).surjective y
    refine ((LusztigAlgebraB.ofOther C).injective.mem_set_image).trans ?_
    exact (KashiwaraHalf.ofOther_mem_crystalLattice_iff C x).symm

/-- The isomorphism of the lattices takes `q L(∞)` onto `q L(∞)`. -/
theorem map_span_smul_top :
    Submodule.map (latticeEquiv C).toLinearMap
        (Ideal.span {qZero} • ⊤ : Submodule Crystal.regularAtZero (otherLattice C)) =
      Submodule.comap (LusztigAlgebraB.crystalLattice C).subtype
        ((RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C) := by
  rw [← span_qZero_smul_top, Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]

/-- The isomorphism of the quotients `L(∞) / q L(∞)` in the two forms of the negative half. -/
def reductionEquiv :
    Canon.CrystalLattice.Reduction (Canon.NegativeHalf.crystalLattice C.toOther) ≃+
      (LusztigAlgebraB.crystalLattice C ⧸
        Submodule.comap (LusztigAlgebraB.crystalLattice C).subtype
          ((RatFunc.X : RatFunc ℚ) • LusztigAlgebraB.crystalLattice C)) :=
  (Submodule.Quotient.equiv (M := otherLattice C) (Ideal.span {qZero} • ⊤) _ (latticeEquiv C)
    (map_span_smul_top C)).toAddEquiv

/-- The isomorphism of the quotients takes the class of `x` to the class of the image of `x`. -/
theorem reductionEquiv_reduce (x : Canon.NegativeHalf.crystalLattice C.toOther) :
    reductionEquiv C (Canon.CrystalLattice.reduce x) =
      Submodule.Quotient.mk (latticeEquiv C x) :=
  rfl

/-- **The crystal `B(∞)`.**  The isomorphism of the quotients `L(∞) / q L(∞)` takes the crystal of
the algebra presented by the quantum Serre relations onto that of Lusztig's algebra. -/
theorem image_crystalSet :
    reductionEquiv C '' Canon.NegativeHalf.crystalSet C.toOther = LusztigAlgebraB.crystal C := by
  ext b
  constructor
  · rintro ⟨_, ⟨h0, w, rfl⟩, rfl⟩
    refine ⟨(map_ne_zero_iff _ (reductionEquiv C).injective).2 h0, w,
      latticeEquiv C ⟨_, Canon.CrystalLattice.foldr_mem_wordLattice _ _ w⟩,
      KashiwaraHalf.ofOther_foldr_one C w, rfl⟩
  · rintro ⟨h0, w, x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := (latticeEquiv C).surjective x
    have hy : (y : Canon.NegativeHalf C.toOther) =
        w.foldr (fun i => Canon.NegativeHalf.kashiwaraF C.toOther i) 1 :=
      (LusztigAlgebraB.ofOther C).injective (hx.trans (KashiwaraHalf.ofOther_foldr_one C w).symm)
    refine ⟨Canon.CrystalLattice.reduce y, ⟨?_, w, ?_⟩, rfl⟩
    · exact (map_ne_zero_iff _ (reductionEquiv C).injective).1 h0
    · exact congrArg Canon.CrystalLattice.reduce (Subtype.ext hy.symm)

end Published3.Links.NegativeCrystal
