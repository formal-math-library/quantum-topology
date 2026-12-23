/-
Crystal bases over a vector space with operators, and crystal bases of modules.
-/
import Canon.Lemmas.Crystal.CrystalBasisImage
import Canon.Lemmas.Crystal.NegativeCrystalBasis
import Canon.Lemmas.QuantumGroup.HighestWeight.WeightSpaces
import Canon.Lemmas.QuantumGroup.IntegrableRep
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.OrthonormalBasis

/-!
# Crystal bases relative to given operators, and crystal bases of modules

`Canon.CrystalLattice.IsCrystalBasis W e f L B` is a condition on a lattice `L` of a `ℚ(q)`-vector
space and a set `B` of classes of `L / q L`, for any operators `e i`, `f i` and any subspaces `W μ`.
`QuantumGroup.IsCrystalBasis R M L B` says that `(L, B)` is a crystal basis of a module `M` over a
quantum group.  The second is the first for the weight spaces of `M` and Kashiwara's operators of
`M`, for every module `M`, lattice `L` and set `B`.  In the same way the crystal bases of the
negative part of a quantum group, `QuantumGroup.LusztigAlgebraB.IsCrystalBasis`, are those of the
first kind for the weight spaces and Kashiwara's operators of the negative part.

The two sides have their own copies of the ring `A₀` of the rational functions regular at zero and
of the quotient `L / q L`; these are identified first.

## Main definitions

* `Published2.Links.Crystals.latticeEquiv`: submodules over the two copies of `A₀`.
* `Published2.Links.Crystals.reductionEquiv L`: the two copies of `L / q L`.

## Main statements

* `Published2.Links.Crystals.isCrystalBasis_module_iff`: crystal bases of a module.
* `Published2.Links.Crystals.isCrystalBasis_negativePart_iff`: crystal bases of the negative part.
-/

noncomputable section

namespace Published2.Links.Crystals

open scoped Pointwise
open Canon.CrystalLattice (Reduction reduce)

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]

/-- The submodules of a `ℚ(q)`-vector space over the ring `A₀` of the rational functions regular at
zero, for the two copies of that ring: a submodule and its image have the same elements. -/
def latticeEquiv : Submodule Crystal.regularAtZero V ≃o Submodule Canon.regularAtZero V where
  toFun L :=
    { carrier := L
      add_mem' := L.add_mem
      zero_mem' := L.zero_mem
      smul_mem' := fun c _ hx => L.smul_mem ⟨c, c.2⟩ hx }
  invFun L :=
    { carrier := L
      add_mem' := L.add_mem
      zero_mem' := L.zero_mem
      smul_mem' := fun c _ hx => L.smul_mem ⟨c, c.2⟩ hx }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- A submodule over one copy of `A₀` and its image have the same elements. -/
@[simp]
theorem mem_latticeEquiv {L : Submodule Crystal.regularAtZero V} {x : V} :
    x ∈ latticeEquiv L ↔ x ∈ L :=
  Iff.rfl

/-- The submodule `q L` is the same over the two copies of `A₀`. -/
theorem mem_span_qZero_smul_iff {L : Submodule Crystal.regularAtZero V} (x : L) :
    (⟨x, x.2⟩ : latticeEquiv L) ∈
        (Ideal.span {Canon.qZero} • ⊤ : Submodule Canon.regularAtZero (latticeEquiv L)) ↔
      x ∈ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L) := by
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists,
    Submodule.mem_comap, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, -, hy⟩
    exact ⟨y, y.2, congrArg Subtype.val hy⟩
  · rintro ⟨y, hy, hxy⟩
    exact ⟨⟨y, hy⟩, trivial, Subtype.ext hxy⟩

/-- The quotient `L / q L` of a submodule `L`, over the two copies of `A₀`: the class of an element
of `L` goes to the class of that element. -/
def reductionEquiv (L : Submodule Crystal.regularAtZero V) :
    (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) ≃+
      Reduction (latticeEquiv L) :=
  QuotientAddGroup.congr _ _
    ({ toFun := fun x => ⟨x, x.2⟩
       invFun := fun x => ⟨x, x.2⟩
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl
       map_add' := fun _ _ => rfl } : L ≃+ latticeEquiv L)
    (by
      ext x
      rw [AddSubgroup.mem_map]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (mem_span_qZero_smul_iff y).2 hy
      · intro hx
        exact ⟨⟨x, x.2⟩, (mem_span_qZero_smul_iff (L := L) ⟨x, x.2⟩).1 hx, rfl⟩)

/-- The identification of the two quotients `L / q L` on the class of an element of `L`. -/
@[simp]
theorem reductionEquiv_mk {L : Submodule Crystal.regularAtZero V} (x : L) :
    reductionEquiv L (Submodule.Quotient.mk x) = reduce (⟨x, x.2⟩ : latticeEquiv L) :=
  rfl

/-- The spans of a set over the two copies of `A₀` have the same elements. -/
theorem latticeEquiv_span (S : Set V) :
    latticeEquiv (Submodule.span Crystal.regularAtZero S) =
      Submodule.span Canon.regularAtZero S := by
  refine le_antisymm ?_ (Submodule.span_le.2 Submodule.subset_span)
  rw [← latticeEquiv.le_symm_apply]
  exact Submodule.span_le.2 Submodule.subset_span

/-- A submodule `L` over `A₀` is free with `ℚ(q) ⊗ L = V` exactly when it is the span over `A₀` of a
basis of `V` over `ℚ(q)`. -/
theorem isLattice_latticeEquiv_iff {L : Submodule Crystal.regularAtZero V} :
    Canon.CrystalLattice.IsLattice (latticeEquiv L) ↔
      ∃ S : Set V, LinearIndependent (RatFunc ℚ) (fun x : S => (x : V)) ∧
        Submodule.span (RatFunc ℚ) S = ⊤ ∧ L = Submodule.span Crystal.regularAtZero S := by
  constructor
  · rintro ⟨hfree, hbase⟩
    let b := Module.Free.chooseBasis Canon.regularAtZero (latticeEquiv L)
    have hb : ⇑(hbase.basis b) = fun i => (b i : V) := funext fun i => hbase.basis_apply b i
    refine ⟨Set.range (hbase.basis b), (hbase.basis b).linearIndependent.linearIndepOn_id,
      (hbase.basis b).span_eq, latticeEquiv.injective ?_⟩
    rw [latticeEquiv_span, hb, Set.range_comp' Subtype.val b]
    change _ = Submodule.span Canon.regularAtZero ((latticeEquiv L).subtype '' Set.range b)
    rw [Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  · rintro ⟨S, hS, hspan, rfl⟩
    have h := Canon.CrystalLattice.free_and_isBaseChange_span_basis
      (Module.Basis.mk hS (by rw [Subtype.range_coe, hspan])) Canon.regularAtZero
    rw [Module.Basis.coe_mk, Subtype.range_coe] at h
    rw [latticeEquiv_span]
    exact h

section Weights

variable {κ : Type*} {W : κ → Submodule (RatFunc ℚ) V} {L : Submodule Crystal.regularAtZero V}
  {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))}

/-- The class of an element of `L` lies in a set of classes, for the two ways to write classes. -/
theorem reduce_mem_image_iff (x : L) :
    reduce (⟨x, x.2⟩ : latticeEquiv L) ∈ reductionEquiv L '' B ↔
      (Submodule.Quotient.mk (x : V) : V ⧸ (RatFunc.X : RatFunc ℚ) • L) ∈
        Crystal.toAmbient L '' B := by
  rw [Crystal.mk_mem_image_toAmbient_iff, ← reductionEquiv_mk,
    (reductionEquiv L).injective.mem_set_image]

/-- Two elements of `L` have the same class, for the two ways to write classes. -/
theorem reduce_eq_reduce_iff (x y : L) :
    reduce (⟨x, x.2⟩ : latticeEquiv L) = reduce (⟨y, y.2⟩ : latticeEquiv L) ↔
      (Submodule.Quotient.mk (x : V) : V ⧸ (RatFunc.X : RatFunc ℚ) • L) =
        Submodule.Quotient.mk (y : V) := by
  rw [← Crystal.mk_eq_mk_iff, ← reductionEquiv_mk, ← reductionEquiv_mk,
    (reductionEquiv L).injective.eq_iff]

/-- The parts of an `A₀`-submodule in independent subspaces are independent. -/
theorem iSupIndep_inf_restrictScalars (hW : iSupIndep W) (N : Submodule Canon.regularAtZero V) :
    iSupIndep fun μ => N ⊓ (W μ).restrictScalars Canon.regularAtZero := by
  have h : iSupIndep fun μ => (W μ).restrictScalars Canon.regularAtZero := fun μ => by
    have hμ := hW μ
    rw [← Submodule.disjoint_restrictScalars_iff (S := Canon.regularAtZero)] at hμ
    simpa only [Submodule.restrictScalars_iSup] using hμ
  exact h.mono fun μ => inf_le_right

/-- A lattice is the sum of its parts in the subspaces `W μ`, for the two copies of `A₀`. -/
theorem iSup_inf_restrictScalars_eq_iff :
    ⨆ μ, latticeEquiv L ⊓ (W μ).restrictScalars Canon.regularAtZero = latticeEquiv L ↔
      L = ⨆ μ, L ⊓ (W μ).restrictScalars Crystal.regularAtZero := by
  have hsum : latticeEquiv (⨆ μ, L ⊓ (W μ).restrictScalars Crystal.regularAtZero) =
      ⨆ μ, latticeEquiv L ⊓ (W μ).restrictScalars Canon.regularAtZero := by
    rw [latticeEquiv.map_iSup]
    rfl
  rw [← hsum, latticeEquiv.injective.eq_iff, eq_comm]

/-- Every member of a set of classes is the class of an element of `L` in some `W μ`, for the two
ways to write classes. -/
theorem forall_exists_reduce_eq_iff :
    (∀ b ∈ reductionEquiv L '' B, ∃ μ, ∃ x : latticeEquiv L, (x : V) ∈ W μ ∧ reduce x = b) ↔
      ∀ b ∈ Crystal.toAmbient L '' B, ∃ μ, ∃ x ∈ L, x ∈ W μ ∧ Submodule.Quotient.mk x = b := by
  rw [Set.forall_mem_image, Set.forall_mem_image]
  refine forall₂_congr fun b _ => exists_congr fun μ => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  constructor
  · rintro ⟨x, hx, hxb⟩
    exact ⟨x, x.2, hx, (reduce_eq_reduce_iff (L := L) ⟨x, x.2⟩ y).1 hxb⟩
  · rintro ⟨x, hxL, hx, hxb⟩
    exact ⟨⟨x, hxL⟩, hx, (reduce_eq_reduce_iff ⟨x, hxL⟩ y).2 hxb⟩

/-- For independent subspaces `W μ`, a lattice with a set of classes is compatible with them exactly
when the lattice is the sum of its parts in the `W μ` and every class of the set is the class of an
element of one of these parts. -/
theorem isWeightCompatible_iff (hW : iSupIndep W) :
    Canon.CrystalLattice.IsWeightCompatible W (latticeEquiv L) (reductionEquiv L '' B) ↔
      (L = ⨆ μ, L ⊓ (W μ).restrictScalars Crystal.regularAtZero) ∧
        ∀ b ∈ Crystal.toAmbient L '' B, ∃ μ, ∃ x ∈ L, x ∈ W μ ∧ Submodule.Quotient.mk x = b :=
  (and_iff_right (iSupIndep_inf_restrictScalars hW _)).trans
    (and_congr iSup_inf_restrictScalars_eq_iff forall_exists_reduce_eq_iff)

end Weights

/-- Every vector is in exactly one way a rational combination of members of a set `B` exactly when
`B` is linearly independent over `ℚ` and spans the space. -/
theorem forall_existsUnique_sum_smul_iff {Q : Type*} [AddCommGroup Q] [Module ℚ Q] {B : Set Q} :
    (∀ x : Q, ∃! c : Q →₀ ℚ, ↑c.support ⊆ B ∧ (c.sum fun b r => r • b) = x) ↔
      LinearIndependent ℚ (fun b : B => (b : Q)) ∧ Submodule.span ℚ B = ⊤ := by
  change _ ↔ LinearIndepOn ℚ id B ∧ _
  rw [linearIndepOn_iff]
  constructor
  · intro h
    refine ⟨fun c hc h0 => (h 0).unique ⟨hc, h0⟩ ⟨by simp, by simp⟩, eq_top_iff.2 fun x _ => ?_⟩
    obtain ⟨c, hc, -⟩ := h x
    exact Submodule.mem_span_set.2 ⟨c, hc⟩
  · rintro ⟨hind, hspan⟩ x
    obtain ⟨c, hc, hx⟩ := Submodule.mem_span_set.1 (hspan.symm ▸ Submodule.mem_top : x ∈ _)
    refine ⟨c, ⟨hc, hx⟩, fun d ⟨hd, hdx⟩ => sub_eq_zero.1 (hind (d - c) (sub_mem hd hc) ?_)⟩
    rw [map_sub, sub_eq_zero]
    exact hdx.trans hx.symm

section Basis

variable [Module ℚ V] {L : Submodule Crystal.regularAtZero V}
  {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))}

/-- A set of classes is a basis of `L / q L` over `ℚ`, for the two ways to say so. -/
theorem isReductionBasis_image_iff :
    Canon.CrystalLattice.IsReductionBasis (reductionEquiv L '' B) ↔
      LinearIndependent ℚ
          (fun b : B => (b : ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))) ∧
        Submodule.span ℚ B = ⊤ := by
  have e : ∀ c : Reduction (latticeEquiv L) →₀ ℚ,
      (c.sum fun b r => algebraMap ℚ Canon.regularAtZero r • b) = c.sum fun b r => r • b :=
    fun c => Finsupp.sum_congr fun b _ => algebraMap_smul _ _ _
  simp only [Canon.CrystalLattice.IsReductionBasis, e]
  rw [forall_existsUnique_sum_smul_iff]
  let φ : (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) ≃ₗ[ℚ]
      Reduction (latticeEquiv L) :=
    { reductionEquiv L with map_smul' := map_rat_smul (reductionEquiv L) }
  change LinearIndepOn ℚ id (φ '' B) ∧ Submodule.span ℚ (φ.toLinearMap '' B) = ⊤ ↔ _
  rw [← linearIndepOn_iff_image φ.injective.injOn, Submodule.span_image]
  exact and_congr (φ.toLinearMap.linearIndependent_iff φ.ker) Submodule.map_eq_top_iff

variable {κ ι : Type*} {W : κ → Submodule (RatFunc ℚ) V} {e f : ι → Module.End (RatFunc ℚ) V}

/-- The two sets of conditions on a crystal basis `(L, B)` of a vector space with operators `e i`,
`f i` and independent subspaces `W μ`. -/
theorem isCrystalBasis_iff (hW : iSupIndep W) :
    Canon.CrystalLattice.IsCrystalBasis W e f (latticeEquiv L) (reductionEquiv L '' B) ↔
      Crystal.IsCrystalBasis W e f L (Crystal.toAmbient L '' B) := by
  constructor
  · intro h
    obtain ⟨hsum, hmem⟩ := (isWeightCompatible_iff hW).1 h.weight
    obtain ⟨hind, hspan⟩ := isReductionBasis_image_iff.1 h.basis
    exact
      { lattice := isLattice_latticeEquiv_iff.1 h.lattice
        basis_indep := Crystal.linearIndependent_image_toAmbient_iff.2 hind
        basis_span := Crystal.span_eq_top_iff_forall_mk_mem_span.1 hspan
        basis_mem := hmem
        weight_sum := hsum
        stable_e := h.e_mem
        stable_f := h.f_mem
        e_basis := fun i x hx hxB =>
          (h.e_reduction i _ ((reduce_mem_image_iff ⟨x, hx⟩).2 hxB)).symm.imp
            (reduce_mem_image_iff ⟨e i x, h.e_mem i x hx⟩).1
            (reduce_eq_reduce_iff ⟨e i x, h.e_mem i x hx⟩ 0).1
        f_basis := fun i x hx hxB =>
          (h.f_reduction i _ ((reduce_mem_image_iff ⟨x, hx⟩).2 hxB)).symm.imp
            (reduce_mem_image_iff ⟨f i x, h.f_mem i x hx⟩).1
            (reduce_eq_reduce_iff ⟨f i x, h.f_mem i x hx⟩ 0).1
        f_eq_iff := fun i x hx y hy hxB hyB =>
          (reduce_eq_reduce_iff ⟨f i x, h.f_mem i x hx⟩ ⟨y, hy⟩).symm.trans
            ((h.f_eq_iff i _ ((reduce_mem_image_iff ⟨x, hx⟩).2 hxB) _
              ((reduce_mem_image_iff ⟨y, hy⟩).2 hyB)).trans
            (reduce_eq_reduce_iff ⟨e i y, h.e_mem i y hy⟩ ⟨x, hx⟩)) }
  · intro h
    exact
      { lattice := isLattice_latticeEquiv_iff.2 h.lattice
        basis := isReductionBasis_image_iff.2
          ⟨Crystal.linearIndependent_image_toAmbient_iff.1 h.basis_indep,
            Crystal.span_eq_top_iff_forall_mk_mem_span.2 h.basis_span⟩
        weight := (isWeightCompatible_iff hW).2 ⟨h.weight_sum, h.basis_mem⟩
        e_mem := h.stable_e
        f_mem := h.stable_f
        e_reduction := fun i => by
          rintro _ ⟨b, hb, rfl⟩
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ b
          exact ((h.e_basis i x x.2 ((Crystal.mk_mem_image_toAmbient_iff x).2 hb)).imp
            (reduce_mem_image_iff ⟨e i x, h.stable_e i x x.2⟩).2
            (reduce_eq_reduce_iff ⟨e i x, h.stable_e i x x.2⟩ 0).2).symm
        f_reduction := fun i => by
          rintro _ ⟨b, hb, rfl⟩
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ b
          exact ((h.f_basis i x x.2 ((Crystal.mk_mem_image_toAmbient_iff x).2 hb)).imp
            (reduce_mem_image_iff ⟨f i x, h.stable_f i x x.2⟩).2
            (reduce_eq_reduce_iff ⟨f i x, h.stable_f i x x.2⟩ 0).2).symm
        f_eq_iff := fun i => by
          rintro _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ b
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b'
          exact (reduce_eq_reduce_iff ⟨f i x, h.stable_f i x x.2⟩ y).trans
            ((h.f_eq_iff i x x.2 y y.2 ((Crystal.mk_mem_image_toAmbient_iff x).2 hb)
              ((Crystal.mk_mem_image_toAmbient_iff y).2 hb')).trans
            (reduce_eq_reduce_iff ⟨e i y, h.stable_e i y y.2⟩ x).symm) }

end Basis

section Modules

open QuantumGroup

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}

/-- The pair `(L, B)` is a crystal basis of the module `M` over a quantum group exactly when it is a
crystal basis relative to Kashiwara's operators `ẽ_i`, `f̃_i` and to the weight spaces of `M`.  This
holds for every module, lattice and set of classes. -/
theorem isCrystalBasis_module_iff (R : LatticeDatum C Λ) (M : Type*) [AddCommGroup M]
    [Module (RatFunc ℚ) M] [Module ℚ M]
    [Module (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) M]
    [IsScalarTower (RatFunc ℚ)
      (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) M]
    (L : Submodule Crystal.regularAtZero M)
    (B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))) :
    Canon.CrystalLattice.IsCrystalBasis
        (weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M)
        (Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M)
        (Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M)
        (latticeEquiv L) (reductionEquiv L '' B) ↔
      IsCrystalBasis R M L B :=
  (isCrystalBasis_iff (iSupIndep_weightSpace IntegrableModule.mk0_X_pow_ne_one)).trans
    isCrystalBasis_iff_ambient.symm

/-- The pair `(L, B)` is a crystal basis of the negative part `f` of a quantum group exactly when it
is a crystal basis relative to Kashiwara's operators `ẽ_i`, `f̃_i` and to the weight spaces of
`f`. -/
theorem isCrystalBasis_negativePart_iff (L : Submodule Crystal.regularAtZero (LusztigAlgebraB C))
    (B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))) :
    Canon.CrystalLattice.IsCrystalBasis (LusztigAlgebraB.weightSpace C)
        (LusztigAlgebraB.kashiwaraE C) (LusztigAlgebraB.kashiwaraF C)
        (latticeEquiv L) (reductionEquiv L '' B) ↔
      LusztigAlgebraB.IsCrystalBasis C L B :=
  (isCrystalBasis_iff (LusztigAlgebraB.iSupIndep_weightSpace C)).trans
    LusztigAlgebraB.isCrystalBasis_iff_ambient.symm

end Modules

end Published2.Links.Crystals
