/-
The tilting modules form a spherical category at every unit of a field of characteristic zero.
-/
import Canon.Lemmas.Hopf.FDRepBlocks
import Canon.Lemmas.RootSystem.WeylCharacterValue
import Canon.Lemmas.Tilting.AdditiveSpherical
import Canon.Lemmas.Tilting.Character.Trace
import Canon.Lemmas.Tilting.General.Indecomposable
import Canon.Lemmas.Tilting.General.RadicalNegligible
import Canon.Lemmas.Tilting.Spine.WeylFactorsTensor

/-!
# Quantum traces on tilting modules at an arbitrary unit

Let `C` be a Cartan datum of finite type, `k` a field of characteristic zero and `ζ` any unit
of `k`. The endomorphisms of an indecomposable tilting module are scalars up to nilpotent
endomorphisms, since its highest weight has multiplicity one, and the weight multiplicities of a
tilting module are invariant under the Weyl group. So the trace of `K_{2ρ} ∘ f` and the trace of
`K_{-2ρ} ∘ f` agree for every endomorphism `f` of a tilting module. Neither a root of `ζ` nor a
braiding is needed.

* `Published.Links.Tilting.exists_isNilpotent_sub_smul`: the endomorphisms of an indecomposable
  tilting module.
* `Published.Links.Tilting.quantumTrace_neg_twoRho_eq`: the two quantum traces agree.
* `Published.Links.Tilting.isSpherical_isTilting`: the tilting modules form a spherical category.
* `Published.Links.Tilting.mem_negligible_iff`: the negligible morphisms of that category.
-/

universe u

namespace Published.Links.Tilting

open QuantumGroup CategoryTheory MonoidalCategory _root_.Tilting

variable {I : Type*} [Fintype I] (C : CartanDatum I) {k : Type u} [Field k] [Algebra ℚ k]
  (ζ : kˣ)

/-- Every endomorphism of an indecomposable tilting module is a scalar plus a nilpotent
endomorphism: it acts on the line of the highest weight by a scalar `c`, so that `f - c` is not
injective, and is nilpotent by Fitting's lemma. -/
theorem exists_isNilpotent_sub_smul (hC : C.IsFiniteType) {x : I → ℤ}
    {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)}
    (h : IsIndecomposableTilting C ζ x M) (f : M ⟶ M) :
    ∃ c : k, IsNilpotent (f - c • 𝟙 M).1 := by
  obtain ⟨hM, ⟨hnt, hind⟩, -, -⟩ := h
  obtain ⟨y, -, -, hy⟩ := exists_isIndecomposableTilting_of_isFiniteType C ζ hC hM hnt hind
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.1 hy
  obtain ⟨c, hc⟩ := hv ⟨f.1 v.1, RestrictedUq.map_weightSpace_le f.2 y ⟨v.1, v.2, rfl⟩⟩
  refine ⟨c, (Hopf.FDRep.isNilpotent_or_isIso_of_indecomposable hind (f - c • 𝟙 M)).resolve_right
    fun hiso => hv0 (Subtype.ext
      ((Hopf.FDRep.bijective_of_isIso (f - c • 𝟙 M)).1 ?_))⟩
  change f.1 v.1 - c • v.1 = (f - c • 𝟙 M).1 0
  rw [map_zero, sub_eq_zero]
  exact (congrArg Subtype.val hc).symm

/-- On a tilting module the elements `K_{2ρ}` and `K_{-2ρ}` have the same trace. -/
theorem trace_K_neg_twoRho_eq (hC : C.IsFiniteType)
    {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)} (hM : isTilting C ζ M) :
    LinearMap.trace k M.V (M.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ (-C.twoRho))) =
      LinearMap.trace k M.V (M.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho)) := by
  classical
  obtain ⟨n, y, hy, hch⟩ := exists_character_eq_sum_of_isTilting C ζ hC hM
  rw [RestrictedUq.trace_K_eq_finsum M.ρ hM.1, RestrictedUq.trace_K_eq_finsum M.ρ hM.1,
    ← C.evalWeight_apply, ← C.evalWeight_apply, hch, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [C.evalWeight_apply, C.evalWeight_apply, C.finsum_coeff_weylCharacter_neg_twoRho ζ hC]

omit [Algebra ℚ k] in
/-- The quantum trace at any element is cyclic: `f ≫ g` and `g ≫ f` have the same trace. -/
theorem quantumTrace_comp_comm {A : Type*} [Ring A] [Algebra k A] (a : A) {M N : Hopf.FDRep k A}
    (f : M ⟶ N) (g : N ⟶ M) :
    Hopf.quantumTraceB M.ρ a (f ≫ g).1 = Hopf.quantumTraceB N.ρ a (g ≫ f).1 := by
  change LinearMap.trace k M.V (M.ρ a ∘ₗ (g.1 ∘ₗ f.1)) =
    LinearMap.trace k N.V (N.ρ a ∘ₗ (f.1 ∘ₗ g.1))
  rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, f.2,
    LinearMap.comp_assoc]

/-- **The two quantum traces agree on the tilting modules.** For a Cartan datum of finite type, at
every unit of a field of characteristic zero, the trace of `K_{-2ρ} ∘ f` is the trace of
`K_{2ρ} ∘ f` for every endomorphism `f` of a tilting module. -/
theorem quantumTrace_neg_twoRho_eq (hC : C.IsFiniteType)
    {M : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k ζ)} (hM : isTilting C ζ M)
    (f : M ⟶ M) :
    Hopf.quantumTraceB M.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ (-C.twoRho)) f.1 =
      Hopf.quantumTraceB M.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) f.1 := by
  refine isTilting_induction_of_isFiniteType C ζ hC (fun M => ∀ f : M ⟶ M,
    Hopf.quantumTraceB M.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ (-C.twoRho)) f.1 =
      Hopf.quantumTraceB M.ρ (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) f.1)
    ?_ ?_ ?_ ?_ M hM f
  · -- the zero modules
    intro M hsub f
    have h0 : f.1 = 0 := LinearMap.ext fun v => Subsingleton.elim _ _
    rw [h0, Hopf.quantumTraceB, Hopf.quantumTraceB, LinearMap.comp_zero, LinearMap.comp_zero]
  · -- the indecomposable tilting modules
    intro x M hx f
    obtain ⟨c, hc⟩ := exists_isNilpotent_sub_smul C ζ hC hx f
    have key : ∀ a : RestrictedUq (RootDatum.rootLattice C) k ζ,
        Hopf.quantumTraceB M.ρ a f.1 = c * LinearMap.trace k M.V (M.ρ a) := by
      intro a
      have h1 : f.1 = (f - c • 𝟙 M).1 + c • LinearMap.id :=
        LinearMap.ext fun v => (sub_add_cancel (f.1 v) (c • v)).symm
      have h2 := Hopf.FDRep.quantumTraceB_eq_zero_of_isNilpotent a hc
      rw [Hopf.quantumTraceB] at h2 ⊢
      rw [h1, LinearMap.comp_add, map_add, h2, zero_add, LinearMap.comp_smul, LinearMap.comp_id,
        map_smul, smul_eq_mul]
    rw [key, key, trace_K_neg_twoRho_eq C ζ hC hx.1]
  · -- direct sums
    intro M N hM hN f
    let b := Hopf.FDRep.prodBicone M N
    have key : ∀ a : RestrictedUq (RootDatum.rootLattice C) k ζ,
        Hopf.quantumTraceB (Hopf.FDRep.prod M N).ρ a f.1 =
          Hopf.quantumTraceB M.ρ a (b.inl ≫ f ≫ b.fst).1 +
            Hopf.quantumTraceB N.ρ a (b.inr ≫ f ≫ b.snd).1 := by
      intro a
      rw [quantumTrace_comp_comm a b.inl, quantumTrace_comp_comm a b.inr, Hopf.quantumTraceB,
        Hopf.quantumTraceB, Hopf.quantumTraceB, ← map_add, ← LinearMap.comp_add]
      refine congrArg (fun g => LinearMap.trace k _ ((Hopf.FDRep.prod M N).ρ a ∘ₗ g)) ?_
      exact LinearMap.ext fun v => Prod.ext (add_zero (f.1 v).1).symm (zero_add (f.1 v).2).symm
    rw [key, key, hM, hN]
  · -- isomorphic representations
    rintro M N ⟨e⟩ hM f
    have key : ∀ a : RestrictedUq (RootDatum.rootLattice C) k ζ,
        Hopf.quantumTraceB N.ρ a f.1 = Hopf.quantumTraceB M.ρ a (e.hom ≫ f ≫ e.inv).1 := by
      intro a
      rw [quantumTrace_comp_comm, Category.assoc, e.inv_hom_id, Category.comp_id]
    rw [key, key, hM]

/-- **The tilting modules form a spherical category**, for a Cartan datum of finite type at every
unit `ζ` of a field of characteristic zero. -/
theorem isSpherical_isTilting [Fact C.IsFiniteType]
    [Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ)] [(isTilting C ζ).IsMonoidal] :
    IsSpherical (isTilting C ζ).FullSubcategory where
  leftTrace_eq_rightTrace {X} f := by
    rw [RestrictedUq.leftTrace_eq_smul, RestrictedUq.rightTrace_eq_smul,
      quantumTrace_neg_twoRho_eq C ζ Fact.out X.property]

/-- For a Cartan datum of finite type, at every unit `ζ` of a field of characteristic zero, a
homomorphism `f : X ⟶ Y` of tilting modules belongs to the ideal of negligible morphisms exactly
when the trace of `K_{2ρ} ∘ g ∘ f` is zero for every `g : Y ⟶ X`. -/
theorem mem_negligible_iff [Fact C.IsFiniteType]
    [Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ)] [(isTilting C ζ).IsMonoidal]
    {X Y : (isTilting C ζ).FullSubcategory} (f : X ⟶ Y) :
    f ∈ (TensorIdeal.negligible k (isTilting C ζ).FullSubcategory).hom X Y ↔
      ∀ g : Y ⟶ X, Hopf.quantumTraceB X.obj.ρ
        (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) (f ≫ g).hom.1 = 0 := by
  have : IsSpherical (isTilting C ζ).FullSubcategory := isSpherical_isTilting C ζ
  rw [TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero f]
  refine forall_congr' fun g => ?_
  rw [IsSpherical.leftTrace_eq_rightTrace, RestrictedUq.rightTrace_eq_smul]
  exact ⟨fun h => TensorCat.smul_id_injective k
    (RestrictedUq.id_tensorUnit_fullSubcategory_ne_zero C ζ (isTilting C ζ))
    (h.trans (zero_smul k _).symm), fun h => by rw [h, zero_smul]⟩

end Published.Links.Tilting
