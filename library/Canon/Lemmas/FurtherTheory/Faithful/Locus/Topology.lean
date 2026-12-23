/-
The topology of the moduli space of flat SU(n)-connections with central holonomy.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Slice
import Canon.Lemmas.Gauge.SimpleGroup
import Mathlib.Topology.Maps.OpenQuotient

/-!
# The topology of the moduli space

The moduli space is a compact Hausdorff space, the projection of the representations to their
classes is open, and a representation is determined by its values on the generators, with the
topology of their matrices.

## Main results

* `FurtherTheory.Faithful.isOpenQuotientMap_mk`: the projection is open.
* `FurtherTheory.Faithful.t2Space_moduli`, `FurtherTheory.Faithful.compactSpace_moduli`.
* `FurtherTheory.Faithful.isOpenQuotientMap_toModuli`: the projection over the irreducible locus.
* `FurtherTheory.Faithful.exists_tuple_eq`: the tuples that come from representations.
-/

open Filter Topology Matrix FlatConnection Set QuantumRep.SUn

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- `SU(n)` is compact. -/
theorem compactSpace_su : CompactSpace (specialUnitaryGroup (Fin n) ℂ) :=
  isCompact_iff_compactSpace.1 Gauge.isCompact_specialUnitaryGroup

/-- `SU(n)` is a topological group. -/
theorem isTopologicalGroup_su : IsTopologicalGroup (specialUnitaryGroup (Fin n) ℂ) where
  continuous_inv := continuous_induced_rng.2
    (show Continuous fun A : specialUnitaryGroup (Fin n) ℂ => star A.1 from
      continuous_star.comp continuous_subtype_val)

attribute [local instance] compactSpace_su isTopologicalGroup_su

/-- The representations with a given central holonomy form a closed set of tuples. -/
theorem isClosed_centralHolonomyVariety : IsClosed
    (centralHolonomyVariety g _ (specialUnitaryCentre n d) :
      Set (Option (Fin g × Fin 2) → specialUnitaryGroup (Fin n) ℂ)) := by
  have hc : ∀ w : FreeGroup (Option (Fin g × Fin 2)),
      Continuous fun ρ : Option (Fin g × Fin 2) → specialUnitaryGroup (Fin n) ℂ =>
        FreeGroup.lift ρ w := fun w => by
    induction w using FreeGroup.induction_on with
    | C1 => simpa using continuous_const
    | of x => simpa using continuous_apply x
    | inv_of x h =>
      simp only [map_inv, FreeGroup.lift_apply_of]
      exact (continuous_apply x).inv
    | mul v w hv hw =>
      simp only [map_mul]
      exact hv.mul hw
  have h : (centralHolonomyVariety g _ (specialUnitaryCentre n d) :
      Set (Option (Fin g × Fin 2) → specialUnitaryGroup (Fin n) ℂ)) =
      (⋂ r ∈ surfaceExtensionRels g, {ρ | FreeGroup.lift ρ r = 1}) ∩
        {ρ | ρ none = (specialUnitaryCentre n d).1} := by
    ext ρ
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]
    rfl
  rw [h]
  exact (isClosed_biInter fun r _ => isClosed_eq (hc r) continuous_const).inter
    (isClosed_eq (continuous_apply none) continuous_const)

/-- The representations with a given central holonomy form a compact space. -/
theorem compactSpace_variety :
    CompactSpace (centralHolonomyVariety g _ (specialUnitaryCentre n d)) :=
  isCompact_iff_compactSpace.1 isClosed_centralHolonomyVariety.isCompact

attribute [local instance] compactSpace_variety

/-- Conjugation of representations is continuous. -/
theorem continuous_conj : Continuous fun p : specialUnitaryGroup (Fin n) ℂ ×
    centralHolonomyVariety g _ (specialUnitaryCentre n d) => ConjAct.toConjAct p.1 • p.2 := by
  have h (x : Option (Fin g × Fin 2)) : Continuous fun p : specialUnitaryGroup (Fin n) ℂ ×
      centralHolonomyVariety g _ (specialUnitaryCentre n d) => p.2.1 x :=
    (continuous_apply x).comp (continuous_subtype_val.comp continuous_snd)
  exact continuous_induced_rng.2 (continuous_pi fun x =>
    (continuous_fst.mul (h x)).mul continuous_fst.inv)

/-- **The projection of the representations to the moduli space is open.** -/
theorem isOpenQuotientMap_mk : IsOpenQuotientMap
    (Quotient.mk'' : centralHolonomyVariety g _ (specialUnitaryCentre n d) →
      SpecialUnitaryModuli g n d) := by
  refine ⟨Quotient.mk''_surjective, continuous_quotient_mk', fun W hW => ?_⟩
  have h : (Quotient.mk'' : centralHolonomyVariety g _ (specialUnitaryCentre n d) →
      SpecialUnitaryModuli g n d) ⁻¹' (Quotient.mk'' '' W) =
      ⋃ k : specialUnitaryGroup (Fin n) ℂ, (fun ρ => ConjAct.toConjAct k • ρ) ⁻¹' W := by
    ext ρ
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨ρ', hρ', h⟩
      obtain ⟨k, hk⟩ := Quotient.exact h
      have hk' : k • ρ = ρ' := hk
      exact ⟨ConjAct.ofConjAct k, by
        show ConjAct.toConjAct (ConjAct.ofConjAct k) • ρ ∈ W
        rwa [ConjAct.toConjAct_ofConjAct, hk']⟩
    · rintro ⟨k, hk⟩
      exact ⟨_, hk, Quotient.sound ⟨_, rfl⟩⟩
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
  exact h ▸ isOpen_iUnion fun k => hW.preimage
    (continuous_conj.comp (continuous_const.prodMk continuous_id))

/-- **The moduli space is Hausdorff.** -/
theorem t2Space_moduli : T2Space (SpecialUnitaryModuli g n d) := by
  rw [t2Space_iff_of_isOpenQuotientMap isOpenQuotientMap_mk]
  have h : {q : centralHolonomyVariety g _ (specialUnitaryCentre n d) ×
      centralHolonomyVariety g _ (specialUnitaryCentre n d) |
        (Quotient.mk'' q.1 : SpecialUnitaryModuli g n d) = Quotient.mk'' q.2} =
      range fun p : specialUnitaryGroup (Fin n) ℂ ×
        centralHolonomyVariety g _ (specialUnitaryCentre n d) =>
          (ConjAct.toConjAct p.1 • p.2, p.2) := by
    ext ⟨ρ, ρ'⟩
    constructor
    · intro h
      obtain ⟨k, hk⟩ := Quotient.exact h
      exact ⟨(ConjAct.ofConjAct k, ρ'), Prod.ext hk rfl⟩
    · rintro ⟨⟨k, σ⟩, hk⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hk
      exact Quotient.sound ⟨_, rfl⟩
  rw [h]
  exact (isCompact_range (continuous_conj.prodMk continuous_snd)).isClosed

/-- **The moduli space is compact.** -/
theorem compactSpace_moduli : CompactSpace (SpecialUnitaryModuli g n d) :=
  isOpenQuotientMap_mk.surjective.compactSpace isOpenQuotientMap_mk.continuous

/-- A representation whose class is in the irreducible locus is irreducible. -/
theorem isIrreducible_of_mk_mem {ρ : centralHolonomyVariety g _ (specialUnitaryCentre n d)}
    (h : (Quotient.mk'' ρ : SpecialUnitaryModuli g n d) ∈ irreducibleModuli g n d) :
    IsIrreducible ρ.1 := by
  obtain ⟨ρ', hρ', h'⟩ := h
  obtain ⟨k, hk⟩ := Quotient.exact h'
  have hk' : ∀ x, ConjAct.ofConjAct k * ρ.1 x * (ConjAct.ofConjAct k)⁻¹ = ρ'.1 x := fun x =>
    congrFun (congrArg Subtype.val hk) x
  rw [isIrreducible_iff hρ'.1]
  intro X hX
  have h1 := (isIrreducible_iff hρ'.1 _).1 hρ' (suAd n (ConjAct.ofConjAct k) X) fun x => by
    rw [← hk' x, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul,
      Module.End.mul_apply, hX]
  simpa using congrArg (suAd n (ConjAct.ofConjAct k)⁻¹) h1

/-- The projection of the irreducible representations to the irreducible locus is open. -/
theorem isOpenQuotientMap_toModuli : IsOpenQuotientMap
    (IrreducibleRep.toModuli : IrreducibleRep g n d → irreducibleModuli g n d) := by
  refine ⟨?_, ?_, fun W hW => ?_⟩
  · rintro ⟨_, ρ, hρ, rfl⟩
    exact ⟨⟨ρ, hρ⟩, rfl⟩
  · exact continuous_induced_rng.2 (isOpenQuotientMap_mk.continuous.comp continuous_subtype_val)
  · obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.1 hW
    refine isOpen_induced_iff.2 ⟨_, isOpenQuotientMap_mk.isOpenMap W' hW', ?_⟩
    ext m
    constructor
    · rintro ⟨ρ, hρ, hm⟩
      have h1 := isIrreducible_of_mk_mem (ρ := ρ) (by rw [hm]; exact m.2)
      exact ⟨⟨ρ, h1⟩, hρ, Subtype.ext hm⟩
    · rintro ⟨ρ, hρ, rfl⟩
      exact ⟨ρ.1, hρ, rfl⟩

/-- The values of a representation on the generators of the surface group. -/
def tuple (ρ : IrreducibleRep g n d) : Tuple g n := fun x => ρ.1.1 (some x)

/-- The matrices of a representation. -/
theorem values_tuple (ρ : IrreducibleRep g n d) (x : Fin g × Fin 2) :
    values (tuple ρ) x = ρ.holonomy (FreeGroup.of x) := by
  rw [IrreducibleRep.holonomy, FreeGroup.lift_apply_of]
  rfl

/-- The topology of the irreducible representations is that of their values on the generators. -/
theorem isInducing_tuple : IsInducing (tuple : IrreducibleRep g n d → Tuple g n) := by
  refine IsInducing.of_comp (g := fun (a : Tuple g n) (o : Option (Fin g × Fin 2)) =>
    o.elim (specialUnitaryCentre n d).1 a) ?_ ?_ ?_
  · exact continuous_pi fun x => (continuous_apply (some x)).comp
      (continuous_subtype_val.comp continuous_subtype_val)
  · refine continuous_pi fun o => ?_
    cases o with
    | none => exact continuous_const
    | some x => exact continuous_apply x
  · have h : (fun (a : Tuple g n) (o : Option (Fin g × Fin 2)) =>
        o.elim (specialUnitaryCentre n d).1 a) ∘ tuple =
        fun ρ : IrreducibleRep g n d => ρ.1.1 := by
      funext ρ o
      cases o with
      | none => exact ρ.1.2.2.symm
      | some x => rfl
    rw [h]
    exact IsInducing.subtypeVal.comp IsInducing.subtypeVal

/-- A representation is determined by its values on the generators of the surface group. -/
theorem injective_tuple : Function.Injective (tuple : IrreducibleRep g n d → Tuple g n) :=
  fun ρ ρ' h => Subtype.ext (Subtype.ext (funext fun o => by
    cases o with
    | none => exact ρ.1.2.2.trans ρ'.1.2.2.symm
    | some x => exact congrFun h x))

/-- The values of an irreducible representation on the generators are irreducible. -/
theorem isIrreducible_tuple (ρ : IrreducibleRep g n d) : IsIrreducible (tuple ρ) := by
  refine ⟨ρ.2.1, fun W hW => ρ.2.2 W fun o => ?_⟩
  cases o with
  | none =>
    intro v hv
    rw [ρ.1.2.2]
    show (Complex.exp _ • 1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v ∈ W
    rw [smul_mulVec, one_mulVec]
    exact W.smul_mem _ hv
  | some x => exact hW x

/-- The value of a representation at the relator. -/
theorem lift_tuple (ρ : IrreducibleRep g n d) :
    FreeGroup.lift (tuple ρ) (FreeGroup.mk (surfaceWord g)) = (specialUnitaryCentre n d).1 :=
  Subtype.ext ρ.holonomy_relator

/-- **The tuples of representations**: the irreducible ones with the given value at the relator. -/
theorem exists_tuple_eq {a : Tuple g n} (ha : IsIrreducible a)
    (hr : FreeGroup.lift a (FreeGroup.mk (surfaceWord g)) = (specialUnitaryCentre n d).1) :
    ∃ ρ : IrreducibleRep g n d, tuple ρ = a := by
  let ρ : Option (Fin g × Fin 2) → specialUnitaryGroup (Fin n) ℂ := fun o =>
    o.elim (specialUnitaryCentre n d).1 a
  have hm (w : FreeGroup (Fin g × Fin 2)) :
      FreeGroup.lift ρ (FreeGroup.map some w) = FreeGroup.lift a w :=
    DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift ρ).comp (FreeGroup.map some))
      (FreeGroup.lift a) fun x => by simp [ρ]) w
  refine ⟨⟨⟨ρ, ?_, rfl⟩, ha.1, fun W hW => ha.2 W fun x => hW (some x)⟩, rfl⟩
  rintro r (rfl | ⟨x, rfl⟩)
  · rw [map_mul, map_inv, hm, hr, FreeGroup.lift_apply_of]
    exact mul_inv_cancel _
  · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
    show (specialUnitaryCentre n d).1 * a x * (specialUnitaryCentre n d).1⁻¹ * (a x)⁻¹ = 1
    rw [← Subgroup.mem_center_iff.1 (specialUnitaryCentre n d).2 (a x), mul_inv_cancel_right,
      mul_inv_cancel]

/-- Two representations have the same class when their values are conjugate. -/
theorem toModuli_eq_iff_tuple {ρ ρ' : IrreducibleRep g n d} :
    ρ.toModuli = ρ'.toModuli ↔ ∃ k, conjTuple k (tuple ρ) = tuple ρ' := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Quotient.exact (congrArg Subtype.val h.symm)
    exact ⟨ConjAct.ofConjAct k, funext fun x => congrFun (congrArg Subtype.val hk) (some x)⟩
  · rintro ⟨k, hk⟩
    refine Subtype.ext (Quotient.sound ⟨ConjAct.toConjAct k⁻¹, Subtype.ext (funext fun o => ?_)⟩)
    show k⁻¹ * ρ'.1.1 o * k⁻¹⁻¹ = ρ.1.1 o
    cases o with
    | none =>
      rw [ρ'.1.2.2, ρ.1.2.2, Subgroup.mem_center_iff.1 (specialUnitaryCentre n d).2 k⁻¹,
        mul_inv_cancel_right]
    | some x =>
      show k⁻¹ * tuple ρ' x * k⁻¹⁻¹ = tuple ρ x
      rw [← congrFun hk x]
      simp [conjTuple, mul_assoc]

end FurtherTheory.Faithful
