/-
The complement of the fixed maps.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.FixedSupportSum

/-!
# The complement of the fixed maps

A stable map to the sphere is fixed by the circle when its branch points are `0` and `∞`.  On the
open set of all other maps the parameter is nilpotent.  The classes that vanish there are sums of
classes with support at the fixed maps with one graph.

## Main results

* `GromovWitten.exists_borelParameter_pow_eq_zero`: spaces over the divisors that are not fixed.
* `GromovWitten.FixedMaps.exists_subMulAction`: the complement of the fixed maps.
-/

open Set StableMappingClass.Moduli StableMappingClass.Recon AlgebraicTopology

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

variable {r : ℕ} {X : Type} [TopologicalSpace X] [MulAction (Unit → ℂˣ) X]
  [ContinuousSMul (Unit → ℂˣ) X] {b : C(X, FormSpace r)}
  (hb : ∀ (t : Unit → ℂˣ) x, b (t • x) = t • b x)

include hb

/-- The parameter vanishes over the divisors of polynomials with two coefficients that are not
zero. -/
theorem borelParameter_eq_zero {i j : Fin (r + 1)} (hij : i ≠ j)
    (hi : ∀ x, b x ∈ FormSpace.coeffSet i) (hj : ∀ x, b x ∈ FormSpace.coeffSet j) :
    borelParameter X = 0 := by
  have key (k : Fin (r + 1)) (hk : ∀ x, b x ∈ FormSpace.coeffSet k) :
      ComplexCohomology.pullback (homotopyQuotientMap id b hb) (hyperplaneClass r) =
        (k : ℂ) • borelParameter X := by
    have h := pullback_coeffClass hb hk
    rwa [coeffClass_eq, map_sub, map_smul, pullback_borelParameter, sub_eq_zero] at h
  have h := sub_eq_zero.2 ((key i hi).symm.trans (key j hj))
  rw [← sub_smul] at h
  exact (smul_eq_zero.1 h).resolve_left
    (sub_ne_zero.2 fun h => hij (Fin.ext (Nat.cast_injective h)))

/-- **The parameter off the fixed divisors** is nilpotent. -/
theorem exists_borelParameter_pow_eq_zero (h : ∀ x j, b x ≠ FormSpace.point j) :
    ∃ N, borelParameter X ^ N = 0 := by
  let W (p : Fin (r + 1) × Fin (r + 1)) : SubMulAction (Unit → ℂˣ) X :=
    { carrier := {x | b x ∈ FormSpace.coeffSet p.1 ∧ b x ∈ FormSpace.coeffSet p.2}
      smul_mem' := fun t x hx => by
        rw [mem_ofPred, hb]
        exact ⟨SubMulAction.smul_mem _ t hx.1, SubMulAction.smul_mem _ t hx.2⟩ }
  have hW (p) := isOpenEmbedding_subInclusion (W p)
    (((FormSpace.isOpen_coeffSet p.1).preimage b.continuous).inter
      ((FormSpace.isOpen_coeffSet p.2).preimage b.continuous))
  have key := pullback_prod_eq_zero (Finset.univ.offDiag) (fun p => (hW p).isOpen_range)
    (c := fun _ => evenParameter X) fun p hp => (pullback_restrict_range_eq_zero_iff
      (hW p).isEmbedding).2 ((pullback_borelParameter _ _).trans
        (borelParameter_eq_zero (b := b.comp (subInclusion (W p))) (fun t x => hb t x)
          (Finset.mem_offDiag.1 hp).2.2 (fun x => x.2.1) fun x => x.2.2))
  refine ⟨(Finset.univ.offDiag : Finset (Fin (r + 1) × Fin (r + 1))).card, ?_⟩
  refine Eq.trans ?_ (pullback_eq_zero_of_mem (f := ContinuousMap.id _) (fun z => ?_) key)
  · rw [Finset.prod_const, coe_pow_evenRing, ComplexCohomology.pullback,
      singularCohomologyRingMap_id]
    rfl
  · obtain ⟨⟨x, e⟩, rfl⟩ := Quotient.mk_surjective z
    obtain ⟨i, -, hi⟩ := FormSpace.exists_mem_coeffSet (h x 0)
    obtain ⟨j, hj, hj'⟩ := FormSpace.exists_mem_coeffSet (h x i)
    exact mem_iUnion₂.2 ⟨(j, i), by simpa using hj, toHomotopyQuotient (⟨x, hj', hi⟩, e), rfl⟩

omit hb

namespace FixedMaps

variable {g d : ℕ}

/-- **The complement of the fixed maps.**  On the maps whose branch points are not all `0` or `∞`
the parameter is nilpotent.  The classes that vanish there are sums of classes with support at the
fixed maps with one graph. -/
theorem exists_subMulAction (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d)
    [ContinuousSMul (Unit → ℂˣ) (StableMap.SmallModuli g 0 d)] :
    ∃ V : SubMulAction (Unit → ℂˣ) (StableMap.SmallModuli g 0 d),
      IsOpen (V : Set (StableMap.SmallModuli g 0 d)) ∧ (∃ N, borelParameter V ^ N = 0) ∧
        ∀ {k : ℕ} (x : singularCohomologyB ℂ
          (HomotopyQuotient Unit (StableMap.SmallModuli g 0 d)) ℂ k),
          singularCohomologyB.map ℂ ℂ k (homotopyQuotientMap id (subInclusion V)
            (subInclusion_smul V)) x = 0 →
          ∃ (s : Finset (NumberedGraph g 0 0 d)) (y : NumberedGraph g 0 0 d → singularCocyclesB ℂ
              (HomotopyQuotient Unit (StableMap.SmallModuli g 0 d)) ℂ k),
            (∀ Γ ∈ s, (y Γ).1 ∈ relativeCochains ℂ _ ℂ
              (toHomotopyQuotient '' {p | p.1 ∉ range (graphMap hd Γ.graph)}) k) ∧
            x = Submodule.Quotient.mk (∑ Γ ∈ s, y Γ) := by
  let V : SubMulAction (Unit → ℂˣ) (StableMap.SmallModuli g 0 d) :=
    { carrier := {x | ∀ j, branchMap hd hr x ≠ FormSpace.point j}
      smul_mem' := fun t x hx j h => hx j (by
        rw [branchMap_smul, ← eq_inv_smul_iff] at h
        exact h.trans (FormSpace.smul_point _ j)) }
  have hV : IsOpen (V : Set (StableMap.SmallModuli g 0 d)) := by
    have h : (V : Set (StableMap.SmallModuli g 0 d)) =
        branchMap hd hr ⁻¹' (range FormSpace.point)ᶜ := ext fun x =>
      ⟨fun h ⟨j, hj⟩ => h j hj.symm, fun h j hj => h ⟨j, hj.symm⟩⟩
    rw [h]
    exact (finite_range _).isClosed.isOpen_compl.preimage (branchMap hd hr).continuous
  refine ⟨V, hV, exists_borelParameter_pow_eq_zero (b := (branchMap hd hr).comp (subInclusion V))
    (fun t x => branchMap_smul hd hr t x) fun x => x.2, fun x hx =>
      exists_sum_graphs_of_map_eq_zero hd hr hV (fun x hx => ?_) hx⟩
  exact not_forall_not.1 hx

end FixedMaps

end GromovWitten
