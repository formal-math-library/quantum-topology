/-
The Euler class of an equivariant map of orbibundles.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Comparison
import Canon.Lemmas.GromovWitten.Orbibundle.Pi

/-!
# The Euler class of an equivariant map

Let `H` be an equivariant map from one orbibundle to another over the same compact space, which is
zero on the zero section alone.  It is a section of the pull-back of the second orbibundle to the
total space of the first, and its Euler class lives near the zero section.  This is the class `a` of
the base for which the Thom class of the second orbibundle pulls back to the product of `a` and the
Thom class of the first.

## Main definitions

* `GromovWitten.Orbibundle.thomCochain`: a cocycle of the equivariant Thom class, for all ranks.
* `GromovWitten.Orbibundle.IsMapEuler`: the Euler class of an equivariant map.

## Main results

* `GromovWitten.Orbibundle.existsUnique_isMapEuler`: there is exactly one.
* `GromovWitten.Orbibundle.IsMapEuler.mul_eulerOfRank`: its product with the Euler class of the
  first orbibundle is the Euler class of the second.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli OpenCochains
  Polynomial

noncomputable section

namespace GromovWitten.Orbibundle

attribute [local instance] nonzeroSeqAction

variable {B : Type} [TopologicalSpace B] [CompactSpace B] [Nonempty B] {D D' v f : ℕ}
  {chart : B → OrbifoldChart D B} {chart' : B → OrbifoldChart D' B} {w : Fin v → ℕ}
  {w' : Fin f → ℕ}

/-- A cocycle of the **Thom class** of the homotopy quotient.  For the rank zero it is the constant
one. -/
def thomCochain : ∀ {v : ℕ} {w : Fin v → ℕ} (E : Orbibundle chart w),
    singularCochain (HomotopyQuotient Unit E.Total) ℂ (2 * v)
  | 0, _, _ => fun _ => 1
  | _ + 1, _, E => E.borelThom.1

/-- The polynomial `a` over the cohomology of the base is the **Euler class of the equivariant map**
`H`: the Thom class of the target pulls back to the product of `a` and the Thom class of the
source. -/
def IsMapEuler (E : Orbibundle chart w) (F : Orbibundle chart' w') (H : C(E.Total, F.Total))
    (a : (ComplexCohomology B)[X]) : Prop :=
  ∃ (hs : ∀ t x, H (E.scale t x) = F.scale t (H x)) (k : ℕ)
    (c : singularCocyclesB ℂ (HomotopyQuotient Unit (Still B)) ℂ (2 * k)),
    k + v = f ∧ a = toPolynomial B (ComplexCohomology.of (2 * k) (Submodule.Quotient.mk c)) ∧
      singularCochainMap ℂ ℂ (2 * f) (homotopyQuotientMap id H fun t x => hs (t ()) x)
          F.thomCochain -
        cochainCupAux (LinearMap.mul ℂ ℂ) (2 * k) (2 * v) (2 * f)
          (singularCochainMap ℂ ℂ (2 * k) E.borelProj c.1) E.thomCochain ∈
        relativeCoboundaries ℂ (HomotopyQuotient Unit E.Total) ℂ (range E.borelZero)ᶜ (2 * f)

omit [CompactSpace B] [Nonempty B] in
/-- In rank zero the zero section of the homotopy quotient is the inverse of the projection. -/
theorem borelZero_comp_borelProj_of_rank_zero {w : Fin 0 → ℕ} (E : Orbibundle chart w) :
    E.borelZero.comp E.borelProj = .id _ := by
  ext z
  obtain ⟨⟨x, e⟩, rfl⟩ := Quotient.mk_surjective z
  exact congrArg (fun x : E.Total => toHomotopyQuotient (ι := Unit) (x, e))
    (zero_proj_of_mem (E.mem_range_zero x))

/-- The cocycle of the Thom class is a relative cocycle. -/
theorem thomCochain_mem : ∀ {v : ℕ} {w : Fin v → ℕ} (E : Orbibundle chart w), E.thomCochain ∈
    relativeCocycles ℂ (HomotopyQuotient Unit E.Total) ℂ (range E.borelZero)ᶜ (2 * v)
  | 0, _, E => functionCochain_one_mem_relativeCocycles ℂ (compl_empty_iff.2 (eq_univ_of_forall
      fun z => ⟨E.borelProj z, DFunLike.congr_fun E.borelZero_comp_borelProj_of_rank_zero z⟩))
  | _ + 1, _, E => E.borelThom.2

omit [CompactSpace B] [Nonempty B] in
/-- The homotopy quotient of an equivariant map takes the zero section to the zero section. -/
theorem homotopyQuotientMap_comp_borelZero {E : Orbibundle chart w} {F : Orbibundle chart' w'}
    {H : C(E.Total, F.Total)} (hproj : ∀ x, F.proj (H x) = E.proj x)
    (hs : ∀ t x, H (E.scale t x) = F.scale t (H x)) :
    (homotopyQuotientMap id H fun t x => hs (t ()) x).comp E.borelZero = F.borelZero := by
  ext z
  obtain ⟨⟨b, e⟩, rfl⟩ := Quotient.mk_surjective z
  exact congrArg (fun y : F.Total => toHomotopyQuotient (ι := Unit) (y, e))
    (apply_zero_eq hproj hs b)

/-- The cocycle of the Thom class pulls back to one of the Euler class. -/
theorem toPolynomial_thomCochain : ∀ {f : ℕ} {w' : Fin f → ℕ} (F : Orbibundle chart' w'),
    toPolynomial B (ComplexCohomology.of (2 * f) (Submodule.Quotient.mk
      (singularCocycleMap ℂ ℂ (2 * f) F.borelZero ⟨F.thomCochain, F.thomCochain_mem.2⟩))) =
        F.eulerOfRank
  | 0, _, F => by
    rw [eulerOfRank]
    exact (congrArg (toPolynomial B) (rfl : _ = (1 : ComplexCohomology _))).trans (map_one _)
  | _ + 1, _, F => rfl

/-- Relative coboundaries pull back to coboundaries. -/
theorem singularCochainMap_mem_singularCoboundaries {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (g : C(Y, X)) {S : Set X} : ∀ {n : ℕ} {φ : singularCochain X ℂ n},
    φ ∈ relativeCoboundaries ℂ X ℂ S n →
      singularCochainMap ℂ ℂ n g φ ∈ singularCoboundariesB ℂ Y ℂ n
  | 0, φ, h => by
    rw [show φ = 0 from h, map_zero]
    exact Submodule.zero_mem _
  | n + 1, φ, h => by
    obtain ⟨η, -, rfl⟩ := mem_relativeCoboundaries_succ_iff.1 h
    exact mem_singularCoboundaries_succ_iff.2 ⟨singularCochainMap ℂ ℂ n g η,
      (singularCochainMap_singularCoboundary ..).symm⟩

/-- **The product of the Euler class of a map** and that of the source is that of the target. -/
theorem IsMapEuler.mul_eulerOfRank {E : Orbibundle chart w} {F : Orbibundle chart' w'}
    {H : C(E.Total, F.Total)} {a : (ComplexCohomology B)[X]} (h : IsMapEuler E F H a)
    (hproj : ∀ x, F.proj (H x) = E.proj x) : a * E.eulerOfRank = F.eulerOfRank := by
  obtain ⟨hs, k, c, hk, rfl, hc⟩ := h
  rw [← E.toPolynomial_thomCochain, ← F.toPolynomial_thomCochain, ← map_mul]
  obtain ⟨u, hu, hu'⟩ := exists_of_mul_of_mk (n := 2 * f) (by omega) c
    (singularCocycleMap ℂ ℂ (2 * v) E.borelZero ⟨E.thomCochain, E.thomCochain_mem.2⟩)
  rw [hu']
  refine congrArg (fun x => toPolynomial B (ComplexCohomology.of _ x))
    (singularCohomologyB.mk_eq_mk_iff.2 ?_).symm
  convert singularCochainMap_mem_singularCoboundaries E.borelZero hc using 1
  rw [map_sub, hu, singularCochainMap_cochainCupAux]
  refine congrArg₂ (· - ·) ?_ (congrArg (fun x => cochainCupAux _ _ _ _ x _) ?_)
  · exact (congrArg (fun g => singularCochainMap ℂ ℂ (2 * f) g F.thomCochain)
      (homotopyQuotientMap_comp_borelZero hproj hs).symm).trans
        (LinearMap.congr_fun (singularCochainMap_comp ..) _)
  · refine Eq.trans ?_ (LinearMap.congr_fun
      (singularCochainMap_comp ℂ ℂ (2 * k) E.borelProj E.borelZero) c.1)
    rw [E.borelProj_comp_borelZero, singularCochainMap_id, LinearMap.id_apply]

/-- The coefficients of the Euler class of a map are homogeneous. -/
theorem IsMapEuler.isPureDegree_coeff {E : Orbibundle chart w} {F : Orbibundle chart' w'}
    {H : C(E.Total, F.Total)} {a : (ComplexCohomology B)[X]} (h : IsMapEuler E F H a) (j : ℕ) :
    IsPureDegree (2 * (f - v - j)) (a.coeff j) := by
  obtain ⟨-, k, c, hk, ha, -⟩ := h
  refine ⟨a.coeff j (2 * (f - v - j)), DFinsupp.ext fun i => ?_⟩
  rcases eq_or_ne i (2 * (f - v - j)) with rfl | hi
  · exact (DirectSum.of_eq_same _ _).symm
  · refine Eq.trans ?_ (DirectSum.of_eq_of_ne _ _ _ hi).symm
    by_contra h
    have := add_eq_of_coeff_ne_zero _ (ha ▸ h)
    omega

/-- **An equivariant map** which is zero on the zero section alone has an Euler class. -/
theorem exists_isMapEuler {E : Orbibundle chart w} {F : Orbibundle chart' w'} (hvf : v ≤ f)
    {H : C(E.Total, F.Total)} (hproj : ∀ x, F.proj (H x) = E.proj x)
    (hs : ∀ t x, H (E.scale t x) = F.scale t (H x))
    (hzero : ∀ x, H x ∈ range F.zero → x ∈ range E.zero) : ∃ a, IsMapEuler E F H a := by
  match v, f with
  | 0, f =>
    let τ : singularCocyclesB ℂ (HomotopyQuotient Unit F.Total) ℂ (2 * f) :=
      ⟨F.thomCochain, F.thomCochain_mem.2⟩
    refine ⟨F.eulerOfRank, hs, f, singularCocycleMap ℂ ℂ (2 * f) F.borelZero τ, rfl,
      F.toPolynomial_thomCochain.symm, ?_⟩
    refine mem_of_eq_of_mem (sub_eq_zero.2 (Eq.symm ?_)) (Submodule.zero_mem _)
    refine (funext fun s => (cochainCup_const_right (LinearMap.mul ℂ ℂ) (2 * f) _ 1 s).trans
      (mul_one _)).trans ?_
    have h := LinearMap.congr_fun (singularCochainMap_comp ℂ ℂ (2 * f) F.borelZero E.borelProj) τ.1
    refine h.symm.trans (congrArg (fun g => singularCochainMap ℂ ℂ (2 * f) g τ.1) ?_)
    rw [← homotopyQuotientMap_comp_borelZero hproj hs, ContinuousMap.comp_assoc,
      E.borelZero_comp_borelProj_of_rank_zero, ContinuousMap.comp_id]
  | m + 1, 0 => omega
  | m + 1, f + 1 =>
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_succ_iff.1 hvf)
    obtain ⟨c, e, he⟩ := exists_map_borelThom hk H hs hzero
    refine ⟨_, hs, k, c, by omega, rfl, mem_relativeCoboundaries_succ_iff.2 ⟨e.1, e.2, ?_⟩⟩
    exact eq_sub_of_add_eq' he.symm

/-- The leading coefficient of the Euler class is the product of the weights. -/
theorem coeff_eulerOfRank : ∀ {v : ℕ} {w : Fin v → ℕ} (E : Orbibundle chart w),
    E.eulerOfRank.coeff v = (∏ i, (w i : ℂ)) • 1
  | 0, _, _ => by simp [eulerOfRank]
  | _ + 1, _, E => E.coeff_eulerPolynomial

/-- **Cancellation**: Euler classes are no divisors of zero. -/
theorem eq_of_mul_eulerOfRank (E : Orbibundle chart w) {a b : (ComplexCohomology B)[X]}
    (h : a * E.eulerOfRank = b * E.eulerOfRank) : a = b := by
  have hc : (∏ i, (w i : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (E.weight_pos i).ne'
  refine sub_eq_zero.1 (by_contra fun hne => ?_)
  have h1 := congrArg (fun p => p.coeff ((a - b).natDegree + v))
    ((sub_mul a b E.eulerOfRank).trans (sub_eq_zero.2 h))
  simp only [coeff_mul_add_eq_of_natDegree_le le_rfl E.natDegree_eulerOfRank_le, coeff_zero,
    E.coeff_eulerOfRank, mul_smul_comm, mul_one] at h1
  exact hne (leadingCoeff_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left hc))

/-- **There is exactly one Euler class** of an equivariant map which is zero on the zero section
alone. -/
theorem existsUnique_isMapEuler {E : Orbibundle chart w} {F : Orbibundle chart' w'} (hvf : v ≤ f)
    {H : C(E.Total, F.Total)} (hproj : ∀ x, F.proj (H x) = E.proj x)
    (hs : ∀ t x, H (E.scale t x) = F.scale t (H x))
    (hzero : ∀ x, H x ∈ range F.zero → x ∈ range E.zero) : ∃! a, IsMapEuler E F H a :=
  (exists_isMapEuler hvf hproj hs hzero).elim fun a ha => ⟨a, ha, fun _ hb =>
    E.eq_of_mul_eulerOfRank ((hb.mul_eulerOfRank hproj).trans (ha.mul_eulerOfRank hproj).symm)⟩

end GromovWitten.Orbibundle
