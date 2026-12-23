/-
On a strongly admissible diagram the domains of low index are bounded.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.DomainOrder
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.LowDomains
import Canon.Lemmas.FloerAnalysis.Diag.Regions

/-!
# The bound on strongly admissible diagrams

On a strongly admissible diagram two domains with the same ends, each with a constant added, are
equal when one is nowhere less than the other and its index is not larger.  So by Dickson's lemma
the domains of index at most one that are nowhere negative are finitely many, also when constants
are added.

## Main results

* `FurtherTheory.FloerNaturality.eq_of_le_of_isStronglyAdmissible`: comparable domains.
* `FurtherTheory.FloerNaturality.hasShiftedDomainOrder_of_isStronglyAdmissible`: the order.
* `FurtherTheory.FloerNaturality.exists_hasLowDomainBound`: the bound.
-/

open scoped Manifold ContDiff

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1)
  {s : Manifold.VectorFieldClass (𝓡 3) M}
  (hs : IsStronglyAdmissible o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
    (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) s)

include hd hs

/-- **Comparable domains.**  Between generators of the structure a domain with the constant `e`
added that is nowhere more than another with `e'` added, of no larger index, equals it. -/
theorem eq_of_le_of_isStronglyAdmissible {x y : D.Generator} (hx : x ∈ D.spinGenerators s)
    (hy : y ∈ D.spinGenerators s) {φ φ' : Cls D.lower D.upper x y} {f f' : D.Surface → ℤ}
    {μ μ' e e' : ℤ} (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hμ' : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ' μ')
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hf' : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f') (hle : μ' + 2 * e' ≤ μ + 2 * e)
    (hff : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q + e ≤ f' q + e') :
    ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q + e = f' q + e' := by
  intro q hq
  have hz : D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    (AnalyticBridge.pointed D hd).w_notMem (0 : Fin 1)
  have hK := hasChernPairing_sub D hd hx hy hμ hμ' hf hf'
  have hP := isPeriodicDomain_sub_add D hf hf'
  set m := f' D.basepoint - f D.basepoint
  set P : D.Surface → ℤ := fun p => f p - f' p + m
  have hm : 0 ≤ m + e' - e := by linarith [hff _ hz, (rfl : m = f' D.basepoint - f D.basepoint)]
  -- twice the domain has an even pairing
  have hP2 := SpinAdmissible.isPeriodicDomain_add hP hP
  obtain ⟨L, hL, -⟩ := exists_hasChernPairing D hd hx hP2
  have hadd : extend D.inclusion (fun p => P p + P p) 0 = fun y => extend D.inclusion P 0 y +
      extend D.inclusion P 0 y := by
    funext y
    by_cases h : ∃ p, D.inclusion p = y
    · obtain ⟨p, rfl⟩ := h
      have hinj := D.isDiagram.complexStructure.isEmbedding.injective
      simp only [hinj.extend_apply]
    · simp [extend_apply' _ _ _ h]
  have hLK := SpinAdmissible.hasChernPairing_add D.isDiagram.isPointed hK hK (hadd ▸ hL)
  have hzero := AnalyticBridge.eq_zero_of_le_of_isStronglyAdmissible hs hP2
    (μ - μ' + 2 * m).toNat (by rwa [Int.toNat_of_nonneg (by omega), two_mul, ← hLK]) fun p hp => by
      have h := hff p hp.2
      rw [Int.toNat_of_nonneg (by omega)]
      simp only [P]
      omega
  have hshift : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f' p = f p + m :=
    fun p hp => by
      have h := hzero p ⟨mem_univ _, hp⟩
      simp only [P] at h
      omega
  have hind := (AnalyticBridge.pointed D hd).isMaslovIndex_eq_add hμ hμ' hf hf' hshift
  rw [show (AnalyticBridge.pointed D hd).k = 1 from rfl] at hind
  have h := hshift q hq
  push_cast at hind
  omega

/-- **The order.**  On a strongly admissible diagram larger domains have larger index, with
constants added. -/
theorem hasShiftedDomainOrder_of_isStronglyAdmissible :
    HasShiftedDomainOrder (AnalyticBridge.pointed D hd) (D.spinGenerators s) :=
  fun _ hx _ hy _ _ _ _ μ μ' e e' hμ hμ' hf hf' hle hff =>
    eq_of_le_of_isStronglyAdmissible D hd hs hx hy hμ hμ' hf hf' (e := e) (e' := e') (by
      have hk : ((AnalyticBridge.pointed D hd).k : ℤ) = 1 := rfl
      rwa [hk, mul_one, mul_one] at hle) hff

/-- **The bound.**  On a strongly admissible diagram the domains of index at most one between
generators of the structure are bounded, with constants added. -/
theorem exists_hasLowDomainBound :
    ∃ N, HasLowDomainBound (AnalyticBridge.pointed D hd) (D.spinGenerators s) N := by
  set E := AnalyticBridge.pointed D hd
  have : CompactSpace E.Surface := E.isOfType.compactSpace
  have : Finite D.Generator := E.finite_generator
  obtain ⟨R, hRfin, -, hRoff, hR⟩ := Diag.exists_finite_meetsEveryRegion E.isCurveFamily_lower
    E.isCurveFamily_upper E.crosses (W := (∅ : Set E.Surface)) finite_empty (empty_disjoint _)
  have hRo : ∀ z ∈ R, z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun z hz h =>
    Set.disjoint_left.1 hRoff hz (by rwa [iUnion_union_distrib])
  have : Finite R := hRfin.to_subtype
  -- every value is one at a point of `R`
  have hval : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∃ z : R,
      ∀ {x y : D.Generator} {φ : Cls D.lower D.upper x y} {f : D.Surface → ℤ},
        IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f → f z.1 = f p := fun p hp => by
    obtain ⟨z, hz, hzp⟩ := hR p (by rw [offCurves_eq] at hp; exact hp)
    exact ⟨⟨z, hz⟩, fun hf => hf.eq_of_mem_connectedComponentIn (fun i => (E.isClosed_circles i).1)
      (fun i => (E.isClosed_circles i).2) hp (by rw [offCurves_eq]; exact hzp)⟩
  -- the domains between two generators
  have key : ∀ x y : D.Generator, ∃ N : ℕ, x ∈ D.spinGenerators s → y ∈ D.spinGenerators s →
      ∀ (φ : Cls D.lower D.upper x y) (f : D.Surface → ℤ) (μ e : ℤ),
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
        IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f → μ + 2 * e ≤ 1 →
        (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f q + e) →
          ∀ z : R, f z.1 + e ≤ (N : ℤ) := by
    intro x y
    by_cases hxy : x ∈ D.spinGenerators s ∧ y ∈ D.spinGenerators s
    swap
    · exact ⟨0, fun hx hy => absurd ⟨hx, hy⟩ hxy⟩
    obtain ⟨hx, hy⟩ := hxy
    let T : Set ((R → ℕ) × ℕ) := {q | ∃ (φ : Cls D.lower D.upper x y) (f : D.Surface → ℤ)
      (μ e : ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ ∧
        IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧ μ + 2 * e = 1 - q.2 ∧
        ∀ z : R, f z.1 + e = q.1 z}
    have hT : T.Finite := by
      refine IsAntichain.finite_of_wellQuasiOrdered (r := (· ≤ ·)) ?_ wellQuasiOrdered_le
      rintro ⟨a, n⟩ ⟨φ, f, μ, e, hμ, hf, hn, ha⟩ ⟨a', n'⟩ ⟨φ', f', μ', e', hμ', hf', hn', ha'⟩
        hne ⟨hle, hnn⟩
      dsimp only at hle hnn hn hn' ha ha'
      have hEq := eq_of_le_of_isStronglyAdmissible D hd hs hx hy hμ hμ' hf hf' (e := e) (e' := e')
        (by omega) fun q hq => by
          obtain ⟨z, hz⟩ := hval q hq
          rw [← hz hf, ← hz hf', ha z, ha' z]
          exact_mod_cast hle z
      have hind := E.isMaslovIndex_eq_add hμ hμ' hf hf' (n := e - e') fun q hq => by
        linarith [hEq q hq]
      rw [show E.k = 1 from rfl] at hind
      refine hne (Prod.ext (funext fun z => ?_) (show n = n' by push_cast at hind; omega))
      have := hEq _ (hRo _ z.2)
      rw [ha z, ha' z] at this
      exact_mod_cast this
    obtain ⟨N, hN⟩ := ((hT.image Prod.fst).biUnion fun a _ => finite_range a).bddAbove
    refine ⟨N, fun _ _ φ f μ e hμ hf he hnn z => ?_⟩
    have hz := fun z : R => hnn _ (hRo _ z.2)
    have := hN (mem_biUnion (x := fun z : R => (f z.1 + e).toNat)
      ⟨(_, (1 - (μ + 2 * e)).toNat), ⟨φ, f, μ, e, hμ, hf, by
        dsimp only
        rw [Int.toNat_of_nonneg (by omega)]
        ring, fun z => (Int.toNat_of_nonneg (hz z)).symm⟩, rfl⟩ (mem_range_self z))
    exact (Int.self_le_toNat _).trans (Nat.cast_le.2 this)
  choose N hN using key
  obtain ⟨L, hL⟩ := Finite.exists_le fun p : D.Generator × D.Generator => N p.1 p.2
  refine ⟨L, fun x hx y hy φ f μ e hμ hf he hnn q hq => ?_⟩
  obtain ⟨z, hz⟩ := hval q hq
  have hk : (E.k : ℤ) = 1 := rfl
  have := hN x y hx hy φ f μ e hμ hf (by rw [hk] at he; linarith) hnn z
  rw [hz hf] at this
  exact this.trans (Nat.cast_le.2 (hL (x, y)))

end FurtherTheory.FloerNaturality
