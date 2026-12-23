/-
Guards of loops bound the domains of discs and triangles of low index.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.LowDomains
import Canon.Lemmas.FloerAnalysis.Diag.Regions
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.Proofs.TorsionGuards
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.LowTriangles

/-!
# Guards bound the domains of low index

Under a guard of the loops at selected generators of two families larger domains have larger index,
also when constants are added: twice the difference of two classes is a loop of even index.  By
Dickson's lemma the domains of index at most one that are nowhere negative are then bounded.  With
the bound for triangles this gives all bounds that long necks need, in particular for the torsion
generators of an admissible triple.

## Main results

* `FurtherProofs.NeckTriangles.hasShiftedDomainOrder`: the order.
* `FurtherProofs.NeckTriangles.exists_hasLowDomainBound`: the bound for a pair.
* `FurtherProofs.NeckTriangles.exists_lowBounds_of_guards`,
  `FurtherProofs.NeckTriangles.exists_lowBounds`: the bounds for a triple.
* `FurtherProofs.NeckTriangles.exists_lowBounds_torsion`: torsion generators.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FurtherTheory.FloerNaturality
open FloerTheory (mem_offCurves_of_notMem exists_class_disc_sub_target)

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerNaturality (torsionGenerators hasDomainGuard_of_isAdmissible)

section Pair

variable {n : ℕ} {D : MultiDiagram n} {i j : Fin n} {B : AddSubgroup (D.Surface → ℤ)}
  {S : Set (D.Generator i j)}

/-- **The order.**  Under a guard larger domains have larger index, with constants added. -/
theorem hasShiftedDomainOrder (hk : D.k = 1) (hij : i ≠ j) (hS : HasDomainGuard D B ∅ S) :
    HasShiftedDomainOrder (D.pair i j hij) S := by
  have : Nonempty D.Surface := ⟨D.w (Fin.cast hk.symm 0)⟩
  intro x hx y _ φ φ' f f' μ μ' e e' hμ hμ' hf hf' hle hff q hq
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have hab := (D.pair i j hij).crosses
  obtain ⟨ψ, hψ, hg⟩ := exists_class_disc_sub_target ha hb hab x.2 x.2 y.2 hμ' hf' hμ hf
  obtain ⟨ψ', hψ', hg'⟩ := exists_class_disc_sub_target ha hb hab x.2 x.2 y.2 hμ hf hμ' hf'
  obtain ⟨χ, hχ, hgχ⟩ := exists_class_disc_sub_target ha hb hab x.2 x.2 x.2 hψ hg hψ' hg'
  rw [show ((D.pair i j hij).k : ℤ) = 1 from congrArg Nat.cast hk, mul_one, mul_one] at hle
  have key := hS x hx χ (μ' - μ) _ 0 (zero_mem _) (by convert hχ using 1; ring) hgχ
    (fun p hp => absurd hp (notMem_empty p)) fun p hp => by
      have := hff p (mem_offCurves_of_notMem (HasBlockGuard.notMem_range hp i)
        (HasBlockGuard.notMem_range hp j))
      simp only [Pi.sub_apply, Pi.zero_apply]
      omega
  have hQ : MeetsEveryRegion (range ∘ D.curve i) (range ∘ D.curve j)
      (⋃ a, familySet D.curve a)ᶜ := meetsEveryRegion_of_dense ha.isClosed_range hb.isClosed_range
    isClosed_empty (fun q _ => D.dense_compl_curves q) fun _ h => absurd h (notMem_empty _)
  obtain ⟨p, hp, he⟩ := exists_mem_eq_of_meetsEveryRegion (D := D.pair i j hij) hQ hg hq
  have h₁ := key p hp
  have h₂ := hff q hq
  simp only [Pi.sub_apply, Pi.zero_apply] at h₁ he
  omega

/-- **The bound for a pair.**  Where larger domains have larger index, the domains of index at most
one that are nowhere negative are bounded, with constants added. -/
theorem exists_hasLowDomainBound {E : PointedDiagram} (hk : E.k = 1) {G : Set E.Generator}
    (h : HasShiftedDomainOrder E G) : ∃ N, HasLowDomainBound E G N := by
  have : CompactSpace E.Surface := E.isOfType.compactSpace
  have : Finite E.Generator := E.finite_generator
  have hk' : (E.k : ℤ) = 1 := congrArg Nat.cast hk
  obtain ⟨R, hRfin, -, hRoff, hR⟩ := Diag.exists_finite_meetsEveryRegion E.isCurveFamily_lower
    E.isCurveFamily_upper E.crosses (W := (∅ : Set E.Surface)) finite_empty (empty_disjoint _)
  have hRo : ∀ z ∈ R, z ∈ offCurves (range ∘ E.lower) (range ∘ E.upper) := fun z hz h =>
    Set.disjoint_left.1 hRoff hz (by rwa [iUnion_union_distrib])
  have : Finite R := hRfin.to_subtype
  -- every value is one at a point of `R`
  have hval : ∀ p ∈ offCurves (range ∘ E.lower) (range ∘ E.upper), ∃ z : R,
      ∀ {x y : E.Generator} {φ : Degeneration.Cls E.lower E.upper x y} {f : E.Surface → ℤ},
        IsDomain (range ∘ E.lower) (range ∘ E.upper) φ f → f z.1 = f p := fun p hp => by
    obtain ⟨z, hz, hzp⟩ := hR p (by rw [offCurves_eq] at hp; exact hp)
    exact ⟨⟨z, hz⟩, fun hf => hf.eq_of_mem_connectedComponentIn (fun i => (E.isClosed_circles i).1)
      (fun i => (E.isClosed_circles i).2) hp (by rw [offCurves_eq]; exact hzp)⟩
  -- the domains between two generators
  have key : ∀ x ∈ G, ∀ y ∈ G, ∃ N : ℕ,
      ∀ (φ : Degeneration.Cls E.lower E.upper x y) (f : E.Surface → ℤ) (μ e : ℤ),
        IsMaslovIndex (range ∘ E.lower) (range ∘ E.upper) φ μ →
        IsDomain (range ∘ E.lower) (range ∘ E.upper) φ f → μ + 2 * e ≤ 1 →
        (∀ q ∈ offCurves (range ∘ E.lower) (range ∘ E.upper), 0 ≤ f q + e) →
          ∀ z : R, f z.1 + e ≤ (N : ℤ) := by
    intro x hx y hy
    let T : Set ((R → ℕ) × ℕ) := {q | ∃ (φ : Degeneration.Cls E.lower E.upper x y)
      (f : E.Surface → ℤ) (μ e : ℤ), IsMaslovIndex (range ∘ E.lower) (range ∘ E.upper) φ μ ∧
        IsDomain (range ∘ E.lower) (range ∘ E.upper) φ f ∧ μ + 2 * e = 1 - q.2 ∧
        ∀ z : R, f z.1 + e = q.1 z}
    have hT : T.Finite := by
      refine IsAntichain.finite_of_wellQuasiOrdered (r := (· ≤ ·)) ?_ wellQuasiOrdered_le
      rintro ⟨a, n⟩ ⟨φ, f, μ, e, hμ, hf, hn, ha⟩ ⟨a', n'⟩ ⟨φ', f', μ', e', hμ', hf', hn', ha'⟩
        hne ⟨hle, hnn⟩
      dsimp only at hle hnn hn hn' ha ha'
      have hEq := h x hx y hy φ φ' f f' μ μ' e e' hμ hμ' hf hf'
        (by rw [hk', mul_one, mul_one]; omega) fun q hq => by
          obtain ⟨z, hz⟩ := hval q hq
          rw [← hz hf, ← hz hf', ha z, ha' z]
          exact_mod_cast hle z
      have hind := E.isMaslovIndex_eq_add hμ hμ' hf hf' (n := e - e') fun q hq => by
        linarith [hEq q hq]
      rw [hk', mul_one] at hind
      refine hne (Prod.ext (funext fun z => ?_) (show n = n' by omega))
      have := hEq _ (hRo _ z.2)
      rw [ha z, ha' z] at this
      exact_mod_cast this
    obtain ⟨N, hN⟩ := ((hT.image Prod.fst).biUnion fun a _ => finite_range a).bddAbove
    refine ⟨N, fun φ f μ e hμ hf he hnn z => ?_⟩
    have hz := fun z : R => hnn _ (hRo _ z.2)
    have := hN (mem_biUnion (x := fun z : R => (f z.1 + e).toNat)
      ⟨(_, (1 - (μ + 2 * e)).toNat), ⟨φ, f, μ, e, hμ, hf, by
        dsimp only
        rw [Int.toNat_of_nonneg (by omega)]
        ring, fun z => (Int.toNat_of_nonneg (hz z)).symm⟩, rfl⟩ (mem_range_self z))
    exact (Int.self_le_toNat _).trans (Nat.cast_le.2 this)
  choose! N hN using key
  obtain ⟨L, hL⟩ := Finite.exists_le fun p : E.Generator × E.Generator => N p.1 p.2
  refine ⟨L, fun x hx y hy φ f μ e hμ hf he hnn q hq => ?_⟩
  obtain ⟨z, hz⟩ := hval q hq
  have := hN x hx y hy φ f μ e hμ hf (by rwa [hk', mul_one] at he) hnn z
  rw [hz hf] at this
  exact this.trans (Nat.cast_le.2 (hL (x, y)))

end Pair

section Triple

variable {D : MultiDiagram 3} (hk : D.k = 1) {V : ∀ i j, Set (D.Generator i j)} (m₀ : Fin D.k)

include hk

/-- **The bounds for a triple**: under guards the domains of discs are bounded when those of
triangles are. -/
theorem exists_lowBounds_of_guards {B : AddSubgroup (D.Surface → ℤ)}
    (hN : ∃ N, HasLowTriangleBound D V N) (hS : ∀ i j, i < j → HasDomainGuard D B ∅ (V i j)) :
    ∃ N, HasLowTriangleBound D V N ∧
      ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) N := by
  obtain ⟨N, hN⟩ := hN
  choose! L hL using fun i j (hij : i < j) => exists_hasLowDomainBound (E := D.pair i j hij.ne) hk
    (hasShiftedDomainOrder hk hij.ne (hS i j hij))
  obtain ⟨M, hM⟩ := Finite.exists_le fun p : Fin 3 × Fin 3 => L p.1 p.2
  refine ⟨max N M, fun x hx y hy v hv ψ f μ m h₁ h₂ h₃ h₄ p hp =>
    (hN x hx y hy v hv ψ f μ m h₁ h₂ h₃ h₄ p hp).trans (Nat.cast_le.2 (le_max_left _ _)),
    fun i j hij x hx y hy φ f μ e h₁ h₂ h₃ h₄ q hq =>
      (hL i j hij x hx y hy φ f μ e h₁ h₂ h₃ h₄ q hq).trans
        (Nat.cast_le.2 ((hM (i, j)).trans (le_max_right _ _)))⟩

/-- **The bounds for a triple** whose second and third families are a block: under guards of the
block all domains of low index are bounded when the second corners are torsion generators. -/
theorem exists_lowBounds (hT : IsBlock D {1, 2}) (hV : V 1 2 ⊆ torsionGenerators D m₀ 1 2)
    (hS : ∀ i j, i < j → HasBlockGuard D {1, 2} ∅ (V i j)) :
    ∃ N, HasLowTriangleBound D V N ∧
      ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) N :=
  exists_lowBounds_of_guards hk (exists_hasLowTriangleBound hk m₀ hT (by simp) (by simp)
    (fun _ hy => hV hy) (hS 0 2 (by decide))) hS

/-- **Torsion generators** of an admissible triple. -/
theorem exists_lowBounds_torsion (hT : IsBlock D {1, 2}) (hD : D.IsAdmissible) :
    ∃ N, HasLowTriangleBound D (torsionGenerators D m₀) N ∧
      ∀ i j (hij : i < j),
        HasLowDomainBound (D.pair i j hij.ne) (torsionGenerators D m₀ i j) N :=
  exists_lowBounds hk m₀ hT subset_rfl fun _ _ hij =>
    hasDomainGuard_of_isAdmissible hk m₀ hij.ne hD (B := blockDomains D {1, 2})
      (AddSubgroup.closure_mono fun _ ⟨a, _, b, _, h⟩ => ⟨a, mem_univ a, b, mem_univ b, h⟩) ∅
      subset_rfl

end Triple

end FurtherProofs.NeckTriangles

end
