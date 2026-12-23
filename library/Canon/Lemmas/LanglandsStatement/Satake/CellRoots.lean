/-
Root vectors of the cell of a dominant cocharacter, in a triangular order.
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Reductive
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Root vectors of a cell

For a dominant cocharacter `ν` the cell group has the Lie algebra with basis `t^s e_α`, `α` a
positive root and `0 ≤ s < ν α`, `⟨2ρ, ν⟩` vectors.  Ordered by the height of `α`, the bracket of
two of the root vectors is a multiple of a later one, the powers of `t` adding up.

## Main results

* `HopfAlgebra.BorelTorus.exists_cellVectors`: the vectors.
-/

noncomputable section

universe u

namespace HopfAlgebra.BorelTorus

open PositiveGradedBialgebra

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)

/-- The vectors of weight `x` of the radical: lines for the positive roots, closed under
brackets. -/
theorem exists_rootLines [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) :
    ∃ (deg : X →+ ℤ) (e : X → PointDerivation k H),
      (∀ x ∈ P.positiveRoots, 0 < deg x ∧ e x ≠ 0 ∧ e x ∈ P.weightSpace x ∧
        ∀ f ∈ P.radical, PointDerivation.toForm k H (e x) f = 0) ∧
      ∀ x ∈ P.positiveRoots, ∀ y ∈ P.positiveRoots, ⁅e x, e y⁆ = 0 ∨
        x + y ∈ P.positiveRoots ∧ ∃ c : k, ⁅e x, e y⁆ = c • e (x + y) := by
  classical
  have : Algebra.Smooth k H := hH.1
  have : P.radical.IsHopfIdeal k := P.isUnipotentRadical.1.2.1.1
  obtain ⟨deg, -, hpos, hone, hzero⟩ := P.exists_isPositiveGrading_radical hH
  let L : X → Submodule k (PointDerivation k H) := fun x =>
    LinearMap.range P.radicalTangent ⊓ P.weightSpace x
  have hbot : ∀ x, x ∉ P.positiveRoots → L x = ⊥ := fun x hx => by
    simp only [L, ← map_radicalTangent_degreeDerivations, hzero x hx, Submodule.map_bot]
  have hline : ∀ x : X, ∃ e, x ∈ P.positiveRoots →
      e ∈ L x ∧ e ≠ 0 ∧ ∀ y ∈ L x, ∃ c : k, c • e = y := by
    intro x
    by_cases hx : x ∈ P.positiveRoots
    swap
    · exact ⟨0, fun h => absurd h hx⟩
    have h1 : Module.finrank k (L x) = 1 := by
      rw [show L x = _ from (P.map_radicalTangent_degreeDerivations x).symm,
        ← (Submodule.equivMapOfInjective _ P.radicalTangent_injective _).finrank_eq]
      exact hone _ hx
    obtain ⟨⟨e, hem⟩, he, hspan⟩ := finrank_eq_one_iff'.1 h1
    refine ⟨e, fun _ => ⟨hem, fun h => he (Subtype.ext h), fun y hy => ?_⟩⟩
    obtain ⟨c, hc⟩ := hspan ⟨y, hy⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  choose e he using hline
  have hlie : ∀ {x y : X} {a b : PointDerivation k H}, a ∈ L x → b ∈ L y → ⁅a, b⁆ ∈ L (x + y) := by
    intro x y a b ha hb
    refine ⟨?_, ?_⟩
    · obtain ⟨a', rfl⟩ := ha.1
      obtain ⟨b', rfl⟩ := hb.1
      exact ⟨⁅a', b'⁆, (PointDerivation.map
        (Bialgebra.Quotient.mkBialgHom (R := k) P.radical)).map_lie a' b'⟩
    · refine P.mem_weightSpace_iff_forall_lie.2 fun l => ?_
      rw [leibniz_lie, P.mem_weightSpace_iff_forall_lie.1 ha.2,
        P.mem_weightSpace_iff_forall_lie.1 hb.2, smul_lie, lie_smul, ← add_smul, map_add]
  refine ⟨deg, e, fun x hx => ⟨hpos x hx, (he x hx).2.1, (he x hx).1.2,
    P.mem_range_radicalTangent.1 (he x hx).1.1⟩, fun x hx y hy => ?_⟩
  have hmem := hlie (he x hx).1 (he y hy).1
  by_cases hroot : x + y ∈ P.positiveRoots
  · obtain ⟨c, hc⟩ := (he _ hroot).2.2 _ hmem
    exact Or.inr ⟨hroot, c, hc.symm⟩
  · rw [hbot _ hroot, Submodule.mem_bot] at hmem
    exact Or.inl hmem

/-- A finite set listed along an integer weight. -/
theorem exists_monotone_enumeration {β : Type*} (S : Finset β) (g : β → ℤ) :
    ∃ f : Fin S.card → β, Function.Injective f ∧ (∀ a, f a ∈ S) ∧ (∀ b ∈ S, ∃ a, f a = b) ∧
      Monotone (g ∘ f) := by
  let h : Fin S.card → ℤ := fun i => g (S.equivFin.symm i).1
  refine ⟨fun a => (S.equivFin.symm (Tuple.sort h a)).1,
    fun a b hab => (Tuple.sort h).injective (S.equivFin.symm.injective (Subtype.ext hab)),
    fun a => (S.equivFin.symm _).2, fun b hb => ⟨(Tuple.sort h).symm (S.equivFin ⟨b, hb⟩), by simp⟩,
    Tuple.monotone_sort h⟩

/-- **The root vectors of the cell of a dominant cocharacter, in a triangular order.** -/
theorem exists_cellVectors [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {ν : X →+ ℤ}
    (hν : P.IsDominant ν) :
    ∃ (d : ℕ) (α : Fin d → X) (s : Fin d → ℕ) (ξ : Fin d → PointDerivation k H),
      (d : ℤ) = ν P.twoRho ∧ Function.Injective (fun a => (α a, s a)) ∧
      (∀ a, α a ∈ P.positiveRoots ∧ ξ a ∈ P.weightSpace (α a) ∧ ξ a ≠ 0 ∧ (s a : ℤ) < ν (α a) ∧
        ∀ f ∈ P.radical, PointDerivation.toForm k H (ξ a) f = 0) ∧
      ∀ a b, ⁅ξ a, ξ b⁆ = 0 ∨
        ∃ l, a < l ∧ b < l ∧ α l = α a + α b ∧ s l = s a + s b ∧
          ∃ c : k, ⁅ξ a, ξ b⁆ = c • ξ l := by
  classical
  have : Algebra.Smooth k H := hH.1
  obtain ⟨deg, e, he, hbr⟩ := P.exists_rootLines hH
  have hfin := P.finite_positiveRoots
  let S : Finset (X × ℕ) := hfin.toFinset.biUnion fun x =>
    (Finset.range (ν x).toNat).image fun s => (x, s)
  have hS : ∀ p : X × ℕ, p ∈ S ↔ p.1 ∈ P.positiveRoots ∧ (p.2 : ℤ) < ν p.1 := by
    rintro ⟨x, s⟩
    simp only [S, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Set.Finite.mem_toFinset,
      Prod.mk.injEq]
    exact ⟨fun ⟨x', hx, s', hs, h1, h2⟩ => by subst h1 h2; exact ⟨hx, by omega⟩,
      fun ⟨hx, hs⟩ => ⟨x, hx, s, by omega, rfl, rfl⟩⟩
  have hcard : (S.card : ℤ) = ν P.twoRho := by
    have hdisj : (hfin.toFinset : Set X).PairwiseDisjoint fun x =>
        (Finset.range (ν x).toNat).image fun s => (x, s) := fun x _ y _ hxy =>
      Finset.disjoint_left.2 fun p h1 h2 => by
        obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 h1
        obtain ⟨_, -, h⟩ := Finset.mem_image.1 h2
        exact hxy (congrArg Prod.fst h).symm
    rw [Finset.card_biUnion hdisj, Nat.cast_sum, twoRho, finsum_mem_eq_finite_toFinset_sum _ hfin,
      map_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.card_image_of_injective _ fun a b h => congrArg Prod.snd h, Finset.card_range]
    exact Int.toNat_of_nonneg (hν x (hfin.mem_toFinset.1 hx))
  obtain ⟨f, hinj, hmem, hsurj, hmono⟩ := exists_monotone_enumeration S fun p => deg p.1
  have hf : ∀ a, (f a).1 ∈ P.positiveRoots ∧ ((f a).2 : ℤ) < ν (f a).1 := fun a =>
    (hS _).1 (hmem a)
  refine ⟨S.card, fun a => (f a).1, fun a => (f a).2, fun a => e (f a).1, hcard, hinj, fun a =>
    ⟨(hf a).1, (he _ (hf a).1).2.2.1, (he _ (hf a).1).2.1, (hf a).2, (he _ (hf a).1).2.2.2⟩,
    fun a b => ?_⟩
  refine (hbr _ (hf a).1 _ (hf b).1).imp id fun ⟨hroot, c, hc⟩ => ?_
  obtain ⟨l, hl⟩ := hsurj ((f a).1 + (f b).1, (f a).2 + (f b).2) ((hS _).2 ⟨hroot, by
    have := (hf a).2
    have := (hf b).2
    rw [map_add]
    push_cast
    omega⟩)
  have hlater : ∀ i, deg (f i).1 < deg (f l).1 → i < l := fun i hi => by
    by_contra h
    exact absurd (hmono (not_lt.1 h)) (not_le.2 hi)
  have ha := (he _ (hf a).1).1
  have hb := (he _ (hf b).1).1
  have hl1 : deg (f l).1 = deg (f a).1 + deg (f b).1 := by rw [hl, map_add]
  refine ⟨l, hlater a (by omega), hlater b (by omega), by simp only [hl], by simp only [hl], c, ?_⟩
  simpa only [hl] using hc

end HopfAlgebra.BorelTorus
