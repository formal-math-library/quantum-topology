import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.FlagMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.PartMaps

/-!
# Direct images from flags are direct sums

Let a direct image of a constant sheaf come from the quotient stack of a web. If all strands are
divided, then this gives another direct image. We show that it is a direct sum of copies of the
former, with twists and shifts.

## Main definitions

* `FurtherNotions.WebsterWilliamson.IsShiftedSum d X Y`: the objects `Y b` are finite direct sums of
  objects `X (b - a)` with `a ≤ d`.
* `WebsterWilliamson.Web.StrandPairs V`: the pairs of different indices in a strand.
* `FurtherNotions.WebsterWilliamson.IsFlagSum`: the direct images along a map of webs are such sums.

## Main results

* `FurtherNotions.WebsterWilliamson.isFlagSum_fromFlags`: this holds, if all strands are divided.
-/

open CategoryTheory DerivedCategory Functor Limits WebsterWilliamson QuotientStack Web
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Sums

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C] {d d' : ℕ}
  {X Y Z : ℤ → C}

/-- Each object `Y b` is a finite direct sum of objects `X (b - a)` with `0 ≤ a ≤ d`, and `X b` is
one of them. -/
def IsShiftedSum (d : ℕ) (X Y : ℤ → C) : Prop :=
  ∀ b, ∃ (ι : Type) (_ : Finite ι) (a : ι → ℕ), (∀ i, a i ≤ d) ∧ (∃ i, a i = 0) ∧
    Nonempty (Y b ≅ ⨁ fun i ↦ X (b - a i))

theorem IsShiftedSum.mono (h : IsShiftedSum d X Y) (hd : d ≤ d') : IsShiftedSum d' X Y := fun b ↦ by
  obtain ⟨ι, hι, a, ha, h⟩ := h b
  exact ⟨ι, hι, a, fun i ↦ (ha i).trans hd, h⟩

theorem isShiftedSum_of_iso (e : ∀ b, Nonempty (Y b ≅ X b)) : IsShiftedSum d X Y := fun b ↦
  ⟨Unit, inferInstance, fun _ ↦ 0, fun _ ↦ zero_le, ⟨(), rfl⟩, (e b).map fun e ↦ e ≪≫
    eqToIso (congrArg X (by simp)) ≪≫ (biproductUniqueIso fun _ : Unit ↦ X (b - (0 : ℕ))).symm⟩

/-- Direct sums of direct sums. -/
theorem IsShiftedSum.trans (h : IsShiftedSum d X Y) (h' : IsShiftedSum d' Y Z) :
    IsShiftedSum (d + d') X Z := fun b ↦ by
  obtain ⟨ι, hι, a, ha, ⟨i₀, h₀⟩, ⟨e⟩⟩ := h' b
  choose κ hκ a' ha' h₀' e' using fun i ↦ h (b - a i)
  obtain ⟨j₀, h₀'⟩ := h₀' i₀
  refine ⟨Σ i, κ i, inferInstance, fun p ↦ a' p.1 p.2 + a p.1,
    fun p ↦ Nat.add_le_add (ha' _ _) (ha _), ⟨⟨i₀, j₀⟩, by simp [h₀, h₀']⟩, ⟨e ≪≫
      biproduct.mapIso (fun i ↦ (e' i).some) ≪≫ biproductBiproductIso _ _ ≪≫
        biproduct.mapIso fun p ↦ eqToIso (congrArg X (by push_cast; ring))⟩⟩

end Sums

end FurtherNotions.WebsterWilliamson

namespace WebsterWilliamson.Web

variable {N : ℕ}

/-- The pairs of different indices in a strand of an edge. Their number is the dimension of the
variety of the flags in all strands. -/
abbrev StrandPairs (V : Web N) : Type :=
  {p : V.Edge × Fin N × Fin N // p.2.2 < p.2.1 ∧ V.edge p.1 p.2.1 = V.edge p.1 p.2.2}

variable {V : Web N}

/-- A pair of different indices in a strand, in the right order. -/
def strandPair {x : V.Edge} {i j : Fin N} (hij : i ≠ j) (h : V.edge x i = V.edge x j) :
    V.StrandPairs :=
  ⟨(x, max i j, min i j), min_lt_max.2 hij, by
    obtain h' | h' := le_total i j <;> simp [h', h]⟩

/-- The pairs of indices after an index is split off a strand. -/
theorem natCard_strandPairs_add_le [Finite V.Edge] {D : V.Edge → Set (Fin N)} {x : V.Edge}
    {p : Fin N} (h : (V.fromRefined D).IsSplit x p) : Nat.card (V.refined D).StrandPairs +
      (Nat.card {q // V.edge x q = V.edge x p} - 1) ≤ Nat.card V.StrandPairs := by
  have : Finite (V.refined D).Edge := ‹Finite V.Edge›
  let p' : {q // V.edge x q = V.edge x p} := ⟨p, rfl⟩
  rw [← Nat.card_congr (Equiv.optionSubtypeNe p'), Finite.card_option, Nat.add_sub_cancel,
    ← Nat.card_sum]
  let f : (V.refined D).StrandPairs ⊕ {q // q ≠ p'} → V.StrandPairs :=
    Sum.elim (fun s ↦ ⟨s.1, s.2.1, ((refinedBlocks_eq_iff _ _).1 s.2.2).1⟩)
      fun q ↦ strandPair (fun h ↦ q.2 (Subtype.ext h)) q.1.2
  have hf (s : (V.refined D).StrandPairs) (q : {q // q ≠ p'}) : f (.inl s) ≠ f (.inr q) := by
    obtain ⟨⟨y, i, j⟩, hij, hs⟩ := s
    intro hf
    obtain ⟨rfl, rfl, rfl⟩ : y = x ∧ i = max q.1.1 p ∧ j = min q.1.1 p :=
      ⟨congr(($hf).1.1), congr(($hf).1.2.1), congr(($hf).1.2.2)⟩
    have := (h.edge_eq_iff _ _).1 hs
    grind
  refine Nat.card_le_card_of_injective f ?_
  rintro (s | s) (t | t) hst
  · exact congrArg _ (Subtype.ext congr(($hst).1))
  · exact (hf s t hst).elim
  · exact (hf t s hst.symm).elim
  · have h₁ : max s.1.1 p = max t.1.1 p := congr(($hst).1.2.1)
    have h₂ : min s.1.1 p = min t.1.1 p := congr(($hst).1.2.2)
    exact congrArg _ (Subtype.ext (Subtype.ext (by grind)))

end WebsterWilliamson.Web

namespace FurtherNotions.WebsterWilliamson

open Charts

variable {N : ℕ} {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {V V' V'' : Web N}

variable (k F ℓ) in
/-- For all direct images of constant sheaves from the target of a map of webs, the direct images of
the inverse images are finite direct sums of copies, with shifts up to `2 * d`. -/
def IsFlagSum (f : V'.Hom V) (d : ℕ) : Prop :=
  ∀ (S : QuotientStack k) (ψ : Map (V.stack k) S) (hψ : ψ.IsSmooth) (U U' : OpenPart (V.stack k))
    (hf : (f.map k).IsSmooth), IsShiftedSum d ((partsOver hψ U U').image F ℓ)
      (((partsOver hψ U U').pullback hf).image F ℓ)

/-- The direct images along a composite of two maps. -/
theorem IsFlagSum.comp {g : V'.Hom V} {f : V''.Hom V'} {d d' : ℕ} (hg : IsFlagSum k F ℓ g d)
    (hf : IsFlagSum k F ℓ f d') (hg' : (g.map k).IsSmooth) (hf' : (f.map k).IsSmooth) :
    IsFlagSum k F ℓ (g.comp f) (d + d') := fun S ψ hψ U U' _ ↦
  (hg S ψ hψ U U' hg').trans (hf S (ψ.comp (g.map k)) (Map.IsSmooth.comp @hψ @hg')
    (openPreimage (g.map k) U) (openPreimage (g.map k) U') hf')

/-- If all strands have the colour one, then nothing is divided. -/
theorem isFlagSum_fromFlags_of_eq {d : ℕ} (h : ∀ x, V.edge x = id) :
    IsFlagSum k F ℓ V.fromFlags d := by
  obtain ⟨Vertex, Edge, left, right, vertex, edge, h₁, h₂⟩ := V
  obtain rfl : edge = fun _ ↦ id := funext h
  intro S ψ hψ U U' hf
  exact isShiftedSum_of_iso fun b ↦ ⟨.refl _⟩

variable [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {c : ChernClasses.{w} k F ℓ}

/-- If the powers of a Chern class are a basis, then the direct image is a direct sum. -/
theorem ClosedOver.Hom.IsSplit.isShiftedSum {S : QuotientStack k} {P Q : ClosedOver S} {f : P.Hom Q}
    {χ : Character P.source} {n : ℕ} (h : f.IsSplit c χ n) :
    IsShiftedSum n (Q.image F ℓ) (P.image F ℓ) := fun b ↦
  ⟨Fin (n + 1), inferInstance, (↑), fun i ↦ Nat.le_of_lt_succ i.2, ⟨0, rfl⟩,
    ⟨(@asIso _ _ _ _ _ ((isImageBasis_iff_isIso .id _).1
      (h b (fun i ↦ b - (i : ℕ)) fun _ ↦ sub_add_cancel b _))).symm⟩⟩

variable (c) [IsAlgClosed F] (hN : ClosedBaseChange N k F ℓ)

include c hN

/-- If one index of a strand is split off, then the direct images are direct sums. -/
theorem isFlagSum_fromRefined [Finite V.Vertex] [Finite V.Edge] {D : V.Edge → Set (Fin N)}
    {x : V.Edge} {p : Fin N} (h : (V.fromRefined D).IsSplit x p) :
    IsFlagSum k F ℓ (V.fromRefined D) (Nat.card {q // V.edge x q = V.edge x p} - 1) := by
  intro S ψ hψ U U' hf
  have hd : 0 < Fintype.card {q // V.edge x q = V.edge x p} := Fintype.card_pos_iff.2 ⟨⟨p, rfl⟩⟩
  rw [Nat.card_eq_fintype_card]
  exact (isSplit_fromPullback (c := c) (Q := partsOver hψ U U')
    (d := Fintype.card {q // V.edge x q = V.edge x p} - 1) rfl hf .rfl
      (fun b X m ↦ isExtBasis_of_card_eq c h (Nat.sub_add_cancel hd).symm _ b X m)
        fun U b ↦ hN V D U b).isShiftedSum

/-- **Direct images from the flags** in all strands are direct sums of shifted copies. -/
theorem isFlagSum_fromFlags [Finite V.Vertex] [Finite V.Edge] :
    IsFlagSum k F ℓ V.fromFlags (Nat.card V.StrandPairs) := by
  induction h : Nat.card V.StrandPairs using Nat.strong_induction_on generalizing V with | _ d ih
  subst h
  have key {x : V.Edge} {p : Fin N} {D : V.Edge → Set (Fin N)} (hD : (V.fromRefined D).IsSplit x p)
      (h : IsFlagSum k F ℓ (V.refined D).fromFlags (Nat.card (V.refined D).StrandPairs)) :
      IsFlagSum k F ℓ V.fromFlags (Nat.card V.StrandPairs) := by
    have h₁ := (isFlagSum_fromRefined c hN hD).comp h (V.isSmooth_fromRefined D k)
      (V.refined D).isFlag_fromFlags.isSmooth
    exact fun S ψ hψ U U' hf ↦ (h₁ S ψ hψ U U' hf).mono
      ((add_comm _ _).trans_le (natCard_strandPairs_add_le hD))
  by_cases h : ∃ x p q, q ≠ p ∧ V.edge x q = V.edge x p
  · obtain ⟨x, p, q, hq, h⟩ := h
    obtain ⟨D, hD⟩ := exists_isSplit_fromRefined x p
    have h₁ := natCard_strandPairs_add_le hD
    have h₂ : 1 < Nat.card {q // V.edge x q = V.edge x p} :=
      Finite.one_lt_card_iff_nontrivial.2 ⟨⟨p, rfl⟩, ⟨q, h⟩, fun h ↦ hq congr(($h).1).symm⟩
    have : Finite (V.refined D).Vertex := ‹Finite V.Vertex›
    have : Finite (V.refined D).Edge := ‹Finite V.Edge›
    exact key hD (ih _ (by lia) rfl)
  · push Not at h
    by_cases h' : Nonempty (V.Edge × Fin N)
    · obtain ⟨x, p⟩ := h'
      obtain ⟨D, hD⟩ := exists_isSplit_fromRefined x p
      refine key hD (isFlagSum_fromFlags_of_eq fun y ↦ funext fun i ↦ ?_)
      by_contra hi
      exact h y i _ hi (Quotient.mk_out (s := refinedSetoid (V.edge y) (D y)) i).1
    · exact isFlagSum_fromFlags_of_eq fun x ↦ funext fun i ↦ (h' ⟨(x, i)⟩).elim

end FurtherNotions.WebsterWilliamson
