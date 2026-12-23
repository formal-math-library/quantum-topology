import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Adic.ExactScalars
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.FlagClasses
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.LetterCoranks
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.PieceBases
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.SignFamilies
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.StratumMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.SignChange

/-!
# Exactness of the maps of the positive letters

Off the open cell of a positive letter of a coloured diagram, or off a larger open substack, there
is an open part on which the maps of the letter are exact on the sections with supports. By the
change of signs it is enough to show this if all letters have the sign `-1`. Then the maps of a
letter go to the next smaller level. On a stratum, where all square blocks have constant ranks,
consider the maps from the shifts of a sheaf to the pieces of the weight filtration. Those that a
map of the letter kills come from the level before, and the first map is injective on them.

## Main results

* `FurtherNotions.WebsterWilliamson.isZero_kernelOver_image`: the pieces for too large levels are zero.
* `FurtherNotions.WebsterWilliamson.isExactFamily_twistedArrow_of_rank_lt`: exactness on a stratum.
* `FurtherNotions.WebsterWilliamson.exists_isExactFamily_wordArrow_of_eq_true`: the positive letters.
-/

universe w

open CategoryTheory DerivedCategory Limits Opposite WebsterWilliamson QuotientStack Web
open _root_.StatementNotions.EtaleCohomology _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

section Web

variable (c : ChernClasses.{w} k F ℓ) {N : ℕ} {W : Web N} [Finite W.Vertex] [Finite W.Edge]
  {ι : Type} [Fintype ι] [DecidableEq ι] {m M : ι → ℕ} {κ : ∀ t, W.Corner (m t)}
  (hκ : Function.Injective fun t ↦ W.right (κ t).vertex) {σ : ι → ℤˣ} (hσ : ∀ t, σ t = -1)
  (hs : ∀ t i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
    W.edge (W.right (κ t).vertex) ((κ t).col j)) (hN : ClosedBaseChange N k F ℓ) {t : ι}
  (hM : ∀ t, M t ≤ m t) {b : (∀ t, Fin (M t + 1)) → ℤ}
  (hb : ∀ {n : Fin (m t)} {I J : ∀ t, Fin (M t + 1)}, IsStep σ t n (fun t ↦ I t) (fun t ↦ J t) →
    b J + stepDegree σ n = b I)

omit [DecidableEq ι] [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F)
  (ModuleCat.{0} ℤ_[ℓ]))] in
include hs in
/-- The piece for a level that is larger than the coranks of the block is zero. -/
theorem isZero_kernelOver_image {A : ι → ℕ} (hA : ∀ t, A t ≤ m t)
    (hT : ∀ {p : Chart (W.stack k) F} (T : PrimeSpectrum p.ring), corank ((κ t).map k) T < A t)
    (b : ℤ) : IsZero ((kernelOver k hκ σ A).image F ℓ b) := by
  obtain ⟨e⟩ := nonempty_kernelOver_image_iso (k := k) (F := F) (ℓ := ℓ) hκ (σ := σ) hA
    (sub_add_cancel b _)
  exact ((hasRankBases_kernelOver_image hκ hA hs _).isZero hT).of_iso e

include hσ hM in
/-- The maps of a letter are exact on the sections with support in a closed substack, over an open
one. The hypotheses are about maps from the sheaves on their intersection: those that the next map
of the letter kills come from the level before, and the map from the largest level is injective on
them. -/
theorem isExactFamily_twistedArrow_of_stratumSheaves {U V : OpenPart (W.stack k)}
    (hT : ∀ {p : Chart (W.stack k) F} (T : PrimeSpectrum p.ring), corank ((κ t).map k) T ≤ M t)
    (ht : m t ≠ 0)
    (H₁ : ∀ {A B : ι → ℕ}, (∀ t, A t ≤ m t) → ∀ {n : Fin (m t)} (h : IsStep σ t n A B) {b b' : ℤ}
      (e : b' + stepDegree σ n = b) {X : WeilSheaf (W.stack k) F ℤ_[ℓ]},
        stratumSheaves F ℤ_[ℓ] U V X → ∀ (i : ℤ) (u : ((Plus.singleFunctor _ 0).obj X)⟦i⟧ ⟶
          (kernelOver k hκ σ B).image F ℓ b'), (∀ {C : ι → ℕ} {n' : Fin (m t)}
            (h' : IsStep σ t n' B C) {b'' : ℤ} (e' : b'' + stepDegree σ n' = b'),
              u ≫ stepArrow c hκ hs hN h' e' = 0) → ∃ v, v ≫ stepArrow c hκ hs hN h e = u)
    (H₂ : ∀ {A B : ι → ℕ}, (∀ t, A t ≤ m t) → A t = m t → ∀ {n : Fin (m t)} (h : IsStep σ t n A B)
      {b b' : ℤ} (e : b' + stepDegree σ n = b) {X : WeilSheaf (W.stack k) F ℤ_[ℓ]},
        stratumSheaves F ℤ_[ℓ] U V X → ∀ (i : ℤ) (u : ((Plus.singleFunctor _ 0).obj X)⟦i⟧ ⟶
          (kernelOver k hκ σ A).image F ℓ b), u ≫ stepArrow c hκ hs hN h e = 0 → u = 0) (j : ℤ) :
    IsExactFamily (closedCohomology F ℤ_[ℓ] U V true j) (twistedArrow c hκ hs hN hb) := by
  have := Fintype.ofFinite (∀ t, Fin (M t + 1))
  refine isExactFamily_of_stratumSheaves (fun J ↦ ?_) j
  have hJ (I : ∀ t, Fin (M t + 1)) (t : ι) : (I t : ℕ) ≤ m t := (I t).is_le.trans (hM t)
  have hf {n : Fin (m t)} {I J : ∀ t, Fin (M t + 1)} :=
    twistedArrow_eq c hκ hs hN hb (n := n) (I := I) (J := J)
  have hI {L : ℕ} (hL : L ≤ M t) :
      ∃ I : ∀ t, Fin (M t + 1), (I t : ℕ) = L ∧ ∀ s ≠ t, (I s : ℕ) = J s :=
    ⟨Function.update J t ⟨L, Nat.lt_succ_of_le hL⟩, by simp, fun s hs ↦ by simp [hs]⟩
  have hJt := (J t).is_le
  obtain h | h := (hJ J t).eq_or_lt
  · obtain ⟨L, hL, hL'⟩ := hI (L := J t - 1) (by omega)
    have h' : IsStep σ t (⟨J t - 1, by omega⟩ : Fin (m t)) (fun t ↦ J t) fun t ↦ L t :=
      ⟨.inr ⟨hσ t, (Nat.sub_add_cancel (by omega)).symm, hL⟩, fun s hs ↦ (hL' s hs).symm⟩
    exact ⟨J, fun X hX i x hx ↦ ⟨0, by
      rw [H₂ (hJ J) h h' (hb h') hX i x (hf h' ▸ hx L), zero_comp]⟩⟩
  have key {A : ι → ℕ} (hA : ∀ t, A t ≤ m t) (h' : IsStep σ t ⟨J t, h⟩ A fun t ↦ J t) {b' : ℤ}
      (e : b J + stepDegree σ (⟨J t, h⟩ : Fin (m t)) = b') {X : WeilSheaf (W.stack k) F ℤ_[ℓ]}
      (hX : stratumSheaves F ℤ_[ℓ] U V X) (i : ℤ)
      (x : ((Plus.singleFunctor _ 0).obj X)⟦i⟧ ⟶ (kernelOver k hκ σ fun t ↦ J t).image F ℓ (b J))
      (hx : ∀ L, x ≫ twistedArrow c hκ hs hN hb J L = 0) :
      ∃ v, v ≫ stepArrow c hκ hs hN h' e = x := by
    refine H₁ hA h' e hX i x fun {C n} h₁ {b''} e' ↦ ?_
    obtain ⟨h₂, h₃⟩ := h₁.add_one_eq (hσ t)
    obtain ⟨L, hL, hL'⟩ := hI (L := n) (by omega)
    obtain rfl : C = fun t ↦ (L t : ℕ) := by
      funext s
      obtain rfl | hs := eq_or_ne s t
      · exact h₃.trans hL.symm
      · exact (h₁.eq_of_ne s hs).symm.trans (hL' s hs).symm
    obtain rfl := add_right_cancel (e'.trans (hb h₁).symm)
    exact hf h₁ ▸ hx L
  obtain h' | h' := hJt.eq_or_lt
  · let A := Function.update (fun t ↦ (J t : ℕ)) t (J t + 1)
    have hA (s : ι) : A s ≤ m s := by
      obtain rfl | hs := eq_or_ne s t
      · simpa [A] using h
      · simpa [A, hs] using hJ J s
    refine ⟨J, fun X hX i x hx ↦ ⟨0, ?_⟩⟩
    obtain ⟨v, rfl⟩ := key hA ⟨.inr ⟨hσ t, by simp [A], rfl⟩, fun s hs ↦ by simp [A, hs]⟩ rfl hX i
      x hx
    rw [(isZero_kernelOver_image hκ hs hA (fun T ↦ (hT T).trans_lt (by simp [A, h'])) _).eq_of_tgt v
      0, zero_comp, zero_comp]
  · obtain ⟨I, h₁, h₂⟩ := hI (L := J t + 1) h'
    have h₃ : IsStep σ t ⟨J t, h⟩ (fun t ↦ I t) fun t ↦ J t := ⟨.inr ⟨hσ t, h₁, rfl⟩, h₂⟩
    refine ⟨I, fun X hX i x hx ↦ ?_⟩
    obtain ⟨v, hv⟩ := key (hJ I) h₃ (hb h₃) hX i x hx
    exact ⟨v, by rw [hf h₃, hv]⟩

include hσ hM in
/-- The maps of a letter are exact on the sections with supports, if the square blocks have constant
ranks on the stratum and that of this letter is not invertible there. -/
theorem isExactFamily_twistedArrow_of_rank_lt {U V : OpenPart (W.stack k)}
    (hT : ∀ {p : Chart (W.stack k) F} (T : PrimeSpectrum p.ring), corank ((κ t).map k) T ≤ M t)
    {r : ι → ℕ} (hr : ∀ t (L : Type) [Field L] [Algebra k L] (x : (W.stack k).Points L),
      x ∈ V.1 L → x ∉ U.1 L → (matrixStack.points L (((κ t).map k).onPoints x)).rank = r t)
    (hrt : r t < m t) (j : ℤ) :
    IsExactFamily (closedCohomology F ℤ_[ℓ] U V true j) (twistedArrow c hκ hs hN hb) := by
  obtain rfl : σ = -1 := funext hσ
  refine isExactFamily_twistedArrow_of_stratumSheaves c hκ hσ hs hN hM hb hT (by omega)
    (fun {A B} hA {n} h {b b'} e {X} hX i u hu ↦ ?_)
    (fun {A B} hA hA' {n} h {b b'} e {X} hX i u hu ↦ ?_) j
  · obtain ⟨L, hL, rfl, rfl⟩ := h.exists_update_eq (hσ t)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hL'⟩ :=
      exists_isLevelSystem (i := i) hκ c hs hN hr hX (fun s ↦ (hL s).trans (hA s)) t
    exact exists_comp_stepArrow_eq c hκ hs hN (hσ t) e hL' hrt u hu
  · obtain ⟨L, hL, rfl, rfl⟩ := h.exists_update_eq (hσ t)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hL'⟩ :=
      exists_isLevelSystem (i := i) hκ c hs hN hr hX (fun s ↦ (hL s).trans (hA s)) t
    exact eq_zero_of_comp_stepArrow_eq_zero c hκ hs hN (hσ t) e hL' (by simpa using hA') u hu

end Web

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)} (O : Type) [CommRing O]
  [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O]
  {c : ChernClasses.{w} k F ℓ} {hN : ClosedBaseChange (∑ r, μ r) k F ℓ} {t : Fin w.length}

/-- Off an open substack that contains the open cell of a positive letter, there is an open part on
which the maps of the letter are exact on the sections with supports. -/
theorem exists_isExactFamily_wordArrow_of_eq_true (ht : (w.get t).2 = true)
    {U : OpenPart ((colouredWeb μ w).stack k)}
    (hU : (_root_.WebsterWilliamson.letterCell μ w t k).1 ≤ U.1) (hU' : U.1 ≠ ⊤) :
    ∃ V : OpenPart _, ¬ V.1 ≤ U.1 ∧
      ∀ j, IsExactFamily (closedCohomology F O U V (w.get t).2 j) (wordArrow O c hN t) := by
  obtain ⟨V, r, hV, hr, hrt⟩ := exists_rank_lt_letterSize hU hU'
  refine ⟨V, hV, fun j ↦ isExactFamily_wordArrow O ?_⟩
  rw [ht]
  have hM (t : Fin w.length) : maxLevel μ w t ≤ letterSize μ w t := min_le_right _ _
  exact isExactFamily_letterArrow_of_eq c (injective_letterCorner μ w) hM
    (letterCorner_edge_col μ w) hN (σ := -1) (if_pos ht).symm fun hb ↦
      isExactFamily_twistedArrow_of_rank_lt c (injective_letterCorner μ w) (fun _ ↦ rfl)
        (letterCorner_edge_col μ w) hN hM hb (corank_letterCorner_le t)
        (fun s L _ _ x hx hx' ↦ hr L x hx hx' s) hrt j

end FurtherNotions.WebsterWilliamson
