/-
Uniqueness of the prime decomposition of a knot, reduced to Schubert's lemma on a prime summand
and a second splitting.
-/
import Canon.Lemmas.Knot.PrimeGenus

/-!
# From Schubert's lemma to the uniqueness of prime decompositions

Every knot of `ℝ³` is a connected sum of nontrivial prime knots
(`Knot.exists_isIteratedConnectedSum_isPrime`).  This file contains the algebra which derives
the uniqueness of such a decomposition from one statement about two splittings of a knot.

A prime knot `P` *splits off* the splitting `(X, Y)` with complement `Q`
(`Knot.SplitsOff P Q X Y`) when `P` is a summand of `X` whose complement `C` gives `Q = C # Y`,
or a summand of `Y` whose complement `C` gives `Q = X # C`.  Schubert's lemma for a knot `K`
(`Knot.PrimeSummandSplits K`) says that this happens whenever `K = P # Q = X # Y` with `P` prime
and not trivial.

## Main definitions

* `Knot.SplitsOff`: the conclusion of Schubert's lemma.
* `Knot.PrimeSummandSplits`: Schubert's lemma for one knot.
* `Knot.HasSplittingRefinement`: any two splittings of a knot have a common refinement.

## Main statements

* `Knot.HasSplittingRefinement.primeSummandSplits`: the refinement property of a knot gives
  Schubert's lemma for it.
* `Knot.exists_perm_cons_of_isPrime_summand`: a nontrivial prime summand of a connected sum of
  prime knots is isotopic to one of them, and its complement is the sum of the others.
* `Knot.IsIteratedConnectedSum.exists_perm_forall₂_isotopic`: two lists of nontrivial prime knots
  with the same connected sum agree up to order and isotopy.
* `Knot.exists_unique_prime_decomposition_of_primeSummandSplits`: Schubert's theorem on prime
  decompositions, from Schubert's lemma for all knots.
-/

open scoped Manifold

namespace Knot

variable {P Q X Y K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The knot `P` *splits off* the pair `(X, Y)` with complement `Q`: either `X` is a connected
sum of `P` and a knot `C` with `Q` a connected sum of `C` and `Y`, or `Y` is a connected sum of
`P` and a knot `C` with `Q` a connected sum of `X` and `C`. -/
def SplitsOff (P Q X Y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  (∃ C, IsConnectedSum P C X ∧ IsConnectedSum C Y Q) ∨
    ∃ C, IsConnectedSum P C Y ∧ IsConnectedSum X C Q

/-- **Schubert's lemma for the knot `K`**: whenever `K` is a connected sum of a nontrivial prime
knot `P` and a knot `Q`, and also a connected sum of knots `X` and `Y`, the prime `P` splits off
the pair `(X, Y)` with complement `Q`. -/
def PrimeSummandSplits (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  ∀ P Q X Y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, IsPrime P → ¬P.IsotopicB unknot →
    IsConnectedSum P Q K → IsConnectedSum X Y K → SplitsOff P Q X Y

/-- **The refinement property of the knot `K`**: whenever `K` is a connected sum of `A` and `B`
and also of `X` and `Y`, there are four knots `W₁₁`, `W₁₂`, `W₂₁`, `W₂₂` with `A = W₁₁ # W₁₂`,
`B = W₂₁ # W₂₂`, `X = W₁₁ # W₂₁` and `Y = W₁₂ # W₂₂`. -/
def HasSplittingRefinement (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  ∀ A B X Y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, IsConnectedSum A B K →
    IsConnectedSum X Y K →
      ∃ W₁₁ W₁₂ W₂₁ W₂₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
        IsConnectedSum W₁₁ W₁₂ A ∧ IsConnectedSum W₂₁ W₂₂ B ∧ IsConnectedSum W₁₁ W₂₁ X ∧
          IsConnectedSum W₁₂ W₂₂ Y

/-! ### The genus of a summand -/

/-- A connected sum with a nontrivial first summand has larger genus than its second summand. -/
theorem IsConnectedSum.genus_lt_of_left {A B : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum A B K) (hA : ¬A.IsotopicB unknot) : genus B < genus K := by
  have hadd := genus_eq_add_of_isConnectedSum h
  have h0 : genus A ≠ 0 := fun h0 => hA ((genus_eq_zero_iff_isotopic_unknot A).1 h0)
  omega

/-! ### Schubert's lemma -/

/-- The refinement property of a knot gives Schubert's lemma for it: a prime knot is one of the
two pieces into which a refinement cuts it. -/
theorem HasSplittingRefinement.primeSummandSplits (h : HasSplittingRefinement K) :
    PrimeSummandSplits K := by
  intro P Q X Y hP _ hPQ hXY
  obtain ⟨W₁₁, W₁₂, W₂₁, W₂₂, hA, hB, h1, h2⟩ := h P Q X Y hPQ hXY
  rcases hP W₁₁ W₁₂ hA with h11 | h12
  · have e1 : W₁₂.IsotopicB P := isConnectedSum_unknot_left_iff.1
      (hA.congr h11 (Link.IsotopicB.refl W₁₂) (Link.IsotopicB.refl P))
    have e2 : W₂₁.IsotopicB X := isConnectedSum_unknot_left_iff.1
      (h1.congr h11 (Link.IsotopicB.refl W₂₁) (Link.IsotopicB.refl X))
    exact Or.inr ⟨W₂₂, h2.congr e1 (Link.IsotopicB.refl W₂₂) (Link.IsotopicB.refl Y),
      hB.congr e2 (Link.IsotopicB.refl W₂₂) (Link.IsotopicB.refl Q)⟩
  · have e1 : W₁₁.IsotopicB P := isConnectedSum_unknot_right_iff.1
      (hA.congr (Link.IsotopicB.refl W₁₁) h12 (Link.IsotopicB.refl P))
    have e2 : W₂₂.IsotopicB Y := isConnectedSum_unknot_left_iff.1
      (h2.congr h12 (Link.IsotopicB.refl W₂₂) (Link.IsotopicB.refl Y))
    exact Or.inl ⟨W₂₁, h1.congr e1 (Link.IsotopicB.refl W₂₁) (Link.IsotopicB.refl X),
      hB.congr (Link.IsotopicB.refl W₂₁) e2 (Link.IsotopicB.refl Q)⟩

/-! ### Uniqueness of the prime decomposition -/

/-- Assume Schubert's lemma.  If a nontrivial prime knot `P` is a summand of a connected sum `K`
of a list of prime knots, with complement `R`, then `P` is isotopic to an entry of the list and
`R` is a connected sum of the other entries. -/
theorem exists_perm_cons_of_isPrime_summand
    (hS : ∀ M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, PrimeSummandSplits M)
    {R : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {Qs : List (Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)} (hP : IsPrime P)
    (hP1 : ¬P.IsotopicB unknot) (hQ : ∀ Q ∈ Qs, IsPrime Q) (hQs : IsIteratedConnectedSum Qs K)
    (hK : IsConnectedSum P R K) :
    ∃ (Q : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (Qs' : List (Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)),
      Qs.Perm (Q :: Qs') ∧ Q.IsotopicB P ∧ IsIteratedConnectedSum Qs' R := by
  induction Qs generalizing K R with
  | nil => exact absurd (hK.isotopic_unknot hQs).1 hP1
  | cons Q Qs ih =>
    obtain ⟨K', hK', hs⟩ := isIteratedConnectedSum_cons.1 hQs
    rcases hS K P R Q K' hP hP1 hK hs with ⟨C, h1, h2⟩ | ⟨C, h1, h2⟩
    · have hC : C.IsotopicB unknot := (hQ Q List.mem_cons_self P C h1).resolve_left hP1
      have hPQ : P.IsotopicB Q := isConnectedSum_unknot_right_iff.1
        (h1.congr (Link.IsotopicB.refl P) hC (Link.IsotopicB.refl Q))
      have hR : K'.IsotopicB R := isConnectedSum_unknot_left_iff.1
        (h2.congr hC (Link.IsotopicB.refl K') (Link.IsotopicB.refl R))
      exact ⟨Q, Qs, List.Perm.refl _, hPQ.symm, hK'.congr hR⟩
    · obtain ⟨Q₁, Qs', hperm, hQ₁, hC⟩ :=
        ih (fun Q' hQ' => hQ Q' (List.mem_cons_of_mem _ hQ')) hK' h1
      exact ⟨Q₁, Q :: Qs', (hperm.cons Q).trans (List.Perm.swap Q₁ Q Qs'), hQ₁,
        isIteratedConnectedSum_cons.2 ⟨C, hC, h2⟩⟩

/-- Assume Schubert's lemma.  Two lists of nontrivial prime knots with the same connected sum
agree up to the order of their entries and up to isotopy of the entries. -/
theorem IsIteratedConnectedSum.exists_perm_forall₂_isotopic
    (hS : ∀ M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, PrimeSummandSplits M)
    {Ps Qs : List (Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)}
    (hPs : IsIteratedConnectedSum Ps K) (hQs : IsIteratedConnectedSum Qs K)
    (hP : ∀ P ∈ Ps, IsPrime P ∧ ¬P.IsotopicB unknot)
    (hQ : ∀ Q ∈ Qs, IsPrime Q ∧ ¬Q.IsotopicB unknot) :
    ∃ Qs' : List (Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
      Qs'.Perm Qs ∧ List.Forall₂ Link.IsotopicB Qs' Ps := by
  induction Ps generalizing K Qs with
  | nil =>
    cases Qs with
    | nil => exact ⟨[], List.Perm.refl _, List.Forall₂.nil⟩
    | cons Q Qs =>
      obtain ⟨K', -, hs⟩ := isIteratedConnectedSum_cons.1 hQs
      exact absurd (hs.isotopic_unknot hPs).1 (hQ Q List.mem_cons_self).2
  | cons P Ps ih =>
    obtain ⟨R, hR, hs⟩ := isIteratedConnectedSum_cons.1 hPs
    obtain ⟨Q, Qs₁, hperm, hQP, hQs₁⟩ := exists_perm_cons_of_isPrime_summand hS
      (hP P List.mem_cons_self).1 (hP P List.mem_cons_self).2 (fun Q' hQ' => (hQ Q' hQ').1) hQs hs
    obtain ⟨Qs₁', hperm', hall⟩ := ih hR hQs₁ (fun P' h' => hP P' (List.mem_cons_of_mem _ h'))
      fun Q' h' => hQ Q' (hperm.mem_iff.2 (List.mem_cons_of_mem _ h'))
    exact ⟨Q :: Qs₁', (hperm'.cons Q).trans hperm.symm, List.Forall₂.cons hQP hall⟩

/-- **Schubert's theorem on prime decompositions, from Schubert's lemma.**  Assume Schubert's
lemma for all knots.  Then every knot `K` of `ℝ³` is a connected sum of a list of nontrivial
prime knots, any other such list agrees with it up to order and isotopy, and a trivial knot is
not a connected sum of two nontrivial knots. -/
theorem exists_unique_prime_decomposition_of_primeSummandSplits
    (hS : ∀ M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, PrimeSummandSplits M)
    (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    (∃ Ps : List (Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
        (∀ P ∈ Ps, IsPrime P ∧ ¬P.IsotopicB unknot) ∧ IsIteratedConnectedSum Ps K ∧
          ∀ Qs : List (Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
            (∀ Q ∈ Qs, IsPrime Q ∧ ¬Q.IsotopicB unknot) → IsIteratedConnectedSum Qs K →
              ∃ Qs' : List (Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1),
                Qs'.Perm Qs ∧ List.Forall₂ Link.IsotopicB Qs' Ps) ∧
      (K.IsotopicB unknot →
        ∀ K₁ K₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
          ¬K₁.IsotopicB unknot → ¬K₂.IsotopicB unknot → ¬IsConnectedSum K₁ K₂ K) := by
  obtain ⟨Ps, hP, hPs⟩ := exists_isIteratedConnectedSum_isPrime K
  exact ⟨⟨Ps, hP, hPs, fun Qs hQ hQs => hPs.exists_perm_forall₂_isotopic hS hQs hP hQ⟩,
    fun hK K₁ K₂ h₁ _ h => h₁ (h.isotopic_unknot hK).1⟩

end Knot
