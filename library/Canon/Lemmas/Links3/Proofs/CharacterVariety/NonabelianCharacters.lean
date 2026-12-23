/-
The non-abelian characters of a group by sets and by ideals.
-/
import Canon.Bridge.Proofs.CharacterVariety.CharRing
import Canon.Published3.CharacterVariety.NonabelianCharacters

/-!
# The non-abelian part of a character variety, by sets and by ideals

* `nonabelianCharacters_eq`: the non-abelian characters.
* `hasIrreducibleNonabelianPart_iff`: they are an irreducible set exactly when the functions that
  vanish on them form a prime ideal.
* `hasAbelianAndNonabelianComponent_iff`: the irreducible components by ideals and by sets, for
  every group; `hasAbelianAndNonabelianComponent_iff_of_fg`: for a finitely generated one.
-/

open AlgebraicSet CharacterVariety

namespace Published3.Links.NonabelianCharacters

/-- A subset of an algebraic set is irreducible exactly when its vanishing ideal is prime. -/
theorem isPrime_vanishingIdeal_iff {k : Type*} [Field k] {V : Type*} (A : Subalgebra k (V → k))
    (S : Set V) : (vanishingIdeal A S).IsPrime ↔ @IsIrreducible V (zariskiTopology A) S := by
  let _ := zariskiTopology A
  refine ⟨fun h => ⟨?_, ?_⟩, vanishingIdeal_isPrime_of_isIrreducible A⟩
  · by_contra hS
    rw [Set.not_nonempty_iff_eq_empty.1 hS, vanishingIdeal_empty] at h
    exact h.ne_top rfl
  · rw [isPreirreducible_iff_isClosed_union_isClosed]
    intro Z₁ Z₂ h₁ h₂ hsub
    by_contra! hcon
    obtain ⟨x₁, hx₁, hZ₁⟩ := Set.not_subset.1 hcon.1
    obtain ⟨x₂, hx₂, hZ₂⟩ := Set.not_subset.1 hcon.2
    obtain ⟨T₁, rfl⟩ := (isClosed_iff A Z₁).1 h₁
    obtain ⟨T₂, rfl⟩ := (isClosed_iff A Z₂).1 h₂
    simp only [zeroLocus, Set.mem_ofPred_eq, not_forall] at hZ₁ hZ₂
    obtain ⟨f₁, hf₁, hne₁⟩ := hZ₁
    obtain ⟨f₂, hf₂, hne₂⟩ := hZ₂
    have hmul : f₁ * f₂ ∈ vanishingIdeal A S := fun x hx => by
      rcases hsub hx with h' | h'
      · simp [h' f₁ hf₁]
      · simp [h' f₂ hf₂]
    exact (h.mem_or_mem hmul).elim (fun h' => hne₁ (h' x₁ hx₁)) fun h' => hne₂ (h' x₂ hx₂)

variable (G : Type*) [Group G]

/-- The two sets of non-abelian characters are the same. -/
theorem nonabelianCharacters_eq :
    Canon.CharacterVariety.nonabelianCharacters G = nonabelianCharacters G := by
  ext χ
  simp only [Canon.CharacterVariety.nonabelianCharacters, nonabelianCharacters, not_forall]
  rfl

/-- The non-abelian characters are an irreducible set exactly when the functions that vanish on them
form a prime ideal. -/
theorem hasIrreducibleNonabelianPart_iff :
    Canon.CharacterVariety.HasIrreducibleNonabelianPart G ↔ HasIrreducibleNonabelianPart G := by
  rw [HasIrreducibleNonabelianPart, ← nonabelianCharacters_eq]
  exact isPrime_vanishingIdeal_iff (characterCoordinateRing G) _

/-- The characters of a group have the abelian ones and one other set as their irreducible
components exactly when this is so for the minimal prime ideals, and each of these ideals consists
of all functions that vanish at its common zeros. -/
theorem hasAbelianAndNonabelianComponent_iff : HasAbelianAndNonabelianComponent G ↔
    Canon.CharacterVariety.HasAbelianAndNonabelianComponent G ∧
      ∀ P : Ideal (characterCoordinateRing G), P ∈ Canon.CharacterVariety.componentIdeals G →
        vanishingIdeal _ (zeroLocus (characterCoordinateRing G) P) = P := by
  let A := characterCoordinateRing G
  let _ := zariskiTopology A
  have hI {P Q : Ideal A} (h : vanishingIdeal A (zeroLocus A (P : Set A)) = P)
      (hPQ : zeroLocus A (P : Set A) ⊆ zeroLocus A (Q : Set A)) : Q ≤ P := by
    rw [← h]
    exact fun f hf x hx => hPQ hx f hf
  constructor
  · rintro ⟨C, hne, hC⟩
    have hab : abelianCharacters G ∈ AlgebraicSet.irreducibleComponents A := hC ▸ Set.mem_insert _ _
    have hC' : C ∈ AlgebraicSet.irreducibleComponents A := hC ▸ Set.mem_insert_of_mem _ rfl
    have hZ {Z : Set (characterSet G)} (h : Z ∈ AlgebraicSet.irreducibleComponents A) :
        zeroLocus A (vanishingIdeal A Z : Set A) = Z :=
      zeroLocus_vanishingIdeal_of_isClosed A (isClosed_of_mem_irreducibleComponents Z h)
    have hprime {Z : Set (characterSet G)} (h : Z ∈ AlgebraicSet.irreducibleComponents A) :
        (vanishingIdeal A Z).IsPrime := vanishingIdeal_isPrime_of_isIrreducible A h.1
    have hle {Z W : Set (characterSet G)} (h : Z ∈ AlgebraicSet.irreducibleComponents A)
        (h' : W ∈ AlgebraicSet.irreducibleComponents A)
        (hZW : vanishingIdeal A Z ≤ vanishingIdeal A W) : Z = W := by
      have hs : W ⊆ Z := by
        rw [← hZ h, ← hZ h']
        exact zeroLocus_anti A hZW
      exact (h'.2 h.1 hs).antisymm hs
    have hmul (P : Ideal A) [P.IsPrime] :
        vanishingIdeal A (abelianCharacters G) ≤ P ∨ vanishingIdeal A C ≤ P := by
      refine (Ideal.IsPrime.mul_le ‹_›).1 (Ideal.mul_le.2 fun f hf g hg => ?_)
      have h0 : f * g = 0 := Subtype.ext (funext fun x => by
        obtain ⟨Z, hZ', hx⟩ : ∃ Z ∈ AlgebraicSet.irreducibleComponents A, x ∈ Z :=
          ⟨_, irreducibleComponent_mem_irreducibleComponents x, mem_irreducibleComponent⟩
        rw [hC] at hZ'
        rcases hZ' with rfl | rfl
        · change f.1 x * g.1 x = 0
          rw [hf x hx, zero_mul]
        · change f.1 x * g.1 x = 0
          rw [hg x hx, mul_zero])
      exact h0 ▸ P.zero_mem
    have hmin : minimalPrimes A = {vanishingIdeal A (abelianCharacters G), vanishingIdeal A C} := by
      ext P
      refine ⟨fun hP => ?_, ?_⟩
      · have := hP.1.1
        rcases hmul P with h | h
        · exact Or.inl ((hP.2 ⟨hprime hab, bot_le⟩ h).antisymm h)
        · exact Or.inr ((hP.2 ⟨hprime hC', bot_le⟩ h).antisymm h)
      · rintro (rfl | rfl)
        · refine ⟨⟨hprime hab, bot_le⟩, fun J hJ hJP => ?_⟩
          have := hJ.1
          exact (hmul J).resolve_right fun h => hne (hle hC' hab (h.trans hJP))
        · refine ⟨⟨hprime hC', bot_le⟩, fun J hJ hJP => ?_⟩
          have := hJ.1
          exact (hmul J).resolve_left fun h => hne (hle hab hC' (h.trans hJP)).symm
    refine ⟨⟨_, _, hmin, fun χ => Set.ext_iff.1 (hZ hab) χ, ?_⟩, fun P hP => ?_⟩
    · by_contra! hall
      have hs : C ⊆ abelianCharacters G := fun χ hχ => hall χ fun f hf => hf χ hχ
      exact hne (hs.antisymm (hC'.2 hab.1 hs))
    · have hP' : P ∈ minimalPrimes A := hP
      rw [hmin] at hP'
      rcases hP' with rfl | rfl
      · rw [hZ hab]
      · rw [hZ hC']
  · rintro ⟨⟨(P : Ideal A), (Q : Ideal A), hPQ, hP, χ, hχ, hna⟩, hv⟩
    have hmem {R : Ideal A} (h : R = P ∨ R = Q) : R ∈ minimalPrimes A :=
      (show minimalPrimes A = {P, Q} from hPQ) ▸ h
    have hP' : P ∈ minimalPrimes A := hmem (Or.inl rfl)
    have hQ' : Q ∈ minimalPrimes A := hmem (Or.inr rfl)
    have hirr {R : Ideal A} (h : R ∈ minimalPrimes A) : IsIrreducible (zeroLocus A (R : Set A)) :=
      (isPrime_vanishingIdeal_iff A _).1 ((hv R h).symm ▸ h.1.1)
    have hab : zeroLocus A (P : Set A) = abelianCharacters G := Set.ext fun χ => hP χ
    have hne : zeroLocus A (Q : Set A) ≠ abelianCharacters G := fun h =>
      hna ((Set.ext_iff.1 h χ).1 hχ)
    have hQP : ¬ P ≤ Q := fun h => by
      obtain rfl := (hQ'.2 hP'.1 h).antisymm h
      exact hne hab
    have hPQ' : ¬ Q ≤ P := fun h => by
      obtain rfl := (hP'.2 hQ'.1 h).antisymm h
      exact hne hab
    have hcov {Z : Set (characterSet G)} (hZ : IsIrreducible Z) :
        Z ⊆ zeroLocus A (P : Set A) ∨ Z ⊆ zeroLocus A (Q : Set A) := by
      have := vanishingIdeal_isPrime_of_isIrreducible A hZ
      obtain ⟨R, hR, hRZ⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ vanishingIdeal A Z)
      have hR' : R ∈ ({P, Q} : Set (Ideal A)) := hPQ ▸ hR
      rcases hR' with rfl | rfl
      · exact Or.inl fun x hx f hf => hRZ hf x hx
      · exact Or.inr fun x hx f hf => hRZ hf x hx
    refine ⟨zeroLocus A (Q : Set A), hne, ?_⟩
    rw [← hab]
    ext Z
    refine ⟨fun hZ => ?_, ?_⟩
    · rcases hcov hZ.1 with h | h
      · exact Or.inl (h.antisymm (hZ.2 (hirr hP') h))
      · exact Or.inr (h.antisymm (hZ.2 (hirr hQ') h))
    · rintro (rfl | rfl)
      · exact ⟨hirr hP', fun W hW hPW => (hcov hW).resolve_right fun h =>
          hPQ' (hI (hv P hP') (hPW.trans h))⟩
      · exact ⟨hirr hQ', fun W hW hQW => (hcov hW).resolve_left fun h =>
          hQP (hI (hv Q hQ') (hQW.trans h))⟩

/-- For a finitely generated group the ideals need no further condition: the characters have the
abelian ones and one other set as their irreducible components exactly when this is so for the
minimal prime ideals. -/
theorem hasAbelianAndNonabelianComponent_iff_of_fg [Group.FG G] :
    Canon.CharacterVariety.HasAbelianAndNonabelianComponent G ↔
      HasAbelianAndNonabelianComponent G :=
  CharacterVariety.hasAbelianAndNonabelianComponent_iff G

end Published3.Links.NonabelianCharacters
