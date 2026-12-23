import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ExactSequences
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ImageClasses
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.KernelBasis
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.LowerParts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.SignFamilies
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.LocusExtensions

/-!
# Exactness of the maps of a letter without supports

Let all letters of a web have the sign `1`. Then the products of Schur classes for partitions in
rectangles are a basis of the homology of the pieces of the weight filtration. The map of a letter
takes those without a part zero to different products for the next level, up to sign, and the others
to zero. These come from the level before. So the maps of a letter are exact off an open part that
contains the points where its square block is invertible.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_isStalkBasis_schurSection`: the basis.
* `FurtherNotions.WebsterWilliamson.isExactFamily_twistedArrow`: exactness.
-/

universe w

open CategoryTheory DerivedCategory Limits Opposite WebsterWilliamson QuotientStack Web
open _root_.StatementNotions.EtaleCohomology _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

variable {N : ℕ} {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) [IsAlgClosed F] {W : Web N} {ι : Type} [Fintype ι] {m : ι → ℕ}
  {κ : ∀ t, W.Corner (m t)} (hκ : Function.Injective fun t ↦ W.right (κ t).vertex) {σ : ι → ℤˣ}
  (hσ : ∀ t, σ t = 1) {A B C : ι → ℕ}
  (hs : ∀ t i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
    W.edge (W.right (κ t).vertex) ((κ t).col j))

omit [Fintype k] [Fintype ι] in
include hσ in
/-- The closed part where all first columns vanish. -/
theorem levelOpen_one_eq :
    levelOpen k hκ σ A 1 = nonzeroPart (isBlockUnion_kernelEntries A hκ) k := by
  have h : {t | σ t = 1}.indicator A = A := Set.indicator_eq_self.2 fun t _ ↦ hσ t
  unfold levelOpen
  congr 1
  rw [h]

include hs in
/-- Products of Schur classes are a basis of the homology of a piece without supports. -/
theorem exists_isStalkBasis_schurSection [Finite W.Edge] (hA : ∀ t, A t ≤ m t) {b j : ℤ} {D : ℕ}
    (hD : 2 * b + j = D) :
    ∃ x : (∀ t, Fin (A t) → ℕ) → ∀ p : Chart (W.stack k) F,
        ((Plus.homologyFunctor _ j).obj ((kernelOver k hκ σ A).image F ℓ b)).obj.obj (op p),
      IsStalkBasis ℓ ((Plus.homologyFunctor _ j).obj ((kernelOver k hκ σ A).image F ℓ b))
        (fun ν ↦ (isUnit_natCard k ℓ).unit ^ (-(b - (∑ t, ∑ i, ν t i : ℕ)))) x
          (fun T ↦ boxes A (fun t ↦ corank ((κ t).map k) T) D) ∧
      ∀ (ν : ∀ t, Fin (A t) → ℕ) {β : ℤ} (hβ : 2 * β + j = 0)
        (h : β + (∑ t, ∑ i, ν t i : ℕ) = b) (p : Chart (W.stack k) F),
          x ν p = twistSection hβ (schurSection c hκ hσ hA ν h) p := by
  obtain ⟨L, s, hs'⟩ := exists_isOpenQuotient
    (hP := openSubstack_of_hom F (kernelOver k hκ σ A).closed) (constantSheaf F ℓ ∅ b)
  have h₁ : IsOpenQuotient (openSubstack_of_hom F (levelOpen k hκ σ A 1)) s := hs'
  rw [levelOpen_one_eq hκ hσ] at h₁
  exact ClosedOver.exists_isStalkBasis (hasFullSupport_kernelOver hκ hσ) (L := fun _ ↦ L) hs'
    (hn := neg_add_cancel j) (h := by lia)
    (hasClassBasis_kernelWeb c hκ hs hA (isUnion_firstColumns hκ hA) h₁)

variable [Finite W.Vertex] [Finite W.Edge] {t : ι} {n n' : Fin (m t)}
  (hN : ClosedBaseChange N k F ℓ)

omit [Fintype ι] in
/-- The next level of a letter without supports. -/
theorem IsStep.eq_add_one (hσ : σ t = 1) (h : IsStep σ t n A B) : A t = n ∧ B t = A t + 1 := by
  obtain ⟨-, h₁, h₂⟩ := h.eq_or.resolve_right fun h ↦ by simp [hσ] at h
  exact ⟨h₁, h₂.trans (by rw [h₁])⟩

/-- The product of Schur classes of partitions with a part zero comes from the level before. -/
theorem exists_map_stepArrow_eq [DecidableEq ι] (h : IsStep σ t n A B) (hA : ∀ t, A t ≤ m t)
    (hB : ∀ t, B t ≤ m t) {b b' β j : ℤ} (e : b' + stepDegree σ n = b) (hβ : 2 * β + j = 0)
    {ν : ∀ t, Fin (B t) → ℕ} (hν : ∀ t, Antitone (ν t)) {i : Fin (B t)} (hi : ν t i = 0)
    (h' : β + (∑ t, ∑ i, ν t i : ℕ) = b') (p : Chart (W.stack k) F) :
    ∃ y, ((Plus.homologyFunctor _ j).map (stepArrow c hκ hs hN h e)).hom.app (op p) y =
      twistSection hβ (schurSection c hκ hσ hB ν h') p := by
  obtain ⟨hn, ht⟩ := h.eq_add_one (hσ t)
  obtain ⟨μ, hμ, hμ', rfl⟩ := exists_lowerParts_eq ht h.eq_of_ne hν hi
  have h₁ := sum_lowerParts_add (le_of_eq_add_one ht h.eq_of_ne) hμ'
  have h₂ : stepDegree σ n = n := if_pos (hσ t)
  have h₃ : β + (∑ t, ∑ i, μ t i : ℕ) = b := by omega
  refine ⟨(-1 : ℤ) ^ (n : ℕ) • twistSection hβ (schurSection c hκ hσ hA μ h₃) p, ?_⟩
  have h₄ := schurSection_comp_stepArrow c hκ hσ hs hN h hA hB (hμ t) h₃ e hμ' h'
  rw [map_zsmul, map_twistSection, h₄, twistSection_zsmul, smul_smul, ← mul_pow, neg_one_mul,
    neg_neg, one_pow, one_smul]

section Step

variable [DecidableEq ι] (h : IsStep σ t n A B) (hA : ∀ t, A t ≤ m t) (hB : ∀ t, B t ≤ m t)
  {b b' j : ℤ} (e : b' + stepDegree σ n = b)

/-- The map of a letter on products of Schur classes in a degree of the homology. -/
theorem map_stepArrow_schurSection {β : ℤ} (hβ : 2 * β + j = 0) {ν : ∀ t, Fin (A t) → ℕ}
    (hν : Antitone (ν t)) (hν' : ∀ i, ν t i ≠ 0) (h₁ : β + (∑ t, ∑ i, ν t i : ℕ) = b)
    (h₂ : β + (∑ s, ∑ i, lowerParts t B ν s i : ℕ) = b') (p : Chart (W.stack k) F) :
    ((Plus.homologyFunctor _ j).map (stepArrow c hκ hs hN h e)).hom.app (op p)
        (twistSection hβ (schurSection c hκ hσ hA ν h₁) p) =
      (-1 : ℤ) ^ (n : ℕ) • twistSection hβ (schurSection c hκ hσ hB (lowerParts t B ν) h₂) p :=
  homologyMap_eq_zsmul hβ (schurSection_comp_stepArrow c hκ hσ hs hN h hA hB hν h₁ e hν' h₂) rfl



include hB in
/-- If the map of a letter takes a combination of products of Schur classes to zero near a point
where the square block of the letter is not invertible, then the coefficients of the partitions
without a part zero are divisible by the power of `ℓ`. -/
theorem dvd_of_vanishesAt_stepArrow {D : ℕ} (hD : 2 * b + j = D)
    {x : (∀ t, Fin (A t) → ℕ) → ∀ p : Chart (W.stack k) F,
      ((Plus.homologyFunctor _ j).obj ((kernelOver k hκ σ A).image F ℓ b)).obj.obj (op p)}
    (hx : ∀ (ν : ∀ t, Fin (A t) → ℕ) {β : ℤ} (hβ : 2 * β + j = 0)
      (h : β + (∑ t, ∑ i, ν t i : ℕ) = b) (p : Chart (W.stack k) F),
        x ν p = twistSection hβ (schurSection c hκ hσ hA ν h) p)
    {p : Chart (W.stack k) F} {T : PrimeSpectrum p.ring} (hT : corank ((κ t).map k) T ≠ 0)
    {a : (∀ t, Fin (A t) → ℕ) → ℤ_[ℓ]}
    (ha : VanishesAt _ (((Plus.homologyFunctor _ j).map (stepArrow c hκ hs hN h e)).hom.app (op p)
      (∑ ν ∈ boxes A (fun t ↦ corank ((κ t).map k) T) D, a ν • x ν p)) T)
    {ν : ∀ t, Fin (A t) → ℕ} (hν : ν ∈ boxes A (fun t ↦ corank ((κ t).map k) T) D)
    (hν' : ∀ i, ν t i ≠ 0) : (ℓ : ℤ_[ℓ]) ^ p.level ∣ a ν := by
  obtain ⟨hn, ht⟩ := h.eq_add_one (hσ t)
  have hn' : stepDegree σ n = n := if_pos (hσ t)
  have h₁ := sum_lowerParts_add (le_of_eq_add_one ht h.eq_of_ne) hν'
  have h₂ := (mem_boxes.1 hν).2.2
  obtain ⟨D', hD'⟩ : ∃ D' : ℕ, D' + 2 * A t = D := ⟨D - 2 * A t, by omega⟩
  obtain ⟨x', hx', hx''⟩ := exists_isStalkBasis_schurSection c hκ hσ hs hB (b := b') (j := j)
    (D := D') (by omega)
  refine hx'.dvd_of_vanishesAt_map _ (P := fun ν ↦ ∀ i, ν t i ≠ 0) (φ := lowerParts t B)
    ((-1) ^ (n : ℕ)) (fun μ hμ hμ' ↦ ?_) (fun μ hμ hμ' ↦ ?_) (fun μ hμ hμ' μ' hμ₁ hμ₁' ↦ ?_) ha hν
      hν'
  · obtain ⟨i, hi⟩ := not_forall_not.1 hμ'
    have h₃ := (mem_boxes.1 hμ).2
    have hβ : 2 * (b - (∑ t, ∑ i, μ t i : ℕ)) + j = 0 := by omega
    exact homologyMap_eq_zero hβ (schurSection_comp_stepArrow_eq_zero c hκ hσ hs hN h (h₃.1 t)
      (sub_add_cancel _ _) e hA hB hi) (hx μ hβ (sub_add_cancel _ _) p)
  · have h₃ := (mem_boxes.1 hμ).2
    have h₄ := sum_lowerParts_add (le_of_eq_add_one ht h.eq_of_ne) hμ'
    have hβ : 2 * (b - (∑ t, ∑ i, μ t i : ℕ)) + j = 0 := by omega
    refine ⟨lowerParts_mem_boxes ht h.eq_of_ne hμ hμ' hT hD', ?_⟩
    rw [hx μ hβ (sub_add_cancel _ _), hx'' (lowerParts t B μ) hβ (by omega),
      map_stepArrow_schurSection c hκ hσ hs hN h hA hB e hβ (h₃.1 t) hμ' _ (by omega),
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ← Int.cast_smul_eq_zsmul ℤ_[ℓ],
      Int.cast_pow, Int.cast_neg, Int.cast_one]
  · exact lowerParts_injective ht h.eq_of_ne hμ' hμ₁'

end Step

section Zero

variable [DecidableEq ι] (h : IsStep σ t n A B) (h' : IsStep σ t n' B C)
  (hA : ∀ t, A t ≤ m t) (hB : ∀ t, B t ≤ m t) (hC : ∀ t, C t ≤ m t)
  {b b' b'' : ℤ} (e : b' + stepDegree σ n = b) (e' : b'' + stepDegree σ n' = b')

include hσ hA hB hC in
/-- The composite of two maps of a letter without supports is zero in the homology. -/
theorem map_stepArrow_comp_map_stepArrow (j : ℤ) :
    (Plus.homologyFunctor _ j).map (stepArrow c hκ hs hN h e) ≫
      (Plus.homologyFunctor _ j).map (stepArrow c hκ hs hN h' e') = 0 := by
  obtain hb | hb := lt_or_ge (2 * b + j) 0
  · exact (ClosedOver.isZero_homology_image _ hb).eq_of_src _ _
  obtain ⟨D, hD⟩ := Int.eq_ofNat_of_zero_le hb
  obtain ⟨x, hx, hx'⟩ := exists_isStalkBasis_schurSection c hκ hσ hs hA hD
  obtain ⟨hn, ht⟩ := h.eq_add_one (hσ t)
  have hn' : stepDegree σ n = n := if_pos (hσ t)
  refine hx.eq_zero fun {p} T ν hν ↦ ?_
  have h₃ := (mem_boxes.1 hν).2
  have hβ : 2 * (b - (∑ t, ∑ i, ν t i : ℕ)) + j = 0 := by omega
  rw [← Functor.map_comp]
  refine homologyMap_eq_zero hβ ?_ (hx' ν hβ (sub_add_cancel _ _) p)
  rw [← Category.assoc]
  by_cases hν' : ∀ i, ν t i ≠ 0
  · have h₄ := sum_lowerParts_add (le_of_eq_add_one ht h.eq_of_ne) hν'
    have h₅ : b - (∑ t, ∑ i, ν t i : ℕ) + (∑ s, ∑ i, lowerParts t B ν s i : ℕ) = b' := by omega
    rw [schurSection_comp_stepArrow c hκ hσ hs hN h hA hB (h₃.1 t) (sub_add_cancel _ _) e hν' h₅,
      Preadditive.zsmul_comp, schurSection_comp_stepArrow_eq_zero c hκ hσ hs hN h'
        (antitone_lowerParts h₃.1 t) h₅ e' hB hC (i := ⟨A t, by omega⟩) (dif_neg (lt_irrefl _)),
      smul_zero]
  · obtain ⟨i, hi⟩ := not_forall_not.1 hν'
    rw [schurSection_comp_stepArrow_eq_zero c hκ hσ hs hN h (h₃.1 t) (sub_add_cancel _ _) e hA hB
      hi, zero_comp]

end Zero

section Family

variable [DecidableEq ι] {M : ι → ℕ} (hM : ∀ t, M t ≤ m t) {b : (∀ t, Fin (M t + 1)) → ℤ}
  (hb : ∀ {n : Fin (m t)} {I J : ∀ t, Fin (M t + 1)}, IsStep σ t n (fun t ↦ I t) (fun t ↦ J t) →
    b J + stepDegree σ n = b I)

include hσ hM in
/-- The maps of a letter without supports are exact off an open part where the square block of the
letter is invertible. -/
theorem isExactFamily_twistedArrow
    (hT : ∀ {p : Chart (W.stack k) F} (T : PrimeSpectrum p.ring), corank ((κ t).map k) T ≤ M t)
    {U V : OpenPart (W.stack k)} (hU : ∀ {p : Chart (W.stack k) F} {T : PrimeSpectrum p.ring},
      corank ((κ t).map k) T = 0 → p.residuePoint T ∈ U.1 _) (j : ℤ) :
    IsExactFamily (closedCohomology F ℤ_[ℓ] U V false j) (twistedArrow c hκ hs hN hb) := by
  have hf {n : Fin (m t)} {I J : ∀ t, Fin (M t + 1)} :=
    twistedArrow_eq c hκ hs hN hb (n := n) (I := I) (J := J)
  have hf' {I J : ∀ t, Fin (M t + 1)} := twistedArrow_eq_zero c hκ hs hN hb (I := I) (J := J)
  refine isExactFamily_of_isExactOff fun J ↦ ?_
  have hJ (I : ∀ t, Fin (M t + 1)) (t : ι) : (I t : ℕ) ≤ m t := (I t).is_le.trans (hM t)
  have hJ' (L : ℕ) (hL : L < M t + 1) : ((Function.update J t ⟨L, hL⟩ t : Fin _) : ℕ) = L ∧
      ∀ s ≠ t, ((Function.update J t ⟨L, hL⟩ s : Fin _) : ℕ) = J s := by
    refine ⟨by simp, fun s hs ↦ by simp [hs]⟩
  obtain ⟨I, hI⟩ : ∃ I, ((J t : ℕ) = 0 ∧ twistedArrow c hκ hs hN hb I J = 0) ∨
      ∃ n : Fin (m t), IsStep σ t n (fun t ↦ I t) fun t ↦ J t := by
    obtain h | h := Nat.eq_zero_or_pos (J t)
    · exact ⟨J, .inl ⟨h, hf' fun ⟨n, h⟩ ↦ by have := h.eq_add_one (hσ t); omega⟩⟩
    · obtain ⟨h₁, h₂⟩ := hJ' (J t - 1) (by omega)
      have := hJ J t
      exact ⟨_, .inr ⟨⟨J t - 1, by omega⟩, .inl ⟨hσ t, h₁, (Nat.sub_add_cancel h).symm⟩, h₂⟩⟩
  obtain ⟨L, hL⟩ : ∃ L, ((J t : ℕ) = M t ∧ twistedArrow c hκ hs hN hb J L = 0) ∨
      ∃ n : Fin (m t), IsStep σ t n (fun t ↦ J t) fun t ↦ L t := by
    obtain h | h := (J t).is_le.eq_or_lt
    · exact ⟨J, .inl ⟨h, hf' fun ⟨n, h⟩ ↦ by have := h.eq_add_one (hσ t); omega⟩⟩
    · obtain ⟨h₁, h₂⟩ := hJ' (J t + 1) (by omega)
      have := hM t
      exact ⟨_, .inr ⟨⟨J t, by omega⟩, .inl ⟨hσ t, rfl, h₁⟩, fun s hs ↦ (h₂ s hs).symm⟩⟩
  refine ⟨I, L, ?_, ?_⟩
  · obtain ⟨-, h⟩ | ⟨n, h⟩ := hI
    · rw [h, Functor.map_zero, zero_comp]
    obtain ⟨-, h'⟩ | ⟨n', h'⟩ := hL
    · rw [h', Functor.map_zero, comp_zero]
    rw [hf h, hf h']
    exact map_stepArrow_comp_map_stepArrow c hκ hσ hs hN h h' (hJ I) (hJ J) (hJ L) _ _ j
  obtain hb' | hb' := lt_or_ge (2 * b J + j) 0
  · exact isExactOff_of_isZero _ _ (ClosedOver.isZero_homology_image _ hb')
  obtain ⟨D, hD⟩ := Int.eq_ofNat_of_zero_le hb'
  obtain ⟨x, hx, hx'⟩ := exists_isStalkBasis_schurSection c hκ hσ hs (hJ J) hD
  refine hx.isExactOff fun {p} T ↦ ?_
  by_cases hT' : corank ((κ t).map k) T = 0
  · exact .inl (U.exists_isEtale (hU hT'))
  refine .inr fun a ha ν hν ↦ ?_
  obtain ⟨h₁, h₂, h₃⟩ := mem_boxes.1 hν
  by_cases hν' : ∀ i, ν t i ≠ 0
  · right
    obtain ⟨h, -⟩ | ⟨n, h⟩ := hL
    · have := hT T
      have := h₁ t ⟨0, by omega⟩
      have := hν' ⟨0, by omega⟩
      omega
    · rw [hf h] at ha
      exact dvd_of_vanishesAt_stepArrow c hκ hσ hs hN h (hJ J) (hJ L) _ hD hx' hT' ha hν hν'
  · left
    obtain ⟨i, hi⟩ := not_forall_not.1 hν'
    obtain ⟨h, -⟩ | ⟨n, h⟩ := hI
    · exact (i.2.trans_eq h).not_ge (Nat.zero_le _) |>.elim
    · have hβ : 2 * (b J - (∑ t, ∑ i, ν t i : ℕ)) + j = 0 := by omega
      rw [hf h, hx' ν hβ (sub_add_cancel _ _)]
      exact exists_map_stepArrow_eq c hκ hσ hs hN h (hJ I) (hJ J) _ hβ h₂ hi _ p

end Family

end FurtherNotions.WebsterWilliamson
