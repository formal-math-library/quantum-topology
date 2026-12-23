/-
The limit of the terms of the Kontsevich integral of a family of link pictures with narrow caps.
-/
import Canon.Lemmas.Kontsevich.Link.Kappa
import Canon.Lemmas.Kontsevich.Link.Family
import Canon.Lemmas.Kontsevich.Link.WordIntegrable
import Canon.Lemmas.KZAssociator.Asymptotic
import Canon.Lemmas.Kontsevich.Plat.PictureSlab
import Canon.Lemmas.ChordDiagram.Degree

/-!
# The limit of the terms of a family of link pictures with narrow caps and cups

In a plat whose caps and cups are narrow compared with their distances to the other strands,
the part of the Kontsevich integral that comes from the heights of the caps and of the cups
disappears in the limit: what is left is the holonomy of the braid in the middle, closed by the
caps and the cups.  This file proves this for a family `F` of link pictures and two levels
`b ≤ a`, in the calculus of tempered and negligible families of
`Canon.Lemmas.KZAssociator.Asymptotic`.

## Main results

* `Kontsevich.Plat.listIntegral_eq_convCoeff`: the iterated integral of an integrable word is
  its coefficient in the product of the series of the iterated integrals above `a`, between `b`
  and `a`, and below `b` (the splitting at two levels of
  `Canon.Lemmas.Kontsevich.Plat.PictureSlab`).
* `Kontsevich.Plat.term_eq_kappa_mul`: if the words without isolated chord are integrable, the
  term of degree `m` of a link picture is the image under the closing map of the part of degree
  `m` of the product of the three holonomies.
* `Kontsevich.Plat.wMem_negligible_map_component_mul_mul`: in a product `T S B` of series of
  words, with `S` tempered, the factors `T` and `B` may be dropped under a linear map `K`, up to
  a negligible family, if each of their nonempty words has a negligible coefficient or is
  killed by `K` together with all the words that begin, respectively end, with it.
* `Kontsevich.Plat.wMem_negligible_term_sub`,
  `Kontsevich.Plat.tendsto_term_of_tendsto_kappa_holBetween`,
  `Kontsevich.Plat.tendsto_term_of_isMorseLike`: the terms of the family and the images under
  the closing map of the holonomies between the two levels differ by a negligible family, and
  so have the same limit.  In the last form the hypotheses are: pictures of Morse links for
  small `ε`; negligible integrals above `a` for the nonempty words that begin a word without
  isolated chord; negligible integrals below `b` for the nonempty words that end such a word;
  a tempered holonomy in between.
-/

open MeasureTheory Set Filter Topology KZAssociator ChordDiagram

noncomputable section

namespace Kontsevich

namespace Plat

open Invariance LinkInvariance

section Split

variable (M : Picture)

/-- Two words of equal lengths with the same letters, read through the identification of their
index sets, have integrands that are integrable together. -/
theorem integrableOn_wordIntegrand_congr_cast {m n : ℕ} (h : m = n)
    (w : Fin m → Fin M.c × Fin M.c) (w' : Fin n → Fin M.c × Fin M.c)
    (hw : ∀ i, w i = w' (Fin.cast h i)) :
    IntegrableOn (M.wordIntegrand w) {τ : Fin m → ℝ | StrictAnti τ} volume ↔
      IntegrableOn (M.wordIntegrand w') {τ : Fin n → ℝ | StrictAnti τ} volume := by
  subst h
  rw [show w = w' from funext hw]

/-- The iterated integrals of the words of a picture over the heights above the level `a`. -/
def aboveCoeff (a : ℝ) (l : List (Fin M.c × Fin M.c)) : ℂ :=
  (M.clipBelow a).listIntegral l

/-- The iterated integrals of the words of a picture over the heights between the levels `b`
and `a`. -/
def betweenCoeff (a b : ℝ) (l : List (Fin M.c × Fin M.c)) : ℂ :=
  ((M.clipBelow b).clipAbove a).listIntegral l

/-- The iterated integrals of the words of a picture over the heights below the level `b`. -/
def belowCoeff (b : ℝ) (l : List (Fin M.c × Fin M.c)) : ℂ :=
  (M.clipAbove b).listIntegral l

/-- The iterated integral of a word with an integrable integrand is the coefficient of the word
in the product of the series of the iterated integrals above the level `a`, between `b` and `a`,
and below `b`. -/
theorem listIntegral_eq_convCoeff {a b : ℝ} (hba : b ≤ a) (l : List (Fin M.c × Fin M.c))
    (hl : IntegrableOn (M.wordIntegrand l.get) {τ : Fin l.length → ℝ | StrictAnti τ} volume) :
    M.listIntegral l =
      convCoeff (aboveCoeff M a) (convCoeff (betweenCoeff M a b) (belowCoeff M b)) l := by
  refine (listIntegral_eq_sum_sum M l hba hl).trans (Finset.sum_congr rfl fun i _ => ?_)
  show _ = aboveCoeff M a (l.take i) *
    ∑ j ∈ Finset.range ((l.drop i).length + 1),
      betweenCoeff M a b ((l.drop i).take j) * belowCoeff M b ((l.drop i).drop j)
  rw [Finset.mul_sum, List.length_drop]
  exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

end Split

section Factor

variable {k : ℕ} (M : LinkPicture k)

/-- **The holonomy factorises under the closing map.**  For a link picture in which the
integrand of every word without isolated chord is integrable, the term of degree `m` is the
image under the closing map of the part of degree `m` of the product of the holonomies of the
parts of the picture above a level `a`, between `a` and a lower level `b`, and below `b`. -/
theorem term_eq_kappa_mul (ho : ∀ e i, e ∈ M.order i ↔ M.comp e = i)
    (hnd : ∀ i, (M.order i).Nodup) {a b : ℝ} (hba : b ≤ a)
    (hint : ∀ (m : ℕ) (w : Fin m → Fin M.c × Fin M.c), (∀ j, (w j).1 < (w j).2) →
      ¬ (wordDiagram M.up M.comp M.rank w).HasIsolatedChord →
        IntegrableOn (M.wordIntegrand w) {τ : Fin m → ℝ | StrictAnti τ} volume) (m : ℕ) :
    M.term m = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m •
      kappa ℂ M (GradedCompletion.component _ m
        (M.holAbove a * (M.toPicture.holBetween a b * M.holBelow b))) := by
  have hprod : M.holAbove a * (M.toPicture.holBetween a b * M.holBelow b) =
      wordSeries (chordLetter M.c) (convCoeff (aboveCoeff M.toPicture a)
        (convCoeff (betweenCoeff M.toPicture a b) (belowCoeff M.toPicture b))) := by
    rw [← wordSeries_mul_wordSeries, ← wordSeries_mul_wordSeries]
    rfl
  rw [hprod, component_wordSeries, kappa_sum_wordProd M ho hnd]
  unfold LinkPicture.term
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : ∀ j, (w j).1 < (w j).2
  · rw [if_pos hw, if_pos hw]
    by_cases hD : (wordDiagram M.up M.comp M.rank w).HasIsolatedChord
    · rw [ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ hD, smul_zero, smul_zero]
    · have hl : IntegrableOn (M.wordIntegrand (List.ofFn w).get)
          {τ : Fin (List.ofFn w).length → ℝ | StrictAnti τ} volume :=
        (integrableOn_wordIntegrand_congr_cast M.toPicture (List.length_ofFn (f := w)) _ w
          fun i => List.get_ofFn w i).2 (hint m w hw hD)
      rw [M.toPicture.wordIntegral_eq_listIntegral w,
        listIntegral_eq_convCoeff M.toPicture hba _ hl]
  · rw [if_neg hw, if_neg hw]

end Factor

section Sandwich

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  {Q : Type*} [Fintype Q] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A linear map that vanishes on the products of the letters of all words that begin with a
word of the support of `z` vanishes on the parts of the product of the series of `z` with any
series of words. -/
theorem map_component_wordSeries_mul_eq_zero_left (τ : Q → 𝒜 1) (K : A →ₗ[ℂ] V)
    (z s : List Q → ℂ) (hz : ∀ v, z v ≠ 0 → ∀ x, K (wordProd τ (v ++ x)) = 0) (m : ℕ) :
    K (GradedCompletion.component 𝒜 m (wordSeries τ z * wordSeries τ s)) = 0 := by
  rw [wordSeries_mul_wordSeries, component_wordSeries, map_sum]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [map_smul]
  unfold convCoeff
  rw [Finset.sum_smul]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : z ((List.ofFn w).take i) = 0
  · rw [h, zero_mul, zero_smul]
  · have h' := hz _ h ((List.ofFn w).drop i)
    rw [List.take_append_drop] at h'
    rw [h', smul_zero]

/-- A linear map that vanishes on the products of the letters of all words that end with a word
of the support of `z` vanishes on the parts of the product of any series of words with the
series of `z`. -/
theorem map_component_wordSeries_mul_eq_zero_right (τ : Q → 𝒜 1) (K : A →ₗ[ℂ] V)
    (s z : List Q → ℂ) (hz : ∀ y, z y ≠ 0 → ∀ x, K (wordProd τ (x ++ y)) = 0) (m : ℕ) :
    K (GradedCompletion.component 𝒜 m (wordSeries τ s * wordSeries τ z)) = 0 := by
  rw [wordSeries_mul_wordSeries, component_wordSeries, map_sum]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [map_smul]
  unfold convCoeff
  rw [Finset.sum_smul]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : z ((List.ofFn w).drop i) = 0
  · rw [h, mul_zero, zero_smul]
  · have h' := hz _ h ((List.ofFn w).take i)
    rw [List.take_append_drop] at h'
    rw [h', smul_zero]

/-- A series of words all of whose coefficients are negligible functions is negligible. -/
theorem isNegligible_wordSeries (τ : Q → 𝒜 1) {t : ℝ → List Q → ℂ}
    (ht : ∀ v, (fun ε => t ε v) ∈ negligible) :
    IsNegligible 𝒜 fun ε => wordSeries τ (t ε) := fun d => by
  simp only [component_wordSeries]
  exact WMem.sum _ fun w _ => WMem.smul_const (ht _) _

/-- The splitting of a family of coefficient functions with value `1` at the empty word: the
coefficients of the nonempty words that are negligible functions, and the others. -/
theorem exists_coeff_decomposition (τ : Q → 𝒜 1) (T : ℝ → List Q → ℂ) (hT0 : ∀ ε, T ε [] = 1) :
    ∃ n z : ℝ → List Q → ℂ, (∀ v, (fun ε => n ε v) ∈ negligible) ∧
      (∀ ε v, z ε v ≠ 0 → v ≠ [] ∧ (fun ε => T ε v) ∉ negligible) ∧
      ∀ ε, wordSeries τ (T ε) = 1 + wordSeries τ (n ε) + wordSeries τ (z ε) := by
  classical
  refine ⟨fun ε v => if v ≠ [] ∧ (fun ε => T ε v) ∈ negligible then T ε v else 0,
    fun ε v => if v ≠ [] ∧ (fun ε => T ε v) ∉ negligible then T ε v else 0, fun v => ?_,
    fun ε v hv => ?_, fun ε => ?_⟩
  · by_cases h : v ≠ [] ∧ (fun ε => T ε v) ∈ negligible
    · simp only [if_pos h]
      exact h.2
    · simp only [if_neg h]
      exact negligible.zero_mem
  · by_contra h
    exact hv (if_neg h)
  · rw [← wordSeries_unitCoeff τ, ← wordSeries_add, ← wordSeries_add]
    refine congrArg _ (funext fun v => ?_)
    rcases v with _ | ⟨q, l⟩
    · simp [unitCoeff, hT0 ε]
    · by_cases h : (fun ε => T ε (q :: l)) ∈ negligible <;> simp [unitCoeff, h]

variable [∀ d, FiniteDimensional ℂ (𝒜 d)]

/-- **Negligible and killed factors.**  Let `K` be a linear map on a graded algebra, `S` a
tempered family of series of words, and `T`, `B` two families of coefficient functions with
value `1` at the empty word.  Suppose that every nonempty word `v` either has a negligible
coefficient `T ε v` or is such that `K` vanishes on all words beginning with `v`, and that every
nonempty word `y` either has a negligible coefficient `B ε y` or is such that `K` vanishes on
all words ending with `y`.  Then the values of `K` on the parts of the products of the series of
`T`, of `S` and of the series of `B` differ from its values on the parts of `S` by negligible
families. -/
theorem wMem_negligible_map_component_mul_mul (τ : Q → 𝒜 1) (K : A →ₗ[ℂ] V)
    {T B s : ℝ → List Q → ℂ} (hT0 : ∀ ε, T ε [] = 1) (hB0 : ∀ ε, B ε [] = 1)
    (hT : ∀ v, v ≠ [] → (∀ x, K (wordProd τ (v ++ x)) = 0) ∨ (fun ε => T ε v) ∈ negligible)
    (hB : ∀ y, y ≠ [] → (∀ x, K (wordProd τ (x ++ y)) = 0) ∨ (fun ε => B ε y) ∈ negligible)
    (hS : IsTempered 𝒜 fun ε => wordSeries τ (s ε)) (m : ℕ) :
    WMem negligible fun ε =>
      K (GradedCompletion.component 𝒜 m
        (wordSeries τ (T ε) * (wordSeries τ (s ε) * wordSeries τ (B ε)))) -
      K (GradedCompletion.component 𝒜 m (wordSeries τ (s ε))) := by
  obtain ⟨n, z, hn, hz, hTd⟩ := exists_coeff_decomposition τ T hT0
  obtain ⟨n', z', hn', hz', hBd⟩ := exists_coeff_decomposition τ B hB0
  have hN : IsNegligible 𝒜 fun ε => wordSeries τ (n ε) := isNegligible_wordSeries τ hn
  have hN' : IsNegligible 𝒜 fun ε => wordSeries τ (n' ε) := isNegligible_wordSeries τ hn'
  -- the killed parts
  have hZ : ∀ ε (c : List Q → ℂ),
      K (GradedCompletion.component 𝒜 m (wordSeries τ (z ε) * wordSeries τ c)) = 0 :=
    fun ε c => map_component_wordSeries_mul_eq_zero_left τ K _ _ (fun v hv =>
      (hT v (hz ε v hv).1).resolve_right (hz ε v hv).2) m
  have hZ' : ∀ ε (c : List Q → ℂ),
      K (GradedCompletion.component 𝒜 m (wordSeries τ c * wordSeries τ (z' ε))) = 0 :=
    fun ε c => map_component_wordSeries_mul_eq_zero_right τ K _ _ (fun y hy =>
      (hB y (hz' ε y hy).1).resolve_right (hz' ε y hy).2) m
  -- the negligible part
  have hneg : IsNegligible 𝒜 fun ε =>
      wordSeries τ (n ε) * wordSeries τ (s ε) + wordSeries τ (s ε) * wordSeries τ (n' ε) +
        wordSeries τ (n ε) * wordSeries τ (s ε) * wordSeries τ (n' ε) :=
    ((hN.mul_isTempered hS).add (hS.mul_isNegligible hN')).add
      ((hN.mul_isTempered hS).mul_isTempered hN'.isTempered)
  have hfun : (fun ε =>
      K (GradedCompletion.component 𝒜 m
        (wordSeries τ (T ε) * (wordSeries τ (s ε) * wordSeries τ (B ε)))) -
      K (GradedCompletion.component 𝒜 m (wordSeries τ (s ε)))) =
      fun ε => K (GradedCompletion.component 𝒜 m
        (wordSeries τ (n ε) * wordSeries τ (s ε) + wordSeries τ (s ε) * wordSeries τ (n' ε) +
          wordSeries τ (n ε) * wordSeries τ (s ε) * wordSeries τ (n' ε))) := by
    funext ε
    have e1 : wordSeries τ (T ε) * (wordSeries τ (s ε) * wordSeries τ (B ε)) =
        wordSeries τ (s ε) +
        (wordSeries τ (n ε) * wordSeries τ (s ε) + wordSeries τ (s ε) * wordSeries τ (n' ε) +
          wordSeries τ (n ε) * wordSeries τ (s ε) * wordSeries τ (n' ε)) +
        wordSeries τ (z ε) * (wordSeries τ (s ε) * wordSeries τ (B ε)) +
        (wordSeries τ (s ε) + wordSeries τ (n ε) * wordSeries τ (s ε)) * wordSeries τ (z' ε) := by
      rw [hTd ε, hBd ε]
      noncomm_ring
    have e2 : wordSeries τ (s ε) * wordSeries τ (B ε) =
        wordSeries τ (convCoeff (s ε) (B ε)) := wordSeries_mul_wordSeries τ _ _
    have e3 : wordSeries τ (s ε) + wordSeries τ (n ε) * wordSeries τ (s ε) =
        wordSeries τ (fun l => s ε l + convCoeff (n ε) (s ε) l) := by
      rw [wordSeries_add, wordSeries_mul_wordSeries]
    rw [e1, map_add, map_add, map_add, map_add, map_add, map_add, e2, hZ ε, e3, hZ' ε]
    abel
  rw [hfun]
  exact (hneg m).linear K

end Sandwich

section Family

variable {k : ℕ} (F : LinkPictureFamily k)

/-- **The caps and the cups drop out in the limit.**  Let `F` be a family of link pictures and
`b ≤ a` two levels such that, as the parameter `ε` tends to `0⁺`,

* eventually the integrand of every word without isolated chord is integrable;
* every nonempty word `v` either gives an isolated chord to every word that begins with `v`, or
  has a negligible iterated integral over the heights above `a`;
* every nonempty word `y` either gives an isolated chord to every word that ends with `y`, or
  has a negligible iterated integral over the heights below `b`;
* the holonomy of the part between the levels `b` and `a` is tempered.

Then the term of degree `m` differs by a negligible family from the image under the closing map
of the part of degree `m` of the holonomy between the two levels, divided by `(2πi) ^ m`. -/
theorem wMem_negligible_term_sub (ho : ∀ e i, e ∈ F.order i ↔ F.comp e = i)
    (hnd : ∀ i, (F.order i).Nodup) {a b : ℝ} (hba : b ≤ a)
    (hint : ∀ᶠ ε in 𝓝[>] 0, ∀ (m : ℕ) (w : Fin m → Fin F.c × Fin F.c),
      (∀ j, (w j).1 < (w j).2) → ¬ (wordDiagram F.up F.comp F.rank w).HasIsolatedChord →
        IntegrableOn ((F.pic ε).wordIntegrand w) {τ : Fin m → ℝ | StrictAnti τ} volume)
    (htop : ∀ v : List (Fin F.c × Fin F.c), v ≠ [] → (∀ q ∈ v, q.1 < q.2) →
      (∀ x : List (Fin F.c × Fin F.c), (∀ q ∈ x, q.1 < q.2) →
        (wordDiagram F.up F.comp F.rank (v ++ x).get).HasIsolatedChord) ∨
      (fun ε => aboveCoeff (F.pic ε).toPicture a v) ∈ negligible)
    (hbot : ∀ y : List (Fin F.c × Fin F.c), y ≠ [] → (∀ q ∈ y, q.1 < q.2) →
      (∀ x : List (Fin F.c × Fin F.c), (∀ q ∈ x, q.1 < q.2) →
        (wordDiagram F.up F.comp F.rank (x ++ y).get).HasIsolatedChord) ∨
      (fun ε => belowCoeff (F.pic ε).toPicture b y) ∈ negligible)
    (hmid : IsTempered _ fun ε => F.toPictureFamily.holBetween ε a b) (m : ℕ) :
    WMem negligible fun ε => (F.pic ε).term m -
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m •
        LinkInvariance.kappa ℂ (F.pic ε)
          (GradedCompletion.component (StrandChord.ChordAlgebra.degreePart ℂ (Fin F.c)) m
            (F.toPictureFamily.holBetween ε a b)) := by
  set K : StrandChord.ChordAlgebra ℂ (Fin F.c) →ₗ[ℂ] ReducedSpace ℂ k :=
    LinkInvariance.kappa ℂ (F.pic 0)
    with hK
  -- the closing map vanishes on the words with a pair not of the form `e < f` and on the
  -- words with an isolated chord
  have hkill : ∀ l : List (Fin F.c × Fin F.c),
      ((∀ q ∈ l, q.1 < q.2) → (wordDiagram F.up F.comp F.rank l.get).HasIsolatedChord) →
        K (wordProd (chordLetter F.c) l) = 0 := by
    intro l hl
    rw [wordProd_chordLetter_list]
    by_cases hv : ∀ q ∈ l, q.1 < q.2
    · rw [if_pos hv]
      have h1 := kappa_chordProd (R := ℂ) (F.pic 0) ho hnd l fun q hq => (hv q hq).ne
      have h0 : ReducedSpace.of ℂ (wordDiagram F.up F.comp F.rank l.get) = 0 :=
        ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ (hl hv)
      exact h1.trans ((congrArg _ h0).trans (smul_zero _))
    · rw [if_neg hv, map_zero]
  have hT : ∀ v : List (Fin F.c × Fin F.c), v ≠ [] →
      (∀ x, K (wordProd (chordLetter F.c) (v ++ x)) = 0) ∨
        (fun ε => aboveCoeff (F.pic ε).toPicture a v) ∈ negligible := by
    intro v hv
    by_cases hval : ∀ q ∈ v, q.1 < q.2
    · rcases htop v hv hval with h | h
      · exact Or.inl fun x => hkill _ fun hvx =>
          h x fun q hq => hvx q (List.mem_append_right v hq)
      · exact Or.inr h
    · exact Or.inl fun x => hkill _ fun hvx =>
        absurd (fun q hq => hvx q (List.mem_append_left x hq)) hval
  have hB : ∀ y : List (Fin F.c × Fin F.c), y ≠ [] →
      (∀ x, K (wordProd (chordLetter F.c) (x ++ y)) = 0) ∨
        (fun ε => belowCoeff (F.pic ε).toPicture b y) ∈ negligible := by
    intro y hy
    by_cases hval : ∀ q ∈ y, q.1 < q.2
    · rcases hbot y hy hval with h | h
      · exact Or.inl fun x => hkill _ fun hxy =>
          h x fun q hq => hxy q (List.mem_append_left y hq)
      · exact Or.inr h
    · exact Or.inl fun x => hkill _ fun hxy =>
        absurd (fun q hq => hxy q (List.mem_append_right x hq)) hval
  have key := wMem_negligible_map_component_mul_mul (chordLetter F.c) K
    (T := fun ε => aboveCoeff (F.pic ε).toPicture a)
    (B := fun ε => belowCoeff (F.pic ε).toPicture b)
    (s := fun ε => betweenCoeff (F.pic ε).toPicture a b)
    (fun ε => Picture.listIntegral_nil _) (fun ε => Picture.listIntegral_nil _) hT hB hmid m
  have key' := key.const_smul (((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m)
  intro ℓ
  refine mem_negligible_congr (key' ℓ) ?_
  filter_upwards [hint] with ε hε
  have h1 := term_eq_kappa_mul (F.pic ε) ho hnd hba hε m
  show ℓ ((F.pic ε).term m - _) = ℓ (_ • (_ - _))
  rw [h1, smul_sub]
  rfl

/-- The limit of the terms of a family of link pictures with negligible caps and cups is the
limit of the images under the closing map of the holonomies between the two levels. -/
theorem tendsto_term_of_tendsto_kappa_holBetween (ho : ∀ e i, e ∈ F.order i ↔ F.comp e = i)
    (hnd : ∀ i, (F.order i).Nodup) {a b : ℝ} (hba : b ≤ a)
    (hint : ∀ᶠ ε in 𝓝[>] 0, ∀ (m : ℕ) (w : Fin m → Fin F.c × Fin F.c),
      (∀ j, (w j).1 < (w j).2) → ¬ (wordDiagram F.up F.comp F.rank w).HasIsolatedChord →
        IntegrableOn ((F.pic ε).wordIntegrand w) {τ : Fin m → ℝ | StrictAnti τ} volume)
    (htop : ∀ v : List (Fin F.c × Fin F.c), v ≠ [] → (∀ q ∈ v, q.1 < q.2) →
      (∀ x : List (Fin F.c × Fin F.c), (∀ q ∈ x, q.1 < q.2) →
        (wordDiagram F.up F.comp F.rank (v ++ x).get).HasIsolatedChord) ∨
      (fun ε => aboveCoeff (F.pic ε).toPicture a v) ∈ negligible)
    (hbot : ∀ y : List (Fin F.c × Fin F.c), y ≠ [] → (∀ q ∈ y, q.1 < q.2) →
      (∀ x : List (Fin F.c × Fin F.c), (∀ q ∈ x, q.1 < q.2) →
        (wordDiagram F.up F.comp F.rank (x ++ y).get).HasIsolatedChord) ∨
      (fun ε => belowCoeff (F.pic ε).toPicture b y) ∈ negligible)
    (hmid : IsTempered _ fun ε => F.toPictureFamily.holBetween ε a b) (m : ℕ)
    (ℓ : ReducedSpace ℂ k →ₗ[ℂ] ℂ) {L : ℂ}
    (hlim : Tendsto (fun ε => ℓ (((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m •
      LinkInvariance.kappa ℂ (F.pic ε)
        (GradedCompletion.component (StrandChord.ChordAlgebra.degreePart ℂ (Fin F.c)) m
            (F.toPictureFamily.holBetween ε a b))))
      (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun ε => ℓ ((F.pic ε).term m)) (𝓝[>] 0) (𝓝 L) := by
  have h := tendsto_zero_of_mem_negligible
    (wMem_negligible_term_sub F ho hnd hba hint htop hbot hmid m ℓ)
  have h2 := h.add hlim
  rw [zero_add] at h2
  refine h2.congr fun ε => ?_
  rw [map_sub, sub_add_cancel]

/-- **The limit of the terms of a family of pictures of Morse links with narrow caps and
cups.**  Let `F` be a family of link pictures that are pictures of Morse links for all small
`ε > 0`, and `b ≤ a` two levels such that, as `ε` tends to `0⁺`,

* a nonempty word that begins a word without isolated chord has a negligible iterated integral
  over the heights above `a`;
* a nonempty word that ends a word without isolated chord has a negligible iterated integral
  over the heights below `b`;
* the holonomy of the part between the levels `b` and `a` is tempered.

Then every linear functional of the term of degree `m` has the same limit as its value at the
image under the closing map of the part of degree `m` of the holonomy between the two levels,
divided by `(2πi) ^ m`. -/
theorem tendsto_term_of_isMorseLike {a b : ℝ} (hba : b ≤ a)
    (hM : ∀ᶠ ε in 𝓝[>] 0, (F.pic ε).IsMorseLike)
    (htop : ∀ v x : List (Fin F.c × Fin F.c), v ≠ [] → (∀ q ∈ v ++ x, q.1 < q.2) →
      ¬ (wordDiagram F.up F.comp F.rank (v ++ x).get).HasIsolatedChord →
      (fun ε => aboveCoeff (F.pic ε).toPicture a v) ∈ negligible)
    (hbot : ∀ x y : List (Fin F.c × Fin F.c), y ≠ [] → (∀ q ∈ x ++ y, q.1 < q.2) →
      ¬ (wordDiagram F.up F.comp F.rank (x ++ y).get).HasIsolatedChord →
      (fun ε => belowCoeff (F.pic ε).toPicture b y) ∈ negligible)
    (hmid : IsTempered _ fun ε => F.toPictureFamily.holBetween ε a b) (m : ℕ)
    (ℓ : ReducedSpace ℂ k →ₗ[ℂ] ℂ) {L : ℂ}
    (hlim : Tendsto (fun ε => ℓ (((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m •
      LinkInvariance.kappa ℂ (F.pic ε)
        (GradedCompletion.component (StrandChord.ChordAlgebra.degreePart ℂ (Fin F.c)) m
            (F.toPictureFamily.holBetween ε a b))))
      (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun ε => ℓ ((F.pic ε).term m)) (𝓝[>] 0) (𝓝 L) := by
  classical
  obtain ⟨ε₀, h0⟩ := hM.exists
  refine tendsto_term_of_tendsto_kappa_holBetween F h0.mem_order h0.nodup_order hba
    (hM.mono fun ε h m w hw hD => h.integrableOn_wordIntegrand w hw hD) ?_ ?_ hmid m ℓ hlim
  · -- words above the upper level
    intro v hv hval
    by_cases h : ∀ x : List (Fin F.c × Fin F.c), (∀ q ∈ x, q.1 < q.2) →
        (wordDiagram F.up F.comp F.rank (v ++ x).get).HasIsolatedChord
    · exact Or.inl h
    · push Not at h
      obtain ⟨x, hx, hD⟩ := h
      exact Or.inr (htop v x hv
        (fun q hq => (List.mem_append.1 hq).elim (hval q) (hx q)) hD)
  · -- words below the lower level
    intro y hy hval
    by_cases h : ∀ x : List (Fin F.c × Fin F.c), (∀ q ∈ x, q.1 < q.2) →
        (wordDiagram F.up F.comp F.rank (x ++ y).get).HasIsolatedChord
    · exact Or.inl h
    · push Not at h
      obtain ⟨x, hx, hD⟩ := h
      exact Or.inr (hbot x y hy
        (fun q hq => (List.mem_append.1 hq).elim (hx q) (hval q)) hD)

end Family

end Plat

end Kontsevich

end
