/-
The words of discs in a setting of compactness.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Realised
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.WordLetters
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.DiscWord
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Link
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.StarWord
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.WordClass

/-!
# Words of discs in a setting of compactness

The discs of a setting with framed chords are framed discs, so they have classes.  Their word does
not depend on the choices, nor does the exponent of the class of the fibre sphere where it is
counted.  Discs near a building of two levels have its word.

## Main definition

* `KnotContact.wordValue κ Y`: classes as words with the value of `κ`.

## Main results

* `KnotContact.LinkCoordinates.HasClasses.word_eq_of_tendstoStar`
* `KnotContact.Compactness.IsFramedSetting.isFramedDisc`
* `KnotContact.Compactness.IsFramedSetting.eq_of_hasClasses`
* `KnotContact.Compactness.IsFramedSetting.word_eq`
-/

open Set Filter Topology Metric
open Multiplicative (ofAdd)

noncomputable section

namespace KnotContact

open Compactness (TendstoStar)

/-- The exponents of `λ` and `μ` as a word, with the value of `κ` at the exponent of `U`. -/
def wordValue (κ : ℤ →+ ℤ) (Y : Type) :
    Multiplicative (Fin 3 → ℤ) →* ChordWord Y × Multiplicative ℤ :=
  ((MonoidHom.id _).prodMap κ.toMultiplicative).comp (wordClass Y)

/-- Words with integers put between classes. -/
theorem arcWord_wordValue (κ : ℤ →+ ℤ) {Y : Type} {k : ℕ} (A : Fin (k + 1) → Fin 3 → ℤ)
    (v : Fin k → ChordWord Y) (x : Fin k → ℤ) :
    arcWord (wordValue κ Y) A (fun i => (v i, ofAdd (x i))) =
      (substWord (fun j => ofAdd (A j 0, A j 1)) v, ofAdd (κ (∑ j, A j 2) + ∑ i, x i)) := by
  refine Prod.ext ?_ ?_
  · rw [arcWord, substWord, Prod.fst_mul, ← MonoidHom.coe_fst, map_list_prod, List.map_ofFn]
    rfl
  · rw [arcWord, Prod.snd_mul, ← MonoidHom.coe_snd, map_list_prod, List.map_ofFn, List.prod_ofFn]
    refine Multiplicative.toAdd.injective ?_
    rw [toAdd_mul, toAdd_prod, Fin.sum_univ_succ]
    simp [wordValue, wordClass, Finset.sum_add_distrib]
    ring

/-- The class of the fibre sphere has no letters. -/
theorem wordValue_fibre (κ : ℤ →+ ℤ) (Y : Type) (n : ℤ) :
    wordValue κ Y (ofAdd ![0, 0, n]) = (1, ofAdd (κ n)) :=
  Prod.ext (map_one Monoid.Coprod.inl) rfl

/-- The class of the fibre sphere commutes with all words. -/
theorem commute_wordValue (κ : ℤ →+ ℤ) {Y : Type} (n : ℤ)
    (w : ChordWord Y × Multiplicative ℤ) : Commute (wordValue κ Y (ofAdd ![0, 0, n])) w := by
  rw [wordValue_fibre]
  exact Prod.ext ((one_mul _).trans (mul_one _).symm) (mul_comm _ _)

namespace LinkCoordinates

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p}

/-- **Discs near a building of two levels have its word**, and its exponent of `U` where this is
asked for. -/
theorem HasClasses.word_eq_of_tendstoStar {κ : ℤ →+ ℤ} {k l : ℕ} {a : ℕ → Fin k → ℝ}
    {u : ℕ → ℂ → Phase} {c : S.FramedChord} {e : Fin k → S.FramedChord}
    {B : ℕ → Fin (k + 1) → Fin 3 → ℤ} (hB : ∀ n, S.HasClasses (u n) (a n) e c (B n))
    (ha : ∀ n, StrictMono (a n)) (hu : ∀ n, S.IsFramedDisc (u n) (a n) e c)
    (hκ : κ = 0 ∨ ∀ n, ∀ t : ℝ, (∀ j, t ≠ a n j) → (u n t).1 ≠ p) {f : Fin k → Fin l}
    {D : Set (Fin l)} {b : Fin l → ℝ} {w : ℂ → Phase} {b' : Fin k → ℝ} {w' : Fin l → ℂ → Phase}
    {q t s r : ℕ → Fin l → ℝ} (h : TendstoStar f D a u b w b' w' q t s r)
    {e' : Fin l → S.FramedChord} {A : Fin (l + 1) → Fin 3 → ℤ} (hA : S.HasClasses w b e' c A)
    (hb : StrictMono b) (hw : S.IsFramedDisc w b e' c) {m : Fin l → ℕ}
    (σ : ∀ i, Fin (m i) ≃o {j // f j = i}) {A' : ∀ i, Fin (m i + 1) → Fin 3 → ℤ}
    (hA' : ∀ i ∈ D,
      S.HasClasses (w' i) (fun j => b' (σ i j)) (fun j => e (σ i j)) (e' i) (A' i))
    (hb' : ∀ i ∈ D, Function.Injective fun j : {j // f j = i} => b' j)
    (hw' : ∀ i ∈ D, S.IsFramedDisc (w' i) (fun j : {j // f j = i} => b' j) (fun j => e j) (e' i))
    (he : ∀ j, f j ∉ D → e j = e' (f j)) :
    ∀ᶠ n in atTop, ∀ {Y : Type} (y : Fin k → Y) (v : Fin l → ChordWord Y) (x : Fin l → ℤ),
      (∀ i ∈ D, x i = κ (∑ j, A' i j 2) ∧
        v i = alternatingWord (fun j => ofAdd (A' i j 0, A' i j 1)) (fun j => y (σ i j))) →
      (∀ j, f j ∉ D → x (f j) = 0 ∧ v (f j) = chordLetter (y j)) →
        alternatingWord (fun j => ofAdd (B n j 0, B n j 1)) y =
            substWord (fun j => ofAdd (A j 0, A j 1)) v ∧
          κ (∑ j, B n j 2) = κ (∑ j, A j 2) + ∑ i, x i := by
  have h₀ (i) (hi : i ∈ D) : StrictMono fun j => b' (σ i j) := by
    have h₁ := h.lower i hi
    refine Monotone.strictMono_of_injective (fun j j' hj => ?_) ((hb' i hi).comp (σ i).injective)
    exact le_of_tendsto_of_tendsto' (h₁.tendsto_point (σ i j)) (h₁.tendsto_point (σ i j'))
      fun n => div_le_div_of_nonneg_right (sub_le_sub_right ((ha n).monotone ((σ i).monotone hj)) _)
        (h.pos n i hi).1.le
  filter_upwards [hA.carries_of_tendstoStar hb hw (fun i => (σ i).toEquiv) h₀
    (fun i hi => (hw' i hi).reindex (σ i).toEquiv) hA' he hu h] with n hn Y y v x h₁ h₂
  have h₃ := (hB n).arcWord_eq (ha n) (hu n) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl)
    (commute_wordValue κ) (hκ.imp (fun h₀ => h₀ ▸ wordValue_fibre _ _) fun hκ => hκ n)
      (hn (wordValue κ Y) (fun j => (chordLetter (y j), ofAdd 0)) (fun i => (v i, ofAdd (x i)))
        (fun i hi => ?_) fun j hj => ?_).frequently
  · rw [arcWord_wordValue, arcWord_wordValue] at h₃
    obtain ⟨h₄, h₅⟩ := Prod.mk.inj h₃
    exact ⟨h₄, by simpa using ofAdd.injective h₅⟩
  · obtain ⟨h₃, h₄⟩ := h₁ i hi
    rw [arcWord_wordValue, h₃, h₄]
    simp [substWord_chordLetter]
  · obtain ⟨h₃, h₄⟩ := h₂ j hj
    rw [h₃, h₄]

end LinkCoordinates

namespace Compactness.IsFramedSetting

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {𝒯 : Set Target}
  {T : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {κ : ℤ →+ ℤ}

/-- A map that tends to a translate of a cylinder tends to its framed chord. -/
theorem tendsto_curve (h : IsFramedSetting 𝒯 L R V F) {i : ι} {w : ℂ → Phase} {x s : ℝ}
    (hs : 0 < s) {l : Filter ℂ} (hl : ∀ᶠ z : ℂ in l, z - x ∈ upperHalf ∧ z - x ≠ 0)
    (hw : Tendsto (fun z => relDist (w z) (scaleFibre s (V.map i (z - x)))) l (𝓝 0)) :
    Tendsto (fun z => dist (unitCovector (w z)) ((F i).curve (z - x).arg)) l (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun z => dist_nonneg) ?_
    (by simpa using hw.const_mul 2)
  filter_upwards [hl] with z hz
  obtain ⟨h₁, h₂⟩ := h.curve_eq i _ hz.1 hz.2
  rw [← h₂, ← unitCovector_scaleFibre hs (V.map i _)]
  exact dist_unitCovector_le_relDist (smul_ne_zero hs.ne' h₁)

/-- The discs of a setting are framed discs. -/
theorem isFramedDisc (h : IsFramedSetting 𝒯 L R V F) {α : Type*} {b : α → ℝ} {c : ι} {e : α → ι}
    {w : ℂ → Phase} (hw : IsEndDisc T L R V b c e w) :
    S.IsFramedDisc w b (fun i => F (e i)) (F c) := by
  obtain ⟨-, Z, e', hZ, he, hw⟩ := hw
  have hm {z : ℂ} (hz : ∀ i, z ≠ b i) : ∀ a ∈ Z, z ≠ (a : ℂ) := fun a ha => by
    obtain ⟨i, rfl⟩ : a ∈ range b := hZ ▸ ha
    exact hz i
  refine ⟨hw.contDiffOn.continuousOn.mono fun z hz => ⟨hm hz.2, hz.1⟩,
    fun z hz hx => hw.mapsTo ⟨hm hx, hz⟩, fun t ht => h.subset (hw.boundary
      ⟨hm fun i => Complex.ofReal_injective.ne (ht i), by simp [upperHalf]⟩), ?_, fun i => ?_⟩
  · obtain ⟨s, hs, h₁⟩ := hw.top
    have h₂ := h.tendsto_curve (i := c) (w := w) (x := 0) hs (l := cocompact ℂ ⊓ 𝓟 upperHalf) ?_
      (by simpa [cobounded_eq_cocompact] using h₁)
    · simpa using h₂
    · filter_upwards [mem_inf_of_left (isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact,
        mem_inf_of_right (mem_principal_self _)] with z h₂ h₃
      simpa using ⟨h₃, h₂⟩
  · obtain ⟨s, hs, h₁⟩ := hw.ends (b i) (by
      have : b i ∈ (Z : Set ℝ) := hZ ▸ mem_range_self i
      exact this)
    rw [he] at h₁
    refine h.tendsto_curve hs ?_ h₁
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact ⟨by simpa [upperHalf] using hz.1, sub_ne_zero.2 hz.2⟩

/-- A disc has one word, and one exponent of `U` where this is asked for. -/
theorem eq_of_hasClasses (h : IsFramedSetting 𝒯 L R V F) {k : ℕ} {b : Fin k → ℝ} {c : ι}
    {e : Fin k → ι} {w : ℂ → Phase} (hw : IsEndDisc T L R V b c e w) (hb : StrictMono b)
    (hκ : κ = 0 ∨ ∀ t : ℝ, (∀ j, t ≠ b j) → (w t).1 ≠ p) {A B : Fin (k + 1) → Fin 3 → ℤ}
    (hA : S.HasClasses w b (fun i => F (e i)) (F c) A)
    (hB : S.HasClasses w b (fun i => F (e i)) (F c) B) :
    (∀ j, A j 0 = B j 0 ∧ A j 1 = B j 1) ∧ κ (∑ j, A j 2) = κ (∑ j, B j 2) := by
  have hw' := h.isFramedDisc hw
  have h₁ := hB.arcWord_eq hb hw' (Equiv.refl _) (fun _ => rfl) (fun _ => rfl)
    (commute_wordValue κ) (hκ.imp_left fun h₀ => h₀ ▸ wordValue_fibre _ _)
    (hA.eventually_carries hb hw' _ fun i => (chordLetter i, ofAdd 0)).frequently
  rw [arcWord_wordValue, arcWord_wordValue] at h₁
  obtain ⟨h₂, h₃⟩ := Prod.mk.inj h₁
  have h₄ := alternatingWord_injective (β := fun j => ofAdd (B j 0, B j 1)) (b := id)
    (β' := fun j => ofAdd (A j 0, A j 1)) (b' := id) h₂
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq, funext_iff,
    ofAdd.injective.eq_iff] at h₄
  refine ⟨fun j => ⟨(h₄.1 j).1.symm, (h₄.1 j).2.symm⟩, ?_⟩
  simpa using (ofAdd.injective h₃).symm

/-- **The word of a limit of two levels** is that of the discs of the sequence. -/
theorem word_eq (h : IsFramedSetting 𝒯 L R V F) {k : ℕ} {T : ℕ → Target} {a : ℕ → Fin k → ℝ}
    {u : ℕ → ℂ → Phase} {c : ι} {e : Fin k → ι} (s : StarLimit 𝒯 L R V T a u c e)
    (ha : ∀ n, StrictMono (a n)) (hu : ∀ n, IsEndDisc (T n) L R V (a n) c e (u n))
    (hκ : κ = 0 ∨ ∀ n, ∀ t : ℝ, (∀ j, t ≠ a n j) → (u n t).1 ≠ p)
    {B : ℕ → Fin (k + 1) → Fin 3 → ℤ}
    (hB : ∀ n, S.HasClasses (u n) (a n) (fun j => F (e j)) (F c) (B n))
    {A : Fin (s.arity + 1) → Fin 3 → ℤ}
    (hA : S.HasClasses s.map s.point (fun i => F (s.chord i)) (F c) A) {m : Fin s.arity → ℕ}
    (σ : ∀ i, Fin (m i) ≃o {j // s.source j = i}) {A' : ∀ i, Fin (m i + 1) → Fin 3 → ℤ}
    (hA' : ∀ i ∈ s.broken, S.HasClasses (s.lower i) (fun l => s.lowerPoint (σ i l))
      (fun l => F (e (σ i l))) (F (s.chord i)) (A' i)) :
    ∀ᶠ n in atTop, ∀ {Y : Type} (y : Fin k → Y) (v : Fin s.arity → ChordWord Y)
      (x : Fin s.arity → ℤ),
      (∀ i ∈ s.broken, x i = κ (∑ j, A' i j 2) ∧
        v i = alternatingWord (fun j => ofAdd (A' i j 0, A' i j 1)) (fun l => y (σ i l))) →
      (∀ j, s.source j ∉ s.broken → x (s.source j) = 0 ∧ v (s.source j) = chordLetter (y j)) →
        alternatingWord (fun j => ofAdd (B (s.index n) j 0, B (s.index n) j 1)) y =
            substWord (fun j => ofAdd (A j 0, A j 1)) v ∧
          κ (∑ j, B (s.index n) j 2) = κ (∑ j, A j 2) + ∑ i, x i := by
  have hs := s.pos
  refine LinkCoordinates.HasClasses.word_eq_of_tendstoStar
    (fun n => (LinkCoordinates.hasClasses_affine (s := s.shift n) (hs n).1 (hs n).2).2
      (hB (s.index n)))
    (fun n i j hij => div_lt_div_of_pos_right (sub_lt_sub_right (ha _ hij) _) (hs n).1)
    (fun n => (LinkCoordinates.isFramedDisc_affine (s := s.shift n) (hs n).1 (hs n).2).2
      (h.isFramedDisc (hu (s.index n))))
    (hκ.imp_right fun hκ n t ht => ?_) s.tendstoStar hA s.strictMono_point
    (h.isFramedDisc s.isEndDisc) σ hA' (fun i hi => (s.isEndDisc_lower i hi).2.1)
    (fun i hi => h.isFramedDisc (s.isEndDisc_lower i hi).2)
    fun j hj => congrArg F (s.chord_source j hj).symm
  have h₃ := hκ (s.index n) (s.shift n + s.unit n * t) fun j hj => ht j (by
    rw [← hj]
    field_simp [(hs n).1.ne']
    ring)
  simpa [scaleFibre] using h₃

end Compactness.IsFramedSetting

end KnotContact
