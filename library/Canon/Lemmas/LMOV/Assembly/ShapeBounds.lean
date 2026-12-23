/-
The bounds at the roots of unity for the coloured invariants of a link.
-/
import Canon.Lemmas.LMOV.Assembly.LinkValues
import Canon.Lemmas.LMOV.Assembly.RootBound
import Canon.Lemmas.LMOV.Assembly.RootInstance
import Canon.Lemmas.LMOV.Assembly.RootQuotient

/-!
# The root bounds of coloured values

The values of a labelled word at the idempotents of the colours, each class one cycle of
self-writhe zero, obey the bounds at all roots of unity: the parts become parallel copies, whose
cumulants obey the bounds of decorated bundles in the local rings.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Assembly.exists_partsCumulant_eq_pow_mul`,
  `LMOV.Assembly.exists_partsCumulant_sub_eq_pow_mul`,
  `LMOV.Assembly.exists_sq_mul_partsCumulant_eq`: the bounds on parts in a root setting.
* `LMOV.Assembly.hasRootBounds_of_isShapeValue`: the bounds for values at idempotents.
* `LMOV.Assembly.hasRootBounds_of_isColouredHomfly`: for the coloured invariants of a link.
-/

noncomputable section

namespace LMOV.Assembly

open Finset Homfly Cumulant Congruence LMOV.Configuration SymmetricFunction HeckeAlgebraB
  HeckeAlgebraB.ContentRep YoungDiagram
open scoped Manifold

/-- A homomorphism on a cumulant of power sums. -/
theorem map_cumulant_powerSum (σ : AQField →+* AQField) (B : Bundled) (M : ℕ) {u u₁ : AQFieldˣ}
    (hu : Units.map (σ : AQField →* AQField) u = u₁) (ht : Admissible (u ^ 2))
    (ht₁ : Admissible (u₁ ^ 2)) (cK pK : AQField) :
    σ (cumulant (B.value u cK pK M fun c => cycleDeco ht (B.size c)) B.classes) =
      cumulant (B.value u₁ (σ cK) (σ pK) M fun c => cycleDeco ht₁ (B.size c)) B.classes := by
  subst hu
  rw [map_cumulant]
  refine cumulant_congr fun S _ _ => ?_
  rw [Bundled.map_value]
  exact Bundled.value_congr _ _ _ fun c _ _ => mapHk_cycleDeco _ ht ht₁ (B.size c)

/-- Equal parameters give the same condition on a family. -/
theorem IsShapeValue.congr {k : ℕ} {B : Bundled} {u u' : AQFieldˣ} {ht : Admissible (u ^ 2)}
    {cK pK cK' pK' : AQField} {W : (Fin k → YoungDiagram) → AQField}
    (h : IsShapeValue B ht cK pK W) (hu : u' = u) (hc : cK' = cK) (hp : pK' = pK)
    (ht' : Admissible (u' ^ 2)) : IsShapeValue B ht' cK' pK' W := by
  subst hu hc hp
  exact h

/-- The circle of a standard setting in the field. -/
theorem map_circle_eq {R : Type*} [CommRing R] {K : Type*} [Field K] {P : Setting R}
    (hP : P.IsStandard) (f : R →+* K) (hz : f (skeinZ P.s) ≠ 0) :
    f P.circle = circleValue (Units.map (f : R →* K) P.v) (Units.map (f : R →* K) P.s) := by
  have h := congrArg f hP.circle_mul
  rw [map_mul] at h
  rw [circleValue, eq_comm, div_eq_iff]
  · simpa [skeinZ, map_sub, ← map_units_inv] using h.symm
  · simpa [skeinZ, map_sub, ← map_units_inv] using hz

/-- The parameter of a standard setting in the field. -/
theorem map_param_eq {R : Type*} [CommRing R] {K : Type*} [Field K] {P : Setting R}
    (hP : P.IsStandard) (f : R →+* K) :
    f P.param = heckeParam (Units.map (f : R →* K) P.v) (Units.map (f : R →* K) P.s) := by
  have h := congrArg f hP.param_mul
  rw [map_mul] at h
  have h0 : f (1 - (P.v : R) ^ 2) ≠ 0 := (hP.isUnit_one_sub.map f).ne_zero
  rw [heckeParam, eq_comm, div_eq_iff]
  · simpa [skeinZ, map_sub, map_mul, map_pow, ← map_units_inv] using h.symm
  · simpa [map_sub, map_pow] using h0

section Setting

variable {R : Type*} [CommRing R] [Algebra ℚ R] [DecidableEq YoungDiagram] {f : R →+* AQField}
  {P : Setting R} {ε : Rˣ}
  {ht : Admissible (Units.map (f : R →* AQField) P.s ^ 2)} (h : IsRootSetting f P ε ht)
  (hkb : HasKhatBounds f P) {k : ℕ} {B : Bundled} (hB : B.IsValid) (hcl : B.classes = range k)
  {W : (Fin k → YoungDiagram) → AQField} (hW : IsShapeValue B ht (f P.circle) (f P.param) W)
  {l : ℕ} (comp : ℕ → Fin k) {b : ℕ → ℕ} (hl : 0 < l) (hb : ∀ x < l, 0 < b x)
include h hkb hB hcl hW hl hb

omit h hkb [Algebra ℚ R] [DecidableEq YoungDiagram] in
/-- The cumulant of the parts through the copies, with their classes and sizes. -/
theorem partCopies_data :
    (partCopies comp B l b).IsValid ∧
      (∀ c ∈ (partCopies comp B l b).classes, 0 < (partCopies comp B l b).size c) ∧
      (partCopies comp B l b).classes.card = l ∧ (partCopies comp B l b).classes.Nonempty ∧
      (∀ o, ((partCopies comp B l b).classes.filter fun c =>
          o ∣ (partCopies comp B l b).size c).card = ((range l).filter fun c => o ∣ b c).card) ∧
      cumulant (labelledMoment W (partOf comp b)) (range l) =
        cumulant ((partCopies comp B l b).value (Units.map (f : R →* AQField) P.s) (f P.circle)
            (f P.param) ((partCopies comp B l b).strands (partCopies comp B l b).classes)
            fun d => cycleDeco ht ((partCopies comp B l b).size d))
          (partCopies comp B l b).classes := by
  classical
  have hcls := classes_partCopies comp (l := l) hcl b
  have hinj : Set.InjOn (copyClass comp) (range l : Finset ℕ) := (copyClass_injective comp).injOn
  have hcard : (partCopies comp B l b).classes.card = l := by
    rw [hcls, card_image_of_injOn hinj, card_range]
  refine ⟨hB.copies, fun c hc => ?_, hcard, card_pos.1 (hl.trans_eq hcard.symm), fun o => ?_,
    (cumulant_partCopies comp hB hcl hW hb hl le_rfl _
      fun d _ ν hν => blockTrace_cycleDeco ht _ hν).symm⟩
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 (hcls ▸ hc)
    rw [size_partCopies comp B b (mem_range.1 hx)]
    exact hb x (mem_range.1 hx)
  · rw [hcls, filter_image, card_image_of_injective _ (copyClass_injective comp)]
    exact congrArg Finset.card
      (filter_congr fun x hx => by rw [size_partCopies comp B b (mem_range.1 hx)])

/-- **Some part is not a multiple of `n`.** -/
theorem exists_partsCumulant_eq_pow_mul (hnd : ∃ c ∈ range l, ¬P.n ∣ b c) :
    ∃ y : R, cumulant (labelledMoment W (partOf comp b)) (range l) =
      f (skeinE P.s P.n ^ ((range l).filter fun c => P.n ∣ b c).card * y) := by
  classical
  obtain ⟨hv, hpos, -, -, hfilter, hκ⟩ := partCopies_data hB hcl hW comp hl hb
  obtain ⟨c₀, hc₀, hc₀'⟩ := hnd
  obtain ⟨y, hy⟩ := exists_cumulant_eq_pow_mul h hkb hv hpos
    ⟨copyClass comp c₀, classes_partCopies comp hcl b ▸ mem_image_of_mem _ hc₀,
      by rwa [size_partCopies comp B b (mem_range.1 hc₀)]⟩ le_rfl
    (fun d => cycleDeco ht ((partCopies comp B l b).size d))
    fun c _ ν hν => blockTrace_cycleDeco ht _ hν
  exact ⟨y, by rw [hκ, hy, hfilter]⟩

/-- **All parts are multiples of `n`:** the congruence with the parts divided by `n` at the
powers, given by a homomorphism `σ`. -/
theorem exists_partsCumulant_sub_eq_pow_mul
    (hodd : ∀ c < k, Odd ((range B.k).filter fun p => B.lab p = c).card)
    (hd : ∀ c ∈ range l, P.n ∣ b c) (σ : AQField →+* AQField)
    (hσ : Units.map (σ : AQField →* AQField) (Units.map (f : R →* AQField) P.s) =
      (P.levelOne f).s)
    (hσc : σ (f P.circle) = (P.levelOne f).circle)
    (hσp : σ (f P.param) = (P.levelOne f).param) :
    ∃ y : R, cumulant (labelledMoment W (partOf comp b)) (range l) -
        (P.n : AQField) ^ (l - 1) *
          σ (cumulant (labelledMoment W (partOf comp fun c => b c / P.n)) (range l)) =
      f (skeinE P.s P.n ^ l * y) := by
  classical
  obtain ⟨hv, hpos, hcard, hne, -, hκ⟩ := partCopies_data hB hcl hW comp hl hb
  have hcls := classes_partCopies comp (l := l) hcl b
  have hd' : ∀ c ∈ (partCopies comp B l b).classes, P.n ∣ (partCopies comp B l b).size c :=
    fun c hc => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 (hcls ▸ hc)
      rw [size_partCopies comp B b (mem_range.1 hx)]
      exact hd x hx
  have ht₁ := admissible_levelOne h
  obtain ⟨y, hy⟩ := exists_cumulant_sub_eq_pow_mul h hkb hv hpos hd'
    (fun c hc => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 (hcls ▸ hc)
      have hi : Nat.count (fun i => (comp i : ℕ) = comp x) x < copyCount comp l (comp x) :=
        Nat.count_strict_mono rfl (mem_range.1 hx)
      rw [copyClass, partCopies, Bundled.card_positions_copies hi]
      exact hodd _ (comp x).2)
    hne le_rfl (fun d => cycleDeco ht ((partCopies comp B l b).size d))
    (fun c _ ν hν => blockTrace_cycleDeco ht _ hν) ht₁
    (fun d => cycleDeco ht₁ (((partCopies comp B l b).divideSize P.n).size d))
    fun c _ ν hν => blockTrace_cycleDeco ht₁ _ hν
  refine ⟨y, ?_⟩
  rw [hcard] at hy
  rw [hκ, ← hy]
  congr 2
  have hb' : ∀ x < l, 0 < b x / P.n := fun x hx =>
    Nat.div_pos (Nat.le_of_dvd (hb x hx) (hd x (mem_range.2 hx))) h.n_pos
  have hle : (partCopies comp B l fun c => b c / P.n).strands
      (partCopies comp B l fun c => b c / P.n).classes ≤
        (partCopies comp B l b).strands (partCopies comp B l b).classes :=
    (partCopies comp B l b).strands_divideSize_le P.n (partCopies comp B l b).classes
  rw [← cumulant_partCopies comp hB hcl hW hb' hl hle
    (fun d => cycleDeco ht ((partCopies comp B l fun c => b c / P.n).size d))
    fun d _ ν hν => blockTrace_cycleDeco ht _ hν,
    map_cumulant_powerSum σ _ _ hσ ht ht₁, hσc, hσp]
  rfl

/-- **The bound of order two.** -/
theorem exists_sq_mul_partsCumulant_eq (hd : ∀ c ∈ range l, P.n ∣ b c) :
    ∃ y : R, f (skeinE P.s P.n) ^ 2 * cumulant (labelledMoment W (partOf comp b)) (range l) =
      f (skeinE P.s P.n ^ l * y) := by
  classical
  obtain ⟨hv, hpos, hcard, hne, -, hκ⟩ := partCopies_data hB hcl hW comp hl hb
  obtain ⟨y, hy⟩ := exists_sq_mul_cumulant_eq h hkb hv hpos
    (fun c hc => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 (classes_partCopies comp hcl b ▸ hc)
      rw [size_partCopies comp B b (mem_range.1 hx)]
      exact hd x hx)
    hne le_rfl (fun d => cycleDeco ht ((partCopies comp B l b).size d))
    fun c _ ν hν => blockTrace_cycleDeco ht _ hν
  rw [hcard] at hy
  exact ⟨y, by rw [hκ, hy]⟩

end Setting

/-- The operation `q ↦ q ^ o` on a circle gives that of single strands at the powers. -/
theorem adams_circleValue_eq {o : ℕ} (ho : o ≠ 0) :
    AQField.adams o (circleValue AQField.a⁻¹ AQField.q) =
      (Setting.singleStrand (AQField.q ^ o) (AQField.a⁻¹ ^ o)).circle := by
  simp [circleValue, Setting.singleStrand, skeinZ, AQField.q, AQField.a, map_div₀,
    QuiverSeries.adams_var ho]

/-- The operation `q ↦ q ^ o` on the parameter gives that of single strands at the powers. -/
theorem adams_heckeParam_eq {o : ℕ} (ho : o ≠ 0) :
    AQField.adams o (heckeParam AQField.a⁻¹ AQField.q) =
      (Setting.singleStrand (AQField.q ^ o) (AQField.a⁻¹ ^ o)).param := by
  simp [heckeParam, Setting.singleStrand, skeinZ, AQField.q, AQField.a, map_div₀,
    QuiverSeries.adams_var ho]

/-- At the powers the factors are those of the operation. -/
theorem adams_prod_powerDiff {o l : ℕ} (ho : o ≠ 0) {b : ℕ → ℕ}
    (hd : ∀ c ∈ range l, o ∣ b c) :
    AQField.adams o (∏ c ∈ range l, ((((AQField.q ^ (b c / o))⁻¹ : AQFieldˣ) : AQField) -
        (AQField.q : AQField) ^ (b c / o))) =
      ∏ c ∈ range l, ((((AQField.q ^ b c)⁻¹ : AQFieldˣ) : AQField) -
        (AQField.q : AQField) ^ b c) := by
  rw [map_prod]
  refine prod_congr rfl fun c hc => ?_
  have e := Nat.mul_div_cancel' (hd c hc)
  simp [AQField.q, QuiverSeries.adams_var ho, ← pow_mul, e]

variable {k : ℕ}

/-- **The root bounds of the values at the idempotents of the shapes.** -/
theorem hasRootBounds_of_isShapeValue (hk : 0 < k) {B : Bundled} (hB : B.IsValid)
    (hcl : B.classes = range k)
    (hodd : ∀ c < k, Odd ((range B.k).filter fun p => B.lab p = c).card)
    {ht : Admissible (AQField.q ^ 2)} {W : (Fin k → YoungDiagram) → AQField}
    (hW : IsShapeValue B ht (circleValue AQField.a⁻¹ AQField.q)
      (heckeParam AQField.a⁻¹ AQField.q) W) :
    HasRootBounds W := by
  classical
  have hW0 : W (fun _ => ⊥) = 1 := by
    let comp : ℕ → Fin k := fun _ => ⟨0, hk⟩
    have h := value_partCopies comp hB hcl hW (l := 0) (b := fun _ => 1) (fun x hx => by omega)
      (N := (partCopies comp B 0 fun _ => 1).strands (partCopies comp B 0 fun _ => 1).classes)
      le_rfl (fun d => cycleDeco ht _) (fun d _ ν hν => blockTrace_cycleDeco ht _ hν)
      (T := ∅) (by simp)
    rw [image_empty, Bundled.value_empty, labelledMoment, exponentOf_empty] at h
    rw [← constantCoeff_partitionFunction W, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    simpa [symmetryFactor, MvPowerSeries.coeff_apply] using h.symm
  refine hasRootBounds_of_labelled hk hW0 fun l hl comp b hb N _ => ?_
  intro φ κ o
  have ho : 0 < o :=
    Nat.div_pos (Nat.gcd_le_left _ (NeZero.pos N)) (Nat.gcd_pos_of_pos_left _ (NeZero.pos N))
  suffices main : ¬N ∣ 2 →
      (¬(∀ c ∈ range l, o ∣ b c) → κ b / φ b ∈ rootRing N) ∧
      ((∀ c ∈ range l, o ∣ b c) →
        κ b / φ b - (o : AQField) ^ (l - 1) *
            AQField.adams o (κ (fun c => b c / o) / φ (fun c => b c / o)) ∈ rootRing N ∧
          AQField.adams o genusVariable ^ 2 * (κ b / φ b) ∈ rootRing N) from
    ⟨fun h => (main h).1, fun h hd => ((main h).2 hd).1, fun h hd => ((main h).2 hd).2⟩
  intro hN
  obtain ⟨P, ε, htP, hs, hv, hn, hset, hkb⟩ := exists_rootSetting N hN
  set f := (rootRing N).val.toRingHom
  have hfs : Units.map (f : rootRing N →* AQField) P.s = AQField.q := hs ▸ map_rootQ N
  have hfv : Units.map (f : rootRing N →* AQField) P.v = AQField.a⁻¹ := by
    rw [hv, map_inv]
    exact congrArg _ (map_rootA N)
  have hz : f (skeinZ P.s) ≠ 0 := by
    have := coe_skeinE_rootQ_ne_zero (N := N) one_pos
    rw [hs]
    simpa [f, skeinE, skeinZ] using this
  have hcirc : f P.circle = circleValue AQField.a⁻¹ AQField.q := by
    rw [map_circle_eq hset.standard f hz, hfs, hfv]
  have hpar : f P.param = heckeParam AQField.a⁻¹ AQField.q := by
    rw [map_param_eq hset.standard f, hfs, hfv]
  have hW' := hW.congr hfs hcirc hpar htP
  have hn' : P.n = o := hn
  have hlev : P.levelOne f = Setting.singleStrand (AQField.q ^ o) (AQField.a⁻¹ ^ o) := by
    rw [Setting.levelOne_eq_singleStrand, hfs, hfv, hn']
  have he : ∀ y : rootRing N, f (skeinE P.s P.n ^
      ((range l).filter fun c => o ∣ b c).card * y) / φ b ∈ rootRing N := fun y =>
    div_mem_rootRing_of_eq_pow_mul _ (fun c _ => hb c) ⟨y, by rw [hs, hn']; rfl⟩
  refine ⟨fun hnd => ?_, fun hd => ?_⟩
  · obtain ⟨y, hy⟩ := exists_partsCumulant_eq_pow_mul hset hkb hB hcl hW' comp hl (fun x _ => hb x)
      (by rw [hn']; push Not at hnd; exact hnd)
    rw [show κ b = _ from hy]
    simpa only [hn'] using he y
  · have hd' : ∀ c ∈ range l, P.n ∣ b c := hn'.symm ▸ hd
    have hall : ((range l).filter fun c => o ∣ b c).card = l := by
      rw [filter_true_of_mem hd, card_range]
    refine ⟨?_, ?_⟩
    · obtain ⟨y, hy⟩ := exists_partsCumulant_sub_eq_pow_mul hset hkb hB hcl hW' comp hl
        (fun x _ => hb x) hodd hd' (AQField.adams o)
        (by
          rw [hfs, hlev]
          exact Units.ext (by simpa [Setting.singleStrand, AQField.q] using
            QuiverSeries.adams_var ho.ne' 1))
        (by rw [hcirc, hlev]; exact adams_circleValue_eq ho.ne')
        (by rw [hpar, hlev]; exact adams_heckeParam_eq ho.ne')
      rw [map_div₀, show AQField.adams o (φ fun c => b c / o) = φ b from
        adams_prod_powerDiff ho.ne' hd, ← mul_div_assoc, ← sub_div]
      have := he y
      rw [hall] at this
      rwa [← hy, hn'] at this
    · obtain ⟨y, hy⟩ := exists_sq_mul_partsCumulant_eq hset hkb hB hcl hW' comp hl
        (fun x _ => hb x) hd'
      have hadams : f (skeinE P.s P.n) = AQField.adams o genusVariable := by
        rw [hs, hn']
        exact coe_skeinE_rootQ_eq_adams N ho
      rw [← hadams, ← mul_div_assoc, show f (skeinE P.s P.n) ^ 2 * κ b = _ from hy]
      have := he y
      rwa [hall] at this

/-- **The root bounds of the coloured invariants of a link.** -/
theorem hasRootBounds_of_isColouredHomfly (hk : 0 < k)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} {W : (Fin k → YoungDiagram) → AQField}
    (hW : IsColouredHomfly L W) : HasRootBounds W := by
  classical
  obtain ⟨B, hB, hcl, hwr, hshape⟩ := exists_word_isShapeValue hW
  refine hasRootBounds_of_isShapeValue hk hB hcl (fun c hc => ?_) hshape
  have hne : c ∈ B.classes := hcl ▸ mem_range.2 hc
  simp only [Bundled.classes, mem_image, mem_range] at hne
  exact Cable.odd_card_of_classWrithe_eq_zero hB.isWordOn hB.lab_perm
    (fun p hp q hq e e' => hB.sameCycle p hp q hq (e.trans e'.symm)) hne (hwr c hc)

end LMOV.Assembly
