/-
The entries of a piece in two contexts differ by one factor.
-/
import Canon.Lemmas.FloerLinks.Locality.Circles
import Canon.Lemmas.FloerLinks.Locality.Euler
import Canon.Lemmas.LinkPoly.FoamEvaluation.ColourSpecialise
import Canon.Lemmas.LinkPoly.FoamEvaluation.LevelFitting
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepMirror
import Canon.Lemmas.LinkPoly.FoamEvaluation.OpenPaths

/-!
# Locality of the entries

The Euler characteristics and the parities of the circles of two matched colourings differ by
numbers of the contexts alone, so their transfer weights do by one factor, and the numerators are
equal.  So the entries of all pieces in the two contexts differ by that factor.

## Main results

* `FloerLinks.Locality.exists_fits`: data fitted to a coloured web that can be filled.
* `FloerLinks.Locality.IsContext.exists_ratio_of_circleShift`: one factor, given the parities.
* `FloerLinks.Locality.IsPlainContext.exists_ratio`: **locality of the entries**.
-/

open GlFoam GlFoam.Triangulation GlFoam.FoamBetween FoamCat FloerLinks.OneLine

noncomputable section

namespace FloerLinks.Locality

set_option maxSynthPendingDepth 3

variable {N : ℕ} {Γ Γ' Δ Δ' : PlaneWeb} {U : Set (ℝ × ℝ)} {γ : Fin Γ.numEdges → Finset (Fin N)}
  {γ' : Fin Γ'.numEdges → Finset (Fin N)} {δ : Fin Δ.numEdges → Finset (Fin N)}
  {δ' : Fin Δ'.numEdges → Finset (Fin N)}

/-- **A coloured web that can be filled has fitted data.** -/
theorem exists_fits (hγ : IsFillable γ) : ∃ L : LevelData N, L.Fits γ := by
  classical
  obtain ⟨F, G, c, rfl⟩ := hγ
  set x := F.lowerColouring G c
  have ha : ∀ i j, x.IsOpenArcs i j := fun i j =>
    SlabFoam.isOpenArcs_lower (F := F.toSlab) (G := G.toSlab)
      (Colouring.isOpenArcs_of_isClosed c i j (FoamBetween.isClosed_stack F G))
  let A : Fin N → Fin N → Finset ((ℝ × ℝ) × ℝ) := fun i j =>
    Finset.univ.image fun s : x.PositiveSides i j => tail F.vertex s.1
  let B : Fin N → Fin N → Finset ((ℝ × ℝ) × ℝ) := fun i j =>
    Finset.univ.image fun s : x.PositiveSides i j => head F.vertex s.1
  have hcard : ∀ i j, (A i j \ B i j).card = (B i j \ A i j).card := fun i j =>
    Finset.card_sdiff_comm (by
      rw [Finset.card_image_of_injective _ (ha i j).end_injective,
        Finset.card_image_of_injective _ (ha i j).start_injective])
  have hA : ∀ i j (v : (ℝ × ℝ) × ℝ), v ∈ A i j \ B i j ↔ v.2 = 1 ∧ v.1 ∈ x.endsAt i j 1 := by
    intro i j v
    simp only [A, B, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    constructor
    · rintro ⟨⟨s, rfl⟩, hno⟩
      have hz := F.toSlab.height_mem s.1.1 s.1.2
      rcases eq_or_lt_of_le hz.1 with h0 | h0
      · exfalso
        have := (SlabFoam.startsAt_endsAt_of_empty_bottom F.toSlab x i j).2
        exact this.subset ⟨s, Prod.ext rfl h0.symm⟩
      rcases eq_or_lt_of_le hz.2 with h1 | h1
      · exact ⟨h1, s, Prod.ext rfl h1⟩
      · obtain ⟨y, hy⟩ := (ha i j).next s ⟨h0, h1⟩
        exact absurd hy (hno y)
    · rintro ⟨h1, s, hs⟩
      have hv : tail F.vertex s.1 = v := hs.trans (Prod.ext rfl h1.symm)
      refine ⟨⟨s, hv⟩, fun y hy => ?_⟩
      exact Set.disjoint_left.1 (SlabFoam.disjoint_startsAt_endsAt F.toSlab x i j (Or.inr rfl))
        ⟨y, hy.trans (Prod.ext rfl h1)⟩ ⟨s, hs⟩
  have hB : ∀ i j (v : (ℝ × ℝ) × ℝ), v ∈ B i j \ A i j ↔ v.2 = 1 ∧ v.1 ∈ x.startsAt i j 1 := by
    intro i j v
    simp only [A, B, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    constructor
    · rintro ⟨⟨s, rfl⟩, hno⟩
      have hz := F.toSlab.height_mem s.1.1 (s.1.2 + 1)
      rcases eq_or_lt_of_le hz.1 with h0 | h0
      · exfalso
        have := (SlabFoam.startsAt_endsAt_of_empty_bottom F.toSlab x i j).1
        exact this.subset ⟨s, Prod.ext rfl h0.symm⟩
      rcases eq_or_lt_of_le hz.2 with h1 | h1
      · exact ⟨h1, s, Prod.ext rfl h1⟩
      · obtain ⟨y, hy⟩ := (ha i j).prev s ⟨h0, h1⟩
        exact absurd hy (hno y)
    · rintro ⟨h1, s, hs⟩
      have hv : head F.vertex s.1 = v := hs.trans (Prod.ext rfl h1.symm)
      refine ⟨⟨s, hv⟩, fun y hy => ?_⟩
      exact Set.disjoint_left.1 (SlabFoam.disjoint_startsAt_endsAt F.toSlab x i j (Or.inr rfl))
        ⟨s, hs⟩ ⟨y, hy.trans (Prod.ext rfl h1)⟩
  let e := fun i j => Finset.equivOfCardEq (hcard i j)
  refine ⟨⟨fun i j => (A i j \ B i j).attach.image fun v => (v.1.1, (e i j v).1.1),
    fun i => Γ.circlesOf (Finset.univ.filter fun k => i ∈ (F.topPigments x) k),
    fun i j => Γ.circlesOf (Finset.univ.filter fun k =>
      ¬ (i ∈ (F.topPigments x) k ↔ j ∈ (F.topPigments x) k))⟩, fun i j _ => ?_,
    fun i => ⟨_, rfl⟩, fun i j _ => ⟨_, rfl⟩⟩
  obtain ⟨e₀, e₁⟩ := SlabFoam.endsAt_startsAt_top F.toSlab x (i := i) (j := j)
  show IsLevelReference _ (Γ.upCrossings (F.toSlab.topPigments x) i j)
    (Γ.downCrossings (F.toSlab.topPigments x) i j)
  rw [← e₀, ← e₁]
  have inA : ∀ v : {v // v ∈ A i j \ B i j}, v.1.2 = 1 := fun v => ((hA i j v.1).1 v.2).1
  have inB : ∀ v : {v // v ∈ B i j \ A i j}, v.1.2 = 1 := fun v => ((hB i j v.1).1 v.2).1
  refine ⟨?_, ?_, fun p => ⟨fun hp => ?_, ?_⟩, fun p => ⟨fun hp => ?_, ?_⟩⟩
  · simp only [Finset.coe_image, Set.InjOn, Set.mem_image]
    rintro _ ⟨v, -, rfl⟩ _ ⟨w, -, rfl⟩ h
    obtain rfl : v = w := Subtype.ext (Prod.ext h ((inA v).trans (inA w).symm))
    rfl
  · simp only [Finset.coe_image, Set.InjOn, Set.mem_image]
    rintro _ ⟨v, -, rfl⟩ _ ⟨w, -, rfl⟩ h
    obtain rfl : v = w := (e i j).injective (Subtype.ext (Prod.ext h ((inB _).trans (inB _).symm)))
    rfl
  · exact ⟨_, Finset.mem_image.2
      ⟨⟨(p, 1), (hA i j _).2 ⟨rfl, hp⟩⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hr
    exact ((hA i j v.1).1 v.2).2
  · obtain ⟨v, hv⟩ := (e i j).surjective ⟨(p, 1), (hB i j _).2 ⟨rfl, hp⟩⟩
    exact ⟨_, Finset.mem_image.2 ⟨v, Finset.mem_attach _ _, rfl⟩, by rw [hv]⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hr
    exact ((hB i j _).1 (e i j v).2).2

/-- Halves of two numbers that differ by `k` differ by half of `k` if the first is even. -/
theorem ediv_two_eq_add {a b k : ℤ} (h : b = a + k) (ha : Even a) : b / 2 = a / 2 + k / 2 := by
  subst h
  exact Int.add_ediv_of_dvd_left (even_iff_two_dvd.1 ha)

/-- The factor of a coloured web that can be filled is a sign times powers of differences of
variables, so it has a value wherever these are different. -/
theorem isSpecialUnit_levelGauge {K : Type*} [Field K] {φ : MvPolynomial (Fin N) ℤ →+* K}
    (hφ : Function.Injective fun i => φ (MvPolynomial.X i)) (L : LevelData N) (hγ : IsFillable γ) :
    IsSpecialUnit φ (SlabFoam.levelGauge L γ) := by
  rw [SlabFoam.levelGauge, dif_pos hγ]
  refine (((IsSpecialUnit.neg_one).zpow _).div (IsSpecialUnit.prod _ fun p hp =>
    (isSpecialUnit_sub hφ (Finset.mem_filter.1 hp).2.ne).zpow _)).div
      (isSpecialUnit_upperWeight hφ _ _ ?_)
  rw [← topPigments_lowerColouring, (filling _ hγ).2.2.2]
  exact hγ

open Classical in
/-- Entries differ by one factor where the parity of the circles moves by numbers of the
contexts.  The factor is a sign times powers of differences of variables. -/
theorem IsContext.exists_ratio_of_circleShift (C : IsContext U γ γ' δ δ')
    {L₀ L₁ M₀ M₁ : LevelData N} (h₀ : L₀.Fits γ) (h₁ : L₁.Fits γ') (k₀ : M₀.Fits δ)
    (k₁ : M₁.Fits δ')
    (hshift : ∀ p : {p : Fin N × Fin N // p.1 < p.2}, ∃ n : ℕ,
      ∀ (T : LocalTerm N) (W : FoamBetween Γ Γ') (V : FoamBetween Δ Δ'),
        T.IsRealizedBy U W → T.IsRealizedBy U V →
        ∀ (y : Colouring N W.toFoam) (y' : Colouring N V.toFoam),
          W.bottomPigments y = γ → W.topPigments y = γ' → V.bottomPigments y' = δ →
          V.topPigments y' = δ' → IsTwinColouring U y y' →
            Even (y.openCircleCount p.1.1 p.1.2 (L₀.refs p.1.1 p.1.2) (L₁.refs p.1.1 p.1.2) +
              y'.openCircleCount p.1.1 p.1.2 (M₀.refs p.1.1 p.1.2) (M₁.refs p.1.1 p.1.2) + n)) :
    ∃ κ : RatFunInt N, (∀ {K : Type} [Field K] {φ : MvPolynomial (Fin N) ℤ →+* K},
        (Function.Injective fun i => φ (MvPolynomial.X i)) → IsSpecialUnit φ κ) ∧
      ∀ (T : LocalTerm N) (W : FoamBetween Γ Γ') (V : FoamBetween Δ Δ'), T.IsRealizedBy U W →
        T.IsRealizedBy U V → colourMatrix N V δ δ' = κ * colourMatrix N W γ γ' := by
  choose a ha using fun i : Fin N => C.exists_eulerShift fun s => i ∈ s
  choose b hb using fun p : Fin N × Fin N => C.exists_eulerShift fun s => ¬ (p.1 ∈ s ↔ p.2 ∈ s)
  choose n hn using hshift
  let km : Fin N → ℤ := fun i =>
    a i + (M₁.mono i - M₀.mono i) - (L₁.mono i - L₀.mono i)
  let kb : Fin N × Fin N → ℤ := fun p =>
    b p + (M₁.bi p.1 p.2 - M₀.bi p.1 p.2) - (L₁.bi p.1 p.2 - L₀.bi p.1 p.2)
  let ks : ℤ := ∑ i : Fin N, ((i : ℕ) + 1 : ℤ) * (km i / 2) +
    ∑ p ∈ pigmentPairs N, (((if h : p.1 < p.2 then n ⟨p, h⟩ else 0) +
      (M₀.refs p.1 p.2).card + (L₀.refs p.1 p.2).card : ℕ) : ℤ)
  let σ : FractionRing (MvPolynomial (Fin N) ℤ) := (-1) ^ ks /
    ∏ p ∈ pigmentPairs N, algebraMap (MvPolynomial (Fin N) ℤ) _
      (MvPolynomial.X p.1 - MvPolynomial.X p.2) ^ (kb p / 2)
  refine ⟨SlabFoam.levelGauge M₁ δ' * σ * SlabFoam.levelGauge L₀ γ /
    (SlabFoam.levelGauge M₀ δ * SlabFoam.levelGauge L₁ γ'), fun hφ =>
      (((isSpecialUnit_levelGauge hφ M₁ C.fillableTop').mul
        (((IsSpecialUnit.neg_one).zpow _).div (IsSpecialUnit.prod _ fun p hp =>
          (isSpecialUnit_sub hφ (Finset.mem_filter.1 hp).2.ne).zpow _))).mul
            (isSpecialUnit_levelGauge hφ L₀ C.fillable)).div
        ((isSpecialUnit_levelGauge hφ M₀ C.fillable').mul
          (isSpecialUnit_levelGauge hφ L₁ C.fillableTop)), fun T W V hW hV => ?_⟩
  obtain ⟨Ψ, hΨ⟩ := C.exists_colouringEquiv hW hV
  have key : ∀ y, transferWeight V (Ψ y).1 = SlabFoam.levelGauge M₁ δ' * σ *
      SlabFoam.levelGauge L₀ γ / (SlabFoam.levelGauge M₀ δ * SlabFoam.levelGauge L₁ γ') *
        transferWeight W y.1 := by
    rintro ⟨y, hb₀, ht₀⟩
    have htw := (hΨ ⟨y, hb₀, ht₀⟩).1
    obtain ⟨⟨y', hb₁, ht₁⟩, hy'⟩ : ∃ z, z = Ψ ⟨y, hb₀, ht₀⟩ := ⟨_, rfl⟩
    rw [← hy'] at htw ⊢
    show transferWeight V y' = _ * transferWeight W y
    have shb₀ : W.toSlab.bottomPigments y = γ := hb₀
    have sht₀ : W.toSlab.topPigments y = γ' := ht₀
    have shb₁ : V.toSlab.bottomPigments y' = δ := hb₁
    have sht₁ : V.toSlab.topPigments y' = δ' := ht₁
    have eW := SlabFoam.transferWeight_mul_levelGauge_of_fits W.toSlab y (L₀ := L₀) (L₁ := L₁)
      (shb₀ ▸ C.fillable) (sht₀ ▸ C.fillableTop) (shb₀ ▸ h₀) (sht₀ ▸ h₁)
    have eV := SlabFoam.transferWeight_mul_levelGauge_of_fits V.toSlab y' (L₀ := M₀) (L₁ := M₁)
      (shb₁ ▸ C.fillable') (sht₁ ▸ C.fillableTop') (shb₁ ▸ k₀) (sht₁ ▸ k₁)
    rw [SlabFoam.transferWeight_toSlab W y (hb₀ ▸ C.fillable) (ht₀ ▸ C.fillableTop),
      SlabFoam.bottomPigments_toSlab, SlabFoam.topPigments_toSlab, hb₀, ht₀] at eW
    rw [SlabFoam.transferWeight_toSlab V y' (hb₁ ▸ C.fillable') (ht₁ ▸ C.fillableTop'),
      SlabFoam.bottomPigments_toSlab, SlabFoam.topPigments_toSlab, hb₁, ht₁] at eV
    have ev := SlabFoam.hasEvenSurfaces_of_fillable W.toSlab y (L₀ := L₀) (L₁ := L₁)
      (shb₀ ▸ C.fillable) (sht₀ ▸ C.fillableTop) (shb₀ ▸ h₀.parity) (sht₀ ▸ h₁.parity)
    have em : ∀ i, (eulerChar V.vertex (y'.monochrome i) + M₁.mono i - M₀.mono i) / 2 =
        (eulerChar W.vertex (y.monochrome i) + L₁.mono i - L₀.mono i) / 2 + km i / 2 := fun i =>
      ediv_two_eq_add (by
        have e : eulerChar V.vertex (y'.monochrome i) =
            eulerChar W.vertex (y.monochrome i) + a i := by
          convert ha i T W V hW hV y y' hb₀ ht₀ hb₁ ht₁ htw using 4 <;>
            (ext t; simp [Colouring.monochrome])
        simp only [km]
        omega) (ev.mono i)
    have eb : ∀ p : Fin N × Fin N, p.1 < p.2 →
        (eulerChar V.vertex (y'.bichrome p.1 p.2) + M₁.bi p.1 p.2 - M₀.bi p.1 p.2) / 2 =
          (eulerChar W.vertex (y.bichrome p.1 p.2) + L₁.bi p.1 p.2 - L₀.bi p.1 p.2) / 2 +
            kb p / 2 := fun p hp =>
      ediv_two_eq_add (by
        have e : eulerChar V.vertex (y'.bichrome p.1 p.2) =
            eulerChar W.vertex (y.bichrome p.1 p.2) + b p := by
          convert hb p T W V hW hV y y' hb₀ ht₀ hb₁ ht₁ htw using 4 <;>
            (ext t; simp [Colouring.bichrome])
        simp only [kb]
        omega) (ev.bi p.1 p.2 hp)
    have hσ : y'.openWeight M₀ M₁ = σ * y.openWeight L₀ L₁ := by
      have hden : y'.openDenominator M₀ M₁ = y.openDenominator L₀ L₁ *
          ∏ p ∈ pigmentPairs N, algebraMap (MvPolynomial (Fin N) ℤ)
            (FractionRing (MvPolynomial (Fin N) ℤ))
              (MvPolynomial.X p.1 - MvPolynomial.X p.2) ^ (kb p / 2) := by
        rw [Colouring.openDenominator, Colouring.openDenominator, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [← zpow_add₀ (algebraMap_X_sub_X_ne_zero (Finset.mem_filter.1 hp).2.ne),
          ← eb p (Finset.mem_filter.1 hp).2]
      have hsign : Even (y'.openSign M₀ M₁ - (y.openSign L₀ L₁ + ks)) := by
        simp only [Colouring.openSign, ks, em, mul_add, Finset.sum_add_distrib]
        have hp : Even (∑ p ∈ pigmentPairs N,
            (((y'.openCircleCount p.1 p.2 (M₀.refs p.1 p.2) (M₁.refs p.1 p.2) +
              (M₀.refs p.1 p.2).card : ℕ) : ℤ) -
            (((y.openCircleCount p.1 p.2 (L₀.refs p.1 p.2) (L₁.refs p.1 p.2) +
              (L₀.refs p.1 p.2).card : ℕ) : ℤ) +
            (((if h : p.1 < p.2 then n ⟨p, h⟩ else 0) + (M₀.refs p.1 p.2).card +
              (L₀.refs p.1 p.2).card : ℕ) : ℤ)))) := by
          refine Finset.even_sum _ fun p hp => ?_
          have hlt := (Finset.mem_filter.1 hp).2
          obtain ⟨r, hr⟩ := hn ⟨p, hlt⟩ T W V hW hV y y' hb₀ ht₀ hb₁ ht₁ htw
          rw [dif_pos hlt]
          refine ⟨(y'.openCircleCount p.1 p.2 (M₀.refs p.1 p.2) (M₁.refs p.1 p.2) : ℤ) - r -
            (L₀.refs p.1 p.2).card, ?_⟩
          simp only at hr
          omega
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hp
        convert hp using 1
        ring
      obtain ⟨r, hr⟩ := hsign
      rw [Colouring.openWeight, Colouring.openWeight, hden,
        show y'.openSign M₀ M₁ = y.openSign L₀ L₁ + ks + 2 * r by omega, zpow_add₀ (by norm_num),
        zpow_add₀ (by norm_num), zpow_mul]
      norm_num [σ]
      rw [div_mul_div_comm, mul_comm (y.openDenominator L₀ L₁), mul_comm ((-1 : _) ^ _)]
    rw [hσ] at eV
    have n₀ := SlabFoam.levelGauge_ne_zero (L := M₀) C.fillable'
    have n₁ := SlabFoam.levelGauge_ne_zero (L := L₁) C.fillableTop
    rw [eq_comm, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero n₀ n₁)]
    linear_combination (SlabFoam.levelGauge M₁ δ' * σ) * eW - SlabFoam.levelGauge L₁ γ' * eV
  simp only [colourMatrix, Finset.mul_sum]
  rw [Finset.sum_subtype (p := fun y' => V.bottomPigments y' = δ ∧ V.topPigments y' = δ')
      _ (fun _ => by simp),
    Finset.sum_subtype (p := fun y => W.bottomPigments y = γ ∧ W.topPigments y = γ')
      _ (fun _ => by simp), ← Ψ.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [key y, (hΨ y).2]
  ring

open Classical in
/-- **Locality.**  The entries of all pieces in two contexts differ by one factor. -/
theorem IsPlainContext.exists_ratio (C : IsPlainContext U γ γ' δ δ') :
    ∃ κ : FractionRing (MvPolynomial (Fin N) ℤ), ∀ (T : LocalTerm N) (W : FoamBetween Γ Γ')
      (V : FoamBetween Δ Δ'), T.IsRealizedBy U W → T.IsRealizedBy U V →
        colourMatrix N V δ δ' = κ * colourMatrix N W γ γ' := by
  obtain ⟨L₀, h₀⟩ := exists_fits C.fillable
  obtain ⟨L₁, h₁⟩ := exists_fits C.fillableTop
  obtain ⟨M₀, k₀⟩ := exists_fits C.fillable'
  obtain ⟨M₁, k₁⟩ := exists_fits C.fillableTop'
  obtain ⟨κ, -, hκ⟩ := C.toIsContext.exists_ratio_of_circleShift h₀ h₁ k₀ k₁ fun p =>
    C.exists_circleShift h₀ h₁ k₀ k₁ p.2
  exact ⟨κ, hκ⟩

end FloerLinks.Locality
