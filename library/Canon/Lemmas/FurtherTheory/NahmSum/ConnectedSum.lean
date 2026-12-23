/-
The Nahm sum of a connected sum of adequate alternating codes.
-/
import Canon.Lemmas.FurtherTheory.NahmSum.Fibre
import Canon.Lemmas.FurtherTheory.NahmSum.SumData

/-!
# The Nahm sum of a connected sum

A labelling of a connected sum in `Λ`, for the face that holds the faces at the two joined arcs,
is a pair of labellings with one value `x` at the two arcs, and its series is the product of the
two series divided by `q ^ x`.  The labellings of each code with the value `x` sum to
`q ^ x * (1 - q)` times the Nahm sum, so the sum over `x` is `1 - q` times the product
(`FurtherTheory.NahmSum.nahmSumCoeff_connectSum`), as the normalisation of the source requires.

## Main results

* `FurtherTheory.NahmSum.nahmTerm_connectSum`: the series of a labelling of the sum.
* `FurtherTheory.NahmSum.exists_glue`: pairs of labellings give labellings of the sum.
* `FurtherTheory.NahmSum.nahmSumCoeff_connectSum`: the connected-sum law.
-/

open Finset
open ColoredJones.Tail
open Diagram

namespace FurtherTheory

namespace NahmSum

section Sum

variable {D₁ D₂ : PD} {a : D₁.Dart} {b : D₂.Dart} (h₁ : D₁.IsAlternating)
  (h₂ : D₂.IsAlternating) (ha : D₁.isOver a = false) (hb : D₂.isOver b = false)
  (hl₁ : D₁.loops = 0) (hl₂ : D₂.loops = 0)
include h₁ h₂ ha hb hl₁ hl₂

omit h₁ h₂ ha hb in
/-- The circles of the sum are those of the two codes with those through `a` and `b` identified. -/
theorem sumCircle_cases (k : Bool) :
    Function.Injective (sumCircleInl a b k) ∧ Function.Injective (sumCircleInr a b k) ∧
      (∀ z, (∃ x, sumCircleInl a b k x = z) ∨ ∃ y, sumCircleInr a b k y = z) ∧
      sumCircleInl a b k (D₁.dartCircle _ a) = sumCircleInr a b k (D₂.dartCircle _ b) ∧
      ∀ x y, sumCircleInl a b k x = sumCircleInr a b k y →
        x = D₁.dartCircle _ a ∧ y = D₂.dartCircle _ b := by
  have hP₁ := D₁.isPlanar
  have hP₂ := D₂.isPlanar
  refine ⟨fun x y hxy => ?_, fun x y hxy => ?_, fun z => ?_, ?_, fun x y hxy => ?_⟩
  · obtain ⟨d, rfl⟩ := exists_dartCircle_eq hl₁ _ x
    obtain ⟨d', rfl⟩ := exists_dartCircle_eq hl₁ _ y
    rw [sumCircleInl_dartCircle, sumCircleInl_dartCircle] at hxy
    exact (PD.connectSum_dartCircle_sumInl_eq_sumInl_iff hP₁ hP₂ _ _ _).1 hxy
  · obtain ⟨d, rfl⟩ := exists_dartCircle_eq hl₂ _ x
    obtain ⟨d', rfl⟩ := exists_dartCircle_eq hl₂ _ y
    rw [sumCircleInr_dartCircle, sumCircleInr_dartCircle] at hxy
    exact (PD.connectSum_dartCircle_sumInr_eq_sumInr_iff hP₁ hP₂ _ _ _).1 hxy
  · obtain ⟨d, rfl⟩ := exists_dartCircle_eq
      (show (D₁.connectSum a D₂ b).loops = 0 by rw [PD.connectSum_loops, hl₁, hl₂]) _ z
    rcases PD.exists_sumInl_or_sumInr d with ⟨d, rfl⟩ | ⟨d, rfl⟩
    · exact Or.inl ⟨_, sumCircleInl_dartCircle a b k d⟩
    · exact Or.inr ⟨_, sumCircleInr_dartCircle a b k d⟩
  · rw [sumCircleInl_dartCircle, sumCircleInr_dartCircle]
    exact (PD.connectSum_dartCircle_sumInl_eq_sumInr_iff hP₁ hP₂ _ _ _).2 ⟨rfl, rfl⟩
  · obtain ⟨d, rfl⟩ := exists_dartCircle_eq hl₁ _ x
    obtain ⟨d', rfl⟩ := exists_dartCircle_eq hl₂ _ y
    rw [sumCircleInl_dartCircle, sumCircleInr_dartCircle] at hxy
    exact (PD.connectSum_dartCircle_sumInl_eq_sumInr_iff hP₁ hP₂ _ _ _).1 hxy

omit hl₁ hl₂ in
/-- The faces of the sum are those of the two codes with those at `a` and `b` identified. -/
theorem sumFace_cases :
    Function.Injective (sumFaceInl h₁ h₂ ha hb) ∧ Function.Injective (sumFaceInr h₁ h₂ ha hb) ∧
      (∀ z, (∃ x, sumFaceInl h₁ h₂ ha hb x = z) ∨ ∃ y, sumFaceInr h₁ h₂ ha hb y = z) ∧
      sumFaceInl h₁ h₂ ha hb (D₁.incidenceFace ⟨a, ha⟩) =
        sumFaceInr h₁ h₂ ha hb (D₂.incidenceFace ⟨b, hb⟩) ∧
      ∀ x y, sumFaceInl h₁ h₂ ha hb x = sumFaceInr h₁ h₂ ha hb y →
        x = D₁.incidenceFace ⟨a, ha⟩ ∧ y = D₂.incidenceFace ⟨b, hb⟩ := by
  have hP₁ := D₁.isPlanar
  have hP₂ := D₂.isPlanar
  have hS := isAlternating_connectSum h₁ h₂ ha hb
  refine ⟨fun x y hxy => ?_, fun x y hxy => ?_, fun z => ?_, ?_, fun x y hxy => ?_⟩
  · obtain ⟨i, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨j, rfl⟩ := Quotient.mk_surjective y
    exact (incidenceFace_eq_iff h₁ i j).2
      ((PD.connectSum_dartCircle_sumInl_eq_sumInl_iff hP₁ hP₂ _ _ _).1
        ((incidenceFace_eq_iff hS _ _).1 hxy))
  · obtain ⟨i, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨j, rfl⟩ := Quotient.mk_surjective y
    exact (incidenceFace_eq_iff h₂ i j).2
      ((PD.connectSum_dartCircle_sumInr_eq_sumInr_iff hP₁ hP₂ _ _ _).1
        ((incidenceFace_eq_iff hS _ _).1 hxy))
  · obtain ⟨⟨d, hd⟩, rfl⟩ := Quotient.mk_surjective z
    rcases PD.exists_sumInl_or_sumInr d with ⟨d', rfl⟩ | ⟨d', rfl⟩
    · exact Or.inl ⟨D₁.incidenceFace ⟨d', by rwa [PD.connectSum_isOver_sumInl] at hd⟩, rfl⟩
    · exact Or.inr ⟨D₂.incidenceFace ⟨d', by rwa [PD.connectSum_isOver_sumInr] at hd⟩, rfl⟩
  · exact (incidenceFace_eq_iff hS _ _).2
      ((PD.connectSum_dartCircle_sumInl_eq_sumInr_iff hP₁ hP₂ _ _ _).2 ⟨rfl, rfl⟩)
  · obtain ⟨i, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨j, rfl⟩ := Quotient.mk_surjective y
    obtain ⟨h, h'⟩ := (PD.connectSum_dartCircle_sumInl_eq_sumInr_iff hP₁ hP₂ _ _ _).1
      ((incidenceFace_eq_iff hS _ _).1 hxy)
    exact ⟨(incidenceFace_eq_iff h₁ i _).2 h, (incidenceFace_eq_iff h₂ j _).2 h'⟩

omit hl₁ hl₂ in
/-- A labelling of the sum lies in `Λ` for the joined face exactly when both parts lie in `Λ`. -/
theorem mem_nahmLattice_connectSum (l : Labelling (D₁.connectSum a D₂ b)) :
    l ∈ (D₁.connectSum a D₂ b).nahmLattice (sumFaceInl h₁ h₂ ha hb (D₁.incidenceFace ⟨a, ha⟩)) ↔
      restrictInl h₁ h₂ ha hb l ∈ D₁.nahmLattice (D₁.incidenceFace ⟨a, ha⟩) ∧
        restrictInr h₁ h₂ ha hb l ∈ D₂.nahmLattice (D₂.incidenceFace ⟨b, hb⟩) := by
  have h0 := (sumFace_cases h₁ h₂ ha hb).2.2.2.1
  constructor
  · intro hl
    obtain ⟨hl0, hle⟩ := mem_nahmLattice_iff.1 hl
    refine ⟨mem_nahmLattice_iff.2 ⟨hl0, fun e => ?_⟩, mem_nahmLattice_iff.2 ⟨?_, fun e => ?_⟩⟩
    · have := hle (Fin.castAdd D₂.numCrossings e.1, e.2)
      rwa [vertexAt_castAdd, faceAt_castAdd h₁ h₂ ha hb] at this
    · show l (Sum.inr _) = 0
      rw [← h0, hl0]
    · have := hle (Fin.natAdd D₁.numCrossings e.1, e.2)
      rwa [vertexAt_natAdd, faceAt_natAdd h₁ h₂ ha hb] at this
  · rintro ⟨hl₁', hl₂'⟩
    refine mem_nahmLattice_iff.2 ⟨hl₁'.1, fun e => ?_⟩
    obtain ⟨c, j⟩ := e
    rcases PD.exists_castAdd_or_natAdd c with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rw [vertexAt_castAdd, faceAt_castAdd h₁ h₂ ha hb]
      exact (mem_nahmLattice_iff.1 hl₁').2 (c, j)
    · rw [vertexAt_natAdd, faceAt_natAdd h₁ h₂ ha hb]
      exact (mem_nahmLattice_iff.1 hl₂').2 (c, j)

/-- **Gluing**: two labellings with the same values at `a` and at `b` are the parts of one
labelling of the sum, and only of one. -/
theorem exists_glue (l₁ : Labelling D₁) (l₂ : Labelling D₂)
    (hv : l₁ (Sum.inl (D₁.dartCircle (fun _ => false) a)) =
      l₂ (Sum.inl (D₂.dartCircle (fun _ => false) b)))
    (hp : l₁ (Sum.inr (D₁.incidenceFace ⟨a, ha⟩)) = l₂ (Sum.inr (D₂.incidenceFace ⟨b, hb⟩))) :
    ∃ l, restrictInl h₁ h₂ ha hb l = l₁ ∧ restrictInr h₁ h₂ ha hb l = l₂ := by
  classical
  obtain ⟨hi, hj, -, -, hmeet⟩ := sumCircle_cases (a := a) (b := b) hl₁ hl₂ false
  obtain ⟨hfi, hfj, -, -, hfmeet⟩ := sumFace_cases h₁ h₂ ha hb
  refine ⟨Sum.elim
    (fun z => if hz : ∃ x, sumCircleInl a b false x = z then l₁ (Sum.inl hz.choose)
      else if hz' : ∃ y, sumCircleInr a b false y = z then l₂ (Sum.inl hz'.choose) else 0)
    (fun z => if hz : ∃ x, sumFaceInl h₁ h₂ ha hb x = z then l₁ (Sum.inr hz.choose)
      else if hz' : ∃ y, sumFaceInr h₁ h₂ ha hb y = z then l₂ (Sum.inr hz'.choose) else 0),
    funext fun u => ?_, funext fun u => ?_⟩
  · rcases u with v | p
    · have hz : ∃ x, sumCircleInl a b false x = sumCircleInl a b false v := ⟨v, rfl⟩
      show dite _ _ _ = _
      rw [dif_pos hz, hi hz.choose_spec]
    · have hz : ∃ x, sumFaceInl h₁ h₂ ha hb x = sumFaceInl h₁ h₂ ha hb p := ⟨p, rfl⟩
      show dite _ _ _ = _
      rw [dif_pos hz, hfi hz.choose_spec]
  · rcases u with v | p
    · show dite _ _ _ = _
      by_cases hz : ∃ x, sumCircleInl a b false x = sumCircleInr a b false v
      · rw [dif_pos hz]
        obtain ⟨h, h'⟩ := hmeet _ _ hz.choose_spec
        rw [h, h', hv]
      · have hz' : ∃ y, sumCircleInr a b false y = sumCircleInr a b false v := ⟨v, rfl⟩
        rw [dif_neg hz, dif_pos hz', hj hz'.choose_spec]
    · show dite _ _ _ = _
      by_cases hz : ∃ x, sumFaceInl h₁ h₂ ha hb x = sumFaceInr h₁ h₂ ha hb p
      · rw [dif_pos hz]
        obtain ⟨h, h'⟩ := hfmeet _ _ hz.choose_spec
        rw [h, h', hp]
      · have hz' : ∃ y, sumFaceInr h₁ h₂ ha hb y = sumFaceInr h₁ h₂ ha hb p := ⟨p, rfl⟩
        rw [dif_neg hz, dif_pos hz', hfj hz'.choose_spec]

/-- A labelling of the sum is determined by its two parts. -/
theorem restrict_injective {l l' : Labelling (D₁.connectSum a D₂ b)}
    (hl : restrictInl h₁ h₂ ha hb l = restrictInl h₁ h₂ ha hb l')
    (hr : restrictInr h₁ h₂ ha hb l = restrictInr h₁ h₂ ha hb l') : l = l' := by
  funext u
  rcases u with z | z
  · rcases (sumCircle_cases (a := a) (b := b) hl₁ hl₂ false).2.2.1 z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact congrFun hl (Sum.inl x)
    · exact congrFun hr (Sum.inl y)
  · rcases (sumFace_cases h₁ h₂ ha hb).2.2.1 z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact congrFun hl (Sum.inr x)
    · exact congrFun hr (Sum.inr y)

/-- Twice the linear forms add up, less twice the shared label. -/
theorem nahmTwiceB_connectSum (l : Labelling (D₁.connectSum a D₂ b))
    (hp : l (Sum.inr (sumFaceInl h₁ h₂ ha hb (D₁.incidenceFace ⟨a, ha⟩))) = 0) :
    (D₁.connectSum a D₂ b).nahmTwiceB l =
      D₁.nahmTwiceB (restrictInl h₁ h₂ ha hb l) + D₂.nahmTwiceB (restrictInr h₁ h₂ ha hb l) -
        2 * restrictInl h₁ h₂ ha hb l (Sum.inl (D₁.dartCircle (fun _ => false) a)) := by
  classical
  obtain ⟨hi, hj, hcov, h0, hmeet⟩ := sumCircle_cases (a := a) (b := b) hl₁ hl₂ false
  obtain ⟨hfi, hfj, hfcov, hf0, hfmeet⟩ := sumFace_cases h₁ h₂ ha hb
  have hV := sum_add_eq_sum_add_sum hi hj hcov h0 (fun x y e => (hmeet x y e).1)
    fun z => l (Sum.inl z)
  have hF := sum_add_eq_sum_add_sum hfi hfj hfcov hf0 (fun x y e => (hfmeet x y e).1)
    fun z => l (Sum.inr z)
  have hE : ∑ e, l (Sum.inr (faceAt (D₁.connectSum a D₂ b) e)) =
      (∑ e, restrictInl h₁ h₂ ha hb l (Sum.inr (faceAt D₁ e))) +
        ∑ e, restrictInr h₁ h₂ ha hb l (Sum.inr (faceAt D₂ e)) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine (Fin.sum_univ_add (a := D₁.numCrossings) (b := D₂.numCrossings) _).trans ?_
    simp only [faceAt_castAdd h₁ h₂ ha hb, faceAt_natAdd h₁ h₂ ha hb]
    rfl
  rw [nahmTwiceB_eq_sum, nahmTwiceB_eq_sum, nahmTwiceB_eq_sum, hE]
  simp only [restrictInl, restrictInr, Sum.elim_inl, Sum.elim_inr] at hp ⊢
  simp only [hp] at hF
  linear_combination 2 * hV - 2 * hF

section Series

variable (hA₁ : D₁.IsAAdequate) (hA₂ : D₂.IsAAdequate) (hP₁ : D₁.numPieces = 1)
  (hP₂ : D₂.numPieces = 1)
include hA₁ hA₂ hP₁ hP₂

/-- **The series of a labelling of the sum** times `q ^ x` is the product of those of its parts,
`x` being the shared label. -/
theorem nahmTerm_connectSum {l : Labelling (D₁.connectSum a D₂ b)}
    (hlat : l ∈ (D₁.connectSum a D₂ b).nahmLattice
      (sumFaceInl h₁ h₂ ha hb (D₁.incidenceFace ⟨a, ha⟩))) {x : ℕ}
    (hx : restrictInl h₁ h₂ ha hb l (Sum.inl (D₁.dartCircle (fun _ => false) a)) = x) :
    (D₁.connectSum a D₂ b).nahmExponent l + x =
        D₁.nahmExponent (restrictInl h₁ h₂ ha hb l) +
          D₂.nahmExponent (restrictInr h₁ h₂ ha hb l) ∧
      PowerSeries.X ^ x * nahmTerm (D₁.connectSum a D₂ b) l =
        nahmTerm D₁ (restrictInl h₁ h₂ ha hb l) * nahmTerm D₂ (restrictInr h₁ h₂ ha hb l) := by
  obtain ⟨hlat₁, hlat₂⟩ := (mem_nahmLattice_connectSum h₁ h₂ ha hb l).1 hlat
  have hB := nahmTwiceB_connectSum h₁ h₂ ha hb hl₁ hl₂ l hlat.1
  have hA := nahmA_connectSum h₁ h₂ ha hb l
  rw [hx] at hB
  obtain ⟨h0₁, h2₁, -⟩ := labelState_le_exponent h₁ hA₁ hP₁ hl₁ _ hlat₁
  obtain ⟨h0₂, h2₂, -⟩ := labelState_le_exponent h₂ hA₂ hP₂ hl₂ _ hlat₂
  obtain ⟨h0, -, -⟩ := labelState_le_exponent (isAlternating_connectSum h₁ h₂ ha hb)
    (isAAdequate_connectSum hA₁ hA₂) (numPieces_connectSum hP₁ hP₂ hl₁ hl₂)
    (by rw [PD.connectSum_loops, hl₁, hl₂]) _ hlat
  have he : (D₁.connectSum a D₂ b).nahmExponent l + x =
      D₁.nahmExponent (restrictInl h₁ h₂ ha hb l) +
        D₂.nahmExponent (restrictInr h₁ h₂ ha hb l) := by
    simp only [PD.nahmExponent, hA, hB]
    obtain ⟨m₁, hm₁⟩ := h2₁
    obtain ⟨m₂, hm₂⟩ := h2₂
    omega
  refine ⟨he, ?_⟩
  have hden : (D₁.connectSum a D₂ b).nahmDenominatorInv l =
      D₁.nahmDenominatorInv (restrictInl h₁ h₂ ha hb l) *
        D₂.nahmDenominatorInv (restrictInr h₁ h₂ ha hb l) := by
    rw [PD.nahmDenominatorInv_eq, PD.nahmDenominatorInv_eq, PD.nahmDenominatorInv_eq,
      Fintype.prod_prod_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
    refine (Fin.prod_univ_add (a := D₁.numCrossings) (b := D₂.numCrossings) _).trans ?_
    refine congrArg₂ (· * ·) (prod_congr rfl fun c _ => prod_congr rfl fun j _ => ?_)
      (prod_congr rfl fun c _ => prod_congr rfl fun j _ => ?_)
    · refine congrArg (fun n : ℕ => PowerSeries.invOfUnit (qPochhammerSelf PowerSeries.X n) 1) ?_
      show (l (Sum.inl (vertexAt _ _)) + l (Sum.inr (faceAt _ _))).toNat = _
      rw [vertexAt_castAdd, faceAt_castAdd h₁ h₂ ha hb]
      rfl
    · refine congrArg (fun n : ℕ => PowerSeries.invOfUnit (qPochhammerSelf PowerSeries.X n) 1) ?_
      show (l (Sum.inl (vertexAt _ _)) + l (Sum.inr (faceAt _ _))).toNat = _
      rw [vertexAt_natAdd, faceAt_natAdd h₁ h₂ ha hb]
      rfl
  have hsign : (((-1 : ℤˣ) ^ (D₁.connectSum a D₂ b).nahmTwiceB l : ℤˣ) : ℤ) =
      (((-1 : ℤˣ) ^ D₁.nahmTwiceB (restrictInl h₁ h₂ ha hb l) : ℤˣ) : ℤ) *
        (((-1 : ℤˣ) ^ D₂.nahmTwiceB (restrictInr h₁ h₂ ha hb l) : ℤˣ) : ℤ) := by
    rw [← Units.val_mul, ← zpow_add, hB, sub_eq_add_neg, zpow_add, ← mul_neg, zpow_mul]
    norm_num
  have hpow : x + ((D₁.connectSum a D₂ b).nahmExponent l).toNat =
      (D₁.nahmExponent (restrictInl h₁ h₂ ha hb l)).toNat +
        (D₂.nahmExponent (restrictInr h₁ h₂ ha hb l)).toNat := by omega
  simp only [nahmTerm, hden, hsign, map_mul, PD.connectSum_numCrossings, pow_add]
  rw [show ∀ u v w : PowerSeries ℤ, PowerSeries.X ^ x * (u * (v * w)) =
      u * ((PowerSeries.X ^ x * v) * w) from fun u v w => by ring, ← pow_add, hpow, pow_add]
  ring

/-- **The connected-sum law**: for any face of the sum the Nahm sum is `1 - q` times the product
of those of the two codes. -/
theorem nahmSumCoeff_connectSum (p₁ : D₁.TaitFace) (p₂ : D₂.TaitFace)
    (p : (D₁.connectSum a D₂ b).TaitFace) (Φ₁ Φ₂ : PowerSeries ℤ)
    (hΦ₁ : ∀ d : ℕ, D₁.nahmSumCoeff p₁ d = PowerSeries.coeff d Φ₁)
    (hΦ₂ : ∀ d : ℕ, D₂.nahmSumCoeff p₂ d = PowerSeries.coeff d Φ₂) (d : ℕ) :
    (D₁.connectSum a D₂ b).nahmSumCoeff p d =
      PowerSeries.coeff d ((1 - PowerSeries.X) * Φ₁ * Φ₂) := by
  classical
  have hS := isAlternating_connectSum h₁ h₂ ha hb
  have hAS : (D₁.connectSum a D₂ b).IsAAdequate := isAAdequate_connectSum hA₁ hA₂
  have hPS : (D₁.connectSum a D₂ b).numPieces = 1 := numPieces_connectSum hP₁ hP₂ hl₁ hl₂
  have hlS : (D₁.connectSum a D₂ b).loops = 0 := by rw [PD.connectSum_loops, hl₁, hl₂]
  -- every face gives the same values
  set q₁ := D₁.incidenceFace ⟨a, ha⟩
  set q₂ := D₂.incidenceFace ⟨b, hb⟩
  set q := sumFaceInl h₁ h₂ ha hb q₁
  obtain ⟨Ψ₁, -, hΨ₁⟩ := exists_series h₁ hA₁ hP₁ hl₁
  obtain ⟨Ψ₂, -, hΨ₂⟩ := exists_series h₂ hA₂ hP₂ hl₂
  obtain ⟨Ψ, -, hΨ⟩ := exists_series hS hAS hPS hlS
  have hq₁ : ∀ k : ℕ, D₁.nahmSumCoeff q₁ k = PowerSeries.coeff k Φ₁ := fun k => by
    rw [← hΦ₁, (hΨ₁ q₁).1, (hΨ₁ p₁).1]
  have hq₂ : ∀ k : ℕ, D₂.nahmSumCoeff q₂ k = PowerSeries.coeff k Φ₂ := fun k => by
    rw [← hΦ₂, (hΨ₂ q₂).1, (hΨ₂ p₂).1]
  rw [(hΨ p).1, ← (hΨ q).1]
  set v₁ := D₁.dartCircle (fun _ : Fin D₁.numCrossings => false) a
  set v₂ := D₂.dartCircle (fun _ : Fin D₂.numCrossings => false) b
  have hfin := finite_exponent_le hS hAS hPS hlS q (d : ℤ)
  have hb2 : ∀ l : Labelling (D₁.connectSum a D₂ b),
      restrictInr h₁ h₂ ha hb l (Sum.inl v₂) = restrictInl h₁ h₂ ha hb l (Sum.inl v₁) :=
    fun l => congrArg (fun z => l (Sum.inl z))
      (sumCircle_cases (a := a) (b := b) hl₁ hl₂ false).2.2.2.1.symm
  have hval : ∀ {D : PD} (h : D.IsAlternating) (hA : D.IsAAdequate) (hP : D.numPieces = 1)
      (hl : D.loops = 0) (c : D.Dart) (hc : D.isOver c = false) (l : Labelling D),
      l ∈ D.nahmLattice (D.incidenceFace ⟨c, hc⟩) →
        0 ≤ l (Sum.inl (D.dartCircle (fun _ : Fin D.numCrossings => false) c)) ∧
          l (Sum.inl (D.dartCircle (fun _ : Fin D.numCrossings => false) c)) ≤
            D.nahmExponent l := by
    intro D h hA hP hl c hc l hlat
    have he : D.underEquiv (D.endAt c) = ⟨c, hc⟩ := Subtype.ext (PD.underEnd_endAt hc)
    have h1 := (labelState_le_exponent h hA hP hl _ hlat).2.2 (D.endAt c)
    rw [PD.cast_labelState hlat, he, hlat.1, add_zero] at h1
    refine ⟨?_, h1⟩
    have h2 := (mem_nahmLattice_iff.1 hlat).2 (D.endAt c)
    rwa [show vertexAt D (D.endAt c) = D.dartCircle (fun _ => false) c from
        congrArg (fun i => D.incidenceVertex i) he,
      show faceAt D (D.endAt c) = D.incidenceFace ⟨c, hc⟩ from congrArg D.incidenceFace he,
      hlat.1, add_zero] at h2
  have hle : ∀ l ∈ hfin.toFinset,
      (restrictInl h₁ h₂ ha hb l (Sum.inl v₁)).toNat ∈ range (d + 1) := fun l hl' => by
    obtain ⟨hlat, hd'⟩ := (Set.Finite.mem_toFinset _).1 hl'
    obtain ⟨hlat₁, hlat₂⟩ := (mem_nahmLattice_connectSum h₁ h₂ ha hb l).1 hlat
    have ha0 := (hval h₁ hA₁ hP₁ hl₁ a ha _ hlat₁).1
    obtain ⟨x, hx⟩ : ∃ x : ℕ, restrictInl h₁ h₂ ha hb l (Sum.inl v₁) = x :=
      ⟨_, (Int.toNat_of_nonneg ha0).symm⟩
    have h1 := (hval h₁ hA₁ hP₁ hl₁ a ha _ hlat₁).2
    have h2 := (hval h₂ hA₂ hP₂ hl₂ b hb _ hlat₂).2
    rw [hb2] at h2
    have h3 := (nahmTerm_connectSum h₁ h₂ ha hb hl₁ hl₂ hA₁ hA₂ hP₁ hP₂ hlat hx).1
    have h3' := h3
    simp only [mem_range, hx, Int.toNat_natCast]
    simp only [v₁] at hx h2
    omega
  rw [nahmSumCoeff_eq_sum_nahmTerm hS hAS hPS hlS q d hfin.toFinset
    (fun l hl' => ((Set.Finite.mem_toFinset _).1 hl').1)
    fun l hlat hd' => (Set.Finite.mem_toFinset _).2 ⟨hlat, hd'⟩, ← sum_fiberwise_of_maps_to hle]
  set K₁ := (1 - PowerSeries.X) * Φ₁
  set K₂ := (1 - PowerSeries.X) * Φ₂
  have hfix : ∀ y ∈ range (d + 1),
      ∑ l ∈ hfin.toFinset.filter
          (fun l => (restrictInl h₁ h₂ ha hb l (Sum.inl v₁)).toNat = y),
        PowerSeries.coeff d (nahmTerm (D₁.connectSum a D₂ b) l) =
      PowerSeries.coeff d (PowerSeries.X ^ y * (K₁ * K₂)) := by
    intro y _
    have hf₁ : {l₁ | (l₁ ∈ D₁.nahmLattice q₁ ∧ l₁ (Sum.inl v₁) = (y : ℤ)) ∧
        D₁.nahmExponent l₁ ≤ (d + y : ℕ)}.Finite :=
      (finite_exponent_le h₁ hA₁ hP₁ hl₁ q₁ (d + y : ℕ)).subset fun l hl' => ⟨hl'.1.1, hl'.2⟩
    have hf₂ : {l₂ | (l₂ ∈ D₂.nahmLattice q₂ ∧ l₂ (Sum.inl v₂) = (y : ℤ)) ∧
        D₂.nahmExponent l₂ ≤ (d + y : ℕ)}.Finite :=
      (finite_exponent_le h₂ hA₂ hP₂ hl₂ q₂ (d + y : ℕ)).subset fun l hl' => ⟨hl'.1.1, hl'.2⟩
    set Fy := hfin.toFinset.filter
      (fun l => (restrictInl h₁ h₂ ha hb l (Sum.inl v₁)).toNat = y)
    set pr := fun l => (restrictInl h₁ h₂ ha hb l, restrictInr h₁ h₂ ha hb l)
    have hmem : ∀ l ∈ Fy, (l ∈ (D₁.connectSum a D₂ b).nahmLattice q ∧
        restrictInl h₁ h₂ ha hb l (Sum.inl v₁) = (y : ℤ)) ∧
        (D₁.connectSum a D₂ b).nahmExponent l ≤ d := fun l hl' => by
      obtain ⟨hl', hy⟩ := mem_filter.1 hl'
      obtain ⟨hlat, hd'⟩ := (Set.Finite.mem_toFinset _).1 hl'
      have ha0 := (hval h₁ hA₁ hP₁ hl₁ a ha _
        ((mem_nahmLattice_connectSum h₁ h₂ ha hb l).1 hlat).1).1
      exact ⟨⟨hlat, by simp only [v₁] at hy ⊢; omega⟩, hd'⟩
    have hsub : Fy.image pr ⊆ hf₁.toFinset ×ˢ hf₂.toFinset := by
      intro z hz
      obtain ⟨l, hl', rfl⟩ := mem_image.1 hz
      obtain ⟨⟨hlat, hy⟩, hd'⟩ := hmem l hl'
      obtain ⟨hlat₁, hlat₂⟩ := (mem_nahmLattice_connectSum h₁ h₂ ha hb l).1 hlat
      have h3 := (nahmTerm_connectSum h₁ h₂ ha hb hl₁ hl₂ hA₁ hA₂ hP₁ hP₂ hlat hy).1
      have e₁ := (labelState_le_exponent h₁ hA₁ hP₁ hl₁ _ hlat₁).1
      have e₂ := (labelState_le_exponent h₂ hA₂ hP₂ hl₂ _ hlat₂).1
      refine mem_product.2 ⟨(Set.Finite.mem_toFinset _).2 ⟨⟨hlat₁, hy⟩, ?_⟩,
        (Set.Finite.mem_toFinset _).2 ⟨⟨hlat₂, (hb2 l).trans hy⟩, ?_⟩⟩ <;>
      · simp only [pr]
        push_cast
        omega
    calc ∑ l ∈ Fy, PowerSeries.coeff d (nahmTerm (D₁.connectSum a D₂ b) l)
        = ∑ l ∈ Fy, PowerSeries.coeff (d + y)
            (nahmTerm D₁ (pr l).1 * nahmTerm D₂ (pr l).2) := by
          refine sum_congr rfl fun l hl' => ?_
          obtain ⟨⟨hlat, hy⟩, -⟩ := hmem l hl'
          rw [← (nahmTerm_connectSum h₁ h₂ ha hb hl₁ hl₂ hA₁ hA₂ hP₁ hP₂ hlat hy).2,
            PowerSeries.coeff_X_pow_mul]
      _ = ∑ z ∈ hf₁.toFinset ×ˢ hf₂.toFinset,
            PowerSeries.coeff (d + y) (nahmTerm D₁ z.1 * nahmTerm D₂ z.2) := by
          rw [← sum_image (f := fun z => PowerSeries.coeff (d + y)
            (nahmTerm D₁ z.1 * nahmTerm D₂ z.2)) (g := pr) fun l _ l' _ e =>
              restrict_injective h₁ h₂ ha hb hl₁ hl₂ (congrArg Prod.fst e) (congrArg Prod.snd e)]
          refine sum_subset hsub fun z hz hnot => ?_
          obtain ⟨hz₁, hz₂⟩ := mem_product.1 hz
          obtain ⟨⟨hlat₁, hy₁⟩, -⟩ := (Set.Finite.mem_toFinset _).1 hz₁
          obtain ⟨⟨hlat₂, hy₂⟩, -⟩ := (Set.Finite.mem_toFinset _).1 hz₂
          obtain ⟨l, el₁, el₂⟩ := exists_glue h₁ h₂ ha hb hl₁ hl₂ z.1 z.2
            (hy₁.trans hy₂.symm) (hlat₁.1.trans hlat₂.1.symm)
          have hlat : l ∈ (D₁.connectSum a D₂ b).nahmLattice q :=
            (mem_nahmLattice_connectSum h₁ h₂ ha hb l).2
              ⟨el₁.symm ▸ hlat₁, el₂.symm ▸ hlat₂⟩
          have hy : restrictInl h₁ h₂ ha hb l (Sum.inl v₁) = (y : ℤ) := by rw [el₁, hy₁]
          obtain ⟨-, hX⟩ := nahmTerm_connectSum h₁ h₂ ha hb hl₁ hl₂ hA₁ hA₂ hP₁ hP₂ hlat hy
          rw [el₁, el₂] at hX
          rw [← hX, PowerSeries.coeff_X_pow_mul, nahmTerm, PowerSeries.coeff_C_mul,
            PowerSeries.coeff_X_pow_mul', if_neg, mul_zero]
          intro hle'
          refine hnot (mem_image.2 ⟨l, mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ⟨hlat, ?_⟩,
            ?_⟩, Prod.ext el₁ el₂⟩)
          · omega
          · rw [hy, Int.toNat_natCast]
      _ = PowerSeries.coeff (d + y)
            ((∑ l₁ ∈ hf₁.toFinset, nahmTerm D₁ l₁) * ∑ l₂ ∈ hf₂.toFinset, nahmTerm D₂ l₂) := by
          rw [sum_mul_sum, map_sum, sum_product]
          exact sum_congr rfl fun l₁ _ => (map_sum _ _ _).symm
      _ = PowerSeries.coeff (d + y)
            ((PowerSeries.X ^ y * K₁) * (PowerSeries.X ^ y * K₂)) := by
          rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
          refine sum_congr rfl fun ij hij => ?_
          have hij' := HasAntidiagonal.mem_antidiagonal.1 hij
          rw [map_sum, map_sum,
            sum_fibre_nahmTerm h₁ hA₁ hP₁ hl₁ a ha Φ₁ hq₁ y ij.1 hf₁.toFinset
              (fun l hl' => ((Set.Finite.mem_toFinset _).1 hl').1)
              (fun l hlat hy hd' => (Set.Finite.mem_toFinset _).2 ⟨⟨hlat, hy⟩, by omega⟩),
            sum_fibre_nahmTerm h₂ hA₂ hP₂ hl₂ b hb Φ₂ hq₂ y ij.2 hf₂.toFinset
              (fun l hl' => ((Set.Finite.mem_toFinset _).1 hl').1)
              (fun l hlat hy hd' => (Set.Finite.mem_toFinset _).2 ⟨⟨hlat, hy⟩, by omega⟩)]
      _ = PowerSeries.coeff d (PowerSeries.X ^ y * (K₁ * K₂)) := by
          rw [show PowerSeries.X ^ y * K₁ * (PowerSeries.X ^ y * K₂) =
              PowerSeries.X ^ y * (PowerSeries.X ^ y * (K₁ * K₂)) by ring,
            PowerSeries.coeff_X_pow_mul]
  rw [sum_congr rfl hfix]
  have hgeo : (1 - PowerSeries.X) * Φ₁ * Φ₂ = (PowerSeries.mk 1) * (K₁ * K₂) := by
    rw [show PowerSeries.mk 1 * (K₁ * K₂) =
        (PowerSeries.mk 1 * (1 - PowerSeries.X)) * ((1 - PowerSeries.X) * Φ₁ * Φ₂) by ring,
      PowerSeries.mk_one_mul_one_sub_eq_one, one_mul]
  rw [hgeo, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun y hy => ?_
  rw [PowerSeries.coeff_X_pow_mul', if_pos (Nat.lt_succ_iff.1 (mem_range.1 hy)),
    PowerSeries.coeff_mk, Pi.one_apply, one_mul]

end Series

end Sum

end NahmSum

end FurtherTheory
