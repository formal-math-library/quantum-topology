/-
Birational charts of framed local systems on the closed disc with three and four marked points.
-/
import Canon.FockGoncharov.HigherTeichmuller.BirationalChart
import Canon.Lemmas.FockGoncharov.CrossRatioChart

/-!
# Charts on the closed disc with three and with four marked points

The framed `PGL₂`-local systems on the closed disc with `n` marked points on its boundary have
`n - 3` parameters.  With three points the systems with different lines are one class without
automorphisms, so the relation without coordinates that they satisfy is a birational chart.  With
four points no relation without coordinates is one.

## Main results

* `FurtherNotions.MarkedDisc.isBirationalChartOverRat_triangle`: three points need no coordinate.
* `FockGoncharov.FourLineModel.not_isBirationalChartOverRat`: four points need one.
-/

open FockGoncharov Matrix
open scoped MatrixGroups

noncomputable section

namespace FurtherNotions.MarkedDisc

open FourLineModel

/-- Three of the four marked points. -/
def corners : Finset Disc := Finset.univ.map (Fin.castSuccEmb.trans pointOf)

instance : Fact (∀ p ∈ corners, ‖(p : ℂ)‖ = 1) := ⟨fun p hp => by
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hp
  exact norm_direction i.castSucc⟩

/-- The corners are indexed by three numbers. -/
def cornerEquiv : Fin 3 ≃ corners :=
  Equiv.ofBijective (fun i => ⟨pointOf i.castSucc, Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun i j h => Fin.castSucc_injective 3 (pointOf.injective (congrArg Subtype.val h)),
      fun p => by
        obtain ⟨i, -, hi⟩ := Finset.mem_map.1 p.2
        exact ⟨i, Subtype.ext hi⟩⟩

/-- Homomorphisms of fields keep the lines of a system different. -/
theorem injective_centreFlag_map {K K' : Type} [Field K] [Field K'] (φ : K →+* K') {P : Finset Disc}
    [Fact (∀ p ∈ P, ‖(p : ℂ)‖ = 1)] {L : FramedLocalSystem K 2 P} {L' : FramedLocalSystem K' 2 P}
    {A : ∀ ⦃a b : ↥((P : Set Disc)ᶜ)⦄, Path a b → Matrix (Fin 2) (Fin 2) K}
    {B : P → ↥((P : Set Disc)ᶜ) → Matrix (Fin 2) (Fin 2) K} (hL : L.IsGivenByMatrices A B)
    (hL' : L'.IsGivenByMatrices (fun _ _ γ => (A γ).map φ) fun p z => (B p z).map φ)
    (h : Function.Injective (centreFlag L)) : Function.Injective (centreFlag L') := fun p q e => by
  obtain ⟨u, hu, hu'⟩ := exists_frame_centreFlag φ hL hL' p
  obtain ⟨v, hv, hv'⟩ := exists_frame_centreFlag φ hL hL' q
  rw [hu', hv', ← bracket_eq_zero_iff] at e
  refine h ((hu.trans (bracket_eq_zero_iff.1 (φ.injective ?_))).trans hv.symm)
  rw [map_zero, ← e]
  simp [bracket, GeneralLinearGroup.map]

/-- **The chart of the triangle**: on the disc with three marked points the framed `PGL₂`-local
systems with three different lines form a birational chart without coordinates. -/
theorem isBirationalChartOverRat_triangle {I : Type} [IsEmpty I] :
    IsBirationalChartOverRat (m := 2) (P := corners) (I := I)
      fun _ _ L _ => Function.Injective (centreFlag L) := by
  have key : ∀ {K : Type} [Field K] {L : FramedLocalSystem K 2 corners},
      Function.Injective (centreFlag L) → ∃ a : PGL(2, K), ∀ p, centreFlag L p =
        a • (frames (0 : K) (cornerEquiv.symm p).castSucc : Flag K 2) := fun hL => by
    obtain ⟨a, ha⟩ := exists_smul_frames (hL.comp cornerEquiv.injective) 0
    exact ⟨a, fun p => by simpa using ha (cornerEquiv.symm p)⟩
  refine ⟨fun K _ _ => ⟨fun _ _ _ i => isEmptyElim i, fun L L' x x' h h' =>
    ⟨fun _ => Subsingleton.elim _ _, fun _ => ?_⟩, fun L L' x h h' => ?_⟩,
    fun K _ _ L x h η hη => ?_, ⟨inferInstance, fun _ _ _ => 1, fun p _ =>
      (frames (0 : ℚ) (cornerEquiv.symm p).castSucc : Matrix (Fin 2) (Fin 2) ℚ).map MvPolynomial.C,
      1, one_ne_zero, fun K _ _ x _ _ => ?_, fun L => ?_⟩,
    fun K K' _ _ _ _ φ L L' A B x hL hL' h => injective_centreFlag_map φ hL hL' h⟩
  · obtain ⟨a, ha⟩ := key h
    obtain ⟨b, hb⟩ := key h'
    exact isIsomorphic_iff.2 ⟨b * a⁻¹, fun p => by rw [hb, ha, smul_smul, inv_mul_cancel_right]⟩
  · obtain ⟨a, ha⟩ := isIsomorphic_iff.1 h'
    exact fun p q e => h (smul_left_cancel a (by rw [← ha, ← ha, e]))
  · obtain ⟨a, ha⟩ := key h
    refine eq_one_of_isIsomorphism hη ?_
    have h1 : a⁻¹ * η (centre corners) * a = 1 :=
      eq_one_of_smul_frames (x := 0) (y := 0) fun i hi => by
        obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
        have e := (centreFlag_of_isIsomorphism hη (cornerEquiv j)).symm
        rw [ha, Equiv.symm_apply_apply, smul_smul] at e
        rw [mul_assoc, mul_smul, e, inv_smul_smul]
    rw [mul_assoc, inv_mul_eq_iff_eq_mul, mul_one] at h1
    exact mul_eq_right.1 h1
  · refine ⟨constantSystem fun p => (frames (0 : K) (cornerEquiv.symm p).castSucc : Flag K 2),
      fun p q e => cornerEquiv.symm.injective ?_, fun a b γ => ⟨1, by simp, by simp⟩,
      fun p z => ⟨_, ?_, rfl⟩⟩
    · rw [centreFlag_constantSystem, centreFlag_constantSystem, ← bracket_eq_zero_iff] at e
      generalize cornerEquiv.symm p = i at e ⊢
      generalize cornerEquiv.symm q = j at e ⊢
      fin_cases i <;> fin_cases j <;>
        simp [bracket, frames, GeneralLinearGroup.mkOfDetNeZero] at e ⊢
    · beta_reduce
      generalize cornerEquiv.symm p = k
      ext i j
      fin_cases k <;> fin_cases i <;> fin_cases j <;>
        simp [frames, GeneralLinearGroup.mkOfDetNeZero]
  · obtain ⟨Lseq, hlim, hinj⟩ := exists_isLimit_injective L
    exact ⟨Lseq, hlim, fun k => ⟨isEmptyElim, hinj k, by simp⟩⟩

end FurtherNotions.MarkedDisc

namespace FockGoncharov.FourLineModel

/-- **A chart on the disc with four marked points needs a coordinate**: no relation without
coordinates is a birational isomorphism. -/
theorem not_isBirationalChartOverRat {I : Type} [IsEmpty I]
    (ψ : ∀ (K : Type) [Field K], FramedLocalSystem K 2 punctures → (I → K) → Prop) :
    ¬ IsBirationalChartOverRat ψ := fun h => by
  obtain ⟨-, A, B, Δ, -, -, hd⟩ := h.exists_matrices
  obtain ⟨L₀, -, h₀⟩ := hd (system 1)
  obtain ⟨x₀, hx₀, -⟩ := h₀ 0
  obtain ⟨L, hL⟩ := exists_not_isLimit (L₀ 0)
  obtain ⟨Lseq, hlim, hx⟩ := hd L
  refine hL Lseq (fun k => ?_) hlim
  obtain ⟨x, hx, -⟩ := hx k
  exact ((h.injective_classes ℂ).2.1 _ _ _ _ hx₀ hx).2 (Subsingleton.elim _ _)

end FockGoncharov.FourLineModel

end
