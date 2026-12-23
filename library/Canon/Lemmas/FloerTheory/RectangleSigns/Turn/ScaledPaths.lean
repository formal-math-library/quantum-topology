/-
The sign of a framed strip computed along another path of framed strips.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.Sign

/-!
# Other paths to a framed strip

The sign of a border of a framed strip is transported along its scaling from the parameter zero.
Any other terms of order zero that with the scaled families make framed strips with the same ends,
and give the same operator at the parameter one, give the same sign: the segments between the two
terms are framed strips, so the two paths bound a square of Fredholm operators.

## Main results

* `FloerTheory.RectangleSigns.rectangleFramedMap_one`: the operator at the parameter one.
* `FloerTheory.RectangleSigns.rectangleFramedSign_eq_of_path`: **the sign along another path**.
-/

open Set Filter MeasureTheory HeegaardFloer SingularInstanton FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.Punctured
open ContinuousLinearMap (IsFredholm)
open scoped Real Topology ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h : ℝ} {hh : 1 / 5 ≤ h} {φ : Fin 4 → Fin d → ℝ}
  {K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {B B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The fields of a framed strip at the parameter one are bounded. -/
theorem isPuncturedTerm_one
    (hK : IsFramedStrip ({0, h} : Finset ℝ) K B (φ 3) (φ 0) (cornerEnds h φ)) (hh : 1 / 5 ≤ h) :
    IsPuncturedTerm (fun x => K (1, x) - Gauge.mulI d) ∧
      IsPuncturedTerm fun x => scale ({0, h} : Finset ℝ) x • B x := by
  obtain ⟨hA, hB⟩ := isPuncturedTerm_scaled hK hh (right_mem_Icc.2 zero_le_one)
  refine ⟨hA, hB.continuousOn.congr fun x hx => ?_, hB.bounded.imp fun M hM x hx => ?_⟩
  · simp only [scaledTerm_one hK (interior_strip_subset hx)]
  · simpa only [scaledTerm_one hK (interior_strip_subset hx)] using hM x hx

/-- **At the parameter one the operator is that of the two fields.** -/
theorem rectangleFramedMap_one
    (hK : IsFramedStrip ({0, h} : Finset ℝ) K B (φ 3) (φ 0) (cornerEnds h φ)) (hh : 1 / 5 ≤ h) :
    rectangleFramedMap hh K B 1 = rectangleFieldMap hh (fun x => K (1, x)) B := by
  obtain ⟨hA, hB⟩ := isPuncturedTerm_scaled hK hh (right_mem_Icc.2 zero_le_one)
  obtain ⟨-, hB₁⟩ := isPuncturedTerm_one hK hh
  refine ContinuousLinearMap.ext fun ξ => Lp.ext ?_
  filter_upwards [coeFn_rectangleFieldMap hA hB ξ, coeFn_rectangleFieldMap hA hB₁ ξ,
    ae_mem_interior ({0, h} : Finset ℝ)] with x h₁ h₂ hx
  rw [rectangleFramedMap, h₁, h₂, scaledTerm_one hK (interior_strip_subset hx)]

/-- Operators with one structure combine as their terms. -/
theorem rectangleFieldMap_combination {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : IsPuncturedTerm fun x => A x - Gauge.mulI d)
    (hB : IsPuncturedTerm fun x => scale ({0, h} : Finset ℝ) x • B x)
    (hB' : IsPuncturedTerm fun x => scale ({0, h} : Finset ℝ) x • B' x)
    {a b : ℝ} (hab : a + b = 1)
    (hc : IsPuncturedTerm fun x => scale ({0, h} : Finset ℝ) x • (a • B + b • B') x) :
    rectangleFieldMap hh A (a • B + b • B') =
      a • rectangleFieldMap hh A B + b • rectangleFieldMap hh A B' := by
  refine ContinuousLinearMap.ext fun ξ => Lp.ext ?_
  filter_upwards [coeFn_rectangleFieldMap (hh := hh) hA hc ξ,
    coeFn_rectangleFieldMap (hh := hh) hA hB ξ, coeFn_rectangleFieldMap (hh := hh) hA hB' ξ,
    Lp.coeFn_add (a • rectangleFieldMap hh A B ξ) (b • rectangleFieldMap hh A B' ξ),
    Lp.coeFn_smul a (rectangleFieldMap hh A B ξ), Lp.coeFn_smul b (rectangleFieldMap hh A B' ξ)]
    with x h₁ h₂ h₃ h₄ h₅ h₆
  simp only [add_apply, smul_apply]
  rw [h₁, h₄]
  simp only [Pi.add_apply]
  rw [h₅, h₆]
  simp only [Pi.smul_apply]
  rw [h₂, h₃]
  simp only [Pi.add_apply, Pi.smul_apply, add_apply, smul_apply, smul_add, smul_smul]
  obtain rfl : b = 1 - a := by linarith
  module

variable {C : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  (hK : IsFramedStrip ({0, h} : Finset ℝ) K B (φ 3) (φ 0) (cornerEnds h φ))
  (hC : ∀ τ ∈ Icc (0 : ℝ) 1,
    IsFramedStrip ({0, h} : Finset ℝ) (scaledFamily K τ) (C τ) (φ 3) (φ 0) (cornerEnds h φ))
include hK hC

/-- The segments between the scaled terms and the other ones are framed strips, and so their
operators are Fredholm. -/
theorem isFramedStrip_segment (hh : 1 / 5 ≤ h) {τ u : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    IsFramedStrip ({0, h} : Finset ℝ) (scaledFamily K τ)
      ((1 - u) • scaledTerm ({0, h} : Finset ℝ) K B τ + u • C τ) (φ 3) (φ 0) (cornerEnds h φ) := by
  have h₀ := isFramedStrip_scaled hK (isSpaced_pair hh) hτ
  have h₁ := hC τ hτ
  have hab : (1 - u) + u = 1 := by ring
  obtain ⟨J, hJ⟩ := h₀.top
  obtain ⟨J', hJ'⟩ := h₁.top
  obtain ⟨L, hL⟩ := h₀.bot
  obtain ⟨L', hL'⟩ := h₁.bot
  refine
    { sq := h₀.sq
      start := h₀.start
      tamed := h₀.tamed
      contDiffOn := h₀.contDiffOn
      continuousOn_term := (h₀.continuousOn_term.const_smul _).add
        (h₁.continuousOn_term.const_smul _)
      top := ⟨J, isTurnedEnd_combination hJ hJ' hab⟩
      bot := ⟨L, isTurnedEnd_combination hL hL' hab⟩
      corner := fun c => ?_ }
  obtain ⟨M, hM⟩ := h₀.corner c
  obtain ⟨M', hM'⟩ := h₁.corner c
  refine ⟨M, ?_⟩
  convert isTurnedEnd_combination hM hM' hab using 1
  funext w
  ext v : 1
  simp [cornerPullTerm]

/-- **The sign along another path.** -/
theorem rectangleFramedSign_eq_of_path
    {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hh → ℤ}
    (hφ : IsGenericEnds φ) (hs : IsRectangleModelSign hh φ sgn)
    (hC₁ : rectangleFieldMap hh (fun x => K (1, x)) (C 1) = rectangleFramedMap hh K B 1)
    (hc : ContinuousOn (fun τ => rectangleFieldMap hh (fun x => K (τ, x)) (C τ)) (Icc 0 1))
    {g f : RectangleBorder d hh} (hg : IsRectangleFraming g (rectangleModelMap hh (C 0)))
    (hf : IsRectangleFraming f (rectangleFramedMap hh K B 1)) {σ : ℤ}
    (hσ : IsBanachTransport (fun τ => rectangleFieldMap hh (fun x => K (τ, x)) (C τ)) g f σ) :
    rectangleFramedSign hh sgn K B f = σ * sgn (C 0) g := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set S := fun τ => scaledTerm ({0, h} : Finset ℝ) K B τ
  set N := fun τ => rectangleFieldMap hh (fun x => K (τ, x)) (C τ)
  set L : ℝ × ℝ → RectangleW d hh →L[ℝ] RectangleE d h := fun z =>
    (1 - z.2) • rectangleFramedMap hh K B z.1 + z.2 • N z.1 with hLdef
  have hterm : ∀ τ ∈ Icc (0 : ℝ) 1, IsPuncturedTerm (fun x => K (τ, x) - Gauge.mulI d) ∧
      IsPuncturedTerm fun x => scale ({0, h} : Finset ℝ) x • C τ x := fun τ hτ => by
    obtain ⟨hA, hB⟩ := isPuncturedTerm_one (hC τ hτ) hh
    simp only [scaledFamily, mul_one] at hA
    exact ⟨hA, hB⟩
  have hLmap : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      L z = rectangleFramedMap hh (scaledFamily K z.1) ((1 - z.2) • S z.1 + z.2 • C z.1) 1 := by
    rintro ⟨τ, u⟩ ⟨hτ, hu⟩
    have hs := isFramedStrip_segment hK hC hh (u := u) hτ
    rw [rectangleFramedMap_one hs hh,
      show (fun x => scaledFamily K τ (1, x)) = fun x => K (τ, x) by simp [scaledFamily]]
    exact (rectangleFieldMap_combination (isPuncturedTerm_scaled hK hh hτ).1
      (isPuncturedTerm_scaled hK hh hτ).2 (hterm τ hτ).2 (by ring)
      (isPuncturedTerm_one hs hh).2).symm
  have hLF : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, IsFredholm (L z) := fun z hz => by
    rw [hLmap z hz]
    exact (isFredholm_index_rectangleFramedMap (isFramedStrip_segment hK hC hh (u := z.2) hz.1)
      hφ hh h1).1
  have hLc : ContinuousOn L (Icc 0 1 ×ˢ Icc 0 1) :=
    ((continuousOn_const.sub continuousOn_snd).smul
      ((continuousOn_rectangleFramedMap hK hh).comp continuousOn_fst fun _ hz => hz.1)).add
      (continuousOn_snd.smul (hc.comp continuousOn_fst fun _ hz => hz.1))
  have hL1 : ∀ u ∈ Icc (0 : ℝ) 1, L (1, u) = rectangleFramedMap hh K B 1 := fun u _ => by
    have hN : N 1 = rectangleFramedMap hh K B 1 := hC₁
    simp only [hLdef, hN, ← add_smul, sub_add_cancel, one_smul]
  have hLu0 : ∀ τ, L (τ, 0) = rectangleFramedMap hh K B τ := fun τ => by simp [hLdef]
  have hLu1 : ∀ τ, L (τ, 1) = N τ := fun τ => by simp [hLdef]
  have hpot : ∀ u ∈ Icc (0 : ℝ) 1, IsRectanglePotential h φ ((1 - u) • S 0 + u • C 0) ∧
      L (0, u) = rectangleModelMap hh ((1 - u) • S 0 + u • C 0) := fun u hu => by
    have hs := isFramedStrip_segment hK hC hh (u := u) h0
    have hfam : scaledFamily K 0 = fun _ => Gauge.mulI d :=
      funext fun q => by rw [scaledFamily, zero_mul, hK.start]
    rw [hfam] at hs
    refine ⟨hs, ?_⟩
    rw [hLmap (0, u) ⟨h0, hu⟩, rectangleFramedMap_one (by rw [hfam]; exact hs) hh, hfam,
      rectangleFieldMap_mulI hh _ (IsRectanglePotential.isPuncturedTerm hs hh)]
  obtain ⟨g₀, σ₀, hg₀, hσ₀, e₀⟩ := exists_rectangleFramedSign_eq hφ hK sgn f
  have hbot : ContinuousOn (fun u => L (0, u)) (Icc 0 1) :=
    hLc.comp (f := fun u : ℝ => ((0 : ℝ), u)) (by fun_prop) fun u hu => ⟨h0, hu⟩
  obtain ⟨ν, hν⟩ := (banachRealisation _ _).exists_transportSign
    (Dt := fun u => ⇑(L (0, u))) (fun _ _ => banachRealisation_realises _)
    (fun u hu => hLF (0, u) ⟨h0, hu⟩) hbot g₀ g
  have hfr0 : IsRectangleFraming g₀ (L (0, 0)) := by rw [hLu0]; exact hg₀
  have hend : (1 - (1 : ℝ)) • S 0 + (1 : ℝ) • C 0 = C 0 := by
    funext x
    simp only [sub_self, Pi.add_apply, Pi.smul_apply, one_smul]
    ext v : 1
    simp
  have hgr : IsRectangleFraming g (L (0, 1)) := by
    rw [(hpot 1 h1).2, hend]
    exact hg
  have hone : IsBanachTransport (fun u => L (1, u)) f f 1 := by
    have := FarFloer.Taubes.transportSign_const (U0 := (⊤ : Submodule ℝ (RectangleW d hh)))
      (T0 := (⊤ : Submodule ℝ (RectangleE d h))) (isLinearMap_top (rectangleFramedMap hh K B 1))
      (b := f) hf
    rw [relSign_self_top hf] at this
    exact transportSign_congr
      (fun u hu w _ => by simp only [hL1 u hu]) this
  have key := transportSign_square hLF hLc hfr0
    (by rw [hLu0]; exact hf) hgr (by rw [hL1 1 h1]; exact hf) hν
    (transportSign_congr (fun τ _ w _ => by simp only [hLu1]) hσ)
    (transportSign_congr (fun τ _ w _ => by simp only [hLu0]) hσ₀) hone
  rw [mul_one] at key
  have hmod := hs.transport (fun u => (1 - u) • S 0 + u • C 0) g₀ g ν (fun u hu => (hpot u hu).1)
    (hbot.congr fun u hu => (hpot u hu).2.symm)
    (by rw [← (hpot 0 h0).2]; exact hfr0) (by rw [← (hpot 1 h1).2]; exact hgr)
    (transportSign_congr (fun u hu w _ => by rw [(hpot u hu).2]) hν)
  have hbeg : (1 - (0 : ℝ)) • S 0 + (0 : ℝ) • C 0 = S 0 := by
    funext x
    simp only [sub_zero, Pi.add_apply, Pi.smul_apply, one_smul]
    ext v : 1
    simp
  rw [hend, hbeg] at hmod
  rw [e₀, hmod, ← key]
  ring

end FloerTheory.RectangleSigns

end
