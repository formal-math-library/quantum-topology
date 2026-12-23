/-
Orientations of the operators of framed strips over a rectangle.
-/
import Canon.Lemmas.FloerApplications.Taubes.ConstantTransport
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.FieldMap
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedOpenness

/-!
# Signs of framed strips

An orientation of the rectangle potentials with given ends orients every framed strip with these
ends: a border of its operator takes the sign of a framing of the potential at the parameter zero
of its scaling, transported along the scaling.  This does not depend on the framing, is
multiplicative under relative signs and is compatible with transport along paths of framed strips
with fixed ends.  Two orientations of the potentials differ by one sign.

## Main definitions

* `FloerTheory.RectangleSigns.rectangleFramedSign`: the sign of a border of a framed strip.

## Main results

* `FloerTheory.RectangleSigns.rectangleFramedSign_eq`: it is computed by any framing at zero.
* `FloerTheory.RectangleSigns.rectangleFramedSign_eq_one_or`,
  `FloerTheory.RectangleSigns.rectangleFramedSign_mul_relSign`: the laws of an orientation.
* `FloerTheory.RectangleSigns.rectangleFramedSign_transport`: invariance along paths.
* `FloerTheory.RectangleSigns.IsRectangleModelSign.exists_eq_mul`: uniqueness up to one sign.
-/

open Set Filter MeasureTheory SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.Punctured
open ContinuousLinearMap (IsFredholm)
open scoped Real Topology ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

section Banach

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Transport between two borders along an operator path of Banach spaces. -/
abbrev IsBanachTransport (L : ℝ → W →L[ℝ] E) (f g : Border W E) (σ : ℤ) : Prop :=
  TransportSign (fun τ => ⇑(L τ)) ((⊤ : Submodule ℝ W) : Set W)
    (⊤ : Submodule ℝ E) (boundedForms W) f g σ

omit [CompleteSpace W] [CompleteSpace E] in
/-- An operator is linear on all unknowns. -/
theorem isLinearMap_top (L : W →L[ℝ] E) :
    IsLinearMap ℝ fun u : (⊤ : Submodule ℝ W) => L u :=
  (banachRealisation_realises L).isLinearMap

omit [CompleteSpace W] [CompleteSpace E] in
/-- A framing has the relative sign one to itself. -/
theorem relSign_self_top {L : W →L[ℝ] E} {f : Border W E}
    (hf : f.IsFraming L ⊤ ⊤ (boundedForms W)) :
    relSign L ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E) (boundedForms W) f f = 1 :=
  relSign_self hf (Submodule.zero_mem _) (Submodule.zero_mem _) (map_zero L)

/-- **The two ways around a square** of Fredholm operators transport with the same sign. -/
theorem transportSign_square {L : ℝ × ℝ → W →L[ℝ] E}
    (hL : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, IsFredholm (L z))
    (hc : ContinuousOn L (Icc 0 1 ×ˢ Icc 0 1)) {f g b b' : Border W E}
    (hf : f.IsFraming (L (0, 0)) ⊤ ⊤ (boundedForms W))
    (hg : g.IsFraming (L (1, 0)) ⊤ ⊤ (boundedForms W))
    (hb : b.IsFraming (L (0, 1)) ⊤ ⊤ (boundedForms W))
    (hb' : b'.IsFraming (L (1, 1)) ⊤ ⊤ (boundedForms W)) {σ₀ σ₁ σ τi : ℤ}
    (h₀ : IsBanachTransport (fun t => L (0, t)) f b σ₀)
    (hσ : IsBanachTransport (fun t => L (t, 1)) b b' σ)
    (hi : IsBanachTransport (fun t => L (t, 0)) f g τi)
    (h₁ : IsBanachTransport (fun t => L (1, t)) g b' σ₁) : σ₀ * σ = τi * σ₁ := by
  set K := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hm : ∀ {γ γ' : ℝ → ℝ × ℝ}, MapsTo γ (Icc 0 1) K → MapsTo γ' (Icc 0 1) K →
      MapsTo (fun t => if t ≤ 1 / 2 then γ (2 * t) else γ' (2 * t - 1)) (Icc 0 1) K :=
    fun hγ hγ' t ht => by
      dsimp only
      split
      · exact hγ ⟨by linarith [ht.1], by linarith⟩
      · exact hγ' ⟨by linarith, by linarith [ht.2]⟩
  have hp : ∀ {γ γ' : ℝ → ℝ × ℝ}, Continuous γ → Continuous γ' → γ 1 = γ' 0 →
      ContinuousOn (fun t => if t ≤ 1 / 2 then γ (2 * t) else γ' (2 * t - 1)) (Icc 0 1) :=
    fun hγ hγ' e => (Continuous.if_le (hγ.comp (by fun_prop)) (hγ'.comp (by fun_prop))
      continuous_id continuous_const fun t ht => by
        subst ht
        norm_num [e]).continuousOn
  have t₁ := TransportSign.trans (U0 := (⊤ : Submodule ℝ W)) (T0 := (⊤ : Submodule ℝ E))
    (D := fun t => ⇑(L (0, t))) (D' := fun t => ⇑(L (t, 1))) (isLinearMap_top (L (0, 1))) rfl hb
    h₀ hσ
  have t₂ := TransportSign.trans (U0 := (⊤ : Submodule ℝ W)) (T0 := (⊤ : Submodule ℝ E))
    (D := fun t => ⇑(L (t, 0))) (D' := fun t => ⇑(L (1, t))) (isLinearMap_top (L (1, 0))) rfl hg
    hi h₁
  exact (banachRealisation W E).transportSign_eq_of_convex
    ((convex_Icc _ _).prod (convex_Icc _ _)) (D := fun z => ⇑(L z))
    (fun z _ => banachRealisation_realises _) (fun z hz => hL z hz) hc
    (γ₀ := fun t => if t ≤ 1 / 2 then ((0 : ℝ), 2 * t) else (2 * t - 1, 1))
    (γ₁ := fun t => if t ≤ 1 / 2 then (2 * t, (0 : ℝ)) else (1, 2 * t - 1))
    (hp (γ := fun t => ((0 : ℝ), t)) (γ' := fun t => (t, 1)) (by fun_prop) (by fun_prop) rfl)
    (hp (γ := fun t => (t, (0 : ℝ))) (γ' := fun t => ((1 : ℝ), t)) (by fun_prop) (by fun_prop) rfl)
    (hm (γ := fun t => ((0 : ℝ), t)) (γ' := fun t => (t, 1))
      (fun t ht => ⟨⟨le_rfl, zero_le_one⟩, ht⟩) fun t ht => ⟨ht, ⟨zero_le_one, le_rfl⟩⟩)
    (hm (γ := fun t => (t, (0 : ℝ))) (γ' := fun t => ((1 : ℝ), t))
      (fun t ht => ⟨ht, ⟨le_rfl, zero_le_one⟩⟩) fun t ht => ⟨⟨zero_le_one, le_rfl⟩, ht⟩)
    (by norm_num) (by norm_num) (f0 := f) (f1 := b') (by norm_num; exact hf)
    (by norm_num; exact hb')
    (transportSign_congr (fun t _ u _ => by split <;> rfl) t₁)
    (transportSign_congr (fun t _ u _ => by split <;> rfl) t₂)

/-- Along one path, changing the two borders multiplies by their relative signs. -/
theorem transportSign_changed {L : ℝ → W →L[ℝ] E} (hL : ∀ t ∈ Icc (0 : ℝ) 1, IsFredholm (L t))
    (hc : ContinuousOn L (Icc 0 1)) {f g b b' : Border W E}
    (hf : f.IsFraming (L 0) ⊤ ⊤ (boundedForms W)) (hg : g.IsFraming (L 0) ⊤ ⊤ (boundedForms W))
    (hb : b.IsFraming (L 1) ⊤ ⊤ (boundedForms W)) (hb' : b'.IsFraming (L 1) ⊤ ⊤ (boundedForms W))
    {σ σ' : ℤ} (h : IsBanachTransport L f b σ) (h' : IsBanachTransport L g b' σ') :
    σ * relSign (L 1) ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E) (boundedForms W) b b' =
      relSign (L 0) ((⊤ : Submodule ℝ W) : Set W) (⊤ : Submodule ℝ E) (boundedForms W) f g * σ' :=
  transportSign_square (L := fun z => L z.2) (fun _ hz => hL _ hz.2)
    (hc.comp continuousOn_snd fun _ hz => hz.2) hf hg hb hb' h
    (FarFloer.Taubes.transportSign_const (U0 := (⊤ : Submodule ℝ W)) (T0 := (⊤ : Submodule ℝ E))
      (isLinearMap_top (L 1)) hb')
    (FarFloer.Taubes.transportSign_const (U0 := (⊤ : Submodule ℝ W)) (T0 := (⊤ : Submodule ℝ E))
      (isLinearMap_top (L 0)) hg) h'

end Banach

variable {d : ℕ} {h : ℝ} {hh : 1 / 5 ≤ h} {φ : Fin 4 → Fin d → ℝ}
  {sgn sgn' : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hh → ℤ}

/-- The sections on the strip of a rectangle are complete. -/
instance instCompleteRectangleW : CompleteSpace (RectangleW d hh) :=
  completeSpace_puncturedSections (p := 4) (by norm_num) (by norm_num)

/-- With the structure `i` the operator of two fields is that of the potential. -/
theorem rectangleFieldMap_mulI (hh : 1 / 5 ≤ h) (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (hB : IsPuncturedTerm fun x => scale ({0, h} : Finset ℝ) x • B x) :
    rectangleFieldMap hh (fun _ => Gauge.mulI d) B = rectangleModelMap hh B := by
  have hA : IsPuncturedTerm (d := d) fun _ : ℝ × ℝ => Gauge.mulI d - Gauge.mulI d :=
    ⟨continuousOn_const, ‖Gauge.mulI d - Gauge.mulI d‖, fun _ _ => le_rfl⟩
  refine ContinuousLinearMap.ext fun ξ => Lp.ext ?_
  rw [rectangleModelMap, dif_pos hB]
  filter_upwards [coeFn_rectangleFieldMap hA hB ξ,
    coeFn_puncturedOperator hB (isSpaced_pair hh) ξ] with x h₁ h₂
  rw [h₁, h₂]
  rfl

/-- At the parameter zero the operator of a framed strip is that of its potential. -/
theorem rectangleFramedMap_zero {K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hK : IsFramedStrip ({0, h} : Finset ℝ) K B (φ 3) (φ 0) (cornerEnds h φ)) :
    rectangleFramedMap hh K B 0 =
      rectangleModelMap hh (scaledTerm ({0, h} : Finset ℝ) K B 0) := by
  rw [rectangleFramedMap, show (fun x => K (0, x)) = fun _ => Gauge.mulI d from funext hK.start,
    rectangleFieldMap_mulI hh _ (isPuncturedTerm_scaled hK hh (left_mem_Icc.2 zero_le_one)).2]

open Classical in
/-- The sign of the border `f` of the framed strip `(K, B)`: a framing at the parameter zero of
the scaling, signed by `sgn` and transported to `f`. -/
def rectangleFramedSign (hh : 1 / 5 ≤ h)
    (sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hh → ℤ)
    (K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f : RectangleBorder d hh) : ℤ :=
  if hg : ∃ g : RectangleBorder d hh, IsRectangleFraming g (rectangleFramedMap hh K B 0) then
    if hσ : ∃ σ, IsBanachTransport (rectangleFramedMap hh K B) hg.choose f σ then
      hσ.choose * sgn (scaledTerm ({0, h} : Finset ℝ) K B 0) hg.choose
    else 0
  else 0

variable (hφ : IsGenericEnds φ) {K : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
include hφ

/-- Every rectangle potential has a framing. -/
theorem exists_rectangleFraming (hh : 1 / 5 ≤ h) (hB : IsRectanglePotential h φ B) :
    ∃ f : RectangleBorder d hh, IsRectangleFraming f (rectangleModelMap hh B) :=
  (banachRealisation _ _).exists_framing (banachRealisation_realises _)
    (hB.isFredholm_index hφ hh).1

variable (hK : IsFramedStrip ({0, h} : Finset ℝ) K B (φ 3) (φ 0) (cornerEnds h φ))
include hK

/-- Along the scaling every border is carried to every other by some sign. -/
theorem exists_framedTransport (f g : RectangleBorder d hh) :
    ∃ σ, IsBanachTransport (rectangleFramedMap hh K B) f g σ :=
  (banachRealisation _ _).exists_transportSign (fun _ _ => banachRealisation_realises _)
    (fun _ hτ => (isFredholm_index_rectangleFramedMap hK hφ hh hτ).1)
    (continuousOn_rectangleFramedMap hK hh) f g

/-- The value is the transport of a framing at the parameter zero. -/
theorem exists_rectangleFramedSign_eq (sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) →
    RectangleBorder d hh → ℤ) (f : RectangleBorder d hh) :
    ∃ g σ, IsRectangleFraming g (rectangleFramedMap hh K B 0) ∧
      IsBanachTransport (rectangleFramedMap hh K B) g f σ ∧
      rectangleFramedSign hh sgn K B f = σ * sgn (scaledTerm ({0, h} : Finset ℝ) K B 0) g := by
  have hg : ∃ g : RectangleBorder d hh, IsRectangleFraming g (rectangleFramedMap hh K B 0) := by
    rw [rectangleFramedMap_zero hK]
    exact exists_rectangleFraming hφ hh (isRectanglePotential_scaledTerm hK hh)
  have hσ := exists_framedTransport hφ hK hg.choose f
  exact ⟨_, _, hg.choose_spec, hσ.choose_spec, by
    rw [rectangleFramedSign, dif_pos hg, dif_pos hσ]⟩

variable (hs : IsRectangleModelSign hh φ sgn) {f g : RectangleBorder d hh}
include hs

/-- **Any framing at zero computes the sign.** -/
theorem rectangleFramedSign_eq (hg : IsRectangleFraming g (rectangleFramedMap hh K B 0))
    (hf : IsRectangleFraming f (rectangleFramedMap hh K B 1)) {σ : ℤ}
    (hσ : IsBanachTransport (rectangleFramedMap hh K B) g f σ) :
    rectangleFramedSign hh sgn K B f =
      σ * sgn (scaledTerm ({0, h} : Finset ℝ) K B 0) g := by
  obtain ⟨g', σ', hg', hσ', e⟩ := exists_rectangleFramedSign_eq hφ hK sgn f
  have hB := isRectanglePotential_scaledTerm hK hh
  have key := transportSign_changed
    (fun τ hτ => (isFredholm_index_rectangleFramedMap hK hφ hh hτ).1)
    (continuousOn_rectangleFramedMap hK hh) hg' hg hf hf hσ' hσ
  rw [relSign_self_top hf, mul_one] at key
  have hm := hs.mul_relSign _ g' g hB (by rw [← rectangleFramedMap_zero hK]; exact hg')
    (by rw [← rectangleFramedMap_zero hK]; exact hg)
  rw [e, key, hm, ← rectangleFramedMap_zero hK]
  ring

/-- The sign of a framing is `1` or `-1`. -/
theorem rectangleFramedSign_eq_one_or (hf : IsRectangleFraming f (rectangleFramedMap hh K B 1)) :
    rectangleFramedSign hh sgn K B f = 1 ∨ rectangleFramedSign hh sgn K B f = -1 := by
  obtain ⟨g, σ, hg, hσ, e⟩ := exists_rectangleFramedSign_eq hφ hK sgn f
  have h₁ := hs.eq_one_or _ g (isRectanglePotential_scaledTerm hK hh)
    (by rw [← rectangleFramedMap_zero hK]; exact hg)
  rcases Int.isUnit_iff.1 (TransportSign.isUnit (fun τ _ => isLinearMap_top _) hσ hg hf) with
    hσ' | hσ' <;> rcases h₁ with h₁ | h₁ <;> simp [e, hσ', h₁]

/-- **Two framings differ by their relative sign.** -/
theorem rectangleFramedSign_mul_relSign (hf : IsRectangleFraming f (rectangleFramedMap hh K B 1))
    (hg : IsRectangleFraming g (rectangleFramedMap hh K B 1)) :
    rectangleFramedSign hh sgn K B g = rectangleFramedSign hh sgn K B f *
      relSign (rectangleFramedMap hh K B 1) ((⊤ : Submodule ℝ (RectangleW d hh)) : Set _)
        (⊤ : Submodule ℝ (RectangleE d h)) (boundedForms (RectangleW d hh)) f g := by
  obtain ⟨g₀, σ, hg₀, hσ, e⟩ := exists_rectangleFramedSign_eq hφ hK sgn f
  obtain ⟨σ', hσ'⟩ := exists_framedTransport hφ hK g₀ g
  have key := transportSign_changed
    (fun τ hτ => (isFredholm_index_rectangleFramedMap hK hφ hh hτ).1)
    (continuousOn_rectangleFramedMap hK hh) hg₀ hg₀ hf hg hσ hσ'
  rw [relSign_self_top hg₀, one_mul] at key
  rw [rectangleFramedSign_eq hφ hK hs hg₀ hg hσ', e, ← key]
  ring

omit hK
/-- **Invariance along paths.**  Along framed strips with fixed ends whose scalings form a norm
continuous square of operators, signs are transported to signs. -/
theorem rectangleFramedSign_transport {K : ℝ → ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hK : ∀ s ∈ Icc (0 : ℝ) 1,
      IsFramedStrip ({0, h} : Finset ℝ) (K s) (B s) (φ 3) (φ 0) (cornerEnds h φ))
    (hc : ContinuousOn (fun z : ℝ × ℝ => rectangleFramedMap hh (K z.1) (B z.1) z.2)
      (Icc 0 1 ×ˢ Icc 0 1))
    (hf : IsRectangleFraming f (rectangleFramedMap hh (K 0) (B 0) 1))
    (hg : IsRectangleFraming g (rectangleFramedMap hh (K 1) (B 1) 1)) {σ : ℤ}
    (hσ : IsBanachTransport (fun s => rectangleFramedMap hh (K s) (B s) 1) f g σ) :
    rectangleFramedSign hh sgn (K 1) (B 1) g =
      σ * rectangleFramedSign hh sgn (K 0) (B 0) f := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hF : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      IsFredholm (rectangleFramedMap hh (K z.1) (B z.1) z.2) := fun z hz =>
    (isFredholm_index_rectangleFramedMap (hK _ hz.1) hφ hh hz.2).1
  have hbot : ContinuousOn (fun s => rectangleFramedMap hh (K s) (B s) 0) (Icc 0 1) :=
    hc.comp (f := fun s : ℝ => (s, (0 : ℝ))) (by fun_prop) fun s hs => ⟨hs, h0⟩
  obtain ⟨g₀, σ₀, hg₀, hσ₀, e₀⟩ := exists_rectangleFramedSign_eq hφ (hK 0 h0) sgn f
  obtain ⟨g₁, σ₁, hg₁, hσ₁, e₁⟩ := exists_rectangleFramedSign_eq hφ (hK 1 h1) sgn g
  obtain ⟨τ, hτ⟩ := (banachRealisation _ _).exists_transportSign
    (Dt := fun s => ⇑(rectangleFramedMap hh (K s) (B s) 0))
    (fun _ _ => banachRealisation_realises _) (fun s hs => hF (s, 0) ⟨hs, h0⟩) hbot g₀ g₁
  have key := transportSign_square (L := fun z => rectangleFramedMap hh (K z.1) (B z.1) z.2)
    hF hc hg₀ hg₁ hf hg hσ₀ hσ hτ hσ₁
  have hmod := hs.transport (fun s => scaledTerm ({0, h} : Finset ℝ) (K s) (B s) 0) g₀ g₁ τ
    (fun s hs => isRectanglePotential_scaledTerm (hK s hs) hh)
    (hbot.congr fun s hs => (rectangleFramedMap_zero (hK s hs)).symm)
    (by rw [← rectangleFramedMap_zero (hK 0 h0)]; exact hg₀)
    (by rw [← rectangleFramedMap_zero (hK 1 h1)]; exact hg₁)
    (transportSign_congr (fun s hs u _ => by rw [rectangleFramedMap_zero (hK s hs)]) hτ)
  rw [e₁, hmod, e₀, ← mul_assoc, mul_comm σ₁, ← key]
  ring

/-- **Uniqueness.**  Two orientations for the same ends differ by one sign. -/
theorem IsRectangleModelSign.exists_eq_mul (hs' : IsRectangleModelSign hh φ sgn') :
    ∃ η : ℤ, (η = 1 ∨ η = -1) ∧ ∀ B f, IsRectanglePotential h φ B →
      IsRectangleFraming f (rectangleModelMap hh B) → sgn' B f = η * sgn B f := by
  by_cases hne : ∃ B₀, IsRectanglePotential h φ B₀
  swap
  · exact ⟨1, Or.inl rfl, fun B f hB => absurd ⟨B, hB⟩ hne⟩
  obtain ⟨B₀, hB₀⟩ := hne
  obtain ⟨f₀, hf₀⟩ := exists_rectangleFraming hφ hh hB₀
  refine ⟨sgn B₀ f₀ * sgn' B₀ f₀, ?_, fun B f hB hf => ?_⟩
  · rcases hs.eq_one_or _ _ hB₀ hf₀ with e | e <;>
      rcases hs'.eq_one_or _ _ hB₀ hf₀ with e' | e' <;> simp [e, e']
  let γ : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun τ => (1 - τ) • B₀ + τ • B
  have hγ : ∀ τ ∈ Icc (0 : ℝ) 1, IsRectanglePotential h φ (γ τ) := fun τ hτ =>
    convex_isRectanglePotential h φ hB₀ hB (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
  have hγc : ContinuousOn (fun τ => rectangleModelMap hh (γ τ)) (Icc 0 1) :=
    ((((continuous_const (y := (1 : ℝ))).sub continuous_id).smul
      (continuous_const (y := rectangleModelMap hh B₀))).add
      (continuous_id.smul (continuous_const (y := rectangleModelMap hh B)))).continuousOn.congr
      fun τ hτ => rectangleModelMap_combination hB₀ hB hh (sub_add_cancel 1 τ)
        (sub_nonneg.2 hτ.2) hτ.1
  have e0 : γ 0 = B₀ := funext fun x => by simp only [γ, Pi.add_apply, Pi.smul_apply]; module
  have e1 : γ 1 = B := funext fun x => by simp only [γ, Pi.add_apply, Pi.smul_apply]; module
  obtain ⟨σ, hσ⟩ := (banachRealisation _ _).exists_transportSign
    (Dt := fun τ => ⇑(rectangleModelMap hh (γ τ))) (fun _ _ => banachRealisation_realises _)
    (fun τ hτ => ((hγ τ hτ).isFredholm_index hφ hh).1) hγc f₀ f
  have a1 := hs.transport γ f₀ f σ hγ hγc (by rw [e0]; exact hf₀) (by rw [e1]; exact hf) hσ
  have a2 := hs'.transport γ f₀ f σ hγ hγc (by rw [e0]; exact hf₀) (by rw [e1]; exact hf) hσ
  rw [e0, e1] at a1 a2
  rw [a1, a2]
  rcases hs.eq_one_or _ _ hB₀ hf₀ with e | e <;> simp [e] <;> ring

end FloerTheory.RectangleSigns
