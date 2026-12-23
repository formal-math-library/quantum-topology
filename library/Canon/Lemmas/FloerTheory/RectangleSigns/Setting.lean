/-
The normal forms of Cauchy-Riemann operators on the strip of a rectangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.ConvexSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.StripModel
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedFramedIndex
import Canon.Lemmas.FloerAnalysis.TRI.RectangleSetting

/-!
# Normal forms on the strip of a rectangle

On the strip without the heights `0` and `h` a potential with the four ends `φ` is a term of order
zero that, with the constant structure `i`, makes a framed strip.  Its operator between the Banach
spaces of the punctured strip is Fredholm, the potentials are convex, and borders of these Banach
operators carry orientations.

## Main definitions

* `FloerTheory.RectangleSigns.IsRectanglePotential`: the potentials with given ends.
* `FloerTheory.RectangleSigns.rectangleModelMap`: the operator of a potential.
* `FloerTheory.RectangleSigns.banachRealisation`: Banach spaces realising themselves.

## Main results

* `FloerTheory.RectangleSigns.IsRectanglePotential.isFredholm_index`: Fredholm, with its index.
* `FloerTheory.RectangleSigns.convex_isRectanglePotential`: convexity.
* `FloerTheory.RectangleSigns.exists_rectangleModelSign`: an orientation for each height and ends.
-/

open Set Filter MeasureTheory SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open ContinuousLinearMap (IsFredholm)
open scoped Real ContDiff Topology ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h : ℝ} {φ : Fin 4 → Fin d → ℝ} {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The two angle vectors at the punctures. -/
def cornerEnds (h : ℝ) (φ : Fin 4 → Fin d → ℝ) (c : ({0, h} : Finset ℝ)) : Fin d → ℝ :=
  if (c : ℝ) = 0 then φ 1 else φ 2

/-- A potential on the strip of a rectangle of height `h` with the ends `i diag (φ k)`. -/
def IsRectanglePotential (h : ℝ) (φ : Fin 4 → Fin d → ℝ)
    (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop :=
  Punctured.IsFramedStrip ({0, h} : Finset ℝ) (fun _ => Gauge.mulI d) B (φ 3) (φ 0)
    (cornerEnds h φ)

/-- For the structure `i` the gauge of a framed strip is the identity. -/
theorem framedTerm_mulI (C : Finset ℝ) (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    Punctured.framedTerm C (fun _ => Gauge.mulI d) B = B := by
  have he : ∀ (J : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)), (∀ q, J q = Gauge.mulI d) →
      ∀ q, Punctured.edgeCorrection J q = 1 := fun J hJ q => by
    simp [Punctured.edgeCorrection, Gauge.tripleMap, Gauge.triple, Gauge.edgePoint, hJ, Gauge.interiorMap_mulI,
      Gauge.correction_mulI]
  have hg : Punctured.framedGauge C (fun _ => Gauge.mulI d) = fun _ => 1 := funext fun x => by
    simp [Punctured.framedGauge, Punctured.gaugeSwitch,
      he (Punctured.mainFamily C fun _ => Gauge.mulI d) fun _ => rfl,
      fun c => he (Punctured.cornerFamily c fun _ => Gauge.mulI d) fun _ => rfl,
      Gauge.interiorMap_mulI]
  funext x
  simp only [Punctured.framedTerm, hg, Ring.inverse_one]
  ext v : 1
  simp

/-- The scaled potential is a term of order zero of the strip. -/
theorem IsRectanglePotential.isPuncturedTerm (hB : IsRectanglePotential h φ B)
    (hh : 1 / 5 ≤ h) :
    Punctured.IsPuncturedTerm fun x => Punctured.scale ({0, h} : Finset ℝ) x • B x := by
  have := (Punctured.IsFramedStrip.isChartCoeff_framedTerm hB (isSpaced_pair hh) fun _ => 0).term
  rwa [framedTerm_mulI] at this

/-- The sections of class `W^{1,4}` on the strip of a rectangle. -/
abbrev RectangleW (d : ℕ) (hh : 1 / 5 ≤ h) : Type :=
  ↥(Punctured.PuncturedSections d (isSpaced_pair hh) 4)

/-- The right-hand sides of class `L⁴` on the strip of a rectangle. -/
abbrev RectangleE (d : ℕ) (h : ℝ) : Type :=
  ↥(Lp (Fin d → ℂ) 4 (puncturedMeasure ({0, h} : Finset ℝ)))

open Classical in
/-- The operator of a potential, zero unless the scaled potential is a term of order zero. -/
def rectangleModelMap (hh : 1 / 5 ≤ h) (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    RectangleW d hh →L[ℝ] RectangleE d h :=
  if hS : Punctured.IsPuncturedTerm fun x => Punctured.scale ({0, h} : Finset ℝ) x • B x then
    Punctured.puncturedOperator hS (isSpaced_pair hh)
  else 0

/-- The ends are generic: no angle is a multiple of `π`. -/
def IsGenericEnds (φ : Fin 4 → Fin d → ℝ) : Prop :=
  ∀ k j, ∀ n : ℤ, φ k j ≠ n * π

/-- **The operator of a potential is Fredholm**, of the index of its ends less `2 d`. -/
theorem IsRectanglePotential.isFredholm_index (hB : IsRectanglePotential h φ B)
    (hφ : IsGenericEnds φ) (hh : 1 / 5 ≤ h) :
    IsFredholm (rectangleModelMap hh B) ∧ (rectangleModelMap hh B).toLinearMap.index =
      ∑ j, ⌊φ 3 j / π⌋ - ∑ j, ⌊φ 0 j / π⌋ - ∑ j, ⌊φ 1 j / π⌋ - ∑ j, ⌊φ 2 j / π⌋ - 2 * d := by
  have hh0 : (0 : ℝ) ≠ h := by linarith
  have hψ : ∀ (c : ({0, h} : Finset ℝ)) (j : Fin d) (n : ℤ), cornerEnds h φ c j ≠ n * π :=
    fun c j n => by unfold cornerEnds; split_ifs <;> exact hφ _ j n
  have hS := hB.isPuncturedTerm hh
  obtain ⟨hF, hI⟩ := Punctured.IsFramedStrip.isFredholm_index hB (isSpaced_pair hh) (p := 4)
    (by norm_num) (by norm_num) (hφ 3) (hφ 0) hψ (L := rectangleModelMap hh B) fun ξ => by
      rw [rectangleModelMap, dif_pos hS]
      filter_upwards [Punctured.coeFn_puncturedOperator hS (isSpaced_pair hh) ξ] with x hx
      simpa using hx
  refine ⟨hF, hI.trans ?_⟩
  rw [show ∑ c, ∑ j, ⌊cornerEnds h φ c j / π⌋ =
      ∑ c ∈ ({0, h} : Finset ℝ), ∑ j, ⌊(if c = 0 then φ 1 else φ 2) j / π⌋ from
        Finset.sum_coe_sort ({0, h} : Finset ℝ)
          (fun c => ∑ j, ⌊(if c = 0 then φ 1 else φ 2) j / π⌋),
    Finset.sum_pair hh0, Finset.card_pair hh0, if_pos rfl, if_neg hh0.symm]
  push_cast
  ring

/-- The convex combination of two turned ends of the structure `i`. -/
theorem isTurnedEnd_combination {l : Filter ℝ} {ψ : Fin d → ℝ}
    {A A' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {Jl Jl' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {F : ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (H : Punctured.IsTurnedEnd l ψ F A Jl)
    (H' : Punctured.IsTurnedEnd l ψ F A' Jl') {a b : ℝ} (hab : a + b = 1) :
    Punctured.IsTurnedEnd l ψ F (fun w => a • A w + b • A' w) Jl :=
  { H with
    tendsto_term := fun s hs => by
      convert ((H.tendsto_term s hs).const_smul a).add ((H'.tendsto_term s hs).const_smul b)
        using 2
      ext v : 1
      simp only [add_apply, smul_apply]
      rw [← add_smul, hab, one_smul] }

/-- **The potentials with given ends are convex.** -/
theorem convex_isRectanglePotential (h : ℝ) (φ : Fin 4 → Fin d → ℝ) :
    Convex ℝ {B | IsRectanglePotential h φ B} := by
  intro B hB B' hB' a b _ _ hab
  obtain ⟨J, hJ⟩ := hB.top
  obtain ⟨J', hJ'⟩ := hB'.top
  obtain ⟨K, hK⟩ := hB.bot
  obtain ⟨K', hK'⟩ := hB'.bot
  refine
    { sq := hB.sq
      start := hB.start
      tamed := hB.tamed
      contDiffOn := hB.contDiffOn
      continuousOn_term := (hB.continuousOn_term.const_smul a).add
        (hB'.continuousOn_term.const_smul b)
      top := ⟨J, isTurnedEnd_combination hJ hJ' hab⟩
      bot := ⟨K, isTurnedEnd_combination hK hK' hab⟩
      corner := fun c => ?_ }
  obtain ⟨L, hL⟩ := hB.corner c
  obtain ⟨L', hL'⟩ := hB'.corner c
  refine ⟨L, ?_⟩
  convert isTurnedEnd_combination hL hL' hab using 1
  funext w
  ext v : 1
  simp [Punctured.cornerPullTerm]

section Banach

variable (W E : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- The bounded forms on a normed space, as functions. -/
def boundedForms : Set (W → ℝ) :=
  range fun ℓ : W →L[ℝ] ℝ => ⇑ℓ

/-- Two Banach spaces realise themselves, with the bounded forms. -/
def banachRealisation : Realisation (⊤ : Submodule ℝ W) (⊤ : Submodule ℝ E) (boundedForms W) W E where
  emb := Submodule.subtype ⊤
  tgt := Submodule.subtype ⊤
  emb_injective := Subtype.val_injective
  tgt_injective := Subtype.val_injective
  denseRange_tgt := Function.Surjective.denseRange fun e => ⟨⟨e, trivial⟩, rfl⟩
  exists_form := by
    rintro _ ⟨ℓ, rfl⟩
    exact ⟨ℓ, fun _ => rfl⟩
  forms_separate u hu := Subtype.ext
    (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun ℓ => hu _ ⟨ℓ, rfl⟩)

variable {W E}

/-- A bounded operator realises itself. -/
theorem banachRealisation_realises (L : W →L[ℝ] E) :
    (banachRealisation W E).Realises L L where
  isLinearMap := ⟨fun u v => L.map_add u.1 v.1, fun c u => L.map_smul c u.1⟩
  mapsTo _ := trivial
  comm _ := rfl
  regular w _ _ := ⟨⟨w, trivial⟩, rfl⟩

end Banach

/-- The borders of the Banach operators on the strip of a rectangle. -/
abbrev RectangleBorder (d : ℕ) (hh : 1 / 5 ≤ h) : Type :=
  Border (RectangleW d hh) (RectangleE d h)

/-- The border `f` frames the operator `L` of Banach spaces. -/
abbrev IsRectangleFraming {hh : 1 / 5 ≤ h} (f : RectangleBorder d hh)
    (L : RectangleW d hh →L[ℝ] RectangleE d h) : Prop :=
  f.IsFraming L ⊤ ⊤ (boundedForms (RectangleW d hh))

/-- An orientation of the normal forms of the height `h` with the ends `φ`. -/
structure IsRectangleModelSign (hh : 1 / 5 ≤ h) (φ : Fin 4 → Fin d → ℝ)
    (sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hh → ℤ) : Prop where
  eq_one_or : ∀ B f, IsRectanglePotential h φ B → IsRectangleFraming f (rectangleModelMap hh B) →
    sgn B f = 1 ∨ sgn B f = -1
  mul_relSign : ∀ B f g, IsRectanglePotential h φ B →
    IsRectangleFraming f (rectangleModelMap hh B) → IsRectangleFraming g (rectangleModelMap hh B) →
    sgn B g = sgn B f * relSign (rectangleModelMap hh B)
      ((⊤ : Submodule ℝ (RectangleW d hh)) : Set (RectangleW d hh))
      (⊤ : Submodule ℝ (RectangleE d h)) (boundedForms (RectangleW d hh)) f g
  transport : ∀ (B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (f g : RectangleBorder d hh)
    (σ : ℤ), (∀ τ ∈ Icc (0 : ℝ) 1, IsRectanglePotential h φ (B τ)) →
    ContinuousOn (fun τ => rectangleModelMap hh (B τ)) (Icc 0 1) →
    IsRectangleFraming f (rectangleModelMap hh (B 0)) →
    IsRectangleFraming g (rectangleModelMap hh (B 1)) →
    TransportSign (fun τ => ⇑(rectangleModelMap hh (B τ)))
      ((⊤ : Submodule ℝ (RectangleW d hh)) : Set (RectangleW d hh))
      (⊤ : Submodule ℝ (RectangleE d h)) (boundedForms (RectangleW d hh)) f g σ →
    sgn (B 1) g = σ * sgn (B 0) f

/-- The sum of two scaled potentials has the sum of the two operators, weighted to one. -/
theorem rectangleModelMap_combination {B' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : IsRectanglePotential h φ B) (hB' : IsRectanglePotential h φ B') (hh : 1 / 5 ≤ h)
    {a b : ℝ} (hab : a + b = 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    rectangleModelMap hh (a • B + b • B') =
      a • rectangleModelMap hh B + b • rectangleModelMap hh B' := by
  have hc : IsRectanglePotential h φ (a • B + b • B') :=
    convex_isRectanglePotential h φ hB hB' ha hb hab
  rw [rectangleModelMap, dif_pos (hc.isPuncturedTerm hh), rectangleModelMap,
    dif_pos (hB.isPuncturedTerm hh), rectangleModelMap, dif_pos (hB'.isPuncturedTerm hh)]
  refine ContinuousLinearMap.ext fun ξ => Lp.ext ?_
  filter_upwards [Punctured.coeFn_puncturedOperator (hc.isPuncturedTerm hh) (isSpaced_pair hh) ξ,
    Punctured.coeFn_puncturedOperator (hB.isPuncturedTerm hh) (isSpaced_pair hh) ξ,
    Punctured.coeFn_puncturedOperator (hB'.isPuncturedTerm hh) (isSpaced_pair hh) ξ,
    Lp.coeFn_add (a • Punctured.puncturedOperator (hB.isPuncturedTerm hh) (isSpaced_pair hh) ξ)
      (b • Punctured.puncturedOperator (hB'.isPuncturedTerm hh) (isSpaced_pair hh) ξ),
    Lp.coeFn_smul a (Punctured.puncturedOperator (hB.isPuncturedTerm hh) (isSpaced_pair hh) ξ),
    Lp.coeFn_smul b (Punctured.puncturedOperator (hB'.isPuncturedTerm hh) (isSpaced_pair hh) ξ)]
    with x h₁ h₂ h₃ h₄ h₅ h₆
  simp only [add_apply, smul_apply]
  refine h₁.trans (Eq.trans ?_ h₄.symm)
  rw [Pi.add_apply]
  refine Eq.trans ?_ (congrArg₂ (· + ·) h₅ h₆).symm
  refine Eq.trans ?_ (congrArg₂ (fun u v => a • u + b • v) h₂ h₃).symm
  simp only [Pi.smul_apply, add_apply, smul_apply, smul_add, smul_smul]
  obtain rfl : b = 1 - a := by linarith
  module

/-- **An orientation of the normal forms** of each height and generic ends. -/
theorem exists_rectangleModelSign (hh : 1 / 5 ≤ h) (hφ : IsGenericEnds φ) :
    ∃ sgn, IsRectangleModelSign hh φ sgn := by
  have hconv : Convex ℝ (rectangleModelMap hh '' {B | IsRectanglePotential h φ B}) := by
    rintro _ ⟨B, hB, rfl⟩ _ ⟨B', hB', rfl⟩ a b ha hb hab
    exact ⟨a • B + b • B', convex_isRectanglePotential h φ hB hB' ha hb hab,
      rectangleModelMap_combination hB hB' hh hab ha hb⟩
  have : CompleteSpace (RectangleW d hh) :=
    (Punctured.isClosed_puncturedSpace (isSpaced_pair hh) (isClosed_stripBoundarySpace
      (by norm_num) (by norm_num) (fun _ => (CR.realSubspace d).closed_of_finiteDimensional)
      fun _ => (CR.realSubspace d).closed_of_finiteDimensional)).completeSpace_coe
  obtain ⟨sgn, h₁, h₂, h₃⟩ := FarFloer.Signs.exists_orientation_of_convex
    (R := banachRealisation (RectangleW d hh) (RectangleE d h))
    (K := {B | IsRectanglePotential h φ B}) (D := fun B => ⇑(rectangleModelMap hh B))
    (L := rectangleModelMap hh) (fun B _ => banachRealisation_realises _)
    (fun B hB => (IsRectanglePotential.isFredholm_index hB hφ hh).1) hconv
  exact ⟨sgn, ⟨fun B f hB hf => h₁ B f hB hf, fun B f g hB hf hg => h₂ B f g hB hf hg,
    fun B f g σ hB hc hf hg hσ => h₃ B f g σ hB hc hf hg hσ⟩⟩

end FloerTheory.RectangleSigns

end
