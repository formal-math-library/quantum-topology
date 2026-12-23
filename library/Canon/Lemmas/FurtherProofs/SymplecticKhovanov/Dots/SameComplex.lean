/-
Isomorphic complexes with dots.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.GeneratorSigns
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.CarriedDots
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Pairs

/-!
# Isomorphic complexes with dots

Two pairs of subsets have the same cohomology with dots, if for every system of orientations of the
first there is one of the second with an isomorphic complex, and the isomorphism commutes with the
dots for almost all values.

## Main definitions

* `SeidelSmith.DottedSpace.shift V s`: the space `V` with its degrees moved by `s`.
* `SeidelSmith.SameComplex`: the complexes with dots are isomorphic.

## Main results

* `SeidelSmith.HasDots.of_sameComplex`: the cohomology is the same.
* `SeidelSmith.SameComplex.of_equiv`: a bijection of the common points with equal numbers of discs.
* `SeidelSmith.SameComplex.of_differsAtGenerators`: signs of the common points.
-/

open Set HeegaardFloer FloerAnalysis.Orientation MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

attribute [local instance] DottedSpace.addCommGroup DottedSpace.module

variable {F : Type} [Field F]

namespace DottedSpace

/-- The space with its degrees moved by `s`. -/
def shift (V : DottedSpace F) (s : ℤ) : DottedSpace F where
  carrier := V.carrier
  part k := V.part (k - s)
  dot := V.dot
  isInternal := by
    have h := V.isInternal
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h ⊢
    exact ⟨h.1.comp (sub_left_injective (b := s)), (Equiv.subRight s).iSup_comp.trans h.2⟩
  dot_mem p k x h := by
    rw [add_sub_right_comm]
    exact V.dot_mem p h

theorem isSame_shift (V : DottedSpace F) (s : ℤ) : V.IsSame (V.shift s) s :=
  ⟨.refl F _, fun k x hx => by
    show x ∈ V.part (k + s - s)
    rwa [add_sub_cancel_right], fun _ _ => rfl⟩

theorem shift_zero (V : DottedSpace F) : V.shift 0 = V := by
  simp [shift]

end DottedSpace

variable {d d' d'' m : ℕ} {X X' X'' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [TopologicalSpace X'] [ChartedSpace (Fin d' → ℂ) X']
  [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ X'] [TopologicalSpace X''] [ChartedSpace (Fin d'' → ℂ) X'']
  [IsManifold 𝓘(ℝ, Fin d'' → ℂ) ∞ X''] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X'} {J'' : EndomorphismPath 𝓘(ℝ, Fin d'' → ℂ) X''}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X')}
  {𝒥'' : Set (EndomorphismPath 𝓘(ℝ, Fin d'' → ℂ) X'')} {Tα Tβ : Set X} {Tα' Tβ' : Set X'}
  {Tα'' Tβ'' : Set X''} {deg : X → ℤ} {deg' : X' → ℤ} {deg'' : X'' → ℤ}
  {h : Fin m → PointCondition d X} {h' : Fin m → PointCondition d' X'}
  {h'' : Fin m → PointCondition d'' X''} {s t : ℤ}

/-- The signed complexes of two pairs of subsets for the systems of orientations `o` and `o'` are
isomorphic, with the dots of conditions for almost all values.  The degrees of the first are greater
by `s`. -/
def SameComplex (F : Type) [Field F] (o : CoherentOrientation 𝒥 Tα Tβ)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (deg : X → ℤ) (h : Fin m → PointCondition d X)
    (o' : CoherentOrientation 𝒥' Tα' Tβ') (J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X')
    (deg' : X' → ℤ) (h' : Fin m → PointCondition d' X') (s : ℤ) : Prop :=
  ∃ e : (↥(Tα ∩ Tβ) →₀ F) ≃ₗ[F] (↥(Tα' ∩ Tβ') →₀ F),
    (∀ v, e (signedDifferential F o J v) = signedDifferential F o' J' (e v)) ∧
    (∀ k v, e v ∈ Finsupp.supported F F {x : ↥(Tα' ∩ Tβ') | deg' x = k} ↔
      v ∈ Finsupp.supported F F {x : ↥(Tα ∩ Tβ) | deg x = k + s}) ∧
    ∀ k, ∀ᵐ c : ℂ, ∀ v, e ((h k).dot F o J c v) = (h' k).dot F o' J' c (e v)

namespace SameComplex

variable {o : CoherentOrientation 𝒥 Tα Tβ} {o' : CoherentOrientation 𝒥' Tα' Tβ'}
  {o'' : CoherentOrientation 𝒥'' Tα'' Tβ''}

theorem symm (H : SameComplex F o J deg h o' J' deg' h' s) :
    SameComplex F o' J' deg' h' o J deg h (-s) := by
  obtain ⟨e, hd, hk, hh⟩ := H
  refine ⟨e.symm, fun v => ?_, fun k v => ?_, fun k => (hh k).mono fun c hc v => ?_⟩
  · rw [e.symm_apply_eq, hd, e.apply_symm_apply]
  · have h1 := hk (k + -s) (e.symm v)
    rw [e.apply_symm_apply, neg_add_cancel_right] at h1
    exact h1.symm
  · rw [e.symm_apply_eq, hc, e.apply_symm_apply]

theorem trans (H : SameComplex F o J deg h o' J' deg' h' s)
    (H' : SameComplex F o' J' deg' h' o'' J'' deg'' h'' t) :
    SameComplex F o J deg h o'' J'' deg'' h'' (t + s) := by
  obtain ⟨e, hd, hk, hh⟩ := H
  obtain ⟨e', hd', hk', hh'⟩ := H'
  refine ⟨e.trans e', fun v => ?_, fun k v => ?_, fun k => ?_⟩
  · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hd, hd']
  · rw [LinearEquiv.trans_apply, hk', hk, add_assoc]
  · filter_upwards [hh k, hh' k] with c hc hc' v
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hc, hc']

/-- **A bijection of the common points** with equal numbers of discs and degrees. -/
theorem of_equiv (σ : ↥(Tα ∩ Tβ) ≃ ↥(Tα' ∩ Tβ'))
    (hd : ∀ x y, o.signedCount J x y (fun _ => True) =
      o'.signedCount J' (σ x) (σ y) (fun _ => True))
    (hdeg : ∀ x : ↥(Tα ∩ Tβ), deg x = deg' (σ x) + s)
    (hh : ∀ k, ∀ᵐ c : ℂ, ∀ x y,
      (h k).dotCount o J c x y = (h' k).dotCount o' J' c (σ x) (σ y)) :
    SameComplex F o J deg h o' J' deg' h' s := by
  refine ⟨Finsupp.domLCongr σ, fun v => ?_, fun k v => ?_, fun k => (hh k).mono fun c hc v => ?_⟩
  · exact (linearCombination_domLCongr σ (n := fun x y => (o.signedCount J x y (fun _ => True) : F))
      (n' := fun x y => (o'.signedCount J' x y (fun _ => True) : F))
      (fun x y => congrArg Int.cast (hd x y).symm) v).symm
  · rw [Finsupp.mem_supported', Finsupp.mem_supported', ← σ.forall_congr_right]
    refine forall_congr' fun x => ?_
    rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
      σ.symm_apply_apply]
    exact imp_congr_left (not_congr (by rw [mem_ofPred, mem_ofPred, hdeg, add_left_inj]))
  · exact (linearCombination_domLCongr σ (n := fun x y => ((h k).dotCount o J c x y : F))
      (n' := fun x y => ((h' k).dotCount o' J' c x y : F))
      (fun x y => congrArg Int.cast (hc x y).symm) v).symm

/-- **Signs of the common points** do not change the complex. -/
theorem of_differsAtGenerators {o₁ : CoherentOrientation 𝒥 Tα Tβ} {f : ↥(Tα ∩ Tβ) → ℤˣ}
    (ho : DiffersAtGenerators o o₁ f) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) :
    SameComplex F o J deg h o₁ J deg h 0 := by
  obtain ⟨e, he⟩ := exists_equiv_mul_sign F f
  refine ⟨e, fun v => (countMap_mul_sign he (fun x y => ho.signedCount_eq J x y _) v).symm,
    fun k v => ?_, fun k => .of_forall fun c v =>
      (countMap_mul_sign he (fun x y => (h k).dotCount_eq_of_differsAtGenerators ho hJ c x y)
        v).symm⟩
  have h1 (x : ↥(Tα ∩ Tβ)) : e v x = 0 ↔ v x = 0 := by
    rcases Int.units_eq_one_or (f x) with h | h <;> simp [he, h]
  simp only [Finsupp.mem_supported', h1, add_zero]

end SameComplex

/-- **The cohomology of isomorphic complexes.**  If for every system of orientations of `Tα`, `Tβ`
there is one of `Tα'`, `Tβ'` with an isomorphic complex, the cohomology with dots is the same. -/
theorem HasDots.of_sameComplex {V : DottedSpace F} (hV : HasDots F J' Tα' Tβ' deg' h' V)
    (hne : Nonempty (CoherentOrientation {J} Tα Tβ))
    (H : ∀ o : CoherentOrientation {J} Tα Tβ, ∃ o' : CoherentOrientation {J'} Tα' Tβ',
      SameComplex F o J deg h o' J' deg' h' s) :
    HasDots F J Tα Tβ deg h (V.shift s) := by
  refine ⟨hne, fun o => ?_, hV.dot_eq_zero⟩
  obtain ⟨o', e, hd, hk, hh⟩ := H o
  obtain ⟨q, hq, hX⟩ := hV.exists_isClassMap o'
  have h0 : ∀ z, signedDifferential F o J z = 0 ↔ signedDifferential F o' J' (e z) = 0 := fun z =>
    by rw [← hd, e.map_eq_zero_iff]
  have hr : ∀ z, e z ∈ LinearMap.range (signedDifferential F o' J') ↔
      z ∈ LinearMap.range (signedDifferential F o J) := fun z => by
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨e.symm w, e.injective (by rw [hd, e.apply_symm_apply, hw])⟩
    · rintro ⟨w, rfl⟩
      exact ⟨e w, (hd w).symm⟩
  refine ⟨q ∘ₗ e.toLinearMap, ⟨fun k v => (hq.mem_part_iff (k - s) v).trans ?_, fun z hz =>
    (hq.eq_zero_iff (e z) ((h0 z).1 hz)).trans (hr z)⟩, fun k => ?_⟩
  · constructor
    · rintro ⟨z, hz, hz0, rfl⟩
      refine ⟨e.symm z, ?_, (h0 _).2 (by rwa [e.apply_symm_apply]),
        congrArg q (e.apply_symm_apply z)⟩
      have h1 := (hk (k - s) (e.symm z)).1 (by rwa [e.apply_symm_apply])
      rwa [sub_add_cancel] at h1
    · rintro ⟨z, hz, hz0, rfl⟩
      exact ⟨e z, (hk (k - s) z).2 (by rwa [sub_add_cancel]), (h0 z).1 hz0, rfl⟩
  · filter_upwards [hh k, hX k] with c hc hXc z hz
    obtain ⟨h1, h2⟩ := hXc (e z) ((h0 z).1 hz)
    exact ⟨(h0 _).2 (by rwa [hc]), (congrArg q (hc z)).trans h2⟩

end SeidelSmith
