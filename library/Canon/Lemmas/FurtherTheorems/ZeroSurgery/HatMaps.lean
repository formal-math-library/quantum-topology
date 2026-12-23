/-
Dimensions of hat homology of complexes given by counts.
-/
import Canon.Lemmas.FloerAnalysis.ALG.MinusEquivalence
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Algebra
import Canon.Lemmas.KnotFloer.SurgeryFormula.SquareClass

/-!
# Dimensions of hat homology

Counts that commute with two differentials in multiplicity zero and are bijective on hat homology
give hat complexes with homology of one dimension, and so do their parts in classes of generators
that all counts keep.

## Main results

* `FurtherTheorems.ZeroSurgery.finrank_eq_of_isHatBijective`: the dimensions agree.
* `FurtherTheorems.ZeroSurgery.finrank_class_eq`: the same in a class, compared with the constant part
  of a differential over `F₂[U]`.
-/

open HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels FloerAnalysis.Surgery
  KnotFloer.SurgeryFormula Finsupp Module

noncomputable section

namespace FurtherTheorems.ZeroSurgery

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
private abbrev FU : Type := MvPolynomial (Fin 1) (ZMod 2)

/-- **Counts that are bijective on hat homology preserve its dimension.** -/
theorem finrank_eq_of_isHatBijective {X Y : Type*} [Finite X] [Finite Y]
    {c : X → X → ℤ → ZMod 2} {c' : Y → Y → ℤ → ZMod 2} {f : X → Y → ℤ → ZMod 2}
    (hcomm : ∀ x y, convolve f c' x y 0 = convolve c f x y 0) (h : IsHatBijective c c' f) :
    finrank (ZMod 2) (differentialHomology (Plus.hatMap c)) =
      finrank (ZMod 2) (differentialHomology (Plus.hatMap c')) := by
  have hf : Plus.hatMap f ∘ₗ Plus.hatMap c = Plus.hatMap c' ∘ₗ Plus.hatMap f :=
    LinearMap.ext fun v => by
      obtain ⟨u, rfl⟩ := (Plus.hatEquiv X).surjective v
      simp only [LinearMap.comp_apply, Plus.hatMap_hatEquiv, levelMap_hat_comm hcomm]
  refine (LinearEquiv.ofBijective (homologyMap (Plus.hatMap f) hf)
    ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun b => ?_⟩).finrank_eq
  · obtain ⟨⟨v, hv⟩, rfl⟩ := homologyMk_surjective _ a
    obtain ⟨u, rfl⟩ := (Plus.hatEquiv X).surjective v
    rw [homologyMap_homologyMk, homologyMk_eq_zero_iff] at ha
    obtain ⟨w, hw⟩ := ha
    obtain ⟨w, rfl⟩ := (Plus.hatEquiv Y).surjective w
    simp only [Plus.hatMap_hatEquiv] at hw
    obtain ⟨z, hz⟩ := h.1 u (by simpa [Plus.hatMap_hatEquiv] using hv)
      ⟨w, (Plus.hatEquiv Y).injective hw⟩
    exact homologyMk_eq_zero_iff.2 ⟨Plus.hatEquiv X z, by rw [Plus.hatMap_hatEquiv, hz]⟩
  · obtain ⟨⟨w, hw⟩, rfl⟩ := homologyMk_surjective _ b
    obtain ⟨w, rfl⟩ := (Plus.hatEquiv Y).surjective w
    obtain ⟨v, hv, z, hz⟩ := h.2 w (by simpa [Plus.hatMap_hatEquiv] using hw)
    refine ⟨homologyMk _ ⟨Plus.hatEquiv X v, by
      rw [LinearMap.mem_ker, Plus.hatMap_hatEquiv, hv, map_zero]⟩, ?_⟩
    rw [homologyMap_homologyMk, homologyMk_eq_iff]
    exact ⟨Plus.hatEquiv Y z, by simp only [Plus.hatMap_hatEquiv, hz, map_sub]⟩

/-- **The dimension of a class** that all counts keep, when those of the second differential in
the class are the constant part of `δ`. -/
theorem finrank_class_eq {X Y L L' : Type*} [Finite X] [Finite Y] {lab : X → L} {lab' : Y → L'}
    {l : L} {t : L'} {c : X → X → ℤ → ZMod 2} {c' : Y → Y → ℤ → ZMod 2} {f : X → Y → ℤ → ZMod 2}
    (hcomm : ∀ x y, convolve f c' x y 0 = convolve c f x y 0) (h : IsHatBijective c c' f)
    (hc : ∀ x x' j, c x x' j ≠ 0 → lab x = lab x')
    (hc' : ∀ y y' j, c' y y' j ≠ 0 → lab' y = lab' y')
    (hf : ∀ x y j, f x y j ≠ 0 → (lab x = l ↔ lab' y = t))
    {δ : ({y // lab' y = t} →₀ FU) →ₗ[FU] ({y // lab' y = t} →₀ FU)}
    (hδ : ∀ y y' : {y // lab' y = t}, c' y.1 y'.1 0 = (δ (single y 1) y').coeff (single 0 0)) :
    finrank (ZMod 2) (differentialHomology
        (Plus.hatMap fun x x' : {x // lab x = l} => c x.1 x'.1)) =
      finrank (ZMod 2) (differentialHomology (constantPart δ)) := by
  have kc : KeepsClass (fun x : {x // lab x = l} => x.1) (fun x : {x // lab x = l} => x.1) c :=
    fun x y j hj => ⟨⟨y, (hc _ _ j hj).symm.trans x.2⟩, rfl⟩
  have kc' : KeepsClass (fun y : {y // lab' y = t} => y.1) (fun y : {y // lab' y = t} => y.1) c' :=
    fun x y j hj => ⟨⟨y, (hc' _ _ j hj).symm.trans x.2⟩, rfl⟩
  have kf : KeepsClass (fun x : {x // lab x = l} => x.1) (fun y : {y // lab' y = t} => y.1) f :=
    fun x y j hj => ⟨⟨y, (hf _ _ j hj).1 x.2⟩, rfl⟩
  refine (finrank_eq_of_isHatBijective (fun x y => ?_)
    (isHatBijective_comapCoeff Subtype.val_injective Subtype.val_injective h kc kc' kf
      (fun x y j hj => ⟨⟨y, (hc _ _ j hj).trans x.2⟩, rfl⟩)
      (fun x y j hj => ⟨⟨y, (hc' _ _ j hj).trans x.2⟩, rfl⟩)
      fun y x j hj => ⟨⟨x, (hf _ _ j hj).2 y.2⟩, rfl⟩)).trans ?_
  · rw [convolve_comapCoeff Subtype.val_injective _ kf,
      convolve_comapCoeff Subtype.val_injective _ kc]
    exact hcomm _ _
  have e : Plus.hatMap (comapCoeff (fun y : {y // lab' y = t} => y.1)
      (fun y : {y // lab' y = t} => y.1) c') = constantPart δ :=
    lhom_ext' fun y => LinearMap.ext_ring (Finsupp.ext fun y' => by
      rw [Plus.hatMap, levelMap_hat_cut, ← Plus.hatMap]
      simp only [LinearMap.comp_apply, lsingle_apply, constantPart_single]
      rw [Plus.hatMap_single (cut_neg _), if_neg (lt_irrefl 0)]
      simp only [comapCoeff, hδ, constantTerms, Finsupp.mapRange.addMonoidHom_apply,
        mapRange_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        MvPolynomial.constantCoeff_eq, single_zero])
  rw [e]

end FurtherTheorems.ZeroSurgery

end
