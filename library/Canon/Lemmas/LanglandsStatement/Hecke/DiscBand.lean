import Canon.Lemmas.LanglandsStatement.Hecke.AffineOpenQuotient
import Canon.Lemmas.LanglandsStatement.Hecke.BandCharts
import Canon.Lemmas.LanglandsStatement.Hecke.BandIdealLocal
import Canon.Lemmas.LanglandsStatement.Hecke.PuncturedAt

/-!
# The affine disc is a band

For a tuple of points of a curve with values in `R` the ideal of the graphs in the functions on
their affine disc is a band ideal over `R`, the functions on the punctured disc being those off
the divisor.

## Main definitions

* `ClassicalLanglands.discParamMap`: the parameters as functions on the disc.

## Main results

* `ClassicalLanglands.IsDiscInclusion.isAffineOpen_puncturedDisc`
* `ClassicalLanglands.IsDiscInclusion.isBandIdeal`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open BeilinsonDrinfeldGrassmannian (IsBandIdeal IsBandDivisor IsPowerCompletion)
open TopologicalSpace (Opens)

namespace BeilinsonDrinfeldGrassmannian

/-- Completion along an equation does not depend on the name of the algebra completed. -/
theorem IsPowerCompletion.of_ringEquiv {A B T : Type*} [CommRing A] [CommRing B] [CommRing T]
    [Algebra A T] [Algebra B T] (φ : A ≃+* B) {f : A}
    (hφ : ∀ a, algebraMap B T (φ a) = algebraMap A T a) (h : IsPowerCompletion (φ f) T) :
    IsPowerCompletion f T where
  regular t := by rw [← hφ]; exact h.regular t
  surjective e t := by
    obtain ⟨b, hb⟩ := h.surjective e t
    exact ⟨φ.symm b, by rwa [← hφ, ← hφ, φ.apply_symm_apply]⟩
  dvd e a ha := by
    rw [← hφ, ← hφ] at ha
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (h.dvd e _ ha)
    exact Ideal.mem_span_singleton'.2 ⟨φ.symm c, φ.injective (by
      rw [map_mul, map_pow, φ.apply_symm_apply, hc])⟩

end BeilinsonDrinfeldGrassmannian

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- An affine chart is the spectrum of the functions on its range, and an equation of an ideal
on it is one there. -/
theorem exists_ringEquiv_opensRange {Y : Scheme.{u}} {A : CommRingCat.{u}} (c : Spec A ⟶ Y)
    [IsOpenImmersion c] :
    ∃ φ : A ≃+* Γ(Y, c.opensRange),
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ c = (isAffineOpen_opensRange c).fromSpec ∧
      ∀ (I : Y.IdealSheafData) (f : A), (I.comap c).ideal ⟨⊤, isAffineOpen_top (Spec A)⟩ =
        (Ideal.span {f}).map (Scheme.ΓSpecIso A).inv.hom →
          I.ideal ⟨c.opensRange, isAffineOpen_opensRange c⟩ = Ideal.span {φ f} := by
  let W : Y.affineOpens := ⟨c.opensRange, isAffineOpen_opensRange c⟩
  have hC : ⊤ ≤ c ⁻¹ᵁ W.1 := fun p _ => ⟨p, rfl⟩
  have : IsIso (c.appLE W.1 ⊤ hC) := by
    have : IsIso (c.app W.1) := Scheme.Hom.isIso_app c W.1 le_rfl
    have : IsIso (homOfLE hC) := ⟨homOfLE le_top, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    rw [Scheme.Hom.appLE]
    infer_instance
  let u := c.appLE W.1 ⊤ hC ≫ (Scheme.ΓSpecIso A).hom
  let ψ := (asIso u).commRingCatIsoToRingEquiv
  refine ⟨ψ.symm, ?_, fun I f h => ?_⟩
  · have hu : Spec.map u ≫ W.2.fromSpec = c := by
      rw [Spec.map_comp, Category.assoc, W.2.SpecMap_appLE_fromSpec c (isAffineOpen_top _) hC,
        IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Category.assoc, ← Spec.map_comp,
        Iso.inv_hom_id, Spec.map_id, Category.id_comp]
    have hinv : Spec.map (asIso u).inv ≫ Spec.map u = 𝟙 _ :=
      (Spec.map_comp _ _).symm.trans
        ((congrArg Spec.map (asIso u).hom_inv_id).trans (Spec.map_id _))
    calc Spec.map (asIso u).inv ≫ c = (Spec.map (asIso u).inv ≫ Spec.map u) ≫ W.2.fromSpec := by
          rw [Category.assoc, hu]
      _ = W.2.fromSpec := by rw [hinv, Category.id_comp]
  · rw [ideal_comap_eq_map _ _ W ⟨⊤, isAffineOpen_top _⟩ hC] at h
    have h' := congrArg (Ideal.map (Scheme.ΓSpecIso A).hom.hom) h
    rw [Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp,
      Iso.inv_hom_id, CommRingCat.hom_id, Ideal.map_id] at h'
    have h'' : (I.ideal W).map (ψ : Γ(Y, W.1) →+* A) = Ideal.span {f} := h'
    refine Eq.trans ?_ ((congrArg (Ideal.map (ψ.symm : A →+* Γ(Y, W.1))) h'').trans
      ((Ideal.map_span _ _).trans (congrArg Ideal.span (Set.image_singleton ..))))
    exact (Ideal.map_of_equiv ψ).symm

end AlgebraicGeometry.Scheme.IdealSheafData

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {I : Type u}
  [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  (i : Spec (discRing x) ⟶ pullback X.hom ((Spec (.of R)).asOver (Spec (.of k))).hom)

/-- The parameters as functions on the disc. -/
def discParamMap : R →+* discRing x :=
  (Spec.preimage (R := .of R) (i ≫ pullback.snd X.hom _)).hom

/-- The disc lies over the parameters by their functions on it. -/
theorem SpecMap_discParamMap :
    Spec.map (CommRingCat.ofHom (discParamMap i)) = i ≫ pullback.snd X.hom _ :=
  Spec.map_preimage _

variable {i} [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] (hi : IsDiscInclusion x i)
include hi

/-- The punctured disc is affine. -/
theorem IsDiscInclusion.isAffineOpen_puncturedDisc :
    IsAffineOpen (show (Spec (discRing x)).Opens from puncturedDisc x) := by
  have h : puncturedAt x (Set.range (id : I → I)) = puncturedDisc x :=
    (hi.preimage_graphsComplementOpens id).symm.trans hi.preimage_compl_support
  exact h ▸ hi.isAffineOpen_puncturedAt _

/-- Only zero is annihilated by the ideal of the graphs. -/
theorem IsDiscInclusion.eq_zero_of_forall_mem_discKer_mul {s : discRing x}
    (hs : ∀ a ∈ discKer x 0, a * s = 0) : s = 0 := by
  have hinj : Function.Injective (Scheme.ΓSpecIso (discRing x)).inv :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (discRing x)).inv).1
  refine hinj ((hi.eq_zero_of_forall_mul_eq_zero (exists_regular_equation x)
    fun a ha => ?_).trans (map_zero _).symm)
  have hcancel : (Scheme.ΓSpecIso (discRing x)).inv ((Scheme.ΓSpecIso (discRing x)).hom a) = a :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso (discRing x)).hom_inv_id) a
  rw [← hcancel, ← map_mul, hs _ (hi.map_ideal_comap.le (Ideal.mem_map_of_mem _ ha)), map_zero]

/-- A function on the disc vanishing on the punctured disc is zero. -/
theorem IsDiscInclusion.injective_toPuncturedDisc :
    Function.Injective (algebraMap (discRing x)
      Γ(Spec (discRing x), show (Spec (discRing x)).Opens from puncturedDisc x)) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  have hrad : discKer x 0 ≤ (Submodule.annihilator (Ideal.span {s})).radical := fun b hb => by
    obtain ⟨D, hD⟩ : ∃ D : (Spec (discRing x)).Opens,
      D = (PrimeSpectrum.basicOpen b : (Spec (discRing x)).Opens) := ⟨_, rfl⟩
    have : IsLocalization.Away b Γ(Spec (discRing x), D) := by
      subst hD
      infer_instance
    have hle : D ≤ (show (Spec (discRing x)).Opens from puncturedDisc x) :=
      hD.le.trans fun p hp h => hp (h hb)
    have h0 := congrArg ((Spec (discRing x)).presheaf.map (homOfLE hle).op) hs
    rw [IsAffineOpen.map_algebraMap_Spec hle, map_zero] at h0
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers b) _ s).1 h0
    exact ⟨m, (Submodule.mem_annihilator_span_singleton s _).2 hm⟩
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (fg_discKer_zero x)
  suffices ∀ (N : ℕ) (t : discRing x), (∀ a ∈ discKer x 0 ^ N, a * t = 0) → t = 0 from
    this N s fun a ha => (Submodule.mem_annihilator_span_singleton s a).1 (hN ha)
  intro N
  induction N with
  | zero => intro t ht; simpa using ht 1 (by simp)
  | succ N ih =>
    intro t ht
    refine ih t fun a ha => hi.eq_zero_of_forall_mem_discKer_mul fun b hb => ?_
    rw [← mul_assoc]
    exact ht _ (by rw [pow_succ']; exact Ideal.mul_mem_mul hb ha)

/-- Locally on the parameters the graphs lie in an affine open of the disc on which their ideal
is generated by a band divisor. -/
theorem IsDiscInclusion.exists_band_cover :
    ∃ (N : ℕ) (g : Fin N → R), Ideal.span (Set.range g) = ⊤ ∧
      ∀ j, ∃ (V : (Spec (discRing x)).Opens)
        (ρ : Localization.Away (g j) →+* Γ(Spec (discRing x), V))
        (f : Γ(Spec (discRing x), V)), IsAffineOpen V ∧
        ρ.comp (algebraMap R (Localization.Away (g j))) =
          (algebraMap (discRing x) Γ(Spec (discRing x), V)).comp (discParamMap i) ∧
        (∀ p : Spec (discRing x), discKer x 0 ≤ p.asIdeal →
          discParamMap i (g j) ∉ p.asIdeal → p ∈ V) ∧
        (discKer x 0).map (algebraMap (discRing x) Γ(Spec (discRing x), V)) = Ideal.span {f} ∧
        (letI := ρ.toAlgebra; IsBandDivisor (Localization.Away (g j)) f) := by
  obtain ⟨N, g, hg, hc⟩ := exists_band_charts x
  refine ⟨N, g, hg, fun j => ?_⟩
  obtain ⟨A, _, _, f, c, _, hband, hsnd, hsupp, hideal⟩ := hc j
  obtain ⟨φ, hφc, hφI⟩ := Scheme.IdealSheafData.exists_ringEquiv_opensRange c
  let W : (pullback X.hom ((Spec (.of R)).asOver (Spec (.of k))).hom).affineOpens :=
    ⟨c.opensRange, isAffineOpen_opensRange c⟩
  have := isSeparated_pullback (X := X) (S := (Spec (.of R)).asOver (Spec (.of k)))
  have : IsAffineHom i :=
    MorphismProperty.of_postcomp (W' := @IsSeparated) _ i (terminal.from _) inferInstance
      inferInstance
  have hV : IsAffineOpen (i ⁻¹ᵁ W.1) := W.2.preimage i
  let ψ : A →+* Γ(Spec (discRing x), i ⁻¹ᵁ W.1) := (i.app W.1).hom.comp φ.toRingHom
  have hWI : (graphsIdeal x).ideal W = Ideal.span {φ f} := hφI _ _ hideal
  refine ⟨i ⁻¹ᵁ W.1, ψ.comp (algebraMap _ _), i.app W.1 (φ f), hV, ?_, fun p hp hgp => ?_, ?_, ?_⟩
  · have h : CommRingCat.ofHom (algebraMap R (Localization.Away (g j))) ≫
        CommRingCat.ofHom (algebraMap (Localization.Away (g j)) A) ≫
          CommRingCat.ofHom φ.toRingHom ≫ i.app W.1 =
        CommRingCat.ofHom (discParamMap i) ≫
          CommRingCat.ofHom (algebraMap (discRing x) Γ(Spec (discRing x), i ⁻¹ᵁ W.1)) := by
      apply Spec.map_injective
      simp only [Spec.map_comp, SpecMap_discParamMap, Category.assoc]
      rw [← hV.fromSpec_eq_SpecMap_algebraMap, ← Spec.map_comp,
        show Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (g j))) ≫
          CommRingCat.ofHom (algebraMap (Localization.Away (g j)) A)) = _ from hsnd.symm,
        Scheme.Hom.app_eq_appLE]
      refine (congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hφc))).trans ?_
      exact IsAffineOpen.SpecMap_appLE_fromSpec_assoc i W.2 hV le_rfl _
    exact congrArg CommRingCat.Hom.hom h
  · have hs : i p ∈ (graphsIdeal x).support := by
      by_contra h
      exact (show p ∈ (show (Spec (discRing x)).Opens from puncturedDisc x) from
        hi.preimage_compl_support.le h) hp
    refine hsupp _ hs fun hmem => hgp ?_
    rw [← Scheme.Hom.comp_apply, ← SpecMap_discParamMap i] at hmem
    exact hmem
  · have e : (algebraMap (discRing x) Γ(Spec (discRing x), i ⁻¹ᵁ W.1)).comp
          (Scheme.ΓSpecIso (discRing x)).hom.hom =
        ((Spec (discRing x)).presheaf.map (homOfLE le_top).op).hom := by
      rw [IsAffineOpen.algebraMap_Spec_obj, ← CommRingCat.hom_comp, Iso.hom_inv_id_assoc]
    rw [← hi.map_ideal_comap, Ideal.map_map, e]
    refine (Scheme.IdealSheafData.map_ideal _ (U := ⟨_, hV⟩)
      (V := ⟨⊤, isAffineOpen_top (Spec (discRing x))⟩) (fun _ _ => trivial)).trans ?_
    rw [Scheme.IdealSheafData.ideal_comap_eq_map _ _ W ⟨_, hV⟩ le_rfl, hWI,
      ← Scheme.Hom.app_eq_appLE, Ideal.map_span, Set.image_singleton]
  · let _ := ψ.toAlgebra
    let _ := (i.app W.1).hom.toAlgebra
    let _ := (ψ.comp (algebraMap (Localization.Away (g j)) A)).toAlgebra
    have : IsScalarTower (Localization.Away (g j)) A Γ(Spec (discRing x), i ⁻¹ᵁ W.1) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact IsBandDivisor.of_completion (S := A) hband
      ((hi.isPowerCompletion_app W hV hWI (exists_regular_equation x)).of_ringEquiv
        φ fun a => rfl)

/-- **The ideal of the graphs in the disc is a band ideal over the parameters.** -/
theorem IsDiscInclusion.isBandIdeal :
    let _ := (discParamMap i).toAlgebra
    IsBandIdeal R Γ(Spec (discRing x), show (Spec (discRing x)).Opens from puncturedDisc x)
      (discKer x 0) := by
  let _ := (discParamMap i).toAlgebra
  set U : (Spec (discRing x)).Opens := show (Spec (discRing x)).Opens from puncturedDisc x
  have hUi : ∀ p : Spec (discRing x), p ∈ U ↔ ¬discKer x 0 ≤ p.asIdeal := fun p => Iff.rfl
  have hU : IsAffineOpen U := hi.isAffineOpen_puncturedDisc
  obtain ⟨N, g₀, hg₀, hc⟩ := hi.exists_band_cover
  choose V₀ ρ₀ f₀ hV₀ hρ₀ hmem₀ hf₀ hband₀ using hc
  let g : ULift.{u} (Fin N) → R := fun j => g₀ j.down
  have hg : Ideal.span (Set.range g) = ⊤ := by
    rw [show Set.range g = Set.range g₀ from ULift.down_surjective.range_comp g₀, hg₀]
  let V : ULift.{u} (Fin N) → (Spec (discRing x)).Opens := fun j => V₀ j.down
  let ρ : ∀ j, Localization.Away (g j) →+* Γ(Spec (discRing x), V j) := fun j => ρ₀ j.down
  have hV : ∀ j, IsAffineOpen (V j) := fun j => hV₀ j.down
  have hρ : ∀ j, (ρ j).comp (algebraMap R (Localization.Away (g j))) =
      (algebraMap (discRing x) Γ(Spec (discRing x), V j)).comp (discParamMap i) := fun j =>
    hρ₀ j.down
  let _ : ∀ j, Algebra (Localization.Away (g j)) Γ(Spec (discRing x), V j) := fun j =>
    (ρ j).toAlgebra
  let _ : ∀ j, Algebra R Γ(Spec (discRing x), V j) := fun j =>
    ((algebraMap (discRing x) Γ(Spec (discRing x), V j)).comp (discParamMap i)).toAlgebra
  have : ∀ j, IsScalarTower R (discRing x) Γ(Spec (discRing x), V j) := fun j =>
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : ∀ j, IsScalarTower R (Localization.Away (g j)) Γ(Spec (discRing x), V j) := fun j =>
    IsScalarTower.of_algebraMap_eq fun r => (DFunLike.congr_fun (hρ j) r).symm
  have : ∀ j, Module.Flat (discRing x) Γ(Spec (discRing x), V j) := fun j =>
    (hV j).flat_algebraMap
  have hmem' : ∀ j e (p : Spec (discRing x)), discKer x 0 ^ e ≤ p.asIdeal →
      discParamMap i (g j) ∉ p.asIdeal → p ∈ V j := fun j e p hp hgp =>
    hmem₀ j.down p (p.isPrime.le_of_pow_le hp) hgp
  have hf : ∀ j, (discKer x 0).map (algebraMap (discRing x) Γ(Spec (discRing x), V j)) =
      Ideal.span {f₀ j.down} := fun j => hf₀ j.down
  refine IsBandIdeal.of_cover hi.injective_toPuncturedDisc
    (hU.map_eq_top_of_compl_zeroLocus hUi)
    (fun z => hU.exists_pow_forall_mul_mem_range (fg_discKer_zero x) hUi z) (fg_discKer_zero x) g hg
    (fun j => Γ(Spec (discRing x), V j)) (fun p => ?_) (fun j => f₀ j.down) hf
    (fun j => hband₀ j.down) (fun j e t => ?_)
    fun j e s hs => ?_
  · obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
    let q : Spec (discRing x) := ⟨m, hm.isPrime⟩
    have hq : discKer x 0 ≤ m := fun r hr => by
      by_contra hrm
      obtain ⟨a, t, ht, hat⟩ := hm.exists_inv hrm
      refine hm.ne_top (Ideal.eq_top_of_isUnit_mem _ ht ?_)
      rw [show t = 1 + -(a * r) by rw [← hat]; ring]
      exact isUnit_one_add_of_mem_discKer (neg_mem (Ideal.mul_mem_left _ _ hr))
    obtain ⟨j, hj⟩ : ∃ j, discParamMap i (g j) ∉ m := by
      by_contra hne
      push Not at hne
      refine hm.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
      rw [← map_one (discParamMap i)]
      have h1 : (1 : R) ∈ m.comap (discParamMap i) :=
        (Ideal.span_le (I := m.comap (discParamMap i))).2
          (Set.range_subset_iff.2 fun j => hne j) (hg.ge trivial)
      exact h1
    have hpV : p ∈ V j :=
      ((PrimeSpectrum.le_iff_specializes p q).1 hpm).mem_open (V j).isOpen (hmem₀ j.down q hq hj)
    obtain ⟨r, hr⟩ := (hV j).range_fromSpec.ge hpV
    refine ⟨j, r, ?_⟩
    rw [(hV j).fromSpec_eq_SpecMap_algebraMap] at hr
    exact hr
  · obtain ⟨M, s, hs⟩ := (hV j).exists_pow_mul_sub_mem (hmem' j e) t
    refine ⟨M, s, ?_⟩
    rw [← Ideal.span_singleton_pow, ← hf, ← Ideal.map_pow, map_pow,
      IsScalarTower.algebraMap_apply R (discRing x) Γ(Spec (discRing x), V j)]
    exact hs
  · rw [← Ideal.span_singleton_pow, ← hf, ← Ideal.map_pow] at hs
    obtain ⟨M, hM⟩ := IsAffineOpen.exists_pow_mul_mem (hmem' j e) hs
    exact ⟨M, by rw [map_pow]; exact hM⟩

end ClassicalLanglands
