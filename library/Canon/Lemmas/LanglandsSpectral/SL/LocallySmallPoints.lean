import Canon.Lemmas.DerivedGeometry.AffineMorphism.Calculus
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.FibreTransports
import Canon.Lemmas.InfinityCat.HomotopyLocallySmall
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowEnds
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowsFromColimit
import Canon.Lemmas.InfinityCat.PrLLimits.PullbackSmall
import Canon.Lemmas.InfinityCat.SectionsSmall.FunctorCategory
import Canon.Lemmas.InfinityCat.SectionsSmall.Invariance
import Canon.Lemmas.InfinityCat.SectionsSmall.TotalSpace
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.UnitObjects
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Left fibrations with affine slices are locally small

A left fibration with a strongly initial vertex over a quasicategory with small fillers has small
fillers, being modelled by the objects under a vertex of the base.  If the slices of the total
space of a left fibration are affine over it, then a mapping space between two of its points is
the fibre of a map of such left fibrations, and has small cells: its components are found among
the transports of one point along a small set of classes.  So the total space has small fillers.

See more: Lurie, *Higher topos theory*, Proposition 5.4.1.7.

## Main results

* `LanglandsSpectral.hasSmallFillers_of_isStronglyInitial`: the corepresented case.
* `LanglandsSpectral.hasSmallFillers_of_affineSlices`: small fillers of the total space.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsSpectral

variable {A P Z : SSet.{u}} [Quasicategory A]

/-- The objects under a vertex of a quasicategory with small fillers have small fillers. -/
theorem hasSmallFillers_underObjects (hA : HasSmallFillers.{w} A) (a : A _⦋0⦌) :
    HasSmallFillers.{w} (underObjects (𝟙 A) a) := by
  have := (isIsofibration_arrowEnds A).2.2.1
  have := quasicategory_tensorObj A A
  exact HasSmallFillers.of_isPullback
    (IsPullback.of_hasPullback (lift (arrowEnd A 0) (arrowEnd A 1))
      (lift (SSet.const a) (𝟙 A))).flip
    hA (hA.functors fun d => by obtain ⟨⟨m⟩⟩ := d; exact Countable.toSmall _) (hA.prod hA)

/-- **A corepresented left fibration over a quasicategory with small fillers has small
fillers.** -/
theorem hasSmallFillers_of_isStronglyInitial (hA : HasSmallFillers.{w} A) {q : P ⟶ A}
    (hq : leftFibrations q) {v : P _⦋0⦌} (hv : InfinityCat.IsStronglyInitial v) :
    HasSmallFillers.{w} P := by
  have := hq.innerFibration
  have : Quasicategory P := quasicategory_of_innerFibration q
  have := underObjects.quasicategory (𝟙 A) (q.app _ v)
  have := underObjects.quasicategory (𝟙 P) v
  have h₁ := isEquivalence_of_trivialFibration (underObjects.postcomp q v)
    fun n => underObjects.trivialFibrations_postcomp hq v _
      (MorphismProperty.monomorphisms.infer_property _)
  obtain ⟨hU, hP, G, hH, hG⟩ := isEquivalence_of_trivialFibration (underObjects.base (𝟙 P) v)
    fun n => underObjects.trivialFibrations_base_of_isStronglyInitial hv _
      (MorphismProperty.monomorphisms.infer_property _)
  exact ((hasSmallFillers_underObjects hA _).of_isEquivalence h₁).of_isEquivalence
    (F := G) ⟨hP, hU, _, hG.symm, hH.symm⟩

omit [Quasicategory A] in
/-- Small cells are carried along isomorphisms. -/
theorem hasSmallCells_of_iso (e : P ≅ Z) (hZ : HasSmallCells.{w} Z) : HasSmallCells.{w} P := by
  intro n σ
  obtain ⟨R, hR, hRσ, hcov⟩ := hZ n (σ ≫ e.hom)
  refine ⟨Set.range fun r : R => r.1 ≫ e.inv, small_range _, ?_, fun f hf => ?_⟩
  · rintro _ ⟨r, rfl⟩
    rw [← Category.assoc, hRσ _ r.2, Category.assoc, e.hom_inv_id, Category.comp_id]
  obtain ⟨r, hr, h⟩ := hcov (f ≫ e.hom) (by rw [← Category.assoc, hf])
  refine ⟨_, ⟨⟨r, hr⟩, rfl⟩, ?_⟩
  have h' := h.comp e.inv
  rwa [Category.assoc, e.hom_inv_id, Category.comp_id] at h'

/-- A fibre of a left fibration out of a simplicial set with a strongly initial vertex between
quasicategories with small fillers has small cells. -/
theorem hasSmallCells_fibre {q : P ⟶ A} (hq : leftFibrations q) {v : P _⦋0⦌}
    (hv : InfinityCat.IsStronglyInitial v) (hA : HasSmallFillers.{w} A)
    (hP : HasSmallFillers.{w} P) (s : A _⦋0⦌) :
    HasSmallCells.{w} (pullback q (SSet.const (X := Δ[0]) s)) := by
  have := hq.innerFibration
  have : Quasicategory P := quasicategory_of_innerFibration q
  have := InfinityCat.kanComplex_fibre_of_leftFibration hq s
  rintro (_ | n) σ
  · -- one point for each class of an edge out of the image of the initial vertex
    let W : Over A := Over.mk q
    have hW : leftFibrations W.hom := hq
    obtain ⟨x, hx⟩ := exists_fibre_point (W := W) (u := q.app _ v) v rfl
    choose y hy using fun a : hoObj (q.app _ v) ⟶ hoObj s =>
      Transports.exists_right hW a x
    have : Small.{w} (hoObj (q.app _ v) ⟶ hoObj s) := hA.small_hom _ _
    have hσ : ∀ f : (Δ[0] : SSet.{u}) ⟶ pullback q (SSet.const (X := Δ[0]) s),
        (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex).ι ≫ f = σ := fun f => boundary.hom_ext₀
    refine ⟨Set.range fun a => SSet.yonedaEquiv.symm (y a), small_range _, fun f _ => hσ f,
      fun f _ => ?_⟩
    let t := SSet.yonedaEquiv f
    obtain ⟨ε⟩ := hv.nonempty_edge ((pullback.fst q (SSet.const (X := Δ[0]) s)).app _ t)
    let e : Edge (q.app _ v) s := (ε.map q).ofEq rfl (hom_app_fst (W := W) t)
    have ht : Transports (W := W) (edgeClass e) x t :=
      Transports.of_edge e (ε.ofEq hx.symm rfl) rfl
    have : KanComplex (pullback W.hom (SSet.const (X := Δ[0]) s)) :=
      InfinityCat.kanComplex_fibre_of_leftFibration hW s
    obtain ⟨d⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _
      (ht.π₀_mk_eq hW (hy (edgeClass e)))
    refine ⟨_, ⟨edgeClass e, rfl⟩, snd (Δ[0] : SSet.{u}) Δ[1] ≫ SSet.yonedaEquiv.symm d.edge,
      ?_, ?_, ?_⟩
    · refine SSet.yonedaEquiv.injective ?_
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact (SSet.Edge.yonedaEquiv_symm_app_zero d).trans rfl
    · refine SSet.yonedaEquiv.injective ?_
      rw [← Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact SSet.Edge.yonedaEquiv_symm_app_one d
    · ext d' ⟨⟨b, hb⟩, -⟩
      exact absurd hb (by simp)
  · have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point.{u}
    have hpt : HasSmallFillers.{w} (Δ[0] : SSet.{u}) :=
      hasSmallFillers_of_small fun d => by obtain ⟨⟨m⟩⟩ := d; exact Countable.toSmall _
    exact HasSmallFillers.of_isPullback
      (IsPullback.of_hasPullback q (SSet.const (X := Δ[0]) s)).flip hpt hP hA n σ

/-- **The total space of a left fibration with affine slices over a quasicategory with small
fillers has small fillers.** -/
theorem hasSmallFillers_of_affineSlices (hA : HasSmallFillers.{w} A) {p : Z ⟶ A}
    (hp : leftFibrations p)
    (haff : ∀ z : Z _⦋0⦌,
      DerivedGeometry.IsAffineMorphism (altSlice.forget (SSet.const z : Δ[0] ⟶ Z))) :
    HasSmallFillers.{w} Z := by
  have := hp.innerFibration
  have : Quasicategory Z := quasicategory_of_innerFibration p
  refine hasSmallFillers_of_homSpace fun y z => ?_
  let π := underObjects.base (𝟙 Z) y
  let σ := altSlice.forget (SSet.const z : Δ[0] ⟶ Z)
  have hπ : leftFibrations π := underObjects.leftFibrations_base _ _
  have hσ : leftFibrations σ := altSlice.leftFibrations_forget _
  obtain ⟨i, hi, -⟩ := underObjects.isStronglyInitial_id y
  obtain ⟨v, hv⟩ := (haff z).exists_isStronglyInitial_pullback hπ hi
  obtain ⟨s, hs, hsz⟩ := DerivedGeometry.exists_slice_vertex z
  let r := pullback.snd π σ
  have hr : leftFibrations r := MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) π σ hπ
  have hS : HasSmallFillers.{w} (altSlice (SSet.const z : Δ[0] ⟶ Z)) :=
    hasSmallFillers_of_isStronglyInitial hA (hσ.comp hp) hs
  have hR : HasSmallFillers.{w} (pullback π σ) :=
    hasSmallFillers_of_isStronglyInitial hA (hr.comp (hσ.comp hp)) hv
  have := (hσ.comp hp).innerFibration
  have : Quasicategory (altSlice (SSet.const z : Δ[0] ⟶ Z)) :=
    quasicategory_of_innerFibration (σ ≫ p)
  have hcells := hasSmallCells_fibre hr hv hS hR s
  have hsσ : (SSet.const s : (Δ[0] : SSet.{u}) ⟶ _) ≫ σ = SSet.const z := by
    rw [SSet.const_comp, hsz]
  -- the fibre of the arrows out of one point over the other is their mapping space
  refine hasSmallCells_of_iso (?_ ≪≫ (pullbackLeftPullbackSndIso π σ (SSet.const s)).symm) hcells
  refine ?_ ≪≫ (pullback.congrHom rfl hsσ).symm
  refine ?_ ≪≫ (pullbackLeftPullbackSndIso _ (lift (SSet.const y) (𝟙 Z)) (SSet.const z)).symm
  exact pullback.congrHom rfl (by rw [comp_lift, comp_const, Category.comp_id])

end LanglandsSpectral

end
