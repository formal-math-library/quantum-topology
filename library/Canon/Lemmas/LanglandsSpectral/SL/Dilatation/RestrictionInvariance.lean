import Canon.Lemmas.DerivedGeometry.AffineMorphism.LeftFibration
import Canon.Lemmas.DerivedGeometry.LeftFibrationInitial
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SmoothBaseChanges
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingFibrationRestrict
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UnionDescent
import Canon.Lemmas.InfinityCat.LeftClasses.Basic
import Canon.Lemmas.TangleGeneral.Fibration.Deformation

/-!
# Invariance in restriction of mapping objects

Restriction of mapping objects along a section of a trivial fibration of ends is a trivial
fibration.  A vertex at which the objects under a left fibration `r` have a strongly initial one is
found from a map `σ` of left fibrations over a base with `pullback r σ` having one.

## Main results

* `LanglandsSpectral.MappingFamilies.rlp_precomp_of_retraction`.
* `LanglandsSpectral.exists_isStronglyInitial_underObjects_of_pullback`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace LanglandsSpectral

open InfinityCat

namespace MappingFamilies

open InfinityCat.mappingFibration

variable {S : SSet.{u}} {N N' W : Over S}

/-- **Restriction along a section of a trivial fibration of ends is a trivial fibration.** -/
theorem rlp_precomp_of_retraction [SSet.Quasicategory S] (j : N' ⟶ N) (r : N ⟶ N')
    (hjr : j ≫ r = 𝟙 N') (hr : (MorphismProperty.monomorphisms SSet.{u}).rlp r.left)
    (hW : SSet.leftFibrations W.hom) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (precomp j W).left := by
  have hjr' : j.left ≫ r.left = 𝟙 N'.left := congrArg CommaMorphism.left hjr
  have : Mono j.left := mono_of_mono_fac hjr'
  obtain ⟨G, h₀, h₁, hG, -⟩ := TangleGeneral.exists_homotopy_of_rlp_monomorphisms hr j.left
    (𝟙 N.left) (r.left ≫ j.left) (by rw [Category.comp_id, reassoc_of% hjr'])
    (by rw [Category.id_comp, Category.assoc, hjr', Category.comp_id])
  have key : ∀ {T₀ : SSet.{u}} (q : T₀ ⟶ S), HigherCat.IsWeakEquivalence
      (mapOver.precomp (endMap q j.left (Over.w j)) (endMap_hom _ _ _) W.hom) := fun {T₀} q => by
    have hGz : G ≫ N.hom = fst _ _ ≫ N.hom := by
      rw [← Over.w r, ← Category.assoc G, hG, Category.id_comp, Category.assoc]
    let H : arrowTriples q N.hom ⊗ Δ[1] ⟶ arrowTriples q N.hom :=
      triplesLift q N.hom (fst _ _ ≫ triplePoint q N.hom) (fst _ _ ≫ tripleArrow q N.hom)
        ((tripleEnd q N.hom ▷ Δ[1]) ≫ G)
        (by rw [Category.assoc, triplePoint_comp]; rfl)
        (by rw [Category.assoc, tripleArrow_comp, Category.assoc, hGz, whiskerRight_fst_assoc])
    refine isWeakEquivalence_precomp_of_deformation W.hom _ _ (endMap q r.left (Over.w r))
      (endMap_hom _ _ _) ?_ H ?_ ?_ ?_
    · refine triples_ext ?_ ?_ ?_
      · rw [Category.assoc, endMap_point, endMap_point, Category.id_comp]
      · rw [Category.assoc, endMap_arrow, endMap_arrow, Category.id_comp]
      · rw [Category.assoc, endMap_end, ← Category.assoc, endMap_end, Category.assoc, hjr',
          Category.comp_id, Category.id_comp]
    · refine triples_ext ?_ ?_ ?_
      · rw [Category.assoc, triplesLift_point, SSet.ι₀_fst_assoc, Category.id_comp]
      · rw [Category.assoc, triplesLift_arrow, SSet.ι₀_fst_assoc, Category.id_comp]
      · rw [Category.assoc, triplesLift_end, SSet.ι₀_comp_assoc, h₀, Category.comp_id,
          Category.id_comp]
    · refine triples_ext ?_ ?_ ?_
      · rw [Category.assoc, triplesLift_point, SSet.ι₁_fst_assoc, Category.assoc, endMap_point,
          endMap_point]
      · rw [Category.assoc, triplesLift_arrow, SSet.ι₁_fst_assoc, Category.assoc, endMap_arrow,
          endMap_arrow]
      · rw [Category.assoc, triplesLift_end, SSet.ι₁_comp_assoc, h₁, Category.assoc, endMap_end,
          ← Category.assoc (endMap q r.left _), endMap_end, Category.assoc]
    · change _ ≫ tripleEnd q N.hom ≫ N.hom = _
      rw [← Category.assoc, triplesLift_end, Category.assoc, hGz, whiskerRight_fst_assoc]
  refine rlp_precomp_of_restricts j hW fun s => ?_
  let T : Over S := Over.mk (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)
  intro P Q a ha
  have : Mono ((arrowsOutMap j).app T).left := by
    rw [arrowsOutMap_left]
    exact mono_endMap _ _ _
  have : Fibration (LeftLocalization.restr ((arrowsOutMap j).app T) W) :=
    hW.fibration_precomp _ (Over.w ((arrowsOutMap j).app T))
  refine TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence
    (p := LeftLocalization.restr ((arrowsOutMap j).app T) W) ?_ a ha
  simp only [LeftLocalization.restr, arrowsOutMap_left]
  exact key T.hom

end MappingFamilies

open DerivedGeometry in
/-- **Objects under a vertex from a test family.**  If the base change of a left fibration `r`
along a map `σ` of left fibrations over `B` has a strongly initial vertex, the source of `σ` has
one `v`, and `y` is at the end of an invertible edge from `σ v`, the objects under `y` along `r`
have one. -/
theorem exists_isStronglyInitial_underObjects_of_pullback {X M B V : SSet.{u}}
    [SSet.Quasicategory B] {r : X ⟶ M} (hr : SSet.leftFibrations r) {p : M ⟶ B}
    (hp : SSet.leftFibrations p) {σ : V ⟶ M} (hσp : SSet.leftFibrations (σ ≫ p)) {v : V _⦋0⦌}
    (hv : IsStronglyInitial v) (h : ∃ c : (pullback r σ : SSet.{u}) _⦋0⦌, IsStronglyInitial c)
    {y : M _⦋0⦌} (e : SSet.Edge (σ.app _ v) y) (he : IsInvertibleEdge e) :
    ∃ c : (underObjects r y) _⦋0⦌, IsStronglyInitial c := by
  have := hp.innerFibration
  have : SSet.Quasicategory M := SSet.quasicategory_of_innerFibration p
  have := hσp.innerFibration
  have : SSet.Quasicategory V := SSet.quasicategory_of_innerFibration (σ ≫ p)
  let π := altSlice.forget (SSet.const (σ.app _ v) : (Δ[0] : SSet.{u}) ⟶ M)
  let τ := altSlice.forget (SSet.const v : (Δ[0] : SSet.{u}) ⟶ V)
  have hπ : SSet.leftFibrations π := altSlice.leftFibrations_forget _
  have hτ : SSet.trivialFibrations τ := HomInitial.trivialFibrations_forget hv.isHomInitial
  let d : altSlice (SSet.const v : (Δ[0] : SSet.{u}) ⟶ V) ⟶
      altSlice (SSet.const (σ.app _ v) : (Δ[0] : SSet.{u}) ⟶ M) :=
    altSlice.postcomp σ (SSet.const_comp _ _)
  let t₂ : altSlice (SSet.const (σ.app _ v) : (Δ[0] : SSet.{u}) ⟶ M) ⟶
      altSlice (SSet.const (p.app _ (σ.app _ v)) : (Δ[0] : SSet.{u}) ⟶ B) :=
    altSlice.postcomp p (SSet.const_comp _ _)
  have hlV : SSet.leftFibrations (altSlice.forget (SSet.const v : (Δ[0] : SSet.{u}) ⟶ V)) :=
    altSlice.leftFibrations_forget _
  have hlB : SSet.leftFibrations (altSlice.forget
      (SSet.const (p.app _ (σ.app _ v)) : (Δ[0] : SSet.{u}) ⟶ B)) :=
    altSlice.leftFibrations_forget _
  have := hπ.innerFibration
  have := hlV.innerFibration
  have := hlB.innerFibration
  have : SSet.Quasicategory (altSlice (SSet.const (σ.app _ v) : (Δ[0] : SSet.{u}) ⟶ M)) :=
    SSet.quasicategory_of_innerFibration π
  have : SSet.Quasicategory (altSlice (SSet.const v : (Δ[0] : SSet.{u}) ⟶ V)) :=
    SSet.quasicategory_of_innerFibration (altSlice.forget (SSet.const v : (Δ[0] : SSet.{u}) ⟶ V))
  have : SSet.Quasicategory
      (altSlice (SSet.const (p.app _ (σ.app _ v)) : (Δ[0] : SSet.{u}) ⟶ B)) :=
    SSet.quasicategory_of_innerFibration
      (altSlice.forget (SSet.const (p.app _ (σ.app _ v)) : (Δ[0] : SSet.{u}) ⟶ B))
  have hd : IsEquivalence d := by
    refine IsEquivalence.of_comp_right (F' := t₂) (isEquivalence_of_trivialFibration t₂
      fun n => altSlice.trivialFibrations_postcomp_vertex hp _ _ _
        (MorphismProperty.monomorphisms.infer_property _)) ?_
    rw [show d ≫ t₂ = altSlice.postcomp (σ ≫ p)
        (SSet.const_comp (X := (Δ[0] : SSet.{u})) v (σ ≫ p)) from
      altSlice.postcomp_postcomp _ _ _ _]
    exact isEquivalence_of_trivialFibration _ fun n =>
      altSlice.trivialFibrations_postcomp_vertex hσp _ _ _
        (MorphismProperty.monomorphisms.infer_property _)
  have h₁ : ∃ c : (pullback (pullback.snd r σ) τ : SSet.{u}) _⦋0⦌, IsStronglyInitial c :=
    (exists_isStronglyInitial_iff_of_trivialFibration
      (MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp)
        (IsPullback.of_hasPullback _ τ).flip hτ)).2 h
  have h₂ : ∃ c : (pullback r π : SSet.{u}) _⦋0⦌, IsStronglyInitial c := by
    refine (exists_isStronglyInitial_iff_of_isEquivalence
      (isEquivalence_pullback_map_snd (π := r) (p := τ ≫ σ) (p' := π) hr
        (altSlice.postcomp_forget σ _) hd)).1 ?_
    exact (exists_isStronglyInitial_iff_of_iso (pullbackLeftPullbackSndIso r σ τ)).1 h₁
  obtain ⟨s, hs, hsv⟩ := exists_slice_vertex (σ.app _ v)
  obtain ⟨s', hs', e', he'⟩ := LeftClass.exists_edge_from hπ hsv e
  have hinv : IsInvertibleEdge e' := by
    refine (isInvertibleEdge_iff_edge _).2 (hπ.isInvertibleEdge_of_map ?_)
    rw [he']
    exact (isInvertibleEdge_iff_edge _).1 he
  obtain ⟨I⟩ := hinv.nonempty_invStruct
  have := (exists_isStronglyInitial_pullback_iff hπ (hs.of_invStruct I) r).1
    ((exists_isStronglyInitial_iff_of_iso (pullbackSymmetry r π)).1 h₂)
  rwa [hs'] at this

end LanglandsSpectral
