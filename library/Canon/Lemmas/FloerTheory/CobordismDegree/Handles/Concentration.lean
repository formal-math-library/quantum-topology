/-
A two-cocycle is cohomologous to one that vanishes off the middle discs of the handles.
-/
import Canon.Lemmas.FloerTheory.CobordismDegree.Handles.Retraction

/-!
# Concentration on the middle discs

A two-cocycle with a primitive below the handles is changed by a coboundary into one which
vanishes off the middle discs; the coboundary is that of an extension of the primitive.

## Main results

* `FloerTheory.CobordismDegree.IsTwoHandles.exists_extension`.
-/

open Set Metric Filter Topology AlgebraicTopology
open FloerTheory.NegativeDefinite.TraceSquare
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.CobordismDegree.IsTwoHandles

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {n : ℕ} {o : Manifold.Orientation (𝓡∂ 4) X} {C : Set X}
  {h : Fin n → Plane × Plane → X} {R : Type} [CommRing R] {A : Type} [AddCommGroup A] [Module R A]

/-- **Concentration on the middle discs.**  A two-cocycle with a primitive on the set to which the
handles are attached differs by the coboundary of an extension of the primitive from a cocycle
which vanishes off the middle discs of the handles. -/
theorem exists_extension (H : IsTwoHandles o C h) {x : singularCochain X A 2}
    (hx : singularCoboundary R X A 2 x = 0) {K : singularCochain ↥C A 1}
    (hK : singularCoboundary R ↥C A 1 K =
      singularCochainMap R A 2 ((ContinuousMap.id X).restrict C) x) :
    ∃ η : singularCochain X A 1,
      singularCochainMap R A 1 ((ContinuousMap.id X).restrict C) η = K ∧
        IsVanishingOn (x - singularCoboundary R X A 1 η) (middlesCompl h) := by
  obtain ⟨F, hF0, hFC, hF1, -⟩ := H.exists_deformation
  let j : C(↥(middlesCompl h), X) := (ContinuousMap.id X).restrict (middlesCompl h)
  let ι : C(↥C, ↥(middlesCompl h)) :=
    ⟨fun p => ⟨p, H.subset_middlesCompl p.2⟩, continuous_subtype_val.subtype_mk _⟩
  let r : C(↥(middlesCompl h), ↥C) :=
    ⟨fun p => ⟨F (1, p), hF1 p⟩, (continuous_subtype_val.comp
      (F.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have hrι : r.comp ι = ContinuousMap.id ↥C := ContinuousMap.ext fun p =>
    Subtype.ext (congrArg (fun q : ↥(middlesCompl h) => (q : X)) (hFC 1 (ι p) p.2))
  have hjι : j.comp ι = (ContinuousMap.id X).restrict C := rfl
  have hjx : singularCoboundary R _ A 2 (singularCochainMap R A 2 j x) = 0 := by
    rw [← singularCochainMap_singularCoboundary R A 2 j x, hx, map_zero]
  let κ : relativeCohomology R ↥(middlesCompl h) A ∅ 2 := Submodule.Quotient.mk
    ⟨singularCochainMap R A 2 j x, mem_relativeCocycles_iff.2
      ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => (hσ (Classical.arbitrary _)).elim, hjx⟩⟩
  have hκ : κ = 0 := by
    have hhom := LinearMap.congr_fun (relativeCohomology.map_eq_of_homotopy R A 2
      (f := ContinuousMap.id ↥(middlesCompl h)) (g := ι.comp r) (mapsTo_empty _ _)
      ((mapsTo_empty ι ∅).comp (mapsTo_empty r ∅)) F (fun p => hF0 p) (fun p => rfl)
      fun _ _ hp => hp.elim) κ
    have h0 : relativeCohomology.map R A 2 ι (mapsTo_empty _ _) κ = 0 := by
      rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_zero_iff]
      refine mem_relativeCoboundaries_succ_iff.2 ⟨K, ?_, ?_⟩
      · exact mem_relativeCochains_iff_forall.2 fun σ hσ => (hσ (Classical.arbitrary _)).elim
      · exact hK
    rw [relativeCohomology.map_id, LinearMap.id_apply, relativeCohomology.map_comp R A 2 ι r
      (mapsTo_empty _ _) (mapsTo_empty _ _), LinearMap.comp_apply, h0, map_zero] at hhom
    exact hhom
  obtain ⟨ζ, -, hζ⟩ := mem_relativeCoboundaries_succ_iff.1
    ((relativeCohomology.mk_eq_zero_iff _).1 hκ)
  set g := singularCochainMap R A 1 ι ζ - K with hg
  have hgd : singularCoboundary R ↥C A 1 g = 0 := by
    rw [hg, map_sub, ← singularCochainMap_singularCoboundary R A 1 ι ζ, hζ, hK, sub_eq_zero]
    rfl
  set ζ' := ζ - singularCochainMap R A 1 r g with hζ'
  have hζ'd : singularCoboundary R _ A 1 ζ' = singularCochainMap R A 2 j x := by
    rw [hζ', map_sub, ← singularCochainMap_singularCoboundary R A 1 r g, hgd, map_zero, sub_zero]
    exact hζ
  have hζ'K : singularCochainMap R A 1 ι ζ' = K := by
    have h1 : singularCochainMap R A 1 ι (singularCochainMap R A 1 r g) = g := by
      rw [← LinearMap.comp_apply, ← singularCochainMap_comp R A 1 r ι, hrι, singularCochainMap_id,
        LinearMap.id_apply]
    rw [hζ', map_sub, h1, hg, sub_sub_cancel]
  refine ⟨singularCochainExtend R A 1 j ζ', ?_, ?_⟩
  · rw [← hjι, singularCochainMap_comp, LinearMap.comp_apply,
      singularCochainMap_singularCochainExtend 1 j Subtype.val_injective, hζ'K]
  · refine (mem_relativeCochains_iff_forall (R := R)).1 ?_
    rw [mem_relativeCochains_iff_restrict_eq_zero, map_sub,
      singularCochainMap_singularCoboundary R A 1 j _,
      singularCochainMap_singularCochainExtend 1 j Subtype.val_injective, hζ'd]
    exact sub_self _

end FloerTheory.CobordismDegree.IsTwoHandles

end
