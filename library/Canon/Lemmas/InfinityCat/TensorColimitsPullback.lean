import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.InfinityCat.TensorColimitsComm

/-!
# Compatibility with colimits under base change

A base change of a symmetric monoidal infinity-category to a simplicial set over the pointed
finite sets is compatible with the colimits with which the symmetric monoidal infinity-category is.

## Main results

* `InfinityCat.IsAssociatedFunctor.map_isPullback`: functors associated to an edge of a base
  change are associated to its image.
* `InfinityCat.IsCompatibleWithColimitsOfShape.of_isPullback`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {S C O E : SSet.{u}} {t : E ⟶ C} {p : E ⟶ O}

/-- **Functors associated to an edge of a base change are associated to its image.** -/
theorem IsAssociatedFunctor.map_isPullback {q : C ⟶ S} {r : O ⟶ S} (hq : IsCoCartesianFibration q)
    (sq : IsPullback t p q r) {s s' : O _⦋0⦌} {v v' : S _⦋0⦌} {f : Edge s s'} {f' : Edge v v'}
    (hf : r.app _ f.edge = f'.edge) {φ : (fibre p s : SSet.{u}) ≅ (fibre q v : SSet.{u})}
    (hφ : φ.hom ≫ (fibre q v).ι = (fibre p s).ι ≫ t)
    {φ' : (fibre p s' : SSet.{u}) ≅ (fibre q v' : SSet.{u})}
    (hφ' : φ'.hom ≫ (fibre q v').ι = (fibre p s').ι ≫ t)
    {F : (fibre p s : SSet.{u}) ⟶ fibre p s'} (hF : IsAssociatedFunctor p f F) :
    IsAssociatedFunctor q f' (φ.inv ≫ F ≫ φ'.hom) := by
  obtain ⟨h, ⟨hp, hco⟩, h0, h1⟩ := hF
  refine ⟨(φ.inv ▷ Δ[1]) ≫ h ≫ t, ⟨?_, fun k => ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, sq.w, reassoc_of% hp, whiskerRight_snd_assoc, ← hf,
      yonedaEquiv_symm_comp]
  · rw [← Category.assoc, lift_whiskerRight, const_comp, component_comp]
    exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq _).2 (hco _)
  · rw [← Category.assoc, ι₀_comp, Category.assoc, reassoc_of% h0, ← hφ, φ.inv_hom_id_assoc]
  · rw [← Category.assoc, ι₁_comp, Category.assoc, reassoc_of% h1, ← hφ']
    simp only [Category.assoc]

/-- The ends of the image of an edge. -/
theorem Edge.app_ends {r : O ⟶ S} {s s' : O _⦋0⦌} {v v' : S _⦋0⦌} {f : Edge s s'} {f' : Edge v v'}
    (hf : r.app _ f.edge = f'.edge) : r.app _ s = v ∧ r.app _ s' = v' := by
  exact ⟨(congrArg (r.app _) f.src_eq.symm).trans ((δ_naturality_apply r 1 f.edge).trans
    ((congrArg _ hf).trans f'.src_eq)), (congrArg (r.app _) f.tgt_eq.symm).trans
      ((δ_naturality_apply r 0 f.edge).trans ((congrArg _ hf).trans f'.tgt_eq))⟩

/-- **Compatibility with colimits passes to base changes.** -/
theorem IsCompatibleWithColimitsOfShape.of_isPullback {K : SSet.{u}} {q : C ⟶ NFin.{u}}
    {r : O ⟶ NFin.{u}} (hq : IsCoCartesianFibration q) (sq : IsPullback t p q r)
    (h : IsCompatibleWithColimitsOfShape K (𝟙 _) q) : IsCompatibleWithColimitsOfShape K r p := by
  obtain ⟨h₁, h₂⟩ := (isCompatibleWithColimitsOfShape_id_iff K q).1 h
  refine ⟨fun Y hY => ?_, fun n Xs Y X e f he hf i V G hG => ?_⟩
  · obtain ⟨φ, -⟩ := exists_fibre_iso_of_isPullback sq hY
    exact HasColimitsOfShape.of_iso φ.symm h₁
  · obtain ⟨φ, hφ⟩ := exists_fibre_iso_of_isPullback sq (Edge.app_ends (he i).1).1
    choose ψ hψ using fun j => exists_fibre_iso_of_isPullback sq (Edge.app_ends (he j).1).2
    obtain ⟨χ, hχ⟩ := exists_fibre_iso_of_isPullback sq (Edge.app_ends hf).2
    obtain ⟨F, T, L, hF, hT, rfl, hi, hj⟩ := hG
    have key := h₂ n i (fun j => (ψ j).hom.app _ (V j)) ((ψ i).inv ≫ (L ≫ T) ≫ χ.hom)
      ⟨fun j => φ.inv ≫ F j ≫ (ψ j).hom, φ.inv ≫ T ≫ χ.hom, (ψ i).inv ≫ L ≫ φ.hom,
        fun j => (hF j).map_isPullback hq sq (he j).1 hφ (hψ j), hT.map_isPullback hq sq hf hφ hχ,
        by simp, ?_, fun j => ?_⟩
    · simpa using key.iso_comp_iso (ψ i) χ.symm
    · simpa using (hi.comp_left (ψ i).inv).comp_right (ψ i).hom
    · simpa using (hj j).comp_left (ψ i).inv |>.comp_right (ψ j).hom

end InfinityCat
