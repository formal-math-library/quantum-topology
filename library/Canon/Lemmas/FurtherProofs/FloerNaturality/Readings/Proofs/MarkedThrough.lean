/-
Marked surfaces of a marked surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.AgreeingPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.CircleOrder
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.Persistence
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.PulledData

/-!
# Marked surfaces of a marked surface

A surface that is marked by a marked surface of `S` is a marked surface of `S`.  A diffeomorphism
between the surfaces of two diagrams that matches their circles and basepoints carries data, their
paths over all marked surfaces, continuous curves of paths and regularity in low index from the one
diagram to the other.

## Main definition

* `FurtherProofs.FloerNaturality.markedThrough`: the marked surface of `S`.

## Main results

* `FurtherProofs.FloerNaturality.exists_data_through`: the data, paths and continuous curves.
* `FurtherProofs.FloerNaturality.isLowRegular_through`: regularity in low index.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.SymFamily
open FloerTheory.BorderedUniqueness FurtherTheory.FloerNaturality
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  (X : MarkedSurface S)

/-- A surface that is marked by a marked surface of `S`, as a marked surface of `S`. -/
def markedThrough (Y : MarkedSurface X.Carrier) : MarkedSurface S where
  Carrier := Y.Carrier
  map := X.map.trans Y.map
  isOrientationPreservingOn p _ := by
    have h1 := det_mfderiv_comp (g := Y.map) (f := X.map) (x := p)
      ((Y.map.contMDiff _).mdifferentiableAt (by simp))
      ((X.map.contMDiff _).mdifferentiableAt (by simp))
    exact (mul_pos (Y.isOrientationPreservingOn _ (mem_univ _))
      (X.isOrientationPreservingOn p (mem_univ p))).trans_eq h1.symm

variable {d : ℕ}

omit [RiemannSurface S] in
/-- The tuples of points are carried one after the other. -/
theorem map_through (Y : MarkedSurface X.Carrier) (x : SymmetricProductSpace S d) :
    symmetricHomeomorph (markedThrough X Y).map x =
      symmetricHomeomorph Y.map (symmetricHomeomorph X.map x) := by
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  exact (symmetricMap_mk _ p).trans ((congrArg (symmetricMap Y.map) (symmetricMap_mk X.map p)).trans
    (symmetricMap_mk Y.map _)).symm

variable {X} [Nonempty S]

/-- Continuous curves of paths stay continuous when the surfaces are marked by another one. -/
theorem IsContinuousCurve.through {V : Set (SymmetricProductSpace X.Carrier d)}
    {c : ℝ → MarkedSurface X.Carrier}
    {J : ∀ t, EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace (c t).Carrier d)}
    (h : IsContinuousCurve V c J) {V' : Set (SymmetricProductSpace S d)}
    (hV : symmetricHomeomorph X.map '' V' = V) :
    IsContinuousCurve V' (fun t => markedThrough X (c t)) J where
  isSurfaceFamily := h.isSurfaceFamily.precomp (ψ := fun _ => X.map)
    (X.map.contMDiff.comp contMDiff_snd).contMDiffOn fun _ _ => X.isOrientationPreservingOn
  tendsto τ W Φ g g' hτ hτ0 hW hΦ := by
    have he : (fun a => (markedThrough X (c 0)).map.symm.trans (markedThrough X (c (τ a))).map) =
        fun a => (c 0).map.symm.trans (c (τ a)).map := funext fun a => Diffeomorph.ext fun q =>
      congrArg (c (τ a)).map (X.map.apply_symm_apply _)
    refine h.tendsto τ W Φ g g' hτ hτ0 (hW.trans ?_) ?_
    · rw [← hV, image_image]
      exact (image_congr fun x _ => map_through X (c 0) x).subset
    · exact he ▸ hΦ

end Surface

section Diagram

variable {P : PointedDiagram} (X : MarkedSurface P.Surface) (A' : AnalyticData (markedDiagram P X))
  (Y : MarkedSurface X.Carrier)

/-- Data on a marked surface and the data that are carried back to the surface have the same paths
over all surfaces that are marked by the marked one. -/
theorem isPath_pulledData_iff {J : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ)
      (SymmetricProductSpace Y.Carrier P.d)} :
    (markedData (markedThrough X Y) (pulledData X A')).IsPath J ↔
      (markedData (D := markedDiagram P X) Y A').IsPath J := by
  have h1 : (markedData (markedThrough X Y) (pulledData X A')).nearDiagonal =
      (markedData (D := markedDiagram P X) Y A').nearDiagonal := by
    rw [nearDiagonal_markedData]
    refine Eq.trans ?_ (nearDiagonal_markedData (D := markedDiagram P X) Y A').symm
    rw [← nearDiagonal_pulledData X A', nearDiagonal_markedData]
    refine Eq.trans ?_ (image_image _ _ _).symm
    exact image_congr fun x _ => map_through X Y x
  have h2 : (markedData (D := markedDiagram P X) Y A').metric =
      (markedData (markedThrough X Y) (pulledData X A')).metric := by
    refine eq_metric_markedData (Y := markedThrough X Y) (g := ((markedData (D := markedDiagram P X)
      Y A').metric : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
        fun x : Y.Carrier => TangentSpace 𝓘(ℝ, ℂ) x)) fun x v w => ?_
    have hc := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) (g := Y.map)
      (f := X.map) x ((Y.map.contMDiff _).mdifferentiableAt (by simp))
      ((X.map.contMDiff _).mdifferentiableAt (by simp))
    have := metric_markedData (D := markedDiagram P X) Y A' (X.map x)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map x v) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map x w)
    refine Eq.trans ?_ (this.trans (inner_metric_pulledData X A' x v w))
    have hv : ∀ u : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (markedThrough X Y).map x u) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Y.map (X.map x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map x u) :=
      fun u => ContinuousLinearMap.ext_iff.1 hc u
    exact congrArg₂ (fun a b : ℂ => (markedData (D := markedDiagram P X) Y A').metric.inner
      (Y.map (X.map x)) (Complex.I * a) b) (hv v) (hv w)
  exact iff_of_eq (congrArg₂ (fun V g => IsNearlySymmetricPathFor
    (SymmetricProductSpace.mk (S := Y.Carrier) (d := P.d)) V g J) h1 h2.symm)

end Diagram

section Carried

/-- Circles that a map matches as sets with those of a family are those of this family in another
order. -/
theorem exists_perm_of_range {S S' : Type*} {d : ℕ} {Φ : S → S'} {c : Fin d → Circle → S}
    {c' : Fin d → Circle → S'} (hc' : Pairwise fun i j => Disjoint (range (c' i)) (range (c' j)))
    (hc : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) (hΦ : Injective Φ)
    (h : (range fun i => range (Φ ∘ c i)) = range (range ∘ c')) :
    ∃ π : Equiv.Perm (Fin d), ∀ i, range (Φ ∘ c i) = range (c' (π i)) :=
  let ⟨π, hπ⟩ := Transport.exists_perm_of_range_eq hΦ hc hc' h
  ⟨π.symm, fun i => (range_comp _ _).trans ((hπ (π.symm i)).trans
    (congrArg (fun j => Φ '' range (c j)) (π.apply_symm_apply i))).symm⟩

variable {P Q : PointedDiagram} {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface}
  (hΦ : IsOrientationPreservingOn Φ univ) (hd : Q.d = P.d)
  (hl : (range fun i => range (Φ ∘ P.lower i)) = range (range ∘ Q.lower))
  (hu : (range fun i => range (Φ ∘ P.upper i)) = range (range ∘ Q.upper))

include hl hu in
/-- **Data are carried** by a diffeomorphism that matches the circles and the basepoints of two
diagrams, and so are their paths over all marked surfaces. -/
theorem exists_data_through (hw : ∀ m, Φ (P.w m) ∈ range Q.w) (A₁ : AnalyticData Q) :
    ∃ A : AnalyticData P,
      (∀ (Y : MarkedSurface Q.Surface) J, (markedData Y A₁).IsPath J →
        (markedData (markedThrough ⟨Q.Surface, Φ, hΦ⟩ Y) A).IsPath
          (castPath (S := Y.Carrier) hd J)) ∧
      ∀ (c : ℝ → MarkedSurface Q.Surface) J, IsContinuousCurve A₁.nearDiagonal c J →
        IsContinuousCurve A.nearDiagonal (fun t => markedThrough ⟨Q.Surface, Φ, hΦ⟩ (c t))
          fun t => castPath (S := (c t).Carrier) hd (J t) := by
  obtain ⟨g', k', d', hd1', hd0', S', hS', lo', up', w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := Q
  obtain rfl : d' = P.d := hd
  obtain ⟨π, hπ⟩ := exists_perm_of_range hld' P.lower_disjoint Φ.injective hl
  obtain ⟨ρ, hρ⟩ := exists_perm_of_range hud' P.upper_disjoint Φ.injective hu
  let A' : AnalyticData (markedDiagram P ⟨S', Φ, hΦ⟩) :=
    { marked := A₁.marked
      nearDiagonal := A₁.nearDiagonal
      metric := A₁.metric
      isData := A₁.exists_isNearlySymmetric.elim fun _ h => (isNearlySymmetric_of_perm hπ hρ h).1
      meetsEveryRegion := by
        have hU : (⋃ k, range (Φ ∘ P.lower k) ∪ range (Φ ∘ P.upper k)) =
            ⋃ k, range (lo' k) ∪ range (up' k) := by
          rw [iUnion_union_distrib, iUnion_union_distrib]
          exact congrArg₂ _
            ((iUnion_congr hπ).trans (π.surjective.iUnion_comp fun k => range (lo' k)))
            ((iUnion_congr hρ).trans (ρ.surjective.iUnion_comp fun k => range (up' k)))
        show ∀ q ∉ ⋃ k, range (Φ ∘ P.lower k) ∪ range (Φ ∘ P.upper k), ∃ z ∈ A₁.marked,
          z ∈ connectedComponentIn (⋃ k, range (Φ ∘ P.lower k) ∪ range (Φ ∘ P.upper k))ᶜ q
        rw [hU]
        exact A₁.meetsEveryRegion
      disjoint_closure := by
        have h1 : torus (range ∘ fun k => Φ ∘ P.lower k) = torus (range ∘ lo') :=
          torus_eq_of_perm hπ
        have h2 : torus (range ∘ fun k => Φ ∘ P.upper k) = torus (range ∘ up') :=
          torus_eq_of_perm hρ
        show Disjoint (closure A₁.nearDiagonal) (torus (range ∘ fun k => Φ ∘ P.lower k) ∪
          torus (range ∘ fun k => Φ ∘ P.upper k))
        rw [h1, h2]
        exact A₁.disjoint_closure
      w_mem := fun m => (hw m).elim fun i h => mem_of_eq_of_mem h.symm (A₁.w_mem i) }
  refine ⟨pulledData _ A', fun Y J hJ => (isPath_pulledData_iff _ A' Y).2 ?_, fun c J hc =>
    hc.through ((nearDiagonal_markedData _ _).symm.trans (nearDiagonal_pulledData _ A'))⟩
  have h1 : (markedData (D := markedDiagram P ⟨S', Φ, hΦ⟩) Y A').nearDiagonal =
      (markedData Y A₁).nearDiagonal :=
    (nearDiagonal_markedData (D := markedDiagram P ⟨S', Φ, hΦ⟩) Y A').trans
      (nearDiagonal_markedData Y A₁).symm
  have h2 := eq_metric_markedData (D := markedDiagram P ⟨S', Φ, hΦ⟩) (Y := Y) (A := A')
    (g := (markedData Y A₁).metric) fun x v w => metric_markedData Y A₁ x v w
  exact (iff_of_eq (congrArg₂ (fun V g => IsNearlySymmetricPathFor
    (SymmetricProductSpace.mk (S := Y.Carrier) (d := P.d)) V g J) h1 h2.symm)).2 hJ

include hl hu in
/-- **Regularity in low index is carried** too. -/
theorem isLowRegular_through {T : Set P.Generator} {T₁ : Set Q.Generator}
    (hT : ∀ x ∈ T, ∃ y ∈ T₁, Carries Φ x.1 y.1) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Y : MarkedSurface Q.Surface}
    {J : EndomorphismPath 𝓘(ℝ, Fin Q.d → ℂ) (SymmetricProductSpace Y.Carrier Q.d)}
    (hJ : IsLowRegular (D := markedDiagram Q Y) p (markedGenerator Q Y '' T₁) J) :
    IsLowRegular (D := markedDiagram P (markedThrough ⟨Q.Surface, Φ, hΦ⟩ Y)) p
      (markedGenerator P (markedThrough ⟨Q.Surface, Φ, hΦ⟩ Y) '' T)
      (castPath (S := Y.Carrier) hd J) := by
  obtain ⟨g', k', d', hd1', hd0', S', hS', lo', up', w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := Q
  obtain rfl : d' = P.d := hd
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin P.d), ∀ i, range (Φ ∘ P.lower i) = range (lo' (π i)) :=
    exists_perm_of_range hld' P.lower_disjoint Φ.injective hl
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Equiv.Perm (Fin P.d), ∀ i, range (Φ ∘ P.upper i) = range (up' (ρ i)) :=
    exists_perm_of_range hud' P.upper_disjoint Φ.injective hu
  have hπ' : ∀ i, range (Y.map ∘ lo' i) = range (Y.map ∘ Φ ∘ P.lower (π.symm i)) := fun i => by
    rw [range_comp Y.map (Φ ∘ _), hπ, π.apply_symm_apply, ← range_comp]
  have hρ' : ∀ i, range (Y.map ∘ up' i) = range (Y.map ∘ Φ ∘ P.upper (ρ.symm i)) := fun i => by
    rw [range_comp Y.map (Φ ∘ _), hρ, ρ.apply_symm_apply, ← range_comp]
  have hA : torus (range ∘ fun i => Y.map ∘ lo' i) =
      torus (range ∘ fun i => Y.map ∘ Φ ∘ P.lower i) := torus_eq_of_perm hπ'
  have hB : torus (range ∘ fun i => Y.map ∘ up' i) =
      torus (range ∘ fun i => Y.map ∘ Φ ∘ P.upper i) := torus_eq_of_perm hρ'
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ φ μ hμ hμ1 u ⟨hac, hw, rfl, hol⟩ hne
  have hcar : ∀ {x : P.Generator} {x' : SymmetricProductSpace S' P.d}, Carries Φ x.1 x' →
      symmetricHomeomorph Y.map x' =
        (markedGenerator P (markedThrough ⟨S', Φ, hΦ⟩ Y) x).1 := fun {x x'} h =>
    ((map_through ⟨S', Φ, hΦ⟩ Y x.1).trans
      (congrArg (symmetricHomeomorph Y.map) (map_eq_of_carries h))).symm
  obtain ⟨x', hx', hxx⟩ := hT x hx
  obtain ⟨y', hy', hyy⟩ := hT y hy
  have hw' : IsWhitneyDisk (torus (range ∘ fun i => Y.map ∘ lo' i))
      (torus (range ∘ fun i => Y.map ∘ up' i)) (symmetricHomeomorph Y.map x'.1)
      (symmetricHomeomorph Y.map y'.1) u := by
    rw [hA, hB, hcar hxx, hcar hyy]
    exact hw
  have key := hJ _ (mem_image_of_mem _ hx') _ (mem_image_of_mem _ hy') (Quot.mk _ ⟨u, hw'⟩) μ
    (((isMaslovIndex_perm_iff hπ' hρ' (hcar hxx) (hcar hyy) hw hw').1 μ).2 hμ) hμ1 u
    ⟨hac, hw', rfl, hol⟩ hne
  exact isRegularDisc_congr hA hB (hcar hxx ▸ hcar hyy ▸ key)

end Carried

end FurtherProofs.FloerNaturality
