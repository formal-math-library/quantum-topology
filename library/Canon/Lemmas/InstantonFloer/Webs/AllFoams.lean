/-
Functoriality of the instanton homology of webs for all foams.
-/
import Canon.Lemmas.InstantonFloer.Webs.OppositePoints
import Canon.Lemmas.Supplements.FoamVertices.Inside
import Canon.Lemmas.FurtherNotions.FoamSeams.Suspension
import Canon.Lemmas.FurtherProofs.FoamMaps.Functor
import Canon.Lemmas.FurtherProofs.WebHomology.SharpData

/-!
# Functoriality of `J♯` for all foams

Counting instantons makes `J♯` a functor on webs and foams.  The shape of the tetrahedral points of
the foams does not matter: at each of them the seams may leave in any four directions.

## Main results

* `InstantonWeb.Foam.exists_not_subset_regularTetrahedralPoints`: a foam with a tetrahedral point
  which is not the cone on a regular tetrahedron.
* `InstantonWeb.Foam.exists_functorial_maps`: **functoriality for all foams**.
-/

open Set FurtherNotions.FoamSeams FurtherProofs.FoamMaps FurtherProofs.WebHomology
open InstantonWeb.Tetrahedron

namespace InstantonWeb.Foam

/-- **Tetrahedral points need not be regular**: the four seams may lie on one side of a plane. -/
theorem exists_not_subset_regularTetrahedralPoints :
    ∃ F : Foam Web.empty Web.empty, ¬ F.tetrahedralPoints ⊆ F.regularTetrahedralPoints := by
  have hd := isTetrahedralData_bent
  refine ⟨{
    carrier := suspension bentVertex bentMiddle
    isCompact_carrier := isCompact_suspension hd
    subset_slab := fun q hq => ?_
    exists_collar := ⟨1 / 4, by norm_num, fun t x =>
      ⟨fun _ h1 => iff_of_false (fun h => by linarith [(time_mem_Icc_suspension h).1]) id,
        fun h0 _ => iff_of_false (fun h => by linarith [(time_mem_Icc_suspension h).2]) id⟩⟩
    model := fun _ hq _ _ => hasFoamModel_suspension hd hq }, fun h => ?_⟩
  · obtain ⟨a, b⟩ := time_mem_Icc_suspension hq
    exact ⟨⟨by linarith, by linarith⟩, mem_univ _⟩
  · obtain ⟨h1, h2⟩ :=
      hasLocalModel_suspension_apex (v := bentVertex) (mid := bentMiddle) (.inl rfl)
    have h3 := (Supplements.FoamVertices.hasLocalModel_tetrahedralCone_iff_zero_mem hd h2).1
      (h ⟨h1, by norm_num, _, _, hd, h2⟩).2.2
    have h4 : convexHull ℝ (range bentVertex) ⊆ {x | 0 ≤ x 0} :=
      convexHull_min (range_subset_iff.2 fun i => by fin_cases i <;> simp [bentVertex])
        (convex_halfSpace_ge (EuclideanSpace.proj (0 : Fin 3)).isLinear 0)
    have h5 := interior_mono h4 h3
    simp [interior_halfSpace] at h5

/-- **Functoriality of `J♯` for all foams.**  Auxiliary data exist for every web, and the groups are
finite dimensional; they exist for every foam between any such data, also if its tetrahedral points
are not regular.  There is one linear map for each foam and data at its ends, which is the map on
homology of the count of index-zero instantons, for all auxiliary data on the cobordism.  Isotopic
foams have equal maps, a cylinder gives the identity and stacking gives composition. -/
theorem exists_functorial_maps :
    (∀ K : Web, Nonempty (SharpData K) ∧ ∀ a : SharpData K, Module.Finite (ZMod 2) a.homology) ∧
      (∀ (K₀ K₁ : Web) (F : Foam K₀ K₁) (a : SharpData K₀) (b : SharpData K₁),
        Nonempty (CobordismData F a b)) ∧
      (∃ F : Foam Web.empty Web.empty, ¬ F.tetrahedralPoints ⊆ F.regularTetrahedralPoints) ∧
      ∃ J : ∀ {K₀ K₁ : Web}, Foam K₀ K₁ → ∀ (a : SharpData K₀) (b : SharpData K₁),
          a.homology →ₗ[ZMod 2] b.homology,
        (∀ (K₀ K₁ : Web) (F : Foam K₀ K₁) (a : SharpData K₀) (b : SharpData K₁)
          (D : CobordismData F a b), D.InducesMap (J F a b)) ∧
        (∀ (K₀ K₁ : Web) (F F' : Foam K₀ K₁), F.IsIsotopic F' →
          ∀ (a : SharpData K₀) (b : SharpData K₁), J F a b = J F' a b) ∧
        (∀ (K : Web) (a : SharpData K), J (Foam.cylinder K) a a = LinearMap.id) ∧
        ∀ (K₀ K₁ K₂ : Web) (G : Foam K₁ K₂) (F : Foam K₀ K₁) (a : SharpData K₀)
          (b : SharpData K₁) (c : SharpData K₂),
          J (Foam.stack G F) a c = J G b c ∘ₗ J F a b := by
  refine ⟨fun K => ⟨nonempty_sharpData K, fun a => ?_⟩, fun _ _ => nonempty_cobordismData,
    exists_not_subset_regularTetrahedralPoints, ?_⟩
  · have := finite_criticalClass a
    exact inferInstanceAs (Module.Finite (ZMod 2) (a.data.cycles ⧸ a.data.boundaries))
  · obtain ⟨J, h1, h2⟩ := exists_functor
    exact ⟨J, fun K₀ K₁ F a b D => ⟨D.goodCobordism.2.1, h1 D.ball.2 (isGood_goodCobordism D)⟩, h2⟩

end InstantonWeb.Foam
