/-
Square roots of maps to the circle along a minimal cycle of triangles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.LocalSystem.Winding

/-!
# Square roots along a minimal cycle of triangles

The body of a minimal cycle of triangles is connected.  Let two maps to the circle be given near the
body, and let the cup product of their winding cochains be odd on the cycle.  Then the second map
has no continuous square root on the body: with such a root its winding cochain is a coboundary
modulo two, and the cup product with a coboundary vanishes on cycles.

## Main results

* `HandleCalculus.Gompf.isConnected_cycleBody`: the body of a minimal cycle is connected.
* `HandleCalculus.Gompf.not_exists_sqrt`: there is no square root.
* `HandleCalculus.Gompf.exists_isConnected_between`: connected neighbourhoods.
-/

open Finsupp Set Topology
open EulerVect (carrier mem_simplex_iff_carrier_subset)
open HandleCalculus.Wall (ClosedFour)
open SpineCalculus.Singular (ofSimplices toSingular_mem_carrier)
open Canon (SingularSimplex ClosedSimplex EdgeTwist chainBoundary simplexVertex)
open scoped Matrix

noncomputable section

namespace HandleCalculus.Gompf

variable {X : Type} [TopologicalSpace X] {T : TriangulationB X}

/-- **The body of a minimal cycle of triangles is connected.** -/
theorem isConnected_cycleBody {Z : Submodule (ZMod 2) (T.Simplex 2 → ZMod 2)}
    (hZ : ∀ y, y ∈ Z ↔ y ᵥ* incidence T = 0) {z : T.Simplex 2 → ZMod 2} (hz : IsMinimalCycle Z z) :
    IsConnected (cycleBody z) := by
  classical
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.1 hz.2.1
  have : Nonempty X := ⟨s₀.toSingular (simplexVertex 0)⟩
  have hsub : ∀ s, z s ≠ 0 → T.simplex s.1 ⊆ cycleBody z := fun s hs x hx =>
    ⟨s, hs, mem_simplex_iff_carrier_subset.1 hx⟩
  have hne : ∀ s : T.Simplex 2, (T.simplex s.1).Nonempty := fun s =>
    ⟨_, toSingular_mem_carrier T s (simplexVertex 0)⟩
  have hc : ∀ s : T.Simplex 2, IsPreconnected (T.simplex s.1) := fun s => by
    have : PreconnectedSpace (ClosedSimplex 2) :=
      Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 3)).isPreconnected
    convert isPreconnected_range s.toSingular.continuous
    refine Subset.antisymm ?_ (range_subset_iff.2 fun t =>
      toSingular_mem_carrier T s t)
    rintro _ ⟨y, hy, rfl⟩
    exact s.mem_range_toSingular hy
  refine ⟨(hne s₀).mono (hsub s₀ hs₀), isPreconnected_iff_subset_of_disjoint.2
    fun u v hu hv huv h0 => ?_⟩
  have huv' : ∀ s, z s ≠ 0 → T.simplex s.1 ⊆ u ∨ T.simplex s.1 ⊆ v := fun s hs =>
    isPreconnected_iff_subset_of_disjoint.1 (hc s) u v hu hv ((hsub s hs).trans huv)
      (subset_empty_iff.1 ((inter_subset_inter_left _ (hsub s hs)).trans h0.subset))
  -- the triangles in the first part form a cycle
  let y : T.Simplex 2 → ZMod 2 := fun s => if T.simplex s.1 ⊆ u then z s else 0
  have hy : y ∈ Z := (hZ y).2 <| funext fun e => by
    obtain ⟨x, hx⟩ := EulerVect.exists_carrier_eq (T := T) e.2.1
    have h1 : ∀ s, e.1 ⊆ s.1 → y s = if x ∈ u then z s else 0 := fun s hs => by
      by_cases hzs : z s = 0
      · simp [y, hzs]
      have hxs : x ∈ T.simplex s.1 := mem_simplex_iff_carrier_subset.2 (hx.trans_subset hs)
      refine if_congr ⟨fun h => h hxs, fun h => (huv' s hzs).resolve_right fun h' => ?_⟩ rfl rfl
      exact (h0.subset ⟨hsub s hzs hxs, h, h' hxs⟩).elim
    have h2 : (y ᵥ* incidence T) e = if x ∈ u then (z ᵥ* incidence T) e else 0 := by
      split_ifs with hxu
      · refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hs : e.1 ⊆ s.1
        · rw [h1 s hs, if_pos hxu]
        · simp [incidence, hs]
      · refine Finset.sum_eq_zero fun s _ => ?_
        by_cases hs : e.1 ⊆ s.1
        · rw [h1 s hs, if_neg hxu, zero_mul]
        · simp [incidence, hs]
    rw [h2, (hZ z).1 hz.1, Pi.zero_apply, ite_self]
  by_cases hy0 : y = 0
  · refine .inr fun x ⟨s, hs, hxs⟩ => (huv' s hs).resolve_left (fun h => hs ?_)
      (mem_simplex_iff_carrier_subset.2 hxs)
    exact (if_pos h).symm.trans (congrFun hy0 s)
  · refine .inl fun x ⟨s, hs, hxs⟩ => by_contra fun hx => hs ?_
    rw [← hz.2.2 y hy hy0 fun s hs => fun h => hs (by simp [y, h])]
    exact if_neg fun h => hx (h (mem_simplex_iff_carrier_subset.2 hxs))

/-- **A map to the circle without a square root.**  Let `u` and `v` be maps to the circle given near
the body of a cycle of triangles, and let the cup product of their winding cochains be odd on the
cycle.  Then `v` has no continuous square root on the body. -/
theorem not_exists_sqrt {z : T.Simplex 2 → ZMod 2} (hz : z ᵥ* incidence T = 0) {O K : Set X}
    (hzK : cycleBody z ⊆ K) (hKO : K ⊆ O) (u v : C(O, Circle))
    (h1 : ∑ s, z s * cupTwo (windingOn u) (windingOn v) s.toSingular = 1) :
    ¬∃ r : X → Circle, ContinuousOn r K ∧ ∀ x (hx : x ∈ K), r x ^ 2 = v ⟨x, hKO hx⟩ := by
  rintro ⟨r, hr, hrv⟩
  have hη : ∀ e : SingularSimplex X 1, range e ⊆ K → (windingOn v e : ZMod 2) =
      rootSheet (r (e (simplexVertex 1))) + rootSheet (r (e (simplexVertex 0))) := fun e he =>
    (congrArg Int.cast (windingOn_comp v ⟨fun t => ⟨e t, hKO (he ⟨t, rfl⟩)⟩, by fun_prop⟩)).trans
      ((isSheetLabel_rootSheet (v := v.comp ⟨inclusion hKO, continuous_inclusion hKO⟩)
        (w := ⟨K.domRestrict r, hr.domRestrict⟩) fun x => hrv x x.2).intCast_eq
          ⟨fun t => ⟨e t, he ⟨t, rfl⟩⟩, by fun_prop⟩)
  let β : SingularSimplex X 1 → ZMod 2 := fun e =>
    windingOn u e * rootSheet (r (e (simplexVertex 1)))
  have hβ : ∀ σ : SingularSimplex X 2, range σ ⊆ K →
      (EdgeTwist.trivial X (ZMod 2)).coboundary 1 β σ = cupTwo (windingOn u) (windingOn v) σ := by
    intro σ hσ
    have h3 := hη (σ.face 0) ((range_comp_subset_range _ σ).trans hσ)
    have h4 := windingOn_face u (hσ.trans hKO)
    rw [face_simplexVertex, face_simplexVertex, show (0 : Fin 3).succAbove 0 = 1 by decide,
      show (0 : Fin 3).succAbove 1 = 2 by decide] at h3
    rw [cupTwo, h3, EdgeTwist.coboundary_apply, Fin.sum_univ_three]
    simp only [β, face_simplexVertex, Canon.trivial_height, h4,
      show (0 : Fin 3).succAbove 1 = 2 by decide, show (1 : Fin 3).succAbove 1 = 2 by decide,
      show (2 : Fin 3).succAbove 1 = 1 by decide, CharTwo.neg_eq, one_pow, Units.val_one, one_mul,
      Int.cast_add]
    linear_combination (windingOn u (σ.face 0) : ZMod 2) * rootSheet (r (σ (simplexVertex 2))) *
      CharTwo.two_eq_zero (R := ZMod 2)
  obtain ⟨zf, rfl⟩ : ∃ zf : T.Simplex 2 →₀ ZMod 2, ⇑zf = z :=
    ⟨Finsupp.equivFunOnFinite.symm z, rfl⟩
  have hzf : (constantSystem X).simplexBdry T 1 zf = 0 :=
    DFunLike.coe_injective ((simplexBdry_constantSystem zf).trans hz)
  have h2 : linearCombination (ZMod 2) β (chainBoundary X (ZMod 2) 1
      (ofSimplices T (ZMod 2) (ZMod 2) 2 zf)) = 0 := by
    rw [← bdry_constantSystem, SpineCalculus.Singular.LocalSystem.bdry_ofSimplices, hzf, map_zero,
      map_zero]
  rw [EdgeTwist.linearCombination_boundary, linearCombination_ofSimplices] at h2
  refine zero_ne_one (h2.symm.trans (Eq.trans (Finset.sum_congr rfl fun s _ => ?_) h1))
  by_cases hs : zf s = 0
  · rw [hs, zero_mul, zero_mul]
  · exact congrArg _ (hβ _ (range_subset_iff.2 fun t => hzK ⟨s, hs,
      mem_simplex_iff_carrier_subset.1 (toSingular_mem_carrier T s t)⟩))

/-- A connected compact set in an open set of a four-manifold has a connected open neighbourhood
whose closure lies in the open set. -/
theorem exists_isConnected_between {N : ClosedFour} {P V : Set N.carrier} (hP : IsCompact P)
    (hPc : IsConnected P) (hV : IsOpen V) (hPV : P ⊆ V) :
    ∃ V₁, IsOpen V₁ ∧ IsConnected V₁ ∧ P ⊆ V₁ ∧ closure V₁ ⊆ V := by
  have : LocallyConnectedSpace N.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 4) N.carrier
  obtain ⟨W, hW, hPW, hWV⟩ := normal_exists_closure_subset hP.isClosed hV hPV
  obtain ⟨p, hp⟩ := hPc.nonempty
  exact ⟨connectedComponentIn W p, hW.connectedComponentIn,
    isConnected_connectedComponentIn_iff.2 (hPW hp),
    hPc.isPreconnected.subset_connectedComponentIn hp hPW,
    (closure_mono (connectedComponentIn_subset W p)).trans hWV⟩

end HandleCalculus.Gompf
