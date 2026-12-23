/-
All realisations of a piece in a disc have one map.
-/
import Canon.Lemmas.FloerLinks.TraceUnique
import Canon.Lemmas.FloerLinks.RootValue.DiscPieces
import Canon.Lemmas.FloerLinks.RootValue.RealisedEuler

/-!
# Realisations of a piece

Two foams between the same webs that are one piece over a strictly convex disc and walls outside
are one foam up to triangulation.  A facet has a triangle of the piece or is the facet of the
lower collar over a segment that leaves the disc, so the two foams agree in turns, thicknesses and
decorations, and have one map of state spaces.

## Main results

* `FloerLinks.TangleMaps.meets_bottomSide`: lower collars meet with one turn.
* `FloerLinks.TangleMaps.foamMap_eq_of_isRealizedBy`: **realisations of a piece have one map**.
-/

open GlFoam GlFoam.Triangulation FoamCat Set

namespace FloerLinks.TangleMaps

open Trace

set_option maxSynthPendingDepth 3

variable {N : ℕ} {Γ Γ' Γ'' : PlaneWeb} {U : Set (ℝ × ℝ)}

/-- The lower side over a segment is the low side of a triangle of a collar. -/
theorem exists_bottomSide_collar (W : FoamBetween Γ Γ') (e : Fin Γ.numEdges) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ r, ∀ k, W.vertex (W.bottomSide e).1 (k + r) =
      collarFan (Γ.head e) (Γ.tail e) 0 ε 0 k := by
  obtain ⟨ε, hε, fan, hfan, -⟩ := W.lower_collar
  obtain ⟨-, r, hr⟩ := hfan e 0
  have e₀ : W.vertex (fan (e, 0)) r = (Γ.head e, 0) := by rw [← zero_add r, hr 0]; rfl
  have e₁ : W.vertex (fan (e, 0)) (r + 1) = (Γ.tail e, 0) := by rw [add_comm, hr 1]; rfl
  obtain ⟨e', he'⟩ := (FoamBetween.exists_bottomSide W).choose_spec.2.1 (fan (e, 0), r)
    (congrArg Prod.snd e₀) (congrArg Prod.snd e₁)
  change (fan (e, 0), r) = W.bottomSide e' at he'
  obtain rfl : e' = e := Γ.eq_of_ends (by
    obtain ⟨h₁, h₂, -⟩ := W.bottomSide_spec e'
    rw [← he'] at h₁ h₂
    have h₁' := congrArg Prod.fst (h₁.symm.trans e₀)
    have h₂' := congrArg Prod.fst (h₂.symm.trans e₁)
    change Γ.head e' = Γ.head e at h₁'
    change Γ.tail e' = Γ.tail e at h₂'
    rw [h₁', h₂'])
  exact ⟨ε, hε.1, r, fun k => by rw [← he']; exact hr k⟩

/-- **The collars of two foams over one segment meet and are turned the same way.** -/
theorem meets_bottomSide (W : FoamBetween Γ Γ') (V : FoamBetween Γ Γ'') (e : Fin Γ.numEdges) :
    Meets W.vertex V.vertex (W.bottomSide e).1 (V.bottomSide e).1 ∧
      SameTurn W.vertex V.vertex (W.bottomSide e).1 (V.bottomSide e).1 := by
  obtain ⟨ε, hε, r, hr⟩ := exists_bottomSide_collar W e
  obtain ⟨ε', hε', r', hr'⟩ := exists_bottomSide_collar V e
  exact meets_of_collarFan hε hε' hr hr'

/-- A triangle over the disc recurs, renumbered, in every realisation of the piece. -/
theorem exists_twin_triangle {Δ Δ' : PlaneWeb} {T : LocalTerm N} {W : FoamBetween Γ Γ'}
    {V : FoamBetween Δ Δ'} (hW : T.IsRealizedBy U W) (hV : T.IsRealizedBy U V)
    {t : Fin W.numTriangles} (ht : ∀ i, (W.vertex t i).1 ∈ U) :
    ∃ t' r, (∀ i, (V.vertex t' i).1 ∈ U) ∧ (∀ k, V.vertex t' (k + r) = W.vertex t k) ∧
      V.thickness (V.toFoam.facet t') = W.thickness (W.toFoam.facet t) := by
  have hmem : (W.vertex t, W.thickness (W.toFoam.facet t)) ∈ T.pieces := by
    rw [hW.1]
    exact ⟨t, 0, ht, funext fun i => by rw [add_zero], rfl⟩
  rw [hV.1] at hmem
  obtain ⟨t', r, ht', e₁, e₂⟩ := hmem
  exact ⟨t', r, ht', fun k => (congrFun e₁ k).symm, e₂.symm⟩

/-- **Realisations of a piece have one map.**  Two foams between the same webs that are one piece
in a strictly convex closed disc and walls outside induce one map of state spaces. -/
theorem foamMap_eq_of_isRealizedBy {k : Type} [CommRing k] (hU : StrictConvex ℝ U)
    (hUc : IsClosed U) {T : LocalTerm N} {W V : FoamBetween Γ Γ'} (hW : T.IsRealizedBy U W)
    (hV : T.IsRealizedBy U V) :
    StateSpace.foamMap N k W = StateSpace.foamMap N k V := by
  classical
  have hsupp : foamSupport W = foamSupport V :=
    (RootValue.foamSupport_of_isRealizedBy hU hW).trans
      (RootValue.foamSupport_of_isRealizedBy hU hV).symm
  have S : SamePolyhedron W.toFoam V.toFoam :=
    ⟨.of_isEmbedded W.embedded, .of_isEmbedded V.embedded, hsupp⟩
  -- twins meet with one turn
  have twin : ∀ t, (∀ i, (W.vertex t i).1 ∈ U) → ∃ t', Meets W.vertex V.vertex t t' ∧
      SameTurn W.vertex V.vertex t t' ∧
      V.thickness (V.toFoam.facet t') = W.thickness (W.toFoam.facet t) ∧
      convexHull ℝ (range (W.vertex t)) ⊆ convexHull ℝ (range (V.vertex t')) := by
    intro t ht
    obtain ⟨t', r, -, hr, hth⟩ := exists_twin_triangle hW hV ht
    refine ⟨t', ⟨_, ⟨fun _ => 1 / 3, fun _ => by norm_num, by simp, rfl⟩,
      mem_inner_rotate hr (fun _ => by norm_num) (by simp)⟩, fun w => ?_, hth,
      convexHull_mono (range_subset_iff.2 fun i => ⟨i + r, hr i⟩)⟩
    rw [turnOf_rotate hr]
    rfl
  -- every triangle has the turn and the thickness of its partners
  have key : ∀ {t t'}, Meets W.vertex V.vertex t t' → SameTurn W.vertex V.vertex t t' ∧
      W.thickness (W.toFoam.facet t) = V.thickness (V.toFoam.facet t') := by
    intro t t' m
    by_cases ht : ∀ i, (W.vertex t i).1 ∈ U
    · obtain ⟨s', ms, hturn, hth, -⟩ := twin t ht
      refine ⟨(S.sameTurn_iff_of_facet rfl m ms).2 hturn, ?_⟩
      rw [← S.facetEquiv_facet m, S.facetEquiv_facet ms, hth]
    · obtain ⟨e, -, he⟩ := RootValue.exists_bottomSide_of_out hU hUc hW (not_forall.1 ht)
      obtain ⟨mb, hb⟩ := meets_bottomSide W V e
      refine ⟨(S.sameTurn_iff_of_facet he m mb).2 hb, ?_⟩
      rw [← S.facetEquiv_facet m, he, S.facetEquiv_facet mb, (W.bottomSide_spec e).2.2,
        (V.bottomSide_spec e).2.2]
  obtain ⟨-, hwall, -, hdot, site, hsite, hdec⟩ := hW
  obtain ⟨-, -, -, -, site', hsite', hdec'⟩ := hV
  -- the dots lie on partner facets
  have hsites : ∀ j, S.facetEquiv (site j) = site' j := fun j => by
    obtain ⟨hp, huniq⟩ := hsite j
    obtain ⟨t, ht⟩ := mem_iUnion.1 hp
    have hlocal : ∀ i, (W.vertex t i).1 ∈ U := by
      by_contra h
      exact (hwall t (not_forall.1 h) ht).1.2 (hdot _ (List.getElem_mem j.2))
    obtain ⟨t', m, -, -, hsub⟩ := twin t hlocal
    rw [← huniq t ht, S.facetEquiv_facet m]
    exact (hsite' j).2 t' (hsub ht)
  refine foamMap_eq_of_foamSupport_eq hsupp (fun m => (key m).1) fun {t t'} m => ⟨(key m).2, ?_⟩
  rw [hdec, hdec', map_prod]
  refine Finset.prod_congr ?_ fun j _ => ?_
  · ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hsites, ← S.facetEquiv_facet m,
      EmbeddingLike.apply_eq_iff_eq]
  · generalize (key m).2 = e
    generalize W.thickness (W.toFoam.facet t) = a at e ⊢
    subst e
    simp

end FloerLinks.TangleMaps
