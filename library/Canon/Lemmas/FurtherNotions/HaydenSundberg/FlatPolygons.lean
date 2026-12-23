/-
Polygons that checked moves lay out without crossings draw trivial links.
-/
import Canon.Knot.Movie
import Canon.Lemmas.Diagram.LoopReversal
import Canon.Lemmas.Diagram.NumberedUnique.IntegerPolygons
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Knot.PolygonChain.Isotopy

/-!
# Polygons without crossings

A link whose vertical projection is an embedded curve is trivial.  So a code that is drawn by
polygons is a diagram of the trivial link, if checked moves take the polygons to others whose
shadows are simple and disjoint.

## Main results

* `FurtherNotions.HaydenSundberg.isotopicB_unlink_of_isRoundedBy`: polygons with embedded shadows.
* `FurtherNotions.HaydenSundberg.isotopicB_unlink_of_run`: codes drawn by polygons.
* `FurtherNotions.HaydenSundberg.isotopicB_unlink_of_numCrossings_eq_zero`: codes without crossings.
-/

noncomputable section

open Diagram Diagram.IntPolygons Knot Knot.PolygonChain Set
open scoped Manifold

namespace FurtherNotions.HaydenSundberg

variable {k : ℕ}

/-- Near polygons with simple disjoint shadows there is a link with embedded projection. -/
theorem exists_isNear_injective {m : Fin k → ℕ}
    {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}
    (h : InjOn (fun p => polygonShadow (polygonPoint v p)) (univ ×ˢ Ico (0 : ℝ) 1))
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k,
      IsNear (fun j => polygonLoop (v j)) ρ ε M ∧ (∀ i t, vertProj (deriv (M i) t) ≠ 0) ∧
        ∀ i j s t, vertProj (M i s) = vertProj (M j t) → SameParam i j s t := by
  obtain ⟨r, -, -, M, hM, hnear⟩ := exists_isRounding
    (fun p hp q hq e => h hp hq (congrArg polygonShadow e))
    (fun p hp q hq hne e => absurd (h hp hq e) hne) one_pos hρ hε
  refine ⟨M, hnear, hM.vertProj_deriv_ne, fun i j θ φ e => ?_⟩
  obtain ⟨s, rfl⟩ : ∃ s, polygonAngle (m i) s = θ := ⟨_, polygonAngle_mul_div (m i) θ⟩
  obtain ⟨t, rfl⟩ : ∃ t, polygonAngle (m j) t = φ := ⟨_, polygonAngle_mul_div (m j) φ⟩
  by_contra hne
  have hne' : polygonPosition m i s ≠ polygonPosition m j t := fun e' =>
    hne (sameParam_polygonAngle_iff.2 e')
  exact hne' (h (polygonPosition_mem i s) (polygonPosition_mem j t)
    (hM.polygonShadow_eq_of_vertProj_eq e hne').2.2)

/-- The shadows of the polygons of a state, at height zero. -/
def shadowState (S : List (List Point)) : List (List Point) :=
  S.map (List.map fun p => (p.1, p.2.1, 0))

/-- The links around polygons with embedded shadows are trivial, in every numbering. -/
theorem isotopicB_unlink_of_isRoundedBy {T : List (List Point)} (hlen : T.length = k)
    (hE : (polyLink k 1 T).Embedded) (hT : IsValid (shadowState T))
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : IsRoundedBy (polyLink k 1 T) L) (σ : Equiv.Perm (Fin k)) :
    (L.reindex σ).IsotopicB (unlink k) := by
  -- the vertices as functions on finite sets of indices
  have hex : ∀ j : Fin k, ∃ (n : ℕ) (u : Fin (n + 1) → Point), T.getD j [] = List.ofFn u := by
    intro j
    have h3 := hE.three_le j
    rw [polyLink, List.length_map] at h3
    generalize T.getD j [] = l at h3 ⊢
    cases l with
    | nil => simp at h3
    | cons a l => exact ⟨l.length, (a :: l).get, (List.ofFn_get _).symm⟩
  choose m u hu using hex
  have heq : polyLink k 1 T = fun j => List.ofFn (vertices 1 u j) := by
    funext j
    simp only [polyLink, hu j, List.map_ofFn]
    congr 1
  have hflat : polyLink k 1 (shadowState T) =
      fun j => List.ofFn (vertices 1 (fun j l => ((u j l).1, (u j l).2.1, 0)) j) := by
    funext j
    have hj : (shadowState T).getD j [] = (T.getD j []).map fun p => (p.1, p.2.1, 0) :=
      List.getD_map _ [] _
    simp only [polyLink, hj, hu j, List.map_ofFn]
    congr 1
  have hv : ∀ j, Function.Injective (vertices 1 u j) := fun j =>
    List.nodup_ofFn.1 (by simpa only [heq] using hE.nodup j)
  -- the shadows are embedded
  have hF := hT.embedded one_pos (n := k) (by rw [shadowState, List.length_map, hlen])
  rw [hflat] at hF
  have hsh : InjOn (fun p => polygonShadow (polygonPoint (vertices 1 u) p))
      (univ ×ˢ Ico (0 : ℝ) 1) := by
    intro p hp q hq e
    refine injOn_polygonPoint (fun j => List.nodup_ofFn.1 (hF.nodup j)) hF hp hq ?_
    simp only [polygonShadow, Prod.mk.injEq] at e
    obtain ⟨e0, e1⟩ := e
    obtain ⟨p, x⟩ := p
    obtain ⟨q, y⟩ := q
    simp only [(point_eq _ _).1, (point_eq _ _).2.1] at e0 e1
    ext l
    fin_cases l
    · show polygonPoint _ (p, x) 0 = polygonPoint _ (q, y) 0
      rw [(point_eq p x).1, (point_eq q y).1]
      exact e0
    · show polygonPoint _ (p, x) 1 = polygonPoint _ (q, y) 1
      rw [(point_eq p x).2.1, (point_eq q y).2.1]
      exact e1
    · show polygonPoint _ (p, x) 2 = polygonPoint _ (q, y) 2
      rw [(point_eq p x).2.2, (point_eq q y).2.2]
      simp [tail, head]
  -- a link with embedded projection in the same class
  obtain ⟨ρ, hρ, ε, hε, H⟩ := PD.exists_forall_isotopic_of_isNear_polygonLoop
    (injOn_polygonPoint hv (heq ▸ hE))
  obtain ⟨M, hM, himm, hinj⟩ := exists_isNear_injective hsh hρ hε
  have hiso : L.IsotopicB M := by
    rw [heq] at hL hE
    exact hL.isotopic (isRoundedBy_ofFn hv ⟨ρ, hρ, ε, hε, fun L' hL' => H L' M hL' hM⟩) hE
  have himm' : ∀ i t, vertProj (deriv (M.reindex σ i) t) ≠ 0 := fun i => himm (σ i)
  have hinj' : ∀ i j s t, vertProj (M.reindex σ i s) = vertProj (M.reindex σ j t) →
      SameParam i j s t := fun i j s t e => by
    obtain ⟨h1, h2⟩ := hinj (σ i) (σ j) s t e
    exact ⟨σ.injective h1, h2⟩
  exact (hiso.reindex σ).trans
    ((PlaneDiagram.isDiagramOf_ofLinkInjective _ himm' hinj').isotopic_unlink_of_crossings_eq_empty
      (PlaneDiagram.crossings_ofLinkInjective _ himm' hinj'))

/-- **Codes of trivial links.**  If polygons draw an oriented code and checked moves take them to
polygons with embedded shadows, then the link of every frame of the code is trivial. -/
theorem isotopicB_unlink_of_run {D : PD} {o : D.Orientation} {m : Fin k → ℕ}
    {u : (j : Fin k) → Fin (m j + 1) → ℤ × ℤ × ℤ}
    {A B : Fin D.numCrossings → Σ j : Fin k, Fin (m j + 1)} {ε : Fin D.numCrossings → ℤˣ}
    (hD : Draws D u A B ε) (ho : ∀ d, o.out d = decide (direction u A B ε d = 1))
    {S T : List (List Point)} {steps : List Step} (hlen : S.length = k) (hS : IsValid S)
    (hu : ∀ j : Fin k, S.getD j [] = List.ofFn (u j)) (hrun : run steps S = some T)
    (hT : IsValid (shadowState T)) (G : Frame ⟨D, o⟩) :
    G.n = k ∧ G.link.IsotopicB (unlink G.n) := by
  obtain ⟨o', L, P, par, ho', hm, hP, hnear⟩ := hD.exists_marking one_pos
  obtain rfl : o' = o := by
    have hout : o'.out = o.out := funext fun d => (ho' d).trans (ho d).symm
    have : IsEmpty (Fin D.loops) := by
      rw [hD.loops]
      infer_instance
    obtain ⟨out, he, hop, dir⟩ := o'
    cases hout
    congr 1
    exact Subsingleton.elim _ _
  have hn : G.n = k := by
    have h1 : D.Presents o' G.diagram := ⟨_, _, G.isMarking⟩
    have h2 : D.Presents o' P := ⟨_, _, hm⟩
    exact h1.numComponents_eq.symm.trans h2.numComponents_eq
  refine ⟨hn, ?_⟩
  obtain ⟨n, link, diagram, hproj, comp, par', hm', loop⟩ := G
  obtain rfl : n = k := hn
  have heq : polyLink n 1 S = fun j => List.ofFn (vertices 1 u j) := by
    funext j
    simp only [polyLink, hu j, List.map_ofFn]
    congr 1
  have hE := hS.embedded one_pos hlen
  have hv : ∀ j, Function.Injective (vertices 1 u j) := fun j =>
    List.nodup_ofFn.1 (by simpa only [heq] using hE.nodup j)
  obtain ⟨hlen', hE', hclass⟩ := spec_of_run one_pos hlen hE hrun
  obtain ⟨σ, -, hσ⟩ := hm'.exists_isotopicB_reindex hm ⟨link, .refl _, hproj⟩ hP
  exact hσ.trans (isotopicB_unlink_of_isRoundedBy hlen' hE' hT
    (hclass L (heq ▸ isRoundedBy_ofFn hv hnear)) σ)

/-- The link of a frame of a code without crossings is trivial, with one component for each loop
of the code. -/
theorem isotopicB_unlink_of_numCrossings_eq_zero {X : Σ P : PD, P.Orientation}
    (h : X.1.numCrossings = 0) (G : Frame X) :
    G.n = X.1.loops ∧ G.link.IsotopicB (unlink G.n) := by
  have h0 : G.diagram.crossings = ∅ := by
    have : IsEmpty X.1.Crossing := by
      change IsEmpty (Fin X.1.numCrossings)
      rw [h]
      infer_instance
    have hb := G.isMarking.2.2.2.2.1
    rw [univ_eq_empty_iff.2 this] at hb
    simpa using hb.image_eq.symm
  refine ⟨?_, PlaneDiagram.IsDiagramOf.isotopic_unlink_of_crossings_eq_empty
    ⟨G.link, .refl _, G.isProjectionOf⟩ h0⟩
  rw [G.isMarking.2.2.2.2.2.2, h0]
  simp

end FurtherNotions.HaydenSundberg

end
