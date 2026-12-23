/-
The links after the band moves are isotopic to two round circles.
-/
import Canon.Bridge.Proofs.BarNatan.StepData
import Canon.Knot.BallSurface.Proofs.DiscDeaths
import Canon.Knot.BallSurface.Proofs.Khovanov.SameCodes
import Canon.Knot.BallSurface.Proofs.PolygonLinks
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.BandPolygons

/-!
# The unlinks after the band moves

The link of every frame of the diagram after a band move is isotopic to round circles side by
side: checked moves carry the polygons of the diagram to two triangles with disjoint shadows, and
links without crossings are isotopic.

## Main results

* `FurtherProofs.DiscPair.exists_isotopicB_roundCircles`.
-/

noncomputable section

open Diagram hiding roundCircle
open Diagram.IntPolygons Knot.PolygonChain Set
open Canon (LinkDiagram)
open FarFloer.HaydenSundberg Knot.HaydenSundberg
open scoped Manifold

namespace FurtherProofs.DiscPair

/-- The vertices of the triangles. -/
def trianglePoint (i : Fin 2) (j : Fin 2) (l : Fin 3) : ℤ × ℤ × ℤ :=
  ((bandTriangles i).getD j []).getD l (0, 0, 0)

/-- Their shadows, drawn at height zero. -/
def shadowPoint (i : Fin 2) (j : Fin 2) (l : Fin 3) : ℤ × ℤ × ℤ :=
  ((trianglePoint i j l).1, (trianglePoint i j l).2.1, 0)

/-- The triangles have disjoint shadows. -/
theorem injOn_shadow (i : Fin 2) :
    InjOn (fun p => polygonShadow (polygonPoint (vertices 1 (trianglePoint i)) p))
      ((univ : Set (Σ _ : Fin 2, Fin 3)) ×ˢ Ico (0 : ℝ) 1) := by
  have hv : ∀ j, Function.Injective (vertices 1 (shadowPoint i) j) := fun j a b e => by
    have h : shadowPoint i j a = shadowPoint i j b := point_injective one_pos e
    clear e
    revert h
    revert i j a b
    decide +kernel
  have hE : PolyLink.Embedded fun j => List.ofFn (vertices 1 (shadowPoint i) j) := by
    rw [← polyLink_eq_ofFn (m := fun _ : Fin 2 => 2)
      (S := List.ofFn fun j => List.ofFn (shadowPoint i j)) (by clear hv; revert i; decide +kernel)]
    exact IsValid.embedded one_pos (by clear hv; revert i; decide +kernel) rfl
  intro p hp q hq e
  refine Knot.injOn_polygonPoint (m := fun _ => 2) hv hE hp hq ?_
  simp only [polygonShadow, Prod.mk.injEq] at e
  ext l
  fin_cases l <;>
    simp [polygonPoint, Knot.polygonPath, vertices, IntPolygon.vertices, shadowPoint,
      AffineMap.lineMap_apply_module] at e ⊢
  · exact e.1
  · exact e.2

/-- A link rounded by the triangles has a diagram without crossings. -/
theorem exists_triangleLink (i : Fin 2) (hE : (polyLink 2 1 (bandTriangles i)).Embedded) :
    ∃ (o : twoLoops.Orientation)
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2)
      (P : PlaneDiagram 2) (comp : twoLoops.Dart → Fin 2) (par : twoLoops.Dart → ℝ),
      twoLoops.IsMarking o P comp par ∧ P.IsProjectionOf L ∧
      Knot.IsRoundedBy (polyLink 2 1 (bandTriangles i)) L := by
  have heq := polyLink_eq_ofFn (m := fun _ : Fin 2 => 2) (u := trianglePoint i)
    (S := bandTriangles i) (by clear hE; revert i; decide +kernel)
  have hv : ∀ j, Function.Injective (vertices 1 (trianglePoint i) j) := fun j a b e => by
    have h : trianglePoint i j a = trianglePoint i j b := point_injective one_pos e
    clear e heq hE
    revert h
    revert i j a b
    decide +kernel
  have hi := Knot.injOn_polygonPoint (m := fun _ => 2) hv (heq ▸ hE)
  obtain ⟨ρ, hρ, δ, hδ, HN⟩ := PD.exists_forall_isotopic_of_isNear_polygonLoop hi
  obtain ⟨r, -, hle, L, hL, hnear⟩ := exists_isRounding hi
    (fun p hp q hq hne e => absurd (injOn_shadow i hp hq e) hne) one_pos hρ hδ
  let a : Fin twoLoops.numCrossings → (Σ _ : Fin 2, Fin 3) × ℝ := Fin.elim0
  have hinj : Function.Injective (Sum.elim a a) := fun x => Sum.elim Fin.elim0 Fin.elim0 x
  have hsh : ∀ p ∈ (univ : Set (Σ _ : Fin 2, Fin 3)) ×ˢ Ico (0 : ℝ) 1,
      ∀ q ∈ (univ : Set (Σ _ : Fin 2, Fin 3)) ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint (vertices 1 (trianglePoint i)) p) =
        polygonShadow (polygonPoint (vertices 1 (trianglePoint i)) q) →
        ∃ c, (p = a c ∧ q = a c) ∨ (p = a c ∧ q = a c) :=
    fun p hp q hq hne e => absurd (injOn_shadow i hp hq e) hne
  let ε : Fin twoLoops.numCrossings → ℤˣ := Fin.elim0
  have hl : twoLoops.loops = (Finset.univ.filter fun j : Fin 2 =>
      ∀ c, (a c).1.1 ≠ j ∧ (a c).1.1 ≠ j).card := by decide
  obtain ⟨o, P, ho, hP, -⟩ := hL.exists_presents (ε := ε) hinj (fun c => c.elim0) hsh
    (fun d => d.1.elim0) hl fun c => c.elim0
  have hm := hL.isMarking (ε := ε) hinj (fun c => c.elim0) hsh (fun d => d.1.elim0) hl
    (fun c => c.elim0) hP ho
  refine ⟨o, L, P, _, _, hm, hP, ?_⟩
  rw [heq]
  exact Knot.isRoundedBy_ofFn hv ⟨ρ, hρ, δ, hδ, fun L' hL' => HN L' L hL' hnear⟩

/-- The centres of two round circles side by side. -/
def circleCentre (j : Fin 2) : EuclideanSpace ℝ (Fin 3) := !₂[4 * (j : ℕ), 0, 0]

/-- Two round circles side by side have a diagram without crossings. -/
theorem exists_circleLink :
    ∃ (Q : PD) (o : Q.Orientation)
      (R : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2)
      (P : PlaneDiagram 2) (comp : Q.Dart → Fin 2) (par : Q.Dart → ℝ),
      Q.numCrossings = 0 ∧ Q.loops = 2 ∧ Q.IsMarking o P comp par ∧ P.IsProjectionOf R ∧
      ∀ j s, R j s = roundCircle (circleCentre j) 1 1 s := by
  obtain ⟨himm, hinj⟩ := roundCircle_projection (c := circleCentre) (σ := fun _ => 1) one_pos
    (fun _ => .inl rfl) (by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp [circleCentre] at h ⊢)
  let R : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 2 :=
    Knot.Link.ofContDiff (fun j => roundCircle (circleCentre j) 1 1)
      (fun j => contDiff_euclidean.2 fun k => by
        fin_cases k <;> simp [roundCircle] <;> fun_prop)
      (fun j s => by simp [roundCircle])
      (fun j s h => himm j s (by rw [h]; ext k; fin_cases k <;> simp [vertProj]))
      fun i j s t h => hinj i j s t (congrArg vertProj h)
  have hR : ∀ j s, R j s = roundCircle (circleCentre j) 1 1 s := fun _ _ => rfl
  have himm' : ∀ j t, vertProj (deriv (R j) t) ≠ 0 := himm
  have hinj' : ∀ i j s t, vertProj (R i s) = vertProj (R j t) → SameParam i j s t := hinj
  obtain ⟨Q, o, comp, par, hm⟩ := PD.exists_presents (PlaneDiagram.ofLinkInjective R himm' hinj')
  refine ⟨Q, o, R, _, comp, par, ?_, ?_, hm, PlaneDiagram.isProjectionOf_ofLink _ _ _ _, hR⟩
  · rw [hm.numCrossings_eq, PlaneDiagram.crossingNumber_ofLinkInjective]
  · rw [hm.2.2.2.2.2.2, PlaneDiagram.crossings_ofLinkInjective]
    simp

/-- The polygons are run through in the direction of the diagram. -/
theorem direction_band (i : Fin 2) (d : Fin 17 × ZMod 4) :
    decide (direction (bandPoint i) (bandUnder i) (bandOver i) (fun _ => 1) d = 1) =
      knotOut d.1 d.2 := by
  have h0 : ∀ d : Fin 17 × ZMod 4, decide (direction (bandPoint 0) (bandUnder 0)
      (bandOver 0) (fun _ => 1) d = 1) = knotOut d.1 d.2 := by decide +kernel
  have h1 : ∀ d : Fin 17 × ZMod 4, decide (direction (bandPoint 1) (bandUnder 1)
      (bandOver 1) (fun _ => 1) d = 1) = knotOut d.1 d.2 := by decide +kernel
  revert d
  revert i
  exact Fin.forall_fin_two.2 ⟨h0, h1⟩

/-- **The links after the band moves are trivial**: the link of every frame is isotopic to two
round circles side by side. -/
theorem exists_isotopicB_roundCircles (i : Fin 2) (G : Knot.Frame (bandCode i)) :
    ∃ (R : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) G.n)
      (e : Fin G.n ≃ Fin 2), G.link.IsotopicB R ∧
        ∀ j s, R j s = roundCircle (circleCentre (e j)) 1 1 s := by
  obtain ⟨o, L₀, P₀, par₀, ho, hm₀, hP₀, hnear⟩ := (draws_bandPD i).exists_marking one_pos
  obtain rfl : o = (bandCode i).2 := by
    have hout : o.out = (bandCode i).2.out := funext fun d => (ho d).trans (direction_band i d)
    obtain ⟨out, he, hop, dir⟩ := o
    cases hout
    congr 1
    exact funext fun l => l.elim0
  -- the frame has two components
  have hn : G.n = 2 := by
    obtain ⟨L', -, hP⟩ := hP₀
    exact (LinkDiagram.IsProjectionOf.numComponents_eq
      (D := (bandCode i).1.toLinkDiagram (bandCode i).2) (L := G.link.toPeriodOne)
      ⟨G.toDrawing.generic, G.toDrawing.strand,
        G.isMarking.isProjectionVia_markingStrand G.isProjectionOf⟩).symm.trans
      (LinkDiagram.IsProjectionOf.numComponents_eq
        (D := (bandCode i).1.toLinkDiagram (bandCode i).2) (L := L'.toPeriodOne)
        ⟨hP.isGeneric_toPeriodOne, _, hm₀.isProjectionVia_markingStrand hP⟩)
  obtain ⟨n, L, D, hD, comp, par, hm, loop⟩ := G
  obtain rfl : n = 2 := hn
  have hlist : ∀ j : Fin 2, (bandVertices i).getD j [] = List.ofFn (bandPoint i j) := by
    clear * -
    revert i
    decide +kernel
  have hE₀ : (polyLink 2 1 (bandVertices i)).Embedded := by
    rw [polyLink_eq_ofFn hlist]
    exact embedded_of_injOn_polygonPoint (by decide) ((draws_bandPD i).injOn_polygonPoint one_pos)
  have hv : ∀ j, Function.Injective (vertices 1 (bandPoint i) j) := fun j a b e => by
    have h := hE₀.nodup j
    rw [polyLink_eq_ofFn hlist] at h
    exact List.nodup_ofFn.1 h e
  obtain ⟨-, hE, hclass⟩ :=
    spec_of_run (n := 2) one_pos (by clear * -; revert i; decide) hE₀ (bandMoves_run i)
  have hT := hclass L₀ (by rw [polyLink_eq_ofFn hlist]; exact Knot.isRoundedBy_ofFn hv hnear)
  obtain ⟨o₁, L₁, P₁, comp₁, par₁, hm₁, hP₁, hF⟩ := exists_triangleLink i hE
  obtain ⟨Q, o₂, R, P₂, comp₂, par₂, hc, hl, hm₂, hP₂, hR⟩ := exists_circleLink
  -- the diagrams without crossings have the same code
  let M : (twoLoops.toLinkDiagram o₁).Relabelling (Q.toLinkDiagram o₂) :=
    { crossing := finCongr hc.symm
      circle := finCongr hl.symm
      isPositive_eq := fun c => c.elim0
      edge_eq := fun x => x.1.elim0 }
  obtain ⟨τ, hτ⟩ := exists_isotopicB_of_relabelling M hm₁ hm₂ ⟨L₁, .refl L₁, hP₁⟩ ⟨R, .refl R, hP₂⟩
  obtain ⟨σ, hσ⟩ := exists_isotopicB_of_relabelling
    (Canon.LinkHomology.identityRelabelling _) hm₀ hm hP₀ ⟨L, .refl L, hD⟩
  have h := (hσ.symm.trans ((hT.isotopic hF hE).trans hτ)).reindex σ⁻¹
  rw [Knot.Link.reindex_reindex, mul_inv_cancel] at h
  exact ⟨_, σ⁻¹.trans τ, h, fun j s => hR _ s⟩

end FurtherProofs.DiscPair

end
