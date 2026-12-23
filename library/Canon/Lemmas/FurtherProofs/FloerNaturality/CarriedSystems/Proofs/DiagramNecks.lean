/-
Short necks on the surface of an analytic diagram, read over the surface of another diagram.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.OwnVertices
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PlacesOver
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.ReadNecks

/-!
# Necks on the surface of an analytic diagram

The surface of an analytic diagram marks the surface of a pointed diagram, with the circles that are
carried to those of the analytic diagram.  A short neck on the analytic diagram is a short neck over
this marked surface, and the circles and generators of the two necks are carried to each other.

## Main definitions

* `FurtherProofs.FloerNaturality.diagramPlace`: the disc of the analytic diagram, over that of the
  pointed one.

## Main results

* `FurtherProofs.FloerNaturality.isCarriedDiagram_diagramPlace`: the circles of the necks.
* `FurtherProofs.FloerNaturality.carries_diagramPlace`: the generators of the necks.
* `FurtherProofs.FloerNaturality.IsShortNeck.isNeckOver_imageCircles`: the necks.
-/

open CategoryTheory Set Function Metric HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.Stab
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- **Tuples with one more point** are carried to such tuples. -/
theorem Carries.gluePoint {S S' R R' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    [TopologicalSpace R] [TopologicalSpace R'] {n n' : ℕ} {h : S → S'} {k : R → R'}
    {e : OpenPartialHomeomorph S R} {e' : OpenPartialHomeomorph S' R'}
    {x : SymmetricProductSpace S n} {y : SymmetricProductSpace S' n'} (hx : Carries h x y)
    (he : ∀ a ∈ SymmetricProductSpace.points x, k (e a) = e' (h a)) {p : R} {p' : R'}
    (hp : k p = p') : Carries k (Stab.gluePoint e (x, p)) (Stab.gluePoint e' (y, p')) := by
  obtain ⟨q, σ, rfl, rfl⟩ := hx
  subst hp
  refine ⟨Fin.cons p (e ∘ q), (finSuccEquiv n').trans (σ.optionCongr.trans (finSuccEquiv n).symm),
    (gluePoint_mk q p).symm, Eq.trans ?_ (gluePoint_mk (e := e') (h ∘ q ∘ σ) (k p)).symm⟩
  refine congrArg SymmetricProductSpace.mk (funext fun i => Fin.cases ?_ (fun j => ?_) i)
  · simp
  · simpa using he _ (SymmetricProductSpace.mem_points_mk.2 ⟨σ j, rfl⟩)

/-- Equal places on equal diagrams have the same model. -/
theorem NeckPlace.model_eq_of_eq {D D' : PointedDiagram} (e : D = D') {N : NeckPlace D}
    {N' : NeckPlace D'} {c : BoundaryCoordinates D.Surface 1}
    {c' : BoundaryCoordinates D'.Surface 1} {l : ℝ} {hc : IsShrunkCoordinate c N.coord l}
    {hc' : IsShrunkCoordinate c' N'.coord l} (h : HEq c c') : N.model hc = N'.model hc' := by
  subst e
  obtain rfl := eq_of_heq h
  rfl

variable {X : BasedThreeManifold} {n : AnalyticDiagram X.orientation} {hd : 0 < n.genus + 1 - 1}
  {E : PointedDiagram} {ψ : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n.Surface}
  (hψ : IsOrientationPreservingOn ψ univ) (hk : E.k = 1) {m : Fin E.k}
  (hm : ψ (E.w m) = n.basepoint) (hE : E.d = n.genus + 1 - 1)
  {ha : IsDiagramFamily E (imageCircles (P := AnalyticBridge.pointed n hd) ψ.symm hE n.lower)}
  {hb : IsDiagramFamily E (imageCircles (P := AnalyticBridge.pointed n hd) ψ.symm hE n.upper)} {hx}
  {N : NeckPlace (withCircles ha hb hx)} {c : BoundaryCoordinates E.Surface 1}
  (hc : IsShrunkCoordinate c N.coord (1 / 2)) {N₁ : NeckPlace (AnalyticBridge.pointed n hd)}
  (hN : IsMatched N.coord N₁.coord ψ) {t : ℝ} (ht : 0 ≤ t) {c' : BoundaryCoordinates n.Surface 1}
  (hc' : IsShrunkCoordinate c' N₁.coord (Real.exp (-t) / 2))

/-- The disc of a diagram, for the circles that are carried to those of the diagram. -/
def diagramPlace : PlaceOver N (⟨n.Surface, ψ, hψ⟩ : MarkedSurface E.Surface) where
  place := ⟨N₁.coord, N₁.target, N₁.disjoint_of_eq (markedDiagram_imageCircles hψ hk hm hE).symm
    HEq.rfl⟩
  isMatched := hN
  length := t
  length_nonneg := ht
  coord := c'
  isShrunkCoordinate := hc'

/-- **The circles of the necks** are carried to each other. -/
theorem isCarriedDiagram_diagramPlace :
    IsCarriedDiagram (N.model hc) (N₁.model hc')
      ((diagramPlace hψ hk hm hE hN ht hc').surface hc).map := by
  obtain ⟨hl, hu, hw⟩ := (diagramPlace hψ hk hm hE hN ht hc').surface_comp hc
  have e : (diagramPlace hψ hk hm hE hN ht hc').model = N₁.model hc' :=
    NeckPlace.model_eq_of_eq (markedDiagram_imageCircles hψ hk hm hE) HEq.rfl
  have key : ∀ {D D' : PointedDiagram}, D = D' →
      HEq (range (range ∘ D.lower)) (range (range ∘ D'.lower)) ∧
        HEq (range (range ∘ D.upper)) (range (range ∘ D'.upper)) := by
    rintro D _ rfl
    exact ⟨HEq.rfl, HEq.rfl⟩
  have : Subsingleton (Fin E.k) := by rw [hk]; infer_instance
  refine ⟨hk, rfl, MarkedSurface.isOrientationPreservingOn _, fun i i' => (hw i).trans ?_,
    (congrArg range (funext fun i => congrArg range (hl i))).trans (eq_of_heq (key e).1),
    (congrArg range (funext fun i => congrArg range (hu i))).trans (eq_of_heq (key e).2)⟩
  exact congrArg (oldMap c') (Subsingleton.elim m i ▸ hm)

/-- Off the disc the diffeomorphism of the necks is that of the surfaces. -/
theorem diagramPlace_oldMap {a : E.Surface} (h : a ∉ (N.coord.coord 0).source) :
    ((diagramPlace hψ hk hm hE hN ht hc').surface hc).map (oldMap c a) = oldMap c' (ψ a) :=
  (sewnDiffeomorph_oldMap ((diagramPlace hψ hk hm hE hN ht hc').isMatched_coord hc)
    (oldMap_source c ▸ notMem_small_disc c fun h' => h ((hc.mem_source _).1 h').1)).trans
      (congrArg _ (stretchedSurface_map _ _ (.inl h)))

/-- Off the disc of the torus the diffeomorphism of the necks is the identity. -/
theorem diagramPlace_newMap {y : AngleTorus} (h : y ∈ (newMap c).source) :
    ((diagramPlace hψ hk hm hE hN ht hc').surface hc).map (newMap c y) = newMap c' y :=
  sewnDiffeomorph_newMap ((diagramPlace hψ hk hm hE hN ht hc').isMatched_coord hc) h

/-- **The generators of the necks** are carried to each other. -/
theorem carries_diagramPlace {x : (withCircles ha hb hx).Generator}
    {x' : (AnalyticBridge.pointed n hd).Generator} (h : Carries ψ x.1 x'.1) :
    Carries ((diagramPlace hψ hk hm hE hN ht hc').surface hc).map
      (modelGenerator (D := withCircles ha hb hx) hc.target
        (disjoint_source_of_shrunk hc N.disjoint) x).1
      (modelGenerator hc'.target (disjoint_source_of_shrunk hc' N₁.disjoint) x').1 := by
  refine Carries.gluePoint h (fun a ha => diagramPlace_oldMap hψ hk hm hE hc hN ht hc' fun h' => ?_)
    (diagramPlace_newMap hψ hk hm hE hc hN ht hc' (newMap_source c hc.target ▸
      notMem_small_disc torusCoordinates (mk_notMem_torusCoord_source 1).1))
  obtain ⟨p, hp, hpx⟩ := x.2.1
  rw [← hpx] at ha
  obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 ha
  exact disjoint_left.1 N.disjoint h' (Or.inl (Or.inl (mem_iUnion.2 ⟨k, hp k⟩)))

variable {A : AnalyticData (withCircles ha hb hx)}
  (hV : HEq (markedData (D := withCircles ha hb hx) ⟨n.Surface, ψ, hψ⟩ A).nearDiagonal
    n.nearDiagonal)
  (hg : HEq (markedData (D := withCircles ha hb hx) ⟨n.Surface, ψ, hψ⟩ A).metric n.metric)
  {J : n.StructurePath} {U : Set AngleTorus} {K : ℝ≥0} {b : ℝ}
  {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} {X₀ : MarkedSurface (ModelSurface c')}
  {A₀ : AnalyticData (N₁.model hc')}
  {Q₀ : (markedDiagram (N₁.model hc') X₀).target.Path (n.genus + 1 - 1 + 1)}

include hV hg in
/-- **Short necks on a diagram** are short necks over a marked surface. -/
theorem IsShortNeck.isNeckOver_imageCircles (hb' : Real.exp (-t) / 2 ≤ b)
    (h : IsShortNeck N₁ hc' (AnalyticBridge.data n hd) J U K b P X₀ A₀ Q₀) :
    IsNeckOver (D := withCircles ha hb hx) (Z := ⟨n.Surface, ψ, hψ⟩) N hc A
      (castPath (S := n.Surface) hE.symm J) U K 1 P b
      (markedThrough ((diagramPlace hψ hk hm hE hN ht hc').surface hc) X₀)
      (castPath (S := X₀.Carrier) (congrArg (· + 1) hE.symm) Q₀) := by
  have e := markedDiagram_imageCircles hψ hk hm hE (ha := ha) (hb := hb) (hx := hx)
  let N' : NeckPlace (markedDiagram (withCircles ha hb hx) ⟨n.Surface, ψ, hψ⟩) :=
    ⟨N₁.coord, N₁.target, N₁.disjoint_of_eq e.symm HEq.rfl⟩
  obtain ⟨A', h'⟩ := h.exists_of_eq (N₂ := N') (c₂ := c') hc'
    (A₂ := markedData (D := withCircles ha hb hx) ⟨n.Surface, ψ, hψ⟩ A)
    (J₂ := castPath (S := n.Surface) hE.symm J)
    (X₂ := X₀) (Q₂ := castPath (S := X₀.Carrier) (congrArg (· + 1) hE.symm) Q₀) e.symm HEq.rfl
    HEq.rfl hV.symm hg.symm (castPath_heq _ _).symm HEq.rfl (castPath_heq _ _).symm
  exact IsNeckOver.mk (D := withCircles ha hb hx) (Z := ⟨n.Surface, ψ, hψ⟩) N' hN t ht hb' hc' N'
    ⟨one_pos, le_rfl, N'.target, N'.target, fun x => ⟨fun hx => ⟨hx, by
      simpa [N'.target] using (N'.coord.coord 0).map_source hx⟩, And.left⟩, fun x _ => by simp⟩
    hc' X₀ A' _ h'

end FurtherProofs.FloerNaturality

end
