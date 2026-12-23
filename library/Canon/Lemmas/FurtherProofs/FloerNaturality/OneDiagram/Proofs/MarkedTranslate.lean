/-
Small translates on marked surfaces.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.DomainOrder
import Canon.Lemmas.FurtherTheory.FloerNaturality.Translate.Proofs.CarriedWaves
import Canon.Lemmas.FurtherTheory.FloerNaturality.Translate.Proofs.WaveTranslate
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.Proofs.NearbyTriangles
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerApplications.Signs.Finger.FingerRegions

/-!
# Small translates on marked surfaces

A small translate of a family of circles stays one when the complex structure of the surface
changes.  When the domains of a pair are ordered by their indices, so are those of the pair with the
translate.

## Main results

* `FurtherProofs.FloerNaturality.isWaveTranslate_marked`: translates on marked surfaces.
* `FurtherProofs.FloerNaturality.hasDomainOrder_of_isWaveTranslate`: orders of domains pass.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.SymFamily
  FurtherTheory.FloerNaturality
open FloerTheory.AbsoluteGrading (mapTriangleClass)
open FloerAnalysis.FlavourLevels (IsClassClosed)
open FloerAnalysis.Isotopy (topPoint)

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Points that see all regions are carried to such points by a homeomorphism. -/
theorem meetsEveryRegion_homeomorph {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
    (e : S ≃ₜ S') {d : ℕ} {a b : Fin d → Circle → S} {Q : Set S}
    (h : MeetsEveryRegion (range ∘ a) (range ∘ b) Q) :
    MeetsEveryRegion (range ∘ fun m => e ∘ a m) (range ∘ fun m => e ∘ b m) (e '' Q) := by
  have hcurves : (⋃ k, (range ∘ fun m => e ∘ a m) k ∪ (range ∘ fun m => e ∘ b m) k) =
      e '' ⋃ k, (range ∘ a) k ∪ (range ∘ b) k := by
    simp only [image_iUnion, image_union, comp_apply, range_comp]
  intro x hx
  obtain ⟨x, rfl⟩ := e.surjective x
  rw [hcurves, e.injective.mem_set_image] at hx
  obtain ⟨z, hz, hzx⟩ := h x hx
  refine ⟨e z, mem_image_of_mem e hz, ?_⟩
  rw [hcurves, ← image_compl_eq e.bijective, ← e.image_connectedComponentIn hx]
  exact mem_image_of_mem e hzx

variable {N : ℕ} {M : MultiDiagram N} {G : Fin M.d → ℝ × ℝ → M.Surface} {v v' : ℝ × ℝ}
  {i j l : Fin N}

/-- **Small translates are small translates on every marked surface.** -/
theorem isWaveTranslate_marked (X : MarkedSurface M.Surface) (H : IsWaveTranslate M G v v' i j l) :
    IsWaveTranslate (markedMulti M X) (fun m => X.map ∘ G m) v v' i j l := by
  have hinj : Injective ⇑X.map := X.map.injective
  have : ConnectedSpace X.Carrier := (markedMulti M X).isOfType.connectedSpace
  obtain ⟨Q, hQ, hw, hG, hoff, h₁, h₂⟩ := H.marks
  obtain ⟨ε, hε, e, he⟩ := H.copies
  have hi : ∀ (i : Fin N) k, Continuous (M.curve i k) := fun i k =>
    (M.curve_isSmoothEmbedding i k).contMDiff.continuous
  refine ⟨H.lt_one, H.lt_one', H.ne, ?_, ?_, ⟨X.map '' Q, hQ.image _, ?_,
    isBandFamily_diffeomorph_comp X.map hG, ?_, meetsEveryRegion_homeomorph X.map.toHomeomorph h₁,
    meetsEveryRegion_homeomorph X.map.toHomeomorph h₂⟩, ε, hε,
    (markedPoint M X i j).symm.trans (e.trans (markedPoint M X i l)), fun x => ?_⟩
  · exact funext fun k => congrArg (X.map ∘ ·) (congrFun H.curve_eq k)
  · exact funext fun k => congrArg (X.map ∘ ·) (congrFun H.curve_eq' k)
  · rintro _ ⟨m, rfl⟩
    exact mem_image_of_mem _ (hw ⟨m, rfl⟩)
  · rintro _ ⟨p, hp, rfl⟩ hm
    obtain ⟨k, s, hs⟩ := mem_iUnion.1 hm
    exact hoff p hp (mem_iUnion.2 ⟨k, s, hinj hs⟩)
  · obtain ⟨y, rfl⟩ := (markedPoint M X i j).surjective x
    obtain ⟨τ, r, r', hy, hy', hr⟩ := he y
    refine ⟨τ, X.map ∘ r, X.map ∘ r', ?_, ?_, fun k => ⟨?_, ?_⟩⟩
    · exact (congrArg (symmetricHomeomorph X.map) hy).trans (symmetricMap_mk X.map r)
    · rw [Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.trans_apply]
      exact (congrArg (symmetricHomeomorph X.map) hy').trans (symmetricMap_mk X.map r')
    · exact hasWaveRegion_diffeomorph_comp X.map X.isOrientationPreservingOn hG.isBand (hi i) hε
        (H.curve_eq ▸ hi j _) (H.curve_eq' ▸ hi l _) (hr k).1
    · exact hasWaveRegion_diffeomorph_comp X.map X.isOrientationPreservingOn hG.isBand (hi i) hε
        (H.curve_eq' ▸ hi l _) (H.curve_eq ▸ hi j _) (hr k).2

/-- The tops are carried to the tops. -/
theorem markedPoint_top (X : MarkedSurface M.Surface) (H : IsWaveTranslate M G v v' i j l)
    {θ : M.Generator j l} (hθ : θ.1 = SymmetricProductSpace.mk (topPoint G v v')) :
    (markedPoint M X j l θ).1 =
      SymmetricProductSpace.mk (topPoint (fun m => X.map ∘ G m) v v') := by
  obtain ⟨Q, -, -, hG, -⟩ := H.marks
  refine (congrArg (symmetricHomeomorph X.map) hθ).trans ((symmetricMap_mk X.map _).trans ?_)
  exact congrArg SymmetricProductSpace.mk (funext fun k =>
    (topPoint_diffeomorph_comp X.map X.isOrientationPreservingOn hG.isBand v v' k).symm)

/-- Classes of triangles on a marked surface have corners with such classes on the surface. -/
theorem nonempty_triangleClass_of_marked (X : MarkedSurface M.Surface) {x : M.Generator i j}
    {y : M.Generator j l} {v : M.Generator i l} (ψ : (markedMulti M X).TriClass
      (markedPoint M X i j x) (markedPoint M X j l y) (markedPoint M X i l v)) :
    Nonempty (M.TriClass x y v) := by
  have hsymm : ∀ (a b : Fin N) (x : M.Generator a b),
      symmetricMap X.map.symm (markedPoint M X a b x).1 = x.1 := fun a b x =>
    symmetricMap_symm_apply X.map x.1
  have hmaps : ∀ a : Fin N, MapsTo (symmetricMap (d := M.d) X.map.symm)
      (torus (range ∘ (markedMulti M X).curve a)) (torus (range ∘ M.curve a)) := fun a =>
    mapsTo_symmetricMap X.map.symm fun k => by
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
      exact ⟨s, (X.map.symm_apply_apply _).symm⟩
  show Nonempty (TriangleClass _ _ _ x.1 y.1 v.1)
  rw [← hsymm i j x, ← hsymm j l y, ← hsymm i l v]
  exact ⟨mapTriangleClass _ (hmaps i) (hmaps j) (hmaps l) ψ⟩

/-- **Matches along the top** stay such on marked surfaces. -/
theorem matchesAlong_marked (X : MarkedSurface M.Surface) {θ : M.Generator j l}
    {S : Set (M.Generator i j)} {S' : Set (M.Generator i l)} (h : MatchesAlong θ S S') :
    MatchesAlong (markedPoint M X j l θ) (markedPoint M X i j '' S)
      (markedPoint M X i l '' S') := by
  rintro x y ⟨ψ⟩
  obtain ⟨x, rfl⟩ := (markedPoint M X i j).surjective x
  obtain ⟨y, rfl⟩ := (markedPoint M X i l).surjective y
  rw [(markedPoint M X i j).injective.mem_set_image, (markedPoint M X i l).injective.mem_set_image]
  exact h x y (nonempty_triangleClass_of_marked X ψ)

/-- **Closed sets of generators** are closed on marked surfaces. -/
theorem isClassClosed_markedPoint (X : MarkedSurface M.Surface) {hij : i ≠ j}
    {S : Set (M.Generator i j)} (h : IsClassClosed (M.pair i j hij) S) :
    IsClassClosed ((markedMulti M X).pair i j hij) (markedPoint M X i j '' S) := by
  rintro x y ⟨φ⟩
  obtain ⟨x, rfl⟩ := (markedPoint M X i j).surjective x
  obtain ⟨y, rfl⟩ := (markedPoint M X i j).surjective y
  rw [(markedPoint M X i j).injective.mem_set_image, (markedPoint M X i j).injective.mem_set_image]
  exact h x y
    ⟨((M.pair i j hij).pushClass X.map X.isOrientationPreservingOn x.1 y.1).symm φ⟩

/-- Points that meet every region see everything of the domains of all classes. -/
theorem exists_mem_forall_eq {D : PointedDiagram} {Q : Set D.Surface}
    (hQ : MeetsEveryRegion (range ∘ D.lower) (range ∘ D.upper) Q) {p : D.Surface}
    (hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) :
    ∃ q ∈ Q, ∀ {x y : D.Generator} {φ : Degeneration.Cls D.lower D.upper x y} {f : D.Surface → ℤ},
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f → f q = f p := by
  have hp' : p ∉ ⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k := by
    rw [iUnion_union_distrib]
    exact hp
  obtain ⟨q, hqQ, hq⟩ := hQ p hp'
  rw [iUnion_union_distrib] at hq
  exact ⟨q, hqQ, fun hf => hf.eq_of_mem_connectedComponentIn D.isCurveFamily_lower.isClosed_range
    D.isCurveFamily_upper.isClosed_range hp hq⟩

/-- **Orders of domains pass** to a small translate. -/
theorem hasDomainOrder_of_isWaveTranslate (H : IsWaveTranslate M G v v' i j l) (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) {θ : M.Generator j l}
    (hθ : θ.1 = SymmetricProductSpace.mk (topPoint G v v')) {S : Set (M.Generator i j)}
    {S' : Set (M.Generator i l)} (hSS : MatchesAlong θ S S')
    (hS : HasDomainOrder (M.pair i j hij) S) : HasDomainOrder (M.pair i l hil) S' := by
  obtain ⟨Q, -, -, hG, hoff, hQ₁, hQ₂⟩ := H.marks
  obtain ⟨ε, -, e, he⟩ := H.copies
  have hoff' := H.notMem_face hG hoff (injective_three hij hjl hil)
  have hiff : ∀ x, x ∈ S ↔ e x ∈ S' := fun x =>
    hSS _ _ (H.nonempty_triangleClass hij hjl hil hG hoff (IsWaveTranslate.regions he) hθ x)
  intro y hy y' hy' φ φ' f f' μ μ' hμ hμ' hf hf' hle hff
  obtain ⟨x, rfl⟩ := e.surjective y
  obtain ⟨x', rfl⟩ := e.surjective y'
  obtain ⟨ψ, g, hψ, hg, hgQ⟩ := H.exists_class_symm hij hjl hil hG hoff he hμ hf
  obtain ⟨ψ', g', hψ', hg', hgQ'⟩ := H.exists_class_symm hij hjl hil hG hoff he hμ' hf'
  have hoff₂ : ∀ q ∈ Q, q ∈ offCurves (range ∘ M.curve i) (range ∘ M.curve l) := fun q hq =>
    FloerTheory.mem_offCurves_of_notMem (hoff' q hq 0) (hoff' q hq 2)
  have hoff₁ : ∀ q ∈ Q, q ∈ offCurves (range ∘ M.curve i) (range ∘ M.curve j) := fun q hq =>
    FloerTheory.mem_offCurves_of_notMem (hoff' q hq 0) (hoff' q hq 1)
  have h1 := hS x ((hiff x).2 hy) x' ((hiff x').2 hy') ψ ψ' g g' μ μ' hψ hψ' hg hg' hle
    fun q hq => by
      obtain ⟨p, hp, hpq⟩ := exists_mem_forall_eq (D := M.pair i j hij) hQ₁ hq
      rw [← hpq hg, ← hpq hg', hgQ p hp, hgQ' p hp]
      exact hff p (hoff₂ p hp)
  intro q hq
  obtain ⟨p, hp, hpq⟩ := exists_mem_forall_eq (D := M.pair i l hil) hQ₂ hq
  rw [← hpq hf, ← hpq hf', ← hgQ p hp, ← hgQ' p hp]
  exact h1 p (hoff₁ p hp)

end FurtherProofs.FloerNaturality
