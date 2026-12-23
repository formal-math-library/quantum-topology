/-
Images of vertices under diffeomorphisms, with the circles in any order.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.SameCircles

/-!
# Images of vertices under diffeomorphisms

A diffeomorphism carries the complexes of one transitive system to those of another one.  When the
circles and the path of a vertex are the images of those of another vertex, in any order and with
any parameters, the isomorphism of their complexes is the map of the generators.

## Main result

* `FurtherProofs.FloerNaturality.moveIso_eq_homMk`: the isomorphism.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open FloerAnalysis.SymFamily (symmetricHomeomorph)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram} {X : SurfaceMotion E} [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin E.k}
  {f : Flavour} {S S' : TupleSystem E}
  {Q Q' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ a₀' b₀' : CircleFamily E} (hX : X.Carries m S Q a₀ b₀ S' Q' a₀' b₀')
  (hQ : IsSidedClass m S Q) (hR : HasReferences m Q a₀ b₀) (hQ' : IsSidedClass m S' Q')
  (hR' : HasReferences m Q' a₀' b₀') (hS' : DependsOnCircles S')

include hS' in
/-- **The images of the circles**: the isomorphism of a diffeomorphism from a vertex to one whose
circles and path are its images, in any order and with any parameters, is the map of the
generators. -/
theorem moveIso_eq_homMk {v : CircleVertex m f S Q a₀ b₀} {w : CircleVertex m f S' Q' a₀' b₀'}
    {q : CirclePath S v.isLower v.isUpper v.crosses (X.marked w.surface)}
    (hq : q.2.1 = w.path.2.1)
    (hl : (range fun i => range (X.map ∘ v.lower i)) = range (range ∘ w.lower))
    (hu : (range fun i => range (X.map ∘ v.upper i)) = range (range ∘ w.upper))
    {e : {x : (withCircles v.isLower v.isUpper v.crosses).Generator | x.1 ∈ S v.lower v.upper} ≃
      {x : (withCircles w.isLower w.isUpper w.crosses).Generator | x.1 ∈ S' w.lower w.upper}}
    (he : ∀ x, (e x).1.1 = symmetricHomeomorph X.map x.1.1) :
    ∃ h, (moveIso hX hQ hR hQ' hR' { v with surface := X.marked w.surface, path := q } w).hom =
      VariableComplex.homMk (C := circleComplex m f q) (C' := w.complex)
        (relabel (ZMod 2) f.levels e) h := by
  have hk : E.k = 1 := (hQ.isSided v.isSetting).choose_spec.one
  let t : CirclePath S' (X.isDiagramFamily v.isLower) (X.isDiagramFamily v.isUpper)
      (X.crosses v.isLower v.isUpper v.crosses) w.surface :=
    (isCarriedDiagram_refl hk hl hu).datum (hS'.mem hk hl hu) w.path
  let M : MovedPath X S' v := ⟨w.surface, t, q, hq⟩
  obtain ⟨h₁, e₁⟩ := vertexIso_eq_homMk_of_range_eq hQ' hR' hS' (v := M.target hX) (w := w) (q := t)
    rfl hl hu (e := (hX.equiv v).symm.trans e) fun x => (he _).trans
      (congrArg (fun y => y.1.1) ((hX.equiv v).apply_symm_apply x))
  have e₂ : (moveIso hX hQ hR hQ' hR' M.source (M.target hX)).hom = M.hom hX :=
    congrArg Iso.hom (moveIso_source hX v hQ hR hQ' hR' M)
  have e₃ : (moveIso hX hQ hR hQ' hR' M.source (M.target hX)).hom ≫
      (vertexIso hQ' hR' (M.target hX) w).hom = (moveIso hX hQ hR hQ' hR' M.source w).hom :=
    congrArg Iso.hom (moveIso_vertexIso hX hQ hR hQ' hR' M.source (M.target hX) w)
  rw [e₁, e₂] at e₃
  have : relabel (ZMod 2) f.levels ((hX.equiv v).symm.trans e) ∘ₗ
      relabel (ZMod 2) f.levels (hX.equiv v) = relabel (ZMod 2) f.levels e := by
    rw [← relabel_trans, ← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]
  rw [← this]
  exact ⟨_, e₃.symm.trans (VariableComplex.homMk_comp _ _)⟩

end FurtherProofs.FloerNaturality
