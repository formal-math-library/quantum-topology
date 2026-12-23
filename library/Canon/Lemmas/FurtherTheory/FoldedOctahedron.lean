/-
The octahedron of the Whitehead link with a tetrahedron folded back.
-/
import Canon.Lemmas.FiniteTypeFoundations.WhiteheadTriangulation.Orientation
import Canon.Lemmas.Triangulation.OrderedGluingLocalClass

/-!
# The octahedron with a fold

At a triangle of the first of the four tetrahedra of the Whitehead link two more tetrahedra are
inserted, glued to each other along three triangles, and both are mapped onto the first one. The
map to the compactified complement folds back there, so it is not injective and one tetrahedron is
mapped against its orientation; the class at each point is that of the four tetrahedra.

## Main definitions and results

* `FurtherTheory.FoldedOctahedron.gluing`, `sign`, `map`: the six tetrahedra, their orientation and
  the map.
* `FurtherTheory.FoldedOctahedron.idealization`: the points at infinity and the lifts.
* `FurtherTheory.FoldedOctahedron.localClass_map`: the class at a point.
* `FurtherTheory.FoldedOctahedron.isStrongFlattening_under`: strong flattenings.
-/

noncomputable section

open FiniteTypeFoundations.Whitehead Finsupp Hyperbolic SingularSubdivision

namespace FurtherTheory.FoldedOctahedron

/-- The pairing of the twenty-four triangles. -/
def partner (a : Fin 6 × Fin 4) : Fin 6 × Fin 4 :=
  ![![(4, 0), (3, 0), (3, 3), (1, 3)], ![(2, 1), (3, 1), (2, 3), (0, 3)],
    ![(5, 0), (1, 0), (3, 2), (1, 2)], ![(0, 1), (1, 1), (2, 2), (0, 2)],
    ![(0, 0), (5, 1), (5, 2), (5, 3)], ![(2, 0), (4, 1), (4, 2), (4, 3)]] a.1 a.2

/-- The four tetrahedra of the octahedron with two more inserted at a triangle. -/
abbrev gluing : OrderedGluing where
  numTet := 6
  partner := partner
  partner_partner := by decide
  partner_ne := by decide

/-- The signs of an orientation. -/
def sign : Fin 6 → ℤ :=
  ![1, -1, -1, 1, -1, 1]

/-- They orient the gluing. -/
theorem isOrientation_sign : gluing.IsOrientation sign := by
  refine ⟨?_, ?_⟩ <;> decide

/-- The tetrahedron of the octahedron onto which each of the six is mapped. -/
def under : Fin 6 → Fin 4 :=
  ![0, 1, 2, 3, 0, 0]

/-- Paired triangles lie over paired triangles or over one triangle. -/
theorem partner_under : ∀ a : Fin 6 × Fin 4,
    octPartner (under a.1, a.2) = (under (partner a).1, (partner a).2) ∨
      under (partner a).1 = under a.1 ∧ (partner a).2 = a.2 := by
  decide

/-- The map of the glued space onto that of the octahedron. -/
def collapse : gluing.Space → octGluing.Space :=
  Quot.lift (fun a => octGluing.toSpace (under a.1) a.2) fun a b h => by
    obtain ⟨i, hi, hb, hj⟩ := h
    change b.1 = (partner (a.1, i)).1 at hb
    change ∀ j : Fin 3, b.2.1 ((partner (a.1, i)).2.succAbove j) = a.2.1 (i.succAbove j) at hj
    rcases partner_under (a.1, i) with e | ⟨e, e'⟩
    · refine Quot.sound ⟨i, hi, ?_, ?_⟩
      · show under b.1 = (octPartner (under a.1, i)).1
        rw [hb, e]
      · show ∀ j : Fin 3, b.2.1 ((octPartner (under a.1, i)).2.succAbove j) = _
        rw [e]
        exact hj
    · replace hj : ∀ j : Fin 3, b.2.1 (i.succAbove j) = a.2.1 (i.succAbove j) := by
        simpa only [e'] using hj
      have h₁ := a.2.2.2
      have h₂ := b.2.2.2
      rw [Fin.sum_univ_succAbove _ i] at h₁ h₂
      simp only [hj] at h₂
      have hab : a.2 = b.2 := Subtype.ext <| funext fun k => by
        refine Fin.succAboveCases i ?_ (fun j => (hj j).symm) k
        linarith
      show octGluing.toSpace (under a.1) a.2 = octGluing.toSpace (under b.1) b.2
      rw [hab, hb, e]

/-- The map to the compactified complement. -/
def map : C(gluing.Space, CuspCompactification Hyperbolic.Whitehead.group) :=
  ⟨fun v => octData.homeo (collapse v), octData.homeo.continuous.comp <|
    continuous_quot_lift _ (continuous_prod_of_discrete_left.2 fun t =>
      continuous_quot_mk.comp (Continuous.prodMk_right (under t)))⟩

/-- The points at infinity and the lifts are those of the tetrahedra below. -/
def idealization : IdealizationData Hyperbolic.Whitehead.group gluing map where
  regime := octData.idealization.regime
  lift t := octData.idealization.lift (under t)
  continuousOn_lift t := octData.idealization.continuousOn_lift (under t)
  lift_spec t := octData.idealization.lift_spec (under t)
  point t := octData.idealization.point (under t)
  distinct t := octData.idealization.distinct (under t)
  tendsto_lift t := octData.idealization.tendsto_lift (under t)
  exists_glue a := by
    rcases partner_under a with e | ⟨e, e'⟩
    · have h := octData.idealization.exists_glue (under a.1, a.2)
      rw [show octData.gluing.partner (under a.1, a.2) = _ from e] at h
      exact h
    · refine ⟨1, by rw [map_one]; exact Subgroup.one_mem _, fun x _ => ?_, fun j => ?_⟩
      · simp only [map_one, e, e']
        rfl
      · simp only [moebiusAtInfinity_one, e, e']

/-- The shapes are those of the tetrahedra below. -/
theorem shape_idealization (t : Fin 6) :
    idealization.shape t = octData.idealization.shape (under t) :=
  rfl

/-- **The class at a point is that of the four tetrahedra.** -/
theorem localClass_map (y : CuspCompactification Hyperbolic.Whitehead.group) :
    gluing.localClass sign map y =
      octData.gluing.localClass octData.sign ⟨octData.homeo, octData.homeo.continuous⟩ y := by
  let σ (t : Fin 4) : C(stdSimplex ℝ (Fin 4), CuspCompactification Hyperbolic.Whitehead.group) :=
    (⟨octData.homeo, octData.homeo.continuous⟩ :
      C(octData.gluing.Space, _)).comp (octData.gluing.simplexMap t)
  rw [gluing.localClass_eq_relativeClass sign map y (fun t => σ (under t)) fun _ _ => rfl,
    octData.gluing.localClass_eq_relativeClass octData.sign _ y σ fun _ _ => rfl]
  refine congrArg _ ?_
  show (∑ t : Fin 6, single (σ (under t)) (sign t)) = ∑ t : Fin 4, single (σ t) (octData.sign t)
  simp only [sign_octData, Fin.sum_univ_succ, Fin.sum_univ_zero, under, sign, octSign]
  simp

/-- **Strong flattenings of the four tetrahedra give strong flattenings of the six.** -/
theorem isStrongFlattening_under {F : Fin 4 → FlattenedBloch.Flattening}
    (h : FlattenedBloch.IsStrongFlattening octGluing octSign F) :
    FlattenedBloch.IsStrongFlattening gluing sign fun t => F (under t) := by
  obtain ⟨c, g, hg₂, hc, hg⟩ :=
    StrongFlattening.exists_potentials_of_isStrongFlattening isOrientation_octSign h
  refine StrongFlattening.isStrongFlattening_of_potentials isOrientation_sign
    (fun t => c (under t)) (fun t => g (under t)) (fun t => hg₂ _) (fun f k => ?_) fun f => ?_
  · rcases partner_under f with e | ⟨e, e'⟩
    · have h₁ := hc (under f.1, f.2) k
      rw [show octGluing.partner (under f.1, f.2) = _ from e] at h₁
      exact h₁
    · simp only [e, e']
  · rcases partner_under f with e | ⟨e, e'⟩
    · have h₁ := hg (under f.1, f.2)
      rw [show octGluing.partner (under f.1, f.2) = _ from e] at h₁
      exact h₁
    · simp only [e, e']

end FurtherTheory.FoldedOctahedron

end
