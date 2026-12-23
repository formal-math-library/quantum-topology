/-
An octahedral splitting of a fundamental shadow link with one component.
-/
import Canon.KnotResurgence.OctahedralSplitting
import Canon.Lemmas.ThreeDIndex.Models
import Canon.Lemmas.FurtherTheory.KnotResurgence.OctahedralStructure

/-!
# Two octahedra around one cusp

One block whose strands close up into a single circle, the sphere at the corner `0` glued to that
at `1` by a four-cycle and the one at `2` to that at `3` by a three-cycle, and the triangulation
of its complement by the eight tetrahedra that cut both octahedra around the diagonal of the
strands `0` and `3`.  Its shapes develop, with null vectors at the vertices whose pairings are
those of the regular octahedron.

## Main definitions

* `FurtherTheory.OctahedralKnot.link₂`: the link.
* `FurtherTheory.OctahedralKnot.triangulation`: the triangulation.

## Main results

* `FurtherTheory.OctahedralKnot.isOctahedralSplitting`
* `FurtherTheory.OctahedralKnot.exists_development`
-/

noncomputable section

open TuraevViro TuraevViro.IdealDeveloping
open FundamentalShadowLink (equator strandsAt strandBetween)

namespace FurtherTheory.OctahedralKnot

/-- The four-cycle `0 ↦ 1 ↦ 2 ↦ 3 ↦ 0` at the first sphere. -/
def fourCycle : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3

/-- The three-cycle `1 ↦ 2 ↦ 3 ↦ 1` at the third sphere. -/
def threeCycle : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 2 3

/-- The link of one block with the ends `0, 1` and `2, 3` joined so that it has one component. -/
def link₂ : FundamentalShadowLink 1 where
  partner e := (e.1, ![1, 0, 3, 2] e.2)
  gluing e := ![fourCycle, fourCycle⁻¹, threeCycle, threeCycle⁻¹] e.2
  partner_partner := by decide
  partner_ne := by decide
  gluing_apply := by decide
  gluing_partner := by decide
  connected v w := Subsingleton.elim v w ▸ Relation.ReflTransGen.refl
  pos := Nat.one_pos

/-- The first sides of the sixteen faces; `(l, k)` is the `k`-th tetrahedron of the layer `l`. -/
def firstSide : Fin 16 → (Bool × Fin 4) × Fin 4 :=
  ![((false, 0), 0), ((false, 0), 1), ((false, 0), 2), ((false, 0), 3),
    ((false, 1), 0), ((false, 1), 2), ((false, 1), 3), ((false, 2), 0),
    ((false, 2), 2), ((false, 3), 0), ((false, 3), 3), ((true, 0), 1),
    ((true, 0), 2), ((true, 0), 3), ((true, 1), 1), ((true, 2), 1)]

/-- The second sides of the faces. -/
def secondSide : Fin 16 → (Bool × Fin 4) × Fin 4 :=
  ![((true, 0), 0), ((false, 3), 2), ((false, 1), 1), ((false, 2), 3),
    ((true, 3), 0), ((false, 2), 1), ((true, 1), 3), ((true, 2), 0),
    ((false, 3), 1), ((true, 1), 0), ((true, 3), 3), ((true, 1), 2),
    ((true, 3), 1), ((true, 2), 3), ((true, 2), 2), ((true, 3), 2)]

/-- The face and the position of a side. -/
def faceOf (x : (Bool × Fin 4) × Fin 4) : Fin 16 × Bool :=
  if x.1.1 then
    ![![(0, true), (11, false), (12, false), (13, false)],
      ![(9, true), (14, false), (11, true), (6, true)],
      ![(7, true), (15, false), (14, true), (13, true)],
      ![(4, true), (12, true), (15, true), (10, true)]] x.1.2 x.2
  else
    ![![(0, false), (1, false), (2, false), (3, false)],
      ![(4, false), (2, true), (5, false), (6, false)],
      ![(7, false), (5, true), (8, false), (3, true)],
      ![(9, false), (8, true), (1, true), (10, false)]] x.1.2 x.2

/-- The pairing of the sides. -/
def pairing : Fin 16 × Bool ≃ (Bool × Fin 4) × Fin 4 where
  toFun x := if x.2 then secondSide x.1 else firstSide x.1
  invFun := faceOf
  left_inv := by decide
  right_inv := by decide

/-- The gluing maps: the transposition of the two vertices that are not fixed. -/
def glueMap (f : Fin 16) : Equiv.Perm (Fin 4) :=
  if f = 3 then Equiv.swap 0 1 else if f = 4 then Equiv.swap 1 3 else
    if f = 9 then Equiv.swap 2 3 else if f = 13 then Equiv.swap 0 2 else Equiv.swap 1 2

/-- The triangulation of the glued space by the eight tetrahedra. -/
abbrev triangulation :
    GluedTetrahedra (GluedSpace pairing glueMap fun _ _ => True) where
  Tet := Bool × Fin 4
  Face := Fin 16
  side := pairing
  perm := glueMap
  perm_apex := by decide
  ideal _ _ := True
  ideal_perm _ _ _ := Iff.rfl
  homeo := Homeomorph.refl _

/-- The strands at the vertices: the diagonal at `0` and `3`, and two neighbours on the equator,
in the order that is positive in each layer. -/
def strands (t : Bool × Fin 4) : Fin 4 → Fin 6 :=
  if t.1 then ![0, ![1, 2, 4, 5] t.2, ![1, 2, 4, 5] (t.2 + 1), 3]
  else ![0, ![1, 2, 4, 5] (t.2 + 1), ![1, 2, 4, 5] t.2, 3]

/-- The eight tetrahedra form an oriented ideal triangulation. -/
theorem isOrientedIdeal : triangulation.IsOrientedIdeal :=
  ⟨fun _ _ => trivial, by decide +kernel⟩

theorem image_strands : ∀ t : Bool × Fin 4, Finset.univ.image (strands t) =
    {0, 3, equator 0 t.2, equator 0 (t.2 + 1)} := by
  decide +kernel

theorem strands_injective : ∀ t : Bool × Fin 4, Function.Injective (strands t) := by
  decide +kernel

/-- Across an equator side is the next tetrahedron of the octahedron. -/
theorem gluing_interior : ∀ (t : Bool × Fin 4) (a : Fin 4), strands t a ≠ 0 → strands t a ≠ 3 →
    (triangulation.neighbourSide t a).1.1 = t.1 ∧
      ∀ b : Fin 4, b ≠ a →
        strands (triangulation.neighbourSide t a).1 (triangulation.gluingPerm t a b) =
          strands t b := by
  unfold GluedTetrahedra.neighbourSide GluedTetrahedra.gluingPerm
  decide +kernel

/-- Across a truncation triangle is the block at the other end. -/
theorem gluing_truncation : ∀ (t : Bool × Fin 4) (a : Fin 4), strands t a = 0 ∨ strands t a = 3 →
    ∀ i : Fin 4, (Finset.univ.erase a).image (strands t) = strandsAt i →
      (triangulation.neighbourSide t a).1.1 = link₂.layerAcross (0, i) t.1 ∧
      ∀ b : Fin 4, b ≠ a → ∀ c : Fin 4, c ≠ i → strands t b = strandBetween i c →
        strands (triangulation.neighbourSide t a).1 (triangulation.gluingPerm t a b) =
          strandBetween (link₂.partner (0, i)).2 (link₂.gluing (0, i) c) := by
  unfold GluedTetrahedra.neighbourSide GluedTetrahedra.gluingPerm
  decide +kernel

/-- Across a hexagon is the other layer. -/
theorem gluing_hexagon : ∀ (t : Bool × Fin 4) (a : Fin 4), strands t a = 0 ∨ strands t a = 3 →
    (∀ i : Fin 4, (Finset.univ.erase a).image (strands t) ≠ strandsAt i) →
      (triangulation.neighbourSide t a).1.1 = !t.1 ∧
      ∀ b : Fin 4, b ≠ a →
        strands (triangulation.neighbourSide t a).1 (triangulation.gluingPerm t a b) =
          strands t b := by
  unfold GluedTetrahedra.neighbourSide GluedTetrahedra.gluingPerm
  decide +kernel

/-- **The eight tetrahedra split the two octahedra**, all shapes `(1 + i) / 2`. -/
theorem isOctahedralSplitting :
    link₂.IsOctahedralSplitting triangulation fun _ => (1 + Complex.I) / 2 := by
  refine ⟨isOrientedIdeal, ⟨fun t => ((0, t.1), t.2), fun x => (x.1.2, x.2), fun t => rfl, ?_⟩,
    fun _ => 0, strands,
    fun t => ⟨strands_injective t, image_strands t, fun a b hab ha hb => ?_, fun a => ?_⟩⟩
  · rintro ⟨⟨v, l⟩, k⟩
    exact Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) rfl
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 3 := by
      revert t a b
      decide +kernel
    rw [show ∀ h, TetEdge.parameterIndex ⟨({0, 3} : Finset (Fin 4)), h⟩ = 2 from fun _ => rfl]
    rfl
  · refine ⟨fun h h' => ?_, fun h => ⟨fun i hi => ?_, fun hi => ?_⟩⟩
    · exact ⟨Prod.ext (Subsingleton.elim _ _) (gluing_interior t a h h').1,
        (gluing_interior t a h h').2⟩
    · exact ⟨Prod.ext (Subsingleton.elim _ _) (gluing_truncation t a h i hi).1,
        (gluing_truncation t a h i hi).2⟩
    · exact ⟨Prod.ext (Subsingleton.elim _ _) (gluing_hexagon t a h hi).1,
        (gluing_hexagon t a h hi).2⟩

/-- The distance of a vertex of a tetrahedron from the vertex `0` of the first, by gluings. -/
def cuspRank (x : (Bool × Fin 4) × Fin 4) : ℕ :=
  if x.1.1 then ![![3, 6, 4, 4], ![2, 5, 7, 3], ![3, 7, 2, 4], ![2, 3, 5, 5]] x.1.2 x.2
  else ![![0, 3, 7, 5], ![1, 6, 4, 4], ![2, 1, 7, 5], ![1, 6, 2, 6]] x.1.2 x.2

/-- All vertices lie on one cusp. -/
def cuspEquiv : triangulation.Cusp ≃ Fin 1 :=
  GluedTetrahedra.IndexExamples.quotEquiv (fun _ => 0) (fun _ _ _ => rfl)
    (fun _ => ((false, 0), 0)) cuspRank
    (by unfold GluedTetrahedra.VertexStep; decide +kernel) (by decide)

/-- There is one cusp. -/
instance : Subsingleton triangulation.Cusp := cuspEquiv.injective.subsingleton

/-- The numbering of the splitting. -/
def splitOctahedra : SplitOctahedra link₂ triangulation fun _ => (1 + Complex.I) / 2 where
  octa := ⟨fun t => ((0, t.1), t.2), fun x => (x.1.2, x.2), fun _ => rfl, fun x =>
    Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) rfl⟩
  diag _ := 0
  vert := strands
  orientedIdeal := isOrientedIdeal
  injective_vert := strands_injective
  image_vert := image_strands
  shape_eq t a b hab ha hb := by
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 3 := by
      revert t a b
      decide +kernel
    rw [show ∀ h, TetEdge.parameterIndex ⟨({0, 3} : Finset (Fin 4)), h⟩ = 2 from fun _ => rfl]
    rfl
  equator_side t a h h' := ⟨Prod.ext (Subsingleton.elim _ _) (gluing_interior t a h h').1,
    (gluing_interior t a h h').2⟩
  triangle_side t a i h hi := ⟨Prod.ext (Subsingleton.elim _ _) (gluing_truncation t a h i hi).1,
    (gluing_truncation t a h i hi).2⟩
  hexagon_side t a h hi := ⟨Prod.ext (Subsingleton.elim _ _) (gluing_hexagon t a h hi).1,
    (gluing_hexagon t a h hi).2⟩

/-- **The splitting develops**: a complete structure of finite volume on the interior with placed
straightened tetrahedra, decorated with the pairings of the regular octahedron. -/
theorem exists_development :
    ∃ (F : FittedDecoration triangulation fun _ => (1 + Complex.I) / 2)
      (S : Hyperbolic.CompleteStructure (InteriorSpace triangulation))
      (G : triangulation.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace),
      S.volume < ⊤ ∧ IsDevelopment isOrientedIdeal.1 F S G ∧
      ∀ t a b, UpperHalfSpace.minkowskiPairing (F.vec t a) (F.vec t b) =
        Octahedron.octPairing (strands t a) (strands t b) := by
  let σ := splitOctahedra
  obtain ⟨Y⟩ := link₂.eventually_nonempty_blockModel.self_of_nhds
  obtain ⟨S₀, K, hvol, hK⟩ := Y.exists_piecePlacement
  obtain ⟨Ψ, hΨ⟩ := σ.exists_homeomorph Y isOrientedIdeal.1
  obtain ⟨F, hF⟩ := σ.exists_fittedDecoration Y
  choose H hH using σ.exists_isometry_vec Y hF
  have hstr : ∀ t x, H t (straighten (F.isDecoration t) x) = σ.straight Y t x := fun t x => by
    rw [straighten_map (π := 1) (F.isDecoration t) (σ.isDecoration Y t) fun a _ => by
      simpa using hH t a]
    rfl
  have hG : IsPlacement isOrientedIdeal.1 F (S₀.transport Ψ)
      fun t => K (σ.piece t) * H t := fun t x => by
    show Ψ.symm (S₀.proj ((K (σ.piece t) * H t) (straighten (F.isDecoration t) x))) = _
    rw [IsometryEquiv.mul_apply, hstr, hK (σ.piece t) ⟨_, σ.straight_mem_body Y t x⟩,
      Homeomorph.symm_apply_eq, hΨ]
    rfl
  obtain ⟨S, G, hS, hD⟩ := hG.exists_development isOrientedIdeal.2
  refine ⟨F, S, G, ?_, hD, fun t a b => (hF t a b).trans (σ.strandVec_pairing Y t a b)⟩
  rw [hS, Hyperbolic.CompleteStructure.transport_volume]
  exact hvol

end FurtherTheory.OctahedralKnot

end
