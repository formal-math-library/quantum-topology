/-
Orbifolds with bundles which are glued along identifications.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Invariant.Dense
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.RegularIdentification
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.MoveClass
import Canon.Manifold.Orientation.Sum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationRefl

/-!
# Manifolds with bundles over a space

A space may be made an orbifold with a bundle by a manifold over it which has a bundle: the moves
are those partial diffeomorphisms over the identity which identify the bundle with itself at the
regular points.

## Main definitions

* `FurtherProofs.Orbifold.Piece`: manifolds with bundles over a space.
* `FurtherProofs.Orbifold.Piece.IsMove`, `FurtherProofs.Orbifold.Piece.Joins`: the moves.
* `FurtherProofs.Orbifold.Piece.IsOrbifold`: the moves make the space an orbifold.
* `FurtherProofs.Orbifold.QuaternionBundle.piece`: open parts which are orbifolds.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.isOrbifold_piece`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Filter Function Module MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- A manifold over the space `Z` with a bundle and an open set of regular points. -/
structure Piece (Z : Type*) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {C : Type} [TopologicalSpace C]
    [ChartedSpace H C] [IsManifold I ∞ C] {n : ℕ} (T : InstantonKnot.MetricFrame I C n) where
  /-- The bundle. -/
  bundle : InstantonKnot.QuaternionBundle T
  /-- The projection of the manifold. -/
  proj : C → Z
  /-- The regular points. -/
  regular : Set C
  isOpen_regular : IsOpen regular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {n : ℕ} {Z : Type*}

namespace Piece

variable {C C' C'' : Type} [TopologicalSpace C] [ChartedSpace H C]
  [IsManifold I ∞ C] [TopologicalSpace C'] [ChartedSpace H C'] [IsManifold I ∞ C']
  [TopologicalSpace C''] [ChartedSpace H C''] [IsManifold I ∞ C'']
  {T : InstantonKnot.MetricFrame I C n} {T' : InstantonKnot.MetricFrame I C' n}
  {T'' : InstantonKnot.MetricFrame I C'' n}

/-- The partial diffeomorphism `φ` lies over the identity and identifies the bundles at the regular
points. -/
structure IsMove (P : Piece Z T) (P' : Piece Z T') (φ : OpenPartialHomeomorph C C') :
    Prop where
  isIdentificationOn :
    P.bundle.IsIdentificationOn P'.bundle.toMetricBundle φ P.isOpen_regular
  mem_regular_iff {y : C} : y ∈ φ.source → (φ y ∈ P'.regular ↔ y ∈ P.regular)
  proj_apply {y : C} : y ∈ φ.source → P'.proj (φ y) = P.proj y

/-- A move carries `y` to `z`. -/
def Joins (P : Piece Z T) (P' : Piece Z T') (y : C) (z : C') : Prop :=
  ∃ φ, P.IsMove P' φ ∧ y ∈ φ.source ∧ φ y = z

variable {P : Piece Z T} {P' : Piece Z T'} {P'' : Piece Z T''} {φ : OpenPartialHomeomorph C C'}
  {ψ : OpenPartialHomeomorph C' C''} {y : C} {z : C'} {w : C''}

theorem IsMove.trans (h : P.IsMove P' φ) (h' : P'.IsMove P'' ψ) : P.IsMove P'' (φ.trans ψ) where
  isIdentificationOn := h.isIdentificationOn.trans h'.isIdentificationOn fun _ => h.mem_regular_iff
  mem_regular_iff hy := (h'.mem_regular_iff hy.2).trans (h.mem_regular_iff hy.1)
  proj_apply hy := (h'.proj_apply hy.2).trans (h.proj_apply hy.1)

theorem IsMove.symm (h : P.IsMove P' φ) : P'.IsMove P φ.symm where
  isIdentificationOn := h.isIdentificationOn.symm fun _ => h.mem_regular_iff
  mem_regular_iff {y} hy := by
    have h1 := h.mem_regular_iff (φ.map_target hy)
    rw [φ.right_inv hy] at h1
    exact h1.symm
  proj_apply {y} hy := by
    have h1 := h.proj_apply (φ.map_target hy)
    rw [φ.right_inv hy] at h1
    exact h1.symm

theorem isMove_refl (P : Piece Z T) : P.IsMove P (.refl C) where
  isIdentificationOn := P.bundle.isIdentification_refl.on _
  mem_regular_iff _ := Iff.rfl
  proj_apply _ := rfl

theorem IsMove.joins (h : P.IsMove P' φ) (hy : y ∈ φ.source) : P.Joins P' y (φ y) :=
  ⟨φ, h, hy, rfl⟩

theorem Joins.trans (h : P.Joins P' y z) (h' : P'.Joins P'' z w) : P.Joins P'' y w := by
  obtain ⟨φ, hφ, hy, rfl⟩ := h
  obtain ⟨ψ, hψ, hz, rfl⟩ := h'
  exact ⟨_, hφ.trans hψ, ⟨hy, hz⟩, rfl⟩

theorem Joins.symm (h : P.Joins P' y z) : P'.Joins P z y := by
  obtain ⟨φ, hφ, hy, rfl⟩ := h
  exact ⟨_, hφ.symm, φ.map_source hy, φ.left_inv hy⟩

/-- The moves of the piece make the space an orbifold. -/
def IsOrbifold [FiniteDimensional ℝ E] [TopologicalSpace Z] (P : Piece Z T) : Prop :=
  IsMoveClass I P.proj {φ | P.IsMove P φ} P.regular

end Piece

section Bundle

variable [FiniteDimensional ℝ E] [I.Boundaryless] {X X' : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] [TopologicalSpace X'] [OrbifoldSpace I X'] [TopologicalSpace Z]
  {T : MetricFrame I X n} {T' : MetricFrame I X' n}

namespace QuaternionBundle

variable (F : QuaternionBundle T) {F' : QuaternionBundle T'} {a : OpenPartialHomeomorph X Z}
  {a' : OpenPartialHomeomorph X' Z}

/-- The manifold over an orbifold with a bundle. -/
def piece (a : OpenPartialHomeomorph X Z) : Piece Z T.cover :=
  ⟨F.onCover, a ∘ proj, regular, OrbifoldSpace.isOpen_regular⟩

variable {F}

theorem isMove_move (m : Move I X) : (F.piece a).IsMove (F.piece a) (move m) where
  isIdentificationOn := F.isIdentificationOn_move m
  mem_regular_iff := move_mem_regular_iff m
  proj_apply hy := congrArg a (proj_move m hy)

private theorem joins_lift (y : Cover I X) : (F.piece a).Joins (F.piece a) (lift (proj y)) y := by
  have h1 := (F.isMove_move (a := a) (base y)).joins (lift_mem_source y)
  rwa [move_base] at h1

theorem joins {y z : Cover I X} (h : proj y = proj z) : (F.piece a).Joins (F.piece a) y z :=
  (F.joins_lift y).symm.trans (h ▸ F.joins_lift z)

theorem joins_of_isIdentification
    (h : F'.IsIdentification F.toMetricBundle (a'.trans a.symm)) (ha : ∀ x, x ∈ a.source)
    (ha' : ∀ x, x ∈ a'.source) {y : Cover I X'} {z : Cover I X} (hyz : a' (proj y) = a (proj z)) :
    (F'.piece a').Joins (F.piece a) y z := by
  have h1 : proj y ∈ (a'.trans a.symm).source := ⟨ha' _, by
    show a' (proj y) ∈ a.target
    rw [hyz]
    exact a.map_source (ha _)⟩
  obtain ⟨e, he, h2⟩ := h.exists_isIdentificationOn h1
  have h3 : (F'.piece a').IsMove (F.piece a) e := ⟨h2, he.mem_regular_iff, fun {w} hw => by
    show a (proj (e w)) = a' (proj w)
    rw [he.proj_apply hw]
    exact a.right_inv (he.proj_mem_source hw).2⟩
  have h4 : (a'.trans a.symm) (proj y) = proj z := by
    show a.symm (a' (proj y)) = proj z
    rw [hyz, a.left_inv (ha _)]
  have h5 := h3.joins he.lift_mem_source
  rw [he.apply_lift, h4] at h5
  exact (F'.joins_lift y).symm.trans (h5.trans (F.joins_lift z))

/-- An orbifold which is an open part of `Z`. -/
theorem isOrbifold_piece (ha : ∀ x, x ∈ a.source) : (F.piece a).IsOrbifold where
  continuous := (continuousOn_univ.1 (a.continuousOn.mono fun x _ => ha x)).comp continuous_proj
  isOpenMap U hU := by
    have h1 := a.isOpen_image_of_subset_source (isOpenMap_proj U hU) fun x _ => ha x
    rwa [← image_comp] at h1
  refl_mem := (F.piece a).isMove_refl
  trans_mem := Piece.IsMove.trans
  isMove h := ⟨h.isIdentificationOn.contMDiffOn, h.isIdentificationOn.contMDiffOn_symm,
    h.proj_apply⟩
  isOpen_regular := OrbifoldSpace.isOpen_regular
  mem_regular_iff h := h.mem_regular_iff
  exists_move h := joins (a.injOn (ha _) (ha _) h)
  exists_orbit y := by
    classical
    obtain ⟨W, hW, hy, s, h1, h2, h3⟩ := exists_orbit y
    refine ⟨W, hW, hy, s.image move, ?_, fun u hu v hv => ?_, fun u hu => ?_⟩
    · simp only [Finset.forall_mem_image]
      exact fun m hm => ⟨F.isMove_move m, h1 m hm⟩
    · obtain ⟨m, hm, h4⟩ := h2 u hu ⟨hv.1, a.injOn (ha _) (ha _) hv.2⟩
      exact ⟨move m, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hm), h4⟩
    · rw [Finset.coe_image]
      rintro _ ⟨m, hm, rfl⟩ _ ⟨m', hm', rfl⟩ h4
      rw [h3 u hu hm hm' h4]
  null_compl_regular := OrbifoldSpace.null_compl_regular

end QuaternionBundle

end Bundle

end FurtherProofs.Orbifold
