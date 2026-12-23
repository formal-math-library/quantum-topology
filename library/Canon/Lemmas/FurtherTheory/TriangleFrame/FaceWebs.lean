/-
Arcs of a thickened triangle drawn in plane coordinates.
-/
import Canon.Lemmas.FurtherTheory.TriangleFrame.FaceChart
import Canon.Lemmas.Skein.SLnCut.FramedPoints
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Arcs of a thickened triangle in plane coordinates

On a surface with the plane coordinates of a face an edge of a web that joins two sides of the face
is drawn by its position and its framing, both with values in the plane times the line of heights.

## Main definitions

* `FurtherTheory.TriangleFrame.frameAt`: the tangent vector with given coordinates.
* `FurtherTheory.TriangleFrame.IsDrawing k l x φ`: a framed arc from the side `k` to the side `l`.
* `FurtherTheory.TriangleFrame.IsDrawing.web`: its web.

## Main results

* `FurtherTheory.TriangleFrame.IsDrawing.isotopic_web`: a family of drawings gives an isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Module Surface Skein

noncomputable section

namespace FurtherTheory.TriangleFrame

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} {D : Type*} [TopologicalSpace D] [ChartedSpace H D]
  [IsManifold I ∞ D] {o : Manifold.Orientation I D} {F E : Type*} {τ : IdealTriangulation D F E}
  {f : F} {g : EuclideanSpace ℝ (Fin 2) → D} {h : D → EuclideanSpace ℝ (Fin 2)}

/-- The thickened plane triangle. -/
def triangleSpace : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {x | x.1 ∈ planeToTriangle ⁻¹' idealTriangle}

/-- Derivatives within the thickened triangle are unique. -/
theorem uniqueDiffOn_triangleSpace : UniqueDiffOn ℝ triangleSpace := by
  have h := uniqueDiffOn_planeTriangle.prod (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ))
  rwa [show (planeToTriangle ⁻¹' idealTriangle) ×ˢ univ = triangleSpace by
    ext
    simp [triangleSpace]] at h

/-- The tangent vector with the coordinates `v` at the point with the coordinates `x`. -/
def frameAt (I : ModelWithCorners ℝ V H) (g : EuclideanSpace ℝ (Fin 2) → D)
    (x v : EuclideanSpace ℝ (Fin 2) × ℝ) : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (D × ℝ) :=
  tangentMapWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun y => (g y.1, y.2))
    triangleSpace ⟨x, v⟩

namespace IsFaceChart

variable (hg : IsFaceChart o τ f g h)
include hg

/-- The point of the thickened surface depends smoothly on its coordinates. -/
theorem contMDiffOn_space : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
    (fun y : EuclideanSpace ℝ (Fin 2) × ℝ => (g y.1, y.2)) triangleSpace :=
  (hg.contMDiffOn.comp contDiff_fst.contMDiff.contMDiffOn fun _ hy => hy).prodMk
    contDiff_snd.contMDiff.contMDiffOn

/-- A tangent vector in terms of its coordinates. -/
theorem frameAt_snd {x : EuclideanSpace ℝ (Fin 2) × ℝ} (hx : x ∈ triangleSpace)
    (v : EuclideanSpace ℝ (Fin 2) × ℝ) : @Eq (V × ℝ) (frameAt I g x v).2
      (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g (planeToTriangle ⁻¹' idealTriangle) x.1 v.1,
        v.2) := by
  have h1 := ((hg.contMDiffOn _ hx).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have h2 := (h1.comp x (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).hasMFDerivAt.hasMFDerivWithinAt
    fun _ hy => hy).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).hasMFDerivAt.hasMFDerivWithinAt
  have h3 := h2.mfderivWithin (uniqueDiffOn_triangleSpace x hx).uniqueMDiffWithinAt
  exact congrArg (fun L : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] V × ℝ => L v) h3

/-- Vertical coordinates give vertical vectors. -/
theorem frameAt_vertical {x : EuclideanSpace ℝ (Fin 2) × ℝ} (hx : x ∈ triangleSpace) (r : ℝ) :
    @Eq (V × ℝ) (frameAt I g x (0, r)).2 ((0 : V), r) :=
  (hg.frameAt_snd hx _).trans (Prod.ext (map_zero _) rfl)

/-- Continuous coordinates give continuous tangent vectors. -/
theorem continuousOn_frameAt {Z : Type*} [TopologicalSpace Z]
    {x φ : Z → EuclideanSpace ℝ (Fin 2) × ℝ} {s : Set Z} (hx : ContinuousOn x s)
    (hφ : ContinuousOn φ s) (hm : MapsTo x s triangleSpace) :
    ContinuousOn (fun z => frameAt I g (x z) (φ z)) s :=
  (hg.contMDiffOn_space.continuousOn_tangentMapWithin (by simp)
    uniqueDiffOn_triangleSpace.uniqueMDiffOn).comp
    ((tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ)).symm.continuous.comp_continuousOn (hx.prodMk hφ)) hm

/-- The velocity of a curve in terms of that of its coordinates. -/
theorem curveVelocity_frameAt {x φ : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ} {s : Set ℝ} {t : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t) (ht : t ∈ s) (hx : DifferentiableWithinAt ℝ x s t)
    (hm : MapsTo x s triangleSpace) :
    @Eq (V × ℝ) (curveVelocity (fun t => frameAt I g (x t) (φ t)) s t)
      (frameAt I g (x t) (derivWithin x s t)).2 := by
  have h1 := ((hg.contMDiffOn_space _ (hm ht)).mdifferentiableWithinAt (by simp))
  have h2 := h1.hasMFDerivWithinAt.comp t hx.hasFDerivWithinAt.hasMFDerivWithinAt hm
  have h3 := h2.mfderivWithin hs.uniqueMDiffWithinAt
  exact congrArg (fun L : ℝ →L[ℝ] V × ℝ => L 1) h3

/-- Independence of two tangent vectors may be read off their coordinates. -/
theorem linearIndependent_iff {x : EuclideanSpace ℝ (Fin 2) × ℝ} (hx : x ∈ triangleSpace)
    {v w : EuclideanSpace ℝ (Fin 2) × ℝ} :
    LinearIndependent ℝ ![(frameAt I g x v).2, (frameAt I g x w).2] ↔
      LinearIndependent ℝ ![v, w] := by
  let L : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] V × ℝ :=
    mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun y => (g y.1, y.2))
      triangleSpace x
  have hL : Function.Injective L := fun v w e => by
    have e' := ((hg.frameAt_snd hx v).symm.trans e).trans (hg.frameAt_snd hx w)
    exact Prod.ext (hg.injective_mfderivWithin hx (congrArg Prod.fst e')) (congrArg Prod.snd e' : _)
  show LinearIndependent ℝ ![L v, L w] ↔ _
  rw [LinearIndependent.pair_iff, LinearIndependent.pair_iff]
  refine forall₂_congr fun a b => imp_congr_left ?_
  rw [← hL.eq_iff, map_zero, map_add, map_smul, map_smul]

end IsFaceChart

/-- The position `x` and the framing `φ` draw an edge from the side `k` of the triangle to the side
`l`, with upward vertical framing at the ends. -/
structure IsDrawing (k l : Fin 3) (x φ : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) : Prop where
  /-- The position is smooth. -/
  smooth : ContDiffOn ℝ ∞ x (Icc 0 1)
  /-- The framing is continuous. -/
  continuous_framing : ContinuousOn φ (Icc 0 1)
  /-- The points lie over the triangle. -/
  mem : MapsTo x (Icc 0 1) triangleSpace
  /-- The tail lies over the side `k`. -/
  tail : planeToTriangle (x 0).1 (k + 2) = 0
  /-- The head lies over the side `l`. -/
  head : planeToTriangle (x 1).1 (l + 2) = 0
  /-- The other points lie over the interior. -/
  interior : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ i, 0 < planeToTriangle (x t).1 i
  /-- The arc is embedded. -/
  injOn : InjOn x (Icc 0 1)
  /-- The framing is independent of the velocity. -/
  independent : ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![derivWithin x (Icc 0 1) t, φ t]
  /-- At the ends the framing is upward vertical. -/
  upward : ∀ b, ∃ r : ℝ, 0 < r ∧ φ (endTime b) = (0, r)

/-- The times of the ends lie in `[0, 1]`. -/
theorem endTime_mem (b : Bool) : endTime b ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp [endTime]

namespace IsDrawing

variable {k l : Fin 3} {x φ : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ} (hx : IsDrawing k l x φ)
include hx

/-- The end `b` lies on its side. -/
theorem side_end (b : Bool) : planeToTriangle (x (endTime b)).1 ((bif b then l else k) + 2) = 0 := by
  cases b
  exacts [hx.tail, hx.head]

/-- A drawing is an edge of a web. -/
theorem isWebParam (hg : IsFaceChart o τ f g h) (hkl : k ≠ l) (n : ℕ) :
    IsWebParam n (Fin.elim0 : Fin 0 → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (D × ℝ))
      (fun _ : Fin 1 => fun t => frameAt I g (x t) (φ t)) := by
  have hbd : ∀ b, g (x (endTime b)).1 ∈ I.boundary D := fun b =>
    (hg.mem_boundary_iff (hx.mem (endTime_mem b))).2 ⟨_, hx.side_end b⟩
  refine ⟨fun i => i.elim0, fun _ => ⟨⟨?_, ?_, fun t ht => ?_⟩, fun t ht => ?_⟩,
    fun i => i.elim0, fun i => i.elim0, fun j j' t ht t' ht' e => Or.inl ?_,
    fun y _ => ?_, fun y y' _ _ e _ => ?_, fun y hy => ?_⟩
  · exact hg.contMDiffOn_space.comp hx.smooth.contMDiffOn hx.mem
  · exact hg.continuousOn_frameAt hx.smooth.continuousOn hx.continuous_framing hx.mem
  · have h1 := (hg.linearIndependent_iff (hx.mem ht)).2 (hx.independent t ht)
    have h2 := hg.curveVelocity_frameAt (φ := φ) (uniqueDiffOn_Icc_zero_one t ht) ht
      ((hx.smooth t ht).differentiableWithinAt (by simp)) hx.mem
    exact (congrArg (fun v : V × ℝ => LinearIndependent ℝ ![v, (frameAt I g (x t) (φ t)).2]) h2).mpr
      h1
  · show g (x t).1 ∈ I.interior D
    rw [← I.compl_boundary, mem_compl_iff, hg.mem_boundary_iff (hx.mem (Ioo_subset_Icc_self ht))]
    rintro ⟨i, hi⟩
    exact (hx.interior t ht _).ne' hi
  · refine ⟨Subsingleton.elim _ _, hx.injOn ht ht' (Prod.ext ?_ (congrArg Prod.snd e : _))⟩
    exact hg.injOn (hx.mem ht) (hx.mem ht') (congrArg Prod.fst e)
  · obtain ⟨r, hr, e⟩ := hx.upward y.2
    refine ⟨r, hr, ?_⟩
    show (frameAt I g (x (endTime y.2)) (φ (endTime y.2))).2 = _
    rw [e]
    exact hg.frameAt_vertical (hx.mem (endTime_mem y.2)) r
  · obtain ⟨i, b⟩ := y
    obtain ⟨i', b'⟩ := y'
    obtain rfl := Subsingleton.elim i i'
    have e' := hg.side_eq (hx.mem (endTime_mem b)) (hx.mem (endTime_mem b')) (hx.side_end b)
      (hx.side_end b') e
    cases b <;> cases b'
    · rfl
    · exact absurd e' hkl
    · exact absurd e'.symm hkl
    · rfl
  · rw [← I.compl_boundary] at hy
    exact absurd (hbd y.2) hy

/-- The web of a drawing, with the state `s` at the tail and `t` at the head. -/
def web (hg : IsFaceChart o τ f g h) (hkl : k ≠ l) {n : ℕ} (s t : Fin n) : FramedWeb I D n where
  frames := webFrames (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 => fun t => frameAt I g (x t) (φ t))
  vertices := webVertices (fun _ : Fin 1 => fun t => frameAt I g (x t) (φ t))
  states := webStates (fun _ : Fin 1 => fun t => frameAt I g (x t) (φ t)) fun _ b =>
    bif b then t else s
  exists_param := ⟨_, _, _, _, _, hx.isWebParam hg hkl n, rfl, rfl, rfl⟩

omit hx in
/-- The web only depends on the drawing at the times of `[0, 1]`. -/
theorem web_eq (hx : IsDrawing k l x φ) {x' φ' : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hx' : IsDrawing k l x' φ') (e : EqOn x' x (Icc 0 1)) (e' : EqOn φ' φ (Icc 0 1))
    (hg : IsFaceChart o τ f g h) (hkl : k ≠ l) {n : ℕ} (s t : Fin n) :
    hx'.web hg hkl s t = hx.web hg hkl s t := by
  have hr : ∀ r ∈ Icc (0 : ℝ) 1, frameAt I g (x' r) (φ' r) = frameAt I g (x r) (φ r) :=
    fun r hr => by rw [e hr, e' hr]
  have hend : ∀ y, endFrame (fun _ : Fin 1 => fun t => frameAt I g (x' t) (φ' t)) y =
      endFrame (fun _ : Fin 1 => fun t => frameAt I g (x t) (φ t)) y := fun y =>
    hr _ (endTime_mem y.2)
  refine FramedWeb.ext (congrArg (_ ∪ ·) (iUnion_congr fun _ => framedPoints_eq_of_framing
    (a := fun _ => 0) (b := fun _ => 1) (fun _ _ => one_pos)
    (fun r h => congrArg Bundle.TotalSpace.proj (hr r h)) fun r h => ?_)) ?_ (funext fun k => ?_)
  · have h1 : @Eq (V × ℝ) (frameAt I g (x' r) (φ' r)).2 (frameAt I g (x r) (φ r)).2 :=
      congrArg (fun z : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (D × ℝ) => (show V × ℝ from z.2)) (hr r h)
    exact h1.trans ((congrArg₂ (fun a b : V × ℝ => a + b) (one_smul ℝ _) (zero_smul ℝ _)).trans
      (add_zero _)).symm
  · simp only [web, webVertices, hend]
  · simp only [web, webStates, hend]

omit hx in
/-- **A family of drawings gives an isotopy** between the webs of its first and its last member. -/
theorem isotopic_web (hg : IsFaceChart o τ f g h) (hkl : k ≠ l)
    {X Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (hX : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => X p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hΦ : ContinuousOn (fun p : ℝ × ℝ => Φ p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1))
    (hA : ∀ u ∈ Icc (0 : ℝ) 1, IsDrawing k l (X u) (Φ u)) {n : ℕ} (s t : Fin n) :
    ((hA 0 ⟨le_rfl, zero_le_one⟩).web hg hkl s t).Isotopic
      ((hA 1 ⟨zero_le_one, le_rfl⟩).web hg hkl s t) := by
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hm : MapsTo (fun p : ℝ × ℝ => (σ p.1, p.2)) (univ ×ˢ Icc (0 : ℝ) 1)
      (Icc 0 1 ×ˢ Icc 0 1) := fun p hp => ⟨hσ p.1, hp.2⟩
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => (σ p.1, p.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have hX' : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => X (σ p.1) p.2) (univ ×ˢ Icc 0 1) :=
    hX.comp hs.contDiffOn hm
  have hX'' : MapsTo (fun p : ℝ × ℝ => X (σ p.1) p.2) (univ ×ˢ Icc 0 1) triangleSpace :=
    fun p hp => (hA _ (hσ p.1)).mem hp.2
  refine .rel _ _ ⟨0, 1, fun _ => Fin.elim0, fun u _ t => frameAt I g (X (σ u) t) (Φ (σ u) t),
    fun _ b => bif b then t else s, fun i => i.elim0, fun _ => ⟨?_, ?_⟩,
    fun u _ => (hA _ (hσ u)).isWebParam hg hkl n, ?_⟩
  · exact hg.contMDiffOn_space.comp hX'.contMDiffOn hX''
  · exact hg.continuousOn_frameAt hX'.continuousOn (hΦ.comp hs.continuous.continuousOn hm) hX''
  · simp only [σ, Real.smoothTransition.zero, Real.smoothTransition.one]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end IsDrawing

end FurtherTheory.TriangleFrame
