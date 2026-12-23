/-
Images of good vertices under diffeomorphisms that turn a disc.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.GoodVertices
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.TurnedNecks

/-!
# Images of good vertices

A diffeomorphism of a surface that is a rotation by a sign in the coordinate of a disc carries the
vertices of a system of families of circles that are standard on the disc to such vertices of the
other system, with the images of their data.

## Main results

* `FurtherProofs.FloerNaturality.SurfaceMotion.exists_data`: the images of data.
* `FurtherProofs.FloerNaturality.CircleVertex.IsGood.exists_movedPath`: the images of vertices.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open FloerAnalysis.SymFamily (symmetricHomeomorph)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram} {X : SurfaceMotion E}

section Data

variable {a b : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
  {hx : CurveFamily.Crosses a b}

/-- **The images of data** under a diffeomorphism. -/
theorem SurfaceMotion.exists_data (X : SurfaceMotion E) (A : AnalyticData (withCircles ha hb hx)) :
    ∃ A₁ : AnalyticData (withCircles (X.isDiagramFamily ha) (X.isDiagramFamily hb)
      (X.crosses ha hb hx)), A₁.nearDiagonal = symmetricHomeomorph X.map '' A.nearDiagonal ∧
        ∀ Y : MarkedSurface E.Surface, (markedData (D := withCircles ha hb hx) (X.marked Y)
          A).nearDiagonal = (markedData (D := withCircles (X.isDiagramFamily ha)
            (X.isDiagramFamily hb) (X.crosses ha hb hx)) Y A₁).nearDiagonal ∧
          (markedData (D := withCircles ha hb hx) (X.marked Y) A).metric =
            (markedData (D := withCircles (X.isDiagramFamily ha) (X.isDiagramFamily hb)
              (X.crosses ha hb hx)) Y A₁).metric := by
  let Z : MarkedSurface E.Surface := ⟨E.Surface, X.map, X.isOrientationPreservingOn⟩
  let B := markedData (D := withCircles ha hb hx) Z A
  let A₁ : AnalyticData (withCircles (X.isDiagramFamily ha) (X.isDiagramFamily hb)
      (X.crosses ha hb hx)) :=
    { marked := B.marked
      nearDiagonal := B.nearDiagonal
      metric := B.metric
      isData := B.isData
      meetsEveryRegion := B.meetsEveryRegion
      disjoint_closure := B.disjoint_closure
      w_mem := fun k => congrFun X.comp_w k ▸ B.w_mem k }
  have hA₁ : A₁.nearDiagonal = symmetricHomeomorph X.map '' A.nearDiagonal :=
    nearDiagonal_markedData (D := withCircles ha hb hx) Z A
  refine ⟨A₁, hA₁, fun Y => ⟨?_, ?_⟩⟩
  · refine (nearDiagonal_markedData (D := withCircles ha hb hx) (X.marked Y) A).trans
      (Eq.trans ?_ (nearDiagonal_markedData (D := withCircles (X.isDiagramFamily ha)
        (X.isDiagramFamily hb) (X.crosses ha hb hx)) Y A₁).symm)
    rw [hA₁]
    exact (image_congr fun x _ => map_through Z Y x).trans (image_image _ _ _).symm
  · refine (eq_metric_markedData (D := withCircles ha hb hx) (Y := X.marked Y) (A := A)
      (g := (markedData (D := withCircles (X.isDiagramFamily ha) (X.isDiagramFamily hb)
        (X.crosses ha hb hx)) Y A₁).metric) fun x v w => ?_).symm
    have hc (u : ℂ) : (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (X.marked Y).map x u) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Y.map (X.map x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map x u) :=
      congrArg (fun L : ℂ →L[ℝ] ℂ => L u) (mfderiv_comp (I' := 𝓘(ℝ, ℂ)) x
        (Y.map.mdifferentiable (by simp) _) (X.map.mdifferentiable (by simp) _))
    refine (congrArg₂ (fun p q : ℂ => (markedData (D := withCircles (X.isDiagramFamily ha)
      (X.isDiagramFamily hb) (X.crosses ha hb hx)) Y A₁).metric.inner (Y.map (X.map x))
        (Complex.I * p) q) (hc v) (hc w)).trans ?_
    exact (metric_markedData (D := withCircles (X.isDiagramFamily ha) (X.isDiagramFamily hb)
      (X.crosses ha hb hx)) Y A₁ (X.map x) _ _).trans
        (metric_markedData (D := withCircles ha hb hx) Z A x v w)

end Data

variable {N : NeckPlace E} {σ : ℂ} {T : AngleTorus → AngleTorus}

/-- The diffeomorphism on a smaller disc. -/
theorem SurfaceMotion.shrunk {L : NeckPlace E} {l : ℝ} (hT : IsTorusTurn T σ)
    (hN : IsShrunkCoordinate N.coord L.coord l)
    (hX : ∀ x ∈ (L.coord.coord 0).source, X.map x ∈ (L.coord.coord 0).source ∧
      L.coord.coord 0 (X.map x) = σ * L.coord.coord 0 x) :
    ∀ x ∈ (N.coord.coord 0).source, X.map x ∈ (N.coord.coord 0).source ∧
      N.coord.coord 0 (X.map x) = σ * N.coord.coord 0 x := fun x hx => by
  obtain ⟨h1, h2⟩ := (hN.mem_source x).1 hx
  obtain ⟨h3, h4⟩ := hX x h1
  have h5 : X.map x ∈ (N.coord.coord 0).source :=
    (hN.mem_source _).2 ⟨h3, by rwa [h4, hT.norm_mul_eq]⟩
  refine ⟨h5, mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hN.pos.ne') ?_⟩
  rw [← hN.coord_eq _ h5, h4, hN.coord_eq x hx]
  ring

variable (hX : ∀ x ∈ (N.coord.coord 0).source, X.map x ∈ (N.coord.coord 0).source ∧
  N.coord.coord 0 (X.map x) = σ * N.coord.coord 0 x)

include hX in
/-- The diffeomorphism is holomorphic on the disc. -/
theorem SurfaceMotion.isKeptBy : N.IsKeptBy (X.marked (.refl E.Surface)) := fun x hx v => by
  set e := N.coord.coord 0
  have h1 := (contMDiffOn_of_mem_maximalAtlas (N.coord.coord_mem 0)).contMDiffAt
    (e.open_source.mem_nhds hx)
  have h2 := (contMDiffOn_symm_of_mem_maximalAtlas (N.coord.coord_mem 0)).contMDiffAt
    (e.open_target.mem_nhds ((hX x hx).2 ▸ e.map_source (hX x hx).1))
  have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) X.map x := by
    refine ((h2.comp x (contMDiffAt_const.mul h1)).mdifferentiableAt
      (by simp)).congr_of_eventuallyEq (eventually_of_mem (e.open_source.mem_nhds hx)
        fun y hy => ?_)
    exact (e.left_inv (hX y hy).1).symm.trans (congrArg e.symm (hX y hy).2)
  exact ModuliTransport.mfderiv_real_smul_I h3 v

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin E.k} {f : Flavour} {S S₁ : TupleSystem E}
  {Q Q₁ : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ a₁ b₁ : CircleFamily E}

include hX in
/-- **The image of a good vertex** is good. -/
theorem CircleVertex.IsGood.exists_movedPath (hT : IsTorusTurn T σ)
    (hC : X.Carries m S Q a₀ b₀ S₁ Q₁ a₁ b₁)
    {u : CircleVertex m f S Q a₀ b₀} (hu : u.IsGood N) : ∃ M : MovedPath X S₁ u,
      M.source.IsGood N ∧ (M.target hC).IsGood N ∧
      (markedData (D := withCircles u.isLower u.isUpper u.crosses) (X.marked M.surface)
        M.path.1).nearDiagonal = (markedData (D := withCircles (X.isDiagramFamily u.isLower)
          (X.isDiagramFamily u.isUpper) (X.crosses u.isLower u.isUpper u.crosses)) M.surface
            M.image.1).nearDiagonal ∧
      (markedData (D := withCircles u.isLower u.isUpper u.crosses) (X.marked M.surface)
        M.path.1).metric = (markedData (D := withCircles (X.isDiagramFamily u.isLower)
          (X.isDiagramFamily u.isUpper) (X.crosses u.isLower u.isUpper u.crosses)) M.surface
            M.image.1).metric := by
  obtain ⟨A₁, hA₁, h⟩ := X.exists_data u.path.1
  obtain ⟨hV, hg⟩ := h (.refl E.Surface)
  obtain ⟨P, hP, hP', -⟩ := exists_common (D := withCircles (X.isDiagramFamily u.isLower)
    (X.isDiagramFamily u.isUpper) (X.crosses u.isLower u.isUpper u.crosses))
      {x | x.1 ∈ S₁ (X.family u.lower) (X.family u.upper)} (.refl E.Surface) A₁ A₁ A₁
  let r : CirclePath S₁ (X.isDiagramFamily u.isLower) (X.isDiagramFamily u.isUpper)
    (X.crosses u.isLower u.isUpper u.crosses) (.refl E.Surface) := ⟨A₁, P, hP', hP⟩
  let q : CirclePath S u.isLower u.isUpper u.crosses (X.marked (.refl E.Surface)) :=
    ⟨u.path.1, P, (iff_of_eq (congrArg₂ (fun V g =>
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g P) hV hg)).2 hP',
        isLowRegular_through (P := withCircles u.isLower u.isUpper u.crosses)
          (Q := withCircles (X.isDiagramFamily u.isLower) (X.isDiagramFamily u.isUpper)
            (X.crosses u.isLower u.isUpper u.crosses)) X.isOrientationPreservingOn rfl rfl rfl
              (fun x hx => ⟨_, (hC.equiv u ⟨x, hx⟩).2, by
                obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective x.1
                exact ⟨p, .refl _, hp, ((congrArg (symmetricHomeomorph X.map) hp.symm).trans
                  (SymFamily.symmetricMap_mk _ p)).symm⟩⟩) hP⟩
  refine ⟨⟨.refl E.Surface, r, q, rfl⟩, ⟨hu.lower, hu.upper, hu.strong, SurfaceMotion.isKeptBy hX,
    hu.isQuiet⟩, ⟨fun i t => SurfaceMotion.notMem_source hT hX (hu.lower i t), fun i t =>
      SurfaceMotion.notMem_source hT hX (hu.upper i t), hC.setting_pair hu.strong,
        NeckPlace.isKeptBy_refl, ?_⟩, hV, hg⟩
  rintro x ⟨y, hy, hyN⟩
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  obtain ⟨i, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hy
  refine hA₁.symm ▸ ⟨SymmetricProductSpace.mk (X.map.symm ∘ p), hu.isQuiet _
    ⟨_, SymmetricProductSpace.mem_points_mk.2 ⟨i, rfl⟩, ?_⟩,
      (SymFamily.symmetricMap_mk _ _).trans (congrArg SymmetricProductSpace.mk
        (funext fun j => X.map.apply_symm_apply _))⟩
  by_contra h
  exact SurfaceMotion.notMem_source hT hX h
    ((congrArg (· ∈ (N.coord.coord 0).source) (X.map.apply_symm_apply (p i))).mpr hyN)

end FurtherProofs.FloerNaturality
