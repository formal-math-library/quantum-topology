/-
The ribbons, the arcs and the coupons under the map between the two gluings of a filling.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Topology.HomeomorphicGraphs
import Canon.Lemmas.DGGPR.LawsHold.Ribbons
import Canon.Lemmas.FurtherNotions.Proofs.FRSGluing.LensMap

/-!
# The graph of a filling that is pushed off the balls

The filling is pushed off the balls along the lines of its collar.  A map that carries lines to
lines, with parameters that may depend on the line, carries the ribbon along a line to the ribbon
along its image: a framing is only given up to the direction of the ribbon.  So the ribbons of the
filling stay on these lines, and over the centres of the caps they are cut at the depth of the
balls.  There the arcs of the balls run along the same lines, from the coupons to the ribbons of the
filling.  The coupons of the filling are not moved, and those of the balls become those of the
gluing cobordism.

## Main results

* `FurtherNotions.FRSGluing.image_coreFigure_of_shear`: ribbons under maps that shear the lines.
* `FurtherNotions.FRSGluing.figure_fst_lensMap_inl`: the ribbons of the filling.
* `FurtherNotions.FRSGluing.figure_fst_lensMap_inr`: the arcs of the balls.
* `FurtherNotions.FRSGluing.figure_snd_lensMap_inl`, `FurtherNotions.FRSGluing.figure_snd_lensMap_inr`: the
  coupons.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Manifold Set Filter Topology
open DefectTQFT DefectTQFT.FRS DefectTQFT.RoundSphere FurtherTheory.FRSGluing
open scoped ContDiff

noncomputable section

universe v u

namespace FurtherNotions.FRSGluing

section Shear

variable {C : Type u} {F : BordismB.ClosedOrientedManifold 2} {X Y : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]

/-- **A map carrying lines to lines with sheared parameters** carries the figure over a point to the
figure over it. -/
theorem image_coreFigure_of_shear {Ψ : ℝ × F.carrier → X} {Ψ' : ℝ × F.carrier → Y} {j : X → Y}
    {φ : ℝ × F.carrier → ℝ} {d v : ℝ} {p : MarkedPoint C F}
    (hj : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (Ψ (v, p.pt)))
    (hΨ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) Ψ (v, p.pt))
    (hΨ' : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) Ψ' (φ (v, p.pt), p.pt))
    (hφ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) φ (v, p.pt))
    (hφd : HasDerivAt (fun t => φ (t, p.pt)) d v) (hd : 0 < d)
    (he : ∀ᶠ q in 𝓝 (v, p.pt), j (Ψ q) = Ψ' (φ q, q.2)) :
    (fun z => (⟨j z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 z.2.2.1, z.2.2.2⟩ :
      Σ x : Y, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) ''
      coreFigure Ψ p v = coreFigure Ψ' p (φ (v, p.pt)) := by
  set L : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (Ψ (v, p.pt))
  set D : EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ (t, p.pt)) v 1
  set D' : EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ' (t, p.pt)) (φ (v, p.pt)) 1 with hD'
  set S : EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Ψ (v, y)) p.pt p.vec
  set S' : EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Ψ' (φ (v, p.pt), y)) p.pt p.vec with hS'
  have hline : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ (t, p.pt)) v :=
    hΨ.comp v (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hline' : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ' (t, p.pt)) (φ (v, p.pt)) :=
    hΨ'.comp (φ (v, p.pt)) (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have hsurf : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Ψ (v, y)) p.pt :=
    hΨ.comp p.pt (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hpt : j (Ψ (v, p.pt)) = Ψ' (φ (v, p.pt), p.pt) := he.self_of_nhds
  have htan : L D = d • D' := by
    have e : j ∘ (fun t => Ψ (t, p.pt)) =ᶠ[𝓝 v] (fun t => Ψ' (t, p.pt)) ∘ fun t => φ (t, p.pt) :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually he
    have h := e.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡∂ (2 + 1))
    rw [mfderiv_comp v hj hline, mfderiv_comp v (g := fun t => Ψ' (t, p.pt)) hline'
      hφd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hφd.hasFDerivAt.fderiv] at h
    set A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Ψ' (t, p.pt)) (φ (v, p.pt)) with hA
    refine (congrArg (fun M : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => M 1) h).trans ?_
    show A (ContinuousLinearMap.toSpanSingleton ℝ d 1) = d • A 1
    rw [ContinuousLinearMap.toSpanSingleton_apply_one, ← map_smul, smul_eq_mul, mul_one]
  -- the framing moves by a multiple of the direction
  obtain ⟨k, hnor⟩ : ∃ k : ℝ, L S = S' + k • D' := by
    set M : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) Ψ' (φ (v, p.pt), p.pt) with hM
    set N : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) φ (v, p.pt) with hN
    have e : j ∘ (fun y => Ψ (v, y)) =ᶠ[𝓝 p.pt] fun y => Ψ' (φ (v, y), y) :=
      (continuous_const.prodMk continuous_id).continuousAt.eventually he
    have h := e.mfderiv_eq (I := 𝓡 2) (I' := 𝓡∂ (2 + 1))
    rw [mfderiv_comp p.pt hj hsurf] at h
    have hg : HasMFDerivAt (𝓡 2) (𝓘(ℝ, ℝ).prod (𝓡 2)) (fun y => (v, y)) p.pt
        ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) :=
      (hasMFDerivAt_const v p.pt).prodMk (hasMFDerivAt_id p.pt)
    have h1 := (hφ.hasMFDerivAt.comp p.pt hg).prodMk (hasMFDerivAt_id (I := 𝓡 2) p.pt)
    have h2 := (HasMFDerivAt.comp (f := fun y => (φ (v, y), y)) (g := Ψ') p.pt hΨ'.hasMFDerivAt
      h1).mfderiv
    have h3 : L S = M (N (0, p.vec), p.vec) :=
      (congrArg (fun M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) =>
        M p.vec) h).trans (congrArg
          (fun M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => M p.vec) h2)
    have h4 : D' = M (1, 0) := by
      have hl : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) (fun t : ℝ => (t, p.pt)) (φ (v, p.pt))
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))) :=
        (hasMFDerivAt_id _).prodMk (hasMFDerivAt_const _ _)
      exact congrArg (fun M : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => M 1)
        (hΨ'.hasMFDerivAt.comp (φ (v, p.pt)) hl).mfderiv
    have h5 : S' = M (0, p.vec) := by
      have hl : HasMFDerivAt (𝓡 2) (𝓘(ℝ, ℝ).prod (𝓡 2)) (fun y => (φ (v, p.pt), y)) p.pt
          ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).prod
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) :=
        (hasMFDerivAt_const _ p.pt).prodMk (hasMFDerivAt_id p.pt)
      exact congrArg (fun M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) =>
        M p.vec) (hΨ'.hasMFDerivAt.comp p.pt hl).mfderiv
    refine ⟨N (0, p.vec), ?_⟩
    rw [h3, h4, h5, ← map_smul, ← map_add]
    refine congrArg M (Prod.ext (by simp) ?_)
    show (p.vec : EuclideanSpace ℝ (Fin 2)) = p.vec + N (0, p.vec) • 0
    rw [smul_zero, add_zero]
  ext z
  constructor
  · rintro ⟨_, ⟨α, hα, β, hβ, c, rfl⟩, rfl⟩
    refine ⟨α * d, mul_pos hα hd, β, hβ, β * k + c * d, figurePoint_ext hpt ?_ ?_ _⟩
    · show L ((α * outward p.positive) • D) = (α * d * outward p.positive) • D'
      rw [map_smul, htan, smul_smul]
      exact congrArg (· • D') (by ring)
    · show L (β • S + c • D) = β • S' + (β * k + c * d) • D'
      rw [map_add, map_smul, map_smul, htan, hnor, smul_smul, smul_add, smul_smul, add_smul,
        add_assoc]
  · rintro ⟨α, hα, β, hβ, c, rfl⟩
    refine ⟨_, ⟨α / d, div_pos hα hd, β, hβ, (c - β * k) / d, rfl⟩, figurePoint_ext hpt ?_ ?_ _⟩
    · show L ((α / d * outward p.positive) • D) = (α * outward p.positive) • D'
      rw [map_smul, htan, smul_smul]
      exact congrArg (· • D') (by field_simp)
    · show L (β • S + ((c - β * k) / d) • D) = β • S' + c • D'
      rw [map_add, map_smul, map_smul, htan, hnor, smul_smul, div_mul_cancel₀ _ hd.ne', smul_add,
        smul_smul, sub_smul]
      abel

end Shear

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E S H : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ} {U U' : ι → C}
  {T : TwiceCut E f ε U U' S H} {P : ArcPairs S} {σ : ι ≃ Fin P.num}
  {glue : S.surface.carrier → E.surface.carrier} {coupon : ∀ i, (U' i)ᘁ ⟶ U i}
  {A : DecoratedCobordism DecoratedSurface.empty S}
  {B : DecoratedCobordism DecoratedSurface.empty H}
  {Ψ : B.toBordismB.carrier → ι × (ℝ × ℝ × ℝ)} {δ : ℝ}
  {X X' : DecoratedCobordism DecoratedSurface.empty E}
  {j Q : A.toBordismB.carrier → X.toBordismB.carrier} {D s d ρ : ℝ}

/-- A map is differentiable where it is so after a local diffeomorphism. -/
theorem mdifferentiableAt_of_comp_right {F G F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {H₁ H₂ H₃ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₃]
    {I₁ : ModelWithCorners ℝ F H₁} {I₂ : ModelWithCorners ℝ G H₂} {I₃ : ModelWithCorners ℝ F' H₃}
    {M N L : Type*} [TopologicalSpace M] [ChartedSpace H₁ M] [TopologicalSpace N]
    [ChartedSpace H₂ N] [TopologicalSpace L] [ChartedSpace H₃ L] {g : M → N} {k : N → L} {x : M}
    (hg : IsLocalDiffeomorphAt I₁ I₂ ∞ g x) (h : MDifferentiableAt I₁ I₃ (k ∘ g) x) :
    MDifferentiableAt I₂ I₃ k (g x) := by
  have h1 : MDifferentiableAt I₂ I₁ hg.localInverse (g x) :=
    hg.localInverse_isLocalDiffeomorphAt.mdifferentiableAt (by simp)
  have h2 : hg.localInverse (g x) = x := hg.localInverse_left_inv hg.localInverse_mem_target
  have h3 : MDifferentiableAt I₂ I₃ ((k ∘ g) ∘ hg.localInverse) (g x) :=
    MDifferentiableAt.comp (g x) (h2.symm ▸ h) h1
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hg.localInverse_eventuallyEq_right] with y hy
  exact congrArg k (Eq.symm hy)

/-- At the marked points the height over the rims is differentiable: there it is `0` or `1`. -/
theorem capHeight_mark {m : MarkedPoint C S.surface} (hm : m ∈ S.marks) :
    MDifferentiableAt (𝓡 2) 𝓘(ℝ) T.pieces.capHeight m.pt ∧
      ((∃ i b, m.pt = T.cap i b (ofSpace (pole b)) ∧ T.pieces.capHeight m.pt = 1) ∨
        ((∀ i b, m.pt ≠ T.cap i b (ofSpace (pole b))) ∧ T.pieces.capHeight m.pt = 0)) := by
  rcases T.isMarked.only m hm with ⟨m', hm', e⟩ | ⟨i, b, e⟩
  · have hn := T.isMarked.notMem m' hm'
    refine ⟨?_, Or.inr ⟨fun i b e' => ?_, ?_⟩⟩
    · rw [e]
      refine mdifferentiableAt_of_comp_right (T.pieces.isLocalDiffeomorphAt_rest hn)
        ((mdifferentiableAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_)
      filter_upwards [T.pieces.isClosed_equators.isOpen_compl.mem_nhds hn] with x hx
      exact T.pieces.capHeight_rest hx
    · refine T.pieces.rest_ne_cap hn (i := i) (b := b) ?_ (e.symm.trans e')
      rw [side_mul_height_pole]
      exact zero_le_one
    · rw [e]
      exact T.pieces.capHeight_rest hn
  · have hp : 0 < side b * height (ofSpace (pole b)) := by
      rw [side_mul_height_pole]
      exact one_pos
    refine ⟨?_, Or.inl ⟨i, b, e, ?_⟩⟩
    · rw [e]
      refine mdifferentiableAt_of_comp_right (T.pieces.isLocalDiffeomorphAt_cap
        (pole_mem_polarCap T.first.width.1 b)) (((contMDiff_const.mul
          contMDiff_height).mdifferentiable (by simp) _).congr_of_eventuallyEq (f := fun u =>
            side b * height u) ?_)
      filter_upwards [(isOpen_lt continuous_const
        (continuous_const.mul continuous_height)).mem_nhds hp] with u hu
      have hu : 0 < side b * height u := hu
      rw [Function.comp_apply, T.pieces.capHeight_cap hu.le, abs_height_eq hu.le]
    · rw [e, T.pieces.capHeight_cap hp.le, abs_height_eq hp.le, side_mul_height_pole]

/-- The lines of the collar of the filling, upwards. -/
abbrev fillingLine (A : DecoratedCobordism DecoratedSurface.empty S) (q : ℝ × S.surface.carrier) :
    A.toBordismB.carrier :=
  collarLine A.toBordismB.outCollar true q

/-- The line over a point at a negative height. -/
theorem fillingLine_apply (v : ℝ) (y : S.surface.carrier) :
    fillingLine A (v, y) = A.toBordismB.outCollar (halfLineMk (-v), y) := by
  simp [fillingLine, collarLine, outward]

/-- The ribbon of the arc `b` in the ball `i` at the distance `r` of the centre. -/
def arcFigure (U U' : ι → C) (Ψ : B.toBordismB.carrier → ι × (ℝ × ℝ × ℝ)) (i : ι) (b : Bool)
    (r : ℝ) : Set (Σ x : B.toBordismB.carrier,
      TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) :=
  {z | ∃ a > (0 : ℝ), ∃ d > (0 : ℝ), ∃ c : ℝ, Ψ z.1 = (i, (0, 0, side b * r)) ∧
    z.2.2.2 = (if b then U' i else U i) ∧
    mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => (Ψ x).2) z.1 z.2.1 =
      ((0 : ℝ), (0 : ℝ), a * side b) ∧
    mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => (Ψ x).2) z.1 z.2.2.1 = ((0 : ℝ), d, c)}

/-- On the boundary of a ball the coordinates lie on the sphere. -/
theorem sqLength_ballCoord (hB : IsArcReading T.sphere U U' coupon B Ψ δ)
    {b : B.toBordismB.carrier} (hb : b ∈ (𝓡∂ (2 + 1)).boundary B.toBordismB.carrier) :
    sqLength (Ψ b).2 = 1 := by
  rw [B.toBordismB.boundary_eq] at hb
  rcases hb with ⟨⟨-, y⟩, -⟩ | ⟨⟨t, y⟩, ht, rfl⟩
  · exact isEmptyElim y
  · obtain rfl : t = halfLineMk 0 := (halfLine_coord_eq_zero_iff t).1 ht
    obtain ⟨i, u, rfl⟩ := T.isSpheres.surjective y
    rw [show Ψ (B.toBordismB.outCollar (halfLineMk 0, T.sphere i u)) = _ from hB.outEnd i u]
    exact DefectTQFT.RoundSheets.sqLength_spacePoint u

/-- Inside, the lines are differentiable. -/
theorem mdifferentiableAt_fillingLine {v : ℝ} (hv : v < 0) (y : S.surface.carrier) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) (fillingLine A) (v, y) :=
  mdifferentiableAt_collarLine A.toBordismB.isLocalDiffeomorph_outCollar
    (by simpa [outward] using hv) y

variable (h : IsLensData T P σ glue coupon A B Ψ δ X j Q D s d ρ)
include h

/-- The depths to which the points over a marked point are pushed. -/
theorem lensDepth_mem {m : MarkedPoint C S.surface} (hm : m ∈ S.marks) {t : ℝ}
    (ht : t ∈ Ioo 0 ρ) : lensDepth d (4 * s) (T.pieces.capHeight m.pt) t ∈ Ioo 0 ρ := by
  obtain ⟨-, ⟨i, b, -, e⟩ | ⟨-, e⟩⟩ := capHeight_mark (T := T) hm
  · rw [e]
    exact ⟨lensDepth_pos h ht.1.le, lensDepth_lt h ht.2⟩
  · rwa [e, lensDepth_height_zero]

/-- Over the marked points the absorption is differentiable along the lines. -/
theorem mdifferentiableAt_absorbedLine {m : MarkedPoint C S.surface} (hm : m ∈ S.marks) {v : ℝ}
    (hv : v ∈ Ioo (-ρ) 0) :
    MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) Q (fillingLine A (v, m.pt)) ∧
      MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) (Q ∘ fillingLine A) (v, m.pt) := by
  have h1 : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) Q (fillingLine A (v, m.pt)) := by
    rw [fillingLine_apply]
    exact (isLocalDiffeomorphAt_absorption h (by linarith [hv.2]) (by linarith [hv.1])
      ⟨m, hm, rfl⟩).mdifferentiableAt (by simp)
  exact ⟨h1, h1.comp _ (mdifferentiableAt_fillingLine hv.2 _)⟩

/-- **The ribbons over the marked points are moved along their lines.** -/
theorem image_lensMap_coreFigure {m : MarkedPoint C S.surface} (hm : m ∈ S.marks) {v : ℝ}
    (hv : v ∈ Ioo (-ρ) 0) :
    (BordismFigure.map (lensMap T P σ A B Q Ψ d (4 * s) ∘ Sum.inl)
      (coreFigure (fillingLine A) m v, ∅)).1 = coreFigure (Q ∘ fillingLine A) m
        (-lensDepth d (4 * s) (T.pieces.capHeight m.pt) (-v)) := by
  have ht : -v ∈ Ioo 0 ρ := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  have hτ := lensDepth_mem h hm ht
  have hK := (capHeight_mark (T := T) hm).1
  obtain ⟨a, ha, hd⟩ := (h.push_mono _ ⟨T.pieces.capHeight_nonneg m.pt,
    T.pieces.capHeight_le_one m.pt⟩).2 (-v)
  refine image_coreFigure_of_shear (d := a)
    (φ := fun q => -lensDepth d (4 * s) (T.pieces.capHeight q.2) (-q.1)) ?_
    (mdifferentiableAt_fillingLine hv.2 _) (mdifferentiableAt_absorbedLine h hm
      ⟨by linarith [hτ.2], by linarith [hτ.1]⟩).2 ?_ ?_ ha ?_
  · rw [fillingLine_apply]
    exact (isLocalDiffeomorphAt_lensMap_inl h ((outCollar_mem_support_iff h ht.1.le ht.2).2
      ⟨m, hm, rfl⟩) (outCollar_notMem_boundary _ ht.1 _)).mdifferentiableAt (by simp)
  · have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ)
        (fun q : ℝ × S.surface.carrier => (T.pieces.capHeight q.2, -q.1)) (v, m.pt) :=
      (hK.comp (v, m.pt) mdifferentiableAt_snd).prodMk_space
        ((differentiable_neg.differentiableAt (x := v)).mdifferentiableAt.comp (v, m.pt)
          mdifferentiableAt_fst)
    exact MDifferentiableAt.comp (g := fun p : ℝ × ℝ => -lensDepth d (4 * s) p.1 p.2) (v, m.pt)
      ((contDiff_lensDepth d (4 * s)).neg.contMDiff.mdifferentiable (by simp) _) h1
  · exact (hd.scomp v (hasDerivAt_neg v)).neg.congr_deriv (by simp)
  · filter_upwards [continuousAt_fst.eventually (eventually_lt_nhds hv.2)] with q hq
    obtain ⟨v', y⟩ := q
    have hq : v' < 0 := hq
    rw [fillingLine_apply, Function.comp_apply, Function.comp_apply, fillingLine_apply, neg_neg]
    exact congrArg Q (T.pieces.pushOff_outCollar A.toBordismB (by linarith) y)

/-- The ribbons over the marked points under the absorption. -/
theorem image_absorption_coreFigure {m : MarkedPoint C S.surface} (hm : m ∈ S.marks) {v : ℝ}
    (hv : v ∈ Ioo (-ρ) 0) : (BordismFigure.map Q (coreFigure (fillingLine A) m v, ∅)).1 =
      coreFigure (Q ∘ fillingLine A) m v := by
  obtain ⟨h1, h2⟩ := mdifferentiableAt_absorbedLine h hm hv
  exact image_coreFigure (f := id) h1 (mdifferentiableAt_fillingLine hv.2 _) h2
    (hasDerivAt_id v) one_pos (Eventually.of_forall fun _ => rfl)

/-- The centres of the caps are the poles of the hemispheres. -/
theorem mem_centres_iff {y : S.surface.carrier} :
    y ∈ P.centres ↔ ∃ i b, y = T.cap i b (ofSpace (pole b)) := by
  constructor
  · rintro ⟨⟨n, b⟩, rfl⟩
    obtain ⟨i, rfl⟩ := σ.surjective n
    exact ⟨i, b, h.caps i b _ (pole_mem b)⟩
  · rintro ⟨i, b, rfl⟩
    exact ⟨(σ i, b), h.caps i b _ (pole_mem b)⟩

/-- The ribbons of the filling in its collar are those along the lines over the marked points. -/
theorem coreFigure_subset {m : MarkedPoint C S.surface} (hm : m ∈ S.marks) {v : ℝ}
    (hv : v ∈ Ioo (-ρ) 0) : coreFigure (fillingLine A) m v ⊆ A.graph.figure.1 := fun z hz =>
  (h.straight.2.1.ge (mem_ribbonsOver_iff.2 ⟨m, hm, v, by
    simp only [mem_ofPred_eq, outward, ↓reduceIte, neg_mul, one_mul, mem_Ioo]
    exact ⟨by linarith [hv.2], by linarith [hv.1]⟩, hz⟩)).1

/-- A ribbon of the filling in its collar runs along the line over a marked point. -/
theorem exists_mem_coreFigure
    {z : Σ x : A.toBordismB.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C}
    (hz : z ∈ A.graph.figure.1) (hc : z.1 ∈ A.toBordismB.outCollar '' {p | halfLineCoord p.1 < ρ}) :
    ∃ m ∈ S.marks, ∃ v ∈ Ioo (-ρ) 0, z ∈ coreFigure (fillingLine A) m v := by
  obtain ⟨m, hm, v, hv, hzv⟩ := mem_ribbonsOver_iff.1 (h.straight.2.1.le ⟨hz, hc⟩)
  simp only [mem_ofPred_eq, outward, ↓reduceIte, neg_mul, one_mul, mem_Ioo] at hv
  exact ⟨m, hm, v, ⟨by linarith [hv.2], by linarith [hv.1]⟩, hzv⟩

/-- Below the collar the filling is not moved. -/
theorem lensMap_eventuallyEq {x : A.toBordismB.carrier}
    (hx : x ∉ A.toBordismB.outCollar '' {p | halfLineCoord p.1 < ρ}) :
    lensMap T P σ A B Q Ψ d (4 * s) ∘ Sum.inl =ᶠ[𝓝 x] Q := by
  filter_upwards [T.pieces.pushOff_eventuallyEq A.toBordismB (c := 4 * s) h.push_pos
    fun ⟨p, hp, e⟩ => hx ⟨p, hp.trans_lt h.push_lt, e⟩] with y hy
  exact congrArg Q hy

/-- **The ribbons of the filling**: over the centres they are cut at the depth of the lenses. -/
theorem figure_fst_lensMap_inl :
    (A.graph.figure.map (lensMap T P σ A B Q Ψ d (4 * s) ∘ Sum.inl)).1 =
      (BordismFigure.map Q ({z ∈ A.graph.figure.1 | z.1 ∉ A.toBordismB.outCollar ''
        {p | halfLineCoord p.1 ≤ 4 * s ∧ p.2 ∈ P.centres}}, ∅)).1 := by
  have hs : 0 < 4 * s := by linarith [h.depth_pos]
  -- the parts below the collar
  have hfar : ∀ z : Σ x : A.toBordismB.carrier,
        TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C,
      z.1 ∉ A.toBordismB.outCollar '' {p | halfLineCoord p.1 < ρ} →
      (BordismFigure.map (lensMap T P σ A B Q Ψ d (4 * s) ∘ Sum.inl) ({z}, ∅)).1 =
        (BordismFigure.map Q ({z}, ∅)).1 := fun z hz =>
    congrArg Prod.fst (figure_map_congr (fun w hw => by
      obtain rfl : w = z := hw
      exact lensMap_eventuallyEq h hz) fun w hw => hw.elim)
  -- the cut parts of the lines
  have hcut : ∀ m ∈ S.marks, ∀ v ∈ Ioo (-ρ) 0, ∀ z ∈ coreFigure (fillingLine A) m v,
      (z.1 ∈ A.toBordismB.outCollar '' {p | halfLineCoord p.1 ≤ 4 * s ∧ p.2 ∈ P.centres} ↔
        -v ≤ 4 * s ∧ T.pieces.capHeight m.pt = 1) := by
    intro m hm v hv z hz
    rw [fst_of_mem_coreFigure hz, fillingLine_apply, A.toBordismB.injective_outCollar.mem_set_image,
      mem_ofPred_eq, halfLineCoord_mk_of_nonneg (by linarith [hv.2]), mem_centres_iff h]
    refine and_congr_right fun _ => ?_
    obtain ⟨-, ⟨i, b, e, e'⟩ | ⟨e, e'⟩⟩ := capHeight_mark (T := T) hm
    · exact iff_of_true ⟨i, b, e⟩ e'
    · exact iff_of_false (fun ⟨i, b, e1⟩ => e i b e1) (by rw [e']; exact zero_ne_one)
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    by_cases hc : z.1 ∈ A.toBordismB.outCollar '' {p | halfLineCoord p.1 < ρ}
    · obtain ⟨m, hm, v, hv, hzv⟩ := exists_mem_coreFigure h hz hc
      have hτ := lensDepth_mem h hm (t := -v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
      have h1 := (image_lensMap_coreFigure h hm hv).le ⟨z, hzv, rfl⟩
      have hv' : -lensDepth d (4 * s) (T.pieces.capHeight m.pt) (-v) ∈ Ioo (-ρ) 0 :=
        ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      rw [← image_absorption_coreFigure h hm hv'] at h1
      obtain ⟨w, hw, e⟩ := h1
      refine ⟨w, ⟨coreFigure_subset h hm hv' hw, fun hcw => ?_⟩, e⟩
      obtain ⟨h2, h3⟩ := (hcut m hm _ hv' w hw).1 hcw
      rw [neg_neg, h3] at h2
      have := (h.push_mono 1 ⟨zero_le_one, le_rfl⟩).1 (show (0 : ℝ) < -v by linarith [hv.2])
      rw [lensDepth_zero, mul_one] at this
      exact absurd h2 (not_le.2 this)
    · obtain ⟨w, rfl, e⟩ := (hfar z hc).le ⟨z, rfl, rfl⟩
      exact ⟨w, ⟨hz, fun ⟨p, hp, e'⟩ => hc ⟨p, hp.1.trans_lt (four_mul_lt h), e'⟩⟩, e⟩
  · rintro _ ⟨w, ⟨hw, hkeep⟩, rfl⟩
    by_cases hc : w.1 ∈ A.toBordismB.outCollar '' {p | halfLineCoord p.1 < ρ}
    · obtain ⟨m, hm, v, hv, hwv⟩ := exists_mem_coreFigure h hw hc
      have h1 := (image_absorption_coreFigure h hm hv).le ⟨w, hwv, rfl⟩
      have hh := (capHeight_mark (T := T) hm).2
      have hlow : 4 * s * T.pieces.capHeight m.pt < -v := by
        rcases hh with ⟨i, b, e, e'⟩ | ⟨e, e'⟩
        · rw [e', mul_one]
          exact not_le.1 fun hle => hkeep ((hcut m hm v hv w hwv).2 ⟨hle, e'⟩)
        · rw [e', mul_zero]
          linarith [hv.2]
      obtain ⟨t, ht, e⟩ := exists_lensDepth_eq h.push_pos
        (mul_nonneg hs.le (T.pieces.capHeight_nonneg m.pt)) hlow.le
      have ht0 : 0 < t := ht.lt_of_ne fun e0 => by
        rw [← e0, lensDepth_zero] at e
        exact hlow.ne e
      have htρ : t < ρ := by
        rcases lt_or_ge t d with h2 | h2
        · exact h2.trans h.push_lt
        · rw [lensDepth_of_ge h.push_pos h2] at e
          linarith [hv.1]
      have hv' : -t ∈ Ioo (-ρ) 0 := ⟨by linarith, by linarith⟩
      have h2 := image_lensMap_coreFigure h hm hv'
      rw [neg_neg, e, neg_neg] at h2
      rw [← h2] at h1
      obtain ⟨z, hz, e⟩ := h1
      exact ⟨z, coreFigure_subset h hm hv' hz, e⟩
    · obtain ⟨z, rfl, e⟩ := (hfar w hc).ge ⟨w, rfl, rfl⟩
      exact ⟨z, hw, e⟩

/-- The marked point at the pole of a hemisphere. -/
theorem exists_pole_mark (i : ι) (b : Bool) : ∃ m ∈ S.marks,
    m.pt = T.cap i b (ofSpace (pole b)) ∧ m.pt = P.capCoord (σ i) b 0 ∧ m.positive = false ∧
      m.colour = (if b then U i else U' i) ∧
      ∃ a > (0 : ℝ), (m.vec : EuclideanSpace ℝ (Fin 2)) =
        a • (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) (P.capCoord (σ i) b) 0
          (EuclideanSpace.single 1 1) : EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨m, hm, hmp, hpos, hcol, -⟩ := T.isMarked.new i b
  obtain ⟨m', hm', hmp', -, -, a, ha, hv⟩ := P.exists_mark_scale (σ i) b
  have e : P.cap (σ i) b (pole b) = T.cap i b (ofSpace (pole b)) := h.caps i b _ (pole_mem b)
  obtain rfl : m = m' := S.injOn_pt hm hm' (hmp.trans (e.symm.trans hmp'.symm))
  refine ⟨m, hm, hmp, hmp'.trans (ArcPairs.capCoord_zero _ _).symm, hpos, hcol, a, ha, ?_⟩
  rw [ArcPairs.mfderiv_capCoord_zero]
  exact hv

/-- **The arcs of the balls run along the lines over the poles.** -/
theorem image_arcFigure {m : MarkedPoint C S.surface} (hm : m ∈ S.marks) {i : ι} {b : Bool}
    (hmp : m.pt = T.cap i (!b) (ofSpace (pole !b))) {r : ℝ} (hr : r ∈ Ico (1 / 4 : ℝ) 1) :
    (BordismFigure.map (lensMap T P σ A B Q Ψ d (4 * s) ∘ Sum.inr) (arcFigure U U' Ψ i b r, ∅)).1 =
      coreFigure (Q ∘ fillingLine A) m (-(4 * s * r)) := by
  have hs : 0 < 4 * s := by linarith [h.depth_pos]
  have hs0 : s ≠ 0 := h.depth_pos.ne'
  have hr0 : 0 < r := hr.1.trans_lt' (by norm_num)
  obtain ⟨m', hm', hmp', hmc, hpos, hcol, k, hk, hvec⟩ := exists_pole_mark h i (!b)
  obtain rfl : m = m' := S.injOn_pt hm hm' (hmp.trans hmp'.symm)
  set v : ℝ := -(4 * s * r) with hv
  have hvI : v ∈ Ioo (-ρ) 0 := by
    have h1 := four_mul_lt h
    constructor <;> nlinarith [hr.2]
  set q₀ : ℝ × ℝ × ℝ := (0, 0, side b * r) with hq₀
  have hsb : side b * side b = 1 := side_mul_self b
  have habs : |side b| = 1 := by cases b <;> simp [side]
  -- the point of the ball
  obtain ⟨b₀, hb₀⟩ : ((i, q₀) : ι × (ℝ × ℝ × ℝ)) ∈ range Ψ := h.balls.range_eq.ge
    ⟨mem_univ _, show (0 : ℝ) ^ 2 + 0 ^ 2 + (side b * r) ^ 2 ≤ 1 by
      rw [mul_pow, pow_two (side b), hsb]
      nlinarith [hr.2]⟩
  have hbd : b₀ ∉ (𝓡∂ (2 + 1)).boundary B.toBordismB.carrier := fun hb => by
    have h1 := sqLength_ballCoord h.balls hb
    rw [hb₀, sqLength] at h1
    simp only [hq₀, mul_pow, pow_two (side b), hsb] at h1
    nlinarith [hr.2]
  set G : ℝ × ℝ × ℝ → X.toBordismB.carrier := fun q =>
    Q (P.signedCollar A (σ i) (lensCoord (4 * s) hs.ne' q)) with hG
  have hGd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) G q₀ := by
    refine MDifferentiableAt.comp (I' := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)))
      (g := fun z => Q (P.signedCollar A (σ i) z)) q₀ ?_
      (lensCoord (4 * s) hs.ne').differentiableAt.mdifferentiableAt
    have e : lensCoord (4 * s) hs.ne' q₀ = (-(4 * s * (side b * r)), 0) := by
      rw [lensCoord_apply]
      exact Prod.ext rfl (by ext k; fin_cases k <;> rfl)
    rw [e]
    refine (isLocalDiffeomorphAt_signed_centre h i (neg_ne_zero.2 (mul_ne_zero hs.ne'
      (mul_ne_zero (left_ne_zero_of_mul_eq_one hsb) hr0.ne'))) ?_).mdifferentiableAt (by simp)
    rw [abs_neg, abs_mul (4 * s), abs_mul (side b), habs, one_mul, abs_of_pos hs, abs_of_pos hr0]
    linarith [hvI.1]
  set M : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) G q₀ with hM
  set Λ : ℝ × S.surface.carrier → X.toBordismB.carrier := Q ∘ fillingLine A with hΛ
  have hΛd : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) Λ (v, m.pt) :=
    (mdifferentiableAt_absorbedLine h hm hvI).2
  have hsign : ∀ t < 0, decide (0 ≤ side b * t) = !b ∧ |side b * t| = -t := fun t ht => by
    rw [abs_mul, habs, one_mul, abs_of_neg ht]
    cases b <;> simp [side, ht, ht.le]
  have hmid : ∀ t < 0, Λ (t, m.pt) = G (0, 0, -(side b / (4 * s)) * t) := fun t ht => by
    have e : -(4 * s * (-(side b / (4 * s)) * t)) = side b * t := by field_simp
    obtain ⟨h1, h2⟩ := hsign t ht
    simp only [hG, lensCoord_apply, ArcPairs.signedCollar, e, h1, h2, hΛ, Function.comp_apply,
      fillingLine_apply, hmc]
    rw [show (!₂[(0 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) = 0 by ext k; fin_cases k <;> rfl]
  have hv0 : -(side b / (4 * s)) * v = side b * r := by
    rw [hv]
    field_simp
  -- the direction of the line
  have hline : (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Λ (t, m.pt)) v 1 :
      EuclideanSpace ℝ (Fin (2 + 1))) = M (0, 0, -(side b / (4 * s))) := by
    have hγ : HasDerivAt (fun t : ℝ => ((0 : ℝ), (0 : ℝ), -(side b / (4 * s)) * t))
        ((0 : ℝ), (0 : ℝ), -(side b / (4 * s))) v :=
      (hasDerivAt_const v (0 : ℝ)).prodMk ((hasDerivAt_const v (0 : ℝ)).prodMk
        (((hasDerivAt_id v).const_mul (-(side b / (4 * s)))).congr_deriv (mul_one _)))
    have e : (fun t => Λ (t, m.pt)) =ᶠ[𝓝 v]
        G ∘ fun t : ℝ => ((0 : ℝ), (0 : ℝ), -(side b / (4 * s)) * t) := by
      filter_upwards [eventually_lt_nhds hvI.2] with t ht
      exact hmid t ht
    rw [e.mfderiv_eq]
    refine (mfderiv_comp_apply v (by rwa [hv0]) hγ.differentiableAt.mdifferentiableAt _).trans ?_
    rw [hv0, mfderiv_eq_fderiv, hγ.hasFDerivAt.fderiv]
    refine congrArg M ?_
    show (1 : ℝ) • ((0 : ℝ), (0 : ℝ), -(side b / (4 * s))) = _
    rw [one_smul]
  have hsurf : (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Λ (v, y)) m.pt m.vec :
      EuclideanSpace ℝ (Fin (2 + 1))) = k • M (0, 1, 0) := by
    have hcap := ArcPairs.isLocalDiffeomorphAt_capCoord (P := P) (i := σ i) (b := !b)
      (Metric.mem_ball_self one_pos : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.ball 0 1)
    set κ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ × ℝ := (EuclideanSpace.proj (𝕜 := ℝ) 0).prod
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).prod 0) with hκ
    have hγ : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) => (w 0, w 1, side b * r)) κ 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt.prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) 1).hasFDerivAt.prodMk (hasFDerivAt_const _ _))
    have e : (fun y => Λ (v, y)) ∘ P.capCoord (σ i) (!b) =
        G ∘ fun w : EuclideanSpace ℝ (Fin 2) => (w 0, w 1, side b * r) := by
      funext w
      have e1 : -(4 * s * (side b * r)) = side b * v := by
        rw [hv]
        ring
      obtain ⟨h1, h2⟩ := hsign v hvI.2
      simp only [hG, lensCoord_apply, ArcPairs.signedCollar, e1, h1, h2, hΛ, Function.comp_apply,
        fillingLine_apply]
      rw [show (!₂[w 0, w 1] : EuclideanSpace ℝ (Fin 2)) = w by ext k; fin_cases k <;> rfl]
    have hsl : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Λ (v, y)) m.pt :=
      hΛd.comp m.pt (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    have e2 := mfderiv_comp_apply (0 : EuclideanSpace ℝ (Fin 2)) (g := fun y => Λ (v, y))
      (f := P.capCoord (σ i) (!b)) (hmc ▸ hsl) (hcap.mdifferentiableAt (by simp))
      (EuclideanSpace.single 1 1)
    have e4 : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ (2 + 1))
        ((fun y => Λ (v, y)) ∘ P.capCoord (σ i) (!b)) 0 (EuclideanSpace.single 1 1) :
          EuclideanSpace ℝ (Fin (2 + 1))) = M (0, 1, 0) := by
      rw [e]
      refine (mfderiv_comp_apply (0 : EuclideanSpace ℝ (Fin 2)) (g := G)
        (f := fun w : EuclideanSpace ℝ (Fin 2) => (w 0, w 1, side b * r)) hGd
        hγ.differentiableAt.mdifferentiableAt _).trans ?_
      rw [mfderiv_eq_fderiv, hγ.fderiv]
      refine congrArg M (show (((EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2)) 0, (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :
          EuclideanSpace ℝ (Fin 2)) 1, (0 : ℝ)) : ℝ × ℝ × ℝ) = (0, 1, 0) by simp)
    have e3 : ∀ {y y' : S.surface.carrier}, y = y' → (mfderiv (𝓡 2) (𝓡∂ (2 + 1))
        (fun y => Λ (v, y)) y : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => Λ (v, y)) y' := by
      rintro y _ rfl
      rfl
    refine (congrArg _ hvec).trans ((map_smul _ k _).trans (congrArg (k • ·) ?_))
    exact (DFunLike.congr_fun (e3 (y := m.pt) (y' := P.capCoord (σ i) (!b) 0) hmc) _).trans
      (e2.symm.trans e4)
  have hpt : lensMap T P σ A B Q Ψ d (4 * s) (Sum.inr b₀) = Λ (v, m.pt) := by
    rw [hmid v hvI.2, hv0]
    refine ((lensMap_inr_eventuallyEq h b₀).eq_of_nhds).trans ?_
    rw [hb₀]
  have hcomp : ∀ w : TangentSpace (𝓡∂ (2 + 1)) b₀,
      (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) (lensMap T P σ A B Q Ψ d (4 * s) ∘ Sum.inr) b₀ w :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      M (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => (Ψ x).2) b₀ w) := fun w => by
    have e := lensMap_inr_eventuallyEq h b₀
    rw [hb₀] at e
    rw [e.mfderiv_eq]
    refine (mfderiv_comp_apply b₀ (g := G) (f := fun x => (Ψ x).2) (by rwa [hb₀])
      (h.balls.contMDiff.mdifferentiable (by simp) b₀) w).trans ?_
    rw [hb₀]
    rfl
  have hsurj := (h.balls.preserves b₀).bijective_mfderiv.2
  have hout : outward m.positive = -1 := by simp [hpos, outward]
  have hcol' : m.colour = if b then U' i else U i := by
    rw [hcol]
    cases b <;> rfl
  have hdir' : ∀ Dv : EuclideanSpace ℝ (Fin (2 + 1)), Dv = M (0, 0, -(side b / (4 * s))) →
      ∀ a : ℝ, (4 * s * a * outward m.positive) • Dv = M (0, 0, a * side b) := by
    rintro _ rfl a
    rw [← map_smul, hout]
    refine congrArg M (Prod.ext (by simp) (Prod.ext (by simp) ?_))
    show 4 * s * a * -1 * -(side b / (4 * s)) = a * side b
    field_simp
  have hfr' : ∀ Dv Sv : EuclideanSpace ℝ (Fin (2 + 1)), Dv = M (0, 0, -(side b / (4 * s))) →
      Sv = k • M (0, 1, 0) → ∀ c c' : ℝ,
        (c / k) • Sv + (-(4 * s * side b * c')) • Dv = M (0, c, c') := by
    rintro _ _ rfl rfl c c'
    rw [smul_smul, div_mul_cancel₀ _ hk.ne', ← map_smul, ← map_smul, ← map_add]
    refine congrArg M (Prod.ext (by simp) (Prod.ext (by simp) ?_))
    show c * 0 + -(4 * s * side b * c') * -(side b / (4 * s)) = c'
    field_simp
    linear_combination c' * hsb
  have hdir := hdir' _ hline
  have hfr := hfr' _ _ hline hsurf
  ext z
  constructor
  · rintro ⟨⟨b₁, x, y, V⟩, ⟨a, ha, c, hc, c', e1, e2, e3, e4⟩, rfl⟩
    obtain rfl : b₁ = b₀ := h.balls.injective (e1.trans hb₀.symm)
    obtain rfl : V = m.colour := e2.trans hcol'.symm
    refine ⟨4 * s * a, mul_pos hs ha, c / k, div_pos hc hk, -(4 * s * side b * c'),
      figurePoint_ext hpt ?_ ?_ _⟩
    · exact ((hcomp x).trans (congrArg M e3)).trans (hdir a).symm
    · exact ((hcomp y).trans (congrArg M e4)).trans (hfr c c').symm
  · rintro ⟨α, hα, β, hβ, c, rfl⟩
    obtain ⟨x, hx⟩ := hsurj (0, 0, α / (4 * s) * side b)
    obtain ⟨y, hy⟩ := hsurj (0, β * k, -(c * side b / (4 * s)))
    refine ⟨⟨b₀, x, y, m.colour⟩, ⟨α / (4 * s), div_pos hα hs, β * k, mul_pos hβ hk, _, hb₀, hcol',
      hx, hy⟩, figurePoint_ext hpt ?_ ?_ _⟩
    · refine ((hcomp x).trans (congrArg M hx)).trans ((hdir _).symm.trans ?_)
      rw [mul_div_cancel₀ _ hs.ne']
      rfl
    · refine ((hcomp y).trans (congrArg M hy)).trans ((hfr _ _).symm.trans ?_)
      rw [mul_div_cancel_right₀ _ hk.ne']
      congr 2
      field_simp
      linear_combination c * hsb

/-- **The arcs of the balls** fill the ribbons over the centres between the coupons and the
filling. -/
theorem figure_fst_lensMap_inr :
    (B.graph.figure.map (lensMap T P σ A B Q Ψ d (4 * s) ∘ Sum.inr)).1 =
      (BordismFigure.map Q ({z ∈ A.graph.figure.1 | z.1 ∈ A.toBordismB.outCollar ''
        {p | halfLineCoord p.1 ∈ Ico s (4 * s) ∧ p.2 ∈ P.centres}}, ∅)).1 := by
  have hs := h.depth_pos
  have hρ := four_mul_lt h
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    rw [h.balls.figure_fst] at hz
    obtain ⟨i, b, r, hr, hz⟩ := hz
    obtain ⟨m, hm, hmp, -⟩ := exists_pole_mark h i (!b)
    have hv : -(4 * s * r) ∈ Ioo (-ρ) 0 := by constructor <;> nlinarith [hr.1, hr.2]
    have h1 := (image_arcFigure h hm hmp hr).le ⟨z, hz, rfl⟩
    rw [← image_absorption_coreFigure h hm hv] at h1
    obtain ⟨w, hw, e⟩ := h1
    refine ⟨w, ⟨coreFigure_subset h hm hv hw, ?_⟩, e⟩
    rw [fst_of_mem_coreFigure hw, fillingLine_apply, neg_neg]
    refine mem_image_of_mem _ ⟨?_, (mem_centres_iff h).2 ⟨i, !b, hmp⟩⟩
    rw [halfLineCoord_mk_of_nonneg (by linarith [hv.2])]
    constructor <;> nlinarith [hr.1, hr.2]
  · rintro _ ⟨w, ⟨hw, p, ⟨hp, hy⟩, e⟩, rfl⟩
    obtain ⟨m, hm, v, hv, hwv⟩ := exists_mem_coreFigure h hw ⟨p, hp.2.trans hρ, e⟩
    rw [fst_of_mem_coreFigure hwv, fillingLine_apply] at e
    obtain rfl := A.toBordismB.injective_outCollar e
    obtain ⟨i, b, hmp⟩ := (mem_centres_iff h).1 hy
    rw [halfLineCoord_mk_of_nonneg (by linarith [hv.2])] at hp
    have h1 := (image_absorption_coreFigure h hm hv).le ⟨w, hwv, rfl⟩
    have h2 := image_arcFigure h hm (i := i) (b := !b) (r := -v / (4 * s))
      (by rw [Bool.not_not]; exact hmp)
      ⟨(div_le_div_iff₀ (by norm_num) (by linarith)).2 (by linarith [hp.1]),
        (div_lt_one (by linarith)).2 hp.2⟩
    rw [mul_div_cancel₀ _ (by linarith : 4 * s ≠ 0), neg_neg] at h2
    rw [← h2] at h1
    obtain ⟨z, hz, e⟩ := h1
    refine ⟨z, ?_, e⟩
    rw [h.balls.figure_fst]
    exact ⟨i, !b, _, ⟨(div_le_div_iff₀ (by norm_num) (by linarith)).2 (by linarith [hp.1]),
        (div_lt_one (by linarith)).2 hp.2⟩, hz⟩

/-- The coupons of the filling are not moved. -/
theorem figure_snd_lensMap_inl :
    (A.graph.figure.map (lensMap T P σ A B Q Ψ d (4 * s) ∘ Sum.inl)).2 =
      (A.graph.figure.map Q).2 :=
  image_congr fun w hw => Prod.ext (funext fun q => (lensMap_eventuallyEq h fun hq =>
    (h.straight.2.2 w hw).le_bot ⟨mem_range_self q, hq⟩).eq_of_nhds) rfl

/-- A coupon of a ball in the other gluing. -/
theorem lensMap_inr_of_apply_eq {i : ι} {b : B.toBordismB.carrier} {q : unitSquare}
    (hb : Ψ b = (i, (δ * ((q : ℝ × ℝ).1 - 1 / 2), (0 : ℝ), (1 / 4) * (1 - 2 * (q : ℝ × ℝ).2)))) :
    lensMap T P σ A B Q Ψ d (4 * s) (Sum.inr b) = P.absorbedSquare A Q s δ (σ i) q := by
  refine ((lensMap_inr_eventuallyEq h b).eq_of_nhds).trans ?_
  rw [hb, lensCoord_apply]
  refine congrArg (fun z => Q (P.signedCollar A (σ i) z)) (Prod.ext ?_ ?_)
  · show -(4 * s * ((1 / 4) * (1 - 2 * (q : ℝ × ℝ).2))) = s * (2 * (q : ℝ × ℝ).2 - 1)
    ring
  · ext k
    fin_cases k
    · exact (meridianPt_apply _).1.symm
    · exact (meridianPt_apply _).2.symm

/-- **The coupons of the balls** are those of the gluing cobordism. -/
theorem figure_snd_lensMap_inr :
    (B.graph.figure.map (lensMap T P σ A B Q Ψ d (4 * s) ∘ Sum.inr)).2 =
      {w | ∃ i, w.2 = Arrow.mk (P.coupon i) ∧ IsSameCoupon (P.absorbedSquare A Q s δ i) w.1} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    rw [h.balls.figure_snd] at hw
    obtain ⟨i, hi, φ, hφ, hφ'⟩ := hw
    exact ⟨σ i, hi.trans (h.coupons i).symm, φ, fun q => lensMap_inr_of_apply_eq h (hφ q), hφ'⟩
  · rintro ⟨w, V⟩ ⟨n, hn, φ, hφ, hφ'⟩
    obtain ⟨i, rfl⟩ := σ.surjective n
    have hball : ∀ q : unitSquare, ∃ b, Ψ b =
        (i, (δ * ((q : ℝ × ℝ).1 - 1 / 2), (0 : ℝ), (1 / 4) * (1 - 2 * (q : ℝ × ℝ).2))) := by
      intro q
      refine h.balls.range_eq.ge ⟨mem_univ _, ?_⟩
      obtain ⟨⟨q₁, q₂⟩, ⟨h1, h2⟩, h3, h4⟩ := q
      show (δ * (q₁ - 1 / 2)) ^ 2 + 0 ^ 2 + ((1 / 4) * (1 - 2 * q₂)) ^ 2 ≤ 1
      have e1 : (δ * (q₁ - 1 / 2)) ^ 2 ≤ (1 / 2) ^ 2 := by
        refine sq_le_sq' ?_ ?_ <;> nlinarith [h.balls.width.1, h.balls.width.2]
      have e2 : ((1 / 4) * (1 - 2 * q₂)) ^ 2 ≤ (1 / 4) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      linarith
    choose b hb using hball
    refine ⟨(fun q => b (φ q), V), ?_, Prod.ext (funext fun q =>
      (lensMap_inr_of_apply_eq h (hb (φ q))).trans (hφ q).symm) rfl⟩
    rw [h.balls.figure_snd]
    exact ⟨i, hn.trans (h.coupons i), φ, fun q => hb (φ q), hφ'⟩

end FurtherNotions.FRSGluing

end
