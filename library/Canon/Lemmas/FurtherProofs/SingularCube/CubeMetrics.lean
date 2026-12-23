/-
Metrics of the links of a cube and of the surface of their changes.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.PrescribedMetric
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Ground
import Canon.Lemmas.FurtherProofs.SingularCube.CubeSurface

/-!
# Metrics of a cube of links

The links of a cube and the surface of all their changes have metrics with the cone angle `π`.
Where and when the balls show the pictures of a link, the metric of the surface is the cylinder over
that of the link.

## Main results

* `FurtherProofs.SingularCube.exists_totalFrame`: the metric of the surface.
* `FurtherProofs.SingularCube.exists_metricFrame`: both.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function Metric

noncomputable section

/-- A submanifold of codimension two with one equation. -/
def Manifold.IsEquation.coneStructure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M]
    [ChartedSpace K M] {S : Set M} {f : M → ℂ} (h : IsEquation J S f) :
    FurtherProofs.Orbifold.ConeStructure J M where
  zeros := S
  Index := Unit
  source _ := univ
  equation _ := f
  isEquationSystem :=
    { isOpen := fun _ => isOpen_univ
      contMDiffOn := fun _ => h.contMDiff.contMDiffOn
      eq_zero_iff := fun _ => h.eq_zero_iff _
      surjective := fun _ => h.surjective _
      isConformalAt := fun _ _ => .refl _ _ }
  exists_mem_source _ := ⟨(), trivial⟩

namespace FurtherProofs.SingularCube

open Orbifold

section

variable {N m : ℕ} {i : Fin N} {s : ℝ} {a b : Fin (m + 1)}

/-- Disjoint neighbourhoods of the times at which a ball shows a picture. -/
private def openTimes (i : Fin N) (a : Fin (m + 1)) : Set ℝ :=
  {s | ∀ j : Fin m, (a ≤ j.castSucc → eventTime i j + 1 / 2 < s) ∧
    (j.succ ≤ a → s < eventTime i j + 1 / 2)}

private theorem closure_restTimes_subset : closure (restTimes i a) ⊆ openTimes i a := by
  intro s hs j
  have h := le_of_mem_closure_restTimes hs j
  exact ⟨fun hj => by linarith [h.1 hj], fun hj => by linarith [h.2 hj]⟩

private theorem isOpen_openTimes : IsOpen (openTimes i a) := by
  have h1 : openTimes i a = ⋂ j : Fin m, {s | (a ≤ j.castSucc → eventTime i j + 1 / 2 < s) ∧
      (j.succ ≤ a → s < eventTime i j + 1 / 2)} := Set.ofPred_forall _
  rw [h1]
  refine isOpen_iInter_of_finite fun j => ?_
  by_cases h2 : a ≤ j.castSucc <;> by_cases h3 : j.succ ≤ a <;> simp only [h2, h3, true_implies,
    false_implies, true_and, and_true, ofPred_true, isOpen_univ]
  exacts [isOpen_Ioo, isOpen_Ioi, isOpen_Iio]

private theorem eq_of_mem_openTimes (ha : s ∈ openTimes i a) (hb : s ∈ openTimes i b) : a = b := by
  have key {a b : Fin (m + 1)} (ha : s ∈ openTimes i a) (hb : s ∈ openTimes i b) : b ≤ a := by
    by_contra! h
    have h1 := Fin.lt_def.1 h
    let j : Fin m := ⟨a, by omega⟩
    linarith [(ha j).1 le_rfl, (hb j).2 (Fin.le_def.2 h1)]
  exact le_antisymm (key hb ha) (key ha hb)

end

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {N : ℕ}
  {T : SaddleEquations} {L : (Fin N → Fin 3) → Set Y} {φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y}
  {m : ℕ}

/-- The link `v` of the cube as a submanifold with an equation. -/
abbrev CubeEquations.cone (Z : CubeEquations T L φ) (v : Fin N → Fin 3) : ConeStructure (𝓡 3) Y :=
  (Z.isEquation v).coneStructure

/-- Links which show the same picture in a ball have the same equation there. -/
theorem CubeEquations.isConformalAt_of_eq (Z : CubeEquations T L φ) (h : IsSaddleCube L φ)
    {v w : Fin N → Fin 3} {i : Fin N} (hi : v i = w i) {y : Y} (hy : y ∈ φ i '' ball 0 (3 / 2)) :
    IsConformalAt (𝓡 3) (Z.equation v) (Z.equation w) y := by
  obtain ⟨q, hq, rfl⟩ := hy
  have hq : ‖q‖ ≤ 3 / 2 := (mem_ball_zero_iff.1 hq).le
  have h1 := Z.isConformalAt_ball v i hq
  rw [hi] at h1
  exact (h1.trans (Z.isConformalAt_ball w i hq).symm).of_comp (h.isLocalDiffeomorph i q)

/-- Near the places and times at which the balls show the pictures `v`, the surface is the cylinder
over the link. -/
theorem CubeEquations.mem_stillSet [T2Space Y] (Z : CubeEquations T L φ) (h : IsSaddleCube L φ)
    {v : Fin N → Fin (m + 1)} {p : ℝ × Y}
    (hp : ∀ i, p.2 ∈ φ i '' ball 0 1 → p.1 ∈ closure (restTimes i (v i))) :
    p ∈ (Z.cone (pictures v)).stillSet (Z.surface h m) := by
  obtain ⟨w, hw⟩ | ⟨x, hx⟩ := exists_mem_stillRegion_or_changeBox m φ p
  · refine ⟨(), .inl w, trivial, hw, ?_⟩
    suffices h1 : IsConformalAt (𝓡 3) (Z.equation (pictures w)) (Z.equation (pictures v)) p.2 from
      h1.comp contMDiff_snd
    by_cases hb : p.2 ∈ ⋃ i, φ i '' ball 0 1
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hb
      refine Z.isConformalAt_of_eq h ?_ (image_mono (ball_subset_ball (by norm_num)) hi)
      rw [pictures, pictures, eq_of_mem_openTimes (closure_restTimes_subset (subset_closure
        (hw i (image_mono ball_subset_closedBall hi)))) (closure_restTimes_subset (hp i hi))]
    · exact Z.isConformalAt _ _ hb
  · exact ⟨(), .inr x, trivial, hx, (h.isConformalAt_changeEquation Z (hp x.1) hx).symm⟩

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

/-- A metric for one link, which is given near the core. -/
theorem exists_baseFrame (G : Ground Y) (Z : CubeEquations T L φ) (v : Fin N → Fin 3)
    (hZ : ∀ k, ∀ y ∈ G.link.source k ∩ closure G.region,
      IsConformalAt (𝓡 3) (Z.equation v) (G.link.equation k) y) :
    ∃ S : MetricFrame (𝓡 3) (ConeManifold (Z.cone v)) 3, S.IsPositiveOver G.base ∧
      ∀ x, G.point x ∈ closure G.region → G.frame.AgreesAt S G.point x := by
  obtain ⟨S, hS⟩ := ConeManifold.exists_isPositiveOver (D := Z.cone v) G.base
  have h1 : closure G.region ⊆ G.link.agreeSet (Z.cone v) := fun y hy => by
    obtain ⟨k, hk⟩ := G.link.exists_mem_source y
    exact ⟨k, (), hk, trivial, hZ k y ⟨hk, hy⟩⟩
  obtain ⟨S₀, h2, -, h3⟩ := hS.exists_agreesAt (κ := Unit) (T' := fun _ => G.frame)
    (q := fun _ => G.point) (fun _ _ => G.det_pos) (fun _ => G.link.isOpen_agreeSet (Z.cone v))
    Subsingleton.pairwise (fun _ x hx => (G.isLocalDiffeomorphAt x).comp
      (Z := ConeManifold (Z.cone v)) (ConeManifold.isLocalDiffeomorphAt_change hx))
    (fun _ => isClosed_closure) (fun _ => h1) isOpen_empty fun _ _ _ h => h.elim
  exact ⟨S₀, h2, h3 ()⟩

/-- A metric for a link of the cube, which is that of another link off the balls. -/
theorem exists_frame_of_notMem (h : IsSaddleCube L φ) (Z : CubeEquations T L φ)
    {B : InstantonKnot.MetricFrame (𝓡 3) Y 3} {v₀ : Fin N → Fin 3}
    {S₀ : MetricFrame (𝓡 3) (ConeManifold (Z.cone v₀)) 3} (hS₀ : S₀.IsPositiveOver B)
    (v : Fin N → Fin 3) : ∃ S : MetricFrame (𝓡 3) (ConeManifold (Z.cone v)) 3,
      S.IsPositiveOver B ∧
        ∀ y ∉ ⋃ i, φ i '' ball 0 1, S₀.AgreesAt S (ConeManifold.change _ _) y := by
  have hU : IsOpen (⋃ i, φ i '' ball 0 1) :=
    isOpen_iUnion fun i => (h.isLocalDiffeomorph i).isOpenMap _ isOpen_ball
  obtain ⟨S, hS⟩ := ConeManifold.exists_isPositiveOver (D := Z.cone v) B
  obtain ⟨S₁, h2, -, h3⟩ := hS.exists_agreesAt (κ := Unit) (T' := fun _ => S₀)
    (q := fun _ => ConeManifold.change _ (Z.cone v)) (fun _ => hS₀)
    (fun _ => (Z.cone v₀).isOpen_agreeSet (Z.cone v)) Subsingleton.pairwise
    (fun _ x hx => ConeManifold.isLocalDiffeomorphAt_change hx) (fun _ => hU.isClosed_compl)
    (fun _ y hy => ⟨(), (), trivial, trivial, Z.isConformalAt v v₀ hy⟩) isOpen_empty
    fun _ _ _ h => h.elim
  exact ⟨S₁, h2, h3 ()⟩

/-- Metrics for all links, which depend on the pictures only in the balls, from metrics which agree
off the balls. -/
theorem exists_pictureFrames (G : Ground Y) (h : IsSaddleCube L φ) (Z : CubeEquations T L φ)
    (hG : ∀ i, Disjoint (closure G.region) (φ i '' closedBall 0 2)) {v₀ : Fin N → Fin 3}
    {S₀ : MetricFrame (𝓡 3) (ConeManifold (Z.cone v₀)) 3}
    (hGS₀ : ∀ x, G.point x ∈ G.region → G.frame.AgreesAt S₀ G.point x)
    {S₁ : ∀ v, MetricFrame (𝓡 3) (ConeManifold (Z.cone v)) 3}
    (hS₁ : ∀ v, (S₁ v).IsPositiveOver G.base)
    (hS₀₁ : ∀ v, ∀ y ∉ ⋃ i, φ i '' ball 0 1, S₀.AgreesAt (S₁ v) (ConeManifold.change _ _) y) :
    ∃ S : ∀ v, MetricFrame (𝓡 3) (ConeManifold (Z.cone v)) 3,
      (∀ v, (S v).IsPositiveOver G.base ∧
        (∀ x, G.point x ∈ G.region → G.frame.AgreesAt (S v) G.point x) ∧
        ∀ w y, (∀ i, y ∈ φ i '' closedBall 0 1 → v i = w i) →
          (S v).AgreesAt (S w) (ConeManifold.change _ _) y) ∧
      ∀ v, (∀ y ∉ ⋃ i, φ i '' ball 0 1, S₀.AgreesAt (S v) (ConeManifold.change _ _) y) ∧
        ∀ i, ∀ y ∈ φ i '' closedBall 0 1,
          (S₁ (update v₀ i (v i))).AgreesAt (S v) (ConeManifold.change _ _) y := by
  have hO : IsOpen {y : Y | ∀ w, S₀.AgreesAt (S₁ w) (ConeManifold.change _ _) y} :=
    isOpen_iff_mem_nhds.2 fun y hy => Filter.eventually_all.2 fun w => (hy w).eventually
  -- in a ball the metric depends only on its picture
  have hb (v w : Fin N → Fin 3) (i : Fin N) (hi : v i = w i) {y : Y}
      (hy : y ∈ φ i '' ball 0 (3 / 2)) : y ∈ (Z.cone v).agreeSet (Z.cone w) :=
    ⟨(), (), trivial, trivial, (Z.isConformalAt_of_eq h hi hy).symm⟩
  have hS (v : Fin N → Fin 3) : ∃ S : MetricFrame (𝓡 3) (ConeManifold (Z.cone v)) 3,
      S.IsPositiveOver G.base ∧
        (∀ y, (∀ w, S₀.AgreesAt (S₁ w) (ConeManifold.change _ _) y) → (S₁ v).AgreesAt S id y) ∧
          ∀ i, ∀ y ∈ φ i '' closedBall 0 1,
            (S₁ (update v₀ i (v i))).AgreesAt S (ConeManifold.change _ _) y := by
    have h1 (i : Fin N) : update v₀ i (v i) i = v i := update_self i (v i) v₀
    obtain ⟨S, h2, h3, h4⟩ := (hS₁ v).exists_agreesAt (κ := Fin N)
      (T' := fun i => S₁ (update v₀ i (v i)))
      (q := fun i => ConeManifold.change _ (Z.cone v))
      (fun i => hS₁ _) (A := fun i => φ i '' ball 0 (3 / 2))
      (fun i => (h.isLocalDiffeomorph i).isOpenMap _ isOpen_ball)
      (fun i j hij => (h.disjoint hij).mono (image_mono (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by norm_num)))) (image_mono (ball_subset_closedBall.trans
          (closedBall_subset_closedBall (by norm_num)))))
      (fun i y hy => ConeManifold.isLocalDiffeomorphAt_change (hb _ v i (h1 i) hy))
      (C := fun i => φ i '' closedBall 0 1) (fun i => ((isCompact_closedBall _ _).image
        (h.isLocalDiffeomorph i).contMDiff.continuous).isClosed)
      (fun i => image_mono (closedBall_subset_ball (by norm_num))) hO
      fun i y _ hy => (hy _).change_symm.change_trans (hy v)
    exact ⟨S, h2, h3, h4⟩
  choose S hS h1 h2 using hS
  have h3 (v) {y : Y} (hy : y ∉ ⋃ i, φ i '' ball 0 1) :
      S₀.AgreesAt (S v) (ConeManifold.change _ _) y :=
    (hS₀₁ v y hy).change_trans (h1 v y fun w => hS₀₁ w y hy)
  refine ⟨S, fun v => ⟨hS v, fun x hx => ?_, fun w y hy => ?_⟩, fun v => ⟨fun y => h3 v, h2 v⟩⟩
  · refine (h3 v fun hy => ?_).comp (hGS₀ x hx)
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact disjoint_left.1 (hG i) (subset_closure hx) (image_mono (ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by norm_num))) hi)
  · by_cases hi : ∃ i, y ∈ φ i '' closedBall 0 1
    · obtain ⟨i, hi⟩ := hi
      have h4 := h2 v i y hi
      rw [hy i hi] at h4
      exact h4.change_symm.change_trans (h2 w i y hi)
    · have h4 : y ∉ ⋃ i, φ i '' ball 0 1 := fun h5 =>
        let ⟨i, h6⟩ := mem_iUnion.1 h5
        hi ⟨i, image_mono ball_subset_closedBall h6⟩
      exact (h3 v h4).change_symm.change_trans (h3 w h4)

/-- **A metric of the surface of all changes**: where and when the balls show the pictures of a link
it is the cylinder over the metric of the link. -/
theorem exists_totalFrame (h : IsSaddleCube L φ) (Z : CubeEquations T L φ) (m : ℕ)
    {S₀ : InstantonKnot.MetricFrame (𝓡 3) Y 3}
    {S : ∀ v, MetricFrame (𝓡 3) (ConeManifold (Z.cone v)) 3} (hS : ∀ v, (S v).IsPositiveOver S₀)
    (hc : ∀ v w y, (∀ i, y ∈ φ i '' closedBall 0 1 → v i = w i) →
      (S v).AgreesAt (S w) (ConeManifold.change _ _) y) :
    ∃ R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold (Z.surface h m)) 4,
      R.IsPositiveOver S₀.cylinder ∧ ∀ v : Fin N → Fin (m + 1), ∀ p ∈ stillRegion φ v,
        (S (pictures v)).cylinder.AgreesAt R (ConeManifold.cylinderChange _ _) p := by
  classical
  -- a metric which is right off the balls
  let v₁ : Fin N → Fin (m + 1) := fun _ => 0
  let v₀ := pictures v₁
  have hU : IsOpen (⋃ i, φ i '' ball 0 1) :=
    isOpen_iUnion fun i => (h.isLocalDiffeomorph i).isOpenMap _ isOpen_ball
  obtain ⟨R₁, hR₁, h1⟩ : ∃ R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
      (ConeManifold (Z.surface h m)) 4, R.IsPositiveOver S₀.cylinder ∧
        ∀ p : ℝ × Y, p.2 ∉ ⋃ i, φ i '' ball 0 1 →
          (S v₀).cylinder.AgreesAt R (ConeManifold.cylinderChange _ _) p := by
    obtain ⟨R, hR⟩ := ConeManifold.exists_isPositiveOver (D := Z.surface h m) S₀.cylinder
    obtain ⟨R₁, h2, -, h3⟩ := hR.exists_agreesAt (κ := Unit) (T' := fun _ => (S v₀).cylinder)
      (q := fun _ => ConeManifold.cylinderChange _ (Z.surface h m))
      (fun _ _ => (hS v₀).det_cylinder_pos)
      (fun _ => (Z.cone v₀).isOpen_stillSet (Z.surface h m)) Subsingleton.pairwise
      (fun _ p hp => ConeManifold.isLocalDiffeomorphAt_cylinderChange hp)
      (C := fun _ => Prod.snd ⁻¹' (⋃ i, φ i '' ball 0 1)ᶜ)
      (fun _ => hU.isClosed_compl.preimage continuous_snd)
      (fun _ p hp => Z.mem_stillSet h fun i hi => (hp (mem_iUnion.2 ⟨i, hi⟩)).elim)
      isOpen_empty fun _ _ _ h => h.elim
    exact ⟨R₁, h2, h3 ()⟩
  have hO : IsOpen {p : ℝ × Y |
      (S v₀).cylinder.AgreesAt R₁ (ConeManifold.cylinderChange _ _) p ∧
        ∀ w, (S v₀).AgreesAt (S w) (ConeManifold.change _ _) p.2} :=
    isOpen_iff_mem_nhds.2 fun p hp => hp.1.eventually.and <| Filter.eventually_all.2 fun w =>
      (continuous_snd.tendsto p).eventually (hp.2 w).eventually
  have hd {i j : Fin N} {y : Y} (hi : y ∈ φ i '' closedBall 0 2) (hj : y ∈ φ j '' closedBall 0 2) :
      i = j := by_contra fun hij => disjoint_left.1 (h.disjoint hij) hi hj
  have hb {r : ℝ} (hr : r ≤ 2) (i : Fin N) : φ i '' closedBall 0 r ⊆ φ i '' closedBall 0 2 :=
    image_mono (closedBall_subset_closedBall hr)
  have hb' {r : ℝ} (hr : r ≤ 2) (i : Fin N) : φ i '' ball 0 r ⊆ φ i '' closedBall 0 2 :=
    (image_mono ball_subset_closedBall).trans (hb hr i)
  -- the pictures in the balls
  let u (x : Fin N × Fin (m + 1)) : Fin N → Fin (m + 1) := update v₁ x.1 x.2
  have hu (x) : u x x.1 = x.2 := update_self x.1 x.2 v₁
  let w (x : Fin N × Fin (m + 1)) := pictures (u x)
  obtain ⟨R, hR, h2, h3⟩ := hR₁.exists_agreesAt (κ := Fin N × Fin (m + 1))
    (T' := fun x => (S (w x)).cylinder)
    (q := fun x => ConeManifold.cylinderChange _ (Z.surface h m))
    (fun x _ => (hS (w x)).det_cylinder_pos)
    (A := fun x => openTimes x.1 x.2 ×ˢ (φ x.1 '' ball 0 (3 / 2)) ∩
      (Z.cone (w x)).stillSet (Z.surface h m))
    (fun x => (isOpen_openTimes.prod (h.isOpen_image_ball x.1)).inter
      ((Z.cone (w x)).isOpen_stillSet (Z.surface h m)))
    (fun ⟨i, a⟩ ⟨j, b⟩ hxy => disjoint_left.2 fun p hp hp' => hxy <| by
      obtain rfl : i = j := hd (hb' (by norm_num) i hp.1.2) (hb' (by norm_num) j hp'.1.2)
      exact congrArg (Prod.mk i) (eq_of_mem_openTimes hp.1.1 hp'.1.1))
    (fun x p hp => ConeManifold.isLocalDiffeomorphAt_cylinderChange hp.2)
    (C := fun x => closure (restTimes x.1 x.2) ×ˢ (φ x.1 '' closedBall 0 1))
    (fun x => isClosed_closure.prod ((isCompact_closedBall _ _).image
      (h.isLocalDiffeomorph x.1).contMDiff.continuous).isClosed)
    (fun x p hp => ⟨⟨closure_restTimes_subset hp.1,
      image_mono (closedBall_subset_ball (by norm_num)) hp.2⟩, Z.mem_stillSet h fun i hi => by
        rw [hd (hb' (by norm_num) i hi) (hb (by norm_num) x.1 hp.2), hu]
        exact hp.1⟩) hO
    fun x p _ hp => (hp.2 (w x)).change_symm.change_cylinder_trans hp.1
  refine ⟨R, hR, fun v p hp => ?_⟩
  by_cases hi : ∃ i, p.2 ∈ φ i '' closedBall 0 1
  · obtain ⟨i, hi⟩ := hi
    refine (hc (pictures v) (w (i, v i)) p.2 fun j hj => ?_).change_cylinder_trans
      (h3 (i, v i) p ⟨subset_closure (hp i hi), hi⟩)
    rw [hd (hb (by norm_num) j hj) (hb (by norm_num) i hi)]
    exact congrArg (fun a : Fin (m + 1) => ((a : ℕ) : ZMod 3)) (hu (i, v i)).symm
  · have h4 (v w : Fin N → Fin 3) : (S v).AgreesAt (S w) (ConeManifold.change _ _) p.2 :=
      hc v w p.2 fun i h5 => (hi ⟨i, h5⟩).elim
    have h5 := h1 p fun h6 =>
      let ⟨i, h7⟩ := mem_iUnion.1 h6
      hi ⟨i, image_mono ball_subset_closedBall h7⟩
    exact (h4 (pictures v) v₀).change_cylinder_trans (MetricFrame.AgreesAt.comp
      (T'' := (S v₀).cylinder) (a := ConeManifold.cylinderChange _ _) (h2 p ⟨h5, h4 v₀⟩) h5)

/-- **Metrics of all links of a cube and of the surface of their changes.**  Where and when the
balls show the pictures of a link, nothing depends on the time. -/
theorem exists_metricFrame (G : Ground Y) (h : IsSaddleCube L φ) (Z : CubeEquations T L φ) (m : ℕ)
    (hG : ∀ i, Disjoint (closure G.region) (φ i '' closedBall 0 2))
    (hZ : ∀ v k, ∀ y ∈ G.link.source k ∩ closure G.region,
      IsConformalAt (𝓡 3) (Z.equation v) (G.link.equation k) y) :
    ∃ (S : ∀ v, MetricFrame (𝓡 3) (ConeManifold (Z.cone v)) 3)
      (R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold (Z.surface h m)) 4),
      R.IsPositiveOver G.base.cylinder ∧ G.frame.cylinder.IsIdentification R (G.still _) ∧
        (∀ v, (S v).IsPositiveOver G.base ∧ G.frame.IsIdentification (S v) (G.part _)) ∧
          ∀ v : Fin N → Fin (m + 1), ∀ p ∈ stillRegion φ v,
            (S (pictures v)).cylinder.AgreesAt R (ConeManifold.cylinderChange _ _) p := by
  obtain ⟨S₀, hS₀, hGS₀⟩ := exists_baseFrame G Z (fun _ => 0) (hZ _)
  choose S₁ hS₁ hS₀₁ using exists_frame_of_notMem h Z hS₀
  obtain ⟨S, hS, -⟩ := exists_pictureFrames G h Z hG (fun x hx => hGS₀ x (subset_closure hx)) hS₁
    hS₀₁
  obtain ⟨R, hR, h1⟩ := exists_totalFrame h Z m (fun v => (hS v).1) fun v w y => (hS v).2.2 w y
  have h2 (p : ℝ × G.Space) (hp : G.point p.2 ∈ G.region) (v : Fin N → Fin (m + 1)) :
      G.frame.cylinder.AgreesAt R (G.still (Z.surface h m)) p := by
    refine MetricFrame.AgreesAt.comp (T'' := G.frame.cylinder) (T' := (S (pictures v)).cylinder)
      (a := Prod.map id G.point) (h1 v (p.1, G.point p.2) fun i hi => ?_)
      (((hS _).2.1 p.2 hp).prodMap p.1)
    exact (disjoint_left.1 (hG i) (subset_closure hp)
      (image_mono (closedBall_subset_closedBall (by norm_num)) hi)).elim
  exact ⟨S, R, hR, .of_forall fun p hp => h2 p hp.2.2 fun _ => 0, fun v => ⟨(hS v).1,
    .of_forall fun x hx => (hS v).2.1 x hx.2⟩, h1⟩

end FurtherProofs.SingularCube
