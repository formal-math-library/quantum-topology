/-
Metrics of the links of a cube which are given up to isometry.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Metrics
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.LocalIsometry
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.PrescribedIsometry
import Canon.Lemmas.FurtherProofs.SingularCube.CubeMetrics

/-!
# Metrics of the links of a cube which are given

The links of a cube have metrics which depend on the pictures only in the balls.  For the links
which do not show the picture `2` they may be given up to isometry, if the given metrics depend on
the pictures only in smaller balls.

## Main result

* `FurtherProofs.SingularCube.exists_linkFrames_of_isIsometry`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function Metric

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {X'' : Type*}
  [TopologicalSpace X''] [OrbifoldSpace I'' X''] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {T'' : MetricFrame I'' X'' n} {f : X' → X} {x : X'}

/-- Near `x` the map `f` is an isometry. -/
private def IsIsometryAt (T' : MetricFrame I' X' n) (T : MetricFrame I X n) (f : X' → X) (x : X') :
    Prop :=
  ∃ j : OpenPartialHomeomorph X' X, x ∈ j.source ∧ j =ᶠ[𝓝 x] f ∧ T'.IsIsometry T j

private theorem IsIsometryAt.comp {a : X'' → X'} {w : X''} (h : IsIsometryAt T' T f (a w))
    (ha : IsIsometryAt T'' T' a w) : IsIsometryAt T'' T (f ∘ a) w := by
  obtain ⟨j, hj, h1, h2⟩ := h
  obtain ⟨i, hi, h3, h4⟩ := ha
  have h5 : i w = a w := h3.eq_of_nhds
  refine ⟨i.trans j, ⟨hi, (h5 ▸ hj : i w ∈ j.source)⟩, ?_, h4.trans h2⟩
  filter_upwards [h3, ((i.continuousAt hi).congr h3).eventually h1] with z hz hz'
  exact (congrArg j hz).trans hz'

private theorem isIsometryAt_of_agreesAt [I'.Boundaryless] (h : T'.AgreesAt T f x) :
    IsIsometryAt T' T f x := h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.isIsometry⟩

end Local

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Type*}
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M] [SigmaCompactSpace M]
  {C : ConeStructure J M} {n : ℕ} {B : InstantonKnot.MetricFrame J M n}
  {T T' : MetricFrame 𝓘(ℝ, F) (ConeManifold C) n}

private theorem IsIsometryAt.change_trans {C' C'' : ConeStructure J M}
    {U' : MetricFrame 𝓘(ℝ, F) (ConeManifold C') n} {U'' : MetricFrame 𝓘(ℝ, F) (ConeManifold C'') n}
    {x : M} (h : IsIsometryAt T U' (ConeManifold.change C C') x)
    (h' : IsIsometryAt U' U'' (ConeManifold.change C' C'') x) :
    IsIsometryAt T U'' (ConeManifold.change C C'') x :=
  comp (T'' := T) (a := ConeManifold.change C C') h' h

/-- **A given metric**, if it is already so near a set.  There the frames are kept. -/
private theorem exists_isIsometryAt (hT : T.IsPositiveOver B) (hT' : T'.IsPositiveOver B)
    {D : Set M} (hD : IsOpen D) (h : ∀ y ∈ D, IsIsometryAt T' T (ConeManifold.change C C) y) :
    ∃ T₁ : MetricFrame 𝓘(ℝ, F) (ConeManifold C) n, T₁.IsPositiveOver B ∧
      (∀ y, IsIsometryAt T' T₁ (ConeManifold.change C C) y) ∧
        ∀ y ∈ D, T.AgreesAt T₁ (ConeManifold.change C C) y := by
  have h1 : T'.IsPositive T (.refl _) :=
    MetricFrame.isPositive_of_over (S := B) (r := (Homeomorph.refl M : ConeManifold C ≃ₜ M))
      (r' := (Homeomorph.refl M : ConeManifold C ≃ₜ M)) (fun _ _ => rfl)
      (fun y _ => (ConeManifold.contMDiff_proj y).mdifferentiableAt (by simp)) hT hT'
      fun x _ => ⟨_, OrbifoldSpace.isLift_refl x⟩
  obtain ⟨T₁, h2, h3, h4⟩ := MetricFrame.exists_isIsometry_of_restrOpen h1 (D := D) hD
    (univ_union _) (s := D) hD (.of_forall fun x hx => h x hx.2) fun _ _ hx => hx
  exact ⟨T₁, hT.of_isPositive h2, fun y => ⟨_, mem_univ y, .rfl, h3⟩, h4⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {N : ℕ} {Q : SaddleEquations}
  {L : (Fin N → Fin 3) → Set Y} {φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y}

/-- **Metrics of all links of a cube** which depend on the pictures only in the balls.  For the
links which do not show the picture `2` the metrics `A` are given, up to isometry; they depend on
the pictures only in the smaller closed sets `K i`. -/
theorem exists_linkFrames_of_isIsometry (G : Ground Y) (h : IsSaddleCube L φ)
    (Z : CubeEquations Q L φ) (hG : ∀ i, Disjoint (closure G.region) (φ i '' closedBall 0 2))
    (hZ : ∀ v k, ∀ y ∈ G.link.source k ∩ closure G.region,
      IsConformalAt (𝓡 3) (Z.equation v) (G.link.equation k) y)
    {K : Fin N → Set Y} (hK : ∀ i, IsClosed (K i)) (hKφ : ∀ i, K i ⊆ φ i '' ball 0 1)
    {A : ∀ v, MetricFrame (𝓡 3) (ConeManifold (Z.cone v)) 3}
    (hA : ∀ v, (∀ i, v i ≠ 2) →
      (A v).IsPositiveOver G.base ∧ G.frame.IsIsometry (A v) (G.part _))
    (hAA : ∀ v w, (∀ i, v i ≠ 2) → (∀ i, w i ≠ 2) → ∀ {O : Set Y} (hO : IsOpen O),
      (∀ y ∈ O, ∀ i, y ∈ K i → v i = w i) → (A v).IsIsometry (A w)
        ((ConeManifold.change (Z.cone v) (Z.cone w)).toOpenPartialHomeomorph.restrOpen O hO)) :
    ∃ S : ∀ v, MetricFrame (𝓡 3) (ConeManifold (Z.cone v)) 3,
      (∀ v, (S v).IsPositiveOver G.base ∧
        (∀ x, G.point x ∈ G.region → G.frame.AgreesAt (S v) G.point x) ∧
        ∀ w y, (∀ i, y ∈ φ i '' closedBall 0 1 → v i = w i) →
          (S v).AgreesAt (S w) (ConeManifold.change _ _) y) ∧
      ∀ v, (∀ i, v i ≠ 2) → (A v).IsIsometry (S v) (.refl _) := by
  let v₀ : Fin N → Fin 3 := fun _ => 0
  have hv₀ (i : Fin N) : v₀ i ≠ 2 := by simp [v₀]
  have hKc (i : Fin N) {y : Y} (hy : y ∈ K i) : y ∈ ⋃ i, φ i '' ball 0 1 :=
    mem_iUnion.2 ⟨i, hKφ i hy⟩
  -- the given metrics near a point
  have hAt {v w : Fin N → Fin 3} (hv : ∀ i, v i ≠ 2) (hw : ∀ i, w i ≠ 2) {y : Y}
      (hy : ∀ i, y ∈ K i → v i = w i) :
      IsIsometryAt (A v) (A w) (ConeManifold.change (Z.cone v) (Z.cone w)) y := by
    have hO : IsOpen (⋃ i ∈ {i | v i ≠ w i}, K i)ᶜ :=
      ((toFinite {i | v i ≠ w i}).isClosed_biUnion fun i _ => hK i).isOpen_compl
    refine ⟨(ConeManifold.change _ _).toOpenPartialHomeomorph.restrOpen _ hO, ⟨mem_univ _, ?_⟩,
      .rfl, hAA v w hv hw hO fun z hz i hi => by_contra fun hvw =>
        hz (mem_biUnion (show i ∈ {i | v i ≠ w i} from hvw) hi)⟩
    intro hy'
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy'
    exact hi (hy i hyi)
  -- the metric of one link
  obtain ⟨S₀, hS₀, hS₀A, hGS₀⟩ : ∃ S₀ : MetricFrame (𝓡 3) (ConeManifold (Z.cone v₀)) 3,
      S₀.IsPositiveOver G.base ∧
        (∀ y, IsIsometryAt (A v₀) S₀ (ConeManifold.change (Z.cone v₀) (Z.cone v₀)) y) ∧
          ∀ x, G.point x ∈ G.region → G.frame.AgreesAt S₀ G.point x := by
    obtain ⟨S, hS, hGS⟩ := exists_baseFrame G Z v₀ (hZ v₀)
    obtain ⟨S₀, h1, h2, h3⟩ := exists_isIsometryAt hS (hA v₀ hv₀).1 G.isOpen_region fun y hy => by
      let q : G.Space ≃ₜ ConeManifold (Z.cone v₀) := G.point
      obtain ⟨x, rfl⟩ := q.surjective y
      have h1 : IsIsometryAt (A v₀) G.frame q.symm (q x) :=
        ⟨(G.part (Z.cone v₀)).symm, ⟨hy, mem_univ _⟩, .rfl, (hA v₀ hv₀).2.symm⟩
      have h2 : IsIsometryAt G.frame S q (q.symm (q x)) := by
        rw [q.symm_apply_apply]
        exact isIsometryAt_of_agreesAt (hGS x (subset_closure hy))
      have h3 := h2.comp h1
      rwa [q.self_comp_symm] at h3
    exact ⟨S₀, h1, h2, fun x hx => (h3 _ hx).comp (hGS x (subset_closure hx))⟩
  -- metrics for all links, which agree off the balls
  have hS₁ (v) : ∃ S : MetricFrame (𝓡 3) (ConeManifold (Z.cone v)) 3, S.IsPositiveOver G.base ∧
      (∀ y ∉ ⋃ i, φ i '' ball 0 1, S₀.AgreesAt S (ConeManifold.change _ _) y) ∧
        ((∀ i, v i ≠ 2) →
          ∀ y, IsIsometryAt (A v) S (ConeManifold.change (Z.cone v) (Z.cone v)) y) := by
    obtain ⟨S, hS, hS'⟩ := exists_frame_of_notMem h Z hS₀ v
    by_cases hv : ∀ i, v i ≠ 2
    · have hD : IsOpen ({y : Y | S₀.AgreesAt S (ConeManifold.change _ _) y} ∩ (⋃ i, K i)ᶜ) :=
        (isOpen_iff_mem_nhds.2 fun y hy => hy.eventually).inter
          (isClosed_iUnion_of_finite hK).isOpen_compl
      obtain ⟨S₁, h1, h2, h3⟩ := exists_isIsometryAt hS (hA v hv).1 hD fun y hy =>
        ((hAt hv hv₀ fun i hi => (hy.2 (mem_iUnion.2 ⟨i, hi⟩)).elim).change_trans
          (hS₀A y)).change_trans (isIsometryAt_of_agreesAt hy.1)
      refine ⟨S₁, h1, fun y hy => (hS' y hy).change_trans (h3 y ⟨hS' y hy, fun hy' => ?_⟩),
        fun _ => h2⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hy'
      exact hy (hKc i hi)
    · exact ⟨S, hS, hS', fun h => (hv h).elim⟩
  choose S₁ hS₁ hS₀₁ hAS₁ using hS₁
  obtain ⟨S, hS, hS'⟩ := exists_pictureFrames G h Z hG hGS₀ hS₁ hS₀₁
  refine ⟨S, hS, fun v hv => .of_forall fun y _ => ?_⟩
  by_cases hi : ∃ i, y ∈ φ i '' closedBall 0 1
  · obtain ⟨i, hi⟩ := hi
    have hu (k : Fin N) : update v₀ i (v i) k ≠ 2 := by
      rcases eq_or_ne k i with rfl | hk
      · rw [update_self]
        exact hv k
      · rw [update_of_ne hk]
        exact hv₀ k
    refine ((hAt hv hu fun k hk => ?_).change_trans (hAS₁ _ hu y)).change_trans
      (isIsometryAt_of_agreesAt ((hS' v).2 i y hi))
    obtain rfl : i = k := by_contra fun hik => disjoint_left.1 (h.disjoint hik)
      (image_mono (closedBall_subset_closedBall one_le_two) hi) (image_mono
        (ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two)) (hKφ k hk))
    exact (update_self i (v i) v₀).symm
  · have hy' : y ∉ ⋃ i, φ i '' ball 0 1 := fun hy' =>
      let ⟨i, h1⟩ := mem_iUnion.1 hy'
      hi ⟨i, image_mono ball_subset_closedBall h1⟩
    exact ((hAt hv hv₀ fun i hi => (hy' (hKc i hi)).elim).change_trans (hS₀A y)).change_trans
      (isIsometryAt_of_agreesAt ((hS' v).1 y hy'))

end FurtherProofs.SingularCube
