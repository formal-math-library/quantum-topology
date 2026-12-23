/-
Orientation data whose representatives lie on one marked bundle.
-/
import Canon.InstantonFloer.Admissible.Complex
import Canon.Lemmas.FloerAnalysis.Orientation.TransportAppend
import Canon.Lemmas.GaugeAnalysis.CritFinite.Isolation
import Canon.Lemmas.GaugeAnalysis.WebFlow
import Canon.Lemmas.InstantonFloer.Admissible.RelativeParity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.DetOrientation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Isomorphism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.MarkedUnique
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Isomorphisms
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.TestBorders

/-!
# Orientation data on one bundle

The generators of the instanton homology of a closed three-manifold are represented by connections
on marked bundles.  These are all isomorphic, so all generators have representatives on any one of
them.  Isomorphisms carry the orientations of the representatives and the trajectories between them,
so neither the numbers of trajectories nor the gradings change.

## Main definition

* `FurtherProofs.InstantonKnot.Official.IsCarried d d' τ`: the orientation data `d'` are the data
  `d` carried by the isomorphisms `τ`.

## Main results

* `FurtherProofs.InstantonKnot.Official.IsCarried.isFrameSign`: the signs.
* `FurtherProofs.InstantonKnot.Official.IsCarried.count_eq`: the numbers of trajectories.
* `FurtherProofs.InstantonKnot.Official.IsCarried.isParity_eq`: the gradings.
* `FurtherProofs.InstantonKnot.Official.exists_isCarried`: data may be carried to one bundle.
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.BifoldConnection
open InstantonFloer.Admissible
open SingularInstanton (Border)
open FarTopology.Excision.FrameHolonomy (isBundleIso_star isRotation_star)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}

variable {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- Carrying a connection back. -/
theorem carriedForm_star {A : BifoldAtlas 3 I M (∅ : Set M)} {P Q : BifoldBundle A}
    {τ : FrameZeroForm A} {B : FrameOneForm A} (hτ : P.IsBundleIso Q τ) (hB : P.IsConnection B) :
    carriedForm (fun i x => star (τ i x)) (carriedForm τ B) = B :=
  (eq_carriedForm_of_carries (isBundleIso_star hτ).2.1 hB.2.1
    (carries_symm hτ.1 hτ.2.1 (carries_carriedForm hτ))).symm

variable [IsManifold I ∞ M] {o : Manifold.Orientation I M} {w : Set M} {a : FloerData o w}

/-- The paths in the orbit of a trajectory. -/
theorem exists_isPathBetween {d : OrientationData a} {x y : a.CriticalClass} {k : ℤ}
    {O : Set (ℝ → FrameOneForm a.atlas)} {B : ℝ → FrameOneForm a.atlas}
    (hO : O ∈ OrientationData.translationOrbit '' d.trajectories x y k) (hB : B ∈ O) :
    ∃ β, (d.rep x).bundle.IsConnection β ∧
      IsPathBetween (d.rep x).bundle (d.rep x).form β B := by
  obtain ⟨C, ⟨σ, β, hσ, hC, -⟩, rfl⟩ := hO
  obtain ⟨c, rfl⟩ := hB
  exact ⟨β, hσ.1,
    isPathBetween_of_isFlowLine (isFlowLine_comp_add (d.rep x).isConnection hσ.1 hC c)⟩

/-- Signed sums over corresponding sets. -/
theorem signedSum_image {α β : Type*} {S : Set α} {f : α → β} (hf : InjOn f S)
    {R : α → ℤ → Prop} {R' : β → ℤ → Prop} (h : ∀ x ∈ S, ∀ s, R' (f x) s ↔ R x s) :
    InstantonFloer.Closed.signedSum (f '' S) R' = InstantonFloer.Closed.signedSum S R := by
  unfold InstantonFloer.Closed.signedSum
  rw [finsum_mem_image hf]
  exact finsum_mem_congr rfl fun x hx => by rw [funext fun s => propext (h x hx s)]

omit [IsManifold I ∞ M] in
/-- The framing of the end of a trajectory, carried with the trajectory. -/
private theorem transport_end {A : BifoldAtlas 3 I M (∅ : Set M)} {σ τ η : FrameZeroForm A}
    (hσ : ∀ i x, IsRotation (σ i x)) (b : Border (FramePairPath A) (FramePairPath A)) :
    (b.transport (InstantonFloer.Admissible.conjugate σ)
        (InstantonFloer.Admissible.conjugate fun i x => star (σ i x))).transport
      (InstantonFloer.Admissible.conjugate fun i x => τ i x * (η i x * star (σ i x)))
      (InstantonFloer.Admissible.conjugate fun i x => star (τ i x * (η i x * star (σ i x)))) =
    (b.transport (InstantonFloer.Admissible.conjugate η)
        (InstantonFloer.Admissible.conjugate fun i x => star (η i x))).transport
      (InstantonFloer.Admissible.conjugate τ)
      (InstantonFloer.Admissible.conjugate fun i x => star (τ i x)) := by
  have h1 (i x) (X : End3) : star (σ i x) * (σ i x * X) = X := by
    rw [← mul_assoc, (hσ i x).1, one_mul]
  obtain ⟨m, n, ψ, Q, N⟩ := b
  simp only [Border.transport, conjugate_conjugate, star_mul, star_star, mul_assoc, (hσ _ _).1,
    mul_one, h1]
  rfl

/-- The orientation data `d'` are the data `d` carried by isomorphisms `τ` of the marked bundles. -/
structure IsCarried (d d' : OrientationData a) (τ : a.CriticalClass → FrameZeroForm a.atlas) :
    Prop where
  field_eq : d'.field = d.field
  isIso (x : a.CriticalClass) : (d.rep x).IsIso (d'.rep x) (τ x)
  isRotation (x : a.CriticalClass) (i : a.atlas.Index) (y : Coord 3) : IsRotation (τ x i y)
  isGivenBy_iff (x : a.CriticalClass) {f : Border (FramePairPath a.atlas) (FramePairPath a.atlas)} :
    (d'.orientation x).IsGivenBy (f.transport (InstantonFloer.Admissible.conjugate (τ x))
      (InstantonFloer.Admissible.conjugate fun i y => star (τ x i y))) ↔
        (d.orientation x).IsGivenBy f

namespace IsCarried

variable {d d' : OrientationData a} {τ : a.CriticalClass → FrameZeroForm a.atlas}
  (h : IsCarried d d' τ) {x y : a.CriticalClass} {η : FrameZeroForm a.atlas}
  {β : FrameOneForm a.atlas} {B : ℝ → FrameOneForm a.atlas}
include h

/-- The change of sections of the representative of a generator. -/
private theorem isSectionChange (x : a.CriticalClass) :
    IsSectionChange (d.rep x).bundle (d'.rep x).bundle (conjugateEquiv (h.isRotation x)) :=
  isSectionChange_conjugateEquiv (h.isIso x).1 (h.isRotation x)

/-- The relation read backwards. -/
theorem symm : IsCarried d' d fun x i y => star (τ x i y) where
  field_eq := h.field_eq.symm
  isIso x := isIso_symm (h.isIso x)
  isRotation x i y := isRotation_star (h.isRotation x i y)
  isGivenBy_iff x f := by
    have h1 := transport_symm (conjugateEquiv (h.isRotation x)).symm f
    simp only [star_star]
    exact (h.isGivenBy_iff x).symm.trans (Eq.to_iff (congrArg (d'.orientation x).IsGivenBy h1))

theorem isEnd (hη : d.IsEnd x y η β) :
    d'.IsEnd x y (fun i r => τ x i r * (η i r * star (τ y i r))) (carriedForm (τ x) β) := by
  obtain ⟨hβ, hη⟩ := hη
  refine ⟨isConnection_carriedForm (h.isIso x).1 hβ, ?_⟩
  exact isIso_trans (isIso_trans (isIso_symm (h.isIso y)) hη)
    ⟨(h.isIso x).1, carries_carriedForm (h.isIso x).1, (h.isIso x).2.2⟩

/-- Carrying a path of connections back. -/
theorem carriedForm_star (hB : ∀ t, (d.rep x).bundle.IsConnection (B t)) :
    (fun t => carriedForm (fun i y => star (τ x i y)) (carriedForm (τ x) (B t))) = B :=
  funext fun t => Official.carriedForm_star (h.isIso x).1 (hB t)

variable [T2Space M]

/-- The operators along a path and along the carried path. -/
theorem pathOperator_eq (hB : ∀ t, (d.rep x).bundle.IsConnection (B t)) (s : ℝ → ℝ)
    {u : FramePairPath a.atlas} (hu : u ∈ weightedSections (d.rep x).bundle) :
    pathOperator d'.field a.perturbation (d'.rep x).spin (fun t => carriedForm (τ x) (B t)) s
        (InstantonFloer.Admissible.conjugate (τ x) u) =
      InstantonFloer.Admissible.conjugate (τ x)
        (pathOperator d.field a.perturbation (d.rep x).spin B s u) :=
  h.field_eq ▸ pathOperator_conjugate a.perturbation a.isOriented d.field (h.isIso x).1
    (h.isIso x).2.2 hB s hu

theorem isFlowLine (hη : d.IsEnd x y η β)
    (hB : IsFlowLine a.metric a.perturbation (d.rep x).spin (d.rep x).form β B) :
    IsFlowLine a.metric a.perturbation (d'.rep x).spin (d'.rep x).form (carriedForm (τ x) β)
        (fun t => carriedForm (τ x) (B t)) ∧
      ∀ k, HasIndex a.metric a.perturbation (d.rep x).spin B k →
        HasIndex a.metric a.perturbation (d'.rep x).spin (fun t => carriedForm (τ x) (B t)) k := by
  rw [eq_carriedForm_of_carries (h.isIso x).1.2.1 (d'.rep x).isConnection.2.1 (h.isIso x).2.1]
  exact isFlowLine_carriedForm a.perturbation (h.isIso x).1 (h.isIso x).2.2 (d.rep x).isConnection
    hη.1 hB

theorem mem_trajectories {k : ℤ} (hB : B ∈ d.trajectories x y k) :
    (fun t => carriedForm (τ x) (B t)) ∈ d'.trajectories x y k := by
  obtain ⟨η, β, hη, hβ, hk⟩ := hB
  exact ⟨_, _, h.isEnd hη, (h.isFlowLine hη hβ).1, (h.isFlowLine hη hβ).2 k hk⟩

theorem hasParityDifference {p : ZMod 2} (hp : d.HasParityDifference x y p) :
    d'.HasParityDifference x y p := by
  obtain ⟨B, η, n, hB, hs, hc, hη, hn, hp⟩ := hp
  have h1 := (isPathBetween_of_isConstantAtEnds hB hs hc).carriedForm (d.rep x).isConnection (hB 1)
    (h.isIso x).1
  have h2 := eq_carriedForm_of_carries (h.isIso x).1.2.1 (d'.rep x).isConnection.2.1 (h.isIso x).2.1
  exact ⟨fun t => carriedForm (τ x) (B t), _, n, h1.isConnection, h1.contDiffOn,
    ⟨fun t ht => (congrArg _ (hc.1 t ht)).trans h2.symm, fun t ht => congrArg _ (hc.2 t ht)⟩,
    h.isEnd hη, hasIndex_of_carries (h.isIso x).1 (h.isIso x).2.2 hB h1.isConnection
      (fun t => carries_carriedForm (h.isIso x).1) hn, hp⟩

/-- **The gradings are equal.** -/
theorem isParity_eq : d'.IsParity = d.IsParity :=
  funext fun _ => propext ⟨fun hε x y p hp => hε x y p (h.hasParityDifference hp),
    fun hε x y p hp => hε x y p (h.symm.hasParityDifference hp)⟩

/-- The operators along a path and along the carried path, on smooth sections with compact
support. -/
private theorem intertwines (hB : ∀ t, (d.rep x).bundle.IsConnection (B t)) (s : ℝ → ℝ) :
    ∀ u ∈ testSections (d.rep x).bundle, pathOperator d'.field a.perturbation (d'.rep x).spin
      (fun t => carriedForm (τ x) (B t)) s (conjugateEquiv (h.isRotation x) u) =
        conjugateEquiv (h.isRotation x)
          (pathOperator d.field a.perturbation (d.rep x).spin B s u) :=
  fun _ hu => h.pathOperator_eq hB s (testSections_subset hu)

section Signs

variable [CompactSpace M] {σ : ℤ}

/-- **The orientations along a path** and along the carried path. -/
private def orientationEquiv (hB : ∀ t, (d.rep x).bundle.IsConnection (B t)) :
    d.PathOrientation x B ≃ d'.PathOrientation x fun t => carriedForm (τ x) (B t) :=
  (h.isSectionChange x).detOrientationEquiv (h.intertwines hB _)

private theorem gluesWithSign (hB : ∀ t, (d.rep x).bundle.IsConnection (B t))
    {p : d.PathOrientation x B} (hp : d.GluesWithSign x y p σ) :
    d'.GluesWithSign x y (h.orientationEquiv hB p) σ := by
  obtain ⟨hσ, η, β, hη, hβ, b, f, g, c, hb, hm, hf, hg, hc, hs⟩ := hp
  have hF := h.isSectionChange x
  have h1 (u : FramePairPath a.atlas) : (fun t => d'.field.pairI
      (conjugateEquiv (h.isRotation x) u t)) =
        conjugateEquiv (h.isRotation x) fun t => d.field.pairI (u t) := by
    rw [h.field_eq]
    exact funext fun t => pairI_conjugatePair d.field (u t)
  refine ⟨hσ, _, _, h.isEnd hη, (h.isFlowLine hη hβ).1, _, _, _, _,
    (hF.isGivenBy_detOrientationEquiv_iff _).2 hb, hm, (h.isGivenBy_iff x).2 hf,
    (h.isGivenBy_iff y).2 hg, hF.isComplexFraming (h.intertwines hB _) h1
      (fun _ _ => (actsOnValues_pairI d'.field).sub_mem_nullPaths) hc, ?_⟩
  have h2 {b} (hb : IsTestBorder (d.rep x).bundle b) (T : ℝ) :
      IsTestBorder (d.rep x).bundle (b.transport (shift (-T)) (shift T)) := by
    simpa using isTestBorder_transport_shift hb (-T)
  have h3 := isTransportSign_transport (fun _ => hF)
    (fun T r => h.intertwines (fun t => hB (switchTime T r t)) _)
    (fun T => isTestBorder_append (isTestBorder_transport_shift hb.1.1 T) (h2 hf.1.1 T))
    (fun T => isTestBorder_append (h2 hc.1 T)
      (isTestBorder_transport_shift (isTestBorder_transport_conjugate hη.2.1 hg.1.1) T)) hs
  have h4 (b : Border (FramePairPath a.atlas) (FramePairPath a.atlas)) (s s' : ℝ) :
      (b.transport (shift s) (shift s')).transport (conjugateEquiv (h.isRotation x))
          (conjugateEquiv (h.isRotation x)).symm =
        (b.transport (InstantonFloer.Admissible.conjugate (τ x))
          (InstantonFloer.Admissible.conjugate fun i r => star (τ x i r))).transport
            (shift s) (shift s') := by
    obtain ⟨m, n, ψ, q, N⟩ := b
    rfl
  refine (congrArg₂ (IsTransportSign _ _ · · σ) (funext fun T => ?_) (funext fun T => ?_)).mp h3
  · exact (FloerAnalysis.Orientation.transport_append _ _ _ _).trans
      (congrArg₂ Border.append (h4 b _ _) (h4 f _ _))
  · exact (FloerAnalysis.Orientation.transport_append _ _ _ _).trans
      (congrArg₂ Border.append (h4 c _ _) ((h4 _ _ _).trans (congrArg
        (Border.transport (shift T) (shift (-T))) (transport_end (h.isRotation y) g).symm)))

/-- **The signs of frames** of a path. -/
theorem isFrameSign {k : ℕ} {v : Fin k → FramePairPath a.atlas} (hs : d.IsFrameSign x y B v σ) :
    d'.IsFrameSign x y (fun t => carriedForm (τ x) (B t))
      (fun j => InstantonFloer.Admissible.conjugate (τ x) (v j)) σ := by
  obtain ⟨p, ⟨hv, b, hb, hm, hn, hd⟩, hp⟩ := hs
  obtain ⟨-, _, _, -, hβ, -⟩ := id hp
  have hB := hβ.1
  refine ⟨h.orientationEquiv hB p, ⟨fun j =>
    ⟨conjugate_mem_cylinderSections (h.isIso x).1 (hv j).1, ?_, (hv j).2.2.mono fun ε hε =>
      ⟨(h.isSectionChange x).classEquiv_mem hε.1,
        ((h.isSectionChange x).extend_classEquiv (h.intertwines hB _) _).trans
          ((congrArg _ hε.2).trans (map_zero _))⟩⟩, _,
      ((h.isSectionChange x).isGivenBy_detOrientationEquiv_iff _).2 hb, hm, hn, ?_⟩,
        h.gluesWithSign hB hp⟩
  · refine (h.pathOperator_eq hB _ (mem_weightedSections_of_mem_cylinderSections (hv j).1)).trans ?_
    exact (congrArg _ (hv j).2.1).trans (conjugateLinear (τ x)).map_zero
  · obtain ⟨m, n, ψ, Q, N⟩ := b
    have h2 (j) : Q ((conjugateEquiv (h.isRotation x)).symm
        (conjugateEquiv (h.isRotation x) (v j))) = Q (v j) :=
      congrArg Q (LinearEquiv.symm_apply_apply _ _)
    refine hd.trans_eq (congrArg Matrix.det (Matrix.ext fun i j => ?_))
    exact (congrFun (h2 j) _).symm

/-- **The sign of a carried trajectory.** -/
theorem isTrajectorySign {α : FrameOneForm a.atlas}
    (hB : IsPathBetween (d.rep x).bundle α β B) (hs : d.IsTrajectorySign x y B σ) :
    d'.IsTrajectorySign x y (fun t => carriedForm (τ x) (B t)) σ := by
  have h1 : OrientationData.velocity (fun t => carriedForm (τ x) (B t)) =
      InstantonFloer.Admissible.conjugate (τ x) (OrientationData.velocity B) := by
    refine funext fun t => Prod.ext (funext fun i => funext fun r => ?_)
      (funext fun i => funext fun r => funext fun μ => hB.deriv_carriedForm (τ x) t i r μ)
    simp [OrientationData.velocity, InstantonFloer.Admissible.conjugate]
  refine ⟨h.mem_trajectories hs.1, ?_⟩
  rw [h1]
  exact h.isFrameSign hs.2

/-- **The numbers of trajectories are equal.** -/
theorem count_eq : d'.count x y = d.count x y := by
  set F : (ℝ → FrameOneForm a.atlas) → ℝ → FrameOneForm a.atlas :=
    fun B t => carriedForm (τ x) (B t)
  set G : (ℝ → FrameOneForm a.atlas) → ℝ → FrameOneForm a.atlas :=
    fun B t => carriedForm (fun i r => star (τ x i r)) (B t)
  set S := OrientationData.translationOrbit '' d.trajectories x y 1
  have hG {B : ℝ → FrameOneForm a.atlas} (hB : ∀ t, (d'.rep x).bundle.IsConnection (B t)) :
      F (G B) = B := by
    have h1 := h.symm.carriedForm_star hB
    simpa only [star_star] using h1
  have hGF {O : Set (ℝ → FrameOneForm a.atlas)} (hO : O ∈ S) : G '' (F '' O) = O := by
    rw [← image_comp]
    refine (image_congr fun B hB => ?_).trans (image_id O)
    obtain ⟨β, -, hβ⟩ := exists_isPathBetween hO hB
    exact h.carriedForm_star hβ.isConnection
  have h1 : OrientationData.translationOrbit '' d'.trajectories x y 1 = image F '' S := by
    have h2 (B : ℝ → FrameOneForm a.atlas) : F '' OrientationData.translationOrbit B =
        OrientationData.translationOrbit (F B) := (range_comp _ _).symm
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨B, hB, rfl⟩
      refine ⟨_, ⟨G B, h.symm.mem_trajectories hB, rfl⟩, (h2 _).trans ?_⟩
      obtain ⟨σ, β, hσ, hβ, -⟩ := hB
      rw [hG hβ.1]
    · rintro _ ⟨_, ⟨B, hB, rfl⟩, rfl⟩
      exact ⟨F B, h.mem_trajectories hB, (h2 B).symm⟩
  rw [OrientationData.count, OrientationData.signedCount, h1]
  refine signedSum_image (fun O hO O' hO' he => ?_) fun O hO s => ⟨fun hs B hB => ?_, ?_⟩
  · rw [← hGF hO, ← hGF hO', he]
  · obtain ⟨β, hβ, hβ'⟩ := exists_isPathBetween hO hB
    have h2 := h.symm.isTrajectorySign
      (hβ'.carriedForm (d.rep x).isConnection hβ (h.isIso x).1) (hs _ ⟨B, hB, rfl⟩)
    rwa [h.carriedForm_star hβ'.isConnection] at h2
  · rintro hs _ ⟨B, hB, rfl⟩
    obtain ⟨β, -, hβ⟩ := exists_isPathBetween hO hB
    exact h.isTrajectorySign hβ (hs B hB)

end Signs

end IsCarried

variable [CompactSpace M] [T2Space M] [I.Boundaryless]

open Classical in
/-- The marked bundles over a closed manifold are isomorphic by rotations of all frames. -/
private theorem exists_isRotation {A : BifoldAtlas 3 I M (∅ : Set M)} {θ : M → ℂ}
    (hw : IsTransverseCurve I θ w) (c c' : MarkedConnection A univ w) :
    ∃ τ : FrameZeroForm A, c.bundle.IsBundleIso c'.bundle τ ∧
      c.spin.IsCompatible c'.spin (univ \ (∅ ∪ w)) τ ∧ ∀ i x, IsRotation (τ i x) := by
  obtain ⟨τ, hτ, u, hu, hu'⟩ := exists_isBundleIso_of_isTransverseCurve hw c.isMarking c'.isMarking
  let τ' : FrameZeroForm A := fun i x => if x ∈ A.domain i then τ i x else 1
  have h1 (i) : EqOn (τ' i) (τ i) (A.domain i) := fun x hx => if_pos hx
  refine ⟨τ', ⟨fun i => (hτ.1 i).congr (h1 i), fun i x hx => (h1 i hx).symm ▸ hτ.2.1 i x hx,
    fun i j x y hx hy h => ?_⟩, ⟨u, fun p hp q hq x hx y hy he hT => ?_, hu'⟩, fun i x => ?_⟩
  · rw [h1 i hx.1, h1 j hy.1]
    exact hτ.2.2 i j x y hx hy h
  · rw [h1 _ ((c.spin.isOpen_piece p hp).2 x hx).1.1]
    exact hu p hp q hq x hx y hy he hT
  · by_cases hx : x ∈ A.domain i
    · exact (h1 i hx).symm ▸ hτ.2.1 i x hx
    · simp only [τ', if_neg hx, FlatModel.isRotation_one]

/-- **Orientation data may be carried to one bundle.** -/
theorem exists_isCarried {θ : M → ℂ} (hw : IsTransverseCurve I θ w) (d : OrientationData a)
    (c : MarkedConnection a.atlas univ w) : ∃ (d' : OrientationData a)
      (τ : a.CriticalClass → FrameZeroForm a.atlas), IsCarried d d' τ ∧ ∀ x, ∃ B,
        ∃ hB : c.bundle.IsConnection B, d'.rep x = ⟨c.bundle, B, hB, c.spin, c.isMarking⟩ := by
  choose τ h1 h2 h3 using fun x => exists_isRotation hw (d.rep x) c
  have h4 (x : a.CriticalClass) := isConnection_carriedForm (h1 x) (d.rep x).isConnection
  let c' (x : a.CriticalClass) : MarkedConnection a.atlas univ w :=
    ⟨c.bundle, carriedForm (τ x) (d.rep x).form, h4 x, c.spin, c.isMarking⟩
  have h5 (x : a.CriticalClass) : (d.rep x).IsIso (c' x) (τ x) :=
    ⟨h1 x, carries_carriedForm (h1 x), h2 x⟩
  have h6 (x : a.CriticalClass) := isSectionChange_conjugateEquiv (h1 x) (h3 x)
  have h7 (x : a.CriticalClass) : ∀ u ∈ testSections (d.rep x).bundle,
      endOperator d.field a.perturbation (c' x).spin (c' x).form (conjugateEquiv (h3 x) u) =
        conjugateEquiv (h3 x)
          (endOperator d.field a.perturbation (d.rep x).spin (d.rep x).form u) :=
    fun u hu => pathOperator_conjugate a.perturbation a.isOriented d.field (h1 x) (h2 x)
      (fun _ => (d.rep x).isConnection) _ (testSections_subset hu)
  exact ⟨
    { field := d.field
      representative := fun x => ⟨⟨c' x, mem_criticalSet_of_isIso a.metric a.perturbation (h5 x)
        (d.representative x).1.2⟩, .trans (Quot.sound ⟨_, isIso_symm (h5 x)⟩)
          (d.representative x).2⟩
      orientation := fun x => (h6 x).detOrientationEquiv (h7 x) (d.orientation x) }, τ,
    ⟨rfl, h5, h3, fun x _ => (h6 x).isGivenBy_detOrientationEquiv_iff (h7 x)⟩,
    fun x => ⟨_, h4 x, rfl⟩⟩

end FurtherProofs.InstantonKnot.Official
