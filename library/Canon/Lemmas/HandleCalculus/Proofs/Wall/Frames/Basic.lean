/-
Classes modulo two on the positive frames over an open part of a four-manifold.
-/
import Canon.Bridge.Proofs.Spin.Frames
import Canon.Other.Proofs.Lemmas.Manifold.SpinPullback
import Canon.Other.Proofs.Lemmas.Topology.FirstCohomologyUnion
import Canon.Lemmas.Manifold.SpinTorsor
import Canon.Lemmas.Manifold.FrameBundleTransport

/-!
# Classes modulo two on frames over open sets

Let `S` be a path connected set of an oriented manifold of dimension four.  The frames over
`S` are path connected, and two classes modulo two on them which are both one on every turn in a
plane differ by a class modulo two of `S`.  So spin structures of open sets can be restricted,
compared, twisted and glued.

## Main definitions

* `HandleCalculus.Wall.framesOn`: the positive frames over a set.
* `HandleCalculus.Wall.IsTurnOdd`: a class modulo two on them that is one on the turns.
* `HandleCalculus.Wall.IsSpinOn`: such a class exists.

## Main results

* `HandleCalculus.Wall.exists_eq_comp_foot`: a class killing the turns comes from the set.
* `HandleCalculus.Wall.exists_isTurnOdd_union`: classes agreeing on the overlap glue.
-/

open Set Function Module Canon
open scoped Manifold Topology ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M} {S S' A B : Set M}

/-- The positive frames of four vectors with foot in a set. -/
abbrev framesOn (o : Manifold.Orientation I M) (S : Set M) :
    Set (Canon.PositiveFrames o.toOther 4) :=
  Canon.PositiveFrames.foot o.toOther 4 ⁻¹' S

/-- The foot of a frame over a set, in that set. -/
def footOn (o : Manifold.Orientation I M) (S : Set M) : C(↥(framesOn o S), ↥S) :=
  ⟨fun p => ⟨Canon.PositiveFrames.foot o.toOther 4 p.1, p.2⟩,
    ((Canon.PositiveFrames.foot o.toOther 4).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- The inclusion of the frames over a set among all frames. -/
def frameIncl (o : Manifold.Orientation I M) (S : Set M) :
    C(↥(framesOn o S), Canon.PositiveFrames o.toOther 4) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- A class modulo two on the frames over a set is odd on turns if it is one on every full turn in
a plane. -/
def IsTurnOdd (u : singularHomology 1 ↥(framesOn o S) →+ ZMod 2) : Prop :=
  ∀ γ : C(Circle, ↥(framesOn o S)),
    IsPlaneTurn ((frameIncl o S).comp γ) → u (closedCurveClass γ) = 1

/-- The set `S` is spin: some class modulo two on its frames is one on the turns. -/
def IsSpinOn (o : Manifold.Orientation I M) (S : Set M) : Prop :=
  ∃ u : singularHomology 1 ↥(framesOn o S) →+ ZMod 2, IsTurnOdd u

/-- A class that is odd on turns stays so on a smaller set. -/
theorem IsTurnOdd.restrictHom {u : singularHomology 1 ↥(framesOn o S') →+ ZMod 2}
    (hu : IsTurnOdd u) (h : S ⊆ S') :
    IsTurnOdd (Canon.restrictHom (preimage_mono h : framesOn o S ⊆ framesOn o S') u) :=
  fun γ hγ => by
  rw [restrictHom_closedCurveClass]
  exact hu _ hγ

section Lifting

variable (hE : finrank ℝ E = 4)
include hE

/-- The foot of a frame read in the oriented frame bundle. -/
theorem proj_otherHomeomorph_symm (e : Canon.PositiveFrames o.toOther 4) :
    Manifold.OrientedFrameBundle.proj
      ((Manifold.OrientedFrameBundle.otherHomeomorph (o := o) hE).symm e) =
        Canon.PositiveFrames.foot o.toOther 4 e :=
  rfl

/-- The frames over a set are transported locally. -/
theorem exists_transport_framesOn (b : ↥S) :
    ∃ U : Set ↥S, IsOpen U ∧ b ∈ U ∧ ∃ T : ↥(framesOn o S) → ↥S → ↥(framesOn o S),
      ContinuousOn (fun z : ↥(framesOn o S) × ↥S => T z.1 z.2)
        {z | footOn o S z.1 ∈ U ∧ z.2 ∈ U} ∧
      (∀ q b', footOn o S q ∈ U → b' ∈ U → footOn o S (T q b') = b') ∧
        ∀ q, footOn o S q ∈ U → T q (footOn o S q) = q := by
  classical
  let e := Manifold.OrientedFrameBundle.otherHomeomorph (o := o) hE
  obtain ⟨U, hU, hbU, T, hT, hTp, hTi⟩ := Manifold.OrientedFrameBundle.exists_isOpen_transport o b.1
  let F : ↥(framesOn o S) → ↥S → Canon.PositiveFrames o.toOther 4 := fun q y =>
    e (T (e.symm q.1) y.1)
  have hF : ∀ q y, footOn o S q ∈ (Subtype.val ⁻¹' U : Set ↥S) → y ∈ (Subtype.val ⁻¹' U : Set ↥S) →
      Canon.PositiveFrames.foot o.toOther 4 (F q y) = y.1 := fun q y hq hy => by
    rw [← proj_otherHomeomorph_symm hE]
    show Manifold.OrientedFrameBundle.proj (e.symm (e (T (e.symm q.1) y.1))) = y.1
    rw [e.symm_apply_apply]
    exact hTp _ _ hq hy
  let G : ↥(framesOn o S) → ↥S → ↥(framesOn o S) := fun q y =>
    if h : footOn o S q ∈ (Subtype.val ⁻¹' U : Set ↥S) ∧ y ∈ (Subtype.val ⁻¹' U : Set ↥S) then
      ⟨F q y, by
        show Canon.PositiveFrames.foot o.toOther 4 (F q y) ∈ S
        rw [hF q y h.1 h.2]
        exact y.2⟩
    else q
  have hG : ∀ q y, footOn o S q ∈ (Subtype.val ⁻¹' U : Set ↥S) →
      y ∈ (Subtype.val ⁻¹' U : Set ↥S) → (G q y).1 = F q y := fun q y hq hy => by
    simp only [G]
    rw [dif_pos ⟨hq, hy⟩]
  refine ⟨Subtype.val ⁻¹' U, hU.preimage continuous_subtype_val, hbU, G, ?_,
    fun q y hq hy => Subtype.ext ?_, fun q hq => Subtype.ext ?_⟩
  · rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine ContinuousOn.congr ?_ fun z hz => hG z.1 z.2 hz.1 hz.2
    refine e.continuous.comp_continuousOn (hT.comp
      (Continuous.continuousOn (f := fun z : ↥(framesOn o S) × ↥S => (e.symm z.1.1, z.2.1)) ?_)
      fun z hz => hz)
    exact ((e.symm.continuous.comp continuous_subtype_val).comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  · show Canon.PositiveFrames.foot o.toOther 4 (G q y).1 = y.1
    rw [hG q y hq hy, hF q y hq hy]
  · rw [hG q _ hq hq]
    show e (T (e.symm q.1) (Canon.PositiveFrames.foot o.toOther 4 q.1)) = q.1
    rw [← proj_otherHomeomorph_symm hE q.1, hTi _ hq, e.apply_symm_apply]

/-- Paths in a set lift to frames over it with any first frame. -/
theorem exists_lift_framesOn (γ : C(unitInterval, ↥S)) (p : ↥(framesOn o S))
    (hp : footOn o S p = γ 0) :
    ∃ ℓ : C(unitInterval, ↥(framesOn o S)), ℓ 0 = p ∧ ∀ t, footOn o S (ℓ t) = γ t := by
  let e := Manifold.OrientedFrameBundle.otherHomeomorph (o := o) hE
  obtain ⟨ℓ, hℓ0, hℓ⟩ := Manifold.OrientedFrameBundle.exists_lift o
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, M)).comp γ) (e.symm p.1)
    (congrArg Subtype.val hp)
  have hf : ∀ t, Canon.PositiveFrames.foot o.toOther 4 (e (ℓ t)) = (γ t).1 := fun t => by
    rw [← proj_otherHomeomorph_symm hE]
    show Manifold.OrientedFrameBundle.proj (e.symm (e (ℓ t))) = (γ t).1
    rw [e.symm_apply_apply]
    exact hℓ t
  have hm : ∀ t, e (ℓ t) ∈ framesOn o S := fun t => by
    show Canon.PositiveFrames.foot o.toOther 4 (e (ℓ t)) ∈ S
    rw [hf t]
    exact (γ t).2
  refine ⟨⟨fun t => ⟨e (ℓ t), hm t⟩, (e.continuous.comp ℓ.continuous).subtype_mk hm⟩,
    Subtype.ext ?_, fun t => Subtype.ext (hf t)⟩
  show e (ℓ 0) = p.1
  rw [hℓ0, e.apply_symm_apply]

/-- Frames over one point are joined by paths over it. -/
theorem exists_path_footOn_eq (p q : ↥(framesOn o S)) (h : footOn o S p = footOn o S q) :
    ∃ γ : Path p q, ∀ t, footOn o S (γ t) = footOn o S p := by
  let e := Manifold.OrientedFrameBundle.otherHomeomorph (o := o) hE
  obtain ⟨γ, hγ⟩ := Manifold.OrientedFrameBundle.exists_path_forall_proj_eq (e.symm p.1)
    (e.symm q.1) (congrArg Subtype.val h)
  have hf : ∀ t, Canon.PositiveFrames.foot o.toOther 4 (e (γ t)) =
      Canon.PositiveFrames.foot o.toOther 4 p.1 := fun t => by
    rw [← proj_otherHomeomorph_symm hE, ← proj_otherHomeomorph_symm hE p.1]
    show Manifold.OrientedFrameBundle.proj (e.symm (e (γ t))) = _
    rw [e.symm_apply_apply]
    exact hγ t
  have hm : ∀ t, e (γ t) ∈ framesOn o S := fun t => by
    show Canon.PositiveFrames.foot o.toOther 4 (e (γ t)) ∈ S
    rw [hf t]
    exact p.2
  exact ⟨{ toFun := fun t => ⟨e (γ t), hm t⟩
           continuous_toFun := (e.continuous.comp γ.continuous).subtype_mk hm
           source' := Subtype.ext (by
             show e (γ 0) = p.1
             rw [γ.source, e.apply_symm_apply])
           target' := Subtype.ext (by
             show e (γ 1) = q.1
             rw [γ.target, e.apply_symm_apply]) }, fun t => Subtype.ext (hf t)⟩

/-- The frames over a path connected set form a path connected set, as soon as there is one. -/
theorem pathConnectedSpace_framesOn [PathConnectedSpace ↥S] (p₀ : ↥(framesOn o S)) :
    PathConnectedSpace ↥(framesOn o S) := by
  refine ⟨⟨p₀⟩, fun p q => ?_⟩
  obtain ⟨γ⟩ := PathConnectedSpace.joined (footOn o S p) (footOn o S q)
  obtain ⟨ℓ, hℓ0, hℓ⟩ := exists_lift_framesOn hE (γ : C(unitInterval, ↥S)) p γ.source.symm
  obtain ⟨δ, -⟩ := exists_path_footOn_eq hE (ℓ 1) q ((hℓ 1).trans γ.target)
  exact (show Joined p (ℓ 1) from ⟨⟨ℓ, hℓ0, rfl⟩⟩).trans ⟨δ⟩

/-- Every loop of the set is the image of a loop of frames. -/
theorem surjective_map_footOn (p₀ : ↥(framesOn o S)) :
    Surjective (FundamentalGroup.map (footOn o S) p₀) := by
  intro g
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  obtain ⟨ℓ, hℓ0, hℓ⟩ := exists_lift_framesOn hE (γ : C(unitInterval, ↥S)) p₀ γ.source.symm
  obtain ⟨δ, hδ⟩ := exists_path_footOn_eq hE (ℓ 1) p₀ ((hℓ 1).trans γ.target)
  let L : Path p₀ (ℓ 1) := ⟨ℓ, hℓ0, rfl⟩
  refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (L.trans δ)), ?_⟩
  have h1 : (L.trans δ).map (footOn o S).continuous =
      (L.map (footOn o S).continuous).trans (δ.map (footOn o S).continuous) :=
    Path.map_trans _ _ _
  have hδ1 : ∀ t, (δ.map (footOn o S).continuous) t = footOn o S (ℓ 1) := hδ
  have hℓ1 : footOn o S (ℓ 1) = footOn o S p₀ := (hℓ 1).trans γ.target
  have h2 : δ.map (footOn o S).continuous = (Path.refl _).cast rfl hℓ1.symm :=
    Path.ext (funext fun t => hδ1 t)
  have h3 : L.map (footOn o S).continuous = γ.cast rfl hℓ1 :=
    Path.ext (funext fun t => hℓ t)
  show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((L.trans δ).map (footOn o S).continuous)) = FundamentalGroup.fromPath g.toPath
  rw [← hγ]
  refine congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 ?_)
  rw [h1, h2, h3]
  have h4 : (γ.cast rfl hℓ1).trans ((Path.refl _).cast rfl hℓ1.symm) =
      γ.trans (Path.refl _) := Path.ext (funext fun t => by
    simp only [Path.trans_apply, Path.cast_coe, Path.refl_apply]
    split_ifs <;> simp_all)
  rw [h4]
  exact ⟨Path.Homotopy.transRefl γ⟩

/-- The turn of any two vectors of a frame is homotopic among the frames at its foot to one of
the first two. -/
theorem exists_homotopic_isPlaneTurn (p : Manifold.OrientedFrameBundle o)
    (hp : Manifold.OrientedFrameBundle.proj p ∈ S) {i j : Fin (finrank ℝ E)} (hij : i ≠ j)
    (L : C(Circle, ↥(framesOn o S)))
    (hL : ∀ z, (L z).1 = Manifold.OrientedFrameBundle.otherHomeomorph hE
      (Manifold.OrientedFrameBundle.rotationLoop p i j hij z)) :
    ∃ γ : C(Circle, ↥(framesOn o S)), IsPlaneTurn ((frameIncl o S).comp γ) ∧ L.Homotopic γ := by
  let e := Manifold.OrientedFrameBundle.otherHomeomorph (o := o) hE
  have hfib : ∀ A, Canon.PositiveFrames.foot o.toOther 4
      (e (Manifold.OrientedFrameBundle.frameOfMatrix p A)) ∈ S := fun A => by
    rw [← proj_otherHomeomorph_symm hE]
    show Manifold.OrientedFrameBundle.proj (e.symm (e _)) ∈ S
    rw [e.symm_apply_apply]
    exact hp
  let Φ : C(↥(Matrix.DetPos (Fin (finrank ℝ E))), ↥(framesOn o S)) :=
    ⟨fun A => ⟨e (Manifold.OrientedFrameBundle.frameOfMatrix p A), hfib A⟩,
      (e.continuous.comp (Manifold.OrientedFrameBundle.frameOfMatrix p).continuous).subtype_mk _⟩
  have hLΦ : L = Φ.comp (Matrix.rotationLoop i j hij) := ContinuousMap.ext fun z => Subtype.ext
    ((hL z).trans (congrArg e (Manifold.OrientedFrameBundle.frameOfMatrix_rotationLoop p i j hij
      z).symm))
  obtain ⟨g, hg, hconj⟩ := Matrix.exists_detPos_planeRotation_mul (by omega) hij
  let G : ↥(Matrix.DetPos (Fin (finrank ℝ E))) := ⟨g, hg⟩
  have : PathConnectedSpace ↥(Matrix.DetPos (Fin (finrank ℝ E))) :=
    isPathConnected_iff_pathConnectedSpace.1 Matrix.isPathConnected_detPos
  obtain ⟨η⟩ := PathConnectedSpace.joined (1 : ↥(Matrix.DetPos (Fin (finrank ℝ E)))) G
  let R : C(Circle, ↥(Matrix.DetPos (Fin (finrank ℝ E)))) :=
    ⟨fun z => Matrix.rotationLoop i j hij z * G,
      (Matrix.rotationLoop i j hij).continuous.mul continuous_const⟩
  refine ⟨Φ.comp R, (Manifold.SpinStructureB.isPlaneTurn_iff hE (by norm_num) _).2
    ⟨Manifold.OrientedFrameBundle.frameOfMatrix p G, ContinuousMap.ext fun z => ?_⟩,
    hLΦ ▸ ⟨⟨⟨fun x => Φ (Matrix.rotationLoop i j hij x.2 * η x.1),
      Φ.continuous.comp (((Matrix.rotationLoop i j hij).continuous.comp continuous_snd).mul
        (η.continuous.comp continuous_fst))⟩,
      fun z => by
        show Φ (Matrix.rotationLoop i j hij z * η 0) = _
        rw [η.source, mul_one]
        rfl,
      fun z => by
        show Φ (Matrix.rotationLoop i j hij z * η 1) = _
        rw [η.target]
        rfl⟩⟩⟩
  show e (Manifold.OrientedFrameBundle.frameOfMatrix p
    (Matrix.rotationLoop i j hij z * G)) = e _
  refine congrArg e ?_
  rw [← Manifold.OrientedFrameBundle.frameOfMatrix_rotationLoop]
  refine Manifold.OrientedFrameBundle.eq_of_forall_vec_eq _ _ rfl fun k => ?_
  let v0 : Fin (finrank ℝ E) → E := fun m => Manifold.OrientedFrameBundle.vec p m
  have h1 : ∀ (A : ↥(Matrix.DetPos (Fin (finrank ℝ E)))),
      (Manifold.OrientedFrameBundle.vec
        (Manifold.OrientedFrameBundle.frameOfMatrix
          (Manifold.OrientedFrameBundle.frameOfMatrix p G) A) k : E) =
        Manifold.OrientedFrameBundle.vec
          (Manifold.OrientedFrameBundle.frameOfMatrix p (G * A)) k := fun A => by
    change ∑ l, A.1 l k • (∑ m, G.1 m l • v0 m) = ∑ m, (G.1 * A.1) m k • v0 m
    simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by rw [mul_comm]
  rw [h1]
  exact congrArg (fun A => (Manifold.OrientedFrameBundle.vec
    (Manifold.OrientedFrameBundle.frameOfMatrix p A) k : E)) (Subtype.ext (hconj (z : ℂ)))

/-- **A class killing the turns comes from the set.**  On a path connected set a class
modulo two on the frames which is zero on every turn is a class of the set at the feet. -/
theorem exists_eq_comp_foot [PathConnectedSpace ↥S] (p₀ : ↥(framesOn o S))
    (d : singularHomology 1 ↥(framesOn o S) →+ ZMod 2)
    (hd : ∀ γ : C(Circle, ↥(framesOn o S)),
      IsPlaneTurn ((frameIncl o S).comp γ) → d (closedCurveClass γ) = 0) :
    ∃ δ : singularHomology 1 ↥S →+ ZMod 2,
      ∀ γ, d (closedCurveClass γ) = δ (closedCurveClass ((footOn o S).comp γ)) := by
  have := pathConnectedSpace_framesOn hE p₀
  let e := Manifold.OrientedFrameBundle.otherHomeomorph (o := o) hE
  have hfib : ∀ A, Canon.PositiveFrames.foot o.toOther 4
      (e (Manifold.OrientedFrameBundle.frameOfMatrix (e.symm p₀.1) A)) ∈ S := fun A => by
    rw [← proj_otherHomeomorph_symm hE]
    show Manifold.OrientedFrameBundle.proj (e.symm (e _)) ∈ S
    rw [e.symm_apply_apply]
    exact p₀.2
  let Φ : C(↥(Matrix.DetPos (Fin (finrank ℝ E))), ↥(framesOn o S)) :=
    ⟨fun A => ⟨e (Manifold.OrientedFrameBundle.frameOfMatrix (e.symm p₀.1) A), hfib A⟩,
      (e.continuous.comp
        (Manifold.OrientedFrameBundle.frameOfMatrix (e.symm p₀.1)).continuous).subtype_mk _⟩
  have hΦ1 : Φ 1 = p₀ := Subtype.ext (by
    show e (Manifold.OrientedFrameBundle.frameOfMatrix (e.symm p₀.1) 1) = p₀.1
    rw [Manifold.OrientedFrameBundle.frameOfMatrix_one, e.apply_symm_apply])
  have hrot : ∀ i j (hij : i ≠ j),
      d (closedCurveClass (Φ.comp (Matrix.rotationLoop i j hij))) = 0 := fun i j hij => by
    obtain ⟨γ, hγ, hhom⟩ := exists_homotopic_isPlaneTurn hE (e.symm p₀.1) p₀.2 hij
      (Φ.comp (Matrix.rotationLoop i j hij)) fun z => congrArg e
        (Manifold.OrientedFrameBundle.frameOfMatrix_rotationLoop _ i j hij z)
    rw [closedCurveClass_eq_of_homotopic hhom, hd γ hγ]
  let ξ := Canon.signHom p₀ d
  have hker : (FundamentalGroup.map (footOn o S) p₀).ker ≤ ξ.ker := fun g hg => by
    obtain ⟨ℓ, hℓ, rfl⟩ := FundamentalGroup.exists_path_fiber_of_map_eq_one (footOn o S)
      (exists_transport_framesOn hE) p₀ g hg
    let ℓ' : Path (e.symm p₀.1) (e.symm p₀.1) :=
      ℓ.map (f := fun p => e.symm p.1) (e.symm.continuous.comp continuous_subtype_val)
    obtain ⟨μ, hμ⟩ := Manifold.OrientedFrameBundle.exists_path_frameOfMatrix_eq (e.symm p₀.1) ℓ'
      fun t => congrArg Subtype.val (hℓ t)
    have hℓμ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) =
        FundamentalGroup.mapOfEq Φ hΦ1
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) := by
      rw [FundamentalGroup.mapOfEq_apply]
      change Path.Homotopic.Quotient.mk ℓ = (Path.Homotopic.Quotient.map
        (Path.Homotopic.Quotient.mk μ) Φ).cast _ _
      rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
      congr 1
      refine Path.ext (funext fun t => Subtype.ext ?_)
      show (ℓ t).1 = e (Manifold.OrientedFrameBundle.frameOfMatrix _ (μ t))
      rw [hμ t]
      exact (e.apply_symm_apply _).symm
    rw [MonoidHom.mem_ker, hℓμ]
    have hgen : (ξ.comp (FundamentalGroup.mapOfEq Φ hΦ1)) = 1 := by
      refine MonoidHom.eq_of_eqOn_top ?_
      rw [← Matrix.DetPos.closure_rotationClass]
      refine MonoidHom.eqOn_closure ?_
      rintro _ ⟨q, rfl⟩
      have hrep : FundamentalGroup.RepresentsLoop
          (FundamentalGroup.mapOfEq Φ hΦ1 (Matrix.rotationClass q.1.1 q.1.2 q.2))
          (Φ.comp (Matrix.rotationLoop q.1.1 q.1.2 q.2)) := by
        have h0 : p₀ = Φ.comp (Matrix.rotationLoop q.1.1 q.1.2 q.2) 1 :=
          hΦ1.symm.trans (congrArg Φ (Matrix.rotationLoop_one _ _ _).symm)
        convert FundamentalGroup.representsLoop_cast_circleLoop
          (Φ.comp (Matrix.rotationLoop q.1.1 q.1.2 q.2)) h0 using 1
        rw [FundamentalGroup.mapOfEq_apply]
        change (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk _) Φ).cast _ _ =
          Path.Homotopic.Quotient.mk _
        rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
        rfl
      show ξ _ = 1
      rw [Canon.signHom_apply, ← Canon.closedCurveClass_eq_loopClassHom hrep, hrot]
      simp
    exact DFunLike.congr_fun hgen _
  let ξ' : FundamentalGroup ↥S (footOn o S p₀) →* ℤˣ :=
    (FundamentalGroup.map (footOn o S) p₀).liftOfSurjective (surjective_map_footOn hE p₀) ⟨ξ, hker⟩
  refine ⟨Canon.parityHom _ ξ', fun γ => ?_⟩
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop p₀ γ
  rw [Canon.closedCurveClass_eq_loopClassHom hg,
    Canon.closedCurveClass_eq_loopClassHom (hg.map (footOn o S)),
    Canon.parityHom_loopClassHom]
  show _ = Canon.signEquiv (Additive.ofMul (ξ' (FundamentalGroup.map (footOn o S) p₀ g)))
  rw [show ξ' (FundamentalGroup.map (footOn o S) p₀ g) = ξ g from
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _, Canon.signHom_apply, ofMul_toMul,
    AddEquiv.apply_symm_apply]

/-- Two classes odd on turns differ by a class of the set at the feet. -/
theorem IsTurnOdd.exists_sub [PathConnectedSpace ↥S] (p₀ : ↥(framesOn o S))
    {u v : singularHomology 1 ↥(framesOn o S) →+ ZMod 2} (hu : IsTurnOdd u) (hv : IsTurnOdd v) :
    ∃ δ : singularHomology 1 ↥S →+ ZMod 2, ∀ γ, v (closedCurveClass γ) =
      u (closedCurveClass γ) + δ (closedCurveClass ((footOn o S).comp γ)) := by
  obtain ⟨δ, hδ⟩ := exists_eq_comp_foot hE p₀ (v - u) fun γ hγ => by
    rw [AddMonoidHom.sub_apply, hv γ hγ, hu γ hγ, sub_self]
  exact ⟨δ, fun γ => by rw [← hδ γ, AddMonoidHom.sub_apply, add_sub_cancel]⟩

omit hE in
/-- A class of the set twists a class odd on turns. -/
theorem IsTurnOdd.twist {u : singularHomology 1 ↥(framesOn o S) →+ ZMod 2} (hu : IsTurnOdd u)
    (δ : singularHomology 1 ↥S →+ ZMod 2) :
    IsTurnOdd (u + δ.comp (singularHomologyMap 1 (footOn o S))) := fun γ hγ => by
  obtain ⟨x, hx⟩ := hγ.foot_const
  have h : (footOn o S).comp γ = ContinuousMap.const Circle (footOn o S (γ 1)) :=
    ContinuousMap.ext fun z => Subtype.ext ((DFunLike.congr_fun hx z).trans
      (DFunLike.congr_fun hx 1).symm)
  rw [AddMonoidHom.add_apply, hu γ hγ, AddMonoidHom.comp_apply,
    singularHomologyMap_closedCurveClass, h, closedCurveClass_const, map_zero, add_zero]

/-- On a set with no first homology modulo two at most one class is odd on turns. -/
theorem IsTurnOdd.eq_of_subsingleton [PathConnectedSpace ↥S]
    (p₀ : ↥(framesOn o S)) (h : ∀ δ : singularHomology 1 ↥S →+ ZMod 2, δ = 0)
    {u v : singularHomology 1 ↥(framesOn o S) →+ ZMod 2} (hu : IsTurnOdd u) (hv : IsTurnOdd v) :
    u = v := by
  obtain ⟨δ, hδ⟩ := hu.exists_sub hE p₀ hv
  refine addMonoidHom_ext_closedCurveClass fun γ => ?_
  rw [hδ γ, h δ, AddMonoidHom.zero_apply, add_zero]

/-- **Gluing.**  Classes odd on turns over two open sets with path connected overlap, equal on the
overlap, give one over the union. -/
theorem exists_isTurnOdd_union (hA : IsOpen A) (hB : IsOpen B) [PathConnectedSpace ↥(A ∩ B : Set M)]
    (p₀ : ↥(framesOn o (A ∩ B)))
    {u : singularHomology 1 ↥(framesOn o A) →+ ZMod 2}
    {v : singularHomology 1 ↥(framesOn o B) →+ ZMod 2} (hu : IsTurnOdd u) (hv : IsTurnOdd v)
    (h : ∀ γ : C(Circle, ↥(framesOn o (A ∩ B))),
      u (closedCurveClass
          ((ContinuousMap.inclusion (preimage_mono inter_subset_left)).comp γ)) =
        v (closedCurveClass
          ((ContinuousMap.inclusion (preimage_mono inter_subset_right)).comp γ))) :
    ∃ w : singularHomology 1 ↥(framesOn o (A ∪ B)) →+ ZMod 2, IsTurnOdd w ∧
      Canon.restrictHom (preimage_mono subset_union_left) w = u ∧
      Canon.restrictHom (preimage_mono subset_union_right) w = v := by
  have hconn : IsPathConnected (framesOn o A ∩ framesOn o B) :=
    isPathConnected_iff_pathConnectedSpace.2 (pathConnectedSpace_framesOn hE p₀)
  obtain ⟨w, ⟨hwA, hwB⟩, -⟩ := existsUnique_hom_union
    (hA.preimage (Canon.PositiveFrames.foot o.toOther 4).continuous)
    (hB.preimage (Canon.PositiveFrames.foot o.toOther 4).continuous)
    (preimage_union (f := Canon.PositiveFrames.foot o.toOther 4)).symm hconn u v
    (addMonoidHom_ext_closedCurveClass fun γ => by
      rw [restrictHom_closedCurveClass, restrictHom_closedCurveClass]
      exact h γ)
  refine ⟨w, fun γ hγ => ?_, hwA, hwB⟩
  obtain ⟨x, hx⟩ := hγ.foot_const
  have hxz : ∀ z, Canon.PositiveFrames.foot o.toOther 4 (γ z).1 = x := DFunLike.congr_fun hx
  have hx1 : x ∈ A ∪ B := by
    rw [← hxz 1]
    exact (γ 1).2
  rcases hx1 with hxA | hxB
  · let γ' : C(Circle, ↥(framesOn o A)) := ⟨fun z => ⟨(γ z).1,
      by show Canon.PositiveFrames.foot o.toOther 4 (γ z).1 ∈ A
         rw [hxz z]; exact hxA⟩, by fun_prop⟩
    rw [← hu γ' hγ, ← hwA, restrictHom_closedCurveClass]
    rfl
  · let γ' : C(Circle, ↥(framesOn o B)) := ⟨fun z => ⟨(γ z).1,
      by show Canon.PositiveFrames.foot o.toOther 4 (γ z).1 ∈ B
         rw [hxz z]; exact hxB⟩, by fun_prop⟩
    rw [← hv γ' hγ, ← hwB, restrictHom_closedCurveClass]
    rfl

end Lifting

end HandleCalculus.Wall
