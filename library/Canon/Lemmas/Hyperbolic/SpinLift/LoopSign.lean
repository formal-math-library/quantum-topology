/-
The sign of a spin structure on a closed path of frames.
-/
import Canon.Manifold.SpinStructure
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.Manifold.FrameBundleConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The value of a spin structure on a loop of frames

A spin structure at a base frame `p₀` has a value on a closed path of frames at any frame `p`:
the loop is carried to `p₀` along a path, and the value does not depend on that path.

* `Manifold.SpinStructureB.loopSign σ F`: the value.
* `Manifold.SpinStructureB.loopSign_trans`: it is multiplicative.
* `Manifold.SpinStructureB.loopSign_eq_of_square`: it is unchanged by free homotopies.
* `Manifold.SpinStructureB.loopSign_circleLoop_rotationLoop`: it is `-1` on rotation loops.
-/

open scoped Manifold
open Module FundamentalGroup CategoryTheory

noncomputable section

namespace Manifold

namespace SpinStructureB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [ConnectedSpace M]
  {o : Orientation I M} {p₀ : OrientedFrameBundle o}

/-- The value of the spin structure `σ` on the closed path of frames `F`. -/
def loopSign (σ : SpinStructureB o p₀) {p : OrientedFrameBundle o} (F : Path p p) : ℤˣ :=
  σ.1 (fundamentalGroupMulEquivOfPath (OrientedFrameBundle.joined p p₀).somePath
    (fromPath (Path.Homotopic.Quotient.mk F)))

/-- The value is computed along any path to the base frame. -/
theorem loopSign_eq (σ : SpinStructureB o p₀) {p : OrientedFrameBundle o} (F : Path p p)
    (h : Path p p₀) :
    loopSign σ F = σ.1 (fundamentalGroupMulEquivOfPath h
      (fromPath (Path.Homotopic.Quotient.mk F))) :=
  monoidHom_mulEquivOfPath_eq σ.1 _ _ _

/-- Homotopic closed paths have the same value. -/
theorem loopSign_congr (σ : SpinStructureB o p₀) {p : OrientedFrameBundle o} {F G : Path p p}
    (h : Path.Homotopic F G) : loopSign σ F = loopSign σ G :=
  congrArg (fun c => σ.1 (fundamentalGroupMulEquivOfPath
    (OrientedFrameBundle.joined p p₀).somePath (fromPath c))) (Quotient.sound h)

/-- The value is multiplicative for the composition of closed paths. -/
theorem loopSign_trans (σ : SpinStructureB o p₀) {p : OrientedFrameBundle o} (F G : Path p p) :
    loopSign σ (F.trans G) = loopSign σ F * loopSign σ G := by
  have h : fromPath (Path.Homotopic.Quotient.mk (F.trans G)) =
      fromPath (Path.Homotopic.Quotient.mk G) * fromPath (Path.Homotopic.Quotient.mk F) :=
    (Path.Homotopic.Quotient.mk_trans F G).trans (mul_def).symm
  rw [loopSign, h, map_mul, map_mul, mul_comm]
  rfl

/-- The constant loop has the value one. -/
theorem loopSign_refl (σ : SpinStructureB o p₀) (p : OrientedFrameBundle o) :
    loopSign σ (Path.refl p) = 1 := by
  have h : fromPath (Path.Homotopic.Quotient.mk (Path.refl p)) =
      (1 : FundamentalGroup (OrientedFrameBundle o) p) := rfl
  rw [loopSign, h, map_one, map_one]

/-- The value does not depend on how the end points of a closed path are named. -/
theorem loopSign_cast (σ : SpinStructureB o p₀) {p p' : OrientedFrameBundle o} (F : Path p p)
    (h : p' = p) : loopSign σ (F.cast h h) = loopSign σ F := by
  subst h
  rfl

/-- Two closed paths that are the ends of a family of closed paths, continuous in both
variables, have the same value. -/
theorem loopSign_eq_of_square (σ : SpinStructureB o p₀) {p p' : OrientedFrameBundle o}
    (F : Path p p) (G : Path p' p') (r : Path p p')
    (K : C(unitInterval × unitInterval, OrientedFrameBundle o))
    (hF : ∀ t, K (0, t) = F t) (hG : ∀ t, K (1, t) = G t) (h0 : ∀ s, K (s, 0) = r s)
    (h1 : ∀ s, K (s, 1) = r s) : loopSign σ F = loopSign σ G := by
  have hI : SimplyConnectedSpace (unitInterval × unitInterval) := by
    have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    infer_instance
  let left : Path ((0 : unitInterval), (0 : unitInterval))
      ((0 : unitInterval), (1 : unitInterval)) :=
    ⟨⟨fun t => (0, t), continuous_const.prodMk continuous_id⟩, rfl, rfl⟩
  let top : Path ((0 : unitInterval), (1 : unitInterval))
      ((1 : unitInterval), (1 : unitInterval)) :=
    ⟨⟨fun s => (s, 1), continuous_id.prodMk continuous_const⟩, rfl, rfl⟩
  let bottom : Path ((0 : unitInterval), (0 : unitInterval))
      ((1 : unitInterval), (0 : unitInterval)) :=
    ⟨⟨fun s => (s, 0), continuous_id.prodMk continuous_const⟩, rfl, rfl⟩
  let right : Path ((1 : unitInterval), (0 : unitInterval))
      ((1 : unitInterval), (1 : unitInterval)) :=
    ⟨⟨fun t => (1, t), continuous_const.prodMk continuous_id⟩, rfl, rfl⟩
  have hsq : Path.Homotopic (left.trans top) (bottom.trans right) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have hp : p = K (0, 0) := by rw [hF, F.source]
  have hp' : p' = K (1, 1) := by rw [hG, G.target]
  subst hp hp'
  have hmap := hsq.map K
  have eL : (left.trans top).map K.continuous = F.trans r := by
    refine Path.ext (funext fun t => ?_)
    simp only [Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs with ht
    · exact hF _
    · exact h1 _
  have eR : (bottom.trans right).map K.continuous = r.trans G := by
    refine Path.ext (funext fun t => ?_)
    simp only [Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs with ht
    · exact h0 _
    · exact hG _
  have key : Path.Homotopic (F.trans r) (r.trans G) := by
    rw [← eL, ← eR]
    exact hmap
  have key' : (Path.Homotopic.Quotient.mk F).trans (Path.Homotopic.Quotient.mk r) =
      (Path.Homotopic.Quotient.mk r).trans (Path.Homotopic.Quotient.mk G) := by
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
    exact Quotient.sound key
  let h' : Path (K (1, 1)) p₀ := (OrientedFrameBundle.joined (K (1, 1)) p₀).somePath
  rw [loopSign_eq σ F (r.trans h'), loopSign_eq σ G h']
  refine congrArg σ.1 ?_
  rw [fundamentalGroupMulEquivOfPath_eq_comp, fundamentalGroupMulEquivOfPath_eq_comp]
  set R : FundamentalGroupoid.mk (K (0, 0)) ⟶ FundamentalGroupoid.mk (K (1, 1)) :=
    Path.Homotopic.Quotient.mk r
  set A : FundamentalGroupoid.mk (K (0, 0)) ⟶ FundamentalGroupoid.mk (K (0, 0)) :=
    Path.Homotopic.Quotient.mk F
  set B : FundamentalGroupoid.mk (K (1, 1)) ⟶ FundamentalGroupoid.mk (K (1, 1)) :=
    Path.Homotopic.Quotient.mk G
  set K' : FundamentalGroupoid.mk (K (1, 1)) ⟶ FundamentalGroupoid.mk p₀ :=
    Path.Homotopic.Quotient.mk h'
  show Groupoid.inv (R ≫ K') ≫ A ≫ R ≫ K' = Groupoid.inv K' ≫ B ≫ K'
  have hAR : A ≫ R = R ≫ B := key'
  rw [Groupoid.inv_eq_inv, Groupoid.inv_eq_inv, CategoryTheory.IsIso.inv_comp]
  simp only [CategoryTheory.Category.assoc]
  rw [← CategoryTheory.Category.assoc A R K', hAR, CategoryTheory.Category.assoc,
    CategoryTheory.IsIso.inv_hom_id_assoc]

/-- The value on a rotation loop is `-1`. -/
theorem loopSign_circleLoop_rotationLoop (σ : SpinStructureB o p₀) (p : OrientedFrameBundle o)
    (i j : Fin (finrank ℝ E)) (h : i ≠ j) :
    loopSign σ (circleLoop (OrientedFrameBundle.rotationLoop p i j h)) = -1 :=
  σ.2 p i j h _ ((representsLoop_mulEquivOfPath_iff _).2 (representsLoop_circleClass _))

/-- The value of a twisted spin structure is multiplied by the value of the class on the
projection of the closed path. -/
theorem loopSign_twist (α : FundamentalGroup M (OrientedFrameBundle.proj p₀) →* ℤˣ)
    (σ : SpinStructureB o p₀) {p : OrientedFrameBundle o} (F : Path p p) (h : Path p p₀) :
    loopSign (twist α σ) F = loopSign σ F *
      α (FundamentalGroup.map OrientedFrameBundle.proj p₀
        (fundamentalGroupMulEquivOfPath h (fromPath (Path.Homotopic.Quotient.mk F)))) := by
  rw [loopSign_eq _ F h, loopSign_eq σ F h]
  rfl

end SpinStructureB

end Manifold
