/-
Frames over a set of a four-manifold whose closed curves are contractible.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.FrameCurves
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.BoundingTurn

/-!
# Frames over contractible closed curves

Let no turn bound in a connected closed four-manifold, so that its universal covering is spin, and
let every closed curve of a path connected set be contractible in the manifold.  A closed curve of
frames over the set is then contractible among all frames or homotopic to a turn.  This gives a
class modulo two on the frames over the set, which is one on the turns.

## Main results

* `HandleCalculus.Wall.exists_isTurnOdd_nullhomotopic`: the class.
-/

open Set Function Module Canon
open FurtherTheorems.StableTheory (turnBounds_univ)
open scoped Manifold Topology ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {M : ClosedFour}

/-- The tangent spaces have dimension four. -/
private theorem hE : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin

/-- Turns are not contractible if none bounds. -/
theorem not_nullhomotopic_of_isPlaneTurn [ConnectedSpace M.carrier] {x : M.carrier}
    (hx : ¬TurnBounds univ x) {γ : C(Circle, Canon.PositiveFrames M.orientation.toOther 4)}
    (hγ : IsPlaneTurn γ) : ¬γ.Nullhomotopic := fun h => by
  obtain ⟨e, he⟩ := (Manifold.SpinStructureB.isPlaneTurn_iff hE (by norm_num) γ).1 hγ
  let em := Manifold.OrientedFrameBundle.otherHomeomorph (o := M.orientation) hE
  let c := Manifold.OrientedFrameBundle.rotationLoop e ⟨0, by simp⟩ ⟨1, by simp⟩
    (by simp [Fin.ext_iff])
  obtain ⟨y, hy⟩ : c.Nullhomotopic := by
    convert h.comp_right (⟨em.symm, em.symm.continuous⟩ : C(_, _)) using 1
    rw [he]
    exact ContinuousMap.ext fun z => (em.symm_apply_apply _).symm
  obtain ⟨K⟩ := hy.trans (ContinuousMap.homotopic_const_iff.2
    (Manifold.OrientedFrameBundle.joined y e))
  exact hx (turnBounds_univ ⟨e, rfl, K, fun _ => trivial⟩ x)

/-- A homomorphism with one value besides one gives a sign. -/
private theorem exists_sign {G H : Type*} [Group G] [Group H] (φ : G →* H) {s : H} (hss : s * s = 1)
    (hs : s ≠ 1) (h : ∀ g, φ g = 1 ∨ φ g = s) : ∃ ξ : G →* ℤˣ, ∀ g, ξ g = 1 ↔ φ g = 1 := by
  classical
  refine ⟨{ toFun := fun g => if φ g = 1 then 1 else -1
            map_one' := if_pos (map_one _)
            map_mul' := fun x y => ?_ }, fun g => ?_⟩
  · rw [map_mul]
    rcases h x with hx | hx
    · rw [hx, one_mul, if_pos rfl, one_mul]
    rcases h y with hy | hy
    · rw [hy, mul_one, if_pos rfl, mul_one]
    · rw [hx, hy, hss, if_pos rfl, if_neg hs]
      rfl
  · show (if φ g = 1 then (1 : ℤˣ) else -1) = 1 ↔ _
    split_ifs with hg <;> simp [hg]

/-- **A class modulo two of contractible curves.**  If the loops of a path connected space go to one
class of order two besides the trivial one, some class modulo two is zero exactly on the closed
curves that become contractible. -/
theorem exists_hom_nullhomotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] (ι : C(X, Y)) (x : X) {s : FundamentalGroup Y (ι x)} (hss : s * s = 1)
    (hs : s ≠ 1) (h : ∀ g, FundamentalGroup.map ι x g = 1 ∨ FundamentalGroup.map ι x g = s) :
    ∃ w : singularHomology 1 X →+ ZMod 2, ∀ γ : C(Circle, X),
      w (closedCurveClass γ) = 0 ↔ (ι.comp γ).Nullhomotopic := by
  obtain ⟨ξ, hξ⟩ := exists_sign (FundamentalGroup.map ι x) hss hs h
  refine ⟨parityHom x ξ, fun γ => ?_⟩
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop x γ
  rw [closedCurveClass_eq_loopClassHom hg, parityHom_loopClassHom,
    ← (hg.map ι).eq_one_iff_nullhomotopic, ← hξ, EmbeddingLike.map_eq_zero_iff]
  rfl

/-- **The class of contractible frames.**  If no turn bounds in a connected manifold and closed
curves of a path connected set are contractible in it, some class modulo two on the frames over the
set is one on the turns and zero exactly on the closed curves that are contractible among all
frames. -/
theorem exists_isTurnOdd_nullhomotopic [ConnectedSpace M.carrier] {S : Set M.carrier}
    [PathConnectedSpace ↥S] (hS : ∀ γ : C(Circle, ↥S),
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥S, M.carrier)).comp γ).Nullhomotopic)
    {x : M.carrier} (hx : ¬TurnBounds univ x) :
    ∃ w : singularHomology 1 ↥(framesOn M.orientation S) →+ ZMod 2, IsTurnOdd w ∧
      ∀ γ : C(Circle, ↥(framesOn M.orientation S)),
        w (closedCurveClass γ) = 0 ↔ ((frameIncl M.orientation S).comp γ).Nullhomotopic := by
  obtain ⟨y⟩ : Nonempty ↥S := inferInstance
  obtain ⟨q, hq⟩ := Manifold.OrientedFrameBundle.exists_proj_eq M.orientation
    (by rw [hE]; norm_num) y.1
  let em := Manifold.OrientedFrameBundle.otherHomeomorph (o := M.orientation) hE
  have hq' : em q ∈ framesOn M.orientation S := by
    show Canon.PositiveFrames.foot M.orientation.toOther 4 _ ∈ S
    rw [← proj_otherHomeomorph_symm hE, Homeomorph.symm_apply_apply]
    exact mem_of_eq_of_mem hq y.2
  let p₀ : ↥(framesOn M.orientation S) := ⟨em q, hq'⟩
  have := pathConnectedSpace_framesOn hE p₀
  let κ : C(Canon.PositiveFrames M.orientation.toOther 4, ↥(framesOn M.orientation univ)) :=
    ⟨fun p => ⟨p, trivial⟩, continuous_id.subtype_mk _⟩
  let ι := κ.comp (frameIncl M.orientation S)
  obtain ⟨s, hss, ⟨δ, hδ, hs⟩, hgen⟩ := exists_turnClass hE (ι p₀)
  obtain ⟨w, hw⟩ := exists_hom_nullhomotopic ι p₀ hss
    (fun h => not_nullhomotopic_of_isPlaneTurn hx hδ
      ((hs.eq_one_iff_nullhomotopic.1 h).comp_right (frameIncl M.orientation univ)))
    fun g => hgen _ <| by
      obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
      obtain ⟨γ, hγ⟩ := FundamentalGroup.exists_circleMap p
      have hg : FundamentalGroup.RepresentsLoop g γ := by
        have := FundamentalGroup.representsLoop_fromPath p γ hγ
        rwa [hp] at this
      refine ((hg.map ι).map (footOn M.orientation univ)).eq_one_iff_nullhomotopic.2 ?_
      exact (hS ((footOn M.orientation S).comp γ)).comp_right
        (⟨fun p => ⟨p, trivial⟩, continuous_id.subtype_mk _⟩ :
          C(M.carrier, ↥(univ : Set M.carrier)))
  have hval : ∀ γ : C(Circle, ↥(framesOn M.orientation S)),
      w (closedCurveClass γ) = 0 ↔ ((frameIncl M.orientation S).comp γ).Nullhomotopic := fun γ => by
    refine (hw γ).trans ⟨fun h => ?_, fun h => h.comp_right κ⟩
    exact h.comp_right (frameIncl M.orientation univ)
  refine ⟨w, fun γ hγ => ?_, hval⟩
  have h2 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  exact h2 _ fun h0 => not_nullhomotopic_of_isPlaneTurn hx hγ ((hval γ).1 h0)

end HandleCalculus.Wall

end
