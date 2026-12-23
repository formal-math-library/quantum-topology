import Canon.Lemmas.HigherFusion.Ribbon.Framings.FromStraight
import Canon.Lemmas.HigherFusion.Ribbon.Framings.Parts
import Canon.Lemmas.HigherFusion.Ribbon.Framings.TransportedFrames

/-!
# Straightened frames as lifts of the tangent functor

Straightened frames of a family of constructible bundles with a solid framing are a lift of the
tangent functor with a straightening that gives the solid framing.

## Main results

* `HigherFusion.WalledBundle.FrameData.IsStraight.isStraightening`
* `HigherFusion.WalledBundle.TangentLift.isStraight`
* `HigherFusion.WalledBundle.Chain.TangentLift.ext_of_eqOn`: lifts along a chain of isomorphisms are
  determined by their frames, by that of the first bundle and by the isomorphisms to it.
-/

open Set
open scoped Matrix

noncomputable section

namespace HigherFusion.WalledBundle

open ParameterSpace (cube IsSmooth)
open Region (face lower)

variable {P Q : ParameterSpace} {n q : ℕ} {B : WalledBundle P n} {G : B.SolidFraming}
  {D : B.FrameData}

namespace FrameData.IsStraight

/-- The lift of the tangent functor given by straightened frames. -/
def lift (hD : D.IsStraight G univ) : B.TangentLift where
  frame j := (B.unzip j).space.indicator (D.frame j)
  homotopy i j h := {w ∈ (B.unzip j).space | w.2.2 ∈ face i j}.indicator (D.homotopy i j h)
  isFraming j :=
    { continuousOn := ((hD.continuousOn_frame j).mono fun w hw => ⟨hw, trivial⟩).congr fun w hw =>
        indicator_of_mem hw _
      injOn := fun w hw => by
        rw [indicator_of_mem hw]
        exact hD.injOn_frame j w hw trivial
      eq_zero := fun w hw => indicator_of_notMem hw _ }
  isFrameHomotopy i j h := by
    have hi {w : (P.prod (cube j)).Points (B.unzip j).dim} (hw : w ∈ (B.unzip j).space)
        (hf : w.2.2 ∈ face i j) : {w ∈ (B.unzip j).space | w.2.2 ∈ face i j}.indicator
          (D.homotopy i j h) w = D.homotopy i j h w :=
      indicator_of_mem (s := {w ∈ (B.unzip j).space | w.2.2 ∈ face i j}) ⟨hw, hf⟩ _
    refine ⟨fun w hw => indicator_of_notMem (s := {w ∈ (B.unzip j).space | w.2.2 ∈ face i j}) hw _,
      ((hD.continuousOn_homotopy i j h).mono fun z hz => ⟨⟨hz.1.1, trivial, hz.1.2⟩, hz.2⟩).congr
        fun z hz => congrFun (hi hz.1.1 hz.1.2) z.2, fun w hw hf => ?_, fun w hw hf t ht => ?_,
      fun w hw hf => ?_⟩
    · obtain ⟨L, hL, -⟩ := (B.isLinkMap i j h).submersion w hw hf
      refine ⟨L, hL, fun v hv => ?_⟩
      rw [hi hw hf]
      exact (congrArg (· *ᵥ L v) (indicator_of_mem ((B.isLinkMap i j h).mapsTo w hw hf) _)).trans
        ((hD.homotopy_zero i j h (w, v) ⟨hw, hv⟩ trivial hf L hL).trans (congrArg (fun A =>
          D.homotopy i j h w 0 *ᵥ (A *ᵥ v)) (indicator_of_mem hw (D.frame j)).symm))
    · rw [hi hw hf]
      exact hD.det_homotopy_pos i j h w hw trivial hf t ht
    · rw [hi hw hf]
      exact hD.homotopy_one i j h w hw trivial hf
  refl j w hw t := by
    rw [indicator_of_mem]
    · exact hD.homotopy_refl j w hw trivial t
    · exact ⟨hw, mem_overCube hw, fun h => absurd h (lt_irrefl _)⟩
  trans i j k h h' w hw hi hj t := by
    rw [indicator_of_mem, indicator_of_mem, indicator_of_mem]
    · exact hD.homotopy_trans i j k h h' w hw trivial hi hj t
    · exact ⟨hw, hi⟩
    · exact ⟨hw, hj⟩
    · exact ⟨(B.isLinkMap j k h').mapsTo w hw hj, Region.lower_mem_face h' hi⟩

/-- The paths to the identity straighten it. -/
theorem isStraightening (hD : D.IsStraight G univ) :
    hD.lift.framed.IsStraightening fun j => (B.unzip j).space.indicator (D.straight j) := by
  have hs {j : Fin (n + 1)} {w : (P.prod (cube j)).Points (B.unzip j).dim}
      (hw : w ∈ (B.unzip j).space) :
      (B.unzip j).space.indicator (D.straight j) w = D.straight j w := indicator_of_mem hw _
  have hf {j : Fin (n + 1)} {w : (P.prod (cube j)).Points (B.unzip j).dim}
      (hw : w ∈ (B.unzip j).space) : (B.unzip j).space.indicator (D.frame j) w = D.frame j w :=
    indicator_of_mem hw _
  refine ⟨fun j w hw => indicator_of_notMem hw _, fun j => ?_, fun j w hw => ?_,
    fun j w hw t ht => ?_, fun j w hw ho => ?_, fun i j h w hw hi t => ?_⟩
  · exact ((hD.continuousOn_straight j).mono fun z hz => ⟨⟨hz.1, trivial⟩, hz.2⟩).congr fun z hz =>
      congrFun (hs hz.1) z.2
  · exact (congrFun (hs hw) 1).trans (hD.straight_one j w hw trivial)
  · exact (congrArg Matrix.det (congrFun (hs hw) t)).symm ▸ hD.det_straight_pos j w hw trivial t ht
  · have hT : (B.unzip j).tangent w ⊆ tangentConeAt ℝ {y | (y, w.2) ∈ (B.unzip j).space} w.1 :=
      tangentConeAt_mono fun y hy => hy.1
    refine (G.injOn j w hw ho).congr fun v hv => ?_
    rw [hs hw]
    exact (hD.straight_zero j (w, v) ⟨hw, hT hv⟩ trivial).symm.trans (congrArg (fun A =>
      D.straight j w 0 *ᵥ (A *ᵥ v)) (hf hw).symm)
  · have hl := (B.isLinkMap i j h).mapsTo w hw hi
    refine (congrArg₂ (· * ·) (congrFun (hs hl) t) (congrFun (indicator_of_mem
      (s := {w ∈ (B.unzip j).space | w.2.2 ∈ face i j}) ⟨hw, hi⟩ _) t)).trans ?_
    exact (hD.straight_link i j h w hw trivial hi t).trans (congrFun (hs hw) t).symm

/-- The solid framing that they give is the given one. -/
theorem solidFraming_isStraightening (hD : D.IsStraight G univ) :
    hD.isStraightening.solidFraming = G := by
  refine SolidFraming.ext (funext fun j => funext fun x => ?_)
  by_cases hx : x ∈ (B.unzip j).tangents
  · refine (FramedFamily.tangentMap_of_mem (W := hD.lift.framed.unzip j)
      (a := fun w => (B.unzip j).space.indicator (D.straight j) w 0) hx).trans ?_
    exact (congrArg₂ (fun A v => A *ᵥ v) (congrFun (indicator_of_mem hx.1 (D.straight j)) 0)
      (congrArg (· *ᵥ x.2) (indicator_of_mem hx.1 (D.frame j)))).trans
        (hD.straight_zero j x hx trivial)
  · exact (hD.isStraightening.solidFraming.isTangentMap j).eq_zero x hx |>.trans
      ((G.isTangentMap j).eq_zero x hx).symm

end FrameData.IsStraight

/-- A lift of the tangent functor with a straightening consists of straightened frames. -/
theorem TangentLift.isStraight (τ : B.TangentLift) {K : ∀ j : Fin (n + 1),
    (P.prod (cube j)).Points (B.unzip j).dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}
    (hK : τ.framed.IsStraightening K) :
    (FrameData.mk τ.frame τ.homotopy K).IsStraight hK.solidFraming univ where
  continuousOn_frame j := (τ.isFraming j).continuousOn.mono fun w hw => hw.1
  injOn_frame j w hw _ := (τ.isFraming j).injOn w hw
  continuousOn_homotopy i j h := (τ.isFrameHomotopy i j h).continuousOn.mono fun z hz =>
    ⟨⟨hz.1.1, hz.1.2.2⟩, hz.2⟩
  homotopy_zero i j h x hx _ hi L hL := by
    obtain ⟨L', hL', hLF⟩ := (τ.isFrameHomotopy i j h).hasFDerivWithinAt x.1 hx.1 hi
    exact (congrArg _ (hL.unique_on hL' hx.2)).trans (hLF x.2 hx.2)
  homotopy_one i j h w hw _ hi := (τ.isFrameHomotopy i j h).frame_one w hw hi
  det_homotopy_pos i j h w hw _ hi := (τ.isFrameHomotopy i j h).det_pos w hw hi
  homotopy_refl j w hw _ := τ.refl j w hw
  homotopy_trans i j k h h' w hw _ := τ.trans i j k h h' w hw
  continuousOn_straight j := (hK.continuousOn j).mono fun z hz => ⟨hz.1.1, hz.2⟩
  straight_zero j x hx _ := (FramedFamily.tangentMap_of_mem (W := τ.framed.unzip j)
    (a := fun w => K j w 0) hx).symm
  straight_one j w hw _ := hK.apply_one j w hw
  det_straight_pos j w hw _ := hK.det_pos j w hw
  straight_link i j h w hw _ := hK.link i j h w hw

namespace Chain.TangentLift

variable {c : Chain P q n}

/-- The homotopies of frames of the isomorphisms are invertible. -/
theorem isUnit_homotopy (σ : c.TangentLift) {a b : Fin (q + 1)} {j : Fin (n + 1)}
    {w : (P.prod (cube j)).Points ((c.bundle a).unzip j).dim}
    (hw : w ∈ ((c.bundle a).unzip j).space) (t : unitInterval) : IsUnit (σ.homotopy a b j w t) :=
  .of_mul_eq_one_right _ ((σ.trans a b a j w hw t).trans (σ.refl a j w hw t))

/-- A lift along a chain of isomorphisms is determined by its frames, by the lift of the first
bundle and by the homotopies of frames of the isomorphisms to it. -/
theorem ext_of_eqOn {σ σ' : c.TangentLift}
    (h₁ : ∀ a j, ∀ w ∈ ((c.bundle a).unzip j).space, (σ.lift a).frame j w = (σ'.lift a).frame j w)
    (h₂ : ∀ a j, ∀ w ∈ ((c.bundle a).unzip j).space, σ.homotopy a 0 j w = σ'.homotopy a 0 j w)
    (h₃ : ∀ (i j : Fin (n + 1)) (h : i ≤ j), ∀ w ∈ ((c.bundle 0).unzip j).space,
      w.2.2 ∈ face i j → (σ.lift 0).homotopy i j h w = (σ'.lift 0).homotopy i j h w) :
    σ = σ' := by
  have hm {a b : Fin (q + 1)} {j : Fin (n + 1)}
      {w : (P.prod (cube j)).Points ((c.bundle a).unzip j).dim}
      (hw : w ∈ ((c.bundle a).unzip j).space) :
      (c.iso a b j w, w.2) ∈ ((c.bundle b).unzip j).space :=
    (c.isSmoothMap a b j).mapsTo w hw (mem_overCube hw)
  have hI (a b : Fin (q + 1)) (j : Fin (n + 1)) : σ.homotopy a b j = σ'.homotopy a b j := by
    funext w
    by_cases hw : w ∈ ((c.bundle a).unzip j).space
    · funext t
      refine (σ.isUnit_homotopy (b := 0) (hm (b := b) hw) t).mul_left_cancel ?_
      rw [σ.trans a b 0 j w hw t, h₂ a j w hw, h₂ b j _ (hm hw), σ'.trans a b 0 j w hw t]
    · exact ((σ.isFrameHomotopy a b j).eq_zero w fun h => hw h.1).trans
        ((σ'.isFrameHomotopy a b j).eq_zero w fun h => hw h.1).symm
  refine TangentLift.ext (funext fun a => WalledBundle.TangentLift.ext (funext fun j => funext fun w
    => ?_) (funext fun i => funext fun j => funext fun h => funext fun w => ?_))
      (funext fun a => funext fun b => funext fun j => hI a b j)
  · by_cases hw : w ∈ ((c.bundle a).unzip j).space
    · exact h₁ a j w hw
    · exact (((σ.lift a).isFraming j).eq_zero w hw).trans
        (((σ'.lift a).isFraming j).eq_zero w hw).symm
  · by_cases hw : w ∈ ((c.bundle a).unzip j).space ∧ w.2.2 ∈ face i j
    · funext t
      have hl : ((c.bundle a).link i j h w, w.2.1, lower h w.2.2) ∈ ((c.bundle a).unzip i).space :=
        ((c.bundle a).isLinkMap i j h).mapsTo w hw.1 hw.2
      refine (σ.isUnit_homotopy (b := 0) hl t).mul_left_cancel ?_
      rw [← σ.link a 0 i j h w hw.1 hw.2 t, h₃ i j h _ (hm hw.1) hw.2, hI,
        σ'.link a 0 i j h w hw.1 hw.2 t, hI]
    · exact (((σ.lift a).isFrameHomotopy i j h).eq_zero w hw).trans
        (((σ'.lift a).isFrameHomotopy i j h).eq_zero w hw).symm

end Chain.TangentLift

end HigherFusion.WalledBundle

end
