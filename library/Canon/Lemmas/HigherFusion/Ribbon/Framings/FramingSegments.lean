import Canon.Lemmas.HigherFusion.Ribbon.Framings.ParallelTransport
import Canon.Lemmas.Topology.FrameMaps

/-!
# Straight segments of framings

Two framings of the spaces of frames of a constructible bundle are joined by a straight segment if
all their convex combinations are injective on the tangent spaces of the strata.

## Main definitions

* `HigherFusion.WalledBundle.IsJoined φ ψ`: the framings are joined by a straight segment.
* `HigherFusion.WalledBundle.segment`: the framing at a time that depends on the parameter.
* `HigherFusion.WalledBundle.SolidFraming.segment`: the same for solid framings.
-/

open Set Topology unitInterval
open VectInj.FrameSpace (Framing)

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)
open Region (face lower)

variable {P : ParameterSpace} {n m : ℕ}

namespace WalledBundle

variable {B : WalledBundle P n}

/-- The parameter of a frame depends continuously on it. -/
theorem TangentFrame.continuous_param :
    Continuous fun y : B.TangentFrame m => y.frame.1.1.2.1 := by
  refine isQuotientMap_image.continuous_iff.2 (continuous_sigma fun j => ?_)
  have h : Continuous fun x : {x : (B.unzip j).TangentFrame m // ∃ y, B.IsImage x y} =>
      x.1.1.1.2.1 := by fun_prop
  refine h.congr fun x => ?_
  obtain ⟨h, hf, hp, -⟩ := isImage_image (B := B) ⟨j, x⟩
  exact (congrArg (fun w => w.2.1) hp).symm

/-- All convex combinations of the framings `φ` and `ψ` are injective. -/
def IsJoined (φ ψ : B.frames.Framing 3) : Prop :=
  ∀ ⦃m : ℕ⦄ (y : B.TangentFrame m) (t : I),
    Function.Injective ((1 - (t : ℝ)) • (φ.map m y).1 + (t : ℝ) • (ψ.map m y).1)

variable {φ ψ : B.frames.Framing 3}

/-- The framing on the straight segment from `φ` to `ψ` at the time `t`, which depends on the
parameter. -/
def segment (h : IsJoined φ ψ) (t : C(P.Point, I)) : B.frames.Framing 3 where
  map m := ⟨fun y => ⟨_, h y (t y.frame.1.1.2.1)⟩, by
    have ht : Continuous fun y : B.TangentFrame m => ((t y.frame.1.1.2.1 : I) : ℝ) :=
      continuous_subtype_val.comp (t.continuous.comp TangentFrame.continuous_param)
    exact (((continuous_const.sub ht).smul (continuous_subtype_val.comp (φ.map m).continuous)).add
      (ht.smul (continuous_subtype_val.comp (ψ.map m).continuous))).subtype_mk _⟩
  map_restrict f y := by
    have h₁ := congrArg Subtype.val (φ.map_restrict f y)
    have h₂ := congrArg Subtype.val (ψ.map_restrict f y)
    exact Subtype.ext (congrArg₂ (fun A A' => (1 - ((t y.frame.1.1.2.1 : I) : ℝ)) • A +
      ((t y.frame.1.1.2.1 : I) : ℝ) • A') h₁ h₂)

theorem segment_apply (h : IsJoined φ ψ) (t : C(P.Point, I)) (y : B.TangentFrame m)
    (u : EuclideanSpace ℝ (Fin m)) : ((segment h t).map m y).1 u =
      (1 - (t y.frame.1.1.2.1 : ℝ)) • (φ.map m y).1 u + (t y.frame.1.1.2.1 : ℝ) • (ψ.map m y).1 u :=
  rfl

/-- At the time `0` this is the framing `φ`. -/
theorem segment_zero (h : IsJoined φ ψ) : segment h 0 = φ :=
  Framing.ext fun m y => Subtype.ext (ContinuousLinearMap.ext fun u =>
    (segment_apply h 0 y u).trans (by simp))

/-- At the time `1` this is the framing `ψ`. -/
theorem segment_one (h : IsJoined φ ψ) : segment h 1 = ψ :=
  Framing.ext fun m y => Subtype.ext (ContinuousLinearMap.ext fun u =>
    (segment_apply h 1 y u).trans (by simp))

namespace SolidFraming

variable {F G : B.SolidFraming}

/-- The solid framing on the straight segment from `F` to `G` at the time `t`, which depends on the
parameter. -/
def segment (h : IsJoined F.toFraming G.toFraming) (t : C(P.Point, I)) : B.SolidFraming where
  map j x := (1 - (t x.1.2.1 : ℝ)) • F.map j x + (t x.1.2.1 : ℝ) • G.map j x
  isTangentMap j :=
    { eq_zero := fun x hx => by
        rw [(F.isTangentMap j).eq_zero x hx, (G.isTangentMap j).eq_zero x hx, smul_zero, smul_zero,
          add_zero]
      continuousOn := by
        have ht : Continuous fun x : (P.prod (cube j)).Points (B.unzip j).dim ×
            (Fin (B.unzip j).dim → ℝ) => (t x.1.2.1 : ℝ) := by fun_prop
        exact ((continuous_const.sub ht).continuousOn.smul (F.isTangentMap j).continuousOn).add
          (ht.continuousOn.smul (G.isTangentMap j).continuousOn)
      exists_matrix := fun w => by
        obtain ⟨A, hA⟩ := (F.isTangentMap j).exists_matrix w
        obtain ⟨A', hA'⟩ := (G.isTangentMap j).exists_matrix w
        refine ⟨(1 - (t w.2.1 : ℝ)) • A + (t w.2.1 : ℝ) • A', fun v hv => ?_⟩
        rw [hA v hv, hA' v hv, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec] }
  injOn j w hw hP v hv v' hv' e := by
    obtain ⟨m, x, rfl, hT⟩ := (B.isManifold j).exists_tangentFrame hw
    obtain ⟨u, rfl⟩ := hT v hv
    obtain ⟨u', rfl⟩ := hT v' hv'
    refine congrArg x.1.2 (h ⟨j, x, hP⟩ (t x.1.1.2.1) ?_)
    have h₁ := F.toFraming_apply ⟨j, x, hP⟩
    have h₂ := G.toFraming_apply ⟨j, x, hP⟩
    have key (u) : ((1 - (t x.1.1.2.1 : ℝ)) • (F.toFraming.map m ⟨j, x, hP⟩).1 +
        (t x.1.1.2.1 : ℝ) • (G.toFraming.map m ⟨j, x, hP⟩).1) u = WithLp.toLp 2
          ((1 - (t x.1.1.2.1 : ℝ)) • F.map j (x.1.1, x.1.2 u) +
            (t x.1.1.2.1 : ℝ) • G.map j (x.1.1, x.1.2 u)) :=
      congrArg₂ (fun a b => (1 - (t x.1.1.2.1 : ℝ)) • a + (t x.1.1.2.1 : ℝ) • b) (h₁ u) (h₂ u)
    exact (key u).trans ((congrArg (WithLp.toLp 2) e).trans (key u').symm)
  link i j h x hx hi L hL := by
    rw [F.link i j h x hx hi L hL, G.link i j h x hx hi L hL]

theorem toFraming_segment (h : IsJoined F.toFraming G.toFraming) (t : C(P.Point, I)) :
    (segment h t).toFraming = WalledBundle.segment h t :=
  Framing.ext fun _ y => Subtype.ext (ContinuousLinearMap.ext fun u =>
    ((segment h t).toFraming_apply y u).trans (congrArg₂ (fun a b =>
      (1 - (t y.frame.1.1.2.1 : ℝ)) • a + (t y.frame.1.1.2.1 : ℝ) • b)
        (F.toFraming_apply y u) (G.toFraming_apply y u)).symm)

end SolidFraming

end WalledBundle

end HigherFusion
