import Canon.Lemmas.HigherFusion.Ribbon.Bun.Charts
import Canon.Lemmas.HigherFusion.Ribbon.Bun.TotalBundle
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.IdentityLinks

/-!
# The standard manifolds with a wall as constructible bundles

The constant family of a standard manifold with a wall is a resolved bundle over the `0`-simplex.
The smooth maps to its total space are those with smooth coordinates.

## Main results

* `HigherFusion.WalledBundle.exists_standardBundle`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)
open Place (position position_mk)
open Region (face lower)

variable {P : ParameterSpace} {m : Set ℝ × Set ℝ}

namespace WalledBundle

/-- The constant family of the standard manifold with the wall `m`. -/
abbrev standardFamily (Q : ParameterSpace) (m : Set ℝ × Set ℝ) : WalledFamily Q where
  dim := 3
  space := {w | w.1 2 ∈ m.1}
  wall := {w | w.1 2 ∈ m.1 ∩ m.2}

/-- The constant family as a resolved bundle. -/
def standardBundle (P : ParameterSpace) (hm : m ∈ wallModels) : WalledBundle P 0 where
  unzip _ := standardFamily _ m
  link _ _ _ := {w | w.1 2 ∈ m.1}.indicator Prod.fst
  isManifold j := ⟨fun w hw => ⟨m, Prod.fst, Prod.fst, {
      mem_wallModels := hm
      contDiffAt := .of_forall fun _ => contDiffAt_fst
      contDiffAt_symm := .of_forall fun _ => contDiffAt_fst
      left_inv := .of_forall fun _ => rfl
      mem_space := .of_forall fun z => ⟨fun h => ⟨fun k => (Fin.cast (by omega) k : Fin 0).elim0,
        h, rfl⟩, fun h => h.2.1⟩
      mem_wall := .of_forall fun z => Iff.rfl }⟩, fun _ h => h.1⟩
  isFibreBundle j b hb := by
    have hs S : (P.prod (cube j)).IsSmoothOn (Prod.fst : _ → Fin 3 → ℝ) S := fun x hx =>
      ⟨Prod.fst, .of_forall fun _ => contDiffAt_fst, .of_forall fun _ => rfl⟩
    exact ⟨univ, univ_mem, Prod.fst, Prod.fst, hs _, hs _, fun w hw _ => ⟨hw, rfl, Iff.rfl⟩,
      fun w hw _ => ⟨hw, rfl⟩⟩
  isLinkMap i j h := by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    have hC (b : (P.prod (cube 0)).Point) : b.2 ∈ face 0 0 :=
      ⟨fun k => k.elim0, fun h => absurd h (lt_irrefl _)⟩
    have hf {w : (P.prod (cube 0)).Points 3} (hw : w.1 2 ∈ m.1) :
        {w : (P.prod (cube 0)).Points 3 | w.1 2 ∈ m.1}.indicator Prod.fst w = w.1 :=
      if_pos hw
    refine ⟨⟨fun w hw => indicator_of_notMem (fun h => hw ⟨h, hC _⟩) _, fun w hw _ => ?_,
      fun w hw _ => ?_, ?_⟩, fun w hw _ => ⟨.id ℝ _, ?_, ?_⟩, fun K hK hKc => ?_⟩
    · exact (hf hw).symm ▸ hw
    · exact (hf hw.1).symm ▸ hw
    · exact contDiffOn_fst.congr fun v hv => hf hv.1
    · exact (hasFDerivWithinAt_id _ _).congr (fun y hy => hf hy) (hf hw)
    · rw [ContinuousLinearMap.coe_id', image_id]
      exact (congrArg (fun y => (standardFamily (P.prod (cube 0)) m).tangent (y, w.2)) (hf hw)).le
    · refine (congrArg IsCompact (ext fun w => ?_)).mp hKc
      have e (hw : w.1 2 ∈ m.1) := congrArg (fun y => (y, w.2) ∈ K) (hf hw)
      exact ⟨fun h => ⟨(hK h).1, hC _, (e (hK h).1).mpr h⟩, fun h => (e h.1).mp h.2.2⟩
  refl j w hw := indicator_of_mem hw _
  trans i j k h h' w hw _ _ := by
    have e : {w : (P.prod (cube k)).Points 3 | w.1 2 ∈ m.1}.indicator Prod.fst w = w.1 := if_pos hw
    rw [e]
    exact if_pos hw

/-- The link maps of the constant family are constructible. -/
theorem hasConstructibleLinks_standardBundle (hm : m ∈ wallModels) :
    (standardBundle P hm).HasConstructibleLinks := by
  intro i j h p Z
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  obtain rfl : j = 0 := Fin.fin_one_eq_zero j
  have e : Prod.map (id : P.Point → P.Point) (lower h) = id :=
    funext fun b => Prod.ext rfl (funext fun k => k.elim0)
  rw [e]
  exact FramedFamily.isConstructibleMap_of_eq (fun _ h => h.1) fun w hw => if_pos hw

open SmoothSpace

/-- **The standard manifolds with a wall are total spaces of resolved bundles**, with coordinates as
smooth as the maps. -/
theorem exists_standardBundle (hm : m ∈ wallModels) : ∃ B : WalledBundle P 0,
    B.HasConstructibleLinks ∧ B.smoothSpace.space = (basic P m).space ∧
      B.smoothSpace.IsChart False m B.smoothSpace.space (fun x => position 3 x.2)
        fun z => ((z.2, default), ⟨3, z.1⟩) := by
  let B := standardBundle P hm
  let b (x : P.Places 0) : overCube P 0 := ⟨(x.1.1, 0), fun i => i.elim0⟩
  have hb x : overSimplex 0 (b x) = x.1 := Prod.ext rfl (Subsingleton.elim _ _)
  have hs : B.smoothSpace.space = (basic P m).space := by
    ext x
    have h := mem_smoothSpace_iff (B := B) (j := 0) (b := b x) (y := x.2) fun i => i.elim0
    rw [hb] at h
    exact h.trans (exists_congr fun p => and_comm.trans (and_congr_left' eq_comm))
  have h := isChart_basic (P := P) (m := m)
  refine ⟨B, hasConstructibleLinks_standardBundle hm, hs, fun j k c hc _ _ _ =>
    eventually_mem_nhdsWithin.mono (B.smoothSpace.mem_space j k c hc), subset_rfl,
      hs ▸ h.left_inv, hs ▸ h.right_inv, fun x hx => ?_, fun k c hc => ?_⟩
  · obtain ⟨y, hy, hm₁⟩ := hs.le hx
    have h := mem_wall_smoothSpace_iff (B := B) (j := 0) (b := b x) (p := y) fun i => i.elim0
    have e : (overSimplex 0 (b x), (⟨3, y⟩ : Place)) = x := Prod.ext (hb x) hy.symm
    have e' : position 3 x.2 = y := (congrArg (position 3) hy).trans (position_mk y)
    exact (e ▸ h.trans (and_iff_right hm₁) :).trans (iff_of_eq (congrArg (· 2 ∈ m.2) e'.symm))
  · have hc' v (hv : v ∈ c.domain) : ∃ y : Fin 3 → ℝ, c.place v = ⟨3, y⟩ ∧ y 2 ∈ m.1 :=
      hs.le (hc v hv)
    refine (mem_smooth_iff fun v _ i => i.elim0).trans ⟨fun ⟨p, hp, h⟩ => ⟨hp.congr fun v hv => ?_,
      False.elim⟩, fun h => ⟨_, h.1, fun v hv => ?_⟩⟩
    · exact (congrArg (position 3) (h v hv).2.symm).trans (position_mk _)
    · obtain ⟨y, hy, hm₁⟩ := hc' v hv
      have e : position 3 (c.point (n := 0) (j := 0) v).2 = y :=
        (congrArg (position 3) hy).trans (position_mk y)
      exact ⟨e.symm ▸ hm₁, e.symm ▸ hy.symm⟩

end WalledBundle

end HigherFusion

end
