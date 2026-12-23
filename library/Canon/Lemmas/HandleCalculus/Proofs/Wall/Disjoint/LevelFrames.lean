/-
Frames of a collared level completed by the descending vector.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Maps
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.LinearAlgebra.Orientation.Prod
import Canon.Bridge.Proofs.Manifold.ClosedOriented

/-!
# Frames of a collared level

A positive collar `b` of a three-manifold in a four-manifold completes each positive frame of the
three-manifold by the descending vector `-∂ₜ` to a positive frame of the four-manifold, and turns
go to turns.

## Main definitions

* `HandleCalculus.Wall.liftFrame`: the completed frames in the product with the line.

## Main results

* `HandleCalculus.Wall.isPlaneTurn_liftFrame`: turns go to turns.
* `HandleCalculus.Wall.exists_levelFrames`: the completed frames in the four-manifold.
-/

open Set Function Filter Topology Module Bundle Canon
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

variable {N : BordismB.ClosedOrientedManifold 3}

/-- The components of a completed frame. -/
private def liftVec (v : Fin 3 → R3) : Fin 4 → ℝ × R3 :=
  Fin.snoc (fun i => ((0 : ℝ), v i)) ((-1 : ℝ), (0 : R3))

/-- The last component is the descending vector. -/
private theorem liftVec_last (v : Fin 3 → R3) : liftVec v (Fin.last 3) = ((-1 : ℝ), (0 : R3)) :=
  Fin.snoc_last (α := fun _ : Fin 4 => ℝ × R3) _ _

/-- The other components are those of the frame. -/
private theorem liftVec_castSucc (v : Fin 3 → R3) (i : Fin 3) :
    liftVec v i.castSucc = ((0 : ℝ), v i) :=
  Fin.snoc_castSucc (α := fun _ : Fin 4 => ℝ × R3) _ _ i

/-- The completed frame in the product with the line. -/
private def liftTuple (e : Fin 3 → TangentBundle (𝓡 3) N.carrier) :
    Fin 4 → TangentBundle (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × N.carrier) := fun i =>
  ⟨((0 : ℝ), (e 0).proj), liftVec (fun j => (e j).2) i⟩

/-- The product of the line and space has dimension four. -/
private theorem finrank_slab : finrank ℝ (ℝ × R3) = 4 := by simp

/-- A vector of the base completed by a vector of the line, in the tangent bundle of the
product. -/
private theorem continuous_pairVec {X : Type*} [TopologicalSpace X] {x : X → N.carrier}
    {v : X → R3} (hv : Continuous fun p => (⟨x p, v p⟩ : TangentBundle (𝓡 3) N.carrier)) (c : ℝ) :
    Continuous fun p => (⟨((0 : ℝ), x p), (c, v p)⟩ :
      TangentBundle (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × N.carrier)) :=
  ((contMDiff_equivTangentBundleProd_symm (n := 0) (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := 𝓡 3)
    (M' := N.carrier)).continuous.comp ((continuous_const
      (y := (⟨0, c⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ))).prodMk hv))

/-- The completed frame is positive. -/
private theorem isPositiveTangentFrame_liftTuple (e : PositiveFrames N.orientation.toOther 3) :
    IsPositiveTangentFrame (Manifold.lineOrientation.prod N.orientation).toOther
      (liftTuple e.1) := by
  obtain ⟨e, x, h3, hx, hp⟩ := e
  obtain ⟨f, hf, hfo, hfe⟩ := hp
  let v : Fin 3 → R3 := fun j => (e j).2
  have hli : LinearIndependent ℝ fun k : Fin (finrank ℝ R3) => v (Fin.cast h3 k) := by
    by_contra h
    exact hfe.ne' (f.map_linearDependent _ h)
  let bE : Basis (Fin (finrank ℝ R3)) ℝ R3 :=
    basisOfLinearIndependentOfCardEqFinrank' _ hli (Fintype.card_fin _)
  have hbE : ∀ k, bE k = v (Fin.cast h3 k) := fun k =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ hli _) k
  have hbo : N.orientation.toFun x = bE.orientation :=
    (isPositiveFrame_basis_iff (E := R3) _ bE).1 ⟨f, hf, hfo, by
      rw [show (bE : _ → R3) = fun k => v (Fin.cast h3 k) from funext hbE]
      exact hfe⟩
  let bL : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
    (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)
  let σ := _root_.Orientation.finSumFinrankEquiv ℝ ℝ R3
  let B := (bL.prod bE).reindex σ
  refine ⟨((0 : ℝ), x), finrank_slab, fun i => congrArg (Prod.mk (0 : ℝ)) (hx 0),
    B.det, B.det_ne_zero, ?_, ?_⟩
  · show B.orientation = (Manifold.lineOrientation.prod N.orientation).toFun ((0 : ℝ), x)
    rw [Manifold.Orientation.prod_toFun, hbo]
    exact (_root_.Orientation.prod_basis_orientation bL bE).symm
  -- the completed vectors are a rotation of the basis with one sign changed
  have hdim : finrank ℝ (ℝ × R3) = 4 := finrank_slab
  let e₄ : Fin 4 ≃ Fin (finrank ℝ (ℝ × R3)) := finCongr hdim.symm
  have hB : ∀ k : Fin 4, B (e₄ k) =
      Fin.cons (α := fun _ => ℝ × R3) ((1 : ℝ), (0 : R3)) (fun i => ((0 : ℝ), v i)) k := by
    intro k
    obtain ⟨s, hs⟩ := σ.surjective (e₄ k)
    rw [← hs, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.prod_apply]
    have hval : (σ s).val = k.val := by rw [hs]; rfl
    rcases s with j | j
    · have hk : k = 0 := Fin.ext (by
        have hj : j.val = 0 := by have := j.isLt; simp at this; omega
        simpa [σ, _root_.Orientation.finSumFinrankEquiv, hj] using hval.symm)
      subst hk
      simp [bL]
    · have hk : k = Fin.succ (Fin.cast h3 j) := Fin.ext (by
        simp [σ, _root_.Orientation.finSumFinrankEquiv] at hval
        simp
        omega)
      subst hk
      simp [hbE]
  let rot : Equiv.Perm (Fin 4) := finRotate 4
  let d : Fin 4 → ℝ := ![1, 1, 1, -1]
  have hw : (fun i : Fin (finrank ℝ (ℝ × R3)) => ((liftTuple e (Fin.cast hdim i)).2 : ℝ × R3)) =
      fun i => d (e₄.symm i) • (B ∘ e₄.permCongr rot) i := by
    funext i
    obtain ⟨k, rfl⟩ := e₄.surjective i
    show liftVec v k = _
    simp only [comp_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply, hB]
    fin_cases k <;> simp [liftVec, d, rot, Fin.snoc, v] <;> rfl
  rw [hw, AlternatingMap.map_smul_univ, AlternatingMap.map_perm, Basis.det_self,
    Equiv.Perm.sign_permCongr, sign_finRotate, ← Equiv.prod_comp e₄]
  simp [d, Fin.prod_univ_four]
  norm_num

/-- A positive frame of a three-manifold completed by the descending vector, as a positive frame of
the product with the line. -/
def liftFrame : C(PositiveFrames N.orientation.toOther 3,
    PositiveFrames (Manifold.lineOrientation.prod N.orientation).toOther 4) where
  toFun e := ⟨liftTuple e.1, isPositiveTangentFrame_liftTuple e⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have hev : ∀ j : Fin 3, Continuous fun e : PositiveFrames N.orientation.toOther 3 => e.1 j :=
      fun j => (continuous_apply j).comp continuous_subtype_val
    refine Fin.lastCases ?_ (fun j => ?_) i
    · refine (continuous_pairVec (v := fun _ => (0 : R3)) ((Bundle.contMDiff_zeroSection ℝ
        (TangentSpace (𝓡 3) (M := N.carrier)) (n := 0) (IB := 𝓡 3)).continuous.comp
          (PositiveFrames.foot N.orientation.toOther 3).continuous) (-1)).congr fun e => ?_
      exact TotalSpace.ext rfl (heq_of_eq (liftVec_last fun m => (e.1 m).2).symm)
    · refine (continuous_pairVec (x := fun e => (e.1 j).proj) (v := fun e => (e.1 j).2) (hev j)
        0).congr fun e => ?_
      obtain ⟨x, -, hx, -⟩ := e.2
      exact TotalSpace.ext (Prod.ext rfl ((hx j).trans (hx 0).symm))
        (heq_of_eq (liftVec_castSucc (fun m => (e.1 m).2) j).symm)

/-- The completion commutes with the turn of the first two vectors. -/
private theorem liftTurn (u : Fin 3 → R3) (t : ℝ) (j : Fin 3) :
    ((0 : ℝ), if j = 0 then Real.cos t • u 0 + Real.sin t • u 1
      else if j = 1 then -Real.sin t • u 0 + Real.cos t • u 1 else u j) =
      if j = 0 then Real.cos t • ((0 : ℝ), u 0) + Real.sin t • ((0 : ℝ), u 1)
      else if j = 1 then -Real.sin t • ((0 : ℝ), u 0) + Real.cos t • ((0 : ℝ), u 1)
      else ((0 : ℝ), u j) := by
  split_ifs <;> simp

/-- A completed turn is a turn. -/
theorem isPlaneTurn_liftFrame {γ : C(Circle, PositiveFrames N.orientation.toOther 3)}
    (hγ : IsPlaneTurn γ) : IsPlaneTurn (liftFrame.comp γ) := by
  obtain ⟨e, he⟩ := hγ
  refine ⟨liftFrame e, fun t i => ⟨?_, ?_⟩⟩
  · show ((0 : ℝ), ((γ (Circle.exp t)).1 0).proj) = ((0 : ℝ), (e.1 0).proj)
    rw [(he t 0).1]
  intro v
  show liftVec (fun j => ((γ (Circle.exp t)).1 j).2) i = _
  refine Fin.lastCases ?_ (fun j => ?_) i
  · refine (liftVec_last fun m => ((γ (Circle.exp t)).1 m).2).trans ?_
    simp only [show Fin.last 3 ≠ (0 : Fin 4) by decide, show Fin.last 3 ≠ (1 : Fin 4) by decide,
      if_false]
    exact (liftVec_last fun m => (e.1 m).2).symm
  · have hv : ∀ k : Fin 3, v k.castSucc = ((0 : ℝ), ((e.1 k).2 : R3)) := fun k =>
      liftVec_castSucc (fun m => (e.1 m).2) k
    refine (liftVec_castSucc (fun m => ((γ (Circle.exp t)).1 m).2) j).trans ?_
    rw [show (0 : Fin 4) = Fin.castSucc (0 : Fin 3) from rfl,
      show (1 : Fin 4) = Fin.castSucc (1 : Fin 3) from rfl, hv, hv, hv]
    simp only [Fin.castSucc_inj]
    have hj := (he t j).2
    dsimp only at hj
    rw [hj]
    exact liftTurn (fun m => (e.1 m).2) t j

variable {W : ClosedFour} {b : ℝ × N.carrier → W.carrier}

/-- The differential of a collar on the vectors of a frame of the level. -/
theorem tangentMap_liftFrame_castSucc (e : PositiveFrames N.orientation.toOther 3)
    (hb : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) b
      (0, PositiveFrames.foot N.orientation.toOther 3 e)) (i : Fin 3) :
    tangentMap (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) b ((liftFrame e).1 i.castSucc) =
      tangentMap (𝓡 3) (𝓡∂ 4) (fun x => b (0, x)) (e.1 i) := by
  obtain ⟨x, -, hx, -⟩ := id e.2
  have hp : PositiveFrames.foot N.orientation.toOther 3 e = (e.1 i).proj :=
    (hx 0).trans (hx i).symm
  have hb' : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) b (0, (e.1 i).proj) := hp ▸ hb
  rw [show (fun x => b (0, x)) = b ∘ fun x => ((0 : ℝ), x) from rfl,
    tangentMap_comp_at _ hb' (mdifferentiableAt_const.prodMk mdifferentiableAt_id),
    tangentMap_prod_right]
  exact congrArg (tangentMap (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) b)
    (TotalSpace.ext (Prod.ext rfl hp) (heq_of_eq (liftVec_castSucc (fun m => (e.1 m).2) i)))

/-- The differential of a collar on the descending vector. -/
theorem tangentMap_liftFrame_last (e : PositiveFrames N.orientation.toOther 3)
    (hb : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) b
      (0, PositiveFrames.foot N.orientation.toOther 3 e)) :
    tangentMap (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) b ((liftFrame e).1 3) =
      tangentMap 𝓘(ℝ, ℝ) (𝓡∂ 4)
        (fun s : ℝ => b (s, PositiveFrames.foot N.orientation.toOther 3 e))
        ⟨(0 : ℝ), (-1 : ℝ)⟩ := by
  rw [show (fun s : ℝ => b (s, PositiveFrames.foot N.orientation.toOther 3 e)) =
      b ∘ fun s => (s, PositiveFrames.foot N.orientation.toOther 3 e) from rfl]
  refine Eq.trans ?_ (tangentMap_comp_at (⟨(0 : ℝ), (-1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)
    hb (mdifferentiableAt_id.prodMk mdifferentiableAt_const)).symm
  refine congrArg (tangentMap (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) b) ?_
  refine Eq.trans ?_ (tangentMap_prod_left (p := (⟨(0 : ℝ), (-1 : ℝ)⟩ :
    TangentBundle 𝓘(ℝ, ℝ) ℝ))).symm
  exact TotalSpace.ext rfl (heq_of_eq (liftVec_last fun m => (e.1 m).2))

/-- **The completed frames of a collared level.** -/
theorem exists_levelFrames {δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ p : ℝ × N.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) ∞ b p)
    (ho : ∀ p : ℝ × N.carrier, |p.1| < δ →
      (Manifold.lineOrientation.prod N.orientation).PreservesAt W.orientation b p) :
    ∃ Φ : C(PositiveFrames N.orientation.toOther 3, ↥(framesOn W.orientation univ)),
      (∀ e (i : Fin 3),
        (Φ e).1.1 i.castSucc = tangentMap (𝓡 3) (𝓡∂ 4) (fun x => b (0, x)) (e.1 i)) ∧
      (∀ e, (Φ e).1.1 3 = tangentMap 𝓘(ℝ, ℝ) (𝓡∂ 4)
        (fun s : ℝ => b (s, PositiveFrames.foot N.orientation.toOther 3 e))
        ⟨(0 : ℝ), (-1 : ℝ)⟩) ∧
      (∀ e, (footOn W.orientation univ (Φ e)).1 =
        b (0, PositiveFrames.foot N.orientation.toOther 3 e)) ∧
      ∀ γ, IsPlaneTurn γ → IsPlaneTurn ((frameIncl W.orientation univ).comp (Φ.comp γ)) := by
  let S : Set (ℝ × N.carrier) := {p | |p.1| < δ}
  have hS : IsOpen S := isOpen_lt (by fun_prop) continuous_const
  have hmem : ∀ e : PositiveFrames N.orientation.toOther 3,
      liftFrame e ∈ framesOn (Manifold.lineOrientation.prod N.orientation) S := fun e => by
    exact (abs_zero (α := ℝ)).trans_lt hδ
  have hd : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) 1 b S := fun p hp =>
    ((hb p hp).contMDiffAt.of_le (by simp)).contMDiffWithinAt
  have hdb : ∀ x, MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡∂ 4) b ((0 : ℝ), x) := fun x =>
    (hb (0, x) (show |(0 : ℝ)| < δ by rwa [abs_zero])).contMDiffAt.mdifferentiableAt (by simp)
  exact ⟨(pushOn b hS hd ho (mapsTo_univ b S)).comp
    ⟨fun e => ⟨liftFrame e, hmem e⟩, liftFrame.continuous.subtype_mk _⟩,
    fun e => tangentMap_liftFrame_castSucc e (hdb _), fun e => tangentMap_liftFrame_last e (hdb _),
    fun e => rfl, fun γ hγ => isPlaneTurn_pushOn hS hd ho (mapsTo_univ b S)
      (γ := ContinuousMap.comp ⟨fun e => ⟨liftFrame e, hmem e⟩,
        liftFrame.continuous.subtype_mk _⟩ γ) (isPlaneTurn_liftFrame hγ)⟩

end HandleCalculus.Wall

end
