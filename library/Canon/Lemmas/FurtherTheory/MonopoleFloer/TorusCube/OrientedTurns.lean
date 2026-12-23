/-
The orientations of the trajectories that a section cuts out on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.OrientedEdges
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.TurnSigns

/-!
# Oriented turns of the cube

Let the sixteen critical classes be oriented.  A section of the line bundle of the basepoint cuts
out one trajectory between the eigenspaces over each vertex of the cube.  The borders that orient it
give one sign.

## Main definition

* `TorusCube.OrientsTurn`: the borders that orient the trajectory of a turn.

## Main results

* `TorusCube.IsOriented.exists_isCountOf_turn`: **the sign of a turn**.
* `TorusCube.IsOriented.exists_isCountOf_comm`: the signs of two edges and two turns.
-/

open scoped Manifold Quaternion ComplexConjugate
open Function MonopoleFloer Manifold Manifold.FlatTorus SeibergWitten
open FurtherProofs.MonopoleKnot AdditionalLemmas
open Supplements (IsGluingSign)
open SingularInstanton (Border)

noncomputable section

namespace FurtherTheory.TorusCube

variable {ν m : Fin 3 → ℝ} {β s t : ℝ} {k : Fin 3} {x y : ℍ[ℝ]} {χ : ℝ → ℝ} {z : ℂ}

/-- The borders that orient the trajectory `γ` as the section `σ` does, from a class of rate `s` to
one of rate `t`. -/
def OrientsTurn (ν : Fin 3 → ℝ) (β : ℝ) (σ : BlownUp (FlatTorus 3) → ℂ) (s t : ℝ)
    (γ : ℝ → BlownUp (FlatTorus 3))
    (b : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))) : Prop :=
  IsPlaneBorder isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) σ γ b ∧
    if 0 < s ∧ t < 0 then b.m = 1 ∧ ∀ j, IsObstructingVector γ (b.ψ j) else b.m = 0

/-- Phases carry the borders along the turns to each other. -/
private theorem phaseBorder_turnBorder (hz : ‖z‖ = 1) :
    phaseBorder z (turnBorder χ x y s t) = turnBorder χ (x * phase z) (y * phase z) s t := by
  have h1 : (fun t => turnSpinor x y t * phase z) = turnSpinor (x * phase z) (y * phase z) :=
    funext fun t => by simp [turnSpinor, add_mul]
  have h2 : (fun i : Fin 2 => (((![(0, (x - y) * unitI), (0, x - y)] :
      Fin 2 → (Fin 3 → ℝ) × ℍ[ℝ]) i).1, ((![(0, (x - y) * unitI), (0, x - y)] :
        Fin 2 → (Fin 3 → ℝ) × ℍ[ℝ]) i).2 * phase z)) =
      ![(0, (x * phase z - y * phase z) * unitI), (0, x * phase z - y * phase z)] := by
    funext i
    fin_cases i
    · simp [← sub_mul, mul_assoc, phase_mul_unitI]
    · simp [sub_mul]
  simp only [turnBorder]
  split_ifs <;> exact (phaseBorder_cubeBorder hz _ _ _).trans (by rw [h1, h2])

/-- A phase does not change which borders orient the solutions as a section does. -/
private theorem isPlaneBorder_phase (hz : ‖z‖ = 1) {γ : ℝ → BlownUp (FlatTorus 3)}
    {b : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))} {w : ℍ[ℝ]} :
    IsPlaneBorder isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (valueSection (w * phase z)) γ b ↔
      IsPlaneBorder isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (valueSection w) γ b := by
  have h (v : ℝ → Tangent (FlatTorus 3)) : sectionDeriv (valueSection (w * phase z)) γ v =
      conj z * sectionDeriv (valueSection w) γ v := by
    rw [sectionDeriv_valueSection, sectionDeriv_valueSection, pairing_apply, pairing_apply]
    apply Complex.ext <;>
      simp [phase, unitI, Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  have h1 (a b : ℂ) : conj (conj z * a) * (conj z * b) = conj a * b := by
    rw [map_mul, Complex.conj_conj, mul_mul_mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      hz, one_pow, Complex.ofReal_one, one_mul]
  simp only [IsPlaneBorder, h, h1]

/-- The borders that orient the solutions as a section does have the fewest unknowns. -/
private theorem isLeastBorder_turnPath (ex : unitI * x * unitI = x) (ey : unitI * y * unitI = -y)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {σ : BlownUp (FlatTorus 3) → ℂ}
    {b : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))}
    (h : IsPlaneBorder isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) σ
      (turnPath m x y) b) :
    IsLeastBorder isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (turnPath m x y) b := by
  obtain ⟨hf, h2, w, hw, hd, -⟩ := h
  exact hasFewestUnknowns_of_isPositiveOn (U0 := slowPaths (FlatTorus 3) 0)
    (T0 := slowPaths (FlatTorus 3) 0) (isLinearMap_cubeOperator (norm_turnSpinor ex ey hx hy)) hf hw
    ⟨h2, hd⟩

variable {r : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) →
      BlownUp (FlatTorus 3)}
    {f : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) →
      Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))}
  {a b c c' : CriticalClass isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)}

/-- The factor of the sign of a turn does not depend on the phase. -/
private theorem turnFactor_eq_of_orientsAt {m : Fin 3 → ℝ} {p : ℍ[ℝ]}
    {g : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))}
    (h : OrientsAt r f a m p g) : turnFactor (f a) s t = turnFactor g s t := by
  obtain ⟨z, -, -, h⟩ := h
  obtain ⟨m, n, ψ, Q, M⟩ := g
  rw [h]
  rfl

/-- **All borders of the right kind give one sign.** -/
private theorem exists_orientsTurn {g g' : Border (ExtendedPath (FlatTorus 3))
      (ExtendedPath (FlatTorus 3))} (h0 : HasRates ν β) (ex : unitI * x * unitI = x)
    (ey : unitI * y * unitI = -y) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hm : ∀ j, m j ^ 2 = 1)
    (hχ : IsCutoff χ) (es : 1 + ν ⬝ᵥ m + β = s) (et : -1 + ν ⬝ᵥ m + β = t)
    (hg : g.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (cubePoint m 0 x)) (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3))
        (evalForms (FlatTorus 3)))
    (hg' : g'.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (cubePoint m 0 y)) (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3))
        (evalForms (FlatTorus 3))) :
    OrientsTurn ν β (valueSection (x - y)) s t (turnPath m x y) (turnBorder χ x y s t) ∧
      ∃ ε : ℤ, ∀ b, OrientsTurn ν β (valueSection (x - y)) s t (turnPath m x y) b →
        ∀ σ, IsGluingSign isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
          (turnPath m x y) b g g' σ ↔ σ = ε := by
  have hB := isPlaneBorder_turnBorder ex ey hx hy h0 hm hχ es et
  by_cases h : 0 < s ∧ t < 0
  · obtain ⟨ε, hε⟩ := exists_forall_isGluingSign_plane ex ey hx hy hm hg hg' (N := 1)
      (.inr ⟨rfl, es ▸ h.1, et ▸ h.2⟩)
    simp only [OrientsTurn, if_pos h]
    refine ⟨⟨hB, ?_⟩, ε, fun b h => hε h.1 h.2.1 h.2.2⟩
    rw [turnBorder, if_pos h]
    exact isCompleted_cubeBorder hχ.1 hχ.2.1 hχ.2.2.1 hχ.2.2.2 _ _ _
  · have hs : s ≠ 0 := es ▸ h0 _ _ hm (one_pow 2)
    have ht : t ≠ 0 := et ▸ h0 _ _ hm (by norm_num)
    have hst : 0 < s * t := by
      rcases hs.lt_or_gt with hs | hs
      · exact mul_pos_of_neg_of_neg hs (by linarith)
      · exact mul_pos hs (ht.lt_or_gt.resolve_left fun ht => h ⟨hs, ht⟩)
    obtain ⟨ε, hε⟩ := exists_forall_isGluingSign_plane ex ey hx hy hm hg hg' (N := 0)
      (.inl ⟨rfl, by rwa [es, et]⟩)
    simp only [OrientsTurn, if_neg h]
    refine ⟨⟨hB, ?_⟩, ε, fun b h => hε h.1 h.2 fun j => (Fin.cast h.2 j).elim0⟩
    rw [turnBorder, if_neg h]
    rfl

variable (hr : IsOriented r f) (h0 : HasRates ν β) (ex : unitI * x * unitI = x)
  (ey : unitI * y * unitI = -y) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
include hr h0 ex ey hx hy

/-- The sign of a turn, for orientations which are carried to the ends of the path. -/
theorem IsOriented.exists_isGluingSign_turn (hm : ∀ j, m j ^ 2 = 1) (hχ : IsCutoff χ)
    (es : 1 + ν ⬝ᵥ m + β = s) (et : -1 + ν ⬝ᵥ m + β = t)
    {g g' : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))}
    (hg : OrientsAt r f a m x g) (hg' : OrientsAt r f b m y g') :
    ∃ ε : ℤ, (∀ σ, IsGluingSign isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (turnPath m x y) (turnBorder χ x y s t) g g' σ ↔ σ = ε) ∧
        IsCountOf r f (cutReducibleTrajectories isLocalFrameOn_torus (torusFrame 0)
          (cubePerturbation ν β) (valueSection (x - y)) a b)
            (OrientsTurn ν β (valueSection (x - y)) s t) a b ε := by
  obtain ⟨z, hz, ra, fa⟩ := hg
  obtain ⟨w, hw, rb, gb⟩ := hg'
  have hw0 : w ≠ 0 := norm_ne_zero_iff.1 (hw ▸ one_ne_zero)
  have hz' : ‖w⁻¹ * z‖ = 1 := by rw [norm_mul, norm_inv, hw, hz, inv_one, one_mul]
  have n1 {p : ℍ[ℝ]} {z : ℂ} (hp : ‖p‖ = 1) (hz : ‖z‖ = 1) : ‖p * phase z‖ = 1 := by
    rw [norm_mul, hp, norm_phase, hz, one_mul]
  have ex' : unitI * (x * phase z) * unitI = x * phase z := by rw [unitI_mul_mul_phase, ex]
  have ey' (z : ℂ) : unitI * (y * phase z) * unitI = -(y * phase z) := by
    rw [unitI_mul_mul_phase, ey, neg_mul]
  have o (p : ℍ[ℝ]) : p = (1 : ℝ) • p ∧ -p = (-1 : ℝ) • p :=
    ⟨(one_smul ℝ p).symm, (neg_one_smul ℝ p).symm⟩
  obtain ⟨ha, hfa⟩ := hr a
  obtain ⟨hb, hfb⟩ := hr b
  rw [ra] at ha hfa
  rw [rb] at hb hfb
  have hfb := isFraming_gaugePath (n1 hy hw) hz' hfb
  have hyq : y * phase z = y * phase w * phase (w⁻¹ * z) := by
    rw [mul_assoc, phase_mul_phase, mul_inv_cancel_left₀ hw0]
  rw [← hyq] at hfb
  have hb' := isRepresentedBy_of_eigenvalue h0 (n1 hy hw) (n1 hy hz) ((ey' w).trans (o _).2)
    ((ey' z).trans (o _).2) hb
  have ha₀ := isRepresentedBy_of_eigenvalue h0 (n1 hx hz) hx (ex'.trans (o _).1) (ex.trans (o _).1)
    ha
  have hb₀ := isRepresentedBy_of_eigenvalue h0 (n1 hy hw) hy ((ey' w).trans (o _).2)
    (ey.trans (o _).2) hb
  obtain ⟨h1, ε, h2⟩ := exists_orientsTurn (g' := phaseBorder (w⁻¹ * z) (f b)) h0 ex' (ey' z)
    (n1 hx hz) (n1 hy hz) hm hχ es et hfa hfb
  have hP {b'} : OrientsTurn ν β (valueSection (x - y)) s t (turnPath m (x * phase z) (y * phase z))
      b' ↔ OrientsTurn ν β (valueSection (x * phase z - y * phase z)) s t
        (turnPath m (x * phase z) (y * phase z)) b' := by
    rw [OrientsTurn, OrientsTurn, ← sub_mul, isPlaneBorder_phase hz]
  have h3 := gaugeOrbit_eq_of_valueSection ex ey hx hy h0 ha₀ hb₀
    (isTrajectory_turnPath ex' (ey' z) (n1 hx hz) (n1 hy hz) hm ha hb') (fun _ => rfl) (by
      have h2 := valueSection_turnPath (m := m) ex ey hx hy
      rw [valueSection_eq] at h2 ⊢
      refine .trans ?_ ((congrArg (z * ·) h2).trans (mul_zero z))
      rw [← pairing_mul_phase]
      simp [turnPath, cubePoint, turnSpinor, add_mul])
  have hx0 : x * phase z ≠ 0 := norm_ne_zero_iff.1 (n1 hx hz ▸ one_ne_zero)
  have hy0 : y * phase z ≠ 0 := norm_ne_zero_iff.1 (n1 hy hz ▸ one_ne_zero)
  refine ⟨ε, fun σ => ?_, _, cutReducibleTrajectories_turnPath ex ey hx hy h0 hm ha₀ hb₀, fun σ =>
    ⟨?_, fun h => ?_⟩⟩
  · rw [← h2 _ h1, fa, gb, phaseBorder_phaseBorder, mul_inv_cancel_left₀ hw0,
      ← phaseBorder_turnBorder hz]
    refine (isGluingSign_phaseBorder_iff (m := fun _ => m) (norm_turnSpinor ex ey hx hy)
      hz).symm.trans ?_
    simp only [turnSpinor, add_mul, smul_mul_assoc]
    rfl
  · rw [← h3]
    rintro ⟨γ, hγ, g, hg, h4, h5, b', hB, h6⟩
    rw [ra] at h4
    rw [rb] at h5
    obtain ⟨rfl, rfl⟩ := (mem_gaugeOrbit_turnPath_iff hz' hx0 hy0 hyq).1 ⟨hγ, hg, h4, h5⟩
    exact (h2 b' (hP.1 hB) σ).1 ((h6.1.isTrajectorySign_iff
      (isLeastBorder_turnPath ex' (ey' z) (n1 hx hz) (n1 hy hz) hB.1)).1 h6)
  · rw [← h3]
    obtain ⟨h4, h5, h6, h7⟩ := (mem_gaugeOrbit_turnPath_iff (m := m)
      (γ := turnPath m (x * phase z) (y * phase z)) hz' hx0 hy0 hyq).2 ⟨rfl, rfl⟩
    rw [← ra] at h6
    rw [← rb] at h7
    exact ⟨_, h4, _, h5, h6, h7, _, hP.2 h1, ((hr.orientsTrajectory h0 (isTrajectory_turnPath ex'
      (ey' z) (n1 hx hz) (n1 hy hz) hm ha hb') hz' h6 h7 h1.1.1).isTrajectorySign_iff
        (isLeastBorder_turnPath ex' (ey' z) (n1 hx hz) (n1 hy hz) h1.1)).2 ((h2 _ h1 σ).2 h)⟩

/-- **The sign of a turn** exists and is unique. -/
theorem IsOriented.exists_isCountOf_turn (hm : ∀ j, m j ^ 2 = 1) (es : 1 + ν ⬝ᵥ m + β = s)
    (et : -1 + ν ⬝ᵥ m + β = t) (ha : a.IsRepresentedBy _ _ _ (cubePoint m 0 x))
    (hb : b.IsRepresentedBy _ _ _ (cubePoint m 0 y)) :
    ∃ ε : ℤ, IsCountOf r f (cutReducibleTrajectories isLocalFrameOn_torus (torusFrame 0)
      (cubePerturbation ν β) (valueSection (x - y)) a b)
        (OrientsTurn ν β (valueSection (x - y)) s t) a b ε := by
  obtain ⟨χ, hχ, -⟩ := exists_isCutoff
  obtain ⟨g, hg, -⟩ := hr.exists_orientsAt h0 hx ha
  obtain ⟨g', hg', -⟩ := hr.exists_orientsAt h0 hy hb
  obtain ⟨ε, -, h⟩ := hr.exists_isGluingSign_turn h0 ex ey hx hy hm hχ es et hg hg'
  exact ⟨ε, h⟩

/-- **The signs of two edges and two turns**: with the factors of the differential and of the map
`U` the products along the two ways are equal. -/
theorem IsOriented.exists_isCountOf_comm (hm : ∀ j, m j ^ 2 = 1) {sa sc tc tb : ℝ}
    (ea : 1 + ν ⬝ᵥ update m k (-1) + β = sa) (ec : 1 + ν ⬝ᵥ update m k 1 + β = sc)
    (ec' : -1 + ν ⬝ᵥ update m k (-1) + β = tc) (eb : -1 + ν ⬝ᵥ update m k 1 + β = tb)
    (ha : a.IsRepresentedBy _ _ _ (cubePoint (update m k (-1)) 0 x))
    (hc : c.IsRepresentedBy _ _ _ (cubePoint (update m k 1) 0 x))
    (hc' : c'.IsRepresentedBy _ _ _ (cubePoint (update m k (-1)) 0 y))
    (hb : b.IsRepresentedBy _ _ _ (cubePoint (update m k 1) 0 y)) :
    ∃ σ₁ σ₂ σ₃ σ₄ : ℤ, (IsRigidCount r f (OrientsEdge ν β sa sc) a c σ₁ ∧
        IsCountOf r f (cutReducibleTrajectories isLocalFrameOn_torus (torusFrame 0)
          (cubePerturbation ν β) (valueSection (x - y)) c b)
            (OrientsTurn ν β (valueSection (x - y)) sc tb) c b σ₂ ∧
        IsCountOf r f (cutReducibleTrajectories isLocalFrameOn_torus (torusFrame 0)
          (cubePerturbation ν β) (valueSection (x - y)) a c')
            (OrientsTurn ν β (valueSection (x - y)) sa tc) a c' σ₃ ∧
        IsRigidCount r f (OrientsEdge ν β tc tb) c' b σ₄) ∧
      edgeFactor (f a) sa sc * σ₁ * (turnFactor (f c) sc tb * σ₂) =
        turnFactor (f a) sa tc * σ₃ * (edgeFactor (f c') tc tb * σ₄) := by
  obtain ⟨χ, hχ, h1⟩ := exists_isCutoff
  obtain ⟨fa, ga, la⟩ := hr.exists_orientsAt h0 hx ha
  obtain ⟨fb, gb, lb⟩ := hr.exists_orientsAt h0 hy hb
  obtain ⟨fc, gc, lc⟩ := hr.exists_orientsAt h0 hx hc
  obtain ⟨fc', gc', lc'⟩ := hr.exists_orientsAt h0 hy hc'
  obtain ⟨σ₁, σ₂, σ₃, σ₄, ⟨h2, h3, h4, h5⟩, h6⟩ :=
    exists_trajectorySigns_turns ex ey hx hy h0 hm hχ h1 ea ec ec' eb la lc lc' lb
  have hn : (-1 : ℝ) ^ 2 = 1 := by norm_num
  obtain ⟨ε₁, k1, e1⟩ := hr.exists_isGluingSign h0 hm hx (ex.trans (one_smul ℝ x).symm) hχ ea ec
    hc ga gc
  obtain ⟨ε₂, k2, e2⟩ := hr.exists_isGluingSign_turn h0 ex ey hx hy
    (update_sq_eq_one hm k (one_pow 2)) hχ ec eb gc gb
  obtain ⟨ε₃, k3, e3⟩ := hr.exists_isGluingSign_turn h0 ex ey hx hy (update_sq_eq_one hm k hn)
    hχ ea ec' ga gc'
  obtain ⟨ε₄, k4, e4⟩ := hr.exists_isGluingSign h0 hm hy (ey.trans (neg_one_smul ℝ y).symm) hχ
    ec' eb hb gc' gb
  obtain rfl : σ₁ = ε₁ := (k1 _).1 ((h2 _).2 rfl)
  obtain rfl : σ₂ = ε₂ := (k2 _).1 ((h3 _).2 rfl)
  obtain rfl : σ₃ = ε₃ := (k3 _).1 ((h4 _).2 rfl)
  obtain rfl : σ₄ = ε₄ := (k4 _).1 ((h5 _).2 rfl)
  refine ⟨_, _, _, _, ⟨e1, e2, e3, e4⟩, ?_⟩
  rw [ga.edgeFactor_eq, gc'.edgeFactor_eq, turnFactor_eq_of_orientsAt ga,
    turnFactor_eq_of_orientsAt gc, h6]

end FurtherTheory.TorusCube
