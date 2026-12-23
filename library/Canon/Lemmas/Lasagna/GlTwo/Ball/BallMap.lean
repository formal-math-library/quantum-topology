/-
Diffeomorphisms of the sphere that carry a round ball to a half space.
-/
import Canon.Lemmas.Lasagna.GlTwo.Ball.Similarity
import Canon.Lemmas.Lasagna.GlTwo.Ball.Straighten
import Canon.Lemmas.Lasagna.GlTwo.BallProduct

/-!
# Ball maps

A similarity onto the unit ball followed by a quarter turn carries a round ball to the side
`x₀ > 0`.  The turns by the points `(a, 0, 0, b)` carry the caps of a pencil to that side.

## Main definitions and results

* `Lasagna.GlTwo.ballMap o ρ hρ`, with `IsBallSplit.straightens`;
* `Lasagna.GlTwo.pencilTurn`: the turns of the pencil;
* smoothness of families of similarities and of turns.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

section Families

variable {v : ℝ → R3} {s : ℝ → ℝ}

/-- Similarities are smooth in their two parameters and the point together. -/
theorem contMDiff_simSphere_family (hv : ContDiff ℝ ∞ v) (hs : ContDiff ℝ ∞ s)
    (hpos : ∀ t, 0 < s t) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : ℝ × S3 => simSphere (v q.1) (hpos q.1) q.2 := by
  have hc : ∀ j : Fin 4, ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 4) => z.2 j :=
    fun j => (contDiff_euclidean.1 contDiff_id j).comp contDiff_snd
  have hv' : ∀ j : Fin 3, ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 4) => v z.1 j :=
    fun j => (contDiff_euclidean.1 hv j).comp contDiff_fst
  have hs' : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 4) => s z.1 := hs.comp contDiff_fst
  have hw : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 4) => simWeight (v z.1) z.2 := by
    unfold simWeight
    exact ((contDiff_const.add (hc 3)).sub (contDiff_const.mul
      ((((hc 0).mul (hv' 0)).add ((hc 1).mul (hv' 1))).add ((hc 2).mul (hv' 2))))).add
        (((((hv' 0).pow 2).add ((hv' 1).pow 2)).add ((hv' 2).pow 2)).mul
          (contDiff_const.sub (hc 3)))
  have hd : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 4) => simDenom (v z.1) (s z.1) z.2 :=
    ((hs'.pow 2).mul hw).add (contDiff_const.sub (hc 3))
  have hnum : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 4) =>
      (!₂[2 * s z.1 * (z.2 0 - (1 - z.2 3) * v z.1 0), 2 * s z.1 * (z.2 1 - (1 - z.2 3) * v z.1 1),
        2 * s z.1 * (z.2 2 - (1 - z.2 3) * v z.1 2),
        s z.1 ^ 2 * simWeight (v z.1) z.2 - (1 - z.2 3)] : EuclideanSpace ℝ (Fin 4)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    exacts [(contDiff_const.mul hs').mul ((hc 0).sub ((contDiff_const.sub (hc 3)).mul (hv' 0))),
      (contDiff_const.mul hs').mul ((hc 1).sub ((contDiff_const.sub (hc 3)).mul (hv' 1))),
      (contDiff_const.mul hs').mul ((hc 2).sub ((contDiff_const.sub (hc 3)).mul (hv' 2))),
      ((hs'.pow 2).mul hw).sub (contDiff_const.sub (hc 3))]
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun z : ℝ × EuclideanSpace ℝ (Fin 4) => simMap (v z.1) (s z.1) z.2)
      {z : ℝ × EuclideanSpace ℝ (Fin 4) | simDenom (v z.1) (s z.1) z.2 ≠ 0} :=
    ((hd.contDiffOn.inv fun _ hz => hz).smul hnum.contDiffOn).contMDiffOn
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      fun q : ℝ × S3 => simMap (v q.1) (s q.1) q.2 :=
    h1.comp_contMDiff (contMDiff_fst.prodMk_space
      ((contMDiff_coe_sphere (n := 3)).comp contMDiff_snd))
      fun q => (simDenom_pos (v q.1) (hpos q.1) q.2).ne'
  exact h2.codRestrict_sphere fun q => mem_sphere_zero_iff_norm.2 (norm_simMap _ (hpos q.1) q.2)

theorem similarity_apply (v : R3) (s : ℝ) (hs : 0 < s) (x : S3) :
    similarity v s hs x = simSphere v hs x := rfl

theorem similarity_symm_apply (v : R3) (s : ℝ) (hs : 0 < s) (x : S3) :
    (similarity v s hs).symm x = simSphere (-(s • v)) (inv_pos.2 hs) x := rfl

theorem contMDiff_similarity_family (hv : ContDiff ℝ ∞ v) (hs : ContDiff ℝ ∞ s)
    (hpos : ∀ t, 0 < s t) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : ℝ × S3 => similarity (v q.1) (s q.1) (hpos q.1) q.2 := by
  simp only [similarity_apply]
  exact contMDiff_simSphere_family hv hs hpos

theorem contMDiff_similarity_family_symm (hv : ContDiff ℝ ∞ v) (hs : ContDiff ℝ ∞ s)
    (hpos : ∀ t, 0 < s t) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : ℝ × S3 => (similarity (v q.1) (s q.1) (hpos q.1)).symm q.2 := by
  simp only [similarity_symm_apply]
  exact contMDiff_simSphere_family (v := fun t => -(s t • v t)) (s := fun t => (s t)⁻¹)
    (hs.smul hv).neg (hs.inv fun t => (hpos t).ne') fun t => inv_pos.2 (hpos t)

/-- Turns are smooth along a smooth path of points. -/
theorem contMDiff_turn_family {p : ℝ → S3} (hp : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ p) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => Pole.sphereTurn (p q.1) q.2 :=
  (Pole.contMDiff_sphereTurn.comp (f := fun q : ℝ × S3 => (p q.1, q.2))
    ((hp.comp contMDiff_fst).prodMk contMDiff_snd) :)

end Families

/-- The point `(a, 0, 0, b)` moved onto the sphere; the pole for `a = b = 0`. -/
def pencilPoint (a b : ℝ) : S3 :=
  if h : a = 0 ∧ b = 0 then Pole.pole
  else ⟨(Real.sqrt (a ^ 2 + b ^ 2))⁻¹ • !₂[a, 0, 0, b], by
    have hpos : 0 < a ^ 2 + b ^ 2 := by
      rcases not_and_or.1 h with h | h <;> positivity
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_smul, mul_pow,
      EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hpos.le]
    simp [Fin.sum_univ_four]
    field_simp⟩

theorem coe_pencilPoint {a b : ℝ} (h : 0 < a ^ 2 + b ^ 2) :
    (pencilPoint a b : EuclideanSpace ℝ (Fin 4)) = (Real.sqrt (a ^ 2 + b ^ 2))⁻¹ • !₂[a, 0, 0, b] := by
  have h' : ¬ (a = 0 ∧ b = 0) := fun ⟨ha, hb⟩ => by simp [ha, hb] at h
  rw [pencilPoint, dif_neg h']

theorem contMDiff_pencilPoint {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (h : ∀ t, 0 < a t ^ 2 + b t ^ 2) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => pencilPoint (a t) (b t) := by
  have hv : ContDiff ℝ ∞ fun t => (!₂[a t, 0, 0, b t] : EuclideanSpace ℝ (Fin 4)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    exacts [ha, contDiff_const, contDiff_const, hb]
  have h1 : ContDiff ℝ ∞ fun t => (pencilPoint (a t) (b t) : EuclideanSpace ℝ (Fin 4)) := by
    simp only [fun t => coe_pencilPoint (h t)]
    exact ((((ha.pow 2).add (hb.pow 2)).sqrt fun t => (h t).ne').inv
      fun t => (Real.sqrt_pos.2 (h t)).ne').smul hv
  exact h1.contMDiff.codRestrict_sphere fun t => (pencilPoint (a t) (b t)).2

/-- The turn of the pencil. -/
def pencilTurn (a b : ℝ) : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 := Pole.sphereTurn (pencilPoint a b)

theorem preserves_pencilTurn (a b : ℝ) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (pencilTurn a b) :=
  Pole.preserves_sphereTurn _

theorem pencilTurn_apply_zero {a b : ℝ} (h : 0 < a ^ 2 + b ^ 2) (z : S3) :
    (pencilTurn a b z : EuclideanSpace ℝ (Fin 4)) 0 = (Real.sqrt (a ^ 2 + b ^ 2))⁻¹ *
      (b * (z : EuclideanSpace ℝ (Fin 4)) 0 - a * (z : EuclideanSpace ℝ (Fin 4)) 3) := by
  rw [pencilTurn, Pole.coe_sphereTurn, coe_pencilPoint h]
  simp [Pole.mulConj]
  ring

theorem pencilTurn_eq_refl {b : ℝ} (hb : 0 < b) (z : S3) : pencilTurn 0 b z = z := by
  have hp : pencilPoint 0 b = Pole.pole := by
    refine Subtype.ext ?_
    rw [coe_pencilPoint (by positivity), show Real.sqrt ((0 : ℝ) ^ 2 + b ^ 2) = b by
      simp [Real.sqrt_sq hb.le]]
    ext i
    fin_cases i <;> simp [Pole.pole, hb.ne']
  rw [pencilTurn, hp, Pole.sphereTurn_pole]

theorem stereoInv_zero_eq (u : R3) :
    (Knot.stereoInv u : EuclideanSpace ℝ (Fin 4)) 0 = 2 * u 0 / (‖u‖ ^ 2 + 1) := by
  simp [Knot.stereoInv_apply]

theorem stereoInv_three_eq (u : R3) :
    (Knot.stereoInv u : EuclideanSpace ℝ (Fin 4)) 3 = (‖u‖ ^ 2 - 1) / (‖u‖ ^ 2 + 1) := by
  simp [Knot.stereoInv_apply]

/-- A point of the sphere off the equator `x₀ = 0` comes from space, on the same side. -/
theorem exists_side_neg {z : S3} (h : (z : EuclideanSpace ℝ (Fin 4)) 0 < 0) :
    ∃ x : R3, Knot.stereoInv x = z ∧ x 0 < 0 := by
  have hz : z ≠ Knot.spherePole := fun e => by
    rw [e, spherePole_eq_pole] at h
    simp [Pole.pole] at h
  have e := Knot.stereoInv_stereoProj_of_ne_spherePole hz
  refine ⟨_, e, ?_⟩
  rw [← e, stereoInv_zero_eq, div_neg_iff] at h
  rcases h with ⟨-, h⟩ | ⟨h, -⟩
  · nlinarith [sq_nonneg ‖Knot.stereoProj (z : EuclideanSpace ℝ (Fin 4))‖]
  · linarith

/-- A point of the sphere on the positive side comes from space, on the same side. -/
theorem exists_side_pos {z : S3} (h : 0 < (z : EuclideanSpace ℝ (Fin 4)) 0) :
    ∃ x : R3, Knot.stereoInv x = z ∧ 0 < x 0 := by
  have hz : z ≠ Knot.spherePole := fun e => by
    rw [e, spherePole_eq_pole] at h
    simp [Pole.pole] at h
  have e := Knot.stereoInv_stereoProj_of_ne_spherePole hz
  refine ⟨_, e, ?_⟩
  rw [← e, stereoInv_zero_eq, div_pos_iff] at h
  rcases h with ⟨h, -⟩ | ⟨-, h⟩
  · linarith
  · nlinarith [sq_nonneg ‖Knot.stereoProj (z : EuclideanSpace ℝ (Fin 4))‖]

/-- The diffeomorphism that carries the ball of radius `ρ` about `o` to the side `x₀ > 0`. -/
def ballMap (o : R3) (ρ : ℝ) (hρ : 0 < ρ) : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 :=
  (similarity o ρ⁻¹ (inv_pos.2 hρ)).trans (pencilTurn 1 0)

theorem preserves_ballMap (o : R3) {ρ : ℝ} (hρ : 0 < ρ) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (ballMap o ρ hρ) :=
  (preserves_similarity o (inv_pos.2 hρ)).diffeomorph_trans (preserves_pencilTurn 1 0)

theorem ballMap_pole_zero (o : R3) {ρ : ℝ} (hρ : 0 < ρ) :
    (ballMap o ρ hρ Pole.pole : EuclideanSpace ℝ (Fin 4)) 0 = -1 := by
  show (pencilTurn 1 0 (similarity o ρ⁻¹ (inv_pos.2 hρ) Pole.pole) : EuclideanSpace ℝ (Fin 4)) 0 = _
  rw [similarity_pole, pencilTurn_apply_zero (by norm_num)]
  simp [Pole.pole]

theorem ballMap_stereoInv_zero (o : R3) {ρ : ℝ} (hρ : 0 < ρ) (u : R3) :
    (ballMap o ρ hρ (Knot.stereoInv u) : EuclideanSpace ℝ (Fin 4)) 0 =
      (ρ ^ 2 - ‖u - o‖ ^ 2) / (ρ ^ 2 + ‖u - o‖ ^ 2) := by
  show (pencilTurn 1 0 (similarity o ρ⁻¹ (inv_pos.2 hρ) (Knot.stereoInv u)) :
    EuclideanSpace ℝ (Fin 4)) 0 = _
  rw [similarity_stereoInv, pencilTurn_apply_zero (by norm_num), stereoInv_three_eq, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]
  simp
  field_simp
  ring

/-- The positive side is the image of the open ball, the negative that of the outside. -/
theorem ballMap_pos_iff (o : R3) {ρ : ℝ} (hρ : 0 < ρ) (u : R3) :
    0 < (ballMap o ρ hρ (Knot.stereoInv u) : EuclideanSpace ℝ (Fin 4)) 0 ↔ ‖u - o‖ < ρ := by
  rw [ballMap_stereoInv_zero, div_pos_iff_of_pos_right (by positivity), sub_pos,
    sq_lt_sq₀ (norm_nonneg _) hρ.le]

theorem ballMap_neg_iff (o : R3) {ρ : ℝ} (hρ : 0 < ρ) (u : R3) :
    (ballMap o ρ hρ (Knot.stereoInv u) : EuclideanSpace ℝ (Fin 4)) 0 < 0 ↔ ρ < ‖u - o‖ := by
  rw [ballMap_stereoInv_zero, div_lt_iff₀ (by positivity), zero_mul, sub_neg,
    sq_lt_sq₀ hρ.le (norm_nonneg _)]

theorem IsBallSplit.pos {L K : SpaceLink} {o : R3} {ρ : ℝ} (h : IsBallSplit L K o ρ) : 0 < ρ :=
  h.2.2

/-- A ball map straightens a split position. -/
theorem IsBallSplit.straightens {L K : SpaceLink} {o : R3} {ρ : ℝ} (h : IsBallSplit L K o ρ) :
    Straightens (ballMap o ρ h.pos) L K := by
  refine ⟨fun y hy => exists_side_neg ((ballMap_neg_iff o h.pos y).2 ?_),
    fun y hy => exists_side_pos ((ballMap_pos_iff o h.pos y).2 ?_)⟩
  · have := disjoint_left.1 h.2.1 hy
    rwa [Metric.mem_closedBall, not_le, dist_eq_norm] at this
  · rw [← dist_eq_norm]
    exact h.1 hy

/-- Along smooth centres and radii ball maps are smooth with their inverses. -/
theorem contMDiff_ballMap_family {o : ℝ → R3} {ρ : ℝ → ℝ} (ho : ContDiff ℝ ∞ o)
    (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ t, 0 < ρ t) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : ℝ × S3 => ballMap (o q.1) (ρ q.1) (hpos q.1) q.2 :=
  (pencilTurn 1 0).contMDiff.comp
    (contMDiff_similarity_family ho (hρ.inv fun t => (hpos t).ne') fun t => inv_pos.2 (hpos t))

theorem contMDiff_ballMap_family_symm {o : ℝ → R3} {ρ : ℝ → ℝ} (ho : ContDiff ℝ ∞ o)
    (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ t, 0 < ρ t) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : ℝ × S3 => (ballMap (o q.1) (ρ q.1) (hpos q.1)).symm q.2 :=
  (contMDiff_similarity_family_symm ho (hρ.inv fun t => (hpos t).ne')
    fun t => inv_pos.2 (hpos t)).comp
      (contMDiff_fst.prodMk ((pencilTurn 1 0).symm.contMDiff.comp contMDiff_snd))

end Lasagna.GlTwo

end
