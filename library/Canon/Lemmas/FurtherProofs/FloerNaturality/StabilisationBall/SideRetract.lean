/-
The part of a side in a chart, a half space outside a ball, is a homotopy retract of the side.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.TietzeExtension

/-!
# Sides which are half spaces outside a ball of a chart

Let a set `W` of a normal space be the set `P` in a chart onto three-space, and let `P` be the lower
half space outside a ball.  The part of `W` off the ball is mapped to the lower hemisphere by the
extension theorem of Tietze, so `P` is a homotopy retract of `W`.  Hence `P` is path connected and has
free fundamental groups when `W` is and has.

## Main results

* `FurtherProofs.StabilisationBall.exists_retract`: the retraction.
* `FurtherProofs.StabilisationBall.isFreeGroup_of_retract`,
  `FurtherProofs.StabilisationBall.pathConnectedSpace_of_retract`.
-/

noncomputable section

open Set Metric Function Topology

namespace FurtherProofs.StabilisationBall

private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The slope coordinates of a point below the plane, and its norm. -/
def slope (y : Space) : ℝ × ℝ := (y 0 / -y 2, y 1 / -y 2)

/-- The point below the plane with given slopes and norm. -/
def below (u : ℝ × ℝ) (s : ℝ) : Space :=
  (s / √(1 + u.1 ^ 2 + u.2 ^ 2)) • !₂[u.1, u.2, -1]

theorem norm_below (u : ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) : ‖below u s‖ = s := by
  have h : 0 < √(1 + u.1 ^ 2 + u.2 ^ 2) := by positivity
  have hn : ‖(!₂[u.1, u.2, -1] : Space)‖ = √(1 + u.1 ^ 2 + u.2 ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_three]
    ring
  rw [below, norm_smul, hn, Real.norm_of_nonneg (by positivity)]
  field_simp

theorem below_apply_two_neg (u : ℝ × ℝ) {s : ℝ} (hs : 0 < s) : below u s 2 < 0 := by
  have h : 0 < √(1 + u.1 ^ 2 + u.2 ^ 2) := by positivity
  have : below u s 2 = -(s / √(1 + u.1 ^ 2 + u.2 ^ 2)) := by simp [below]
  rw [this]
  exact neg_neg_of_pos (by positivity)

theorem below_slope {y : Space} (hy : y 2 < 0) : below (slope y) ‖y‖ = y := by
  have h2 : 0 < -y 2 := neg_pos.2 hy
  have h2' : y 2 ≠ 0 := hy.ne
  have hn : ‖y‖ = -y 2 * √(1 + (y 0 / -y 2) ^ 2 + (y 1 / -y 2) ^ 2) := by
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq h2.le, ← Real.sqrt_mul (by positivity),
      Real.sqrt_sq h2.le]
    congr 1
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  have h : 0 < √(1 + (y 0 / -y 2) ^ 2 + (y 1 / -y 2) ^ 2) := by positivity
  rw [below, hn]
  simp only [slope]
  rw [mul_div_assoc, div_self h.ne', mul_one]
  ext i
  fin_cases i
  · simp; field_simp
  · simp; field_simp
  · simp

theorem continuous_below : Continuous fun p : (ℝ × ℝ) × ℝ => below p.1 p.2 := by
  have h : ∀ p : (ℝ × ℝ) × ℝ, √(1 + p.1.1 ^ 2 + p.1.2 ^ 2) ≠ 0 := fun p => by positivity
  have h1 : Continuous fun p : (ℝ × ℝ) × ℝ => (!₂[p.1.1, p.1.2, -1] : Space) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  exact (continuous_snd.div (by fun_prop) h).smul h1

theorem continuousOn_slope : ContinuousOn slope {y | y 2 < 0} := by
  refine ContinuousOn.prodMk ?_ ?_ <;>
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_
    exact (neg_pos.2 hy).ne'

/-- A set which is the lower half space outside a ball is pushed onto its part in the ball along
any slopes which are right on the sphere, up to homotopy. -/
theorem exists_push {P : Set Space} {R : ℝ} (hR : 0 < R)
    (hP : ∀ y : Space, R ≤ ‖y‖ → (y ∈ P ↔ y 2 < 0)) (Q : C(P, ℝ × ℝ))
    (hQ : ∀ y : P, ‖(y : Space)‖ = R → Q y = slope y) (f : C(P, P))
    (hin : ∀ y : P, ‖(y : Space)‖ ≤ R → (f y : Space) = y)
    (hout : ∀ y : P, R < ‖(y : Space)‖ → (f y : Space) = below (Q y) R) :
    f.Homotopic (ContinuousMap.id P) := by
  classical
  have hneg : ∀ y : P, R ≤ ‖(y : Space)‖ → (y : Space) 2 < 0 := fun y hy => (hP _ hy).1 y.2
  let L : unitInterval × P → Space := fun p =>
    below ((p.1 : ℝ) • slope p.2 + (1 - (p.1 : ℝ)) • Q p.2)
      ((p.1 : ℝ) * ‖(p.2 : Space)‖ + (1 - (p.1 : ℝ)) * R)
  have hsphere : ∀ p : unitInterval × P, ‖(p.2 : Space)‖ = R → L p = p.2 := fun p hp => by
    simp only [L]
    rw [hQ _ hp, hp, ← add_smul, ← add_mul, add_sub_cancel, one_smul, one_mul]
    conv_lhs => rw [← hp]
    exact below_slope (hneg _ hp.ge)
  let K : unitInterval × P → Space := fun p => if ‖(p.2 : Space)‖ ≤ R then p.2 else L p
  have hKP : ∀ p, K p ∈ P := fun p => by
    by_cases hp : ‖(p.2 : Space)‖ ≤ R
    · simp only [K, if_pos hp]
      exact p.2.2
    · simp only [K, if_neg hp]
      have h0 := p.1.2.1
      have h1 := p.1.2.2
      have hs : R ≤ (p.1 : ℝ) * ‖(p.2 : Space)‖ + (1 - (p.1 : ℝ)) * R := by
        nlinarith [not_le.1 hp]
      exact (hP _ (by rw [norm_below _ (hR.le.trans hs)]; exact hs)).2
        (below_apply_two_neg _ (hR.trans_le hs))
  have hKc : Continuous K := by
    have h1 : ContinuousOn K {p | ‖(p.2 : Space)‖ ≤ R} :=
      ContinuousOn.congr (f := fun p : unitInterval × P => (p.2 : Space)) (by fun_prop)
        fun p hp => if_pos hp
    have h2 : ContinuousOn K {p | R ≤ ‖(p.2 : Space)‖} := by
      refine ContinuousOn.congr (f := L) ?_ fun p hp => ?_
      · have hs : ContinuousOn (fun p : unitInterval × P => slope (p.2 : Space))
            {p | R ≤ ‖(p.2 : Space)‖} :=
          continuousOn_slope.comp (f := fun p : unitInterval × P => (p.2 : Space))
            (continuous_subtype_val.comp continuous_snd).continuousOn fun p hp => hneg _ hp
        have ht : Continuous fun p : unitInterval × P => (p.1 : ℝ) := by fun_prop
        have hu : Continuous fun p : unitInterval × P => (1 - (p.1 : ℝ)) • Q p.2 := by fun_prop
        have hv : Continuous fun p : unitInterval × P =>
            (p.1 : ℝ) * ‖(p.2 : Space)‖ + (1 - (p.1 : ℝ)) * R := by fun_prop
        exact continuous_below.comp_continuousOn
          (((ht.continuousOn.smul hs).add hu.continuousOn).prodMk hv.continuousOn)
      · by_cases hp' : ‖(p.2 : Space)‖ ≤ R
        · exact (if_pos hp').trans (hsphere p (hp'.antisymm hp)).symm
        · exact if_neg hp'
    have h3 := h1.union_of_isClosed h2 (isClosed_le (by fun_prop) continuous_const)
      (isClosed_le continuous_const (by fun_prop))
    rw [← continuousOn_univ]
    exact h3.mono fun p _ => show _ ∨ _ from le_total ‖(p.2 : Space)‖ R
  refine ⟨{ toFun := fun p => ⟨K p, hKP p⟩
            continuous_toFun := hKc.subtype_mk _
            map_zero_left := fun y => Subtype.ext ?_
            map_one_left := fun y => Subtype.ext ?_ }⟩
  · show K (0, y) = f y
    by_cases hy : ‖(y : Space)‖ ≤ R
    · exact (if_pos hy).trans (hin y hy).symm
    · refine (if_neg hy).trans ?_
      rw [hout y (not_le.1 hy)]
      simp [L]
  · show K (1, y) = y
    by_cases hy : ‖(y : Space)‖ ≤ R
    · exact if_pos hy
    · refine (if_neg hy).trans ?_
      simpa [L] using below_slope (hneg y (not_le.1 hy).le)

variable {X : Type*} [TopologicalSpace X] [T2Space X] {ψ : OpenPartialHomeomorph X Space}
  {W : Set X} {P : Set Space} {R : ℝ}

/-- The part of a side in a chart as a subspace of the side. -/
def chartPart (hψ : ψ.target = univ) (hW : ∀ x ∈ ψ.source, x ∈ W ↔ ψ x ∈ P) : C(P, W) where
  toFun y := ⟨ψ.symm y, (hW _ (ψ.map_target (hψ ▸ mem_univ _))).2 (by
    rw [ψ.right_inv (hψ ▸ mem_univ _)]; exact y.2)⟩
  continuous_toFun := ((ψ.continuousOn_symm.comp_continuous continuous_subtype_val
    fun y => hψ ▸ mem_univ _)).subtype_mk _

/-- **The retraction.**  A side which is in a chart onto space the set `P`, a half space outside a
ball, maps to `P` so that on `P` itself this is homotopic to the identity. -/
theorem exists_retract [NormalSpace W] (hψ : ψ.target = univ)
    (hW : ∀ x ∈ ψ.source, x ∈ W ↔ ψ x ∈ P) (hR : 0 < R)
    (hP : ∀ y : Space, R ≤ ‖y‖ → (y ∈ P ↔ y 2 < 0)) :
    ∃ ρ : C(W, P), (ρ.comp (chartPart hψ hW)).Homotopic (ContinuousMap.id P) := by
  classical
  have ht : ∀ y, y ∈ ψ.target := fun y => hψ ▸ mem_univ y
  set B : Set X := ψ.symm '' closedBall 0 R with hB
  set S : Set X := ψ.symm '' sphere 0 R with hS
  have hcont : Continuous ψ.symm := ψ.continuousOn_symm.comp_continuous continuous_id ht
  have hBc : IsClosed B := ((isCompact_closedBall _ _).image hcont).isClosed
  have hSc : IsClosed S := ((isCompact_sphere _ _).image hcont).isClosed
  have hmemB : ∀ x, x ∈ B ↔ x ∈ ψ.source ∧ ‖ψ x‖ ≤ R := fun x => by
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨ψ.map_target (ht y), by rw [ψ.right_inv (ht y)]; exact mem_closedBall_zero_iff.1 hy⟩
    · rintro ⟨hx, hn⟩
      exact ⟨ψ x, mem_closedBall_zero_iff.2 hn, ψ.left_inv hx⟩
  have hmemS : ∀ x, x ∈ S ↔ x ∈ ψ.source ∧ ‖ψ x‖ = R := fun x => by
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨ψ.map_target (ht y), by rw [ψ.right_inv (ht y)]; exact mem_sphere_zero_iff_norm.1 hy⟩
    · rintro ⟨hx, hn⟩
      exact ⟨ψ x, mem_sphere_zero_iff_norm.2 hn, ψ.left_inv hx⟩
  have hOo : IsOpen (ψ.symm '' ball 0 R) :=
    ψ.symm.isOpen_image_of_subset_source isOpen_ball fun y _ => ht y
  -- the slopes on the hemisphere extend to the side
  have hneg : ∀ x : W, (x : X) ∈ S → ψ x 2 < 0 := fun x hx => by
    obtain ⟨hs, hn⟩ := (hmemS x).1 hx
    exact (hP _ hn.ge).1 ((hW _ hs).1 x.2)
  let S' : Set W := Subtype.val ⁻¹' S
  have hS' : IsClosed S' := hSc.preimage continuous_subtype_val
  let q : C(S', ℝ × ℝ) := ⟨fun x => slope (ψ x.1.1), continuousOn_slope.comp_continuous
    (ψ.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
      fun x => ((hmemS _).1 x.2).1) fun x => hneg x.1 x.2⟩
  obtain ⟨Q, hQ⟩ := ContinuousMap.exists_restrict_eq hS' q
  have hQS : ∀ x : W, (x : X) ∈ S → Q x = slope (ψ x) := fun x hx =>
    DFunLike.congr_fun hQ ⟨x, hx⟩
  have hbelowP : ∀ u s, R ≤ s → below u s ∈ P := fun u s hs =>
    (hP _ (by rw [norm_below _ (hR.le.trans hs)]; exact hs)).2
      (below_apply_two_neg u (hR.trans_le hs))
  -- the map
  let r : W → Space := fun x => if (x : X) ∈ B then ψ x else below (Q x) R
  have hrP : ∀ x, r x ∈ P := fun x => by
    by_cases hx : (x : X) ∈ B
    · simp only [r, if_pos hx]
      exact (hW _ ((hmemB _).1 hx).1).1 x.2
    · simp only [r, if_neg hx]
      exact hbelowP _ _ le_rfl
  have hrc : Continuous r := by
    let B' : Set W := Subtype.val ⁻¹' B
    let O' : Set W := Subtype.val ⁻¹' (ψ.symm '' ball 0 R)ᶜ
    have h1 : ContinuousOn r B' := by
      refine ContinuousOn.congr (f := fun x : W => ψ x) ?_ fun x hx => if_pos hx
      exact ψ.continuousOn.comp continuous_subtype_val.continuousOn fun x hx => ((hmemB _).1 hx).1
    have h2 : ContinuousOn r O' := by
      refine ContinuousOn.congr (f := fun x : W => below (Q x) R)
        (continuous_below.comp (Q.continuous.prodMk continuous_const)).continuousOn fun x hx => ?_
      by_cases hxB : (x : X) ∈ B
      · have hxS : (x : X) ∈ S := by
          obtain ⟨hs, hn⟩ := (hmemB _).1 hxB
          refine (hmemS _).2 ⟨hs, hn.antisymm (not_lt.1 fun hlt => hx ?_)⟩
          exact ⟨ψ x, mem_ball_zero_iff.2 hlt, ψ.left_inv hs⟩
        simp only [r, if_pos hxB]
        rw [hQS x hxS]
        conv_rhs => rw [← ((hmemS _).1 hxS).2]
        exact (below_slope (hneg x hxS)).symm
      · exact if_neg hxB
    have h3 := h1.union_of_isClosed h2 (hBc.preimage continuous_subtype_val)
      (hOo.isClosed_compl.preimage continuous_subtype_val)
    rw [← continuousOn_univ]
    refine h3.mono fun x _ => ?_
    by_cases hx : (x : X) ∈ B
    · exact .inl hx
    · exact .inr fun ⟨y, hy, hyx⟩ => hx ⟨y, ball_subset_closedBall hy, hyx⟩
  have hchart : ∀ y : P, ((chartPart hψ hW y : W) : X) = ψ.symm y := fun y => rfl
  have hB' : ∀ y : P, ((chartPart hψ hW y : W) : X) ∈ B ↔ ‖(y : Space)‖ ≤ R := fun y => by
    rw [hmemB, hchart, ψ.right_inv (ht _), and_iff_right (ψ.map_target (ht _))]
  refine ⟨⟨fun x => ⟨r x, hrP x⟩, hrc.subtype_mk _⟩,
    exists_push hR hP (Q.comp (chartPart hψ hW)) (fun y hy => ?_) _ (fun y hy => ?_)
      fun y hy => ?_⟩
  · show Q (chartPart hψ hW y) = slope y
    rw [hQS _ ⟨y, mem_sphere_zero_iff_norm.2 hy, rfl⟩, hchart, ψ.right_inv (ht _)]
  · show r (chartPart hψ hW y) = y
    exact (if_pos ((hB' y).2 hy)).trans (by rw [hchart, ψ.right_inv (ht _)])
  · exact if_neg (mt (hB' y).1 hy.not_ge)

section Groups

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {s : C(A, B)} {ρ : C(B, A)}

/-- A homotopy retract of a space with free fundamental groups has free fundamental groups. -/
theorem isFreeGroup_of_retract (h : (ρ.comp s).Homotopic (ContinuousMap.id A))
    (hB : ∀ b, IsFreeGroup (FundamentalGroup B b)) (a : A) :
    IsFreeGroup (FundamentalGroup A a) := by
  let e : ContinuousMap.HomotopyEquiv A A :=
    ⟨ρ.comp s, ContinuousMap.id A, by simpa using h, by simpa using h⟩
  have hb : Bijective (FundamentalGroup.map (ρ.comp s) a) :=
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).fullyFaithfulFunctor.map_bijective _ _
  have hi : Injective (FundamentalGroup.map s a) := fun x y hxy => hb.1 <| by
    have key : ∀ z, FundamentalGroup.map (ρ.comp s) a z =
        FundamentalGroup.map ρ (s a) (FundamentalGroup.map s a z) := fun z => by
      induction z using Path.Homotopic.Quotient.ind with | mk γ => rfl
    rw [key, key, hxy]
  have := hB (s a)
  exact IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hi).symm

/-- A homotopy retract of a path connected space is path connected. -/
theorem pathConnectedSpace_of_retract (h : (ρ.comp s).Homotopic (ContinuousMap.id A))
    [PathConnectedSpace B] [Nonempty A] : PathConnectedSpace A := by
  obtain ⟨H⟩ := h
  have hj : ∀ a, Joined (ρ (s a)) a := fun a => ⟨H.evalAt a⟩
  exact ⟨inferInstance, fun a a' => (hj a).symm.trans
    (((PathConnectedSpace.joined (s a) (s a')).map ρ.continuous).trans (hj a'))⟩

end Groups

end FurtherProofs.StabilisationBall

end
