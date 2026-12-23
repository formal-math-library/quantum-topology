/-
Links in the product of the circle with the 2-sphere which consist of two fibres and small circles.
-/
import Canon.Lemmas.Manifold.EquationSystem.Pull
import Canon.Lemmas.Manifold.EquationSystem.Unique
import Canon.Lemmas.Manifold.ImplantDiffeomorph
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Point
import Canon.Lemmas.FurtherProofs.SplitCircles.PoleMap

/-!
# Two fibres and small circles

A link in the product of the circle with the 2-sphere consists of the fibres over the poles and of
circles in a small ball, which are unlinked.  A diffeomorphism carries it to the zeros of a standard
function.  Off the ball it is a half turn of the sphere.

## Main definition

* `FurtherProofs.SingularCube.poleTurn`: the half turn.

## Main result

* `FurtherProofs.SingularCube.exists_diffeomorph_rowBump`
-/

open Function Manifold Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

open SplitCircles

/-- The unit sphere of 3-space. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private theorem norm_sq_eq (n : S2) : n.1 0 ^ 2 + n.1 1 ^ 2 + n.1 2 ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq n.1
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_three] at h
  simpa using h.symm

/-- The half turn of the sphere about its first axis. -/
private def turnSphere (n : S2) : S2 :=
  ⟨!₂[n.1 0, -n.1 1, -n.1 2], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simpa using norm_sq_eq n⟩

private theorem turnSphere_turnSphere (n : S2) : turnSphere (turnSphere n) = n := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i <;> simp [turnSphere]

private theorem contMDiff_turnSphere : ContMDiff (𝓡 2) (𝓡 2) ∞ turnSphere := by
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  refine ContMDiff.codRestrict_sphere (n := 2) (f := fun n : S2 => (turnSphere n).1) ?_
    fun n => (turnSphere n).2
  have h1 : ContDiff ℝ ∞ fun n : EuclideanSpace ℝ (Fin 3) =>
      (!₂[n 0, -n 1, -n 2] : EuclideanSpace ℝ (Fin 3)) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact (by fun_prop : ContDiff ℝ ∞ fun n : EuclideanSpace ℝ (Fin 3) => n 0)
    · exact (by fun_prop : ContDiff ℝ ∞ fun n : EuclideanSpace ℝ (Fin 3) => -n 1)
    · exact (by fun_prop : ContDiff ℝ ∞ fun n : EuclideanSpace ℝ (Fin 3) => -n 2)
  exact h1.contMDiff.comp contMDiff_coe_sphere

/-- **The half turn** of the sphere about the axis through the poles. -/
def poleTurn : (Circle × S2) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 2), (𝓡 1).prod (𝓡 2)⟯ (Circle × S2) where
  toFun u := (u.1, turnSphere u.2)
  invFun u := (u.1, turnSphere u.2)
  left_inv u := Prod.ext rfl (turnSphere_turnSphere u.2)
  right_inv u := Prod.ext rfl (turnSphere_turnSphere u.2)
  contMDiff_toFun := contMDiff_fst.prodMk (contMDiff_turnSphere.comp contMDiff_snd)
  contMDiff_invFun := contMDiff_fst.prodMk (contMDiff_turnSphere.comp contMDiff_snd)

theorem poleTurn_apply (u : Circle × S2) :
    (poleTurn u).1 = u.1 ∧ (poleTurn u).2.1 = !₂[u.2.1 0, -u.2.1 1, -u.2.1 2] := ⟨rfl, rfl⟩

variable {K : Set ℝ} {r R : ℝ} {g : ℝ × ℝ → ℝ}

section

variable {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 100)
include hε hε'

private theorem isNeckPoint_of_norm_le {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ≤ 5) :
    IsNeckPoint ε x (neckPoint ε x) ∧ ∀ i, |ε * x i| < 1 / 10 := by
  have h1 (i : Fin 3) : |ε * x i| < 1 / 10 := by
    rw [abs_mul, abs_of_pos hε, ← Real.norm_eq_abs]
    nlinarith [norm_nonneg (x i), (PiLp.norm_apply_le x i).trans hx]
  exact ⟨isNeckPoint_neckPoint ((h1 0).trans (by norm_num)), h1⟩

/-- The small circles of the standard function in the coordinates of the turned ball. -/
private theorem exists_neckPoint_iff
    (hK : ∀ y ∈ Icc (-Real.pi) Real.pi, ∀ z, g (y, z) = 1 → y ^ 2 + z ^ 2 < (4 * ε) ^ 2)
    {u : Circle × S2} : (0 < u.2.1 1 ∧ u.2.1 2 = 0 ∧ g (Complex.arg u.1, u.2.1 0) = 1) ↔
      ∃ x, ‖x‖ < 4 ∧ x 2 = 0 ∧ g (ε * x 1, ε * x 0) = 1 ∧ poleTurn (neckPoint ε x) = u := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    let x : EuclideanSpace ℝ (Fin 3) := !₂[u.2.1 0 / ε, Complex.arg u.1 / ε, 0]
    have hx0 : ε * x 0 = u.2.1 0 := mul_div_cancel₀ _ hε.ne'
    have hx1 : ε * x 1 = Complex.arg u.1 := mul_div_cancel₀ _ hε.ne'
    have hx : ‖x‖ < 4 := by
      have h4 := hK _ ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩ _ h3
      rw [← hx0, ← hx1] at h4
      refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      have h5 : ε ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) < ε ^ 2 * 4 ^ 2 := by
        have : x 2 = 0 := rfl
        rw [this]
        linarith
      exact lt_of_mul_lt_mul_left h5 (sq_nonneg ε)
    refine ⟨x, hx, rfl, by rw [hx0, hx1]; exact h3, ?_⟩
    obtain ⟨⟨h4, h5, s, hs, h6⟩, -⟩ := isNeckPoint_of_norm_le hε hε' (by linarith : ‖x‖ ≤ 5)
    have hx2 : x 2 = 0 := rfl
    rw [hx2, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, Complex.ext_iff]
      at h6
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero] at h6
    refine Prod.ext ?_ (Subtype.ext ?_)
    · rw [(poleTurn_apply _).1, h4, hx1, Circle.exp_arg]
    · have h8 := norm_sq_eq (neckPoint ε x).2
      have h9 := norm_sq_eq u.2
      rw [(poleTurn_apply _).2, h5, h6.1, h6.2, hx0]
      rw [h5, h6.1, h6.2, hx0] at h8
      rw [h2] at h9
      have h10 : s = u.2.1 1 := (sq_eq_sq₀ hs.le h1.le).1 (by linarith)
      refine PiLp.ext fun i => ?_
      fin_cases i
      · rfl
      · simpa using h10
      · simpa using h2.symm
  · rintro ⟨x, hx, h2, h3, rfl⟩
    obtain ⟨⟨h4, h5, s, hs, h6⟩, h7⟩ := isNeckPoint_of_norm_le hε hε' (by linarith : ‖x‖ ≤ 5)
    rw [h2, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, Complex.ext_iff]
      at h6
    simp only [Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero] at h6
    have h8 : Complex.arg (neckPoint ε x).1 = ε * x 1 := by
      have := abs_lt.1 (h7 1)
      rw [h4, Circle.arg_exp (by linarith [Real.two_le_pi]) (by linarith [Real.two_le_pi])]
    rw [(poleTurn_apply _).1, (poleTurn_apply _).2, h8]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h5, h6, neg_neg,
      neg_zero]
    exact ⟨hs, trivial, h3⟩

end

/-- **Two fibres and small circles.**  A diffeomorphism carries the link, with its local equations,
to the zeros of a standard function.  Off a ball it is the half turn. -/
theorem exists_diffeomorph_rowBump {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 100)
    (hg : IsRowBump K r R g) (hR : R < 1)
    (hK : ∀ y ∈ Icc (-Real.pi) Real.pi, ∀ z, g (y, z) = 1 → y ^ 2 + z ^ 2 < (4 * ε) ^ 2)
    {S : Set (Circle × S2)} {ι : Type*} {V : ι → Set (Circle × S2)} {f : ι → Circle × S2 → ℂ}
    (h : IsEquationSystem ((𝓡 1).prod (𝓡 2)) S V f) (hV : S ⊆ ⋃ i, V i)
    (h0 : ∀ i, ∀ u ∈ V i, |u.2.1 0| = 1 →
      IsConformalAt ((𝓡 1).prod (𝓡 2)) (f i) (fun u => ⟨u.2.1 1, u.2.1 2⟩) u)
    (ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3)) (hψ : ∀ x, 4 ≤ ‖x‖ → ψ x = x)
    (hS : ∀ u, u ∈ S ↔ |u.2.1 0| = 1 ∨
      ∃ x, IsNeckPoint ε (ψ x) u ∧ ‖x‖ < 4 ∧ x 2 = 0 ∧ g (ε * x 1, ε * x 0) = 1) :
    ∃ Θ : (Circle × S2) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 2), (𝓡 1).prod (𝓡 2)⟯ (Circle × S2),
      (∀ u, (∀ x, IsNeckPoint ε x (poleTurn u) → 5 ≤ ‖x‖) → Θ u = poleTurn u) ∧
        ∀ i u, Θ u ∈ V i →
          IsConformalAt ((𝓡 1).prod (𝓡 2)) (f i ∘ Θ) (fun u => (poleMap g u).1) u := by
  have hpi := Real.two_le_pi
  have hq {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ ball 0 5) :=
    isNeckPoint_of_norm_le hε hε' (mem_ball_zero_iff.1 hx).le
  have hql (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ ball 0 5) :=
    isLocalDiffeomorphAt_neckPoint hε.ne' (((hq hx).2 0).trans (by norm_num))
  have hinj : InjOn (neckPoint ε) (ball 0 5) := fun x hx y hy hxy =>
    (hq hx).1.eq hε.ne' (hxy ▸ (hq hy).1) (fun i => ((hq hx).2 i).trans (by linarith))
      fun i => ((hq hy).2 i).trans (by linarith)
  have h45 : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4 ⊆ ball 0 5 :=
    closedBall_subset_ball (by norm_num)
  obtain ⟨Ψ, hΨ0, hΨ⟩ := exists_diffeomorph_extend_of_injOn (I := (𝓡 1).prod (𝓡 2)) isOpen_ball
    hql hinj (isCompact_closedBall 0 4) h45 ψ
    fun x hx => hψ x (by rw [mem_closedBall_zero_iff] at hx; linarith)
  let Φ := poleTurn.trans Ψ
  -- near the poles nothing is changed
  have hpole {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ ball 0 5) :
      |(neckPoint ε x).2.1 0| < 1 / 10 := by
    rw [(hq hx).1.2.1]
    exact (hq hx).2 0
  have hturn (u : Circle × S2) : |(poleTurn u).2.1 0| = |u.2.1 0| := rfl
  have hΦ0 (u) (hu : 1 / 10 ≤ |u.2.1 0|) : Φ u = poleTurn u :=
    hΨ0 (poleTurn u) fun ⟨x, hx, e⟩ => by
      rw [← hturn, ← e] at hu
      exact hu.not_gt (hpole (h45 hx))
  have hψ' {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ ball 0 5) : ψ x ∈ ball 0 5 := by
    by_contra h1
    have h2 : ψ x = x := ψ.injective (hψ _ (by
      rw [mem_ball_zero_iff, not_lt] at h1
      linarith))
    exact h1 (h2.symm ▸ hx)
  have h3 {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ < 4) : x ∈ ball 0 5 :=
    mem_ball_zero_iff.2 (by linarith)
  have hS' (u) : Φ u ∈ S ↔ (poleMap g u).1 = 0 := by
    rw [poleMap_fst_eq_zero_iff hg, exists_neckPoint_iff hε hε' hK, hS]
    refine or_congr ⟨fun h1 => ?_, fun h1 => ?_⟩ ⟨?_, ?_⟩
    · have h2 : Ψ (Φ u) = Φ u := hΨ0 _ fun ⟨x, hx, e⟩ => by
        have := hpole (h45 hx)
        rw [e, h1] at this
        norm_num at this
      have h3 : poleTurn u = Φ u := Ψ.injective h2.symm
      rw [← hturn, h3, h1]
    · rw [hΦ0 u (by rw [h1]; norm_num), hturn, h1]
    · rintro ⟨x, h1, h2, h4, h6⟩
      have h5 : Ψ (poleTurn u) = Ψ (neckPoint ε x) := h1.eq_neckPoint.2.trans (hΨ x (h3 h2)).symm
      refine ⟨x, h2, h4, h6, ?_⟩
      rw [← Ψ.injective h5]
      exact poleTurn.left_inv u
    · rintro ⟨x, h1, h2, h4, rfl⟩
      refine ⟨x, ?_, h1, h2, h4⟩
      have h5 : Φ (poleTurn (neckPoint ε x)) = Ψ (neckPoint ε x) :=
        congrArg Ψ (poleTurn.left_inv (neckPoint ε x))
      rw [h5, hΨ x (h3 h1)]
      exact (hq (hψ' (h3 h1))).1
  have hgm := isHopfMap_poleMap hg hR
  have he : IsEquation ((𝓡 1).prod (𝓡 2)) (Φ ⁻¹' S) fun u => (poleMap g u).1 :=
    ⟨contDiff_fst.contMDiff.comp hgm.contMDiff, fun u => (hS' u).symm,
      fun u hu => hgm.surjective_fst ((hS' u).1 hu)⟩
  have hsys := h.comp_isLocalDiffeomorph Φ.isLocalDiffeomorph
  obtain ⟨e, he', hec⟩ := he.exists_isConformalAt isClosed_univ hsys fun u hu => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hV hu.1)
    exact mem_iUnion.2 ⟨i, hi⟩
  let O : Set (Circle × S2) := poleTurn ⁻¹' (neckPoint ε '' ball 0 5)
  have hn : Continuous fun u : Circle × S2 => |u.2.1 0| := by fun_prop
  have hO : IsOpen O := by
    refine IsOpen.preimage poleTurn.continuous (isOpen_iff_mem_nhds.2 ?_)
    rintro _ ⟨x, hx, rfl⟩
    rw [← (hql x hx).map_nhds_eq']
    exact Filter.image_mem_map (isOpen_ball.mem_nhds hx)
  have hOn {u} (hu : u ∈ O) : |u.2.1 0| < 1 / 10 := by
    obtain ⟨x, hx, e⟩ := hu
    rw [← hturn, ← e]
    exact hpole hx
  have hSO {u} (hu : Φ u ∈ S) : |u.2.1 0| = 1 ∨ u ∈ O := by
    rw [hS', poleMap_fst_eq_zero_iff hg, exists_neckPoint_iff hε hε' hK] at hu
    refine hu.imp id ?_
    rintro ⟨x, h1, -, -, rfl⟩
    exact ⟨x, h3 h1, (poleTurn.left_inv (neckPoint ε x)).symm⟩
  have hSO' : IsCompact (Φ ⁻¹' S ∩ O) := by
    have h1 : Φ ⁻¹' S ∩ O = Φ ⁻¹' S ∩ {u | |u.2.1 0| ≤ 1 / 10} := by
      ext u
      refine and_congr_right fun hu => ⟨fun h1 => (hOn h1).le, fun h1 => ?_⟩
      exact (hSO hu).resolve_left fun h2 => by linarith [mem_ofPred.1 h1]
    rw [h1]
    exact (he.isClosed.inter (isClosed_le hn continuous_const)).isCompact
  obtain ⟨χ, -, hχ, hχe⟩ := he'.exists_isotopy he hO hSO' fun u hu => by
    have h1 := (hSO hu.1).resolve_right hu.2
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hV hu.1)
    have h2 : ∀ᶠ w : Circle × S2 in 𝓝 u, max R (1 / 2) < |w.2.1 0| :=
      hn.continuousAt.eventually_const_lt (by simp only [h1]; exact max_lt hR (by norm_num))
    have h4 : Φ u = poleTurn u := hΦ0 u (by rw [h1]; norm_num)
    refine (hec i u ⟨hi, trivial⟩).trans ((((h0 i (poleTurn u) (h4 ▸ hi)
      (by rw [hturn, h1])).comp poleTurn.contMDiff).congr ?_ .rfl).trans
        ⟨fun _ => -1, .of_forall fun _ => contMDiffAt_const, by norm_num, .inl ?_⟩)
    · filter_upwards [h2] with w hw
      exact congrArg (f i) (hΦ0 w (by linarith [le_max_right R (1 / 2)]))
    · filter_upwards [h2] with w hw
      have h6 : g (Complex.arg w.1, w.2.1 0) = 0 :=
        hg.eq_zero _ fun c _ => .inr ((le_max_left R _).trans hw.le)
      simp [poleMap, h6, (poleTurn_apply w).2, Complex.ext_iff]
  refine ⟨(χ 1).trans Φ, fun u hu => ?_, fun i u hu =>
    ((hec i (χ 1 u) ⟨hu, trivial⟩).symm.comp (χ 1).contMDiff).trans (hχe u)⟩
  change Φ (χ 1 u) = poleTurn u
  rw [hχ 1 u (.inl ?_)]
  · refine hΨ0 _ ?_
    rintro ⟨x, hx, e⟩
    have := hu x (e ▸ (hq (h45 hx)).1)
    rw [mem_closedBall_zero_iff] at hx
    linarith
  · rintro ⟨x, hx, e⟩
    have := hu x (e ▸ (hq hx).1)
    rw [mem_ball_zero_iff] at hx
    linarith

end FurtherProofs.SingularCube
