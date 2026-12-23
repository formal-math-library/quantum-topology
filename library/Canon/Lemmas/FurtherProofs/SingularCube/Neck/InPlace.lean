/-
Collars of necks in surfaces which stand still near them.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.ArcTube
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Collar
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Link
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Moving

/-!
# Necks round the core and a ball

In the line times a solid torus with a tongue lies a surface.  It contains the core, and everything
else lies in the ball at the end of the tongue, where it changes for a short time only.  The neck
which goes round the core and the ball is the product of the circle with the 2-sphere.  It meets the
surface in two fibres and in curves in a small ball.  If these are small circles up to a
diffeomorphism, then the surface is near the neck the product of an interval with the zeros of a
standard function.  Where the surface in the tongue stands still, the intervals go along the line.

## Main definition

* `FurtherProofs.SingularCube.IsPlaceSurface`: the surface.

## Main result

* `FurtherProofs.SingularCube.IsPlaceSurface.exists_isNeckCollar`
-/

open Function Manifold Metric Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

open SplitCircles

/-- The unit sphere of 3-space. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The surface `S` with the local equations `f i` consists of the core of the solid torus and of a
part in the ball of radius `m` at the end of the tongue.  There it is the surface `P`, when and
where that stands still. -/
structure IsPlaceSurface (ε m : ℝ) (P : Set (ℝ × EuclideanSpace ℝ (Fin 3)))
    (S : Set (ℝ × (Circle × ℂ))) {ι : Type*} (U : ι → Set (ℝ × (Circle × ℂ)))
    (f : ι → ℝ × (Circle × ℂ) → ℂ) : Prop where
  isEquationSystem : IsEquationSystem (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) S U f
  isClosed : IsClosed S
  exists_mem (p : ℝ × (Circle × ℂ)) : ∃ i, p ∈ U i
  isConformalAt {i : ι} {p : ℝ × (Circle × ℂ)} : p ∈ U i → p.2.2 = 0 →
    IsConformalAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) (f i) (fun p => p.2.2) p
  eq_zero {p : ℝ × (Circle × ℂ)} : ‖p.2.2‖ ≤ 1 → p ∈ S → p.2.2 = 0
  notMem {t : ℝ} {q : EuclideanSpace ℝ (Fin 3)} : m < ‖q‖ → q 1 ≤ 0 → -1 ≤ 2 * ε * q 1 →
    q 0 ^ 2 + q 2 ^ 2 ≤ m + |q 1| → (t, tonguePoint ε q) ∉ S
  mem_iff {t : ℝ} {q : EuclideanSpace ℝ (Fin 3)} : ‖q‖ ≤ m → 3 / 4 ≤ |t| ∨ 7 / 8 ≤ ‖q‖ ^ 2 →
    ((t, tonguePoint ε q) ∈ S ↔ (t, q) ∈ P)

/-- The coordinates of the tongue at the two scales. -/
private theorem tonguePoint_sqrt_mul (ε : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    tonguePoint (√3 * ε) ((√3)⁻¹ • p) = tonguePoint ε p := by
  rw [← tonguePoint_smul, smul_smul, mul_assoc, mul_comm ε, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul, tonguePoint_smul]

section

variable {K ε m : ℝ}

private theorem norm_inv_sqrt_smul_sq (v : EuclideanSpace ℝ (Fin 3)) :
    ‖(√3)⁻¹ • v‖ ^ 2 = (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) / 3 := by
  rw [norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  ring

private theorem norm_ballPoint_lt (hK : 0 < K) (hm : 0 ≤ m) (hmK : 27 / K ^ 2 + 6 ≤ m ^ 2)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ < 4) : ‖(ballPoint K x).2‖ < m := by
  set y := (9 - ‖x‖ ^ 2) / K with hy
  have h1 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have h2 : ‖x‖ ^ 2 < 16 := by nlinarith [norm_nonneg x]
  have h3 : ‖(ballPoint K x).2‖ ^ 2 = (x 1 ^ 2 + y ^ 2 + x 2 ^ 2) / 3 := norm_inv_sqrt_smul_sq _
  have h4 : y ^ 2 ≤ 81 / K ^ 2 := by
    rw [hy, div_pow]
    gcongr
    nlinarith [sq_nonneg ‖x‖]
  refine lt_of_pow_lt_pow_left₀ 2 hm ?_
  rw [h3]
  have h5 : 81 / K ^ 2 = 3 * (27 / K ^ 2) := by ring
  nlinarith [sq_nonneg (x 0)]

/-- Points of the tongue which are far away in the coordinates of the neck. -/
private theorem tongue_bound (hK : 0 < K) (hK' : K ≤ 1) {x : EuclideanSpace ℝ (Fin 3)} {y : ℝ}
    (h4 : 4 ≤ ‖x‖) (hx : K * y ≤ 9 - ‖x‖ ^ 2) : y ≤ -7 ∧ x 1 ^ 2 + x 2 ^ 2 ≤ 9 - y := by
  have h1 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have h2 : y ≤ -7 := by nlinarith
  exact ⟨h2, by nlinarith [sq_nonneg (x 0)]⟩

end

namespace IsPlaceSurface

variable {K ε m : ℝ} {P : Set (ℝ × EuclideanSpace ℝ (Fin 3))} {S : Set (ℝ × (Circle × ℂ))}
  {ι : Type*} {U : ι → Set (ℝ × (Circle × ℂ))} {f : ι → ℝ × (Circle × ℂ) → ℂ}
  {j : Circle × S2 → ℝ × (Circle × ℂ)} {F : ℝ × (Circle × ℂ) → ℝ}
  (hS : IsPlaceSurface (√3 * ε) m P S U f)
  (hm : 5 ≤ m) (hε : 0 < ε) (hK : 0 < K) (hK' : K ≤ 1) (hP : IsStillNearNeck P)
include hS

include hm hK hK' hP in
/-- In the tongue the surface meets the neck only in the ball. -/
private theorem norm_lt {x : EuclideanSpace ℝ (Fin 3)} {y : ℝ} (hy : -1 ≤ 2 * ε * y)
    (hx : K * y ≤ 9 - ‖x‖ ^ 2) (h : (x 0, tonguePoint ε !₂[x 1, y, x 2]) ∈ S) : ‖x‖ < 4 := by
  by_contra! h4
  obtain ⟨hy7, h2⟩ := tongue_bound hK hK' h4 hx
  set v : EuclideanSpace ℝ (Fin 3) := !₂[x 1, y, x 2] with hv
  have hp (i : Fin 3) : ((√3)⁻¹ • v) i = v i / √3 := by simp [div_eq_inv_mul]
  have hpn : ‖(√3)⁻¹ • v‖ ^ 2 = (x 1 ^ 2 + y ^ 2 + x 2 ^ 2) / 3 := norm_inv_sqrt_smul_sq v
  rw [← tonguePoint_sqrt_mul] at h
  rcases lt_or_ge m ‖(√3)⁻¹ • v‖ with h5 | h5
  · refine hS.notMem h5 ?_ ?_ ?_ h
    · exact (hp 1).trans_le
        (div_nonpos_of_nonpos_of_nonneg (show y ≤ 0 by linarith) (by positivity))
    · rw [hp, show 2 * (√3 * ε) * (v 1 / √3) = 2 * ε * v 1 by field_simp]
      exact hy
    · have h6 : |y / √3| = -y / √3 := by
        rw [abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), neg_div]
      have h7 : -y / 3 ≤ -y / √3 := by
        gcongr
        · linarith
        · exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      rw [hp, hp, hp, div_pow, div_pow, Real.sq_sqrt (by norm_num)]
      show x 1 ^ 2 / 3 + x 2 ^ 2 / 3 ≤ m + |y / √3|
      linarith
  · have h7 : 7 / 8 ≤ ‖(√3)⁻¹ • v‖ ^ 2 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    have h6 := hP.sq_le h7 ((hS.mem_iff h5 (.inr h7)).1 h)
    rw [hp, hp, hp, div_pow, div_pow, div_pow, ← add_div,
      div_le_div_iff_of_pos_right (by positivity)] at h6
    have h7 : y ^ 2 ≤ x 1 ^ 2 + x 2 ^ 2 := h6
    nlinarith

variable (hmK : 27 / K ^ 2 + 6 ≤ m ^ 2)

include hm hε hK hK' hP hmK in
/-- The neck is transverse to the surface in the ball. -/
private theorem surjective_mfderiv {i : ι} {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ < 4)
    (h : neckBall K ε x ∈ U i ∩ S) :
    Surjective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ) (f i ∘ neckBall K ε) x) := by
  let W : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ × (Circle × ℂ) := Prod.map id (tonguePoint (√3 * ε))
  have hW : IsLocalDiffeomorph 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
      (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) ∞ W := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact IsLocalDiffeomorph.prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
      (isLocalDiffeomorph_tonguePoint_of_ne_zero (by positivity))
  have hWx (x) : neckBall K ε x = W (ballPoint K x) :=
    Prod.ext rfl (tonguePoint_sqrt_mul ε _).symm
  have h1 : f i ∘ neckBall K ε = (f i ∘ W) ∘ ballPoint K := funext fun x => congrArg (f i) (hWx x)
  rw [hWx] at h
  have hg := ((hS.isEquationSystem.contMDiffOn i).contMDiffAt
    ((hS.isEquationSystem.isOpen i).mem_nhds h.1)).mdifferentiableAt (by simp)
  have h2 := mfderiv_comp (ballPoint K x) hg (hW.mdifferentiable (by simp) _)
  have h3 : ∀ᶠ z in 𝓝 (ballPoint K x), W z ∈ U i ∧ (W z ∈ S ↔ z ∈ P) := by
    have h4 : ∀ᶠ z in 𝓝 (ballPoint K x), W z ∈ U i :=
      hW.contMDiff.continuous.continuousAt ((hS.isEquationSystem.isOpen i).mem_nhds h.1)
    have h5 : ∀ᶠ z in 𝓝 (ballPoint K x), ‖z.2‖ < m :=
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
        (norm_ballPoint_lt hK (by linarith) hmK hx)
    have h6 : ∀ᶠ z in 𝓝 (ballPoint K x), 3 / 4 ≤ |z.1| ∨ 7 / 8 ≤ ‖z.2‖ ^ 2 := by
      rcases lt_or_ge (3 / 4) |x 0| with h6 | h6
      · have h7 : ContinuousAt (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => |z.1|) (ballPoint K x) := by
          fun_prop
        exact (h7.eventually (lt_mem_nhds h6)).mono fun z hz => .inl hz.le
      · have h7 : ContinuousAt (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => ‖z.2‖ ^ 2)
          (ballPoint K x) := by fun_prop
        exact (h7.eventually (lt_mem_nhds (lt_norm_ballPoint_sq hK hK' h6))).mono
          fun z hz => .inr hz.le
    filter_upwards [h4, h5, h6] with z h4 h5 h6
    exact ⟨h4, hS.mem_iff h5.le h6⟩
  rw [h1, mfderiv_eq_fderiv]
  refine hP.surjective_fderiv hK hK' ?_ ?_ (h3.self_of_nhds.2.1 h.2) ?_
  · exact (hg.comp (ballPoint K x) (hW.mdifferentiable (by simp) _)).differentiableAt
  · exact h3.mono fun z hz => (hS.isEquationSystem.eq_zero_iff hz.1).trans hz.2
  · rw [← mfderiv_eq_fderiv, h2]
    exact (hS.isEquationSystem.surjective h.1 h.2).comp ((hW _).bijective_mfderiv (by simp)).2

variable (hj : IsNeckMap K ε j F)

include hj in
/-- The two fibres over the poles. -/
private theorem isConformalAt_neck {i : ι} {u : Circle × S2} (hu : |u.2.1 0| = 1) (h : j u ∈ U i) :
    IsConformalAt ((𝓡 1).prod (𝓡 2)) (f i ∘ j) (fun u => ⟨u.2.1 1, u.2.1 2⟩) u :=
  hj.isConformalAt_comp hu (hS.isConformalAt h ((hj.apply_snd_snd_eq_zero_iff u).2 hu))

include hm hε hK hK' hP hmK hj in
/-- The neck meets the surface in the two fibres over the poles and in the ball. -/
private theorem apply_mem_iff (u : Circle × S2) : j u ∈ S ↔
    |u.2.1 0| = 1 ∨ ∃ x, IsNeckPoint ε x u ∧ ‖x‖ < 4 ∧ ballPoint K x ∈ P := by
  refine (hj.apply_mem_iff hε (fun p _ hp => ?_) (fun p _ => hS.eq_zero)
    (fun x y => hS.norm_lt hm hK hK' hP) u).trans (or_congr_right
      (exists_congr fun x => and_congr_right fun _ => and_congr_right fun hx => ?_))
  · obtain ⟨i, hi⟩ := hS.exists_mem p
    exact (hS.isEquationSystem.eq_zero_iff hi).1 ((hS.isConformalAt hi hp).eq_zero_iff.2 hp)
  · rw [neckBall, ← tonguePoint_sqrt_mul]
    refine hS.mem_iff (norm_ballPoint_lt hK (by linarith) hmK hx).le ?_
    rcases le_total (3 / 4) |x 0| with h | h
    exacts [.inl h, .inr (lt_norm_ballPoint_sq hK hK' h).le]

end IsPlaceSurface

/-- The neck over the tongue is transverse to the line. -/
private theorem IsNeckMap.mul_deriv_pos_of_eq {K ε : ℝ} {j : Circle × S2 → ℝ × (Circle × ℂ)}
    {F : ℝ × (Circle × ℂ) → ℝ} (hj : IsNeckMap K ε j F) (hε : 0 < ε) (hε' : ε ≤ 1 / 100)
    (hK : 0 < K) (hK' : K ≤ 1 / 2) {u : Circle × S2} {q : EuclideanSpace ℝ (Fin 3)}
    (hq : ‖q‖ ≤ 5 / 2) (h : (j u).2 = tonguePoint ε q) :
    1 ≤ |(j u).1| ∧ 0 < (j u).1 * deriv (fun t => F (t, (j u).2)) (j u).1 := by
  have hqi (i : Fin 3) : |q i| ≤ 5 / 2 := (PiLp.norm_apply_le q i).trans hq
  have hq1 := (abs_le.1 (hqi 1)).1
  have hπ := Real.two_le_pi
  have hinj {x : EuclideanSpace ℝ (Fin 3)} {y : ℝ} (hx : (ε * ‖x‖) ^ 2 < 1)
      (h1 : tonguePoint ε q = tonguePoint ε !₂[x 1, y, x 2]) : q = !₂[x 1, y, x 2] := by
    have h2 (i : Fin 3) : |ε * x i| < Real.pi := by
      rw [sq_lt_one_iff_abs_lt_one, abs_of_nonneg (by positivity)] at hx
      rw [abs_mul, abs_of_pos hε]
      nlinarith [PiLp.norm_apply_le x i, Real.norm_eq_abs (x i)]
    have h3 (i : Fin 3) : |ε * q i| < Real.pi := by
      rw [abs_mul, abs_of_pos hε]
      nlinarith [hqi i, abs_nonneg (q i)]
    rw [← tonguePoint_smul, ← tonguePoint_smul ε !₂[x 1, y, x 2]] at h1
    exact smul_right_injective _ hε.ne' (injOn_tonguePoint_of_abs_lt ⟨h3 0, h3 2⟩ ⟨h2 1, h2 2⟩ h1)
  have h0 (p : EuclideanSpace ℝ (Fin 3)) : (tonguePoint ε p).2 ≠ 0 := by simp [tonguePoint]
  have h1 := (hj.apply_mem_iff (S := {p | p.2.2 = 0 ∨ p.2 = tonguePoint ε q}) hε
    (fun p _ hp => .inl hp) (fun p _ hp h1 => h1.resolve_right fun h1 => ?_)
    (fun x y hy hx h1 => ?_) u).1 (.inr h)
  · obtain h1 | ⟨x, hx, hx4, -⟩ := h1
    · exact absurd (h ▸ (hj.apply_snd_snd_eq_zero_iff u).2 h1) (h0 q)
    · have h2 := hj.apply_of_isNeckPoint u x hx (by linarith)
      have h3 : ε * ‖x‖ ≤ 1 / 100 * 4 := by gcongr
      have h4 := hinj (pow_lt_one₀ (by positivity) (by linarith) two_ne_zero)
        (h.symm.trans (congrArg Prod.snd h2))
      have h5 : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have h6 : ‖x‖ ^ 2 = x 0 ^ 2 + q 0 ^ 2 + q 2 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, h4]
        rfl
      have h7 : q 1 * K = 9 - ‖x‖ ^ 2 := (eq_div_iff hK.ne').1 (congrArg (· 1) h4)
      have h8 : ‖q‖ ^ 2 ≤ (5 / 2) ^ 2 := by gcongr
      have h9 : q 1 * K ≤ 5 / 2 * K := by
        gcongr
        exact (abs_le.1 (hqi 1)).2
      have h10 : 1 ≤ x 0 ^ 2 := by linarith [sq_nonneg (q 1)]
      rw [h2]
      exact ⟨(one_le_sq_iff_one_le_abs _).1 h10, hj.mul_deriv_pos x (by linarith)
        fun h0 => by norm_num [h0] at h10⟩
  · rw [h1, ← tonguePoint_smul, norm_tonguePoint, Real.exp_le_one_iff] at hp
    have h2 : ε * -(5 / 2) ≤ ε * q 1 := by gcongr
    have h3 : (ε • q) 1 = ε * q 1 := rfl
    linarith
  · have h2 : K * ε * -1 ≤ K * ε * (2 * ε * y) := by gcongr
    have h3 : q 1 = y := congrArg (· 1) (hinj (x := x) (y := y)
      (by nlinarith [mul_nonneg (sq_nonneg ε) (sub_nonneg.2 hx)]) (h1.resolve_left (h0 _)).symm)
    nlinarith

/-- **Collars of the neck.**  Along a collar the surface is the product of an interval with the
zeros of a standard function.  The collar goes along the line over the closed part `C` of the tongue
where the surface stands still. -/
theorem IsPlaceSurface.exists_isNeckCollar {K ε m : ℝ} {P : Set (ℝ × EuclideanSpace ℝ (Fin 3))}
    {S : Set (ℝ × (Circle × ℂ))} {ι : Type*} {U : ι → Set (ℝ × (Circle × ℂ))}
    {f : ι → ℝ × (Circle × ℂ) → ℂ} {j : Circle × S2 → ℝ × (Circle × ℂ)} {F : ℝ × (Circle × ℂ) → ℝ}
    (hS : IsPlaceSurface (√3 * ε) m P S U f) (hm : 5 ≤ m) (hε : 0 < ε) (hK : 0 < K)
    (hK' : K ≤ 1 / 2) (hP : IsStillNearNeck P)
    (hmK : 27 / K ^ 2 + 6 ≤ m ^ 2) (hj : IsNeckMap K ε j F) (hε' : ε ≤ 1 / 100) {A : Set ℝ}
    {r R : ℝ} {g : ℝ × ℝ → ℝ} (hg : IsRowBump A r R g) (hR : R < 1)
    (hA : ∀ y ∈ Icc (-Real.pi) Real.pi, ∀ z, g (y, z) = 1 → y ^ 2 + z ^ 2 < (4 * ε) ^ 2)
    (ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3)) (hψ : ∀ x, 4 ≤ ‖x‖ → ψ x = x)
    (hψP : ∀ x, ‖x‖ < 4 → (ballPoint K (ψ x) ∈ P ↔ x 2 = 0 ∧ g (ε * x 1, ε * x 0) = 1))
    {O : Set (ℝ × (Circle × ℂ))} (hO : IsOpen O) (hjO : range j ⊆ O) {C : Set (Circle × ℂ)}
    (hC : IsClosed C) (hCε : C ⊆ tonguePoint ε '' closedBall 0 2)
    (hCf : ∀ i t, ∀ x ∈ C, 1 ≤ |t| → (t, x) ∈ U i →
      ∃ h : Circle × ℂ → ℂ, IsConformalAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod 𝓘(ℝ, ℂ))) (f i)
        (h ∘ Prod.snd) (t, x)) :
    ∃ c δ, IsNeckCollar ε j F c ∧ 0 < δ ∧
      (∀ p : ℝ × (Circle × S2), p.1 ∈ Ioo (-1 : ℝ) 1 → c p ∈ O ∧ ∀ i, c p ∈ U i →
        IsConformalAt (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 2))) (f i ∘ c)
          (fun q => (poleMap g q.2).1) p) ∧
      ∀ p : ℝ × (Circle × S2), p.1 ∈ Ioo (-1 : ℝ) 1 → (c p).2 ∈ C → (c p).2 = (c (0, p.2)).2 ∧
        ((c (0, p.2)).1 < 0 ∧ (c p).1 = (c (0, p.2)).1 - δ * p.1 ∨
          0 < (c (0, p.2)).1 ∧ (c p).1 = (c (0, p.2)).1 + δ * p.1) := by
  have hK1 : K ≤ 1 := hK'.trans (by norm_num)
  have hψ4 (x) (hx : ‖x‖ < 4) : ‖ψ x‖ < 4 := by
    by_contra! h
    exact (ψ.injective (hψ _ h) ▸ h).not_gt hx
  have hψ4' (x) (hx : ‖x‖ < 4) : ‖ψ.symm x‖ < 4 := by
    by_contra! h
    have h1 := hψ _ h
    rw [ψ.apply_symm_apply] at h1
    rw [← h1] at h
    exact h.not_gt hx
  have hsys := hj.isEquationSystem hε hS.isEquationSystem (fun _ _ hp _ => hS.isConformalAt hp)
    (fun _ _ => hS.eq_zero) (fun _ _ => hS.norm_lt hm hK hK1 hP)
    fun _ _ hx h => hS.surjective_mfderiv hm hε hK hK1 hP hmK hx h
  obtain ⟨Θ, hΘ0, hΘ⟩ := exists_diffeomorph_rowBump hε hε' hg hR hA hsys
    (fun u _ => mem_iUnion.2 (hS.exists_mem _)) (fun i u hu h => hS.isConformalAt_neck hj h hu) ψ hψ
    fun u => (hS.apply_mem_iff hm hε hK hK1 hP hmK hj u).trans
      (or_congr_right ⟨fun ⟨x, h1, h2, h3⟩ => ⟨ψ.symm x, (ψ.apply_symm_apply x).symm ▸ h1,
        hψ4' x h2, (hψP _ (hψ4' x h2)).1 ((ψ.apply_symm_apply x).symm ▸ h3)⟩,
          fun ⟨x, h1, h2, h3⟩ => ⟨ψ x, h1, hψ4 x h2, (hψP x h2).2 h3⟩⟩)
  have hCq : C ⊆ tonguePoint ε '' ball 0 (5 / 2) :=
    hCε.trans (image_mono (closedBall_subset_ball (by norm_num)))
  have hqC {u : Circle × S2} (hu : (j u).2 ∈ tonguePoint ε '' ball 0 (5 / 2)) :
      1 ≤ |(j u).1| ∧ 0 < (j u).1 * deriv (fun t => F (t, (j u).2)) (j u).1 := by
    obtain ⟨q, hq, hqu⟩ := hu
    exact hj.mul_deriv_pos_of_eq hε hε' hK hK' (mem_ball_zero_iff.1 hq).le hqu.symm
  have ho := ((isLocalDiffeomorph_tonguePoint_of_ne_zero hε.ne').isOpenMap (ball 0 (5 / 2))
    isOpen_ball).preimage (continuous_snd.comp hj.contMDiff.continuous)
  obtain ⟨c, δ, hc, hδ, hc0, h⟩ := hj.exists_collar hS.isEquationSystem hS.isClosed hS.exists_mem
    hsys Θ hΘ hO hjO hC (fun u hu => (ho.eventually_mem (hCq hu)).mono fun v hv => (hqC hv).2)
    fun u hu i hi => hCf i _ _ hu (hqC (hCq hu)).1 hi
  refine ⟨c, δ, ⟨hc, fun u hu => (hc0 u).trans (congrArg j (hΘ0 u hu)), ?_,
    fun hp => (h _ hp).2.1, fun hp => (h _ hp).2.2.1⟩, hδ, fun p hp => ⟨(h p hp).1,
      (h p hp).2.2.2.1⟩, fun p hp hpC => by rw [hc0]; exact (h p hp).2.2.2.2 hpC⟩
  rw [hj.preimage_zero, ← Θ.surjective.range_comp j]
  exact congrArg range (funext hc0)

end FurtherProofs.SingularCube
