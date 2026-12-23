/-
The loop of a fractional slope on the boundary torus of a tube, and its disc in the filling.
-/
import Canon.Lemmas.FloerAnalysis.MOV.DiscTransfer
import Canon.Lemmas.HeegaardFloer.CurveFamily
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.FillingSplitting
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.SlopeLoop

/-!
# Loops of fractional slope

A function `Λ` of the longitudinal angle that grows by `2 π N` in `q` periods and whose translates
by periods never differ by a multiple of `2 π` unless the periods are a multiple of `q` gives the
loop `x ↦ (q x, Λ (q x))` of slope `N / q` on the boundary torus of a tube.  It is smoothly
embedded, the torus without it is connected, being what lies between a branch and the next one
above it, and in a filling of slope `N / q` it bounds a disc of the upper piece, being homotopic
in the torus to the straight loop of that slope.

## Main definitions

* `KnotFloer.SurgeryFormula.IsSlopeLevel`: the functions `Λ`.
* `KnotFloer.SurgeryFormula.torusLoop`: the loop.

## Main results

* `KnotFloer.SurgeryFormula.IsSlopeLevel.isSmoothEmbedding_torusLoop`.
* `KnotFloer.SurgeryFormula.IsSlopeLevel.isConnected_boundaryTorus_diff`.
* `KnotFloer.SurgeryFormula.IsSlopeLevel.exists_disc`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

/-- A function of the longitudinal angle whose graph is a simple closed curve of slope `N / q` on
the torus. -/
structure IsSlopeLevel (q : ℕ) (N : ℤ) (Λ : ℝ → ℝ) : Prop where
  pos : 0 < q
  contDiff : ContDiff ℝ ∞ Λ
  add_period : ∀ x, Λ (x + q * (2 * π)) = Λ x + N * (2 * π)
  separated : ∀ x (i l : ℤ), Λ (x + i * (2 * π)) = Λ x + l * (2 * π) → (q : ℤ) ∣ i

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {q : ℕ} {N : ℤ} {Λ : ℝ → ℝ}

/-- The point of the boundary torus with the angles `(x, θ)`. -/
def torusPoint (T : Knot.Tube K) (x θ : ℝ) : Y :=
  T 0 (x, (Circle.exp θ : ℂ))

/-- The loop of the graph of `Λ`. -/
def torusLoop (T : Knot.Tube K) (q : ℕ) (Λ : ℝ → ℝ) : Circle → Y :=
  Manifold.circleDescent fun x => torusPoint T ((q : ℝ) * x) (Λ (q * x))

/-- Two pairs of angles give one point exactly when they differ by periods. -/
theorem torusPoint_eq_iff {x y θ φ : ℝ} :
    torusPoint T x θ = torusPoint T y φ ↔
      (∃ k : ℤ, x = y + k * (2 * π)) ∧ ∃ m : ℤ, θ = φ + m * (2 * π) := by
  rw [torusPoint, torusPoint, T.apply_eq_iff,
    (show ∀ a b : Circle, (a : ℂ) = b ↔ a = b from fun a b => Subtype.coe_injective.eq_iff),
    Circle.exp_eq_exp]
  simp only [true_and]
  rw [and_comm]
  exact and_congr_left' (exists_congr fun k => sub_eq_iff_eq_add')

/-- Points of angles are in the boundary torus. -/
theorem torusPoint_mem_boundaryTorus (x θ : ℝ) : torusPoint T x θ ∈ T.boundaryTorus 0 :=
  T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe _⟩

/-- The point of the angles depends continuously on them. -/
theorem continuous_torusPoint : Continuous fun p : ℝ × ℝ => torusPoint T p.1 p.2 :=
  (T.continuous 0).comp (continuous_fst.prodMk
    (continuous_subtype_val.comp (Circle.exp.continuous.comp continuous_snd)))

namespace IsSlopeLevel

variable (h : IsSlopeLevel q N Λ)

include h

/-- The growth over several periods. -/
theorem add_int_mul (x : ℝ) (k : ℤ) :
    Λ (x + k * (q * (2 * π))) = Λ x + k * (N * (2 * π)) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have hp : Periodic (fun y => Λ y - N / q * y) (q * (2 * π)) := fun y => by
    simp only [h.add_period]
    field_simp
    ring
  have e : Λ (x + k * (q * (2 * π))) - N / q * (x + k * (q * (2 * π))) = Λ x - N / q * x :=
    hp.int_mul k x
  have h2 : (N : ℝ) / q * q = N := div_mul_cancel₀ _ hq
  linear_combination e + (k * (2 * π) : ℝ) * h2

/-- The graph closes after `q` periods. -/
theorem periodic_graph :
    Periodic (fun x => torusPoint T ((q : ℝ) * x) (Λ (q * x))) (2 * π) := fun y => by
  refine torusPoint_eq_iff.2 ⟨⟨q, by push_cast; ring⟩, N, ?_⟩
  rw [mul_add, h.add_period]

/-- The loop at an angle. -/
theorem torusLoop_exp (x : ℝ) :
    torusLoop T q Λ (Circle.exp x) = torusPoint T ((q : ℝ) * x) (Λ (q * x)) :=
  Manifold.circleDescent_exp h.periodic_graph x

/-- Where the loop passes: at the branches of `Λ`. -/
theorem mem_range_torusLoop_iff {x θ : ℝ} :
    torusPoint T x θ ∈ range (torusLoop T q Λ) ↔
      ∃ i l : ℤ, θ = Λ (x + i * (2 * π)) + l * (2 * π) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast h.pos.ne'
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨y, rfl⟩ := Circle.exp_surjective u
    rw [h.torusLoop_exp, torusPoint_eq_iff] at hu
    obtain ⟨⟨k, hk⟩, m, hm⟩ := hu
    exact ⟨k, -m, by rw [← hk, hm]; push_cast; ring⟩
  · rintro ⟨i, l, hl⟩
    refine ⟨Circle.exp ((x + i * (2 * π)) / q), ?_⟩
    rw [h.torusLoop_exp, mul_div_cancel₀ _ hq, torusPoint_eq_iff]
    exact ⟨⟨i, rfl⟩, -l, by rw [hl]; push_cast; ring⟩

/-- The loop is continuous. -/
theorem continuous_torusLoop : Continuous (torusLoop T q Λ) := by
  refine HeegaardFloer.CurveFamily.isQuotientMap_exp.continuous_iff.2 ?_
  simp only [comp_def, h.torusLoop_exp]
  exact continuous_torusPoint.comp
    ((continuous_const.mul continuous_id).prodMk (h.contDiff.continuous.comp (by fun_prop)))

/-- **The loop is smoothly embedded.** -/
theorem isSmoothEmbedding_torusLoop [T2Space Y] [IsManifold (𝓡 3) ∞ Y] :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (torusLoop T q Λ) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast h.pos.ne'
  set Θ : ℝ → ℝ := fun x => Λ (q * x) with hΘd
  have hΘ : ContDiff ℝ ∞ Θ := h.contDiff.comp (contDiff_const.mul contDiff_id)
  set z : ℝ → ℂ := fun x => (Circle.exp (Θ x) : ℂ) with hz
  have hzs : ContDiff ℝ ∞ z := by
    simp only [hz, Circle.coe_exp]
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hΘ).mul contDiff_const)
  refine Manifold.isSmoothEmbedding_circleDescent (by simp)
    ((T.contMDiff 0).comp ((contDiff_const.mul contDiff_id).contMDiff.prodMk hzs.contMDiff))
    h.periodic_graph
    (fun x h0 => ?_) fun a b hab => ?_
  · have hA : HasDerivAt (fun y : ℝ => (q : ℝ) * y) (q : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (q : ℝ)
    have hZ : HasDerivAt z (deriv z x) x := ((hzs.differentiable (by simp)) x).hasDerivAt
    have hcomp := ((T.contMDiff 0).mdifferentiable (by simp) ((q : ℝ) * x, z x)).hasMFDerivAt.comp x
      (hA.hasFDerivAt.hasMFDerivAt.prodMk hZ.hasFDerivAt.hasMFDerivAt)
    have hv := DFunLike.congr_fun (hcomp.mfderiv.symm.trans h0) (1 : ℝ)
    have hv' := T.mfderiv_injective 0 _ (hv.trans (map_zero _).symm)
    have h1 : (1 : ℝ) • (q : ℝ) = 0 := congrArg Prod.fst hv'
    rw [one_smul] at h1
    exact hq h1
  · obtain ⟨⟨k, hk⟩, m, hm⟩ := torusPoint_eq_iff.1 hab
    rw [hk] at hm
    obtain ⟨c, rfl⟩ := h.separated ((q : ℝ) * b) k m hm
    refine ⟨c, mul_left_cancel₀ hq ?_⟩
    push_cast at hk
    linarith

/-- **The torus without the loop is connected**: it is what lies between a branch and the next one
above it. -/
theorem isConnected_boundaryTorus_diff :
    IsConnected (T.boundaryTorus 0 \ range (torusLoop T q Λ)) := by
  classical
  have hπ : 0 < 2 * π := Real.two_pi_pos
  have : Nonempty (Fin q) := ⟨⟨0, h.pos⟩⟩
  -- the branch just above `Λ` at `0`
  set o : Fin q → ℝ := fun i => toIocMod hπ 0 (Λ ((i : ℕ) * (2 * π)) - Λ 0) with hod
  obtain ⟨i₀, -, hi₀⟩ := Finset.univ.exists_min_image o Finset.univ_nonempty
  set i₁ : ℤ := ((i₀ : ℕ) : ℤ) with hi₁
  set l₁ : ℤ := -toIocDiv hπ 0 (Λ ((i₀ : ℕ) * (2 * π)) - Λ 0) with hl₁
  set U : ℝ → ℝ := fun x => Λ (x + i₁ * (2 * π)) + l₁ * (2 * π) - Λ x with hUd
  have hU0 : U 0 = o i₀ := by
    simp only [hUd, hod, hi₁, hl₁, ← self_sub_toIocDiv_zsmul, zero_add]
    push_cast
    rw [zsmul_eq_mul]
    ring
  -- every branch has a constant side with respect to the two
  have hbranch : ∀ (i : ℤ), ∃ (i' : Fin q) (k : ℤ), ∀ x, Λ (x + i * (2 * π)) =
      Λ (x + (i' : ℕ) * (2 * π)) + k * (N * (2 * π)) := by
    intro i
    have hqz : (0 : ℤ) < q := by exact_mod_cast h.pos
    refine ⟨⟨(i % q).toNat, by have := Int.emod_lt_of_pos i hqz; omega⟩, i / q, fun x => ?_⟩
    rw [← h.add_int_mul]
    congr 1
    have e : (((i % q).toNat : ℕ) : ℝ) = ((i % q : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.emod_nonneg i hqz.ne')
    have e2 : (i : ℝ) = ((i % q : ℤ) : ℝ) + (q : ℝ) * ((i / q : ℤ) : ℝ) := by
      exact_mod_cast (Int.emod_add_mul_ediv i q).symm
    rw [e, e2]
    ring
  have hne : ∀ (i l : ℤ) x, Λ (x + i * (2 * π)) + l * (2 * π) = Λ x →
      ∀ y, Λ (y + i * (2 * π)) + l * (2 * π) = Λ y := by
    intro i l x e y
    obtain ⟨c, rfl⟩ := h.separated x i (-l) (by push_cast; linarith)
    push_cast at e ⊢
    rw [show x + (q : ℝ) * c * (2 * π) = x + c * (q * (2 * π)) by ring, h.add_int_mul] at e
    rw [show y + (q : ℝ) * c * (2 * π) = y + c * (q * (2 * π)) by ring, h.add_int_mul]
    linarith
  have hside : ∀ (f : ℝ → ℝ), Continuous f → (∀ x, f x = 0 → f 0 = 0) → 0 < f 0 →
      ∀ x, 0 < f x := by
    intro f hf hz h0 x
    by_contra! hx
    obtain ⟨y, -, hy⟩ := intermediate_value_uIcc (hf.continuousOn (s := uIcc 0 x))
      (mem_uIcc.2 (Or.inr ⟨hx, h0.le⟩))
    exact h0.ne' (hz y hy)
  have hc : ∀ i : ℤ, Continuous fun x => Λ (x + i * (2 * π)) := fun i =>
    h.contDiff.continuous.comp (by fun_prop)
  have hUpos : ∀ x, 0 < U x := by
    refine hside U (((hc i₁).add continuous_const).sub h.contDiff.continuous) (fun x e => ?_) ?_
    · have := hne i₁ l₁ x (by simp only [hUd] at e; linarith) 0
      simp only [hUd]
      linarith
    · rw [hU0]
      exact (toIocMod_mem_Ioc hπ 0 _).1
  -- no branch lies strictly between
  have hnext : ∀ (i l : ℤ) x, Λ x < Λ (x + i * (2 * π)) + l * (2 * π) →
      Λ x + U x ≤ Λ (x + i * (2 * π)) + l * (2 * π) := by
    intro i l
    have hmin : Λ 0 < Λ (i * (2 * π)) + l * (2 * π) →
        U 0 ≤ Λ (i * (2 * π)) + l * (2 * π) - Λ 0 := by
      intro hpos
      obtain ⟨i', k, hk⟩ := hbranch i
      have hk0 := hk 0
      simp only [zero_add] at hk0
      rw [hU0]
      refine (hi₀ i' (Finset.mem_univ _)).trans ?_
      set v : ℝ := Λ (i * (2 * π)) + l * (2 * π) - Λ 0
      have hv : toIocMod hπ 0 v = o i' := by
        rw [show v = Λ ((i' : ℕ) * (2 * π)) - Λ 0 + (k * N + l) • (2 * π) by
          rw [zsmul_eq_mul]; push_cast; linarith, toIocMod_add_zsmul]
      rw [← hv]
      by_contra! hlt
      have hmem := toIocMod_mem_Ioc hπ 0 v
      rw [(toIocMod_eq_self hπ).2 ⟨by linarith, by linarith [hmem.2]⟩] at hlt
      exact lt_irrefl _ hlt
    intro x hx
    set g : ℝ → ℝ := fun y => Λ (y + i * (2 * π)) + l * (2 * π) - Λ y with hgd
    set d : ℝ → ℝ := fun y => g y - U y with hdd
    have hgc : Continuous g := ((hc i).add continuous_const).sub h.contDiff.continuous
    have hg0 : 0 < g 0 := by
      by_contra! hle
      rcases hle.eq_or_lt with e | e
      · have := hne i l 0 (by simp only [hgd] at e; linarith) x
        linarith
      · have := hside (fun y => -g y) hgc.neg (fun y e' => by
          have := hne i l y (by simp only [hgd] at e'; linarith) 0
          simp only [hgd]
          linarith) (by linarith) x
        simp only [hgd] at this
        linarith
    have hd0 : 0 ≤ d 0 := by
      have := hmin (by simp only [hgd, zero_add] at hg0; linarith)
      simp only [hdd, hgd, zero_add]
      linarith
    -- two branches that agree at one place agree everywhere
    have hdz : ∀ y, d y = 0 → ∀ y', d y' = 0 := fun y e y' => by
      simp only [hdd, hgd, hUd] at e ⊢
      have hs := hne (i - i₁) (l - l₁) (y + i₁ * (2 * π))
        (by rw [show y + i₁ * (2 * π) + ((i - i₁ : ℤ) : ℝ) * (2 * π) = y + i * (2 * π) by
          push_cast; ring]; push_cast; linarith) (y' + i₁ * (2 * π))
      rw [show y' + i₁ * (2 * π) + ((i - i₁ : ℤ) : ℝ) * (2 * π) = y' + i * (2 * π) by
          push_cast; ring] at hs
      push_cast at hs
      linarith
    have hdx : 0 ≤ d x := by
      rcases hd0.eq_or_lt with e | e
      · exact (hdz 0 e.symm x).ge
      · exact (hside d (hgc.sub (((hc i₁).add continuous_const).sub h.contDiff.continuous))
          (fun y e' => hdz y e' 0) e x).le
    simp only [hdd, hgd] at hdx
    linarith
  -- the strip between the two branches
  set G : ℝ × ℝ → Y := fun p => torusPoint T p.1 (Λ p.1 + p.2 * U p.1) with hGd
  have hGc : Continuous G := continuous_torusPoint.comp (continuous_fst.prodMk
    ((h.contDiff.continuous.comp continuous_fst).add (continuous_snd.mul
      ((((hc i₁).add continuous_const).sub h.contDiff.continuous).comp continuous_fst))))
  have hset : T.boundaryTorus 0 \ range (torusLoop T q Λ) = G '' (univ ×ˢ Ioo (0 : ℝ) 1) := by
    ext y
    constructor
    · rintro ⟨hy, hnot⟩
      obtain ⟨⟨x, w⟩, ⟨-, hw⟩, rfl⟩ := hy
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective ⟨w, hw⟩
      have hpt : T 0 (x, w) = torusPoint T x θ := by rw [torusPoint, hθ]
      rw [hpt, h.mem_range_torusLoop_iff] at hnot
      simp only [not_exists] at hnot
      -- the highest branch below the point
      set e : Fin q → ℝ := fun i => toIocMod hπ 0 (θ - Λ (x + (i : ℕ) * (2 * π))) with hed
      obtain ⟨j, -, hj⟩ := Finset.univ.exists_min_image e Finset.univ_nonempty
      set m : ℤ := toIocDiv hπ 0 (θ - Λ (x + (j : ℕ) * (2 * π))) with hm
      set x' : ℝ := x + (j : ℕ) * (2 * π) with hx'
      set θ' : ℝ := θ - m * (2 * π) with hθ'
      have hlow : θ' - Λ x' = e j := by
        simp only [hθ', hed, hx', hm, ← self_sub_toIocDiv_zsmul, zsmul_eq_mul]
        ring
      have hupos : Λ x' < θ' := by
        have := (toIocMod_mem_Ioc hπ 0 (θ - Λ (x + (j : ℕ) * (2 * π)))).1
        simp only [hed] at hlow
        linarith
      have hup : θ' < Λ x' + U x' := by
        by_contra! hle
        obtain ⟨i', k, hk⟩ := hbranch (((j : ℕ) : ℤ) + i₁)
        have hkx := hk x
        rw [show x + (((j : ℕ) : ℤ) + i₁ : ℤ) * (2 * π) = x' + i₁ * (2 * π) by
          simp only [hx']; push_cast; ring] at hkx
        have hU' := hUpos x'
        simp only [hUd] at hU' hle
        have hne' : θ' ≠ Λ (x' + i₁ * (2 * π)) + l₁ * (2 * π) := fun e' =>
          hnot (((j : ℕ) : ℤ) + i₁) (l₁ + m) (by
            rw [show x + (((j : ℕ) : ℤ) + i₁ : ℤ) * (2 * π) = x' + i₁ * (2 * π) by
              simp only [hx']; push_cast; ring]
            simp only [hθ'] at e'
            push_cast
            linarith)
        have hj' := hj i' (Finset.mem_univ _)
        have hval : e i' = θ' - (Λ (x' + i₁ * (2 * π)) + l₁ * (2 * π)) := by
          have hmem := toIocMod_mem_Ioc hπ 0 (θ - Λ (x + (j : ℕ) * (2 * π)))
          refine (toIocMod_eq_iff hπ).2 ⟨⟨?_, ?_⟩, m + l₁ + k * N, ?_⟩
          · have : θ' - (Λ (x' + i₁ * (2 * π)) + l₁ * (2 * π)) ≠ 0 := sub_ne_zero.2 hne'
            exact lt_of_le_of_ne (by linarith) this.symm
          · simp only [hed] at hlow
            linarith [hmem.2]
          · rw [hkx, hθ', zsmul_eq_mul]
            push_cast
            ring
        linarith
      refine ⟨(x', (θ' - Λ x') / U x'), ⟨mem_univ _,
        div_pos (by linarith) (hUpos x'), (div_lt_one (hUpos x')).2 (by linarith)⟩, ?_⟩
      rw [hpt, hGd]
      simp only [div_mul_cancel₀ _ (hUpos x').ne', add_sub_cancel]
      exact torusPoint_eq_iff.2 ⟨⟨(j : ℕ), by simp [hx']⟩, -m, by simp [hθ']; ring⟩
    · rintro ⟨⟨x, c⟩, ⟨-, hc0, hc1⟩, rfl⟩
      refine ⟨torusPoint_mem_boundaryTorus _ _, fun hmem => ?_⟩
      obtain ⟨i, l, e⟩ := h.mem_range_torusLoop_iff.1 hmem
      have := hUpos x
      have h1 := hnext i l x (by simp only at e; nlinarith)
      simp only at e
      nlinarith
  rw [hset]
  exact (isConnected_univ.prod (isConnected_Ioo (by norm_num))).image _ hGc.continuousOn

/-- **The loop bounds a disc of the upper piece** of a filling of slope `N / q`. -/
theorem exists_disc [T2Space Y] [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}
    {r s : ℤ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M} (F : Filling oY T N q r s M oM) {t : ℕ}
    (φ : Fin t → EuclideanSpace ℝ (Fin 3) → Y) :
    ∃ D : C(closedBall (0 : ℂ) 1, M), range D ⊆ F.upperBody φ ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
        D z = F.extend (torusLoop T q Λ u) := by
  have hbody : ∀ x θ, F.extend (torusPoint T x θ) ∈ F.upperBody φ := fun x θ => by
    refine Or.inl ((F.extend_mem_solidTorus_iff (apply_mem_complement T
      (Circle.coe_ne_zero _))).2 ?_)
    rw [T.closedTube_eq]
    exact Or.inr (mem_iUnion.2 ⟨0, torusPoint_mem_boundaryTorus x θ⟩)
  have hext : Continuous fun p : ℝ × ℝ => F.extend (torusPoint T p.1 p.2) :=
    continuous_iff_continuousAt.2 fun p =>
      ContinuousAt.comp (g := F.extend) (f := fun p : ℝ × ℝ => torusPoint T p.1 p.2) (x := p)
        (F.isLocalDiffeomorphAt_extend
          (apply_mem_complement T (Circle.coe_ne_zero _))).contMDiffAt.continuousAt
        continuous_torusPoint.continuousAt
  -- the homotopy to the straight loop
  set H : ℝ × ℝ → M := fun p => F.extend
    (torusPoint T ((q : ℝ) * p.2) ((1 - p.1) * (N * p.2) + p.1 * Λ (q * p.2))) with hHd
  have hHper : ∀ τ, Periodic (fun x => H (τ, x)) (2 * π) := fun τ x => by
    refine congrArg F.extend (torusPoint_eq_iff.2 ⟨⟨q, by push_cast; ring⟩, N, ?_⟩)
    rw [mul_add (q : ℝ) x, h.add_period]
    ring
  set G : ℝ × Circle → M := fun p => H (p.1, Complex.arg (p.2 : ℂ)) with hGd
  have hGexp : ∀ τ x, G (τ, Circle.exp x) = H (τ, x) := fun τ x =>
    Manifold.circleDescent_exp (hHper τ) x
  have hHc : Continuous H := hext.comp ((continuous_const.mul continuous_snd).prodMk
    (((continuous_const.sub continuous_fst).mul (continuous_const.mul continuous_snd)).add
      (continuous_fst.mul (h.contDiff.continuous.comp (continuous_const.mul continuous_snd)))))
  have hGc : Continuous G := by
    have hq : Topology.IsQuotientMap (Prod.map (id : ℝ → ℝ) Circle.exp) :=
      ((IsOpenQuotientMap.id (X := ℝ)).prodMap ⟨Circle.exp_surjective, Circle.exp.continuous,
        Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩).isQuotientMap
    refine hq.continuous_iff.2 ?_
    rw [show G ∘ Prod.map id Circle.exp = H from funext fun p => hGexp p.1 p.2]
    exact hHc
  obtain ⟨D₀, hD₀, hD₀b, -, hD₀u⟩ := F.exists_disc (f := fun _ => (0 : ℝ)) continuous_const
  have hstart : ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
      D₀ z = G (0, u) := fun z u hz => by
    refine (hD₀u z u hz).trans ?_
    obtain ⟨x, rfl⟩ := Circle.exp_surjective u
    rw [hGexp, slopeLoop_exp F.det, hHd]
    simp [slopePoint, torusPoint]
  obtain ⟨D, hD, hDu⟩ := MOV.exists_disc_of_homotopy (A := F.upperBody φ) hGc
    (fun τ _ u => hbody _ _) ⟨⟨D₀, hD₀.continuous⟩, hD₀b.trans subset_union_left, hstart⟩
  refine ⟨D, hD, fun z u hz => (hDu z u hz).trans ?_⟩
  obtain ⟨x, rfl⟩ := Circle.exp_surjective u
  rw [hGexp, h.torusLoop_exp, hHd]
  simp

end IsSlopeLevel

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
