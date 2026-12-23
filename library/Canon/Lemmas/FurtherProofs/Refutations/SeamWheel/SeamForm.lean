/-
A form on pairs of points whose derivative is the sum of the volume forms of the edges.
-/
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.AreaForm
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.BoundaryValues
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.EdgeMaps

/-!
# The form of the wheel

The pull-backs of the form `x₀ dx₁ ∧ dx₂` by the maps of the edges of the wheel add up to a form on
the pairs of points of a four-manifold.  It is smooth on the blown-up two-point space and satisfies
the boundary conditions of a propagator.

## Main results

* `FurtherProofs.contMDiffAt_mul`: maps made of the relative position are smooth at the pairs of
  distinct points.
* `FurtherProofs.SeamWheel.exists_seamForm`: the form.

This file contains lemmas and auxiliary definitions only.
-/

open BVBFV Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs

/-- Maps on pairs near a boundary point, made of functions `κ i` which are smooth off the diagonal,
are smooth at the pairs of distinct points. -/
theorem contMDiffAt_mul {n : ℕ} {P : PolarisedManifold n} {s : P.N} {c R R' : ℝ}
    {a : P.M → EuclideanSpace ℝ (Fin (n + 1))} (ha : IsCentredChart P (P.incl s) c R a)
    (hR : R' < R) {ι : Type*} [Fintype ι]
    {f κ : ι → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hf' : ∀ i z, f i z ≠ 0 → ‖z.1‖ ≤ R' ∧ ‖z.2‖ ≤ R')
    (hκ : ∀ i z, z.1 ≠ z.2 → ContDiffAt ℝ ∞ (κ i) z) {x : P.M × P.M} (hx : x.1 ≠ x.2) :
    ContMDiffAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, ι → ℝ) ∞
      (fun x i => f i (a x.1, a x.2) * κ i (a x.1, a x.2)) x := by
  by_cases h : ‖a x.1‖ < R ∧ ‖a x.2‖ < R
  · have hne : a x.1 ≠ a x.2 := fun e => by
      obtain ⟨h1, e1⟩ := ha.eq_chart _ h.1
      obtain ⟨h2, e2⟩ := ha.eq_chart _ h.2
      rw [e1, e2] at e
      exact hx ((extChartAt _ _).injOn h1 h2
        (sub_left_injective (smul_right_injective _ ha.pos.ne' e)))
    have h3 : ContDiffAt ℝ ∞ (fun z i => f i z * κ i z) (a x.1, a x.2) :=
      contDiffAt_pi.2 fun i => (hf i).contDiffAt.mul (hκ i _ hne)
    exact h3.contMDiffAt.comp x ((ha.contMDiff.comp contMDiff_fst).prodMk_space
      (ha.contMDiff.comp contMDiff_snd) x)
  · exact (contMDiffAt_const (c := 0)).congr_of_eventuallyEq
      ((eventually_forall_eq_zero ha.contMDiff.continuous hR hf' h).mono fun w hw =>
        funext fun i => mul_eq_zero_of_left (hw i) _)

namespace SeamWheel

/-- A plateau of bounded width vanishes far away. -/
theorem norm_le_of_boxPlateau_ne_zero {c a : Fin (3 + 1) → ℝ} {u : E₄} (ha : ∀ k, 0 < a k)
    (hc : ∀ k, |c k| + 2 / a k ≤ 400) (h : boxPlateau c a u ≠ 0) : ‖u‖ ≤ 800 := by
  have h1 : ∀ k, |u k| ≤ 400 := fun k => by
    have h2 := boxPlateau_pos_iff.1 ((boxPlateau_nonneg u).lt_of_ne' h) k
    rw [abs_mul, abs_of_pos (ha k), ← lt_div_iff₀' (ha k)] at h2
    have h3 := abs_add_le (c k) (u k - c k)
    rw [add_sub_cancel] at h3
    linarith [hc k]
  refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
  rw [EuclideanSpace.real_norm_sq_eq]
  have h2 : ∀ k, u k ^ 2 ≤ 400 ^ 2 := fun k => sq_le_sq' (abs_le.1 (h1 k)).1 (abs_le.1 (h1 k)).2
  exact (Finset.sum_le_sum fun k _ => h2 k).trans (by norm_num)

/-! ### Maps near the corner -/

section Corner

variable {σ : E₄ → ℝ} {c a : Fin (3 + 1) → ℝ} {i j : Fin (3 + 1)}

theorem contDiff_cornerWeight (hσ : ContDiff ℝ ∞ σ) (k : Fin 3) :
    ContDiff ℝ ∞ (cornerWeight σ k) := by
  have h : ∀ t, ContDiff ℝ ∞ fun z : E₄ × E₄ => window t z.1 * window t z.2 := fun t =>
    (contDiff_boxPlateau.comp contDiff_fst).mul (contDiff_boxPlateau.comp contDiff_snd)
  fin_cases k
  · exact (h 100).mul (hσ.comp contDiff_snd)
  · exact h 200
  · exact h 200

theorem norm_le_of_cornerWeight_ne_zero {k : Fin 3} {z : E₄ × E₄} (h : cornerWeight σ k z ≠ 0) :
    ‖z.1‖ ≤ 800 ∧ ‖z.2‖ ≤ 800 := by
  have h1 : ∀ t ∈ Icc (100 : ℝ) 200, ∀ u, window t u ≠ 0 → ‖u‖ ≤ 800 := fun t ht u hu =>
    norm_le_of_boxPlateau_ne_zero (fun _ => inv_pos.2 (by linarith [ht.1]))
      (fun _ => by simp; linarith [ht.2]) hu
  have h2 : ∀ t ∈ Icc (100 : ℝ) 200, window t z.1 * window t z.2 ≠ 0 →
      ‖z.1‖ ≤ 800 ∧ ‖z.2‖ ≤ 800 := fun t ht hz =>
    ⟨h1 t ht _ (left_ne_zero_of_mul hz), h1 t ht _ (right_ne_zero_of_mul hz)⟩
  fin_cases k
  · exact h2 100 (by norm_num) (left_ne_zero_of_mul h)
  · exact h2 200 (by norm_num) h
  · exact h2 200 (by norm_num) h

theorem contDiff_cornerProfile (k : Fin 3) : ContDiff ℝ ∞ (cornerProfile c a i j k) := by
  have h : ∀ i : Fin (3 + 1), ContDiff ℝ ∞ fun q : E₄ => boxPlateau c (fun k => a k / 2) q * q i :=
    fun i => contDiff_boxPlateau.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  fin_cases k
  · exact contDiff_boxPlateau
  · exact h i
  · exact h j

theorem hasCompactSupport_cornerProfile (ha : ∀ k, 0 < a k) (k : Fin 3) :
    HasCompactSupport (cornerProfile c a i j k) := by
  have h := hasCompactSupport_boxPlateau (c := c) fun k => half_pos (ha k)
  fin_cases k
  · exact hasCompactSupport_boxPlateau ha
  · exact h.mul_right
  · exact h.mul_right

/-- The relative position of the two points is high if the profile does not vanish. -/
theorem tsupport_cornerProfile_subset (ha : ∀ k, 0 < a k) (hc : 4 / a 0 < c 0) (k : Fin 3) :
    tsupport (cornerProfile c a i j k) ⊆ {w | 0 < w 0} := by
  have h1 : ∀ q, cornerProfile c a i j k q ≠ 0 → |a 0 * (q 0 - c 0)| ≤ 4 := fun q hq => by
    have h2 : boxPlateau c (fun k => a k / 2) q ≠ 0 → |a 0 * (q 0 - c 0)| ≤ 4 := fun h => by
      have h3 := boxPlateau_pos_iff.1 ((boxPlateau_nonneg q).lt_of_ne' h) 0
      rw [div_mul_eq_mul_div, abs_div, abs_two, div_lt_iff₀ two_pos] at h3
      linarith
    fin_cases k
    · have h3 := boxPlateau_pos_iff.1 ((boxPlateau_nonneg q).lt_of_ne' hq) 0
      linarith
    · exact h2 (left_ne_zero_of_mul hq)
    · exact h2 (left_ne_zero_of_mul hq)
  have h2 : IsClosed {q : E₄ | |a 0 * (q 0 - c 0)| ≤ 4} :=
    isClosed_le (by fun_prop) continuous_const
  intro q hq
  have h3 : |a 0 * (q 0 - c 0)| ≤ 4 := closure_minimal h1 h2 hq
  rw [div_lt_iff₀ (ha 0)] at hc
  refine pos_of_mul_pos_right (a := a 0) ?_ (ha 0).le
  linarith [(abs_le.1 h3).1, mul_comm (c 0) (a 0), mul_sub (a 0) (q 0) (c 0)]

end Corner

/-! ### The form -/

section Edges

variable {Q : PolarisedManifold 3} {Φ : Q.M × Q.M → Fin 3 → ℝ}

/-- The map `Φ` is smooth at the pairs of distinct points, and the form `x₀ dx₁ ∧ dx₂` pulls back to
a form on the blown-up two-point space with the boundary conditions of a propagator. -/
private structure IsEdge (Φ : Q.M × Q.M → Fin 3 → ℝ) : Prop where
  contMDiffAt (x : Q.M × Q.M) : x.1 ≠ x.2 →
    ContMDiffAt ((𝓡∂ (3 + 1)).prod (𝓡∂ (3 + 1))) 𝓘(ℝ, Fin 3 → ℝ) ∞ Φ x
  smooth : IsSmoothOnTwoPoints Q
    (Manifold.pullback ((𝓡∂ (3 + 1)).prod (𝓡∂ (3 + 1))) 𝓘(ℝ, Fin 3 → ℝ) Φ areaForm)
  vanishes : VanishesOnParts Q univ
    (Manifold.pullback ((𝓡∂ (3 + 1)).prod (𝓡∂ (3 + 1))) 𝓘(ℝ, Fin 3 → ℝ) Φ areaForm)

/-- Smooth maps whose first component vanishes over the parts of the boundary. -/
private theorem IsEdge.of_contMDiff
    (h : ContMDiff ((𝓡∂ (3 + 1)).prod (𝓡∂ (3 + 1))) 𝓘(ℝ, Fin 3 → ℝ) ∞ Φ)
    (hA : ∀ z ∈ Q.aPart, ∀ y, Φ (Q.incl z, y) 0 = 0)
    (hB : ∀ z ∈ Q.bPart, ∀ x, Φ (x, Q.incl z) 0 = 0) : IsEdge Φ := by
  have h0 : ∀ x, Φ x 0 = 0 → Manifold.pullback ((𝓡∂ (3 + 1)).prod (𝓡∂ (3 + 1)))
      𝓘(ℝ, Fin 3 → ℝ) Φ areaForm x = 0 := fun x hx => ContinuousAlternatingMap.ext fun v => by
    show Φ x 0 * _ = 0
    rw [hx, zero_mul]
  refine ⟨fun x _ => h x, isSmoothOnTwoPointsIn_univ_iff.1 (isSmoothOnTwoPointsIn_of_isSmoothFormOn
      (((Manifold.isSmoothForm_self_iff _).2 contDiff_areaForm).pullback h |>.isSmoothFormOn univ)),
    fun z hz y _ _ => ContinuousAlternatingMap.ext fun v => ?_,
    fun z hz x _ _ => ContinuousAlternatingMap.ext fun v => ?_⟩
  · exact DFunLike.congr_fun (h0 _ (hA z hz y)) _
  · exact DFunLike.congr_fun (h0 _ (hB z hz x)) _

/-- Maps near the corner. -/
private theorem IsEdge.of_cornerMap {s : Q.N} {r : ℝ} {a : Q.M → E₄}
    (ha : IsCentredChart Q (Q.incl s) r 1000 a) (hA : ∀ z ∈ Q.aPart, 1000 ≤ ‖a (Q.incl z)‖)
    {σ : E₄ → ℝ} (hσ : ContDiff ℝ ∞ σ) {c b : Fin (3 + 1) → ℝ} (hb : ∀ k, 0 < b k)
    (hc : 4 / b 0 < c 0) (i j : Fin (3 + 1)) :
    IsEdge (fun x : Q.M × Q.M => cornerMap σ c b i j (a x.1, a x.2)) ∧
      IsEdge fun x : Q.M × Q.M => cornerMap σ c b i j (a x.2, a x.1) := by
  have hk := hasCompactSupport_cornerProfile (c := c) (i := i) (j := j) hb
  have hk₁ := tsupport_cornerProfile_subset (i := i) (j := j) hb hc
  have hk₀ : ∀ k, cornerProfile c b i j k 0 = 0 := fun k =>
    image_eq_zero_of_notMem_tsupport fun h => lt_irrefl (0 : ℝ) (hk₁ k h)
  have hs := contDiff_cornerProfile (c := c) (a := b) (i := i) (j := j)
  have hf := contDiff_cornerWeight hσ
  have hf' : ∀ k, ContDiff ℝ ∞ fun z : E₄ × E₄ => cornerWeight σ k (z.2, z.1) := fun k =>
    (hf k).comp (contDiff_snd.prodMk contDiff_fst)
  have hn : ∀ k (z : E₄ × E₄), cornerWeight σ k z ≠ 0 → ‖z.1‖ ≤ 800 ∧ ‖z.2‖ ≤ 800 := fun k z =>
    norm_le_of_cornerWeight_ne_zero
  have hn' : ∀ k (z : E₄ × E₄), cornerWeight σ k (z.2, z.1) ≠ 0 → ‖z.1‖ ≤ 800 ∧ ‖z.2‖ ≤ 800 :=
    fun k z h => (norm_le_of_cornerWeight_ne_zero h).symm
  have hR : (800 : ℝ) < 1000 := by norm_num
  have hd : ∀ k (z : E₄ × E₄), z.1 ≠ z.2 →
      ContDiffAt ℝ ∞ (fun z => cornerProfile c b i j k (relativePosition z.1 z.2)) z :=
    fun k z hz => contDiffAt_comp_relativePosition (hs k) (hk k) (hk₀ k) fun h => absurd h hz
  exact ⟨⟨fun x hx => contMDiffAt_mul ha hR hf hn hd hx,
      (isSmoothOnTwoPoints_pullback_relativePosition ha hR hf hn hs hk hk₀ contDiff_areaForm).1,
      (vanishesOnParts_pullback_relativePosition ha hR hA hn hk hk₁ areaForm).1⟩,
    ⟨fun x hx => contMDiffAt_mul ha hR hf' hn'
        (κ := fun k z => cornerProfile c b i j k (relativePosition z.2 z.1)) (fun k z hz =>
          (hd k z.swap hz.symm).comp z (contDiff_snd.prodMk contDiff_fst).contDiffAt) hx,
      (isSmoothOnTwoPoints_pullback_relativePosition ha hR hf' hn' hs hk hk₀ contDiff_areaForm).2,
      (vanishesOnParts_pullback_relativePosition ha hR hA hn' hk hk₁ areaForm).2⟩⟩

end Edges

theorem contDiff_leafMap (j : Fin 3) : ContDiff ℝ ∞ (leafMap j) := contDiff_pi.2 fun k => by
  fin_cases k
  · exact (contDiff_boxPlateau.comp contDiff_fst).mul (contDiff_boxPlateau.comp contDiff_snd)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin (3 + 1))).contDiff.comp contDiff_snd
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin (3 + 1))).contDiff.comp contDiff_snd

theorem contDiff_lastMap : ContDiff ℝ ∞ lastMap := contDiff_pi.2 fun k => by
  fin_cases k
  · exact (contDiff_boxPlateau.comp contDiff_fst).mul (contDiff_boxPlateau.comp contDiff_snd)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin (3 + 1))).contDiff.comp contDiff_fst
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin (3 + 1))).contDiff.comp contDiff_fst

/-- The plateaus of the edges to the boundary vanish far away. -/
theorem box_eq_zero {u : E₄} (hu : 1000 ≤ ‖u‖) :
    window 200 u = 0 ∧ (∀ j, outerBox j u = 0) ∧ slopeBox 2 u = 0 ∧ scaleBox u = 0 := by
  have h : ∀ {c a : Fin (3 + 1) → ℝ}, (∀ k, 0 < a k) → (∀ k, |c k| + 2 / a k ≤ 400) →
      boxPlateau c a u = 0 := fun ha hc => by
    by_contra h
    exact absurd (hu.trans (norm_le_of_boxPlateau_ne_zero ha hc h)) (by norm_num)
  refine ⟨h (fun _ => by norm_num) fun _ => by norm_num, fun j => h (fun _ => one_pos) fun k => ?_,
    h (fun k => ?_) fun k => ?_, h (fun k => ?_) fun k => ?_⟩
  · have hj : ((j : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ j.2
    have hj' : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    fin_cases k <;> simp [abs_of_nonneg hj'] <;> linarith
  all_goals fin_cases k <;> norm_num

/-- **The form of the wheel.**  Near a point `s` of the second part of the boundary and a point `t`
of the first there are coordinates and a form on the pairs of points, whose derivative is the sum of
the volume forms of the edges of the wheel.  The maps of the edges are smooth off the diagonal. -/
theorem exists_seamForm {Q : PolarisedManifold 3} {s t : Q.N} (hs : s ∈ Q.bPart) (ht : t ∈ Q.aPart)
    {U V : Set Q.M} (hU : U ∈ 𝓝 (Q.incl s)) (hV : V ∈ 𝓝 (Q.incl t)) :
    ∃ (c c' : ℝ) (a b : Q.M → E₄), IsCentredChart Q (Q.incl s) c 1000 a ∧
      IsCentredChart Q (Q.incl t) c' 1000 b ∧ (∀ x, ‖a x‖ < 1000 → x ∈ U ∧ 1000 ≤ ‖b x‖) ∧
      (∀ x, ‖b x‖ < 1000 → x ∈ V) ∧ ∃ lam : Q.PairForm 2, IsSmoothOnTwoPoints Q lam ∧
        VanishesOnParts Q univ lam ∧ ∀ x : Q.M × Q.M, x.1 ≠ x.2 →
          (∀ i, ContMDiffAt ((𝓡∂ (3 + 1)).prod (𝓡∂ (3 + 1))) 𝓘(ℝ, Fin 3 → ℝ) ∞
            (fun z : Q.M × Q.M => edgeMap i (a z.1, a z.2, b z.2)) x) ∧
          Manifold.extDeriv ((𝓡∂ (3 + 1)).prod (𝓡∂ (3 + 1))) lam x =
            ∑ i : Fin 6, coordinateDet (V := E₄ × E₄) (mfderiv ((𝓡∂ (3 + 1)).prod (𝓡∂ (3 + 1)))
              𝓘(ℝ, Fin 3 → ℝ) (fun z : Q.M × Q.M => edgeMap i (a z.1, a z.2, b z.2)) x) := by
  -- the coordinates
  have hst : Q.incl s ≠ Q.incl t := fun h => hs (Q.isBoundary.2.1.injective h ▸ ht)
  obtain ⟨U₁, V₁, hU₁, hV₁, hUV⟩ := t2_separation_nhds hst
  have hK : ∀ K : Set Q.N, IsClosed K → ∀ z ∉ K, (Q.incl '' K)ᶜ ∈ 𝓝 (Q.incl z) := fun K hK z hz =>
    ((hK.isCompact.image Q.smooth_incl.continuous).isClosed.isOpen_compl).mem_nhds
      fun ⟨z', hz', h⟩ => hz (Q.isBoundary.2.1.injective h ▸ hz')
  obtain ⟨c, a, ha, haU⟩ := exists_isCentredChart Q s
    (inter_mem (inter_mem hU hU₁) (hK _ Q.isClopen_aPart.isClosed s hs)) 1000
  obtain ⟨c', b, hb, hbV⟩ := exists_isCentredChart Q t
    (inter_mem (inter_mem hV hV₁) (hK _ Q.isClopen_aPart.compl.isClosed t fun h => h ht)) 1000
  have hA : ∀ z ∈ Q.aPart, 1000 ≤ ‖a (Q.incl z)‖ := fun z hz =>
    not_lt.1 fun h => (haU _ h).2 ⟨z, hz, rfl⟩
  have hB : ∀ z ∈ Q.bPart, 1000 ≤ ‖b (Q.incl z)‖ := fun z hz =>
    not_lt.1 fun h => (hbV _ h).2 ⟨z, hz, rfl⟩
  refine ⟨c, c', a, b, ha, hb, fun x hx => ⟨(haU x hx).1.1, not_lt.1 fun h =>
    disjoint_left.1 hUV (haU x hx).1.2 (hbV x h).1.2⟩, fun x hx => (hbV x hx).1.1, ?_⟩
  -- the maps of the edges
  have hab : ContMDiff ((𝓡∂ (3 + 1)).prod (𝓡∂ (3 + 1))) 𝓘(ℝ, E₄ × E₄) ∞
      fun z : Q.M × Q.M => (a z.1, b z.2) :=
    (ha.contMDiff.comp contMDiff_fst).prodMk_space (hb.contMDiff.comp contMDiff_snd)
  have hleaf : ∀ j, IsEdge fun z : Q.M × Q.M => leafMap j (a z.1, b z.2) := fun j =>
    .of_contMDiff ((contDiff_leafMap j).comp_contMDiff hab)
      (fun z hz y => mul_eq_zero_of_left (box_eq_zero (hA z hz)).1 _)
      fun z hz x => mul_eq_zero_of_right _ ((box_eq_zero (hB z hz)).2.1 j)
  have hE : ∀ i, IsEdge fun z : Q.M × Q.M => edgeMap i (a z.1, a z.2, b z.2) := fun i => by
    fin_cases i
    · exact hleaf 0
    · exact hleaf 1
    · exact (IsEdge.of_cornerMap ha hA contDiff_const (fun k => by fin_cases k <;> norm_num)
        (by norm_num) 2 3).1
    · exact (IsEdge.of_cornerMap ha hA contDiff_const (fun k => by fin_cases k <;> norm_num)
        (by norm_num) 1 3).1
    · exact (IsEdge.of_cornerMap ha hA (Real.smoothTransition.contDiff.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin (3 + 1))).contDiff)
          (fun k => by fin_cases k <;> norm_num) (by norm_num) 0 1).2
    · exact .of_contMDiff (contDiff_lastMap.comp_contMDiff hab)
        (fun z hz y => mul_eq_zero_of_left (box_eq_zero (hA z hz)).2.2.2 _)
        fun z hz x => mul_eq_zero_of_right _ (box_eq_zero (hB z hz)).2.2.1
  refine ⟨∑ i, Manifold.pullback ((𝓡∂ (3 + 1)).prod (𝓡∂ (3 + 1))) 𝓘(ℝ, Fin 3 → ℝ)
    (fun z : Q.M × Q.M => edgeMap i (a z.1, a z.2, b z.2)) areaForm, ?_, ?_, fun x hx => ?_⟩
  · exact isSmoothOnTwoPointsIn_univ_iff.1 (Finset.sum_induction_nonempty _
      (IsSmoothOnTwoPointsIn Q univ) (fun _ _ => .add) Finset.univ_nonempty fun i _ =>
        isSmoothOnTwoPointsIn_univ_iff.2 (hE i).smooth)
  · exact Finset.sum_induction_nonempty _ (VanishesOnParts Q univ) (fun _ _ => .add)
      Finset.univ_nonempty fun i _ => (hE i).vanishes
  · refine ⟨fun i => (hE i).contMDiffAt x hx, ?_⟩
    have hO : IsOpen {z : Q.M × Q.M | z.1 ≠ z.2} := isOpen_ne_fun continuous_fst continuous_snd
    have hξ : Manifold.IsSmoothFormOn 𝓘(ℝ, Fin 3 → ℝ) univ areaForm :=
      ((Manifold.isSmoothForm_self_iff _).2 contDiff_areaForm).isSmoothFormOn univ
    rw [Manifold.extDeriv_sum_apply _ (U := {z : Q.M × Q.M | z.1 ≠ z.2}) (fun i _ =>
      hξ.pullback hO (hE i).contMDiffAt (mapsTo_univ _ _)) hx]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hξ.extDeriv_pullback hO (hE i).contMDiffAt (mapsTo_univ _ _) hx]
    have h := extDeriv_areaForm (edgeMap i (a x.1, a x.2, b x.2))
    rw [← Manifold.extDeriv_self] at h
    exact congrArg (fun ξ : (Fin 3 → ℝ) [⋀^Fin 3]→L[ℝ] ℝ => ξ.compContinuousLinearMap _) h

end SeamWheel

end FurtherProofs

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
