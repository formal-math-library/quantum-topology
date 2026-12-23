/-
Walls cutting out the pieces of a trisection exactly.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.FaceFunctions
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Smoothing.Straight
import Canon.Lemmas.HandleCalculus.Trisection.Push
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Walls of a trisection

The face functions `u` of a trisection give straight forms `u 1 + u 2`, `u 1`, `u 2` of the three
walls, each exact on the two pieces beside its face.  In the remaining piece the extra sheet of
each is pushed to the neighbouring face by a large multiple of that face's form, switched on away
from the surface.  The walls then cut out exactly the pieces, and a field crossing the faces upwards
crosses all levels upwards.

## Main results

* `HandleCalculus.Trisect.IsFaceFunctions.exists_walls`: the walls.
-/

noncomputable section

open Set Filter Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- The differential as the derivative in the chart at the point. -/
theorem differential_eq_fderiv_chart {f : M → ℝ} (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (x : M)
    (v : EuclideanSpace ℝ (Fin 4)) :
    differential (𝓡 4) 𝓘(ℝ, ℝ) f x v =
        fderiv ℝ (f ∘ (chartAt (EuclideanSpace ℝ (Fin 4)) x).symm) (chartAt _ x x) v ∧
      DifferentiableAt ℝ (f ∘ (chartAt (EuclideanSpace ℝ (Fin 4)) x).symm) (chartAt _ x x) := by
  set e := chartAt (EuclideanSpace ℝ (Fin 4)) x
  refine ⟨?_, ((contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x)))).contDiffAt
      (e.open_target.mem_nhds (e.map_source (mem_chart_source _ x)))).differentiableAt (by simp)⟩
  rw [differential, ((hf x).mdifferentiableAt (by simp)).mfderiv]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rfl

/-- The differential of a linear combination. -/
theorem differential_combine {g h : M → ℝ} (hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g)
    (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h) (p q : ℝ) (x : M) (v : EuclideanSpace ℝ (Fin 4)) :
    differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => p * g y + q * h y) x v =
      p * differential (𝓡 4) 𝓘(ℝ, ℝ) g x v + q * differential (𝓡 4) 𝓘(ℝ, ℝ) h x v := by
  obtain ⟨eg, dg⟩ := differential_eq_fderiv_chart hg x v
  obtain ⟨eh, dh⟩ := differential_eq_fderiv_chart hh x v
  have hsm : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun y => p * g y + q * h y :=
    (contMDiff_const.mul hg).add (contMDiff_const.mul hh)
  rw [(differential_eq_fderiv_chart hsm x v).1, eg, eh]
  have := (dg.hasFDerivAt.const_mul p).fun_add (dh.hasFDerivAt.const_mul q)
  exact (DFunLike.congr_fun this.fderiv v).trans (by simp)

/-- The differential of a function changed by a switched multiple of another. -/
theorem differential_add_comp_mul {a b η : M → ℝ} (ha : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ a)
    (hb : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ b) (hη : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ η) {s : ℝ → ℝ}
    (hs : ContDiff ℝ ∞ s) (x : M) (v : EuclideanSpace ℝ (Fin 4)) :
    differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => a y + s (η y) * b y) x v =
      differential (𝓡 4) 𝓘(ℝ, ℝ) a x v + s (η x) * differential (𝓡 4) 𝓘(ℝ, ℝ) b x v +
        deriv s (η x) * differential (𝓡 4) 𝓘(ℝ, ℝ) η x v * b x := by
  obtain ⟨ea, da⟩ := differential_eq_fderiv_chart ha x v
  obtain ⟨eb, db⟩ := differential_eq_fderiv_chart hb x v
  obtain ⟨eη, dη⟩ := differential_eq_fderiv_chart hη x v
  have hsm : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun y => a y + s (η y) * b y :=
    ha.add ((hs.contMDiff.comp hη).mul hb)
  rw [(differential_eq_fderiv_chart hsm x v).1, ea, eb, eη]
  set e := chartAt (EuclideanSpace ℝ (Fin 4)) x
  have hx : e.symm (e x) = x := e.left_inv (mem_chart_source _ x)
  have h1 := ((hs.differentiable (by simp)) ((η ∘ e.symm) (e x))).hasDerivAt.comp_hasFDerivAt (e x)
    dη.hasFDerivAt
  refine (DFunLike.congr_fun (da.hasFDerivAt.fun_add (h1.fun_mul db.hasFDerivAt)).fderiv v).trans ?_
  simp [hx]
  ring

/-- The switch: it rises from `0` at `e` to `L` at `2 e`. -/
theorem switch_facts {e L : ℝ} (he : 0 < e) (hL : 0 ≤ L) :
    let s := fun t : ℝ => L * Real.smoothTransition ((t - e) / e)
    ContDiff ℝ ∞ s ∧ (∀ t, 0 ≤ s t) ∧ (∀ t, 0 ≤ deriv s t) ∧ (∀ t ≤ e, s t = 0) ∧
      (∀ t < e, deriv s t = 0) ∧ ∀ t, 2 * e < t → s t = L ∧ deriv s t = 0 := by
  intro s
  have hs : ContDiff ℝ ∞ s := contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const e))
  have h0 : ∀ t ≤ e, s t = 0 := fun t ht => by
    simp [s, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 ht) he.le)]
  have h1 : ∀ t, 2 * e ≤ t → s t = L := fun t ht => by
    simp [s, Real.smoothTransition.one_of_one_le (show 1 ≤ (t - e) / e by
      rw [one_le_div he]; linarith)]
  have hm : Monotone s := fun t t' ht => mul_le_mul_of_nonneg_left
    (Real.smoothTransition.monotone ((div_le_div_iff_of_pos_right he).2 (by linarith))) hL
  refine ⟨hs, fun t => mul_nonneg hL (Real.smoothTransition.nonneg _), fun t => hm.deriv_nonneg,
    h0, fun t ht => ?_, fun t ht => ⟨h1 t ht.le, ?_⟩⟩
  · rw [(show s =ᶠ[𝓝 t] fun _ => (0 : ℝ) from
      (eventually_lt_nhds ht).mono fun u hu => h0 u hu.le).deriv_eq, deriv_const]
  · rw [(show s =ᶠ[𝓝 t] fun _ => L from
      (eventually_gt_nhds ht).mono fun u hu => h1 u hu.le).deriv_eq, deriv_const]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] in
/-- A positive continuous function on a compact set has a positive lower bound. -/
theorem eventually_two_mul_lt {K : Set M} (hK : IsCompact K) {f : M → ℝ} (hf : Continuous f)
    (hp : ∀ x ∈ K, 0 < f x) : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ x ∈ K, 2 * e < f x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos (hp z hz)))] with e he x hx
  have : f z ≤ f x := hmin hx
  have he' : e < f z / 2 := he
  linarith

namespace IsFaceFunctions

variable {g : ℕ} {k : Fin 3 → ℕ} {T : Fin 3 → Set M} {u : Fin 3 → M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin 4)}

/-- **The walls of a trisection.**  Let a field cross the faces of a trisection upwards, and both
`u 1` and `u 2` at unit speed near the surface.  Then some straight walls cut out the pieces
exactly, the field crosses all three levels upwards, and given compact sets inside the pieces are
on the expected sides. -/
theorem exists_walls (hu : IsFaceFunctions T u) (hT : IsTrisection g k T)
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M))
    (hS : ∀ᶠ y in 𝓝ˢ (⋂ c, T c), differential (𝓡 4) 𝓘(ℝ, ℝ) (u 1) y (X y) = 1 ∧
      differential (𝓡 4) 𝓘(ℝ, ℝ) (u 2) y (X y) = 1)
    (h01 : ∀ x ∈ T 0 ∩ T 1, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (u 1) x (X x))
    (h12 : ∀ x ∈ T 1 ∩ T 2, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (u 2) x (X x))
    (h20 : ∀ x ∈ T 2 ∩ T 0, differential (𝓡 4) 𝓘(ℝ, ℝ) (u 0) x (X x) < 0)
    {K : Fin 3 → Set M} (hK : ∀ c, IsCompact (K c)) (hKT : ∀ c, K c ⊆ interior (T c)) :
    ∃ W : WallTriple M, W.piece = T ∧ W.IsStraight ∧
      IsFlowCut X W.left ∧ IsFlowCut X W.right ∧ IsFlowCut X W.top ∧
      (∀ x, W.left x = 0 → W.right x < 0 → 0 < W.top x) ∧
      (∀ x, W.left x = 0 → 0 < W.right x → W.top x < 0) ∧
      (∀ x, W.left x = 0 → W.right x = 0 → ∀ᶠ y in 𝓝 x, W.left y = 0 → W.top y = -W.right y) ∧
      (∀ x, W.left x = 0 → W.right x = 0 → LinearIndependent ℝ
        ![differential (𝓡 4) 𝓘(ℝ, ℝ) W.left x, differential (𝓡 4) 𝓘(ℝ, ℝ) W.right x]) ∧
      (∀ᶠ y in 𝓝ˢ W.surface, differential (𝓡 4) 𝓘(ℝ, ℝ) W.right y (X y) = 1 ∧
        differential (𝓡 4) 𝓘(ℝ, ℝ) W.top y (X y) = 1) ∧
      (∀ x ∈ K 0, W.left x < 0 ∧ W.right x < 0 ∧ W.top x < 0) ∧
      (∀ x ∈ K 1, 0 < W.left x ∧ 0 < W.right x ∧ W.top x < 0) ∧
      ∀ x ∈ K 2, 0 < W.left x ∧ 0 < W.right x ∧ 0 < W.top x := by
  have : CompactSpace M := hT.compactSpace
  obtain ⟨N, hN, hSN, hNe⟩ := eventually_nhdsSet_iff_exists.1 hS
  set b : M → ℝ := u 1
  set c : M → ℝ := u 2
  set a : M → ℝ := fun y => b y + c y with ha_def
  set n₁ : M → ℝ := fun y => 1 * b y + (-1) * c y with hn₁
  set n₂ : M → ℝ := fun y => 1 * b y + 2 * c y with hn₂
  set n₀ : M → ℝ := fun y => (-2) * b y + (-1) * c y with hn₀
  have hb : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ b := hu.contMDiff 1
  have hc : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ c := hu.contMDiff 2
  have ha : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ a := hb.add hc
  have hc1 : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ n₁ := (contMDiff_const.mul hb).add (contMDiff_const.mul hc)
  have hc2 : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ n₂ := (contMDiff_const.mul hb).add (contMDiff_const.mul hc)
  have hc0 : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ n₀ := (contMDiff_const.mul hb).add (contMDiff_const.mul hc)
  have hua : ∀ y, u 0 y = -a y := fun y => by
    have := hu.sum_eq_zero y
    simp only [a, b, c]
    linarith
  -- signs on the pieces
  have h0a : ∀ x ∈ T 0, a x ≤ 0 ∧ (a x = 0 ↔ x ∈ T 2) := fun x hx => by
    have h1 := hu.nonneg 0 x hx
    have h2 := hu.eq_zero_iff 0 x hx
    rw [hua] at h1 h2
    exact ⟨by linarith, neg_eq_zero.symm.trans h2⟩
  have h0b : ∀ x ∈ T 0, b x ≤ 0 ∧ (b x = 0 ↔ x ∈ T 1) := fun x hx =>
    ⟨hu.succ_nonpos 0 x hx, hu.succ_eq_zero_iff 0 x hx⟩
  have h1b : ∀ x ∈ T 1, 0 ≤ b x ∧ (b x = 0 ↔ x ∈ T 0) := fun x hx =>
    ⟨hu.nonneg 1 x hx, hu.eq_zero_iff 1 x hx⟩
  have h1c : ∀ x ∈ T 1, c x ≤ 0 ∧ (c x = 0 ↔ x ∈ T 2) := fun x hx =>
    ⟨hu.succ_nonpos 1 x hx, hu.succ_eq_zero_iff 1 x hx⟩
  have h2c : ∀ x ∈ T 2, 0 ≤ c x ∧ (c x = 0 ↔ x ∈ T 1) := fun x hx =>
    ⟨hu.nonneg 2 x hx, hu.eq_zero_iff 2 x hx⟩
  have h2a : ∀ x ∈ T 2, 0 ≤ a x ∧ (a x = 0 ↔ x ∈ T 0) := fun x hx => by
    have h1 : u 0 x ≤ 0 := hu.succ_nonpos 2 x hx
    have h2 : u 0 x = 0 ↔ x ∈ T 0 := hu.succ_eq_zero_iff 2 x hx
    rw [hua] at h1 h2
    exact ⟨by linarith, neg_eq_zero.symm.trans h2⟩
  have hcov : ∀ x, x ∈ T 0 ∨ x ∈ T 1 ∨ x ∈ T 2 := fun x => by
    obtain ⟨d, hd⟩ := mem_iUnion.1 (hT.iUnion_eq.ge (mem_univ x))
    fin_cases d
    exacts [Or.inl hd, Or.inr (Or.inl hd), Or.inr (Or.inr hd)]
  have hmemS : ∀ x, x ∈ T 0 → x ∈ T 1 → x ∈ T 2 → x ∈ ⋂ d, T d := fun x h0 h1 h2 =>
    mem_iInter.2 fun d => by fin_cases d <;> assumption
  -- the switches are on away from the surface
  have hpos₁ : ∀ x ∈ T 1, x ∉ ⋂ d, T d → 0 < n₁ x := fun x hx hnS => by
    obtain ⟨hb1, hb2⟩ := h1b x hx
    obtain ⟨hc1, hc2⟩ := h1c x hx
    by_contra hcon
    simp only [n₁] at hcon
    exact hnS (hmemS x (hb2.1 (by linarith)) hx (hc2.1 (by linarith)))
  have hpos₂ : ∀ x ∈ T 2, x ∉ ⋂ d, T d → 0 < n₂ x := fun x hx hnS => by
    obtain ⟨hc1, hc2⟩ := h2c x hx
    obtain ⟨ha1, ha2⟩ := h2a x hx
    by_contra hcon
    simp only [n₂, a] at hcon ha1 ha2
    exact hnS (hmemS x (ha2.1 (by linarith)) (hc2.1 (by linarith)) hx)
  have hpos₀ : ∀ x ∈ T 0, x ∉ ⋂ d, T d → 0 < n₀ x := fun x hx hnS => by
    obtain ⟨ha1, ha2⟩ := h0a x hx
    obtain ⟨hb1, hb2⟩ := h0b x hx
    by_contra hcon
    simp only [n₀, a] at hcon ha1 ha2
    exact hnS (hmemS x hx (hb2.1 (by linarith)) (ha2.1 (by linarith)))
  have hKS : ∀ d, ∀ x ∈ K d, x ∉ ⋂ c', T c' := fun d x hx hxS =>
    disjoint_left.1 (hT.disjoint_interior ((by decide : ∀ d : Fin 3, d ≠ d + 1) d)) (hKT d hx)
      (mem_iInter.1 hxS _)
  have hC : ∀ d, IsCompact (T d \ N ∪ K d) := fun d =>
    ((hT.isCompact_piece d).diff hN).union (hK d)
  have hCS : ∀ d, ∀ x ∈ T d \ N ∪ K d, x ∈ T d ∧ x ∉ ⋂ c', T c' := fun d x hx =>
    hx.elim (fun h => ⟨h.1, fun hS' => h.2 (hSN hS')⟩)
      fun h => ⟨interior_subset (hKT d h), hKS d x h⟩
  obtain ⟨e, ⟨he1, he2, he0⟩, (he : 0 < e)⟩ :=
    ((eventually_two_mul_lt (hC 1) hc1.continuous fun x hx => hpos₁ x (hCS 1 x hx).1
        (hCS 1 x hx).2).and
      ((eventually_two_mul_lt (hC 2) hc2.continuous fun x hx => hpos₂ x (hCS 2 x hx).1
        (hCS 2 x hx).2).and
      (eventually_two_mul_lt (hC 0) hc0.continuous fun x hx => hpos₀ x (hCS 0 x hx).1
        (hCS 0 x hx).2))).and self_mem_nhdsWithin |>.exists
  -- derivatives along the field
  let D : (M → ℝ) → M → ℝ := fun f y => differential (𝓡 4) 𝓘(ℝ, ℝ) f y (X y)
  have hDa : ∀ y, D a y = D b y + D c y := fun y => by
    have h := differential_combine hb hc 1 1 y (X y)
    simpa [D, a] using h
  have hDu0 : ∀ y, D (u 0) y = -D a y := fun y => by
    have h := differential_combine hb hc (-1) (-1) y (X y)
    rw [show (fun z => (-1 : ℝ) * b z + (-1) * c z) = u 0 from funext fun z => by
      rw [hua]; simp [a]; ring] at h
    rw [hDa]
    simp only [D] at h ⊢
    linarith
  have h20a : ∀ x ∈ T 2 ∩ T 0, 0 < D a x := fun x hx => by
    have h := h20 x hx
    have e := hDu0 x
    simp only [D] at e
    rw [e] at h
    exact neg_neg_iff_pos.1 h
  have hcont : ∀ {f : M → ℝ}, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f → ∀ {s : Set M}, ContinuousOn (D f) s :=
    fun hf => (continuous_differential_apply hX hf).continuousOn
  obtain ⟨L, hL₁, hL₂, hL₀, hL₁', hL₂', hL₀', hL⟩ :=
    ((eventually_push (u := a) (v := b) (Du := D a) (Dv := D b) ((hT.isCompact_piece 1).diff hN)
        ha.continuous.continuousOn hb.continuous.continuousOn (hcont ha) (hcont hb)
        (fun x hx => (h1b x hx.1).1) fun x hx h => h01 x ⟨(h1b x hx.1).2.1 h, hx.1⟩).and <|
      (eventually_push (u := b) (v := a) (Du := D b) (Dv := D a) ((hT.isCompact_piece 2).diff hN)
        hb.continuous.continuousOn ha.continuous.continuousOn (hcont hb) (hcont ha)
        (fun x hx => (h2a x hx.1).1) fun x hx h =>
          h20a x ⟨hx.1, (h2a x hx.1).2.1 h⟩).and <|
      (eventually_push (u := fun y => -c y) (v := fun y => -a y) (Du := D c) (Dv := D a)
        ((hT.isCompact_piece 0).diff hN) hc.continuous.neg.continuousOn
        ha.continuous.neg.continuousOn (hcont hc) (hcont ha)
        (fun x hx => neg_nonneg.2 (h0a x hx.1).1) fun x hx h =>
          h20a x ⟨(h0a x hx.1).2.1 (neg_eq_zero.1 h), hx.1⟩).and <|
      (eventually_push_pos (u := a) (v := b) (hK 1) ha.continuous.continuousOn
        hb.continuous.continuousOn fun x hx => hu.pos_of_interior hT (hKT 1 hx)).and <|
      (eventually_push_pos (u := b) (v := a) (hK 2) hb.continuous.continuousOn
        ha.continuous.continuousOn fun x hx => by
          have h : u 0 x < 0 := hu.succ_neg_of_interior hT (hKT 2 hx)
          rw [hua] at h
          linarith).and <|
      (eventually_push_pos (u := fun y => -c y) (v := fun y => -a y) (hK 0)
        hc.continuous.neg.continuousOn ha.continuous.neg.continuousOn fun x hx => by
          have h := hu.pos_of_interior hT (hKT 0 hx)
          rw [hua] at h
          exact h).and (eventually_ge_atTop (0 : ℝ))).exists
  obtain ⟨hs, hs0, hs', hsl, hsl', hsr⟩ := switch_facts he hL
  set s := fun t : ℝ => L * Real.smoothTransition ((t - e) / e)
  -- where the sign of the pushed term is known
  have hsb : ∀ x ∈ T 2, 0 ≤ s (n₁ x) * b x := fun x hx => by
    rcases le_or_gt (n₁ x) e with h | h
    · rw [hsl _ h, zero_mul]
    · simp only [n₁] at h
      exact mul_nonneg (hs0 _) (by linarith [(h2c x hx).1, he])
  have hsa : ∀ x ∈ T 1, 0 ≤ s (n₂ x) * a x ∧ s (n₀ x) * a x ≤ 0 := fun x hx => by
    have h1 := (h1b x hx).1
    have h2 := (h1c x hx).1
    refine ⟨?_, ?_⟩
    · rcases le_or_gt (n₂ x) e with h | h
      · rw [hsl _ h, zero_mul]
      · simp only [n₂] at h
        exact mul_nonneg (hs0 _) (by simp only [a]; linarith [he])
    · rcases le_or_gt (n₀ x) e with h | h
      · rw [hsl _ h, zero_mul]
      · simp only [n₀] at h
        exact mul_nonpos_of_nonneg_of_nonpos (hs0 _) (by simp only [a]; linarith [he])
  let W : WallTriple M :=
    ⟨fun y => a y + s (n₁ y) * b y, fun y => b y + s (n₂ y) * a y, fun y => c y + s (n₀ y) * a y⟩
  have hL0 : ∀ x ∈ T 0, W.left x ≤ 0 ∧ (W.left x = 0 → a x = 0) := fun x hx => by
    have h1 := (h0a x hx).1
    have h2 := mul_nonpos_of_nonneg_of_nonpos (hs0 (n₁ x)) (h0b x hx).1
    exact ⟨by simp only [W]; linarith, fun h => by simp only [W] at h; linarith⟩
  have hR0 : ∀ x ∈ T 0, W.right x ≤ 0 ∧ (W.right x = 0 → b x = 0) := fun x hx => by
    have h1 := (h0b x hx).1
    have h2 := mul_nonpos_of_nonneg_of_nonpos (hs0 (n₂ x)) (h0a x hx).1
    exact ⟨by simp only [W]; linarith, fun h => by simp only [W] at h; linarith⟩
  have hR1 : ∀ x ∈ T 1, 0 ≤ W.right x ∧ (W.right x = 0 → b x = 0) := fun x hx => by
    have h1 := (h1b x hx).1
    have h2 := (hsa x hx).1
    exact ⟨by simp only [W]; linarith, fun h => by simp only [W] at h; linarith⟩
  have hT1 : ∀ x ∈ T 1, W.top x ≤ 0 ∧ (W.top x = 0 → c x = 0) := fun x hx => by
    have h1 := (h1c x hx).1
    have h2 := (hsa x hx).2
    exact ⟨by simp only [W]; linarith, fun h => by simp only [W] at h; linarith⟩
  have hL2 : ∀ x ∈ T 2, 0 ≤ W.left x ∧ (W.left x = 0 → a x = 0) := fun x hx => by
    have h1 := (h2a x hx).1
    have h2 := hsb x hx
    exact ⟨by simp only [W]; linarith, fun h => by simp only [W] at h; linarith⟩
  have hT2 : ∀ x ∈ T 2, 0 ≤ W.top x ∧ (W.top x = 0 → c x = 0) := fun x hx => by
    have h1 := (h2c x hx).1
    have h2 := mul_nonneg (hs0 (n₀ x)) (h2a x hx).1
    exact ⟨by simp only [W]; linarith, fun h => by simp only [W] at h; linarith⟩
  have hpiece : W.piece = T := by
    funext d
    ext x
    fin_cases d
    · refine ⟨fun h => ?_, fun h => ⟨(hL0 x h).1, (hR0 x h).1⟩⟩
      rcases hcov x with h' | h' | h'
      · exact h'
      · exact (h1b x h').2.1 ((hR1 x h').2 (le_antisymm h.2 (hR1 x h').1))
      · exact (h2a x h').2.1 ((hL2 x h').2 (le_antisymm h.1 (hL2 x h').1))
    · refine ⟨fun h => ?_, fun h => ⟨(hR1 x h).1, (hT1 x h).1⟩⟩
      rcases hcov x with h' | h' | h'
      · exact (h0b x h').2.1 ((hR0 x h').2 (le_antisymm (hR0 x h').1 h.1))
      · exact h'
      · exact (h2c x h').2.1 ((hT2 x h').2 (le_antisymm h.2 (hT2 x h').1))
    · refine ⟨fun h => ?_, fun h => ⟨(hL2 x h).1, (hT2 x h).1⟩⟩
      rcases hcov x with h' | h' | h'
      · exact (h0a x h').2.1 ((hL0 x h').2 (le_antisymm (hL0 x h').1 h.1))
      · exact (h1c x h').2.1 ((hT1 x h').2 (le_antisymm (hT1 x h').1 h.2))
      · exact h'
  -- the switches are off near the surface
  have hzero : ∀ x ∈ ⋂ d, T d, a x = 0 ∧ b x = 0 ∧ c x = 0 := fun x hx =>
    ⟨(h0a x (mem_iInter.1 hx 0)).2.2 (mem_iInter.1 hx 2),
      (h0b x (mem_iInter.1 hx 0)).2.2 (mem_iInter.1 hx 1),
      (h1c x (mem_iInter.1 hx 1)).2.2 (mem_iInter.1 hx 2)⟩
  let N' : Set M := N ∩ {y | n₁ y < e ∧ n₂ y < e ∧ n₀ y < e}
  have hN' : IsOpen N' := hN.inter ((isOpen_lt hc1.continuous continuous_const).inter
    ((isOpen_lt hc2.continuous continuous_const).inter (isOpen_lt hc0.continuous continuous_const)))
  have hSN' : (⋂ d, T d) ⊆ N' := fun x hx => by
    obtain ⟨-, hbx, hcx⟩ := hzero x hx
    exact ⟨hSN hx, by simp [n₁, hbx, hcx, he], by simp [n₂, hbx, hcx, he],
      by simp [n₀, hbx, hcx, he]⟩
  have hsurf : W.surface ⊆ ⋂ d, T d := fun x ⟨h1, h2⟩ => by
    have h0 : x ∈ T 0 := hpiece ▸ (show x ∈ W.piece 0 from ⟨h1.le, h2.le⟩)
    exact hmemS x h0 ((h0b x h0).2.1 ((hR0 x h0).2 h2)) ((h0a x h0).2.1 ((hL0 x h0).2 h1))
  have hdl := fun x => differential_add_comp_mul ha hb hc1 hs x (X x)
  have hdr := fun x => differential_add_comp_mul hb ha hc2 hs x (X x)
  have hdt := fun x => differential_add_comp_mul hc ha hc0 hs x (X x)
  have hd1 : ∀ x, D n₁ x = D b x - D c x := fun x =>
    (differential_combine hb hc 1 (-1) x (X x)).trans (by simp [D]; ring)
  have hd2 : ∀ x, D n₂ x = D b x + 2 * D c x := fun x =>
    (differential_combine hb hc 1 2 x (X x)).trans (by simp [D])
  have hd0 : ∀ x, D n₀ x = -2 * D b x - D c x := fun x =>
    (differential_combine hb hc (-2) (-1) x (X x)).trans (by simp [D]; ring)
  have hnear : ∀ y ∈ N', W.left y = a y ∧ W.right y = b y ∧ W.top y = c y := fun y hy =>
    ⟨by simp [W, hsl _ hy.2.1.le], by simp [W, hsl _ hy.2.2.1.le], by simp [W, hsl _ hy.2.2.2.le]⟩
  refine ⟨W, hpiece, eventually_nhdsSet_iff_exists.2 ⟨N', hN', hsurf.trans hSN', fun y hy => ?_⟩,
    ⟨ha.add ((hs.contMDiff.comp hc1).mul hb), fun x hx => ?_⟩,
    ⟨hb.add ((hs.contMDiff.comp hc2).mul ha), fun x hx => ?_⟩,
    ⟨hc.add ((hs.contMDiff.comp hc0).mul ha), fun x hx => ?_⟩,
    fun x hl hr => ?_, fun x hl hr => ?_, fun x hl hr => ?_, fun x hl hr => ?_,
    eventually_nhdsSet_iff_exists.2 ⟨N', hN', hsurf.trans hSN', fun y hy => ⟨?_, ?_⟩⟩,
    fun x hx => ⟨?_, ?_, ?_⟩, fun x hx => ⟨?_, ?_, ?_⟩, fun x hx => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨h1, h2, h3⟩ := hnear y hy
    simp only [h1, h2, h3, a]
    ring
  · show 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => a y + s (n₁ y) * b y) x (X x)
    rw [hdl]
    have hface : x ∈ T 0 → x ∈ T 2 → n₁ x < e := fun h0 h2 => by
      simp only [n₁]; linarith [(h0b x h0).1, (h2c x h2).1, he]
    by_cases h20' : x ∈ T 0 ∧ x ∈ T 2
    · have hlt := hface h20'.1 h20'.2
      rw [hsl _ hlt.le, hsl' _ hlt]
      have := h20a x ⟨h20'.2, h20'.1⟩
      simp only [D] at this
      linarith
    have hx1 : x ∈ T 1 := by
      rcases hcov x with h | h | h
      · exact absurd ⟨h, (h0a x h).2.1 ((hL0 x h).2 hx)⟩ h20'
      · exact h
      · exact absurd ⟨(h2a x h).2.1 ((hL2 x h).2 hx), h⟩ h20'
    by_cases hxN : x ∈ N
    · obtain ⟨e1, e2⟩ := hNe x hxN
      have e3 := hDa x
      have e4 := hd1 x
      simp only [D] at e3 e4
      rw [e3, e4, e1, e2, sub_self, mul_zero, zero_mul]
      linarith [hs0 (n₁ x)]
    · obtain ⟨h1, h2⟩ := hsr _ (he1 x (Or.inl ⟨hx1, hxN⟩))
      rw [h1, h2]
      simp only [W, h1] at hx
      have := hL₁ x ⟨hx1, hxN⟩ hx
      simp only [D] at this
      linarith
  · show 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => b y + s (n₂ y) * a y) x (X x)
    rw [hdr]
    by_cases h01' : x ∈ T 0 ∧ x ∈ T 1
    · have hlt : n₂ x < e := by
        have := (h0a x h01'.1).1
        have := (h1c x h01'.2).1
        simp only [n₂, a] at *
        linarith [he]
      rw [hsl _ hlt.le, hsl' _ hlt]
      linarith [h01 x h01']
    have hx2 : x ∈ T 2 := by
      rcases hcov x with h | h | h
      · exact absurd ⟨h, (h0b x h).2.1 ((hR0 x h).2 hx)⟩ h01'
      · exact absurd ⟨(h1b x h).2.1 ((hR1 x h).2 hx), h⟩ h01'
      · exact h
    by_cases hxN : x ∈ N
    · obtain ⟨e1, e2⟩ := hNe x hxN
      have e3 := hDa x
      have e4 := hd2 x
      simp only [D] at e3 e4
      rw [e3, e4, e1, e2]
      have := mul_nonneg (hs' (n₂ x)) (h2a x hx2).1
      nlinarith [hs0 (n₂ x)]
    · obtain ⟨h1, h2⟩ := hsr _ (he2 x (Or.inl ⟨hx2, hxN⟩))
      rw [h1, h2]
      simp only [W, h1] at hx
      have := hL₂ x ⟨hx2, hxN⟩ hx
      simp only [D] at this
      linarith
  · show 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => c y + s (n₀ y) * a y) x (X x)
    rw [hdt]
    by_cases h12' : x ∈ T 1 ∧ x ∈ T 2
    · have hlt : n₀ x < e := by
        have := (h1b x h12'.1).1
        have := (h2a x h12'.2).1
        simp only [n₀, a] at *
        linarith [he]
      rw [hsl _ hlt.le, hsl' _ hlt]
      linarith [h12 x h12']
    have hx0 : x ∈ T 0 := by
      rcases hcov x with h | h | h
      · exact h
      · exact absurd ⟨h, (h1c x h).2.1 ((hT1 x h).2 hx)⟩ h12'
      · exact absurd ⟨(h2c x h).2.1 ((hT2 x h).2 hx), h⟩ h12'
    by_cases hxN : x ∈ N
    · obtain ⟨e1, e2⟩ := hNe x hxN
      have e3 := hDa x
      have e4 := hd0 x
      simp only [D] at e3 e4
      rw [e3, e4, e1, e2]
      have := mul_nonpos_of_nonneg_of_nonpos (hs' (n₀ x)) (h0a x hx0).1
      nlinarith [hs0 (n₀ x)]
    · obtain ⟨h1, h2⟩ := hsr _ (he0 x (Or.inl ⟨hx0, hxN⟩))
      rw [h1, h2]
      simp only [W, h1] at hx
      have := hL₀ x ⟨hx0, hxN⟩ (by linarith)
      simp only [D] at this
      linarith
  · have h02 : x ∈ T 0 ∧ x ∈ T 2 := by
      rcases hcov x with h | h | h
      · exact ⟨h, (h0a x h).2.1 ((hL0 x h).2 hl)⟩
      · exact absurd (hR1 x h).1 hr.not_ge
      · exact ⟨(h2a x h).2.1 ((hL2 x h).2 hl), h⟩
    refine (hT2 x h02.2).1.lt_of_ne' fun h => ?_
    exact absurd (hR1 x ((h2c x h02.2).2.1 ((hT2 x h02.2).2 h))).1 hr.not_ge
  · have h1 : x ∈ T 1 := by
      rcases hcov x with h | h | h
      · exact absurd (hR0 x h).1 hr.not_ge
      · exact h
      · exact absurd (hR0 x ((h2a x h).2.1 ((hL2 x h).2 hl))).1 hr.not_ge
    refine (hT1 x h1).1.lt_of_ne fun h => ?_
    have h2 := (h1c x h1).2.1 ((hT1 x h1).2 h)
    exact absurd (hR0 x ((h2a x h2).2.1 ((hL2 x h2).2 hl))).1 hr.not_ge
  · filter_upwards [hN'.mem_nhds (hSN' (hsurf ⟨hl, hr⟩))] with y hy h0
    obtain ⟨h1, h2, h3⟩ := hnear y hy
    rw [h1] at h0
    rw [h2, h3]
    simp only [a] at h0
    linarith
  · have hxS := hsurf ⟨hl, hr⟩
    have hxN := (hSN' hxS).2
    have hA : differential (𝓡 4) 𝓘(ℝ, ℝ) W.left x =
        differential (𝓡 4) 𝓘(ℝ, ℝ) b x + differential (𝓡 4) 𝓘(ℝ, ℝ) c x :=
      ContinuousLinearMap.ext fun v => by
        refine (differential_add_comp_mul ha hb hc1 hs x v).trans ?_
        rw [hsl _ hxN.1.le, hsl' _ hxN.1]
        have := differential_combine hb hc 1 1 x v
        simp only [one_mul] at this
        simp [a, this]
    have hB : differential (𝓡 4) 𝓘(ℝ, ℝ) W.right x = differential (𝓡 4) 𝓘(ℝ, ℝ) b x :=
      ContinuousLinearMap.ext fun v => by
        refine (differential_add_comp_mul hb ha hc2 hs x v).trans ?_
        rw [hsl _ hxN.2.1.le, hsl' _ hxN.2.1]
        simp
    rw [hA, hB, LinearIndependent.pair_iff]
    intro p q hpq
    obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (hu.indep x hxS) (p + q) p (by
      rw [← hpq]; module)
    exact ⟨h2, by linarith⟩
  · show differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => b y + s (n₂ y) * a y) y (X y) = 1
    rw [hdr, hsl _ hy.2.2.1.le, hsl' _ hy.2.2.1, (hNe y hy.1).1]
    ring
  · show differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => c y + s (n₀ y) * a y) y (X y) = 1
    rw [hdt, hsl _ hy.2.2.2.le, hsl' _ hy.2.2.2, (hNe y hy.1).2]
    ring
  · refine (hL0 x (interior_subset (hKT 0 hx))).1.lt_of_ne fun h => ?_
    exact disjoint_left.1 (hT.disjoint_interior (by decide : (0 : Fin 3) ≠ 2)) (hKT 0 hx)
      ((h0a x (interior_subset (hKT 0 hx))).2.1 ((hL0 x (interior_subset (hKT 0 hx))).2 h))
  · refine (hR0 x (interior_subset (hKT 0 hx))).1.lt_of_ne fun h => ?_
    exact disjoint_left.1 (hT.disjoint_interior (by decide : (0 : Fin 3) ≠ 1)) (hKT 0 hx)
      ((h0b x (interior_subset (hKT 0 hx))).2.1 ((hR0 x (interior_subset (hKT 0 hx))).2 h))
  · have := hL₀' x hx
    simp only [W, (hsr _ (he0 x (Or.inr hx))).1]
    linarith
  · have := hL₁' x hx
    simp only [W, (hsr _ (he1 x (Or.inr hx))).1]
    linarith
  · have := hu.pos_of_interior hT (hKT 1 hx)
    have := (hsa x (interior_subset (hKT 1 hx))).1
    simp only [W]
    linarith
  · have := hu.succ_neg_of_interior hT (hKT 1 hx)
    have := (hsa x (interior_subset (hKT 1 hx))).2
    simp only [W]
    linarith [show u (1 + 1) x = c x from rfl]
  · have := hsb x (interior_subset (hKT 2 hx))
    have h2 : u 0 x < 0 := hu.succ_neg_of_interior hT (hKT 2 hx)
    rw [hua] at h2
    simp only [W]
    linarith
  · have := hL₂' x hx
    simp only [W, (hsr _ (he2 x (Or.inr hx))).1]
    linarith
  · have := hu.pos_of_interior hT (hKT 2 hx)
    have := mul_nonneg (hs0 (n₀ x)) (h2a x (interior_subset (hKT 2 hx))).1
    simp only [W]
    linarith

end IsFaceFunctions

end HandleCalculus.Trisect

end
