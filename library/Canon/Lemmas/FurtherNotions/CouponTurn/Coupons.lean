import Canon.Lemmas.FurtherNotions.CouponTurn.SquareMaps
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.RibbonGraph.Diagram

/-!
# New parameters on a coupon

Two smooth parametrisations of one coupon differ by a change of parameters of the unit square, and
ribbons that are attached to the bases of a coupon stay attached, in their order, under every change
of parameters.

## Main results

* `FurtherNotions.CouponTurn.exists_isSquareMap`: two parametrisations of one coupon.
* `FurtherNotions.CouponTurn.IsSquareMap.exists_positions`, `FurtherNotions.CouponTurn.IsSquareMap.isLegAt`:
  the ribbons stay attached.
-/

open Set Function Filter RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherNotions.CouponTurn

section

variable {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J ∞ N] {P P' : ℝ × ℝ → N}

/-- A change of parameters between two smooth parametrisations is the restriction of a smooth map of
the plane. -/
theorem exists_reparam (hP : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ P)
    (hd : ∀ q ∈ unitSquare, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J P q))
    (hP' : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ P') {σ : unitSquare ≃ₜ unitSquare}
    (hσ : ∀ q : unitSquare, P' q = P (σ q)) :
    ∃ s : ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ s ∧ ∀ q : unitSquare, s q = σ q := by
  obtain ⟨s, hs⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞))
    𝓘(ℝ, ℝ × ℝ) (M := ℝ × ℝ) (F := ℝ × ℝ) (t := fun x => {v | ∀ h : x ∈ unitSquare, v = σ ⟨x, h⟩})
    (fun x v hv w hw a b _ _ hab h => by rw [hv h, hw h, ← add_smul, hab, one_smul]) fun x => by
    by_cases hx : x ∈ unitSquare
    · obtain ⟨L, V, hV, hL, hLP⟩ := exists_leftInverse_near hP (hd _ (σ ⟨x, hx⟩).2)
      rw [← hσ ⟨x, hx⟩] at hV
      obtain ⟨W, hW, hWσ⟩ := mem_nhds_induced _ _ _ |>.1
        ((continuous_subtype_val.comp σ.continuous).continuousAt.preimage_mem_nhds hLP)
      refine ⟨P' ⁻¹' V ∩ W, inter_mem (hP'.continuous.continuousAt.preimage_mem_nhds hV) hW,
        fun y => L (P' y), hL.comp hP'.contMDiffOn fun y hy => hy.1, fun y hy h => ?_⟩
      exact (congrArg L (hσ ⟨y, h⟩)).trans (hWσ (show ⟨y, h⟩ ∈ Subtype.val ⁻¹' W from hy.2))
    · exact ⟨unitSquareᶜ, (isClosed_Icc.prod isClosed_Icc).isOpen_compl.mem_nhds hx, fun _ => 0,
        contMDiffOn_const, fun y hy h => absurd h hy⟩
  exact ⟨s, s.contMDiff.contDiff, fun q => hs q q.2⟩

end

/-- A change of parameters that keeps the two bases, with their directions, fixes the corners. -/
theorem reparam_corner {σ : unitSquare ≃ₜ unitSquare}
    (hb : ∀ q : unitSquare, ((σ q : ℝ × ℝ).2 = 0 ↔ (q : ℝ × ℝ).2 = 0) ∧
      ((σ q : ℝ × ℝ).2 = 1 ↔ (q : ℝ × ℝ).2 = 1))
    (hm : ∀ q q' : unitSquare, (q : ℝ × ℝ).2 = (q' : ℝ × ℝ).2 →
      (q : ℝ × ℝ).2 = 0 ∨ (q : ℝ × ℝ).2 = 1 →
        (q : ℝ × ℝ).1 ≤ (q' : ℝ × ℝ).1 → (σ q : ℝ × ℝ).1 ≤ (σ q' : ℝ × ℝ).1)
    {q : unitSquare} (h1 : (q : ℝ × ℝ).1 = 0 ∨ (q : ℝ × ℝ).1 = 1)
    (h2 : (q : ℝ × ℝ).2 = 0 ∨ (q : ℝ × ℝ).2 = 1) : (σ q : ℝ × ℝ).1 = (q : ℝ × ℝ).1 := by
  have hq : (q : ℝ × ℝ).2 = (σ.symm q : ℝ × ℝ).2 := by
    have h3 := hb (σ.symm q)
    rw [σ.apply_symm_apply] at h3
    exact h2.elim (fun e => e.trans (h3.1.1 e).symm) fun e => e.trans (h3.2.1 e).symm
  rcases h1 with h | h
  · have h3 := hm q (σ.symm q) hq h2 (h.trans_le (σ.symm q).2.1.1)
    rw [σ.apply_symm_apply] at h3
    exact le_antisymm h3 (h.trans_le (σ q).2.1.1)
  · have h3 := hm (σ.symm q) q hq.symm (hq ▸ h2) ((σ.symm q).2.1.2.trans_eq h.symm)
    rw [σ.apply_symm_apply] at h3
    exact le_antisymm ((σ q).2.1.2.trans_eq h.symm) h3

/-- A change of parameters that keeps the two bases keeps the two sides. -/
theorem reparam_fst {σ : unitSquare ≃ₜ unitSquare}
    (hb : ∀ q : unitSquare, ((σ q : ℝ × ℝ).2 = 0 ↔ (q : ℝ × ℝ).2 = 0) ∧
      ((σ q : ℝ × ℝ).2 = 1 ↔ (q : ℝ × ℝ).2 = 1))
    (hm : ∀ q q' : unitSquare, (q : ℝ × ℝ).2 = (q' : ℝ × ℝ).2 →
      (q : ℝ × ℝ).2 = 0 ∨ (q : ℝ × ℝ).2 = 1 →
        (q : ℝ × ℝ).1 ≤ (q' : ℝ × ℝ).1 → (σ q : ℝ × ℝ).1 ≤ (σ q' : ℝ × ℝ).1)
    {r s : ℝ × ℝ → ℝ × ℝ} (hr : ContDiff ℝ ∞ r) (hs : ContDiff ℝ ∞ s)
    (hsσ : ∀ q : unitSquare, s q = σ q) (hrσ : ∀ q : unitSquare, r q = σ.symm q) {e : ℝ}
    (he : e = 0 ∨ e = 1) (q : unitSquare) (hq : (q : ℝ × ℝ).1 = e) : (σ q : ℝ × ℝ).1 = e := by
  have he' : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
  -- points of the side go to points of the two sides
  have hside : ∀ q : unitSquare, (q : ℝ × ℝ).1 = e → (σ q : ℝ × ℝ).1 = 0 ∨ (σ q : ℝ × ℝ).1 = 1 := by
    intro q hq
    by_contra hne
    rw [not_or] at hne
    have h2 : ¬ ((σ q : ℝ × ℝ).2 = 0 ∨ (σ q : ℝ × ℝ).2 = 1) := fun h2 => by
      rw [reparam_corner hb hm (hq ▸ he) (h2.imp (hb q).1.1 (hb q).2.1), hq] at hne
      exact he.elim hne.1 hne.2
    rw [not_or] at h2
    have hmem := (σ q).2
    have hnhds : unitSquare ∈ 𝓝 (σ q : ℝ × ℝ) :=
      prod_mem_nhds (Icc_mem_nhds (lt_of_le_of_ne hmem.1.1 (Ne.symm hne.1))
        (lt_of_le_of_ne hmem.1.2 hne.2)) (Icc_mem_nhds (lt_of_le_of_ne hmem.2.1 (Ne.symm h2.1))
        (lt_of_le_of_ne hmem.2.2 h2.2))
    have hinj : Injective (fderiv ℝ r (σ q)) := by
      have hd := hr.differentiable (by simp) (σ q)
      exact (injective_fderiv_pair_iff hd.fst hd.snd).2 (right_ne_zero_of_mul_eq_one
        (jac_mul_jac hs hr (fun p hp => by
          rw [hrσ ⟨p, hp⟩, hsσ, σ.apply_symm_apply]) hmem))
    have hopen : map r (𝓝 (σ q : ℝ × ℝ)) = 𝓝 (r (σ q)) :=
      (hr.contDiffAt.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj
        (LinearMap.range_eq_top.2
          ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).1 hinj))
    have hq' : unitSquare ∈ 𝓝 (q : ℝ × ℝ) := by
      rw [← σ.symm_apply_apply q, ← hrσ, ← hopen, Filter.mem_map]
      exact mem_of_superset hnhds fun p hp => by
        show r p ∈ unitSquare
        rw [hrσ ⟨p, hp⟩]
        exact (σ.symm ⟨p, hp⟩).2
    have h1 : (q : ℝ × ℝ) ∈ interior (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
      mem_interior_iff_mem_nhds.2 hq'
    rw [interior_prod_eq, interior_Icc] at h1
    have h3 : e ∈ Ioo (0 : ℝ) 1 := hq ▸ h1.1
    rcases he with rfl | rfl
    exacts [h3.1.ne rfl, h3.2.ne rfl]
  -- and the side is connected
  set y := (q : ℝ × ℝ).2
  have hy : y ∈ Icc (0 : ℝ) 1 := q.2.2
  let pt : ∀ z ∈ Icc (0 : ℝ) 1, unitSquare := fun z hz => ⟨(e, z), he', hz⟩
  have hφ : ∀ z (hz : z ∈ Icc (0 : ℝ) 1), (s (e, z)).1 = 0 ∨ (s (e, z)).1 = 1 := fun z hz => by
    rw [show s (e, z) = σ (pt z hz) from hsσ (pt z hz)]
    exact hside _ rfl
  have hφ0 : (s (e, 0)).1 = e := by
    rw [show s (e, 0) = σ (pt 0 (by simp)) from hsσ (pt 0 (by simp)),
      reparam_corner hb hm he (.inl rfl)]
  have hqy : s (e, y) = σ q := by
    rw [← hsσ q, show (q : ℝ × ℝ) = (e, y) from Prod.ext hq rfl]
  rw [← hqy]
  by_contra hne
  have hc : ContinuousOn (fun z => (s (e, z)).1) (uIcc 0 y) :=
    (hs.continuous.comp (by fun_prop)).fst.continuousOn
  have hhalf : (1 / 2 : ℝ) ∈ uIcc (s (e, 0)).1 (s (e, y)).1 := by
    rw [hφ0]
    rcases he with rfl | rfl
    · rw [(hφ y hy).resolve_left hne]
      exact ⟨by norm_num, by norm_num⟩
    · rw [(hφ y hy).resolve_right hne]
      exact ⟨by norm_num, by norm_num⟩
  obtain ⟨z, hz, hz'⟩ := intermediate_value_uIcc hc hhalf
  rw [uIcc_of_le hy.1] at hz
  rcases hφ z ⟨hz.1, hz.2.trans hy.2⟩ with h | h <;> norm_num [h] at hz'

/-- **Two parametrisations of one coupon** differ by a change of parameters of the unit square. -/
theorem exists_isSquareMap {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace H] {J : ModelWithCorners ℝ F H} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold J ∞ N] {P P' : ℝ × ℝ → N} (hP : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ P)
    (hd : ∀ q ∈ unitSquare, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J P q))
    (hP' : ContMDiff 𝓘(ℝ, ℝ × ℝ) J ∞ P')
    (hd' : ∀ q ∈ unitSquare, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) J P' q))
    (h : IsSameCoupon (unitSquare.domRestrict P) (unitSquare.domRestrict P')) :
    ∃ ρ, IsSquareMap ρ ∧ ∀ q ∈ unitSquare, P' q = P (ρ q) := by
  obtain ⟨σ, hσ, hb, hm⟩ := h
  obtain ⟨τ, hτ, hb', hm'⟩ := IsSameCoupon.symm (w := (id : unitSquare → unitSquare)) (w' := σ)
    ⟨σ, fun _ => rfl, hb, hm⟩
  obtain rfl : τ = σ.symm := Homeomorph.ext fun q => by
    rw [← σ.symm_apply_apply (τ q), ← hτ q]
    rfl
  replace hσ : ∀ q : unitSquare, P' q = P (σ q) := hσ
  obtain ⟨s, hs, hsσ⟩ := exists_reparam hP hd hP' hσ
  obtain ⟨r, hr, hrσ⟩ := exists_reparam hP' hd' hP (σ := σ.symm) fun q => by
    rw [hσ, σ.apply_symm_apply]
  have hmem : ∀ q ∈ unitSquare, s q ∈ unitSquare := fun q hq => hsσ ⟨q, hq⟩ ▸ (σ ⟨q, hq⟩).2
  have hfst : ∀ e : ℝ, e = 0 ∨ e = 1 → ∀ q ∈ unitSquare, (s q).1 = e ↔ q.1 = e := by
    intro e he q hq
    rw [hsσ ⟨q, hq⟩]
    refine ⟨fun h1 => ?_, reparam_fst hb hm hr hs hsσ hrσ he ⟨q, hq⟩⟩
    have h2 := reparam_fst hb' hm' hs hr hrσ hsσ he _ h1
    rwa [σ.symm_apply_apply] at h2
  have hsnd : ∀ q ∈ unitSquare, ((s q).2 = 0 ↔ q.2 = 0) ∧ ((s q).2 = 1 ↔ q.2 = 1) := fun q hq => by
    rw [hsσ ⟨q, hq⟩]
    exact hb ⟨q, hq⟩
  have hdd := hs.differentiable (by simp)
  -- the orientation is kept at a corner, and so everywhere
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := by simp [unitSquare]
  have hpos : 0 ≤ jac (fun q => (s q).1) (fun q => (s q).2) (0, 0) := by
    have h1 := fderiv_of_base (hdd (0, 0)).snd h00 (.inl rfl) (fun q hq => (hmem q hq).2)
      fun q hq => (hsnd q hq).1.2
    have h2 := deriv_nonneg_of_mapsTo (.inl rfl) (hasDerivAt_fst (hdd (0, 0)).fst)
      ((hfst 0 (.inl rfl) _ h00).2 rfl) fun x hx => (hmem (x, 0) ⟨hx, h00.2⟩).1
    rw [jac, h1.1, mul_zero, sub_zero]
    exact mul_nonneg h2 h1.2
  refine ⟨s, ⟨hs, ⟨hmem, fun q hq q' hq' e => ?_, fun q hq => ?_⟩, fun q hq => ?_,
    fun q hq => ⟨hfst 0 (.inl rfl) q hq, hfst 1 (.inr rfl) q hq⟩, hsnd⟩, fun q hq => ?_⟩
  · rw [hsσ ⟨q, hq⟩, hsσ ⟨q', hq'⟩] at e
    exact congrArg Subtype.val (σ.injective (Subtype.ext e))
  · refine ⟨σ.symm ⟨q, hq⟩, (σ.symm ⟨q, hq⟩).2, ?_⟩
    rw [hsσ, σ.apply_symm_apply]
  · by_contra hlt
    obtain ⟨p, hp, hp0⟩ := (isPreconnected_Icc.prod isPreconnected_Icc).intermediate_value hq h00
      (continuous_jac hs.fst hs.snd).continuousOn ⟨not_lt.1 hlt, hpos⟩
    refine right_ne_zero_of_mul_eq_one (jac_mul_jac hr hs (fun p hp => ?_) hp) hp0
    rw [hsσ ⟨p, hp⟩, hrσ, σ.symm_apply_apply]
  · rw [hsσ ⟨q, hq⟩]
    exact hσ ⟨q, hq⟩

/-- The vectors that say how a ribbon leaves a coupon, in terms of the partial derivatives `u` and
`v` of the coupon and of those in new parameters. -/
theorem exists_combination {u v w n : ℝ × ℝ × ℝ} {μ κ η o : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (h : (∃ a : ℝ, ∃ b > 0, w = a • u + (b * o) • v) ∧ 0 < det3 u v n) :
    (∃ a : ℝ, ∃ b > 0, w = a • μ • u + (b * o) • (κ • u + η • v)) ∧
      0 < det3 (μ • u) (κ • u + η • v) n := by
  obtain ⟨⟨a, b, hb, rfl⟩, h⟩ := h
  refine ⟨⟨a / μ - b * o * κ / (μ * η), b / η, div_pos hb hη, ?_⟩, ?_⟩
  · simp only [smul_add, smul_smul, ← add_assoc, ← add_smul]
    congr 2
    · field_simp
      ring
    · field_simp
  · have e : det3 (μ • u) (κ • u + η • v) n = μ * η * det3 u v n := by
      simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    exact e ▸ mul_pos (mul_pos hμ hη) h

/-- A ribbon attached to a base of a coupon stays attached under a change of parameters. -/
theorem IsSquareMap.isLegAt {ρ : ℝ × ℝ → ℝ × ℝ} (H : IsSquareMap ρ) {P : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hP : ContDiff ℝ ∞ P) {γ ν : ℝ → ℝ × ℝ × ℝ} {e top : Bool} {x y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (hxy : ρ (y, level top) = (x, level top)) (h : IsLegAt γ ν P e top x) :
    IsLegAt γ ν (fun q => P (ρ q)) e top y := by
  have hl : level top = 0 ∨ level top = 1 := by cases top <;> simp [level]
  obtain ⟨h1, h2, h3⟩ := H.base (q := (y, level top))
    ⟨hy, by rcases hl with e | e <;> rw [e] <;> simp⟩ hl
  have hd : ∀ v, fderiv ℝ (fun q => P (ρ q)) (y, level top) v =
      (fderiv ℝ ρ (y, level top) v).1 • fderiv ℝ P (x, level top) (1, 0) +
        (fderiv ℝ ρ (y, level top) v).2 • fderiv ℝ P (x, level top) (0, 1) := fun v => by
    rw [fderiv_fun_comp _ (hP.differentiable (by simp) _) (H.smooth.differentiable (by simp) _),
      hxy, ContinuousLinearMap.comp_apply, apply_eq]
  refine ⟨h.1.trans (congrArg P hxy).symm, ?_⟩
  rw [hd, hd, h1, zero_smul, add_zero]
  exact exists_combination h2 h3 h.2

/-- **What is attached to a base of a coupon stays attached**, in its order, under a change of
parameters. -/
theorem IsSquareMap.exists_positions {ρ : ℝ × ℝ → ℝ × ℝ} (H : IsSquareMap ρ) {β : Type*}
    {L L' : β → ℝ → Prop} {top : Bool} (hL : ∀ b, ∀ x, ∀ y ∈ Icc (0 : ℝ) 1,
      ρ (y, level top) = (x, level top) → L b x → L' b y) {bs : List β} {xs : List ℝ}
    (hxs : xs.SortedLT) (hxs' : ∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) (h : List.Forall₂ L bs xs) :
    ∃ ys : List ℝ, ys.SortedLT ∧ (∀ y ∈ ys, y ∈ Ioo (0 : ℝ) 1) ∧ List.Forall₂ L' bs ys := by
  obtain ⟨g, G, hg⟩ := H.exists_inverse
  have hl : level top = 0 ∨ level top = 1 := by cases top <;> simp [level]
  have hq : ∀ x ∈ Icc (0 : ℝ) 1, (x, level top) ∈ unitSquare := fun x hx =>
    ⟨hx, by rcases hl with e | e <;> rw [e] <;> simp⟩
  have hsnd : ∀ x ∈ Icc (0 : ℝ) 1, (g (x, level top)).2 = level top := fun x hx => by
    have h1 := G.snd_iff _ (hq x hx)
    exact hl.elim (fun e => (h1.1.2 e).trans e.symm) fun e => (h1.2.2 e).trans e.symm
  have hmono : StrictMonoOn (fun x => (g (x, level top)).1) (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (G.smooth.fst.continuous.comp (by fun_prop)).continuousOn fun x hx =>
        (G.base (hq x (interior_subset hx)) hl).2.1.trans_eq
          ((hasFDerivAt_fst (𝕜 := ℝ)).comp_hasDerivAt x (hasDerivAt_fst (q := (x, level top))
            (G.smooth.differentiable (by simp) _))).deriv.symm
  have hmem : ∀ x ∈ Ioo (0 : ℝ) 1, (g (x, level top)).1 ∈ Ioo (0 : ℝ) 1 := fun x hx => by
    have hx' := hq x (Ioo_subset_Icc_self hx)
    have h1 := (G.bijOn.mapsTo hx').1
    exact ⟨h1.1.lt_of_ne fun e => hx.1.ne' ((G.fst_iff _ hx').1.1 e.symm),
      h1.2.lt_of_ne fun e => hx.2.ne ((G.fst_iff _ hx').2.1 e)⟩
  refine ⟨xs.map fun x => (g (x, level top)).1, List.Pairwise.sortedLT (List.pairwise_map.2
    (hxs.pairwise.imp_of_mem fun {x x'} hx hx' hlt => hmono (Ioo_subset_Icc_self (hxs' x hx))
      (Ioo_subset_Icc_self (hxs' x' hx')) hlt)), fun y hy => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact hmem x (hxs' x hx)
  · rw [List.forall₂_map_right_iff, List.forall₂_iff_zip]
    rw [List.forall₂_iff_zip] at h
    refine ⟨h.1, fun {b x} hbx => ?_⟩
    have hx := hxs' x (List.of_mem_zip hbx).2
    have hx' := Ioo_subset_Icc_self hx
    have hp : ((g (x, level top)).1, level top) = g (x, level top) := Prod.ext rfl (hsnd x hx').symm
    exact hL b x _ (Ioo_subset_Icc_self (hmem x hx)) ((congrArg ρ hp).trans (hg _ (hq x hx')).2)
      (h.2 hbx)

end FurtherNotions.CouponTurn

end
