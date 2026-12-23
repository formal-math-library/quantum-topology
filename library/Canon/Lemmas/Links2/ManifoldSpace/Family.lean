import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Lemmas.Links2.ManifoldSpace.Slice
import Canon.Published2.ManifoldSpace.Family

/-!
# Continuous families of submanifolds: constructions

Pullback of a continuous family of submanifolds along a continuous map of parameters, and the
members of a family as submanifolds.

## Main results

* `Published2.ManifoldSpace.IsContinuousFamily.comp`: pullback of a family of submanifolds.
* `Published2.ManifoldSpace.IsStructuredFamily.comp`: pullback of a family with structures.
* `Published2.ManifoldSpace.IsContinuousFamily.isSubmanifold`: the members are submanifolds.
* `Published2.ManifoldSpace.isContinuousFamily_const_iff`: the constant families.
* `Published2.ManifoldSpace.IsStructuredFamily.const`: the members of a family with structures.
* `Published2.ManifoldSpace.isFamilyEquation_of_contDiff`: equations smooth in the parameter.
* `Published2.ManifoldSpace.IsContinuousFamily.eventually_inter_nonempty`: members near one that
  meets an open set meet it.
-/

open Set Filter HigherBord
open scoped ContDiff Topology

namespace Published2.ManifoldSpace

variable {P Q V Y : Type*} [TopologicalSpace P] [TopologicalSpace Q] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [TopologicalSpace Y] {n : ℕ∞} {d : ℕ} {U : Set V}

/-- The maps `f q : V → ℝ^c` are equations of the sets `M q` near the parameter `p` and the point
`x`: they are smooth, the derivative of `f p` at `x` is onto, and near `(p, x)` the set `M q` is the
zero set of `f q` and the derivatives of `f q` up to the order `n` are continuous functions of `q`
and the point. -/
structure IsFamilyEquation (n : ℕ∞) (M : P → Set V) (p : P) (x : V) {c : ℕ}
    (f : P → V → Fin c → ℝ) : Prop where
  /-- Each equation is smooth. -/
  contDiff (q : P) : ContDiff ℝ ∞ (f q)
  /-- The equation is regular at the point. -/
  surjective : Function.Surjective (fderiv ℝ (f p) x)
  /-- Near the point the equations cut out the sets and depend continuously on the parameter. -/
  exists_nhds : ∃ N ∈ 𝓝 (p, x), (∀ z ∈ N, z.2 ∈ M z.1 ↔ f z.1 z.2 = 0) ∧
    ∀ k : ℕ, k ≤ n → ContinuousOn (fun z : P × V => iteratedFDeriv ℝ k (f z.1) z.2) N

theorem IsContinuousFamily.exists_isFamilyEquation {M : P → Set V} (h : IsContinuousFamily n d U M)
    (p : P) (x : V) (hx : x ∈ M p) : ∃ (c : ℕ) (f : P → V → Fin c → ℝ),
      c + d = Module.finrank ℝ V ∧ IsFamilyEquation n M p x f :=
  have ⟨c, f, hc, hf, hs, hN⟩ := h.exists_equation p x hx
  ⟨c, f, hc, hf, hs, hN⟩

/-- A family of sets whose total space is closed and which has local equations is continuous. -/
theorem isContinuousFamily_of_isFamilyEquation {M : P → Set V} (hU : ∀ p, M p ⊆ U)
    (hc : ∀ z ∈ closure {z : P × V | z.2 ∈ M z.1}, z.2 ∈ U → z.2 ∈ M z.1)
    (hM : ∀ p, ∀ x ∈ M p, ∃ (c : ℕ) (f : P → V → Fin c → ℝ),
      c + d = Module.finrank ℝ V ∧ IsFamilyEquation n M p x f) : IsContinuousFamily n d U M :=
  ⟨hU, hc, fun p x hx =>
    have ⟨c, f, hc, hf⟩ := hM p x hx
    ⟨c, f, hc, hf.contDiff, hf.surjective, hf.exists_nhds⟩⟩

theorem IsFamilyEquation.comp {M : P → Set V} {g : Q → P} (hg : Continuous g) {q : Q} {x : V}
    {c : ℕ} {f : P → V → Fin c → ℝ} (h : IsFamilyEquation n M (g q) x f) :
    IsFamilyEquation n (fun q => M (g q)) q x fun q => f (g q) where
  contDiff q := h.contDiff (g q)
  surjective := h.surjective
  exists_nhds := by
    obtain ⟨N, hN, hM, hf⟩ := h.exists_nhds
    have hc : Continuous fun z : Q × V => (g z.1, z.2) :=
      (hg.comp continuous_fst).prodMk continuous_snd
    exact ⟨_, hc.continuousAt.preimage_mem_nhds hN, fun z hz => hM _ hz,
      fun k hk => (hf k hk).comp hc.continuousOn fun z hz => hz⟩

/-- A continuous family of submanifolds pulled back along a continuous map. -/
theorem IsContinuousFamily.comp {M : P → Set V} (h : IsContinuousFamily n d U M) {g : Q → P}
    (hg : Continuous g) : IsContinuousFamily n d U fun q => M (g q) :=
  isContinuousFamily_of_isFamilyEquation (fun q => h.subset (g q))
    (fun z hz hzU =>
      have hc : Continuous fun z : Q × V => (g z.1, z.2) :=
        (hg.comp continuous_fst).prodMk continuous_snd
      h.mem_of_mem_closure (g z.1, z.2)
        (map_mem_closure (f := fun z : Q × V => (g z.1, z.2)) hc hz fun _ hw => hw) hzU)
    fun q x hx =>
      have ⟨c, f, hc, hf⟩ := h.exists_isFamilyEquation (g q) x hx
      ⟨c, fun q => f (g q), hc, hf.comp hg⟩

/-- A continuous family of submanifolds with structures pulled back along a continuous map. -/
theorem IsStructuredFamily.comp {ξ : Y → Submodule ℝ V} {W : P → Set (V × Y)}
    (h : IsStructuredFamily n d U ξ W) {g : Q → P} (hg : Continuous g) :
    IsStructuredFamily n d U ξ fun q => W (g q) where
  eq_of_mem h₁ h₂ := h.eq_of_mem h₁ h₂
  isContinuousFamily := h.isContinuousFamily.comp hg
  eventually_mem {q x _} hy O hO :=
    have hc : Continuous fun z : Q × V => (g z.1, z.2) :=
      (hg.comp continuous_fst).prodMk continuous_snd
    (hc.tendsto (q, x)).eventually (h.eventually_mem hy O hO)
  tangentSpace_eq hy := h.tangentSpace_eq hy

theorem IsFamilyEquation.isLocalEquation {M : P → Set V} {p : P} {x : V} {c : ℕ}
    {f : P → V → Fin c → ℝ} (h : IsFamilyEquation n M p x f) : IsLocalEquation (M p) x (f p) := by
  obtain ⟨N, hN, hM, -⟩ := h.exists_nhds
  have hc : Continuous fun y : V => (p, y) := by fun_prop
  obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds hN)
  refine ⟨h.contDiff p, h.surjective, O, hOo, hxO, ?_⟩
  ext y
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, and_congr_left_iff]
  exact fun hy => hM (p, y) (hO hy)

/-- The members of a continuous family are submanifolds. -/
theorem IsContinuousFamily.isSubmanifold {M : P → Set V} (h : IsContinuousFamily n d U M)
    (p : P) : IsSubmanifold d (M p) := fun x hx =>
  have ⟨c, f, hc, hf⟩ := h.exists_isFamilyEquation p x hx
  ⟨c, f p, hc, hf.isLocalEquation⟩

/-- A constant family is continuous exactly when its member is a submanifold closed in `U`. -/
theorem isContinuousFamily_const_iff [Nonempty P] {M : Set V} :
    IsContinuousFamily n d U (fun _ : P => M) ↔
      M ⊆ U ∧ closure M ∩ U ⊆ M ∧ IsSubmanifold d M := by
  have hcl : closure {z : P × V | z.2 ∈ M} = {z | z.2 ∈ closure M} := by
    have h : {z : P × V | z.2 ∈ M} = univ ×ˢ M := by
      ext z
      simp
    rw [h, closure_prod_eq, closure_univ]
    ext z
    simp
  constructor
  · intro h
    obtain ⟨p⟩ := ‹Nonempty P›
    exact ⟨h.subset p, fun x hx => h.mem_of_mem_closure (p, x) (hcl ▸ hx.1) hx.2,
      h.isSubmanifold p⟩
  · rintro ⟨hU, hc, hM⟩
    refine isContinuousFamily_of_isFamilyEquation (fun _ => hU) (fun z hz hzU => hc ⟨?_, hzU⟩)
      fun p x hx => ?_
    · rw [hcl] at hz
      exact hz
    · obtain ⟨c, F, hcd, hF, hs, O, hO, hxO, hMO⟩ := hM x hx
      refine ⟨c, fun _ => F, hcd, fun _ => hF, hs, univ ×ˢ O,
        prod_mem_nhds univ_mem (hO.mem_nhds hxO), fun z hz => ?_, fun k _ => ?_⟩
      · have h : z.2 ∈ M ∩ O ↔ z.2 ∈ F ⁻¹' {0} ∩ O := by rw [hMO]
        simpa [hz.2] using h
      · exact ((hF.continuous_iteratedFDeriv (m := k) (mod_cast le_top)).comp
          continuous_snd).continuousOn

/-- A member of a continuous family of submanifolds with structures is a submanifold with structure:
the constant family is continuous, with control of derivatives of any order. -/
theorem IsStructuredFamily.const {ξ : Y → Submodule ℝ V} {W : P → Set (V × Y)}
    (h : IsStructuredFamily n d U ξ W) (m : ℕ∞) (p : P) :
    IsStructuredFamily m d U ξ fun _ : Unit => W p :=
  have hp := h.comp (continuous_const : Continuous fun _ : Unit => p)
  { hp with isContinuousFamily :=
      isContinuousFamily_const_iff.2 (isContinuousFamily_const_iff.1 hp.isContinuousFamily) }

/-- A smooth function of the parameter and the point gives equations that vary continuously. -/
theorem isFamilyEquation_of_contDiff {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {M : B → Set V} {p : B} {x : V} {c : ℕ} {F : B × V → Fin c → ℝ} (hF : ContDiff ℝ ∞ F)
    (hs : Function.Surjective (fderiv ℝ (fun y => F (p, y)) x))
    (hM : ∀ᶠ z in 𝓝 (p, x), z.2 ∈ M z.1 ↔ F z = 0) :
    IsFamilyEquation n M p x fun q y => F (q, y) where
  contDiff _ := hF.comp (contDiff_const.prodMk contDiff_id)
  surjective := hs
  exists_nhds := ⟨_, hM, fun _ hz => hz, fun k _ =>
    (continuous_iteratedFDeriv_slice hF k).continuousOn⟩

/-- Equations of order `1`: the maps and their derivatives are continuous in both variables. -/
theorem isFamilyEquation_one {M : P → Set V} {p : P} {x : V} {c : ℕ} {f : P → V → Fin c → ℝ}
    (hf : ∀ q, ContDiff ℝ ∞ (f q)) (hs : Function.Surjective (fderiv ℝ (f p) x))
    (h0 : Continuous fun z : P × V => f z.1 z.2)
    (h1 : Continuous fun z : P × V => fderiv ℝ (f z.1) z.2)
    (hM : ∀ q y, y ∈ M q ↔ f q y = 0) : IsFamilyEquation 1 M p x f where
  contDiff := hf
  surjective := hs
  exists_nhds := by
    refine ⟨univ, univ_mem, fun z _ => hM z.1 z.2, fun k hk => ?_⟩
    obtain rfl | rfl : k = 0 ∨ k = 1 := by
      have : k ≤ 1 := mod_cast hk
      omega
    · exact ((continuousMultilinearCurryFin0 ℝ V (Fin c → ℝ)).symm.continuous.comp h0).continuousOn
    · refine (((continuousMultilinearCurryFin1 ℝ V (Fin c → ℝ)).symm.continuous.comp
        h1).congr fun z => ?_).continuousOn
      ext v
      simp

section Equation

variable {M : P → Set V} {p : P} {x : V} {c : ℕ} {f : P → V → Fin c → ℝ}

theorem IsFamilyEquation.continuousAt_iteratedFDeriv (h : IsFamilyEquation n M p x f) {k : ℕ}
    (hk : k ≤ n) : ContinuousAt (fun z : P × V => iteratedFDeriv ℝ k (f z.1) z.2) (p, x) :=
  have ⟨_, hN, _, hf⟩ := h.exists_nhds
  (hf k hk).continuousAt hN

theorem IsFamilyEquation.continuousAt_apply (h : IsFamilyEquation n M p x f) :
    ContinuousAt (fun z : P × V => f z.1 z.2) (p, x) :=
  (continuousMultilinearCurryFin0 ℝ V (Fin c → ℝ)).continuous.continuousAt.comp
    (h.continuousAt_iteratedFDeriv (k := 0) (mod_cast bot_le))

theorem IsFamilyEquation.continuousAt_fderiv (h : IsFamilyEquation n M p x f) (hn : 1 ≤ n) :
    ContinuousAt (fun z : P × V => fderiv ℝ (f z.1) z.2) (p, x) := by
  have h1 := (continuousMultilinearCurryFin1 ℝ V (Fin c → ℝ)).continuous.continuousAt.comp
    (h.continuousAt_iteratedFDeriv (k := 1) (mod_cast hn))
  refine h1.congr (Eventually.of_forall fun z => ?_)
  ext v
  simp

theorem IsFamilyEquation.eventually_mem_iff (h : IsFamilyEquation n M p x f) :
    ∀ᶠ z in 𝓝 (p, x), z.2 ∈ M z.1 ↔ f z.1 z.2 = 0 :=
  have ⟨_, hN, hM, _⟩ := h.exists_nhds
  mem_of_superset hN hM

end Equation

/-- When a member of a continuous family misses a compact subset of `U`, so do the nearby members. -/
theorem IsContinuousFamily.eventually_inter_eq_empty {M : P → Set V} (h : IsContinuousFamily n d U M)
    {K : Set V} (hK : IsCompact K) (hKU : K ⊆ U) {p : P} (hp : M p ∩ K = ∅) :
    ∀ᶠ q in 𝓝 p, M q ∩ K = ∅ := by
  have hev : ∀ᶠ q in 𝓝 p, ∀ x ∈ K, x ∉ M q := by
    refine hK.eventually_forall_of_forall_eventually fun x hx => ?_
    have hx' : (p, x) ∉ closure {z : P × V | z.2 ∈ M z.1} := fun hcl =>
      (eq_empty_iff_forall_notMem.1 hp x) ⟨h.mem_of_mem_closure _ hcl (hKU hx), hx⟩
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx'] with z hz hzM
    exact hz (subset_closure hzM)
  filter_upwards [hev] with q hq
  exact eq_empty_iff_forall_notMem.2 fun x hx => hq x hx.2 hx.1

/-- When a member of a continuous family meets an open set, so do the nearby members. -/
theorem IsContinuousFamily.eventually_inter_nonempty [FiniteDimensional ℝ V] {M : P → Set V}
    (h : IsContinuousFamily n d U M) (hn : 1 ≤ n) {p : P} {x : V} (hx : x ∈ M p) {G : Set V}
    (hG : G ∈ 𝓝 x) : ∀ᶠ q in 𝓝 p, (M q ∩ G).Nonempty := by
  obtain ⟨c, f, -, hf⟩ := h.exists_isFamilyEquation p x hx
  have hfx : f p x = 0 := (hf.eventually_mem_iff.self_of_nhds).1 hx
  let A : V →L[ℝ] Fin c → ℝ := fderiv ℝ (f p) x
  have hA : A.range = ⊤ := LinearMap.range_eq_top.2 hf.surjective
  let s := A.nonlinearRightInverseOfSurjective hA
  have hs : 0 < s.nnnorm := A.nonlinearRightInverseOfSurjective_nnnorm_pos hA
  have hs' : (0 : ℝ) < (s.nnnorm : ℝ)⁻¹ := inv_pos.2 hs
  have hev : ∀ᶠ z in 𝓝 (p, x), (z.2 ∈ M z.1 ↔ f z.1 z.2 = 0) ∧
      ‖fderiv ℝ (f z.1) z.2 - A‖ ≤ (s.nnnorm⁻¹ / 2 : NNReal) := by
    refine hf.eventually_mem_iff.and ?_
    have h1 : Tendsto (fun z : P × V => ‖fderiv ℝ (f z.1) z.2 - A‖) (𝓝 (p, x)) (𝓝 0) := by
      simpa [A] using ((hf.continuousAt_fderiv hn).sub (continuousAt_const (y := A))).norm.tendsto
    refine h1.eventually (ge_mem_nhds ?_)
    simpa using hs'
  rw [nhds_prod_eq] at hev
  obtain ⟨S, hS, T, hT, hST⟩ := mem_prod_iff.1 hev
  obtain ⟨r, hr, hrT⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hT hG)
  have h0 : Tendsto (fun q => ‖f q x‖) (𝓝 p) (𝓝 0) := by
    have h1 : ContinuousAt (fun q => f q x) p :=
      hf.continuousAt_apply.comp (f := fun q => (q, x)) (by fun_prop)
    simpa [hfx] using h1.norm.tendsto
  filter_upwards [hS, h0.eventually (ge_mem_nhds (show 0 < (s.nnnorm : ℝ)⁻¹ / 2 * r by positivity))]
    with q hq hq0
  have happ : ApproximatesLinearOn (f q) A (Metric.closedBall x r) (s.nnnorm⁻¹ / 2) := by
    intro y hy z hz
    exact Convex.norm_image_sub_le_of_norm_fderiv_le'
      (fun w _ => ((hf.contDiff q).differentiable (by simp)) w)
      (fun w hw => (hST (mk_mem_prod hq (hrT hw).1)).2) (convex_closedBall x r) hz hy
  obtain ⟨y, hy, hy0⟩ := happ.surjOn_closedBall_of_nonlinearRightInverse s hr.le Subset.rfl
    (show (0 : Fin c → ℝ) ∈ _ by
      rw [Metric.mem_closedBall, dist_comm, dist_zero_right]
      refine hq0.trans (le_of_eq ?_)
      push_cast
      ring)
  exact ⟨y, (hST (mk_mem_prod hq (hrT hy).1)).1.2 hy0, (hrT hy).2⟩

end Published2.ManifoldSpace
