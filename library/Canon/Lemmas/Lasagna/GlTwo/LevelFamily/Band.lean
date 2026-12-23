/-
The levels near a regular height are a product.
-/
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.PathMap

/-!
# Bands round regular heights

In a family over `P × ℝ` take a point of `P` and a height that is regular there.  In a tube round
its level the levels of nearby heights are graphs over the level, so between two nearby heights the
levels form the product of the level with the interval.

## Main definitions and results

* `LevelFamily.between W p a b`: the levels over `p` between the heights `a` and `b`.
* `LevelFamily.isCompact_between`: compactness.
* `LevelFamily.IsRegular.exists_band`: the product.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Lasagna.GlTwo.LevelFamily

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The points of space-time on the levels over `p` between the heights `a` and `b`. -/
def between (W : LevelFamily (P × ℝ)) (p : P) (a b : ℝ) : Set (R3 × ℝ) :=
  {z | pathPoint (Prod.mk p) z ∈ W.carrier ∧ z.2 ∈ Icc a b}

/-- The points of the level at a parameter. -/
def levelSet {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] (W : LevelFamily Q) (q : Q) :
    Set R3 :=
  {x | (q, x) ∈ W.carrier}

variable {W : LevelFamily (P × ℝ)} {p : P}

theorem isCompact_between {a b : ℝ} (hdom : ∀ s ∈ Icc a b, (p, s) ∈ W.dom) :
    IsCompact (W.between p a b) := by
  have hK := W.proper' (Prod.mk p '' Icc a b) (image_subset_iff.2 hdom)
    (isCompact_Icc.image (Continuous.prodMk_right p))
  have e : W.between p a b = (fun c : (P × ℝ) × R3 => (c.2, c.1.2)) ''
      (W.carrier ∩ (Prod.mk p '' Icc a b) ×ˢ univ) := by
    ext ⟨x, s⟩
    constructor
    · rintro ⟨h, hs⟩
      exact ⟨((p, s), x), ⟨h, ⟨s, hs, rfl⟩, trivial⟩, rfl⟩
    · rintro ⟨⟨q, y⟩, ⟨h, ⟨s', hs', rfl⟩, -⟩, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨h, hs'⟩
  rw [e]
  exact hK.image (continuous_snd.prodMk (continuous_snd.comp continuous_fst))

/-- In a tube round a component of a regular level the nearby levels are graphs. -/
theorem exists_graph_nhds {a : ℝ} (hr : W.IsRegular (p, a)) {n : ℕ}
    {L : Knot.Link (𝓡 3) R3 n} (hL : L.carrier = W.levelSet (p, a)) (T : Knot.Tube L) (i : Fin n)
    (t₀ : ℝ) :
    ∃ M : Set ((ℝ × ℂ) × ℝ), IsOpen M ∧ ((t₀, (0 : ℂ)), a) ∈ M ∧
      (∀ y ∈ M, y.1.1 ∈ Ioo (t₀ - π / 2) (t₀ + π / 2)) ∧
      (∀ y ∈ M, ∀ y' ∈ M, ((p, y.2), T i y.1) ∈ W.carrier → ((p, y'.2), T i y'.1) ∈ W.carrier →
        y.1.1 = y'.1.1 → y.2 = y'.2 → y = y') ∧
      ∀ᶠ r : ℝ × ℝ in 𝓝 (t₀, a), ∃ w : ℂ, ((p, r.2), T i (r.1, w)) ∈ W.carrier := by
  have hmem : ∀ t, ((p, a), L i t) ∈ W.carrier := fun t =>
    (Set.ext_iff.1 hL _).1 (mem_iUnion.2 ⟨i, t, rfl⟩)
  obtain ⟨U, g, hg, hU⟩ := W.exists_equation' _ (hmem t₀) hr.1
  obtain ⟨hUo, hgs, hzero, -⟩ := W.isEquation' U g hg
  have hTc : ContDiff ℝ ∞ (T i) := by
    have h := T.contMDiff i
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiff_iff_contDiff.1 h
  have hTi : Injective (fderiv ℝ (T i) (t₀, 0)) := by
    have h := T.mfderiv_injective i (t₀, 0)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    rw [mfderiv_eq_fderiv] at h
    exact h
  set ψ : (ℝ × ℂ) × ℝ → (P × ℝ) × R3 := fun y => ((p, y.2), T i y.1)
  have hψ : ContDiff ℝ ∞ ψ :=
    (contDiff_const.prodMk contDiff_snd).prodMk (hTc.comp contDiff_fst)
  set G : (ℝ × ℂ) × ℝ → ℝ × ℝ := g ∘ ψ
  have hO : IsOpen (ψ ⁻¹' U) := hUo.preimage hψ.continuous
  have hG : ContDiffOn ℝ ∞ G (ψ ⁻¹' U) := hgs.comp hψ.contDiffOn (mapsTo_preimage _ _)
  set y₀ : (ℝ × ℂ) × ℝ := ((t₀, 0), a)
  have hy₀ : ψ y₀ = ((p, a), L i t₀) := by simp [ψ, y₀, T.core]
  have hy₀U : y₀ ∈ ψ ⁻¹' U := by rw [mem_preimage, hy₀]; exact hU
  have hψd : ∀ v : (ℝ × ℂ) × ℝ,
      fderiv ℝ ψ y₀ v = ((0, v.2), fderiv ℝ (T i) (t₀, 0) v.1) := fun v => by
    have h : HasFDerivAt ψ (((0 : (ℝ × ℂ) × ℝ →L[ℝ] P).prod
        (ContinuousLinearMap.snd ℝ (ℝ × ℂ) ℝ)).prod
          ((fderiv ℝ (T i) (t₀, 0)).comp (ContinuousLinearMap.fst ℝ (ℝ × ℂ) ℝ))) y₀ :=
      ((hasFDerivAt_const p y₀).prodMk hasFDerivAt_snd).prodMk
        (((hTc.differentiable (by simp)) (t₀, 0)).hasFDerivAt.comp y₀ hasFDerivAt_fst)
    rw [h.fderiv]
    rfl
  have hGd : ∀ v, fderiv ℝ G y₀ v = fderiv ℝ g ((p, a), L i t₀)
      ((0, v.2), fderiv ℝ (T i) (t₀, 0) v.1) := fun v => by
    rw [fderiv_comp y₀ ((hgs.contDiffAt (hUo.mem_nhds hy₀U)).differentiableAt (by simp))
      (hψ.differentiable (by simp) y₀), ContinuousLinearMap.comp_apply, hψd, hy₀]
  -- along the core the equations vanish
  have hcore : fderiv ℝ G y₀ ((1, 0), 0) = 0 := by
    have hc : HasDerivAt (fun t : ℝ => ((t, (0 : ℂ)), a)) ((1, 0), 0) t₀ :=
      ((hasDerivAt_id' t₀).prodMk (hasDerivAt_const t₀ (0 : ℂ))).prodMk (hasDerivAt_const t₀ a)
    have hev : (fun t : ℝ => G ((t, 0), a)) =ᶠ[𝓝 t₀] fun _ => 0 := by
      filter_upwards [hc.continuousAt.eventually (hO.mem_nhds hy₀U)] with t ht
      refine (hzero _ ht).1 ?_
      show ((p, a), T i (t, 0)) ∈ W.carrier
      rw [T.core]
      exact hmem t
    exact
      (((hG.contDiffAt (hO.mem_nhds hy₀U)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      t₀ hc).unique ((hasDerivAt_const t₀ 0).congr_of_eventuallyEq hev)
  -- across it they are a bijection
  set D : ℂ →L[ℝ] ℝ × ℝ := (fderiv ℝ G y₀).comp
    ((ContinuousLinearMap.inl ℝ (ℝ × ℂ) ℝ).comp (ContinuousLinearMap.inr ℝ ℝ ℂ))
  have hTs : Surjective (fderiv ℝ (T i) (t₀, 0)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (T i) (t₀, 0)).toLinearMap)
      (by simp [Complex.finrank_real_complex])).1 hTi
  have hDs : Surjective D := fun y => by
    obtain ⟨v, hv⟩ := hr.2 U g hg (L i t₀) ⟨hU, hmem t₀⟩ y
    obtain ⟨⟨τ, w⟩, rfl⟩ := hTs v
    refine ⟨w, ?_⟩
    have h1 : fderiv ℝ G y₀ ((τ, w), 0) = y := by rw [hGd]; exact hv
    have h2 : (((τ, w), 0) : (ℝ × ℂ) × ℝ) = τ • ((1, 0), 0) + ((0, w), 0) := by simp
    rw [h2, map_add, map_smul, hcore, smul_zero, zero_add] at h1
    exact h1
  have hDi : Injective D := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) (by simp [Complex.finrank_real_complex])).2 hDs
  set π' : (ℝ × ℂ) × ℝ →L[ℝ] ℝ × ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℂ) ℝ)).prod
      (ContinuousLinearMap.snd ℝ (ℝ × ℂ) ℝ)
  have hbij : Bijective (π'.prod (fderiv ℝ G y₀)) := by
    have hinj : Injective (π'.prod (fderiv ℝ G y₀)) := by
      refine (injective_iff_map_eq_zero _).2 ?_
      rintro ⟨⟨τ, w⟩, s⟩ hv
      simp only [π', ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_comp,
        Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        Prod.mk_eq_zero] at hv
      obtain ⟨⟨rfl, rfl⟩, hv⟩ := hv
      have : w = 0 := (injective_iff_map_eq_zero D).1 hDi w hv
      simp [this]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (π'.prod (fderiv ℝ G y₀)).toLinearMap)
      (by simp [Complex.finrank_real_complex])).1 hinj⟩
  obtain ⟨Φ, hy₀Φ, hΦU, hΦ, -, -⟩ := exists_straightening_of_equation hO hG hy₀U π' hbij
  have hG0 : ∀ y ∈ Φ.source, ψ y ∈ W.carrier → Φ y = ((y.1.1, y.2), 0) := fun y hy h => by
    rw [hΦ y hy]
    exact Prod.ext rfl ((hzero _ (hΦU hy)).1 h)
  refine ⟨Φ.source ∩ {y | y.1.1 ∈ Ioo (t₀ - π / 2) (t₀ + π / 2)},
    Φ.open_source.inter (isOpen_Ioo.preimage (continuous_fst.comp continuous_fst)),
    ⟨hy₀Φ, show t₀ ∈ Ioo _ _ from ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩,
    fun y hy => hy.2,
    fun y hy y' hy' h h' e₁ e₂ => Φ.injOn hy.1 hy'.1
      (by rw [hG0 y hy.1 h, hG0 y' hy'.1 h', e₁, e₂]), ?_⟩
  have ht : ((t₀, a), (0 : ℝ × ℝ)) ∈ Φ.target := by
    have h := Φ.map_source hy₀Φ
    rwa [hG0 y₀ hy₀Φ (by rw [hy₀]; exact hmem t₀)] at h
  filter_upwards [(Φ.open_target.preimage (continuous_id.prodMk continuous_const)).mem_nhds ht]
    with r hr
  have hs := Φ.map_target hr
  have e := Φ.right_inv hr
  rw [hΦ _ hs] at e
  simp only [Prod.mk.injEq] at e
  refine ⟨(Φ.symm (r, 0)).1.2, ?_⟩
  have e' : ((Φ.symm (r, 0)).1.1, (Φ.symm (r, 0)).2) = r := e.1
  have hc : ψ (Φ.symm (r, 0)) ∈ W.carrier := (hzero _ (hΦU hs)).2 e.2
  rw [← show (Φ.symm (r, 0)).1.1 = r.1 from congrArg Prod.fst e',
    ← show (Φ.symm (r, 0)).2 = r.2 from congrArg Prod.snd e']
  exact hc

/-- **Near a regular height the levels are a product.** -/
theorem IsRegular.exists_band {a : ℝ} (hr : W.IsRegular (p, a)) :
    ∃ δ > 0, (∀ s ∈ Icc (a - δ) (a + δ), (p, s) ∈ W.dom) ∧
      ∃ e : W.between p (a - δ) (a + δ) ≃ₜ W.levelSet (p, a) × Icc (a - δ) (a + δ),
        (∀ z, ((e z).2 : ℝ) = z.1.2) ∧ ∀ z, z.1.2 = a → ((e z).1 : R3) = z.1.1 := by
  classical
  set L := levelLink hr
  have hL : L.2.carrier = W.levelSet (p, a) := (isLevelLink_levelLink hr).1
  obtain ⟨T⟩ := Knot.Tube.nonempty L.2
  -- the projection of the tube to the level
  let τ : Fin L.1 × (ℝ × ℂ) → R3 := fun d => T d.1 d.2
  have hτc : Continuous τ := continuous_prod_of_discrete_left.2 fun i => T.continuous i
  have hτo : IsOpenMap τ := fun S hS => by
    have e : τ '' S = ⋃ i, T i '' {y | (i, y) ∈ S} := by
      ext x
      simp [τ, Prod.exists]
    rw [e]
    exact isOpen_iUnion fun i => T.isOpenMap i _ (hS.preimage (Continuous.prodMk_right i))
  set N := range τ
  have hN : IsOpen N := hτo.isOpen_range
  have hq' : IsOpenQuotientMap (rangeFactorization τ) :=
    ⟨rangeFactorization_surjective, hτc.subtype_mk _,
      fun S hS => isOpen_induced_iff.2 ⟨τ '' S, hτo S hS, Set.ext fun x =>
        ⟨fun ⟨d, hd, he⟩ => ⟨d, hd, Subtype.ext he⟩,
          fun ⟨d, hd, he⟩ => ⟨d, hd, congrArg Subtype.val he⟩⟩⟩⟩
  have hcore : ∀ i t, L.2 i t ∈ W.levelSet (p, a) := fun i t => hL ▸ mem_iUnion.2 ⟨i, t, rfl⟩
  let q : R3 → R3 := fun x => if h : x ∈ N then L.2 h.choose.1 h.choose.2.1 else x
  have hq : ∀ i t w, q (T i (t, w)) = L.2 i t := fun i t w => by
    have h : T i (t, w) ∈ N := ⟨(i, t, w), rfl⟩
    simp only [q, dif_pos h]
    obtain ⟨e, -, k, hk⟩ := T.injective h.choose_spec
    rw [e, show h.choose.2.1 = t + k * (2 * π) by linarith]
    exact (L.2.periodic i).int_mul k t
  have hqN : ∀ x ∈ N, q x ∈ W.levelSet (p, a) := by
    rintro _ ⟨⟨i, t, w⟩, rfl⟩
    simpa only [τ, hq] using hcore i t
  have hAN : ∀ x ∈ W.levelSet (p, a), x ∈ N ∧ q x = x := fun x hx => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 (hL.symm ▸ hx : x ∈ L.2.carrier)
    rw [← T.core]
    exact ⟨⟨(i, t, 0), rfl⟩, (hq i t 0).trans (T.core i t).symm⟩
  have hqc : ContinuousOn q N := by
    refine continuousOn_iff_continuous_domRestrict.2 (hq'.continuous_comp_iff.1 ?_)
    have e : N.domRestrict q ∘ rangeFactorization τ = fun d => L.2 d.1 d.2.1 :=
      funext fun d => hq d.1 d.2.1 d.2.2
    rw [e]
    exact continuous_prod_of_discrete_left.2 fun i =>
      (L.2.contDiff i).continuous.comp continuous_fst
  -- a compact window
  obtain ⟨δ₀, hδ₀, hball⟩ :=
    Metric.isOpen_iff.1 (W.isOpen_dom'.preimage (Continuous.prodMk_right p)) a hr.1
  have hwin : ∀ s ∈ Icc (a - δ₀ / 2) (a + δ₀ / 2), (p, s) ∈ W.dom := fun s hs => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2])
  set Z := W.between p (a - δ₀ / 2) (a + δ₀ / 2)
  have hZ : IsCompact Z := isCompact_between hwin
  have hwinN : Icc (a - δ₀ / 2) (a + δ₀ / 2) ∈ 𝓝 a :=
    Icc_mem_nhds (by linarith) (by linarith)
  -- nearby levels lie in the tube
  have hin : ∀ᶠ s in 𝓝 a, ∀ x, (x, s) ∈ Z → x ∈ N := by
    have hcl : IsClosed (Prod.snd '' (Z \ N ×ˢ univ)) :=
      ((hZ.diff (hN.prod isOpen_univ)).image continuous_snd).isClosed
    have ha : a ∉ Prod.snd '' (Z \ N ×ˢ univ) := by
      rintro ⟨⟨x, s⟩, ⟨hz, hn⟩, rfl⟩
      exact hn ⟨(hAN x hz.1).1, trivial⟩
    filter_upwards [hcl.isOpen_compl.mem_nhds ha] with s hs x hx
    by_contra hn
    exact hs ⟨(x, s), ⟨hx, fun h => hn h.1⟩, rfl⟩
  obtain ⟨δ₁, hδ₁, hδ₁N⟩ := Metric.eventually_nhds_iff_ball.1 (hin.and hwinN)
  set Z₁ := W.between p (a - δ₁ / 2) (a + δ₁ / 2)
  have hsmall : ∀ s ∈ Icc (a - δ₁ / 2) (a + δ₁ / 2), s ∈ Metric.ball a δ₁ := fun s hs => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have hZ₁ : IsCompact Z₁ := isCompact_between fun s hs => hwin s (hδ₁N s (hsmall s hs)).2
  have hZ₁N : ∀ z ∈ Z₁, z.1 ∈ N := fun z hz =>
    (hδ₁N z.2 (hsmall _ hz.2)).1 z.1 ⟨hz.1, (hδ₁N z.2 (hsmall _ hz.2)).2⟩
  have hqZ : ContinuousOn (fun z : R3 × ℝ => q z.1) Z₁ :=
    hqc.comp continuous_fst.continuousOn hZ₁N
  choose M hMo hMmem hMt hMinj hMex using fun i t => exists_graph_nhds hr hL T i t
  -- nearby levels meet each fibre once
  let χ : Fin L.1 → (ℝ × ℂ) × ℝ → R3 × ℝ := fun i y => (T i y.1, y.2)
  have hχ : ∀ i t, IsOpen (χ i '' M i t) := fun i t =>
    ((T.isOpenMap i).prodMap IsOpenMap.id) _ (hMo i t)
  have hinj : ∀ᶠ s in 𝓝 a, ∀ x x', (x, s) ∈ Z₁ → (x', s) ∈ Z₁ → q x = q x' → x = x' := by
    set B := {c : (R3 × ℝ) × (R3 × ℝ) | c ∈ Z₁ ×ˢ Z₁ ∧ c.1.2 = c.2.2 ∧ q c.1.1 = q c.2.1} \
      ⋃ (i : Fin L.1) (t : ℝ), (χ i '' M i t) ×ˢ (χ i '' M i t)
    have hB : IsCompact B := by
      refine ((hZ₁.prod hZ₁).of_isClosed_subset ?_ fun c hc => hc.1).diff
        (isOpen_iUnion fun i => isOpen_iUnion fun t => (hχ i t).prod (hχ i t))
      have h1 : ContinuousOn (fun c : (R3 × ℝ) × (R3 × ℝ) =>
          ((c.1.2, q c.1.1), (c.2.2, q c.2.1))) (Z₁ ×ˢ Z₁) :=
        ((continuous_snd.comp continuous_fst).continuousOn.prodMk
          (hqZ.comp continuous_fst.continuousOn fun c hc => hc.1)).prodMk
          ((continuous_snd.comp continuous_snd).continuousOn.prodMk
          (hqZ.comp continuous_snd.continuousOn fun c hc => hc.2))
      convert h1.preimage_isClosed_of_isClosed (hZ₁.prod hZ₁).isClosed isClosed_diagonal using 1
      ext c
      simp [Prod.ext_iff]
    have ha : a ∉ (fun c : (R3 × ℝ) × (R3 × ℝ) => c.1.2) '' B := by
      rintro ⟨⟨⟨x, s⟩, x', s'⟩, ⟨⟨⟨hz, hz'⟩, e, he⟩, hn⟩, hsa⟩
      simp only at e hn he hsa
      subst e
      subst hsa
      obtain rfl : x = x' := by rwa [(hAN x hz.1).2, (hAN x' hz'.1).2] at he
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 (hL.symm ▸ hz.1 : x ∈ L.2.carrier)
      have hm : (L.2 i t, s) ∈ χ i '' M i t := ⟨_, hMmem i t, by simp [χ, T.core]⟩
      exact hn (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨t, hm, hm⟩⟩)
    filter_upwards [((hB.image (continuous_snd.comp continuous_fst)).isClosed.isOpen_compl.mem_nhds
      ha)] with s hs x x' hz hz' he
    by_contra hne
    refine hs ⟨((x, s), (x', s)), ⟨⟨⟨hz, hz'⟩, rfl, he⟩, fun hu => ?_⟩, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hu
    obtain ⟨t, ⟨y, hy, hye⟩, y', hy', hye'⟩ := mem_iUnion.1 hi
    simp only [χ, Prod.mk.injEq] at hye hye'
    obtain ⟨rfl, rfl⟩ := hye
    obtain ⟨rfl, hs'⟩ := hye'
    rw [show y.1 = (y.1.1, y.1.2) from rfl, show y'.1 = (y'.1.1, y'.1.2) from rfl, hq, hq] at he
    obtain ⟨-, k, hk⟩ := L.2.injective he
    have h1 := hMt i t y hy
    have h2 := hMt i t y' hy'
    have hk0 : k = 0 := by
      have : |(k : ℝ)| < 1 := by
        have h3 : |(k : ℝ) * (2 * π)| < π := by
          rw [← hk, abs_lt]
          constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
        rw [abs_mul, abs_of_pos Real.two_pi_pos] at h3
        nlinarith [Real.pi_pos, abs_nonneg (k : ℝ)]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
    rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
    exact hne (by rw [hMinj i t y hy y' hy' hz.1 (hs' ▸ hz'.1) hk hs'.symm])
  -- nearby levels meet each fibre
  have hsurj : ∀ᶠ s in 𝓝 a, ∀ y ∈ W.levelSet (p, a), ∃ x, ((p, s), x) ∈ W.carrier ∧ q x = y := by
    have h : ∀ᶠ s in 𝓝 a, ∀ i, ∀ t ∈ Icc 0 (2 * π), ∃ w : ℂ, ((p, s), T i (t, w)) ∈ W.carrier := by
      refine eventually_all.2 fun i =>
        isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
      exact (continuous_swap.tendsto' (a, t) (t, a) rfl).eventually (hMex i t)
    filter_upwards [h] with s hs y hy
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 (hL.symm ▸ hy : y ∈ L.2.carrier)
    obtain ⟨t', ht', he⟩ := (L.2.periodic i).exists_mem_Ico₀ Real.two_pi_pos t
    obtain ⟨w, hw⟩ := hs i t' (Ico_subset_Icc_self ht')
    exact ⟨_, hw, (hq i t' w).trans he.symm⟩
  obtain ⟨δ₂, hδ₂, hgood⟩ := Metric.eventually_nhds_iff_ball.1
    ((hinj.and hsurj).and (Icc_mem_nhds (show a - δ₁ / 2 < a by linarith)
      (show a < a + δ₁ / 2 by linarith)))
  refine ⟨δ₂ / 2, by linarith, ?_⟩
  have hball₂ : ∀ s ∈ Icc (a - δ₂ / 2) (a + δ₂ / 2), s ∈ Metric.ball a δ₂ := fun s hs => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have hdom : ∀ s ∈ Icc (a - δ₂ / 2) (a + δ₂ / 2), (p, s) ∈ W.dom := fun s hs =>
    hwin s (hδ₁N s (hsmall s (hgood s (hball₂ s hs)).2)).2
  have hsub : W.between p (a - δ₂ / 2) (a + δ₂ / 2) ⊆ Z₁ := fun z hz =>
    ⟨hz.1, (hgood _ (hball₂ _ hz.2)).2⟩
  let F : W.between p (a - δ₂ / 2) (a + δ₂ / 2) →
      W.levelSet (p, a) × Icc (a - δ₂ / 2) (a + δ₂ / 2) := fun z =>
    (⟨q z.1.1, hqN _ (hZ₁N _ (hsub z.2))⟩, ⟨z.1.2, z.2.2⟩)
  have hF : Continuous F :=
    (Continuous.subtype_mk (hqZ.comp_continuous continuous_subtype_val fun z => hsub z.2) _).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  have hbij : Bijective F := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, s⟩, hz⟩ ⟨⟨x', s'⟩, hz'⟩ e
      obtain rfl : s = s' := congrArg (fun c => (c.2 : ℝ)) e
      obtain rfl := (hgood s (hball₂ s hz.2)).1.1 x x' (hsub hz) (hsub hz')
        (congrArg (fun c => (c.1 : R3)) e)
      rfl
    · rintro ⟨⟨y, hy⟩, ⟨s, hs⟩⟩
      obtain ⟨x, hx, e⟩ := (hgood s (hball₂ s hs)).1.2 y hy
      exact ⟨⟨(x, s), hx, hs⟩, Prod.ext (Subtype.ext e) rfl⟩
  have : CompactSpace (W.between p (a - δ₂ / 2) (a + δ₂ / 2)) :=
    isCompact_iff_compactSpace.1 (isCompact_between hdom)
  refine ⟨hdom, hF.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hbij), fun z => rfl,
    fun z hz => (hAN z.1.1 ?_).2⟩
  have h := z.2.1
  simp only [pathPoint] at h
  rwa [hz] at h

end Lasagna.GlTwo.LevelFamily

end
