/-
Disjoint unions of level families over a set of parameters.
-/
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.LevelLink

/-!
# Unions of level families

When over an open set of parameters one family is the disjoint union of two others, with their
co-orientations, its regular parameters, level links and path cobordisms there are the unions of
theirs.

## Main definitions and results

* `LevelFamily.IsUnion`: the relation.
* `LevelFamily.IsUnion.isRegular`, `LevelFamily.IsUnion.isTransversal`;
* `LevelFamily.IsUnion.isLevelLink_append`, `LevelFamily.IsUnion.isUnionOf`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Lasagna.GlTwo

/-- The differential of a second pair of equations of the zero set of a submersion kills the
kernel of the first one. -/
theorem fderiv_eq_zero_of_zeroSet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G G' : E → ℝ × ℝ} {U : Set E} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hG' : ContDiffOn ℝ ∞ G' U) {p : E} (hp : p ∈ U) (h0 : G p = 0)
    (hs : Function.Surjective (fderiv ℝ G p)) (hz : ∀ x ∈ U, G x = 0 → G' x = 0) {v : E}
    (hv : fderiv ℝ G p v = 0) : fderiv ℝ G' p v = 0 := by
  have hrk : 2 ≤ Module.finrank ℝ E := by
    have h := LinearMap.finrank_le_finrank_of_surjective (f := (fderiv ℝ G p).toLinearMap) hs
    simpa using h
  obtain ⟨π, hπ⟩ := exists_complement (F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 2)))
    (fderiv ℝ G p) hs (by simp; omega)
  obtain ⟨Φ, hpΦ, hΦU, hΦ, hΦs, -⟩ := exists_straightening_of_equation hU hG hp π hπ
  set c : ℝ → _ × (ℝ × ℝ) := fun s => (π p + s • π v, 0)
  have hc : HasDerivAt c (π v, 0) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).smul_const (π v)).const_add (π p)).prodMk
      (hasDerivAt_const (0 : ℝ) (0 : ℝ × ℝ))
    simpa [c] using h
  have hc0 : c 0 = Φ p := by simp [c, hΦ p hpΦ, h0]
  have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), c s ∈ Φ.target :=
    hc.continuousAt.eventually (Φ.open_target.mem_nhds (hc0 ▸ Φ.map_source hpΦ))
  set δ : ℝ → E := fun s => Φ.symm (c s)
  have hδ0 : δ 0 = p := by simp [δ, hc0, Φ.left_inv hpΦ]
  have hδ : DifferentiableAt ℝ δ 0 :=
    ((hΦs.contDiffAt (Φ.open_target.mem_nhds (hc0 ▸ Φ.map_source hpΦ))).differentiableAt
      (by simp)).comp 0 hc.differentiableAt
  have hΦδ : ∀ᶠ s in 𝓝 (0 : ℝ), π (δ s) = (c s).1 ∧ G (δ s) = 0 ∧ δ s ∈ U := by
    filter_upwards [hmem] with s hs'
    have h := Φ.right_inv hs'
    rw [hΦ _ (Φ.map_target hs')] at h
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h, hΦU (Φ.map_target hs')⟩
  have hd : deriv δ 0 = v := by
    refine hπ.1 (Prod.ext ?_ ?_)
    · have h1 : HasDerivAt (fun s => π (δ s)) (π (deriv δ 0)) 0 :=
        π.hasFDerivAt.comp_hasDerivAt 0 hδ.hasDerivAt
      have h2 : HasDerivAt (fun s => π (δ s)) (π v) 0 := by
        refine (HasDerivAt.congr_of_eventuallyEq ?_ (hΦδ.mono fun s hs' => hs'.1))
        exact (ContinuousLinearMap.fst ℝ _ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 hc
      exact h1.unique h2
    · have h1 : HasDerivAt (fun s => G (δ s)) (fderiv ℝ G p (deriv δ 0)) 0 := by
        have hg : HasFDerivAt G (fderiv ℝ G p) (δ 0) := by
          rw [hδ0]
          exact ((hG.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
        exact hg.comp_hasDerivAt 0 hδ.hasDerivAt
      have h2 : HasDerivAt (fun s => G (δ s)) 0 0 :=
        (hasDerivAt_const 0 (0 : ℝ × ℝ)).congr_of_eventuallyEq (hΦδ.mono fun s hs' => hs'.2.1)
      simp only [ContinuousLinearMap.prod_apply]
      rw [h1.unique h2, hv]
  have h1 : HasDerivAt (fun s => G' (δ s)) (fderiv ℝ G' p v) 0 := by
    have hg : HasFDerivAt G' (fderiv ℝ G' p) (δ 0) := by
      rw [hδ0]
      exact ((hG'.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    rw [← hd]
    exact hg.comp_hasDerivAt 0 hδ.hasDerivAt
  exact h1.unique ((hasDerivAt_const 0 (0 : ℝ × ℝ)).congr_of_eventuallyEq
    (hΦδ.mono fun s hs' => hz _ hs'.2.2 hs'.2.1))

theorem pairDet_combination (c d a b : ℝ × ℝ) :
    pairDet (a.1 • c + a.2 • d) (b.1 • c + b.2 • d) = pairDet a b * pairDet c d := by
  simp [pairDet]
  ring

/-- A vector of the plane in a basis. -/
theorem pairDet_solve {c d : ℝ × ℝ} (h : pairDet c d ≠ 0) (y : ℝ × ℝ) :
    (pairDet y d / pairDet c d) • c + (pairDet c y / pairDet c d) • d = y := by
  refine Prod.ext ?_ ?_ <;>
    (simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
     rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]
     simp only [pairDet]
     ring)

namespace LevelFamily

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {W W₁ W₂ : LevelFamily Q} {O : Set Q}

/-- Over the parameters in `O` the family `W` is the disjoint union of `W₁` and `W₂`. -/
structure IsUnion (W W₁ W₂ : LevelFamily Q) (O : Set Q) : Prop where
  /-- The parameters form an open set. -/
  isOpen : IsOpen O
  /-- They lie in the three parameter sets. -/
  subset : O ⊆ W.dom ∧ O ⊆ W₁.dom ∧ O ⊆ W₂.dom
  /-- The points are those of the two parts. -/
  carrier : ∀ q ∈ O, ∀ x, (q, x) ∈ W.carrier ↔ (q, x) ∈ W₁.carrier ∨ (q, x) ∈ W₂.carrier
  /-- The parts are disjoint. -/
  disjoint : ∀ q ∈ O, ∀ x, (q, x) ∈ W₁.carrier → (q, x) ∉ W₂.carrier
  /-- The co-orientation of the first part is that of the union. -/
  compatible : ∀ U g U' g', W₁.IsEquation U g → W.IsEquation U' g' → ∀ p ∈ W₁.carrier, p.1 ∈ O →
    p ∈ U → p ∈ U' → ∀ a b, fderiv ℝ g p a = (1, 0) → fderiv ℝ g p b = (0, 1) →
      0 < pairDet (fderiv ℝ g' p a) (fderiv ℝ g' p b)
  /-- The co-orientation of the second part is that of the union. -/
  compatible₂ : ∀ U g U' g', W₂.IsEquation U g → W.IsEquation U' g' → ∀ p ∈ W₂.carrier, p.1 ∈ O →
    p ∈ U → p ∈ U' → ∀ a b, fderiv ℝ g p a = (1, 0) → fderiv ℝ g p b = (0, 1) →
      0 < pairDet (fderiv ℝ g' p a) (fderiv ℝ g' p b)

omit [FiniteDimensional ℝ Q] in
theorem IsUnion.symm (h : IsUnion W W₁ W₂ O) : IsUnion W W₂ W₁ O :=
  ⟨h.isOpen, ⟨h.subset.1, h.subset.2.2, h.subset.2.1⟩,
    fun q hq x => (h.carrier q hq x).trans or_comm,
    fun q hq x hx hx' => h.disjoint q hq x hx' hx, h.compatible₂, h.compatible⟩

namespace IsUnion

variable (h : IsUnion W W₁ W₂ O)
include h

/-- Near a point of the first part the union is the first part. -/
theorem eventually_mem_iff {p : Q × R3} (hp : p ∈ W₁.carrier) (hO : p.1 ∈ O) :
    ∀ᶠ x in 𝓝 p, x.1 ∈ O ∧ (x ∈ W.carrier ↔ x ∈ W₁.carrier) := by
  have : ProperSpace Q := FiniteDimensional.proper ℝ Q
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 h.isOpen p.1 hO
  set K := Metric.closedBall p.1 (r / 2)
  have hKO : K ⊆ O := (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hC : IsClosed (W₂.carrier ∩ K ×ˢ univ) :=
    (W₂.proper' K (hKO.trans h.subset.2.2) (isCompact_closedBall _ _)).isClosed
  filter_upwards [hC.isOpen_compl.mem_nhds fun h' => h.disjoint _ hO _ hp h'.1,
    continuous_fst.continuousAt.eventually (Metric.closedBall_mem_nhds p.1 (half_pos hr))]
    with x hx hxK
  exact ⟨hKO hxK, (h.carrier _ (hKO hxK) x.2).trans
    (or_iff_left fun h₂ => hx ⟨h₂, hxK, trivial⟩)⟩

/-- At a point of the first part the differentials of equations of the union are positive
combinations of those of the part. -/
theorem exists_comb {p : Q × R3} (hp : p ∈ W₁.carrier) (hO : p.1 ∈ O) {U U' : Set (Q × R3)}
    {g g' : Q × R3 → ℝ × ℝ} (hg : W₁.IsEquation U g) (hg' : W.IsEquation U' g') (hU : p ∈ U)
    (hU' : p ∈ U') : ∃ c d : ℝ × ℝ, 0 < pairDet c d ∧
      ∀ v, fderiv ℝ g' p v = (fderiv ℝ g p v).1 • c + (fderiv ℝ g p v).2 • d := by
  obtain ⟨hUo, hgs, hz, hsur⟩ := W₁.isEquation' U g hg
  obtain ⟨hUo', hgs', hz', -⟩ := W.isEquation' U' g' hg'
  obtain ⟨N, hNsub, hN, hpN⟩ := mem_nhds_iff.1 (h.eventually_mem_iff hp hO)
  set V := U ∩ U' ∩ N
  have hV : IsOpen V := (hUo.inter hUo').inter hN
  obtain ⟨a, ha⟩ := hsur p ⟨hU, hp⟩ (1, 0)
  obtain ⟨b, hb⟩ := hsur p ⟨hU, hp⟩ (0, 1)
  refine ⟨_, _, h.compatible U g U' g' hg hg' p hp hO hU hU' a b ha hb, fun v => ?_⟩
  have h0 := fderiv_eq_zero_of_zeroSet hV (hgs.mono fun x hx => hx.1.1)
    (hgs'.mono fun x hx => hx.1.2) ⟨⟨hU, hU'⟩, hpN⟩ ((hz p hU).1 hp) (hsur p ⟨hU, hp⟩)
    (fun x hx hx0 => (hz' x hx.1.2).1 ((hNsub hx.2).2.2 ((hz x hx.1.1).2 hx0)))
    (v := v - (fderiv ℝ g p v).1 • a - (fderiv ℝ g p v).2 • b) (by simp [ha, hb, Prod.ext_iff])
  simp only [map_sub, map_smul, sub_eq_zero] at h0
  rw [← h0]
  abel

theorem exists_comb_path {γ : ℝ → Q} (hγ : ContDiff ℝ ∞ γ) {z : R3 × ℝ}
    (hp : pathPoint γ z ∈ W₁.carrier) (hO : γ z.2 ∈ O) {U U' : Set (Q × R3)}
    {g g' : Q × R3 → ℝ × ℝ} (hg : W₁.IsEquation U g) (hg' : W.IsEquation U' g')
    (hU : pathPoint γ z ∈ U) (hU' : pathPoint γ z ∈ U') : ∃ c d : ℝ × ℝ, 0 < pairDet c d ∧
      ∀ v, fderiv ℝ (g' ∘ pathPoint γ) z v = (fderiv ℝ (g ∘ pathPoint γ) z v).1 • c +
        (fderiv ℝ (g ∘ pathPoint γ) z v).2 • d := by
  obtain ⟨c, d, hcd, hv⟩ := h.exists_comb hp hO hg hg' hU hU'
  exact ⟨c, d, hcd, fun v => by
    rw [fderiv_comp_pathPoint hγ hg' hU', fderiv_comp_pathPoint hγ hg hU, hv]⟩

/-- A parameter regular for both parts is regular for the union. -/
theorem isRegular {q : Q} (hq : q ∈ O) (h₁ : W₁.IsRegular q) (h₂ : W₂.IsRegular q) :
    W.IsRegular q := by
  have key : ∀ {V V' : LevelFamily Q}, IsUnion W V V' O → V.IsRegular q → ∀ U g,
      W.IsEquation U g → ∀ x, (q, x) ∈ U → (q, x) ∈ V.carrier →
        Function.Surjective fun v : R3 => fderiv ℝ g (q, x) (0, v) := by
    intro V V' hu hV U g hg x hxU hx y
    obtain ⟨U₁, g₁, hg₁, hU₁⟩ := V.exists_equation' _ hx hV.1
    obtain ⟨c, d, hcd, hv⟩ := hu.exists_comb hx hq hg₁ hg hU₁ hxU
    obtain ⟨w, hw⟩ := hV.2 U₁ g₁ hg₁ x ⟨hU₁, hx⟩
      (pairDet y d / pairDet c d, pairDet c y / pairDet c d)
    refine ⟨w, ?_⟩
    show fderiv ℝ g (q, x) (0, w) = y
    rw [hv, show fderiv ℝ g₁ (q, x) (0, w) = _ from hw]
    exact pairDet_solve hcd.ne' y
  refine ⟨h.subset.1 hq, fun U g hg x hx => ?_⟩
  rcases (h.carrier q hq x).1 hx.2 with hx' | hx'
  exacts [key h h₁ U g hg x hx.1 hx', key h.symm h₂ U g hg x hx.1 hx']

/-- A path in `O` transversal for both parts is transversal for the union. -/
theorem isTransversal {γ : ℝ → Q} (hγ : ∀ t, γ t ∈ O) (h₁ : W₁.IsTransversal γ)
    (h₂ : W₂.IsTransversal γ) : W.IsTransversal γ := by
  have key : ∀ {V V' : LevelFamily Q}, IsUnion W V V' O → V.IsTransversal γ → ∀ U g,
      W.IsEquation U g → ∀ z, pathPoint γ z ∈ U → pathPoint γ z ∈ V.carrier →
        Function.Surjective (fderiv ℝ (g ∘ pathPoint γ) z) := by
    intro V V' hu hV U g hg z hzU hz y
    obtain ⟨U₁, g₁, hg₁, hU₁⟩ := V.exists_equation' _ hz (hV.2.2.1 _)
    obtain ⟨c, d, hcd, hv⟩ := hu.exists_comb_path hV.1 hz (hγ _) hg₁ hg hU₁ hzU
    obtain ⟨w, hw⟩ := hV.2.2.2 U₁ g₁ hg₁ z ⟨hU₁, hz⟩
      (pairDet y d / pairDet c d, pairDet c y / pairDet c d)
    refine ⟨w, ?_⟩
    rw [hv, hw]
    exact pairDet_solve hcd.ne' y
  refine ⟨h₁.1, h₁.2.1, fun t => h.subset.1 (hγ t), fun U g hg z hz => ?_⟩
  rcases (h.carrier _ (hγ z.2) z.1).1 hz.2 with hx | hx
  exacts [key h h₁ U g hg z hz.1 hx, key h.symm h₂ U g hg z hz.1 hx]

/-- Positive frames of the first part are positive for the union. -/
theorem isPositiveFrame {γ : ℝ → Q} (hγ : W.IsTransversal γ) (h₁ : W₁.IsTransversal γ)
    {z u w : R3 × ℝ} (hz : pathPoint γ z ∈ W₁.carrier) (hO : γ z.2 ∈ O)
    (ht : W₁.IsTangentFrame γ z u w) (hp : W₁.IsPositiveFrame γ z u w) :
    W.IsTangentFrame γ z u w ∧ W.IsPositiveFrame γ z u w := by
  obtain ⟨U₁, g₁, hg₁, hU₁⟩ := W₁.exists_equation' _ hz (h₁.2.2.1 _)
  obtain ⟨a, ha⟩ := h₁.2.2.2 U₁ g₁ hg₁ z ⟨hU₁, hz⟩ (1, 0)
  obtain ⟨b, hb⟩ := h₁.2.2.2 U₁ g₁ hg₁ z ⟨hU₁, hz⟩ (0, 1)
  have htan : W.IsTangentFrame γ z u w := by
    refine ⟨fun U g hg hU => ?_, ht.2⟩
    obtain ⟨c, d, -, hv⟩ := h.exists_comb_path hγ.1 hz hO hg₁ hg hU₁ hU
    rw [hv, hv, (ht.1 U₁ g₁ hg₁ hU₁).1, (ht.1 U₁ g₁ hg₁ hU₁).2]
    simp
  have hW : pathPoint γ z ∈ W.carrier := (h.carrier _ hO _).2 (Or.inl hz)
  obtain ⟨U, g, hg, hU⟩ := W.exists_equation' _ hW (hγ.2.2.1 _)
  obtain ⟨c, d, hcd, hv⟩ := h.exists_comb_path hγ.1 hz hO hg₁ hg hU₁ hU
  obtain ⟨a', ha'⟩ := hγ.2.2.2 U g hg z ⟨hU, hW⟩ (1, 0)
  obtain ⟨b', hb'⟩ := hγ.2.2.2 U g hg z ⟨hU, hW⟩ (0, 1)
  refine ⟨htan, isPositiveFrame_of_eqn hγ hW htan hg hU ha' hb' ?_⟩
  refine (frameDet_pos_iff (htan.1 U g hg hU).1 (htan.1 U g hg hU).2 ht.2 ha' hb' ?_).2
    (hp U₁ g₁ hg₁ hU₁ a b ha hb)
  rw [hv, hv, ha, hb]
  simpa using hcd

/-- Level links of the parts together are one of the union. -/
theorem isLevelLink_append {q : Q} (hq : q ∈ O) (hr₁ : W₁.IsRegular q) (hr₂ : W₂.IsRegular q)
    {L K : SpaceLink} (hL : W₁.IsLevelLink q L) (hK : W₂.IsLevelLink q K)
    (hd : ∀ i j s t, L.2 i s ≠ K.2 j t) :
    W.IsLevelLink q ⟨L.1 + K.1, L.2.append K.2 hd⟩ := by
  refine ⟨?_, fun U g hg i s hU a b ha hb => ?_⟩
  · show (L.2.append K.2 hd).carrier = _
    ext x
    show x ∈ (L.2.append K.2 hd).carrier ↔ (q, x) ∈ W.carrier
    rw [h.carrier q hq x]
    refine Iff.trans ?_ (or_congr (Set.ext_iff.1 hL.1 x) (Set.ext_iff.1 hK.1 x))
    simp only [Knot.Link.carrier, mem_iUnion, mem_range]
    constructor
    · rintro ⟨i, t, rfl⟩
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · exact Or.inl ⟨j, t, (Knot.Link.append_castAdd L.2 K.2 hd j t).symm⟩
      · exact Or.inr ⟨j, t, (Knot.Link.append_natAdd L.2 K.2 hd j t).symm⟩
    · rintro (⟨j, t, rfl⟩ | ⟨j, t, rfl⟩)
      exacts [⟨_, t, Knot.Link.append_castAdd L.2 K.2 hd j t⟩,
        ⟨_, t, Knot.Link.append_natAdd L.2 K.2 hd j t⟩]
  · have hrW := h.isRegular hq hr₁ hr₂
    have key : ∀ {V V' : LevelFamily Q} {N : SpaceLink}, IsUnion W V V' O → V.IsRegular q →
        V.IsLevelLink q N → ∀ j, (q, N.2 j s) ∈ U →
          fderiv ℝ g (q, N.2 j s) (0, a) = (1, 0) → fderiv ℝ g (q, N.2 j s) (0, b) = (0, 1) →
            0 < planeDet (deriv (N.2 j) s) a b := by
      intro V V' N hu hrV hN j hU ha hb
      have hm : (q, N.2 j s) ∈ V.carrier :=
        (Set.ext_iff.1 hN.1 _).1 (mem_iUnion.2 ⟨j, s, rfl⟩)
      set c : R3 × ℝ := (N.2 j s, 0)
      have hd' : HasDerivAt (fun s' => (N.2 j s', (0 : ℝ))) (deriv (N.2 j) s, 0) s :=
        ((N.2.contDiff j).differentiable (by simp) s).hasDerivAt.prodMk (hasDerivAt_const s 0)
      have hframe : V.IsTangentFrame (fun _ => q) c (deriv (N.2 j) s, 0) (0, 1) := by
        refine ⟨fun U' g' hg' hU' => ⟨?_, ?_⟩, fun x y e => ?_⟩
        · have e := fderiv_eqn_eq_zero contDiff_const hd'.differentiableAt
            (Eventually.of_forall fun s' => (Set.ext_iff.1 hN.1 _).1 (mem_iUnion.2 ⟨j, s', rfl⟩))
            hg' hU' (1 : ℝ)
          rwa [hd'.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul] at e
        · rw [fderiv_comp_pathPoint contDiff_const hg' hU']
          simp [pathPoint]
          exact map_zero _
        · simp [Prod.ext_iff] at e
          exact ⟨e.1.resolve_right (N.2.deriv_ne_zero j s), e.2⟩
      have hposV : V.IsPositiveFrame (fun _ => q) c (deriv (N.2 j) s, 0) (0, 1) := by
        obtain ⟨U', g', hg', hU'⟩ := V.exists_equation' _ hm hrV.1
        obtain ⟨a', ha'⟩ := hrV.2 U' g' hg' _ ⟨hU', hm⟩ (1, 0)
        obtain ⟨b', hb'⟩ := hrV.2 U' g' hg' _ ⟨hU', hm⟩ (0, 1)
        refine isPositiveFrame_of_eqn hrV.isTransversal_const hm hframe hg' hU'
          (a := (a', 0)) (b := (b', 0)) ?_ ?_ ?_
        · rw [fderiv_comp_pathPoint contDiff_const hg' (z := c) hU']; simpa [c, pathPoint] using ha'
        · rw [fderiv_comp_pathPoint contDiff_const hg' (z := c) hU']; simpa [c, pathPoint] using hb'
        · rw [← planeDet_eq_frameDet]
          exact hN.2 U' g' hg' j s hU' a' b' ha' hb'
      have hp := (hu.isPositiveFrame hrW.isTransversal_const hrV.isTransversal_const (z := c) hm hq
        hframe hposV).2 U g hg hU (a, 0) (b, 0)
        (by rw [fderiv_comp_pathPoint contDiff_const hg (z := c) hU]; simpa [c, pathPoint] using ha)
        (by rw [fderiv_comp_pathPoint contDiff_const hg (z := c) hU]; simpa [c, pathPoint] using hb)
      rwa [planeDet_eq_frameDet]
    revert hU ha hb
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [funext (Knot.Link.append_castAdd L.2 K.2 hd j)]
      exact key h hr₁ hL j
    · rw [funext (Knot.Link.append_natAdd L.2 K.2 hd j)]
      exact key h.symm hr₂ hK j

/-- A piece of a path cobordism of the first part is a positive piece of the union's. -/
theorem isPositiveChart {γ : ℝ → Q} (hγ : ∀ t, γ t ∈ O) (h₁ : W₁.IsTransversal γ)
    (h₂ : W₂.IsTransversal γ) {L L' M M' : SpaceLink} {S : Knot.LinkCobordism L.2 L'.2}
    {T : Knot.LinkCobordism M.2 M'.2} (hS : W₁.IsPathCobordism γ S) (hT : W.IsPathCobordism γ T)
    {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → R3 × ℝ}
    (hφ : Knot.IsPositiveChart S.carrier S.coframe V φ) :
    Knot.IsPositiveChart T.carrier T.coframe V φ := by
  have ht := h.isTransversal hγ h₁ h₂
  have hmem : ∀ r ∈ V, pathPoint γ (φ r) ∈ W₁.carrier := fun r hr =>
    (Set.ext_iff.1 hS.1 _).1 (hφ.mapsTo hr)
  refine hT.isPositiveChart ht hφ.isOpen hφ.contDiffOn hφ.injOn (fun V' hV' ho => ?_)
    fun r hr => (h.isPositiveFrame ht h₁ (hmem r hr) (hγ _) (hS.isPositiveFrame h₁ hφ hr).1
      (hS.isPositiveFrame h₁ hφ hr).2).2
  obtain ⟨U, hU, hUeq⟩ := hφ.exists_isOpen_image hV' ho
  refine ⟨U ∩ interior {z | pathPoint γ z ∈ W.carrier ↔ pathPoint γ z ∈ W₁.carrier},
    hU.inter isOpen_interior, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    have h1 : φ r ∈ S.carrier ∩ U := hUeq ▸ mem_image_of_mem φ hr
    refine ⟨?_, h1.2, mem_interior_iff_mem_nhds.2 ?_⟩
    · rw [hT.1]; exact (h.carrier _ (hγ _) _).2 (Or.inl (hmem r (hV' hr)))
    · exact ((contDiff_pathPoint h₁.1).continuous.continuousAt.eventually
        (h.eventually_mem_iff (hmem r (hV' hr)) (hγ _))).mono fun z hz => hz.2
  · rintro z ⟨hz, hzU, hzi⟩
    rw [hUeq]
    rw [hT.1] at hz
    exact ⟨by rw [hS.1]; exact (interior_subset hzi).1 hz, hzU⟩

/-- **The path cobordism of the union is the union of those of the parts.** -/
theorem isUnionOf {γ : ℝ → Q} (hγ : ∀ t, γ t ∈ O) (h₁ : W₁.IsTransversal γ)
    (h₂ : W₂.IsTransversal γ) {L L' K K' U U' : SpaceLink} {S : Knot.LinkCobordism L.2 L'.2}
    {S' : Knot.LinkCobordism K.2 K'.2} {T : Knot.LinkCobordism U.2 U'.2}
    (hS : W₁.IsPathCobordism γ S) (hS' : W₂.IsPathCobordism γ S') (hT : W.IsPathCobordism γ T) :
    IsUnionOf T S S' := by
  refine ⟨?_, fun V φ hφ => h.isPositiveChart hγ h₁ h₂ hS hT hφ,
    fun V φ hφ => h.symm.isPositiveChart hγ h₂ h₁ hS' hT hφ⟩
  rw [hT.1, hS.1, hS'.1]
  ext z
  exact h.carrier _ (hγ z.2) z.1

end IsUnion

end LevelFamily

end Lasagna.GlTwo

end
