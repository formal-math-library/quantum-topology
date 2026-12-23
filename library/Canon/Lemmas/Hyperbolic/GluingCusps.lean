/-
A cusp compactification with a gluing has its cusps at vertices.
-/
import Canon.Lemmas.Hyperbolic.CentralCovolume
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.CuspidalLifts
import Canon.Lemmas.Hyperbolic.CuspidalNeighbourhoods
import Canon.Lemmas.Triangulation.OrderedGluingStars

/-!
# Cusps lie at vertices

If a point with two nonzero coordinates of a lifted tetrahedron of a gluing homeomorphic to the
cusp compactification were parabolic, the lifts of small balls about the points identified with it
would, normalised at one nearby point, agree under the gluing and form a compact set meeting each
orbit at most once. The translates of this set would cover a horoball at the parabolic point by
disjoint open pieces, so one piece covers it, which the parabolic element forbids.

## Main results

* `Hyperbolic.CompleteStructure.mem_range_ofPoint_lift`
-/

noncomputable section

open Set Topology Filter OrderedGluing
open scoped MatrixGroups OnePoint

namespace Hyperbolic.CompleteStructure

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- A group element fixing a point of hyperbolic space translates trivially. -/
theorem translate_eq_self_of_fixed {g : SL(2, ℂ)} (hg : moebius g ∈ S.Γ) {x : UpperHalfSpace}
    (h : CuspidalHalfSpace.translate g hg (CuspidalHalfSpace.ofPoint x) =
      CuspidalHalfSpace.ofPoint x)
    (y : CuspidalHalfSpace S.Γ) : CuspidalHalfSpace.translate g hg y = y :=
  CuspidalHalfSpace.translate_eq_self hg (S.free _ hg x (Sum.inl_injective h)) y

/-- **No parabolic set with one point in each orbit.** A compact set of the enlarged space, at
most one point in each orbit, cannot contain a parabolic point and cover a neighbourhood of it up
to the group. -/
theorem false_of_compact_section (hS : S.IsOriented) [T2Space (CuspCompactification S.Γ)]
    {C O : Set (CuspidalHalfSpace S.Γ)} (hC : IsCompact C)
    (hinj : InjOn CuspCompactification.mk C) (hO : IsOpen O)
    (hOC : MapsTo CuspCompactification.mk O (CuspCompactification.mk '' C))
    {p : {p : OnePoint ℂ // IsParabolicFixedPoint S.Γ p}}
    (hp : CuspidalHalfSpace.ofCusp p ∈ O) : False := by
  -- `O` may be enlarged to a set invariant under the group
  set O' := CuspCompactification.mk ⁻¹' (CuspCompactification.mk '' O) with hO'def
  have hO' : IsOpen O' :=
    (CuspCompactification.isOpenMap_mk hS _ hO).preimage continuous_quot_mk
  have hO'C : MapsTo CuspCompactification.mk O' (CuspCompactification.mk '' C) := by
    rintro y ⟨o, ho, e⟩
    rw [← e]
    exact hOC ho
  obtain ⟨g, hg⟩ := exists_moebiusAtInfinity_infty_eq p.1
  obtain ⟨R, hR⟩ := CuspidalHalfSpace.exists_height_subset hg hO' ⟨_, hp, rfl⟩
  obtain ⟨h, hh, hh1, hht⟩ := p.2.exists_height_preserving hg
  set H : Set UpperHalfSpace := (fun q => g • q) '' {q | max R 0 < q.t} with hH
  have hHO : ∀ x ∈ H, CuspidalHalfSpace.ofPoint x ∈ O' := by
    rintro _ ⟨q, hq, rfl⟩
    exact hR q ((le_max_left _ _).trans_lt hq)
  let piece : S.Γ → Set UpperHalfSpace := fun γ =>
    {x | x ∈ H ∧ CuspidalHalfSpace.ofPoint (γ.1 x) ∈ C}
  have hcover : ∀ x ∈ H, ∃ γ, x ∈ piece γ := fun x hx => by
    obtain ⟨u, hu, e⟩ := hO'C (hHO x hx)
    obtain ⟨k, hk, hku⟩ := (CuspCompactification.mk_eq_mk_iff hS).1 e.symm
    rw [CuspidalHalfSpace.translate_ofPoint] at hku
    exact ⟨⟨_, hk⟩, hx, hku ▸ hu⟩
  have hmk : ∀ (γ : S.Γ) (x : UpperHalfSpace),
      CuspCompactification.mk (CuspidalHalfSpace.ofPoint (Γ := S.Γ) (γ.1 x)) =
        CuspCompactification.mk (CuspidalHalfSpace.ofPoint x) := fun γ x =>
    ((CuspCompactification.mk_ofPoint_eq_mk_ofPoint_iff _ _).2 ⟨γ.1, γ.2, rfl⟩).symm
  have huniq : ∀ x γ γ', x ∈ piece γ → x ∈ piece γ' → γ = γ' := fun x γ γ' h₁ h₂ => by
    have e : γ.1 x = γ'.1 x :=
      Sum.inl_injective (hinj h₁.2 h₂.2 ((hmk γ x).trans (hmk γ' x).symm))
    have := S.free _ (γ'⁻¹ * γ).2 x (show γ'.1⁻¹ (γ.1 x) = x from by
      rw [e]; exact γ'.1.symm_apply_apply x)
    exact (inv_mul_eq_one.1 (Subtype.ext this : γ'⁻¹ * γ = 1)).symm
  have hHo : IsOpen H := (IsometryEquiv.constSMul g).toHomeomorph.isOpenMap _
    (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val))
  have hopen : ∀ γ, IsOpen (piece γ) := fun γ => by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, hxC⟩
    obtain ⟨r, hr, hball⟩ := exists_ball_disjoint_of_free S.free S.properlyDiscontinuous (γ.1 x)
    set B : Set (CuspidalHalfSpace S.Γ) := CuspidalHalfSpace.ofPoint '' Metric.ball (γ.1 x) r
    have hB : IsOpen B := CuspidalHalfSpace.isOpenEmbedding_ofPoint.isOpenMap _ Metric.isOpen_ball
    set C' := C \ B
    have hC'' : IsCompact (CuspCompactification.mk '' C') := (hC.diff hB).image continuous_quot_mk
    have hC' : IsClosed (CuspCompactification.mk '' C') := hC''.isClosed
    have hzC' : CuspCompactification.mk (CuspidalHalfSpace.ofPoint (Γ := S.Γ) (γ.1 x)) ∉
        CuspCompactification.mk '' C' := by
      rintro ⟨u, ⟨huC, huB⟩, e⟩
      exact huB (hinj huC hxC e ▸ ⟨_, Metric.mem_ball_self hr, rfl⟩)
    have hcont : Continuous fun y => CuspidalHalfSpace.ofPoint (Γ := S.Γ) (γ.1 y) :=
      CuspidalHalfSpace.isOpenEmbedding_ofPoint.continuous.comp γ.1.continuous
    have hev1 : ∀ᶠ y in 𝓝 x, γ.1 y ∈ Metric.ball (γ.1 x) r :=
      γ.1.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
    have hev2 : ∀ᶠ y in 𝓝 x, CuspCompactification.mk (CuspidalHalfSpace.ofPoint (Γ := S.Γ)
        (γ.1 y)) ∉ CuspCompactification.mk '' C' :=
      (hC'.isOpen_compl.preimage (continuous_quot_mk.comp hcont)).mem_nhds hzC'
    filter_upwards [hHo.mem_nhds hx, hev1, hev2] with y hy h₁ h₂
    refine ⟨hy, ?_⟩
    obtain ⟨u, hu, e⟩ := hO'C (hHO y hy)
    have e' := e.trans (hmk γ y).symm
    have huB : u ∈ B := by
      by_contra huB
      exact h₂ ⟨u, ⟨hu, huB⟩, e'⟩
    obtain ⟨w, hw, rfl⟩ := huB
    obtain ⟨δ, hδ, hδw⟩ := (CuspCompactification.mk_ofPoint_eq_mk_ofPoint_iff _ _).1 e'
    have hδ1 : δ = 1 := by
      by_contra hδ1
      exact Set.disjoint_left.1 (hball δ hδ hδ1) ⟨w, hw, hδw⟩ h₁
    rw [hδ1] at hδw
    exact (show w = γ.1 y from hδw) ▸ hu
  obtain ⟨x₀, hx₀⟩ : H.Nonempty :=
    ⟨g • UpperHalfSpace.mk 0 (max R 0 + 1) (by positivity), _,
      show max R 0 < max R 0 + 1 from lt_add_one _, rfl⟩
  obtain ⟨γ₀, hγ₀⟩ := hcover x₀ hx₀
  have hall : H ⊆ piece γ₀ := by
    refine IsPreconnected.subset_left_of_subset_union (v := ⋃ γ ∈ {γ | γ ≠ γ₀}, piece γ)
      (hopen γ₀) (isOpen_biUnion fun γ _ => hopen γ)
      (Set.disjoint_left.2 fun x h₁ h₂ => ?_) (fun x hx => ?_) ⟨x₀, hx₀, hγ₀⟩
      (isPreconnected_image_smul_setOf_lt_t g (le_max_right _ _))
    · obtain ⟨γ, hne, h₂⟩ := mem_iUnion₂.1 h₂
      exact hne (huniq x γ γ₀ h₂ h₁)
    · obtain ⟨γ, hγ⟩ := hcover x hx
      by_cases e : γ = γ₀
      · exact Or.inl (e ▸ hγ)
      · exact Or.inr (mem_iUnion₂.2 ⟨γ, e, hγ⟩)
  have hx₁ : moebius h x₀ ∈ H := by
    obtain ⟨q, hq, rfl⟩ := hx₀
    refine ⟨(g⁻¹ * h * g) • q, ?_, ?_⟩
    · show max R 0 < ((g⁻¹ * h * g) • q).t
      rw [hht]
      exact hq
    · show g • (g⁻¹ * h * g) • q = h • g • q
      rw [smul_smul, smul_smul, mul_assoc g⁻¹, mul_inv_cancel_left]
  have e : γ₀.1 (moebius h x₀) = γ₀.1 x₀ := Sum.inl_injective
    (hinj (hall hx₁).2 hγ₀.2 (((hmk γ₀ _).trans (hmk ⟨_, hh⟩ x₀)).trans (hmk γ₀ x₀).symm))
  exact hh1 (S.free _ hh x₀ (γ₀.1.injective e))

/-- **Cusps lie at vertices.** A point with two nonzero coordinates is lifted into hyperbolic
space. -/
theorem mem_range_ofPoint_lift (hS : S.IsOriented) {K : OrderedGluing}
    (f : K.Space ≃ₜ CuspCompactification S.Γ)
    (lift : Fin K.numTet → C(stdSimplex ℝ (Fin 4), CuspidalHalfSpace S.Γ))
    (hlift : ∀ t x, CuspCompactification.mk (lift t x) = f (K.toSpace t x))
    {t : Fin K.numTet} {x : stdSimplex ℝ (Fin 4)} {a b : Fin 4} (hab : a ≠ b) (ha : x a ≠ 0)
    (hb : x b ≠ 0) : lift t x ∈ range CuspidalHalfSpace.ofPoint := by
  have : T2Space (CuspCompactification S.Γ) := f.t2Space
  rcases hp : lift t x with y | p
  · exact ⟨y, rfl⟩
  exfalso
  -- a neighbourhood of the cusp without other cusps
  obtain ⟨g₀, hg₀⟩ := exists_moebiusAtInfinity_infty_eq p.1
  set N := CuspCompactification.mk '' (insert (CuspidalHalfSpace.ofCusp p)
    (CuspidalHalfSpace.ofPoint '' horoball g₀)) with hN
  have hNo : IsOpen N := CuspCompactification.isOpenMap_mk hS _
    (CuspidalHalfSpace.isOpen_insert_horoball g₀ p hg₀)
  have hcusp : ∀ q, CuspCompactification.mk (CuspidalHalfSpace.ofCusp q) ∈ N →
      CuspCompactification.mk (CuspidalHalfSpace.ofCusp q) = f (K.toSpace t x) := by
    rintro q ⟨u, rfl | ⟨y, -, rfl⟩, e⟩
    · rw [← e, ← hlift, hp]; rfl
    · exact (CuspCompactification.mk_ofCusp_ne_mk_ofPoint y q e.symm).elim
  obtain ⟨r, hr0, hr⟩ := exists_radius (K := K) t x
    (U := (fun b : Fin K.numTet × stdSimplex ℝ (Fin 4) => f (K.toSpace b.1 b.2)) ⁻¹' N)
    (hNo.preimage (f.continuous.comp continuous_quot_mk)) (fun c hc => by
      show f (K.toSpace c.1 c.2) ∈ N
      rw [← show K.toSpace t x = K.toSpace c.1 c.2 from hc, ← hlift, hp]
      exact ⟨_, mem_insert _ _, rfl⟩)
  set Cl := K.fiber t x
  have hxCl : (t, x) ∈ Cl := show K.toSpace t x = K.toSpace t x from rfl
  have hsupp : ∀ c ∈ Cl, ∀ j, c.2 j ≠ 0 → r < c.2 j := fun c hc j hj => by
    linarith [(hr c hc).1 j hj]
  have hsep : ∀ c ∈ Cl, ∀ c' ∈ Cl, ∀ z, c'.1 = c.1 → dist z c.2 ≤ r → dist z c'.2 ≤ r →
      c' = c := fun c hc c' hc' z h₁ h₂ h₃ => by
    refine Prod.ext h₁ (by_contra fun h => ?_)
    have := (hr c hc).2.2 c' hc' h₁ h
    linarith [dist_triangle_left c'.2 c.2 z]
  -- the only cusp in a ball is its centre
  have honly : ∀ c ∈ Cl, ∀ z, dist z c.2 ≤ r → z ≠ c.2 →
      lift c.1 z ∈ range CuspidalHalfSpace.ofPoint := fun c hc z hz hne => by
    rcases hq : lift c.1 z with y | q
    · exact ⟨y, rfl⟩
    · have h1 : CuspCompactification.mk (CuspidalHalfSpace.ofCusp q) = f (K.toSpace c.1 z) := by
        rw [← hlift, hq]; rfl
      have h2 : (c.1, z) ∈ Cl :=
        f.injective ((hcusp q (h1 ▸ (hr c hc).2.1 z hz)).symm.trans h1)
      exact absurd (congrArg Prod.snd (hsep c hc (c.1, z) h2 z rfl hz (by simp [hr0.le]))) hne
  -- a point near `x` in its open face
  have ha' : r < x a := hsupp _ hxCl a ha
  have hb' : r < x b := hsupp _ hxCl b hb
  let y₀ : stdSimplex ℝ (Fin 4) :=
    ⟨fun j => x j + ((if j = a then r / 2 else 0) + if j = b then -(r / 2) else 0),
      fun j => by
        have := stdSimplex.zero_le x j
        rcases eq_or_ne j b with rfl | hjb
        · simp [hab.symm]; linarith
        · simp only [if_neg hjb, add_zero]; split <;> linarith,
      by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [stdSimplex.sum_eq_one x]; ring⟩
  have hy₀s : Function.support (y₀ : Fin 4 → ℝ) = Function.support (x : Fin 4 → ℝ) := by
    ext j
    show x j + ((if j = a then r / 2 else 0) + if j = b then -(r / 2) else 0) ≠ 0 ↔ x j ≠ 0
    rcases eq_or_ne j a with rfl | hja
    · simp only [if_pos, if_neg hab, add_zero]
      exact iff_of_true (by linarith) ha
    · rcases eq_or_ne j b with rfl | hjb
      · simp only [if_pos, if_neg hja, zero_add]
        exact iff_of_true (by linarith) hb
      · simp [hja, hjb]
  have hy₀ne : y₀ ≠ x := fun e => by
    have h := congrArg (fun w : stdSimplex ℝ (Fin 4) => w a) e
    change x a + ((if a = a then r / 2 else 0) + if a = b then -(r / 2) else 0) = x a at h
    rw [if_pos rfl, if_neg hab] at h
    linarith
  have hy₀d : dist y₀ x ≤ r := by
    rw [Subtype.dist_eq, dist_pi_le_iff hr0.le]
    intro j
    show dist (x j + ((if j = a then r / 2 else 0) + if j = b then -(r / 2) else 0)) (x j) ≤ r
    rw [Real.dist_eq, add_sub_cancel_left, abs_le]
    constructor <;> split_ifs <;> linarith
  obtain ⟨yt, hyt⟩ := honly _ hxCl y₀ hy₀d hy₀ne
  -- normalised lifts of the balls
  have hnorm : ∀ c : Cl, ∃ (φ : Fin 4 → Fin 4) (g : SL(2, ℂ)) (hg : moebius g ∈ S.Γ),
      K.IsTransfer t c.1.1 φ (Function.support (x : Fin 4 → ℝ)) ∧
      c.1.2 = stdSimplex.map φ x ∧
      CuspidalHalfSpace.translate g hg (lift c.1.1 (stdSimplex.map φ y₀)) =
        CuspidalHalfSpace.ofPoint yt := fun c => by
    obtain ⟨φ, hφ, hc⟩ := toSpace_eq_toSpace_iff_exists_isTransfer.1 c.2
    obtain ⟨g, hg, e⟩ := (CuspCompactification.mk_eq_mk_iff hS).1
      (show CuspCompactification.mk (lift c.1.1 (stdSimplex.map φ y₀)) =
        CuspCompactification.mk (CuspidalHalfSpace.ofPoint yt) by
          rw [hyt, hlift, hlift, hφ.toSpace_map y₀ hy₀s.le])
    exact ⟨φ, g, hg, hφ, hc, e⟩
  choose φ g hg hφ hφx hφy using hnorm
  let M : Cl → C(stdSimplex ℝ (Fin 4), CuspidalHalfSpace S.Γ) := fun c =>
    (CuspidalHalfSpace.translate (g c) (hg c)).comp (lift c.1.1)
  have hmkM : ∀ c z, CuspCompactification.mk (M c z) = f (K.toSpace c.1.1 z) := fun c z =>
    (CuspidalHalfSpace.mk_translate (g c) (hg c) _).trans (hlift _ _)
  -- agreement across one gluing step
  have hstep : ∀ (c : Cl) (z : stdSimplex ℝ (Fin 4)) (d : Fin K.numTet × stdSimplex ℝ (Fin 4)),
      dist z c.1.2 ≤ r → K.GlueStep (c.1.1, z) d →
      ∃ c' : Cl, c'.1.1 = d.1 ∧ dist d.2 c'.1.2 ≤ dist z c.1.2 ∧ M c z = M c' d.2 := by
    intro c z d hz hd
    obtain ⟨i, ψ, hci, hzi, hψ, hd2, hmem, hdist⟩ :=
      exists_transfer_near c.2 (hsupp _ c.2) hz hd
    let c' : Cl := ⟨_, hmem⟩
    refine ⟨c', rfl, hdist, ?_⟩
    let Y := {w : stdSimplex ℝ (Fin 4) // w i = 0 ∧ dist w c.1.2 ≤ r}
    have hws : ∀ w : stdSimplex ℝ (Fin 4), w i = 0 →
        Function.support (w : Fin 4 → ℝ) ⊆ {j | j ≠ i} := fun w hw j hj (e : j = i) =>
      hj (e ▸ hw)
    have hpos : ∀ j, x j ≠ 0 → 2 * r < c.1.2 (φ c j) ∧ φ c j ≠ i := fun j hj => by
      have e : c.1.2 (φ c j) = x j := by
        rw [hφx c]; exact stdSimplex.map_apply_of_injOn (hφ c).strictMonoOn.injOn subset_rfl hj
      exact ⟨(hr _ c.2).1 _ (e ▸ hj), fun h => hj (by rw [← e, h, hci])⟩
    obtain ⟨hpre, hdense⟩ := isPreconnected_and_dense_punctured c.1.2 i (φ c a) (φ c b)
      (fun e => hab ((hφ c).strictMonoOn.injOn ha hb e)) hci hr0 (hpos a ha).1 (hpos b hb).1
    obtain ⟨k, hk, hkeq⟩ := S.exists_translate_eq_of_mk_eq hS (Y := Y)
      ((M c).comp ⟨Subtype.val, continuous_subtype_val⟩)
      ((M c').comp ⟨fun w => stdSimplex.map ψ w.1,
        (stdSimplex.continuous_map ψ).comp continuous_subtype_val⟩)
      hpre hdense (fun w hw => by
        obtain ⟨y, hy⟩ := honly _ c.2 w.1 w.2.2 hw
        refine ⟨moebius (g c) y, ?_⟩
        show _ = CuspidalHalfSpace.translate (g c) (hg c) (lift c.1.1 w.1)
        rw [← hy]; rfl)
      (fun w => by
        show CuspCompactification.mk (M c w.1) = CuspCompactification.mk (M c' (stdSimplex.map ψ w.1))
        rw [hmkM, hmkM, hψ.toSpace_map w.1 (hws w.1 w.2.1)])
    have hys : Function.support (stdSimplex.map (φ c) y₀ : Fin 4 → ℝ) ⊆ {j | j ≠ i} := by
      rw [stdSimplex.support_map, hy₀s]
      rintro _ ⟨j, hj, rfl⟩
      exact (hpos j hj).2
    let yc : Y := ⟨stdSimplex.map (φ c) y₀, by_contra fun h => hys h rfl, by
      rw [hφx c]
      exact (stdSimplex.dist_map_le (hφ c).strictMonoOn.injOn hy₀s.le subset_rfl).trans hy₀d⟩
    have hψφ : stdSimplex.map ψ yc.1 = stdSimplex.map (φ c') y₀ := by
      show stdSimplex.map ψ (stdSimplex.map (φ c) y₀) = _
      rw [stdSimplex.map_comp_apply]
      refine stdSimplex.map_congr ?_
      rw [hy₀s]
      refine ((hφ c).comp ⟨hψ.strictMonoOn.mono ?_, fun w hw => hψ.toSpace_map w (hw.trans ?_)⟩).eqOn
        (hφ c') ?_
      iterate 2
        rintro _ ⟨j, hj, rfl⟩
        exact (hpos j hj).2
      rw [← stdSimplex.map_comp_apply, ← hφx c, ← hφx c']
    have hk1 : ∀ u, CuspidalHalfSpace.translate k hk u = u := by
      refine S.translate_eq_self_of_fixed hk (x := yt) ?_
      have h : CuspidalHalfSpace.translate k hk (M c yc.1) = M c' (stdSimplex.map ψ yc.1) :=
        hkeq yc
      rwa [hψφ, show M c yc.1 = _ from hφy c, show M c' (stdSimplex.map (φ c') y₀) = _ from hφy c']
        at h
    have h := hkeq ⟨z, hzi, hz⟩
    rw [hd2]
    exact (hk1 _).symm.trans h
  -- agreement on identified points
  have hchain : ∀ (c : Cl) (z : stdSimplex ℝ (Fin 4)), dist z c.1.2 ≤ r →
      ∀ d, Relation.ReflTransGen K.GlueStep (c.1.1, z) d →
      ∃ c' : Cl, c'.1.1 = d.1 ∧ dist d.2 c'.1.2 ≤ dist z c.1.2 ∧ M c z = M c' d.2 := by
    intro c z hz d hd
    induction hd with
    | refl => exact ⟨c, rfl, le_rfl, rfl⟩
    | @tail d e _ hde ih =>
      obtain ⟨c', hc1, hc2, hc3⟩ := ih
      obtain ⟨c'', h1, h2, h3⟩ := hstep c' d.2 e (hc2.trans hz) (hc1.symm ▸ hde)
      exact ⟨c'', h1, h2.trans hc2, hc3.trans h3⟩
  have hball : IsCompact (univ : Set (stdSimplex ℝ (Fin 4))) :=
    isCompact_univ_iff.2 (isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin 4)))
  have : Finite Cl := (finite_fiber t x).to_subtype
  refine S.false_of_compact_section hS (p := p)
    (C := ⋃ c : Cl, M c '' {z | dist z c.1.2 ≤ r})
    (O := CuspCompactification.mk ⁻¹' (f '' (Quot.mk K.GlueStep ''
      {d | ∃ c : Cl, c.1.1 = d.1 ∧ dist d.2 c.1.2 < r})))
    (isCompact_iUnion fun c => (hball.of_isClosed_subset
      (isClosed_le (continuous_id.dist continuous_const) continuous_const) (subset_univ _)).image
        (M c).continuous) ?_ ?_ ?_ ?_
  · rintro _ hu _ hu' e
    obtain ⟨c, z, hz, rfl⟩ := mem_iUnion.1 hu
    obtain ⟨c', z', hz', rfl⟩ := mem_iUnion.1 hu'
    rw [hmkM, hmkM] at e
    obtain ⟨c'', h1, h2, h3⟩ :=
      hchain c z hz _ (toSpace_eq_toSpace_iff.1 (f.injective e))
    have hc : c'' = c' :=
      Subtype.ext (hsep _ c'.2 _ c''.2 z' h1 hz' (h2.trans hz))
    rw [h3, hc]
  · refine (f.isOpenMap _ ?_).preimage continuous_quot_mk
    refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
    have e : Quot.mk K.GlueStep ⁻¹' (Quot.mk K.GlueStep ''
        {d | ∃ c : Cl, c.1.1 = d.1 ∧ dist d.2 c.1.2 < r}) =
        {d | ∃ c : Cl, c.1.1 = d.1 ∧ dist d.2 c.1.2 < r} := by
      refine Subset.antisymm (fun d ⟨d', ⟨c, hc1, hc2⟩, hd⟩ => ?_) (subset_preimage_image _ _)
      obtain ⟨t', z'⟩ := d'
      obtain rfl : c.1.1 = t' := hc1
      obtain ⟨c'', h1, h2, -⟩ := hchain c z' hc2.le d (toSpace_eq_toSpace_iff.1 hd)
      exact ⟨c'', h1, h2.trans_lt hc2⟩
    refine (congrArg IsOpen e).mpr ?_
    rw [show {d : Fin K.numTet × stdSimplex ℝ (Fin 4) |
      ∃ c : Cl, c.1.1 = d.1 ∧ dist d.2 c.1.2 < r} =
      ⋃ c : Cl, {c.1.1} ×ˢ Metric.ball c.1.2 r by
        ext ⟨t', z'⟩; simp [Metric.mem_ball, eq_comm]]
    exact isOpen_iUnion fun c => (isOpen_discrete _).prod Metric.isOpen_ball
  · rintro u ⟨_, ⟨d, ⟨c, hc1, hc2⟩, rfl⟩, e⟩
    refine ⟨M c d.2, mem_iUnion.2 ⟨c, d.2, hc2.le, rfl⟩, ?_⟩
    rw [hmkM, hc1, ← e]
    rfl
  · refine ⟨_, ⟨(t, x), ⟨⟨(t, x), hxCl⟩, rfl, by simpa using hr0⟩, rfl⟩, ?_⟩
    exact (hlift t x).symm.trans (congrArg _ hp)

end Hyperbolic.CompleteStructure

end
