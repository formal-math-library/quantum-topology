/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Series.Ring
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Series.SolidTorus
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Solid tori bounded by four annuli

The boundary of a solid torus over a triangle of the plane is cut into four annuli, each of them
into four triangles.  If triangles on the boundary of an embedded solid torus meet in the same way,
it is filled by an embedding that carries the former triangles to the latter, provided that these
keep a meridian off some meridian.

## Main definitions

* `FurtherTheorems.GraphHQFT.wedge`: the triangle of the plane.
* `FurtherTheorems.GraphHQFT.wedgeFace`: the triangles on the boundary of the solid torus.

## Main results

* `FurtherTheorems.GraphHQFT.exists_filling`: the filling.
-/

open Set Metric Function SolidTorusExtension Topology
open scoped unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- The boundary of a set in the set. -/
def frontierIncl {K : Set ℂ} (hc : IsClosed K) : C(frontier K, K) :=
  ⟨inclusion hc.frontier_subset, continuous_inclusion _⟩

/-- A map of the boundary of a solid torus onto the boundary of an embedded one that moves a
meridian off some meridian extends. -/
theorem exists_filling_of_convex {K : Set ℂ} {W : Type*} [TopologicalSpace W] [T2Space W]
    (hK : Convex ℝ K) (hc : IsCompact K) (hn : (interior K).Nonempty)
    {ν : C(K × Circle, W)} (hν : Injective ν) {τ : C(frontier K × Circle, W)} (hτ : Injective τ)
    (hr : range τ = range fun z : frontier K × Circle => ν (frontierIncl hc.isClosed z.1, z.2))
    {b : Circle} (hb : ∀ p p', τ (p, 1) ≠ ν (frontierIncl hc.isClosed p', b)) :
    ∃ Θ : C(K × Circle, W), Injective Θ ∧ range Θ = range ν ∧
      ∀ p θ, Θ (frontierIncl hc.isClosed p, θ) = τ (p, θ) := by
  obtain ⟨h, -, h₁, h₂⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hK hn
    hc.isBounded
  rw [hc.isClosed.closure_eq] at h₁
  have := isCompact_iff_compactSpace.1 hc
  have : CompactSpace (frontier K) := isCompact_iff_compactSpace.1
    (hc.of_isClosed_subset isClosed_frontier hc.isClosed.frontier_subset)
  -- the boundary in the solid torus
  let N : C(frontier K × Circle, W) :=
    ⟨fun z => ν (frontierIncl hc.isClosed z.1, z.2), by fun_prop⟩
  have hN : Injective N := fun z z' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (hν e)
    exact Prod.ext (Subtype.ext (congrArg (fun p : K => (p : ℂ)) e₁)) e₂
  let G : frontier K × Circle ≃ₜ frontier K × Circle :=
    ((τ.continuous.isClosedEmbedding hτ).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr hr)).trans
        (N.continuous.isClosedEmbedding hN).isEmbedding.toHomeomorph.symm
  have hG : ∀ z, N (G z) = τ z := fun z => by
    have := (N.continuous.isClosedEmbedding hN).isEmbedding.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr hr ((τ.continuous.isClosedEmbedding hτ).isEmbedding.toHomeomorph z))
    exact congrArg Subtype.val this
  -- the disc
  let k : K ≃ₜ closedBall (0 : ℂ) 1 := (h.image K).trans (Homeomorph.setCongr h₁)
  have hmem : ∀ u : Circle, h.symm u ∈ frontier K := fun u => by
    obtain ⟨p, hp, e⟩ : (u : ℂ) ∈ h '' frontier K :=
      h₂ ▸ mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)
    rwa [← e, h.symm_apply_apply]
  have hmem' : ∀ p ∈ frontier K, h p ∈ sphere (0 : ℂ) 1 := fun p hp => h₂ ▸ mem_image_of_mem h hp
  let c : Circle ≃ₜ frontier K :=
    { toFun u := ⟨h.symm u, hmem u⟩
      invFun p := ⟨h p, hmem' p p.2⟩
      left_inv u := Subtype.ext (h.apply_symm_apply _)
      right_inv p := Subtype.ext (h.symm_apply_apply _)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_solidTorus
    (((c.prodCongr (Homeomorph.refl Circle)).trans G).trans
      (c.symm.prodCongr (Homeomorph.refl Circle))) b fun u e => hb (c u) (G (c u, 1)).1 (by
        rw [← hG]
        exact congrArg (fun v => ν (frontierIncl hc.isClosed (G (c u, 1)).1, v)) e)
  let E : K × Circle ≃ₜ closedBall (0 : ℂ) 1 × Circle := k.prodCongr (Homeomorph.refl Circle)
  let H := (E.trans Φ).trans E.symm
  refine ⟨ν.comp ⟨H, H.continuous⟩, hν.comp H.injective, H.surjective.range_comp ν, fun p θ => ?_⟩
  have hkc : k (frontierIncl hc.isClosed p) = circleToDisc (c.symm p) := Subtype.ext rfl
  have hkc' : ∀ u, k.symm (circleToDisc u) = frontierIncl hc.isClosed (c u) := fun u =>
    k.symm_apply_eq.2 (Subtype.ext (h.apply_symm_apply _).symm)
  show ν (E.symm (Φ (k (frontierIncl hc.isClosed p), θ))) = _
  rw [hkc, hΦ, ← hG]
  show ν (k.symm (circleToDisc (c.symm (G (c (c.symm p), θ)).1)), (G (c (c.symm p), θ)).2) = _
  rw [hkc', c.apply_symm_apply, c.apply_symm_apply]
  rfl

/-- **A triangle of the plane**, with the side from `-1` to `1` below. -/
def wedge : Set ℂ :=
  {z | 0 ≤ z.im ∧ z.im ≤ 1 - |z.re|}

theorem isCompact_wedge : IsCompact wedge := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im (continuous_const.sub Complex.continuous_re.abs))
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    rw [abs_of_nonneg hz.1]
    linarith [hz.2]

theorem convex_wedge : Convex ℝ wedge := by
  intro z hz w hw a b ha hb hab
  have h := abs_add_le (a * z.re) (b * w.re)
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h
  constructor
  · simpa using add_nonneg (mul_nonneg ha hz.1) (mul_nonneg hb hw.1)
  · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.add_re, Complex.mul_re, sub_zero]
    nlinarith [mul_le_mul_of_nonneg_left hz.2 ha, mul_le_mul_of_nonneg_left hw.2 hb]

theorem interior_wedge : interior wedge = {z | 0 < z.im ∧ z.im < 1 - |z.re|} := by
  refine subset_antisymm (fun z hz => ?_) (interior_maximal (fun z hz => ⟨hz.1.le, hz.2.le⟩) ?_)
  · have hc : Continuous fun t : ℝ => z + t * Complex.I := by fun_prop
    obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds (x := 0)
      (by simpa using mem_interior_iff_mem_nhds.1 hz))
    have h₁ : z + (r / 2 : ℝ) * Complex.I ∈ wedge := h (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      linarith)
    have h₂ : z + (-(r / 2) : ℝ) * Complex.I ∈ wedge := h (by
      rw [mem_ball_zero_iff, norm_neg, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      linarith)
    have h₁ := h₁.2
    have h₂ := h₂.1
    simp at h₁ h₂
    exact ⟨by linarith, by linarith⟩
  · exact (isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im (continuous_const.sub Complex.continuous_re.abs))

theorem mem_frontier_wedge {z : ℂ} :
    z ∈ frontier wedge ↔ z ∈ wedge ∧ (z.im = 0 ∨ z.im = 1 - |z.re|) := by
  rw [isCompact_wedge.isClosed.frontier_eq, mem_sdiff, interior_wedge]
  refine and_congr_right fun h => ?_
  rw [mem_ofPred_eq, not_and_or, not_lt, not_lt]
  exact or_congr ⟨fun h' => le_antisymm h' h.1, le_of_eq⟩ ⟨fun h' => le_antisymm h.2 h', ge_of_eq⟩

/-- A point on a side of the triangle: `o` tells the lower side from the upper ones, `e` the left
half from the right. -/
def wedgeSide (o e : Bool) (u : ℝ) : ℂ :=
  ⟨cond e (1 - u) (u - 1), cond o u 0⟩

theorem abs_wedgeSide_re (o e : Bool) {u : ℝ} (hu : u ≤ 1) : |(wedgeSide o e u).re| = 1 - u := by
  cases e
  · exact (abs_sub_comm u 1).trans (abs_of_nonneg (sub_nonneg.2 hu))
  · exact abs_of_nonneg (sub_nonneg.2 hu)

theorem wedgeSide_mem (o e : Bool) {u : ℝ} (hu : u ∈ I) : wedgeSide o e u ∈ frontier wedge := by
  rw [mem_frontier_wedge]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · cases o
    exacts [le_rfl, hu.1]
  · rw [abs_wedgeSide_re o e hu.2, sub_sub_cancel]
    cases o
    exacts [hu.1, le_rfl]
  · rw [abs_wedgeSide_re o e hu.2, sub_sub_cancel]
    cases o
    exacts [.inl rfl, .inr rfl]

theorem wedgeSide_eq_iff {o o' e e' : Bool} {u u' : ℝ} (hu : u ∈ I) (hu' : u' ∈ I) :
    wedgeSide o e u = wedgeSide o' e' u' ↔ u = u' ∧ (e = e' ∨ u = 1) ∧ (o = o' ∨ u = 0) := by
  constructor
  · intro h
    have h₁ := congrArg (fun z : ℂ => |z.re|) h
    simp only [abs_wedgeSide_re _ _ hu.2, abs_wedgeSide_re _ _ hu'.2] at h₁
    obtain rfl : u = u' := by linarith
    refine ⟨rfl, ?_, ?_⟩
    · have h₂ := congrArg Complex.re h
      cases e <;> cases e' <;> simp [wedgeSide] at h₂ ⊢ <;> linarith
    · have h₂ := congrArg Complex.im h
      cases o <;> cases o' <;> simp [wedgeSide] at h₂ ⊢ <;> linarith
  · rintro ⟨rfl, he, ho⟩
    refine Complex.ext ?_ ?_
    · rcases he with rfl | rfl
      · rfl
      · cases e <;> cases e' <;> simp [wedgeSide]
    · rcases ho with rfl | rfl
      · rfl
      · cases o <;> cases o' <;> simp [wedgeSide]

theorem exists_wedgeSide_eq {z : ℂ} (hz : z ∈ frontier wedge) :
    ∃ o e, ∃ u ∈ I, wedgeSide o e u = z := by
  obtain ⟨⟨h₀, h₁⟩, h⟩ := mem_frontier_wedge.1 hz
  have hr : ∃ e : Bool, z.re = cond e |z.re| (-|z.re|) := by
    rcases abs_cases z.re with ⟨h, -⟩ | ⟨h, -⟩
    exacts [⟨true, h.symm⟩, ⟨false, by simp [h]⟩]
  obtain ⟨e, he⟩ := hr
  have hu : 1 - |z.re| ∈ I := ⟨h₀.trans h₁, sub_le_self _ (abs_nonneg _)⟩
  rcases h with h | h
  · refine ⟨false, e, 1 - |z.re|, hu, Complex.ext ?_ h.symm⟩
    refine Eq.trans ?_ he.symm
    cases e <;> simp [wedgeSide]
  · refine ⟨true, e, 1 - |z.re|, hu, Complex.ext ?_ h.symm⟩
    refine Eq.trans ?_ he.symm
    cases e <;> simp [wedgeSide]

theorem continuous_wedgeSide (o e : Bool) : Continuous (wedgeSide o e) := by
  have h : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g → Continuous fun u => (⟨f u, g u⟩ : ℂ) :=
    fun hf hg => Complex.equivRealProdCLM.symm.continuous.comp (hf.prodMk hg)
  refine h ?_ ?_
  · cases e
    exacts [continuous_id.sub continuous_const, continuous_const.sub continuous_id]
  · cases o
    exacts [continuous_const, continuous_id]

/-- **The triangles on the boundary of the solid torus.** -/
def wedgeFace (o e : Bool) (m : Fin 4) : C(stdSimplex ℝ (Fin 3), frontier wedge × Circle) where
  toFun q := (⟨wedgeSide o e (ring m q).2, wedgeSide_mem o e (ring m q).2.2⟩, (ring m q).1)
  continuous_toFun := (((continuous_wedgeSide o e).comp (continuous_subtype_val.comp
    (continuous_snd.comp (ring m).continuous))).subtype_mk _).prodMk
      (continuous_fst.comp (ring m).continuous)

theorem wedgeFace_eq_iff {o o' e e' : Bool} {m m' : Fin 4} {q q' : stdSimplex ℝ (Fin 3)} :
    wedgeFace o e m q = wedgeFace o' e' m' q' ↔ ring m q = ring m' q' ∧
      (e = e' ∨ ringHeight m q = 1) ∧ (o = o' ∨ ringHeight m q = 0) := by
  refine Prod.ext_iff.trans (Iff.trans (and_congr_left' (Subtype.ext_iff.trans
    (wedgeSide_eq_iff (ring m q).2.2 (ring m' q').2.2))) ?_)
  have h : ring m q = ring m' q' ↔ ((ring m q).2 : ℝ) = (ring m' q').2 ∧
      (ring m q).1 = (ring m' q').1 := by
    rw [and_comm, ← Subtype.ext_iff]
    exact Prod.ext_iff
  rw [h]
  exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

theorem exists_wedgeFace_eq (z : frontier wedge × Circle) : ∃ o e m q, wedgeFace o e m q = z := by
  obtain ⟨⟨p, hp⟩, θ⟩ := z
  obtain ⟨o, e, u, hu, rfl⟩ := exists_wedgeSide_eq hp
  obtain ⟨m, q, h⟩ := exists_ring_eq (θ, ⟨u, hu⟩)
  exact ⟨o, e, m, q, Prod.ext (Subtype.ext (congrArg (fun z : Circle × I => wedgeSide o e z.2) h))
    (congrArg Prod.fst h)⟩

/-- The boundary of the solid torus. -/
def wedgeBoundary : C(frontier wedge × Circle, wedge × Circle) :=
  (frontierIncl isCompact_wedge.isClosed).prodMap (ContinuousMap.id Circle)

/-- **A solid torus filled in another way**: triangles on the boundary of an embedded solid torus
meet as those of the standard solid torus and keep a meridian off some meridian. -/
theorem exists_filling {W : Type*} [TopologicalSpace W] [T2Space W] {ν : C(wedge × Circle, W)}
    (hν : Injective ν) {F : Bool → Bool → Fin 4 → C(stdSimplex ℝ (Fin 3), W)}
    (hF : ∀ o e m q o' e' m' q', F o e m q = F o' e' m' q' ↔ ring m q = ring m' q' ∧
      (e = e' ∨ ringHeight m q = 1) ∧ (o = o' ∨ ringHeight m q = 0))
    (hr : ∀ w, (∃ o e m q, F o e m q = w) ↔ ∃ z, ν (wedgeBoundary z) = w) {b : Circle}
    (hb : ∀ o e m q p, (ring m q).1 = 1 → F o e m q ≠ ν (wedgeBoundary (p, b))) :
    ∃ Θ : C(wedge × Circle, W), Injective Θ ∧ range Θ = range ν ∧
      ∀ o e m q, Θ (wedgeBoundary (wedgeFace o e m q)) = F o e m q := by
  obtain ⟨τ, hτ, h⟩ := exists_injective_of_faces (ι := Bool × Bool × Fin 4)
    (f := fun i => wedgeFace i.1 i.2.1 i.2.2) (g := fun i => F i.1 i.2.1 i.2.2) (fun z => by
      obtain ⟨o, e, m, q, hz⟩ := exists_wedgeFace_eq z
      exact ⟨(o, e, m), q, hz⟩) fun i j q r => wedgeFace_eq_iff.trans (hF ..).symm
  have h : ∀ o e m q, τ (wedgeFace o e m q) = F o e m q := fun o e m q => h (o, e, m) q
  have hτr : ∀ w, w ∈ range τ ↔ ∃ o e m q, F o e m q = w := fun w => by
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨o, e, m, q, rfl⟩ := exists_wedgeFace_eq z
      exact ⟨o, e, m, q, (h o e m q).symm⟩
    · rintro ⟨o, e, m, q, rfl⟩
      exact ⟨_, h o e m q⟩
  obtain ⟨Θ, h₁, h₂, h₃⟩ := exists_filling_of_convex convex_wedge isCompact_wedge (by
      rw [interior_wedge]
      exact ⟨⟨0, 1 / 2⟩, by norm_num⟩) hν hτ (Set.ext fun w => (hτr w).trans (hr w)) (b := b)
    fun p p' => by
      obtain ⟨o, e, m, q, hz⟩ := exists_wedgeFace_eq (p, 1)
      rw [← hz, h]
      exact hb o e m q p' (congrArg Prod.snd hz)
  exact ⟨Θ, h₁, h₂, fun o e m q => (h₃ _ _).trans (h o e m q)⟩

end FurtherTheorems.GraphHQFT

end
