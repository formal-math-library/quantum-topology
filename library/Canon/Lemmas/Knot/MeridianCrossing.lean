/-
A meridian of a boundary curve of an oriented surface that crosses the surface once.
-/
import Canon.Lemmas.Knot.MeridianCircle
import Canon.Lemmas.Knot.SeifertEdgeAnnulus

/-!
# A meridian that crosses an oriented surface once

Let `F` be an oriented surface in `ℝ³` with positive unit normal field `ν` and oriented boundary
the link `L`.  The curve that runs round a component of `L` in a small half circle outside `F`,
from the side of `-ν` to the side of `ν`, and returns through `F` against `ν` has linking number
`-1` with the component.

## Main results

* `Knot.IsSeifertMatrix.IsOrientedSurface.exists_crossing_meridian`: this curve.
-/

open Set Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Knot

/-- In space, a vector orthogonal to two orthogonal nonzero vectors and to their cross product
is zero. -/
theorem eq_zero_of_inner_cross_eq_zero {x y z : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (hy : y ≠ 0) (hxy : ⟪x, y⟫ = 0) (hzx : ⟪z, x⟫ = 0) (hzy : ⟪z, y⟫ = 0)
    (hzc : ⟪z, cross x y⟫ = 0) : z = 0 := by
  have h := inner_cross_sq x y z
  rw [hzc, hxy, hzx, real_inner_comm z y, hzy] at h
  have hx' : ⟪x, x⟫ ≠ 0 := inner_self_ne_zero.2 hx
  have hy' : ⟪y, y⟫ ≠ 0 := inner_self_ne_zero.2 hy
  exact inner_self_eq_zero.1
    ((mul_eq_zero.1 (by linarith : ⟪x, x⟫ * ⟪y, y⟫ * ⟪z, z⟫ = 0)).resolve_left
      (mul_ne_zero hx' hy'))

/-- Near a point of a closed curve, short multiples of vectors close to a compact family of
vectors whose components in the normal plane of the velocity do not vanish miss the curve. -/
theorem exists_pos_forall_near_notMem_range {K : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ}
    (hK : ContDiff ℝ 1 K) (hp : Function.Periodic K (2 * Real.pi))
    (hinj : ∀ s t, K s = K t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) (hT : deriv K t₀ ≠ 0)
    {a e : EuclideanSpace ℝ (Fin 3)} (ha : ‖a‖ = 1) (he : ‖e‖ = 1)
    (haT : ⟪a, deriv K t₀⟫ = 0) (heT : ⟪e, deriv K t₀⟫ = 0)
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [Nonempty Z]
    {G : Z → EuclideanSpace ℝ (Fin 3)} (hG : Continuous G)
    (hG0 : ∀ u, 0 < |⟪a, G u⟫| + |⟪e, G u⟫|) :
    ∃ ε₀ > 0, ∃ ρ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ u v, ‖v - G u‖ ≤ ρ →
      K t₀ + ε • v ∉ range K := by
  let P : EuclideanSpace ℝ (Fin 3) → ℝ := fun v => |⟪a, v⟫| + |⟪e, v⟫|
  have hPc : Continuous P := by fun_prop
  obtain ⟨u₀, -, hu₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty (hPc.comp hG).continuousOn
  obtain ⟨M, hM⟩ := (isCompact_range hG).isBounded.exists_norm_le
  set m := P (G u₀)
  have hm : 0 < m := hG0 u₀
  let C := {v : EuclideanSpace ℝ (Fin 3) | m / 2 ≤ P v} ∩ Metric.closedBall 0 (M + 1)
  have hC : IsCompact C :=
    (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const hPc)
  have hC0 : (0 : EuclideanSpace ℝ (Fin 3)) ∉ C := fun h0 => by
    have h1 : m / 2 ≤ |⟪a, (0 : EuclideanSpace ℝ (Fin 3))⟫| + |⟪e, 0⟫| := h0.1
    simp at h1
    linarith
  obtain ⟨ε₀, hε₀, hcurve⟩ := exists_pos_forall_add_smul_eq hK hp hinj hT hC
    (fun v hv r hr => by
      have h1 : m / 2 ≤ |⟪a, v⟫| + |⟪e, v⟫| := hv.1
      simp [hr, inner_smul_right, haT, heT] at h1
      linarith)
    fun _ _ _ => Or.inr hC0
  refine ⟨ε₀, hε₀, min 1 (m / 8), lt_min one_pos (by linarith), ?_⟩
  rintro ε hε hεlt u v hv ⟨t, ht⟩
  have hb : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ = 1 → |⟪x, G u⟫| ≤ |⟪x, v⟫| + m / 8 := by
    intro x hx
    have h2 : |⟪x, v - G u⟫| ≤ m / 8 := (abs_real_inner_le_norm _ _).trans
      (by rw [hx, one_mul]; exact hv.trans (min_le_right _ _))
    have h3 := abs_sub_abs_le_abs_sub ⟪x, G u⟫ ⟪x, v⟫
    rw [inner_sub_right, abs_sub_comm] at h2
    linarith
  have hvC : v ∈ C := by
    refine ⟨?_, ?_⟩
    · show m / 2 ≤ |⟪a, v⟫| + |⟪e, v⟫|
      have h1 : m ≤ |⟪a, G u⟫| + |⟪e, G u⟫| := hu₀ (mem_univ u)
      linarith [hb a ha, hb e he]
    · rw [mem_closedBall_zero_iff]
      have h1 := norm_le_norm_add_norm_sub' v (G u)
      linarith [hM _ ⟨u, rfl⟩, hv.trans (min_le_left (1 : ℝ) (m / 8))]
  exact hC0 ((hcurve ε hε hεlt t v hvC ht).1 ▸ hvC)

/-- A small circle round a closed curve, run against a positive frame, has linking number `-1`
with the curve. -/
theorem exists_pos_linkingWith_circle_neg {K : ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ}
    (hK : ContDiff ℝ 2 K) (hp : Function.Periodic K (2 * Real.pi))
    (hinj : ∀ s t, K s = K t → ∃ k : ℤ, s - t = k * (2 * Real.pi))
    {a e : EuclideanSpace ℝ (Fin 3)} (ha : ⟪a, a⟫ = 1) (he : ⟪e, e⟫ = 1) (hae : ⟪a, e⟫ = 0)
    (haT : ⟪a, deriv K t₀⟫ = 0) (heT : ⟪e, deriv K t₀⟫ = 0)
    (hpos : 0 < tripleProduct (deriv K t₀) a e) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ (ℓ : C(Circle, EuclideanSpace ℝ (Fin 3)))
      (hℓ : ∀ z, ℓ z ∉ range K),
      (∀ z : Circle, ℓ z = K t₀ + ε • ((z : ℂ).re • a - (z : ℂ).im • e)) →
      linkingWith (hK.of_le (by norm_num)) hp ℓ hℓ = -1 := by
  obtain ⟨ε₀, hε₀, hlink⟩ := exists_pos_linkingIntegral_circle hK hp hinj ha he hae haT heT hpos
  refine ⟨ε₀, hε₀, fun ε hε hεlt ℓ hℓ hℓc => ?_⟩
  have hcirc : ContDiff ℝ 1
      fun θ : ℝ => K t₀ + ε • (Real.cos (-θ) • a + Real.sin (-θ) • e) := by fun_prop
  have h2 := linkingWith_mul_eq (hK.of_le (by norm_num)) hp hcirc ℓ hℓ fun θ => by
    simp [hℓc, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sub_eq_add_neg]
  rw [linkingIntegral_comp_neg_right K
    (c₂ := fun θ : ℝ => K t₀ + ε • (Real.cos θ • a + Real.sin θ • e)) (fun θ => by simp),
    hlink ε hε hεlt] at h2
  have h3 : (linkingWith (hK.of_le (by norm_num)) hp ℓ hℓ : ℝ) = -1 :=
    mul_right_cancel₀ (by positivity : (4 * Real.pi) ≠ 0) (h2.trans (by ring))
  exact_mod_cast h3

variable {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
  {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

namespace IsSeifertMatrix.IsOrientedSurface

/-- A point of an oriented surface moved by a short nonzero multiple of the normal is no longer in
the surface. -/
theorem exists_pos_forall_add_normal_notMem (h : IsSeifertMatrix.IsOrientedSurface L F ν) :
    ∃ δ > 0, ∀ x ∈ F, ∀ r : ℝ, r ≠ 0 → |r| < δ → x + r • ν x ∉ F := by
  have hF : IsCompact F := by
    obtain ⟨g, hg⟩ := h.1
    exact isCompact_iff_compactSpace.2 hg.compactSpace
  have hν : Continuous ν := h.2.2.2.1.continuous
  have ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Ici 0) 0 → ⟪ν (γ 0), w⟫ = 0 :=
    fun γ w hγ hw => (h.2.2.2.2.2 γ w hγ hw).1
  obtain ⟨δ₁, hδ₁, hup⟩ := exists_pos_forall_add_notMem_of_cone hF h.2.1 h.2.2.1
    hν.continuousOn ho (κ := 1 / 2) (by norm_num)
  obtain ⟨δ₂, hδ₂, hdown⟩ := exists_pos_forall_add_notMem_of_cone hF h.2.1 h.2.2.1
    (ν := fun x => -ν x) hν.neg.continuousOn
    (fun γ w hγ hw => by rw [inner_neg_left, ho γ w hγ hw, neg_zero]) (κ := 1 / 2) (by norm_num)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx r hr hrlt => ?_⟩
  have hn : ‖ν x‖ = 1 := h.2.2.2.2.1 x hx
  have hlen : ‖r • ν x‖ = |r| := by rw [norm_smul, hn, mul_one, Real.norm_eq_abs]
  have hu : r • ν x ≠ 0 := by rw [← norm_pos_iff, hlen]; exact abs_pos.2 hr
  have hself : ⟪ν x, ν x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  rcases lt_or_gt_of_ne hr with h0 | h0
  · refine hdown x hx _ hu (by rw [hlen]; exact hrlt.trans_le (min_le_right _ _)) ?_
    rw [hlen, inner_neg_left, inner_smul_right, hself, abs_of_neg h0]
    linarith
  · refine hup x hx _ hu (by rw [hlen]; exact hrlt.trans_le (min_le_left _ _)) ?_
    rw [hlen, inner_smul_right, hself, abs_of_pos h0]
    linarith

/-- At the point `L i t` a curve `q` starts into the surface, away from the link: its velocity is
orthogonal to the normal and pairs negatively with the conormal. -/
theorem exists_curve_into (h : IsSeifertMatrix.IsOrientedSurface L F ν) (i : Fin n) (t : ℝ) :
    ∃ (q : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)) (x₁ : ℝ), 0 < x₁ ∧
      ContinuousOn q (Icc 0 x₁) ∧ q 0 = L i t ∧ HasDerivAt q w 0 ∧
      (∀ x ∈ Icc 0 x₁, q x ∈ F) ∧ (∀ x ∈ Ioc 0 x₁, q x ∉ L.carrier) ∧
      ⟪ν (L i t), w⟫ = 0 ∧ ⟪edgeConormal ν (L i) t, w⟫ < 0 := by
  set p := L i t with hp
  set T := deriv (L i) t with hT
  have hpC : ∀ s, L i s ∈ L.carrier := fun s => mem_iUnion.2 ⟨i, s, rfl⟩
  obtain ⟨φ, hφ, hps, himgF, himgC⟩ := h.2.2.1 p (hpC t)
  have hpF : φ p 0 = 0 ∧ φ p 1 = 0 := chart_mem_of_mem himgC hps (hpC t)
  set y := φ p with hy
  set v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) (1 : ℝ) with hv
  set w := fderiv ℝ φ.symm y v with hw
  set q : ℝ → EuclideanSpace ℝ (Fin 3) := fun x => φ.symm (y + x • v) with hq
  have hcy : Continuous fun x : ℝ => y + x • v := by fun_prop
  obtain ⟨x₁, hx₁, hx₁t⟩ : ∃ x₁ > (0 : ℝ), ∀ x : ℝ, |x| ≤ x₁ → y + x • v ∈ φ.target := by
    have : ∀ᶠ x in 𝓝 (0 : ℝ), y + x • v ∈ φ.target :=
      hcy.continuousAt.eventually (by simpa using φ.open_target.mem_nhds (φ.map_source hps))
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 this
    exact ⟨r / 2, by positivity, fun x hx => hr' (by rw [Real.dist_eq, sub_zero]; linarith)⟩
  have htgt : ∀ x ∈ Icc 0 x₁, y + x • v ∈ φ.target := fun x hx =>
    hx₁t x (by rw [abs_of_nonneg hx.1]; exact hx.2)
  have hcoord : ∀ x : ℝ, (y + x • v) 0 = 0 ∧ (y + x • v) 1 = x := fun x => by
    constructor <;> simp [hv, hpF.1, hpF.2]
  have hq0 : q 0 = p := by simp [hq, hy, φ.left_inv hps]
  have hqd : HasDerivAt q w 0 := by
    have h1 : HasDerivAt (fun x : ℝ => y + x • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    have h2 := (differentiableAt_chart_symm hφ (φ.map_source hps)).hasFDerivAt
    rw [← hy] at h2
    exact h2.comp_hasDerivAt_of_eq 0 h1 (by simp)
  have hqF : ∀ x ∈ Icc 0 x₁, q x ∈ F := by
    intro x hx
    have hmem : y + x • v ∈ φ.target ∩
        {z : EuclideanSpace ℝ (Fin 3) | z 0 = 0 ∧ 0 ≤ z 1} :=
      ⟨htgt x hx, (hcoord x).1, by rw [(hcoord x).2]; exact hx.1⟩
    rw [← himgF] at hmem
    obtain ⟨z, ⟨hzs, hzF⟩, hz⟩ := hmem
    show φ.symm (y + x • v) ∈ F
    rwa [← hz, φ.left_inv hzs]
  have hqC : ∀ x ∈ Ioc 0 x₁, q x ∉ L.carrier := by
    intro x hx hmem
    have hxt := htgt x ⟨hx.1.le, hx.2⟩
    have := (chart_mem_of_mem himgC (φ.map_target hxt) hmem).2
    rw [φ.right_inv hxt, (hcoord x).2] at this
    exact hx.1.ne' this
  -- velocities of curves of the surface
  obtain ⟨c, δ, hδ, hcF, hc0, hcd⟩ := exists_curve_of_chart hφ himgF hps (v := v)
    fun s hs => ⟨by simp [hv, hpF.1, ← hy], by simp [hv, hpF.2, ← hy, hs]⟩
  have hνw : ⟪ν p, w⟫ = 0 := by
    have := (h.2.2.2.2.2 c _ hcF hcd).1
    rw [hc0, inner_smul_right] at this
    exact (mul_eq_zero.1 this).resolve_left hδ.ne'
  have hew : ⟪edgeConormal ν (L i) t, w⟫ ≤ 0 := by
    have := h.inner_edgeConormal_nonpos i t hcF hc0 hcd
    rw [inner_smul_right] at this
    by_contra hlt
    nlinarith [mul_pos hδ (not_le.1 hlt)]
  -- the velocity `w` is no multiple of the velocity of the link
  have hwT : ∀ r : ℝ, w ≠ r • T := by
    intro r hr
    have h1 : v = r • fderiv ℝ φ p T := by
      rw [← map_smul, ← hr, hw, hy, fderiv_chart_comp_symm hφ hps]
    have h2 : fderiv ℝ φ p T 1 = 0 := by
      have hd : HasDerivAt (L i) T t :=
        ((L.contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt
      have hd' : HasDerivAt (fun s => φ (L i s) 1) (fderiv ℝ φ p T 1) t :=
        (EuclideanSpace.proj (1 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
          ((differentiableAt_chart hφ hps).hasFDerivAt.comp_hasDerivAt t hd)
      have hev : (fun s => φ (L i s) 1) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [(L.contDiff i).continuous.continuousAt.eventually
          (φ.open_source.mem_nhds hps)] with s hs
        exact (chart_mem_of_mem himgC hs (hpC s)).2
      exact hd'.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)
    have h3 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) h1
    simp [hv, h2] at h3
  refine ⟨q, w, x₁, hx₁, ?_, hq0, hqd, hqF, hqC, hνw, lt_of_le_of_ne hew ?_⟩
  · exact φ.continuousOn_symm.comp hcy.continuousOn htgt
  intro h0
  have hTT : ⟪T, T⟫ ≠ 0 := inner_self_ne_zero.2 (L.deriv_ne_zero i t)
  set z := w - (⟪w, T⟫ / ⟪T, T⟫) • T with hz
  have hν1 : ν p ≠ 0 := fun h1 => by
    simpa [h1] using h.2.2.2.2.1 p (h.apply_mem i t)
  have hTν : ⟪T, ν p⟫ = 0 := by rw [real_inner_comm]; exact h.inner_deriv_eq_zero i t
  have hzc : ⟪w, cross T (ν p)⟫ = 0 := by
    rw [edgeConormal, inner_smul_left, RCLike.conj_to_real] at h0
    rw [real_inner_comm]
    exact (mul_eq_zero.1 h0).resolve_left
      (inv_ne_zero (norm_ne_zero_iff.2 (h.cross_deriv_ne_zero i t)))
  have hz0 : z = 0 := by
    refine eq_zero_of_inner_cross_eq_zero (L.deriv_ne_zero i t) hν1 hTν ?_ ?_ ?_
    · rw [hz, inner_sub_left, real_inner_smul_left, div_mul_cancel₀ _ hTT, sub_self]
    · rw [hz, inner_sub_left, real_inner_smul_left, hTν, mul_zero, sub_zero, real_inner_comm, hνw]
    · rw [hz, inner_sub_left, real_inner_smul_left, hzc, real_inner_comm (cross T (ν p)) T,
        inner_cross_left, mul_zero, sub_zero]
  exact hwT _ (sub_eq_zero.1 hz0)

/-- **A meridian that crosses the surface once.**  Let `F` be an oriented surface with positive
normal field `ν` and oriented boundary `L`.  There is a closed curve in the complement of `L`
that meets `F` only in one point `q`, near which it runs along the normal line at `q` against
`ν`, and whose linking number with the component `L i` is `-1`. -/
theorem exists_crossing_meridian (h : IsSeifertMatrix.IsOrientedSurface L F ν) (i : Fin n) :
    ∃ (q : EuclideanSpace ℝ (Fin 3)) (η : ℝ) (γ : C(Circle, EuclideanSpace ℝ (Fin 3)))
      (hγ : ∀ z, γ z ∉ range (L i)),
      q ∈ F \ L.carrier ∧ 0 < η ∧ (∀ z, γ z ∉ L.carrier) ∧
      (∀ z : Circle, 0 < (z : ℂ).im → |(z : ℂ).re| ≤ 1 / 2 →
        γ z = q + (2 * η * (z : ℂ).re) • ν q) ∧
      (∀ z : Circle, (z : ℂ).re ≠ 0 ∨ (z : ℂ).im ≤ 0 → γ z ∉ F) ∧
      linkingWith ((L.contDiff i).of_le (by simp)) (L.periodic i) γ hγ = -1 := by
  obtain ⟨qc, w, x₁, hx₁, hqcont, hq0, hqd, hqF, hqC, hνw, hew⟩ := h.exists_curve_into i 0
  have hpF := h.apply_mem i 0
  have hCF : L.carrier ⊆ F := fun x hx => by
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hx
    exact h.apply_mem j s
  have hrange : range (L i) ⊆ L.carrier := fun x ⟨s, hs⟩ => mem_iUnion.2 ⟨i, s, hs⟩
  set p := L i 0 with hp
  set a := ν p with ha
  set e := edgeConormal ν (L i) 0 with he
  set T := deriv (L i) 0 with hT
  have hcross : cross T a ≠ 0 := h.cross_deriv_ne_zero i 0
  have hnorm : ∀ x ∈ F, ‖ν x‖ = 1 := h.2.2.2.2.1
  have hna : ‖a‖ = 1 := hnorm p hpF
  have hne : ‖e‖ = 1 := norm_edgeConormal hcross
  have haa : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hna, one_pow]
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hne, one_pow]
  have hea : ⟪e, a⟫ = 0 := inner_edgeConormal_self ν (L i) 0
  have hae : ⟪a, e⟫ = 0 := by rw [real_inner_comm, hea]
  have haT : ⟪a, T⟫ = 0 := h.inner_deriv_eq_zero i 0
  have heT : ⟪e, T⟫ = 0 := by
    rw [he, edgeConormal, real_inner_smul_left, inner_cross_left, mul_zero]
  have hpos : 0 < tripleProduct T a e := by
    have h1 : ∀ z, tripleProduct T a z = ⟪cross T a, z⟫ := fun z => by
      rw [tripleProduct, Matrix.det_fin_three, inner_eq_three]
      simp [cross]
      ring
    rw [h1, he, edgeConormal, inner_smul_right]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 hcross)) (real_inner_self_pos.2 hcross)
  -- the functions of the circle
  let re : Circle → ℝ := fun z => (z : ℂ).re
  let im : Circle → ℝ := fun z => (z : ℂ).im
  have hre : Continuous re := Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous im := Complex.continuous_im.comp continuous_subtype_val
  have hsq : ∀ z, re z ^ 2 + im z ^ 2 = 1 := fun z => by
    have := Circle.normSq_coe z
    rw [Complex.normSq_apply] at this
    show (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1
    nlinarith
  let τ : Circle → ℝ := fun z => max 0 (min 1 (2 * im z))
  let X : Circle → ℝ := fun z => max (-1) (min 1 (2 * re z))
  have hτc : Continuous τ := continuous_const.max (continuous_const.min (him.const_mul 2))
  have hXc : Continuous X := continuous_const.max (continuous_const.min (hre.const_mul 2))
  have hτ01 : ∀ z, 0 ≤ τ z ∧ τ z ≤ 1 := fun z =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hX1 : ∀ z, |X z| ≤ 1 := fun z =>
    abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hτpos : ∀ z, 0 < im z → 0 < τ z := fun z hz =>
    lt_max_of_lt_right (lt_min one_pos (by linarith))
  have hX0 : ∀ z, re z ≠ 0 → X z ≠ 0 := fun z hz => by
    simp only [X]
    rcases lt_or_gt_of_ne hz with h0 | h0
    · exact (max_lt (by norm_num) (lt_of_le_of_lt (min_le_right _ _) (by linarith))).ne
    · exact (lt_max_of_lt_right (lt_min one_pos (by linarith))).ne'
  have hedge : ∀ z, im z = 0 → τ z = 0 ∧ X z = re z := by
    intro z hz
    refine ⟨by simp [τ, hz], ?_⟩
    have h1 := hsq z
    rw [hz] at h1
    have h1' : re z = 1 ∨ re z = -1 := sq_eq_one_iff.1 (by linarith)
    rcases h1' with h1' | h1' <;> simp [X, h1']
  let c : Circle → EuclideanSpace ℝ (Fin 3) := fun z => re z • a - im z • e
  have hcc : Continuous c := (hre.smul continuous_const).sub (him.smul continuous_const)
  let g : Circle → EuclideanSpace ℝ (Fin 3) := fun z =>
    if im z ≤ 0 then c z else τ z • w + X z • a
  have hgc : Continuous g := Continuous.if_le hcc
    ((hτc.smul continuous_const).add (hXc.smul continuous_const)) him continuous_const
    fun z hz => by simp [c, hz, (hedge z hz).1, (hedge z hz).2]
  let G : unitInterval × Circle → EuclideanSpace ℝ (Fin 3) := fun u =>
    (1 - (u.1 : ℝ)) • c u.2 + (u.1 : ℝ) • g u.2
  have hGc : Continuous G := by fun_prop
  have hGP : ∀ u, 0 < |⟪a, G u⟫| + |⟪e, G u⟫| := by
    rintro ⟨s, z⟩
    have hca : ⟪a, c z⟫ = re z := by
      simp [c, inner_sub_right, inner_smul_right, hae, hna]
    have hce : ⟪e, c z⟫ = -im z := by
      simp [c, inner_sub_right, inner_smul_right, hea, hne]
    rcases le_or_gt (im z) 0 with hz | hz
    · have hG : G (s, z) = c z := by
        simp only [G, g, if_pos hz, ← add_smul, sub_add_cancel, one_smul]
      rw [hG]
      simp only [hca, hce, abs_neg]
      rcases (eq_or_ne (re z) 0) with h1 | h1
      · have := hsq z
        rw [h1] at this
        have h2 : im z ≠ 0 := fun h2 => by simp [h2] at this
        positivity
      · positivity
    · have hge : ⟪e, g z⟫ = τ z * ⟪e, w⟫ := by
        simp [g, if_neg hz.not_ge, inner_add_right, inner_smul_right, hea]
      have hlt : ⟪e, G (s, z)⟫ < 0 := by
        simp only [G, inner_add_right, inner_smul_right, hce, hge]
        have h1 : τ z * ⟪e, w⟫ < 0 := mul_neg_of_pos_of_neg (hτpos z hz) hew
        rcases eq_or_lt_of_le s.2.1 with hs | hs
        · simp [← hs, hz]
        · nlinarith [s.2.2, mul_neg_of_pos_of_neg hs h1]
      exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.2 hlt.ne)
  obtain ⟨εC, hεC, ρ, hρ0, hmiss⟩ := exists_pos_forall_near_notMem_range (t₀ := 0)
    ((L.contDiff i).of_le (by simp)) (L.periodic i) (fun s t hst => (L.injective' i i s t hst).2)
    (L.deriv_ne_zero i 0) hna hne haT heT hGc hGP
  obtain ⟨εl, hεl, hlink⟩ := exists_pos_linkingWith_circle_neg (t₀ := 0)
    ((L.contDiff i).of_le ENat.LEInfty.out) (L.periodic i)
    (fun s t hst => (L.injective' i i s t hst).2)
    haa hee hae haT heT hpos
  obtain ⟨ε₁, hε₁, hhalf⟩ := h.exists_pos_forall_add_smul_notMem
  obtain ⟨δ, hδ, hnormal⟩ := h.exists_pos_forall_add_normal_notMem
  have hν : Continuous ν := h.2.2.2.1.continuous
  -- closeness of the curve `qc` and of the normal to their linear models
  obtain ⟨x₂, hx₂, hlin⟩ : ∃ x₂ > 0, ∀ x : ℝ, 0 ≤ x → x < x₂ →
      ‖qc x - p - x • w‖ ≤ ρ / 2 * x ∧ ‖ν (qc x) - a‖ ≤ ρ / 2 := by
    have h1 := hqd.isLittleO.def (half_pos hρ0)
    have h2 : ∀ᶠ x in 𝓝 (0 : ℝ), dist (ν (qc x)) a ≤ ρ / 2 :=
      ((hν.continuousAt.comp hqd.continuousAt).eventually
        (Metric.closedBall_mem_nhds _ (half_pos hρ0))).mono
        fun x hx => by simpa [ha, hq0] using hx
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 (h1.and h2)
    refine ⟨r, hr, fun x h0 hx => ?_⟩
    obtain ⟨h3, h4⟩ := hr' (show dist x 0 < r by simpa [abs_of_nonneg h0] using hx)
    rw [dist_eq_norm] at h4
    exact ⟨by simpa [hq0, abs_of_nonneg h0] using h3, h4⟩
  obtain ⟨ε, hε, hεb⟩ : ∃ ε > 0, ε < εC ∧ ε < εl ∧ ε < ε₁ ∧ ε < δ ∧ ε < x₁ ∧
      ε < x₂ := by
    have : 0 < min εC (min εl (min ε₁ (min δ (min x₁ x₂)))) := by positivity
    refine ⟨_, half_pos this, ?_⟩
    have h' := half_lt_self this
    simp only [lt_min_iff] at h'
    exact ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1, h'.2.2.2.2.2⟩
  obtain ⟨hεC', hεl', hε₁', hεδ, hεx₁, hεx₂⟩ := hεb
  have hετ : ∀ z, ε * τ z ∈ Icc 0 x₁ := fun z =>
    ⟨mul_nonneg hε.le (hτ01 z).1, le_trans (mul_le_of_le_one_right hε.le (hτ01 z).2) hεx₁.le⟩
  have hqc' : Continuous fun z => qc (ε * τ z) :=
    hqcont.comp_continuous (hτc.const_mul ε) hετ
  let Q : Circle → EuclideanSpace ℝ (Fin 3) := fun z =>
    qc (ε * τ z) + (ε * X z) • ν (qc (ε * τ z))
  have hQc : Continuous Q := hqc'.add ((hXc.const_mul ε).smul (hν.comp hqc'))
  let f : Circle → EuclideanSpace ℝ (Fin 3) := fun z =>
    if im z ≤ 0 then p + ε • c z else Q z
  have hfc : Continuous f := Continuous.if_le
    (continuous_const.add (hcc.const_smul ε)) hQc him continuous_const
    fun z hz => by simp [Q, c, hz, (hedge z hz).1, (hedge z hz).2, hq0, ha, smul_smul]
  -- the curve stays within the cone of directions
  have hclose : ∀ z, ‖f z - (p + ε • g z)‖ ≤ ρ * ε := by
    intro z
    rcases le_or_gt (im z) 0 with hz | hz
    · simp only [f, g, if_pos hz, sub_self, norm_zero]
      positivity
    obtain ⟨h1, h2⟩ := hlin (ε * τ z) (hετ z).1
      (lt_of_le_of_lt (mul_le_of_le_one_right hε.le (hτ01 z).2) hεx₂)
    simp only [f, g, if_neg hz.not_ge]
    have e1 : Q z - (p + ε • (τ z • w + X z • a)) =
        (qc (ε * τ z) - p - (ε * τ z) • w) + (ε * X z) • (ν (qc (ε * τ z)) - a) := by
      simp only [Q]
      module
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
    have h3 : ε * |X z| * ‖ν (qc (ε * τ z)) - a‖ ≤ ε * 1 * (ρ / 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hX1 z) hε.le) h2 (norm_nonneg _) (by positivity)
    have h4 : ρ / 2 * (ε * τ z) ≤ ρ / 2 * ε :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hε.le (hτ01 z).2) (by positivity)
    linarith
  let H : unitInterval × Circle → EuclideanSpace ℝ (Fin 3) := fun u =>
    (1 - (u.1 : ℝ)) • (p + ε • c u.2) + (u.1 : ℝ) • f u.2
  have hHc : Continuous H := by fun_prop
  have hH : ∀ u, H u ∉ range (L i) := by
    rintro ⟨s, z⟩ ⟨t, ht⟩
    set d := ε⁻¹ • (H (s, z) - p) with hd
    have hdε : H (s, z) = p + ε • d := by
      rw [hd, smul_smul, mul_inv_cancel₀ hε.ne', one_smul, add_sub_cancel]
    have hdist : ‖d - G (s, z)‖ ≤ ρ := by
      have e1 : d - G (s, z) = (ε⁻¹ * (s : ℝ)) • (f z - (p + ε • g z)) := by
        rw [← smul_right_inj hε.ne']
        simp only [hd, smul_sub, smul_smul, ← mul_assoc, mul_inv_cancel₀ hε.ne', one_smul, one_mul]
        simp only [H, G]
        module
      rw [e1, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hε,
        abs_of_nonneg s.2.1]
      calc ε⁻¹ * (s : ℝ) * ‖f z - (p + ε • g z)‖ ≤ ε⁻¹ * 1 * (ρ * ε) :=
            mul_le_mul (mul_le_mul_of_nonneg_left s.2.2 (by positivity)) (hclose z)
              (norm_nonneg _) (by positivity)
        _ = ρ := by field_simp
    exact hmiss ε hε hεC' (s, z) d hdist ⟨t, by rw [← hdε]; exact ht⟩
  -- the curve meets the surface in the crossing point only
  have hoff : ∀ z, re z ≠ 0 ∨ im z ≤ 0 → f z ∉ F := by
    intro z hz
    rcases le_or_gt (im z) 0 with hi | hi
    · obtain ⟨θ, rfl⟩ := exists_exp_eq z
      have h1 := hhalf ε hε hε₁' i 0 (-θ) (by
        have : im (Circle.exp θ) = Real.sin θ := by simp [im, Complex.exp_ofReal_mul_I_im]
        rw [this] at hi
        rw [Real.sin_neg]
        linarith)
      simpa [f, if_pos hi, c, re, im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        sub_eq_add_neg] using h1
    simp only [f, if_neg hi.not_ge, Q]
    refine hnormal _ (hqF _ (hετ z)) _ (mul_ne_zero hε.ne' (hX0 z (hz.resolve_right hi.not_ge))) ?_
    rw [abs_mul, abs_of_pos hε]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hε.le (hX1 z)) hεδ
  have hcross' : ∀ z, 0 < im z → |re z| ≤ 1 / 2 →
      f z = qc ε + (2 * ε * re z) • ν (qc ε) := by
    intro z hi hr
    have hi2 : 1 / 2 ≤ im z := by nlinarith [hsq z, sq_le_sq' (neg_le_of_abs_le hr) (abs_le.1 hr).2]
    have hτ1 : τ z = 1 := by
      simp only [τ]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    have hX2 : X z = 2 * re z := by
      simp only [X]
      rw [min_eq_right (by linarith [(abs_le.1 hr).2]),
        max_eq_right (by linarith [(abs_le.1 hr).1])]
    simp only [f, if_neg hi.not_ge, Q, hτ1, hX2, mul_one]
    congr 2
    ring
  have hqεC : qc ε ∉ L.carrier := hqC ε ⟨hε, hεx₁.le⟩
  have hfC : ∀ z, f z ∉ L.carrier := by
    intro z hz
    by_cases hcase : re z ≠ 0 ∨ im z ≤ 0
    · exact hoff z hcase (hCF hz)
    simp only [not_or, not_ne_iff, not_le] at hcase
    rw [hcross' z hcase.2 (by simp [hcase.1]), hcase.1, mul_zero, zero_smul, add_zero] at hz
    exact hqεC hz
  let γ : C(Circle, EuclideanSpace ℝ (Fin 3)) := ⟨f, hfc⟩
  have hγ : ∀ z, γ z ∉ range (L i) := fun z hz => hfC z (hrange hz)
  refine ⟨qc ε, ε, γ, hγ, ⟨hqF _ ⟨hε.le, hεx₁.le⟩, hqεC⟩, hε, hfC, hcross', hoff, ?_⟩
  -- the linking number, through the straight homotopy to the small circle
  let ℓ : C(Circle, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun z => p + ε • c z, continuous_const.add (hcc.const_smul ε)⟩
  have hℓ : ∀ z, ℓ z ∉ range (L i) := fun z => by simpa [H, ℓ] using hH (0, z)
  have h1 : linkingWith ((L.contDiff i).of_le (by simp)) (L.periodic i) γ hγ =
      linkingWith ((L.contDiff i).of_le (by simp)) (L.periodic i) ℓ hℓ :=
    (linkingWith_eq_of_homotopy _ _ hℓ hγ ⟨H, hHc⟩ hH (fun z => by simp [H, ℓ])
      fun z => by simp [H, γ]).symm
  rw [h1]
  exact hlink ε hε hεl' ℓ hℓ fun z => rfl

end IsSeifertMatrix.IsOrientedSurface

end Knot
