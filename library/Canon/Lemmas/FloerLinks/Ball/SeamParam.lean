/-
Two surfaces meeting along a cone over a link in the unit sphere.
-/
import Canon.Lemmas.FloerLinks.Ball.SurfaceParam
import Canon.Lemmas.Knot.Cobordism.CylinderChart

/-!
# The seam of two surfaces

When two oriented surfaces are, in coordinates near the unit sphere, the two halves of the cone
over a link in the sphere, with the outward vector followed by the velocity positive on both, then
their union is parametrised near the link as one surface.

## Main results

* `FloerLinks.LinkedBall.cone`: the cone map of a curve.
* `FloerLinks.LinkedBall.exists_isOpen_image_cone`: its images are relatively open in the cone.
* `FloerLinks.LinkedBall.exists_param_seam`: the parametrisation of the union.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Function Filter Metric Manifold

noncomputable section

namespace FloerLinks.LinkedBall

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The plane `ℝ²`. -/
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The cone map of a curve: the radius, then the parameter of the curve. -/
def cone (γ : ℝ → E4) (q : E2) : E4 := q 0 • γ (q 1)

/-- The cone map of a smooth curve is smooth. -/
theorem contDiff_cone {γ : ℝ → E4} (hγ : ContDiff ℝ ∞ γ) : ContDiff ℝ ∞ (cone γ) :=
  (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).contDiff.smul
    (hγ.comp (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).contDiff)

/-- The differential of a cone map. -/
theorem fderiv_cone {γ : ℝ → E4} (hγ : ContDiff ℝ ∞ γ) (q v : E2) :
    fderiv ℝ (cone γ) q v = v 0 • γ (q 1) + q 0 • (v 1 • deriv γ (q 1)) := by
  let p₀ : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : E2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have h : HasFDerivAt (cone γ) _ q := p₀.hasFDerivAt.smul
    (((hγ.differentiable (by simp) (q 1)).hasDerivAt.hasFDerivAt).comp q p₁.hasFDerivAt)
  rw [h.fderiv]
  simp [p₀, p₁, add_comm]

/-- The cone map of a unit curve of nonzero velocity is an immersion off the vertex. -/
theorem injective_fderiv_cone {γ : ℝ → E4} (hγ : ContDiff ℝ ∞ γ) (h1 : ∀ t, ‖γ t‖ = 1)
    (hd : ∀ t, deriv γ t ≠ 0) {q : E2} (hq : q 0 ≠ 0) :
    Injective (fderiv ℝ (cone γ) q) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [fderiv_cone hγ] at hv
  have horth : ⟪γ (q 1), deriv γ (q 1)⟫ = 0 := by
    have hg := (hγ.differentiable (by simp) (q 1)).hasDerivAt
    have h2 : HasDerivAt (fun t => ‖γ t‖ ^ 2) (2 * ⟪γ (q 1), deriv γ (q 1)⟫) (q 1) := hg.norm_sq
    simp only [h1, one_pow] at h2
    linarith [h2.unique (hasDerivAt_const (q 1) 1)]
  have h0 : v 0 = 0 := by
    have h := congrArg (fun w => ⟪γ (q 1), w⟫) hv
    simpa [inner_add_right, inner_smul_right, horth, real_inner_self_eq_norm_sq, h1] using h
  refine PiLp.ext fun i => ?_
  fin_cases i
  · exact h0
  · simpa [h0, hq, hd (q 1)] using hv

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, E4) E4 n}

/-- The images of open sets under the cone map of a component are relatively open in the cone
over the link. -/
theorem exists_isOpen_image_cone (hL : ∀ i t, ‖L i t‖ = 1) (i : Fin n) (t₀ : ℝ) {D' : Set E2}
    (hD' : IsOpen D') (hsub : ∀ q ∈ D', 0 < q 0 ∧ |q 1 - t₀| < Real.pi) :
    ∃ U : Set E4, IsOpen U ∧
      cone (L i) '' D' = {x | x ≠ 0 ∧ ‖x‖⁻¹ • x ∈ L.carrier} ∩ U := by
  obtain ⟨U, hU, hUe⟩ := L.exists_isOpen_image_cylinderMap i t₀ le_rfl
    (V' := {r : ℝ × ℝ | !₂[r.2, r.1] ∈ D'}) (hD'.preimage (by fun_prop)) (fun r hr => by
      have h := abs_lt.1 (hsub _ hr).2
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h
      exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, mem_univ _⟩)
  have hc : ContinuousOn (fun x : E4 => ((‖x‖⁻¹ • x, ‖x‖) : E4 × ℝ)) {0}ᶜ :=
    ((continuous_norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.2 hx).smul
      continuousOn_id).prodMk continuous_norm.continuousOn
  refine ⟨_, hc.isOpen_inter_preimage isOpen_compl_singleton hU, ?_⟩
  have hmk : ∀ q : E2, !₂[q 0, q 1] = q := fun q => PiLp.ext fun j => by fin_cases j <;> rfl
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq0 := (hsub q hq).1
    have hn : ‖cone (L i) q‖ = q 0 := by
      rw [cone, norm_smul, hL, mul_one, Real.norm_of_nonneg hq0.le]
    have hd : ‖cone (L i) q‖⁻¹ • cone (L i) q = L i (q 1) := by
      rw [hn, cone, smul_smul, inv_mul_cancel₀ hq0.ne', one_smul]
    have hx : cone (L i) q ≠ 0 := norm_ne_zero_iff.1 (hn ▸ hq0.ne')
    have hm : (L i (q 1), q 0) ∈ {p : E4 × ℝ | p.1 ∈ L.carrier} ∩ U :=
      hUe.le ⟨(q 1, q 0), by show !₂[q 0, q 1] ∈ D'; rwa [hmk], rfl⟩
    exact ⟨⟨hx, hd ▸ hm.1⟩, hx, show (_, _) ∈ U by rw [hd, hn]; exact hm.2⟩
  · rintro ⟨⟨hx, hxL⟩, -, hxU⟩
    obtain ⟨r, hr, he⟩ := hUe.ge ⟨show (‖x‖⁻¹ • x, ‖x‖).1 ∈ L.carrier from hxL, hxU⟩
    refine ⟨!₂[r.2, r.1], hr, ?_⟩
    have h1 : L i r.1 = ‖x‖⁻¹ • x := congrArg Prod.fst he
    have h2 : r.2 = ‖x‖ := congrArg Prod.snd he
    rw [show cone (L i) !₂[r.2, r.1] = r.2 • L i r.1 from rfl, h2, h1, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]

variable {Sf : Type} [TopologicalSpace Sf] [CompactSpace Sf]
  [ChartedSpace (EuclideanHalfSpace 2) Sf] [IsManifold (𝓡∂ 2) ∞ Sf] {jf : Sf → E4}
  {Sg : Type} [TopologicalSpace Sg] [CompactSpace Sg]
  [ChartedSpace (EuclideanHalfSpace 2) Sg] [IsManifold (𝓡∂ 2) ∞ Sg] {jg : Sg → E4}

/-- **The seam.**  Two surfaces which in the coordinates `Γ` are the two halves of the cone over a
link in the sphere, both positively oriented by the outward vector followed by the velocity, are
one parametrised surface near a point of the link. -/
theorem exists_param_seam (hL : ∀ i t, ‖L i t‖ = 1) {Γ : OpenPartialHomeomorph E4 E4}
    (hΓ : ContDiffOn ℝ ∞ Γ Γ.source) (hΓd : ∀ x ∈ Γ.source, Injective (fderiv ℝ Γ x))
    (h0 : (0 : E4) ∉ Γ.source)
    (of : Manifold.Orientation (𝓡∂ 2) Sf) (hjf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4) ∞ jf)
    (hjfi : Injective jf) (hjfd : ∀ s, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) jf s))
    (og : Manifold.Orientation (𝓡∂ 2) Sg) (hjg : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4) ∞ jg)
    (hjgi : Injective jg) (hjgd : ∀ s, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) jg s))
    (hf : ∀ x ∈ Γ.source, Γ x ∈ range jf ↔ ‖x‖ ≤ 1 ∧ ‖x‖⁻¹ • x ∈ L.carrier)
    (hg : ∀ x ∈ Γ.source, Γ x ∈ range jg ↔ 1 ≤ ‖x‖ ∧ ‖x‖⁻¹ • x ∈ L.carrier)
    {C : Set E4} (hC : IsClosed C) (i : Fin n) (t₀ : ℝ) (hp : L i t₀ ∈ Γ.source)
    (hpC : Γ (L i t₀) ∉ C)
    (hfp : (Γ (L i t₀), fderiv ℝ Γ (L i t₀) (L i t₀),
      fderiv ℝ Γ (L i t₀) (deriv (L i) t₀)) ∈ positivePairs of jf)
    (hgp : (Γ (L i t₀), fderiv ℝ Γ (L i t₀) (L i t₀),
      fderiv ℝ Γ (L i t₀) (deriv (L i) t₀)) ∈ positivePairs og jg) :
    ∃ (D : Set E2) (e : E2 → E4) (q₀ : E2), q₀ ∈ D ∧ 0 ≤ q₀ 0 ∧ e q₀ = Γ (L i t₀) ∧
      IsSurfaceParam (range jf ∪ range jg) C (positivePairs of jf ∪ positivePairs og jg) D e := by
  have hγ : ContDiff ℝ ∞ (L i) := L.contDiff i
  set q₀ : E2 := !₂[(1 : ℝ), t₀] with hq₀
  have hq0 : q₀ 0 = 1 := rfl
  have hcq : cone (L i) q₀ = L i t₀ := one_smul ℝ _
  set e : E2 → E4 := Γ ∘ cone (L i) with he
  set B : Set E2 := {q | 0 < q 0 ∧ |q 1 - t₀| < Real.pi} with hB
  have hBo : IsOpen B :=
    (isOpen_lt continuous_const (f := fun _ : E2 => (0 : ℝ)) (g := fun q : E2 => q 0)
      (by fun_prop)).inter
      (isOpen_lt (f := fun q : E2 => |q 1 - t₀|) (by fun_prop) continuous_const)
  set D₀ : Set E2 := B ∩ cone (L i) ⁻¹' Γ.source with hD₀
  have hD₀o : IsOpen D₀ := hBo.inter (Γ.open_source.preimage (contDiff_cone hγ).continuous)
  have hes₀ : ContDiffOn ℝ ∞ e D₀ :=
    hΓ.comp (contDiff_cone hγ).contDiffOn fun q hq => hq.2
  set D : Set E2 := D₀ ∩ e ⁻¹' Cᶜ with hD
  have hDo : IsOpen D := hes₀.continuousOn.isOpen_inter_preimage hD₀o hC.isOpen_compl
  have hq₀D : q₀ ∈ D := ⟨⟨⟨hq0 ▸ one_pos, by
    show |t₀ - t₀| < Real.pi
    simpa using Real.pi_pos⟩, show cone (L i) q₀ ∈ _ from hcq ▸ hp⟩,
    show Γ (cone (L i) q₀) ∉ C from hcq ▸ hpC⟩
  have hes : ContDiffOn ℝ ∞ e D := hes₀.mono inter_subset_left
  have hed : ∀ q ∈ D, ∀ v, fderiv ℝ e q v =
      fderiv ℝ Γ (cone (L i) q) (fderiv ℝ (cone (L i)) q v) := fun q hq v => by
    rw [he, fderiv_comp q ((hΓ.contDiffAt (Γ.open_source.mem_nhds hq.1.2)).differentiableAt
      (by simp)) ((contDiff_cone hγ).differentiable (by simp) q)]
    rfl
  have hinj : ∀ q ∈ D, Injective (fderiv ℝ e q) := fun q hq v w h => by
    rw [hed q hq, hed q hq] at h
    exact injective_fderiv_cone hγ (hL i) (fun t => L.deriv_ne_zero i t) hq.1.1.1.ne'
      (hΓd _ hq.1.2 h)
  have hnorm : ∀ q ∈ D, ‖cone (L i) q‖ = q 0 ∧
      ‖cone (L i) q‖⁻¹ • cone (L i) q = L i (q 1) := fun q hq => by
    have hn : ‖cone (L i) q‖ = q 0 := by
      rw [cone, norm_smul, hL, mul_one, Real.norm_of_nonneg hq.1.1.1.le]
    exact ⟨hn, by rw [hn, cone, smul_smul, inv_mul_cancel₀ hq.1.1.1.ne', one_smul]⟩
  have hcar : ∀ t, L i t ∈ L.carrier := fun t => mem_iUnion.2 ⟨i, t, rfl⟩
  have hef : ∀ q ∈ D, (e q ∈ range jf ↔ q 0 ≤ 1) := fun q hq => by
    rw [he, comp_apply, hf _ hq.1.2, (hnorm q hq).1]
    exact ⟨And.left, fun h => ⟨h, by rw [← (hnorm q hq).1, (hnorm q hq).2]; exact hcar _⟩⟩
  have heg : ∀ q ∈ D, (e q ∈ range jg ↔ 1 ≤ q 0) := fun q hq => by
    rw [he, comp_apply, hg _ hq.1.2, (hnorm q hq).1]
    exact ⟨And.left, fun h => ⟨h, by rw [← (hnorm q hq).1, (hnorm q hq).2]; exact hcar _⟩⟩
  -- images of open sets
  have himg : ∀ D' ⊆ D, IsOpen D' →
      ∃ U : Set E4, IsOpen U ∧ e '' D' = (range jf ∪ range jg) ∩ U := by
    intro D' hD' hD'o
    obtain ⟨U, hU, hUe⟩ := exists_isOpen_image_cone hL i t₀ hD'o fun q hq => (hD' hq).1.1
    refine ⟨Γ '' (Γ.source ∩ U), Γ.isOpen_image_of_subset_source (Γ.open_source.inter hU)
      inter_subset_left, ?_⟩
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨?_, cone (L i) q, ⟨(hD' hq).1.2, (hUe.le ⟨q, hq, rfl⟩).2⟩, rfl⟩
      rcases le_total (q 0) 1 with h | h
      · exact Or.inl ((hef q (hD' hq)).2 h)
      · exact Or.inr ((heg q (hD' hq)).2 h)
    · rintro ⟨hy, x, ⟨hx, hxU⟩, rfl⟩
      have hxL : ‖x‖⁻¹ • x ∈ L.carrier := by
        rcases hy with h | h
        · exact ((hf x hx).1 h).2
        · exact ((hg x hx).1 h).2
      obtain ⟨q, hq, hqx⟩ := hUe.ge ⟨⟨fun h => h0 (h ▸ hx), hxL⟩, hxU⟩
      exact ⟨q, hq, congrArg Γ hqx⟩
  -- positive pairs
  have hpairs : ∀ {S : Type} [TopologicalSpace S] [CompactSpace S]
      [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
      (o : Manifold.Orientation (𝓡∂ 2) S) {j : S → E4}, ContMDiff (𝓡∂ 2) 𝓘(ℝ, E4) ∞ j →
      Injective j → (∀ s, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) j s)) →
      range j ⊆ range jf ∪ range jg → ∀ H : Set E2, q₀ ∈ H →
      (∀ q ∈ D, e q ∈ range j ↔ q ∈ H) →
      (Γ (L i t₀), fderiv ℝ Γ (L i t₀) (L i t₀),
        fderiv ℝ Γ (L i t₀) (deriv (L i) t₀)) ∈ positivePairs o j →
      ∀ᶠ q in 𝓝 q₀, ∀ u v, ((e q, u, v) ∈ positivePairs o j ↔
        q ∈ H ∧ ∃ a b, 0 < planeDet a b ∧ u = fderiv ℝ e q a ∧ v = fderiv ℝ e q b) := by
    intro S _ _ _ _ o j hj hji hjd hsub H hH heH hjp
    have h := eventually_mem_positivePairs_iff o hj hji hjd hDo hq₀D hes (hinj q₀ hq₀D) hH
      (eventually_of_mem (inter_mem_nhdsWithin _ (hDo.mem_nhds hq₀D))
        fun q hq => (heH q hq.2).2 hq.1)
      (fun D' hD' hq' => by
        obtain ⟨U, hU, hUe⟩ := himg (D' ∩ D) inter_subset_right (hD'.inter hDo)
        have hqU : e q₀ ∈ U := (hUe.le ⟨q₀, ⟨hq', hq₀D⟩, rfl⟩).2
        filter_upwards [hU.mem_nhds hqU] with x hx hxr
        obtain ⟨q, hq, rfl⟩ := hUe.ge ⟨hsub hxr, hx⟩
        exact ⟨q, ⟨hq.1, (heH q hq.2).1 hxr⟩, rfl⟩)
      ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, by simp [planeDet], by
        rw [hed q₀ hq₀D, hed q₀ hq₀D, fderiv_cone hγ, fderiv_cone hγ]
        simpa [he, hcq, show q₀ 1 = t₀ from rfl, hq0] using hjp⟩
    filter_upwards [eventually_nhdsWithin_iff.1 h, hDo.mem_nhds hq₀D] with q hq hqD u v
    by_cases hqH : q ∈ H
    · rw [hq hqH u v]
      exact (and_iff_right hqH).symm
    · refine iff_of_false (fun hmem => hqH ((heH q hqD).1 ?_)) fun h => hqH h.1
      obtain ⟨s, b, -, e'⟩ := hmem
      exact ⟨s, (congrArg Prod.fst e').symm⟩
  have hF := hpairs of hjf hjfi hjfd subset_union_left {q | q 0 ≤ 1} hq0.le hef hfp
  have hG := hpairs og hjg hjgi hjgd subset_union_right {q | 1 ≤ q 0} hq0.ge heg hgp
  obtain ⟨D₁, hD₁e, hD₁, hq₁⟩ := _root_.eventually_nhds_iff.1 (hF.and hG)
  refine ⟨D ∩ D₁, e, q₀, ⟨hq₀D, hq₁⟩, by rw [hq0]; exact zero_le_one,
    congrArg Γ hcq, hDo.inter hD₁, hes.mono inter_subset_left, fun q hq => hinj q hq.1,
    fun D' hD' hD'o => ?_, fun q hq _ => ?_, fun q hq _ u v => ?_⟩
  · have heq : D' ∩ {q | 0 ≤ q 0} = D' :=
      inter_eq_left.2 fun q hq => (hD' hq).1.1.1.1.le
    rw [heq]
    exact himg D' (hD'.trans inter_subset_left) hD'o
  · exact iff_of_false hq.1.2 hq.1.1.1.1.ne'
  · obtain ⟨h1, h2⟩ := hD₁e q hq.2
    rw [mem_union, h1 u v, h2 u v]
    exact ⟨fun h => h.elim And.right And.right,
      fun h => (le_total (q 0) 1).imp (⟨·, h⟩) (⟨·, h⟩)⟩

end FloerLinks.LinkedBall

end
