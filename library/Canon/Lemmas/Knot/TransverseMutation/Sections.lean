/-
A link that meets the unit sphere transversally in four points consists of four arcs near it.
-/
import Canon.Lemmas.Knot.TransverseMutation.FourArcs
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Transverse links have four arcs near the sphere

Where a link crosses the unit sphere transversally, the norm is a local parameter on it.  As the
link is compact, all its points near the sphere lie on the arcs through the points on the sphere.

* `Knot.TransverseMutation.exists_hasFourArcs`: a link that meets the sphere transversally in
  exactly the four points `(±1/√2, ±1/√2, 0)` has four arcs near the sphere.
-/

open scoped Manifold ContDiff Topology
open Real Set Function Filter Metric

noncomputable section

namespace Knot.TransverseMutation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- A smooth curve through a point with coordinates is smooth in the coordinates. -/
theorem exists_lift [IsManifold (𝓡 3) ∞ M] (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ) (hinj : Injective φ)
    (hd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) φ x)) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) {t : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (h : γ t = φ p) :
    ∃ c : ℝ → EuclideanSpace ℝ (Fin 3), ContDiffAt ℝ ∞ c t ∧ c t = p ∧
      ∀ᶠ s in 𝓝 t, φ (c s) = γ s ∧
        mfderiv (𝓡 3) (𝓡 3) φ (c s) (deriv c s) = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s (1 : ℝ) := by
  have hb : Bijective (mfderiv (𝓡 3) (𝓡 3) φ p) := ⟨hd p, surjective_mfderiv hd p⟩
  have hm := Manifold.map_nhds_eq_of_bijective_mfderiv ((hφ p).of_le (by simp)) hb
  obtain ⟨g, hgφ⟩ := hinj.hasLeftInverse
  have hg := contMDiffAt_of_leftInverse hφ hb hgφ
  have hc : ContDiffAt ℝ ∞ (g ∘ γ) t :=
    ContMDiffAt.contDiffAt (ContMDiffAt.comp (I' := 𝓡 3) t (by rwa [h]) (hγ t))
  refine ⟨g ∘ γ, hc, by rw [comp_apply, h, hgφ], ?_⟩
  have h1 : ∀ᶠ s in 𝓝 t, φ ((g ∘ γ) s) = γ s := by
    have : ∀ᶠ q in 𝓝 (γ t), q ∈ range φ := by rw [h, ← hm]; exact range_mem_map
    filter_upwards [hγ.continuous.continuousAt.eventually this] with s hs
    obtain ⟨y, hy⟩ := hs
    rw [comp_apply, ← hy, hgφ]
  have h2 : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 1 (g ∘ γ) s :=
    (hc.of_le (by simp)).eventually (by simp)
  filter_upwards [h1, h1.eventually_nhds, h2] with s hs hs' hs''
  refine ⟨hs, ?_⟩
  have h3 := mfderiv_comp s (hφ.mdifferentiable (by simp) _)
    (hs''.differentiableAt (by simp)).mdifferentiableAt
  have h4 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (φ ∘ (g ∘ γ)) s = mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s :=
    EventuallyEq.mfderiv_eq hs'
  rw [← h4, h3, mfderiv_eq_fderiv]
  rfl

variable {L : Link (𝓡 3) M n}

/-- The velocity of a component is periodic. -/
theorem velocity_add_int_mul (L : Link (𝓡 3) M n) (i : Fin n) (t : ℝ) (k : ℤ) :
    L.velocity i (t + k * (2 * π)) = L.velocity i t := by
  have h1 : L i ∘ (fun s => s + k * (2 * π)) = L i := funext fun s => (L.periodic i).int_mul k s
  have h2 := mfderiv_comp t (g := L i) (f := fun s : ℝ => s + k * (2 * π))
    ((L.contMDiff i).mdifferentiable (by simp) _)
    (differentiableAt_id.add_const _).mdifferentiableAt
  have h3 : fderiv ℝ (fun s : ℝ => s + k * (2 * π)) t = ContinuousLinearMap.id ℝ ℝ :=
    ((hasFDerivAt_id t).add_const _).fderiv
  rw [h1, mfderiv_eq_fderiv, h3] at h2
  exact (congrArg (fun A => A (1 : ℝ)) h2).symm

/-- **The arc through a point of the sphere.**  Where a component crosses the unit sphere
transversally, the points of the component near it are the values of a section `σ` of the norm. -/
theorem exists_section [IsManifold (𝓡 3) ∞ M] (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ) (hinj : Injective φ)
    (hd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) φ x)) {i : Fin n} {t : ℝ}
    {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) (h : L i t = φ p)
    (ht : ∀ w, mfderiv (𝓡 3) (𝓡 3) φ p w = L.velocity i t → inner ℝ p w ≠ 0) :
    ∃ σ : ℝ → EuclideanSpace ℝ (Fin 3), ContinuousAt σ 1 ∧ σ 1 = p ∧
      (∀ᶠ r in 𝓝 1, ‖σ r‖ = r ∧ φ (σ r) ∈ L.carrier) ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 (1, t), ∀ x, φ x = L i z.2 → ‖x‖ = z.1 → x = σ z.1 ∧
        ∀ w, mfderiv (𝓡 3) (𝓡 3) φ x w = L.velocity i z.2 → inner ℝ x w ≠ 0 := by
  obtain ⟨c, hc, hct, hev⟩ := exists_lift hφ hinj hd (L.contMDiff i) h
  have hc0 : c t ≠ 0 := fun h0 => by rw [← hct, h0, norm_zero] at hp; exact zero_ne_one hp
  have hin : inner ℝ (c t) (deriv c t) ≠ 0 := by
    rw [hct]
    refine ht _ ?_
    have := hev.self_of_nhds.2
    rwa [hct] at this
  have hn : ContDiffAt ℝ ∞ (fun s => ‖c s‖) t := hc.norm ℝ hc0
  have hn' : deriv (fun s => ‖c s‖) t ≠ 0 := fun h0 => by
    have e1 := ((hc.differentiableAt (by simp)).hasDerivAt.norm_sq).unique
      ((hn.differentiableAt (by simp)).hasDerivAt.pow 2)
    rw [h0, mul_zero] at e1
    exact hin (by linarith)
  have hs := hn.hasStrictDerivAt (by simp)
  have h1 : ‖c t‖ = 1 := by rw [hct, hp]
  set τ := hs.localInverse _ _ _ hn'
  have hl : ∀ᶠ s in 𝓝 t, τ ‖c s‖ = s := hs.eventually_left_inverse hn'
  have hr : ∀ᶠ r in 𝓝 1, ‖c (τ r)‖ = r := h1 ▸ hs.eventually_right_inverse hn'
  have hτ1 : τ 1 = t := h1 ▸ hl.self_of_nhds
  have hτ : Tendsto τ (𝓝 1) (𝓝 t) := by
    have := (hs.to_localInverse hn').hasDerivAt.continuousAt
    rwa [h1, ContinuousAt, show hs.localInverse _ _ _ hn' 1 = t from hτ1] at this
  have hdc : ContinuousAt (deriv c) t :=
    (hc.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
  refine ⟨c ∘ τ, ?_, by rw [comp_apply, hτ1, hct], ?_, ?_⟩
  · exact ContinuousAt.comp (by rw [hτ1]; exact hc.continuousAt) (by rwa [ContinuousAt, hτ1])
  · filter_upwards [hr, hτ.eventually hev] with r h2 h3
    exact ⟨h2, by rw [comp_apply, h3.1]; exact L.apply_mem_carrier i _⟩
  · filter_upwards [continuousAt_snd.eventually hl, continuousAt_snd.eventually hev,
      continuousAt_snd.eventually ((hc.continuousAt.inner (𝕜 := ℝ) hdc).eventually_ne hin)]
      with z h2 h3 h4 x hx hxz
    have hxc : x = c z.2 := hinj (hx.trans h3.1.symm)
    refine ⟨by rw [comp_apply, ← hxz, hxc, h2], fun w hw => ?_⟩
    rw [hxc] at hw ⊢
    rwa [hd _ (hw.trans h3.2.symm)]

/-- The section describes the link near every parameter of the point. -/
theorem exists_section_of_mem [IsManifold (𝓡 3) ∞ M] (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ)
    (hinj : Injective φ) (hd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) φ x))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) (h : φ p ∈ L.carrier)
    (ht : ∀ i t w, L i t = φ p → mfderiv (𝓡 3) (𝓡 3) φ p w = L.velocity i t → inner ℝ p w ≠ 0) :
    ∃ σ : ℝ → EuclideanSpace ℝ (Fin 3), ContinuousAt σ 1 ∧ σ 1 = p ∧
      (∀ᶠ r in 𝓝 1, ‖σ r‖ = r ∧ φ (σ r) ∈ L.carrier) ∧ ∀ i t, L i t = φ p →
        ∀ᶠ z : ℝ × ℝ in 𝓝 (1, t), ∀ x, φ x = L i z.2 → ‖x‖ = z.1 → x = σ z.1 ∧
          ∀ w, mfderiv (𝓡 3) (𝓡 3) φ x w = L.velocity i z.2 → inner ℝ x w ≠ 0 := by
  obtain ⟨i, t, hit⟩ := Link.mem_carrier.1 h
  obtain ⟨σ, h1, h2, h3, h4⟩ := exists_section hφ hinj hd hp hit fun w => ht i t w hit
  refine ⟨σ, h1, h2, h3, fun j s hjs => ?_⟩
  obtain ⟨rfl, k, hk⟩ := L.injective (hjs.trans hit.symm)
  have hc : Tendsto (fun z : ℝ × ℝ => (z.1, z.2 + ((-k : ℤ) : ℝ) * (2 * π))) (𝓝 (1, s))
      (𝓝 (1, t)) := by
    have h5 : t = s + ((-k : ℤ) : ℝ) * (2 * π) := by
      push_cast
      linarith
    rw [h5]
    exact Continuous.tendsto (f := fun z : ℝ × ℝ => (z.1, z.2 + ((-k : ℤ) : ℝ) * (2 * π)))
      (by fun_prop) (1, s)
  filter_upwards [hc.eventually h4] with z hz x hx hxz
  obtain ⟨h6, h7⟩ := hz x (by rw [hx]; exact ((L.periodic j).int_mul (-k) z.2).symm) hxz
  exact ⟨h6, fun w hw => h7 w (by rw [hw, velocity_add_int_mul])⟩

/-- **A transverse link has four arcs near the sphere.** -/
theorem exists_hasFourArcs (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ) (hinj : Injective φ)
    (hd : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) φ x))
    (hfour : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (φ x ∈ L.carrier ↔ x ∈ mutationPoints))
    (htrans : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ i t w, L i t = φ x →
      mfderiv (𝓡 3) (𝓡 3) φ x w = L.velocity i t → inner ℝ x w ≠ 0) :
    ∃ δ > 0, HasFourArcs L φ δ := by
  have := L.isManifold
  have := L.t2Space
  have hn : ∀ p ∈ mutationPoints, ‖p‖ = 1 := fun p hp => norm_of_mem_mutationPoints hp
  have hsec : ∀ p : mutationPoints, _ := fun p =>
    exists_section_of_mem (L := L) hφ hinj hd (hn p p.2)
      ((hfour p (mem_sphere_zero_iff_norm.2 (hn p p.2))).2 p.2)
      (htrans p (mem_sphere_zero_iff_norm.2 (hn p p.2)))
  choose σ hσc hσ1 hσ hσz using hsec
  have hA : ∀ i, ∀ᶠ r in 𝓝 (1 : ℝ), ∀ s ∈ Icc 0 (2 * π), ∀ x, φ x = L i s → ‖x‖ = r →
      (∃ p, x = σ p r) ∧
        ∀ w, mfderiv (𝓡 3) (𝓡 3) φ x w = L.velocity i s → inner ℝ x w ≠ 0 := fun i => by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    by_cases ht : ∃ x, ‖x‖ = 1 ∧ φ x = L i t
    · obtain ⟨p, hp, hpt⟩ := ht
      have hpm : p ∈ mutationPoints := (hfour p (mem_sphere_zero_iff_norm.2 hp)).1
        (hpt ▸ L.apply_mem_carrier i t)
      filter_upwards [hσz ⟨p, hpm⟩ i t hpt.symm] with z hz x hx hxz
      exact ⟨⟨_, (hz x hx hxz).1⟩, (hz x hx hxz).2⟩
    · have hK : IsClosed ((fun x => (‖x‖, φ x)) ''
          closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2) :=
        ((isCompact_closedBall _ _).image (continuous_norm.prodMk hφ.continuous)).isClosed
      have h1 : ((1 : ℝ), L i t) ∉ (fun x => (‖x‖, φ x)) ''
          closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 := by
        rintro ⟨x, -, hx⟩
        exact ht ⟨x, (Prod.ext_iff.1 hx).1, (Prod.ext_iff.1 hx).2⟩
      have h2 : ContinuousAt (fun z : ℝ × ℝ => (z.1, L i z.2)) (1, t) :=
        (continuous_fst.prodMk ((L.contMDiff i).continuous.comp continuous_snd)).continuousAt
      filter_upwards [h2.eventually (hK.isOpen_compl.mem_nhds h1),
        continuousAt_fst.eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))]
        with z hz hz' x hx hxz
      exact absurd ⟨x, mem_closedBall_zero_iff.2 (hxz ▸ hz'.le), Prod.ext hxz hx⟩ hz
  have := finite_mutationPoints.to_subtype
  have hB : ∀ᶠ r in 𝓝 (1 : ℝ), ∀ p : mutationPoints, ‖σ p r‖ = r ∧ φ (σ p r) ∈ L.carrier ∧
      0 < σ p r 0 * p.1 0 ∧ 0 < σ p r 1 * p.1 1 := eventually_all.2 fun p => by
    have h0 : ∀ i : Fin 3, p.1 i ≠ 0 → ∀ᶠ r in 𝓝 (1 : ℝ), 0 < σ p r i * p.1 i := fun i hi => by
      have hc : ContinuousAt (fun r => σ p r i * p.1 i) 1 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp (hσc p)).mul_const _
      exact hc.eventually (lt_mem_nhds (by simpa only [hσ1] using mul_self_pos.2 hi))
    filter_upwards [hσ p, h0 0 (ne_zero_of_mem_mutationPoints p.2).1,
      h0 1 (ne_zero_of_mem_mutationPoints p.2).2] with r h1 h2 h3
    exact ⟨h1.1, h1.2, h2, h3⟩
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 ((eventually_all.2 hA).and hB)
  have hC : ∀ x, |‖x‖ - 1| < δ → ∀ i t, φ x = L i t → (∃ p, x = σ p ‖x‖) ∧
      ∀ w, mfderiv (𝓡 3) (𝓡 3) φ x w = L.velocity i t → inner ℝ x w ≠ 0 := fun x hx i t hit => by
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico two_pi_pos t 0
    simp only [zsmul_eq_mul, zero_add] at hk
    have h1 := (h (by rwa [Real.dist_eq])).1 i _ (Ico_subset_Icc_self hk) x
      (by rw [hit]; exact ((L.periodic i).int_mul k t).symm) rfl
    rwa [velocity_add_int_mul] at h1
  refine ⟨δ, hδ, fun x hx hxL => ?_, fun x y hx hxy hxL hyL h0 h1 => ?_, fun r hr p hp => ?_,
    fun x hx i t w hit => (hC x hx i t hit.symm).2 w⟩
  · obtain ⟨i, t, hit⟩ := Link.mem_carrier.1 hxL
    obtain ⟨p, hp⟩ := (hC x hx i t hit.symm).1
    obtain ⟨-, -, h3, h4⟩ := (h (by rwa [Real.dist_eq])).2 p
    rw [← hp] at h3 h4
    exact ⟨left_ne_zero_of_mul h3.ne', left_ne_zero_of_mul h4.ne'⟩
  · obtain ⟨i, t, hit⟩ := Link.mem_carrier.1 hxL
    obtain ⟨j, s, hjs⟩ := Link.mem_carrier.1 hyL
    obtain ⟨p, hp⟩ := (hC x hx i t hit.symm).1
    obtain ⟨q, hq⟩ := (hC y (hxy ▸ hx) j s hjs.symm).1
    obtain ⟨-, -, h3, h4⟩ := (h (by rwa [Real.dist_eq])).2 p
    obtain ⟨-, -, h5, h6⟩ := (h (by rwa [Real.dist_eq])).2 q
    rw [← hp] at h3 h4
    rw [hxy, ← hq] at h5 h6
    have key : ∀ a b c d : ℝ, 0 < a * b → 0 < a * c → 0 < b * d → 0 < c * d :=
      fun a b c d e1 e2 e3 => by
        have e4 := mul_pos (mul_pos e1 e2) e3
        have e5 : 0 < a * a * (b * b) :=
          mul_pos (mul_self_pos.2 (left_ne_zero_of_mul e1.ne'))
            (mul_self_pos.2 (right_ne_zero_of_mul e1.ne'))
        exact (mul_pos_iff_of_pos_left e5).1 (by nlinarith)
    have hpq : p = q := Subtype.ext (eq_of_mem_mutationPoints p.2 q.2
      (key _ _ _ _ h0 h3 h5) (key _ _ _ _ h1 h4 h6))
    rw [hp, hq, hxy, hpq, ← hq]
  · obtain ⟨h1, h2, h3, h4⟩ := (h (by rwa [Real.dist_eq])).2 ⟨p, hp⟩
    exact ⟨_, h1, h2, h3, h4⟩

end Knot.TransverseMutation
