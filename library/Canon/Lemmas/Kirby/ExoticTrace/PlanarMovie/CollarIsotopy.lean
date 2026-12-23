/-
The links just below the boundary of a planar surface are isotopic to the boundary link.
-/
import Canon.Lemmas.Kirby.ExoticTrace.PlanarMovie.Collar
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The links just below the boundary

A link on a level close enough to `1 / 2` of a planar surface, run as the boundary of the part
below the level and covering the whole level, has one component in each collar; numbered by the
boundary circles it is isotopic to the boundary link.

## Main results

* `Kirby.ExoticTrace.IsPlanarEmbedding.exists_forall_isotopic`: the isotopy through the levels.
-/

open Set Metric Filter Topology Knot
open scoped ContDiff Manifold

noncomputable section

namespace Kirby.ExoticTrace

variable {m : ℕ} {c : Fin m → ℂ} {r : Fin m → ℝ} {f : ℂ → EuclideanSpace ℝ (Fin 3)} {h : ℂ → ℝ}
  {η : ℝ}

namespace IsCollarWidth

/-- A curve of constant height which is a graph over the angle in a collar has nowhere vanishing
velocity, and turned left by a right angle this velocity points down. -/
theorem fderiv_turned_neg (hw : IsCollarWidth c r h η) (hh : ContDiff ℝ ∞ h) (l : Fin (m + 1))
    {D : ℝ → ℝ} (hD : ContDiff ℝ ∞ D) (hmem : ∀ θ, D θ ∈ Icc (-η) η) {T : ℝ}
    (heq : ∀ θ, h (collarPoint c r l (D θ, θ)) = T) (θ : ℝ) :
    fderiv ℝ h (collarPoint c r l (D θ, θ))
        (Complex.I * deriv (fun θ => collarPoint c r l (D θ, θ)) θ) < 0 ∧
      fderiv ℝ h (collarPoint c r l (D θ, θ))
        (deriv (fun θ => collarPoint c r l (D θ, θ)) θ) = 0 := by
  set P := collarPoint c r l
  set g := fderiv ℝ h (P (D θ, θ))
  set ν := collarNormal (m := m) l θ
  set R := collarRadius r l (D θ)
  have hR : 0 < R := hw.radius_pos l _ (hmem θ)
  have hneg : g ν < 0 := hw.deriv_neg l _ (hmem θ) θ
  have hP := ((contDiff_collarPoint (c := c) (r := r) l).differentiable (by simp)
    (D θ, θ)).hasFDerivAt
  have h10 : fderiv ℝ P (D θ, θ) ((1 : ℝ), (0 : ℝ)) = ν :=
    ((hasDerivAt_collarPoint_fst l (D θ) θ).unique (hP.comp_hasDerivAt (D θ)
      ((hasDerivAt_id (D θ)).prodMk (hasDerivAt_const (D θ) θ)))).symm
  have h01 : fderiv ℝ P (D θ, θ) ((0 : ℝ), (1 : ℝ)) = -((R : ℂ) * (Complex.I * ν)) :=
    ((hasDerivAt_collarPoint_snd l (D θ) θ).unique (hP.comp_hasDerivAt θ
      ((hasDerivAt_const θ (D θ)).prodMk (hasDerivAt_id θ)))).symm
  have hd : HasDerivAt (fun θ => P (D θ, θ)) (deriv D θ • ν + -(R • (Complex.I * ν))) θ := by
    have h0 := hP.comp_hasDerivAt θ (f := fun θ => (D θ, θ))
      ((hD.differentiable (by simp) θ).hasDerivAt.prodMk (hasDerivAt_id θ))
    refine h0.congr_deriv ?_
    rw [show (deriv D θ, (1 : ℝ)) = deriv D θ • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) by simp,
      map_add, map_smul, h10, h01, Complex.real_smul (x := R)]
  have hz : g (deriv D θ • ν + -(R • (Complex.I * ν))) = 0 := by
    have h1 : HasDerivAt (fun θ => h (P (D θ, θ))) _ θ :=
      (hh.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ hd
    have h2 : HasDerivAt (fun θ => h (P (D θ, θ))) 0 θ := by
      rw [show (fun θ => h (P (D θ, θ))) = fun _ => T from funext heq]
      exact hasDerivAt_const θ T
    exact h1.unique h2
  rw [hd.deriv]
  refine ⟨?_, hz⟩
  rw [show Complex.I * (deriv D θ • ν + -(R • (Complex.I * ν))) =
    deriv D θ • (Complex.I * ν) + R • ν by
      rw [mul_add, mul_neg, mul_smul_comm, mul_smul_comm, ← mul_assoc, Complex.I_mul_I,
        neg_one_mul, smul_neg, neg_neg]]
  simp only [map_add, map_smul, map_neg, smul_eq_mul] at hz ⊢
  have e : R * (deriv D θ * g (Complex.I * ν) + R * g ν) = (deriv D θ ^ 2 + R ^ 2) * g ν := by
    linear_combination (-(deriv D θ)) * hz
  exact neg_of_mul_neg_right (e ▸ mul_neg_of_pos_of_neg (by positivity) hneg) hR.le

end IsCollarWidth

namespace IsPlanarEmbedding

/-- **The links just below the boundary.**  A link over a level close enough to `1 / 2` that runs
as the boundary of the lower part and covers the level is, after numbering its components by the
boundary circles, isotopic to the boundary link. -/
theorem exists_forall_isotopic (hP : IsPlanarEmbedding c r f h)
    (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1))
    (hk : ∀ l t, k l t = f (holeCircle c r l t)) :
    ∃ δ > 0, ∀ T ∈ Ioo (1 / 2 - δ) (1 / 2), ∀ (n : ℕ)
      (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (z : Fin n → ℝ → ℂ),
      (∀ a, ContDiff ℝ ∞ (z a)) →
      (∀ a s, z a s ∈ roundHoledDisc c r ∧ h (z a s) = T ∧ L a s = f (z a s)) →
      (∀ a s, fderiv ℝ h (z a s) (Complex.I * deriv (z a) s) < 0) →
      (∀ w ∈ roundHoledDisc c r, h w = T → ∃ a s, z a s = w) →
      ∃ e : Fin (m + 1) ≃ Fin n, (L.sublink e.toEmbedding).IsotopicB k := by
  obtain ⟨η, hw⟩ := hP.exists_collarWidth
  obtain ⟨δ, hδ, D, hsm, hD, hsurj⟩ := hP.exists_levelDepth hw
  refine ⟨δ, hδ, fun T hT n L z hz hzL hdir hcov => ?_⟩
  -- the curves of the levels in the collars
  set J := Ioc (1 / 2 - δ) (1 / 2 : ℝ)
  have hJ : ∀ t ∈ J, t ∈ Ioo (1 / 2 - δ) (1 / 2 + δ) := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  let w : ℝ → Fin (m + 1) → ℝ → ℂ := fun t l θ => collarPoint c r l (D l (t, θ), θ)
  have hmem : ∀ t ∈ J, ∀ l θ, D l (t, θ) ∈ Icc 0 η := fun t ht l θ =>
    ⟨(hD t (hJ t ht) l θ).2.2.2 ht.2, (hD t (hJ t ht) l θ).1.2.le⟩
  have hDt : ∀ t ∈ J, ∀ l, ContDiff ℝ ∞ fun θ => D l (t, θ) := fun t ht l =>
    (hsm l).comp_contDiff (contDiff_const.prodMk contDiff_id) fun θ => ⟨hJ t ht, trivial⟩
  have hwc : ∀ t ∈ J, ∀ l, ContDiff ℝ ∞ (w t l) := fun t ht l =>
    (contDiff_collarPoint l).comp ((hDt t ht l).prodMk contDiff_id)
  have hwh : ∀ t ∈ J, ∀ l θ, h (w t l θ) = t := fun t ht l θ => (hD t (hJ t ht) l θ).2.1
  have hwd : ∀ t ∈ J, ∀ l θ, fderiv ℝ h (w t l θ) (Complex.I * deriv (w t l) θ) < 0 ∧
      fderiv ℝ h (w t l θ) (deriv (w t l) θ) = 0 := fun t ht l θ =>
    hw.fderiv_turned_neg hP.contDiff_height l (hDt t ht l)
      (fun θ => Icc_subset_Icc (by linarith [hw.pos]) le_rfl (hmem t ht l θ)) (hwh t ht l) θ
  have hwP : ∀ t ∈ J, ∀ l θ, w t l θ ∈ roundHoledDisc c r := fun t ht l θ =>
    hw.collarPoint_mem l (hmem t ht l θ) θ
  have hper : ∀ t ∈ J, ∀ l, Function.Periodic (w t l) (2 * Real.pi) := by
    intro t ht l θ
    have h1 : D l (t, θ + 2 * Real.pi) = D l (t, θ) :=
      (hD t (hJ t ht) l θ).2.2.1 _ (Ioo_subset_Icc_self (hD t (hJ t ht) l _).1) (by
        rw [← collarPoint_add_two_pi l _ θ]
        exact (hD t (hJ t ht) l _).2.1)
    show collarPoint c r l (D l (t, θ + 2 * Real.pi), θ + 2 * Real.pi) = _
    rw [h1, collarPoint_add_two_pi]
  -- velocities in space
  have hfz : ∀ (γ : ℝ → ℂ) (s : ℝ), DifferentiableAt ℝ γ s →
      deriv (fun s => f (γ s)) s = fderiv ℝ f (γ s) (deriv γ s) := fun γ s hγ =>
    ((hP.contDiff_map.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s
      hγ.hasDerivAt).deriv
  have hne : ∀ t ∈ J, ∀ l θ, deriv (fun θ => f (w t l θ)) θ ≠ 0 := by
    intro t ht l θ h0
    rw [hfz _ θ ((hwc t ht l).differentiable (by simp) θ)] at h0
    have h1 := hP.injective_fderiv _ (hwP t ht l θ) (a₁ := deriv (w t l) θ) (a₂ := 0) (by
      rw [((hP.contDiff_map.differentiable (by simp) _).hasFDerivAt.prodMk
        (hP.contDiff_height.differentiable (by simp) _).hasFDerivAt).fderiv]
      simp [h0, (hwd t ht l θ).2])
    have h2 := (hwd t ht l θ).1
    rw [h1, mul_zero, map_zero] at h2
    exact lt_irrefl _ h2
  have hinj : ∀ t ∈ J, ∀ l l' s s', f (w t l s) = f (w t l' s') →
      l = l' ∧ ∃ q : ℤ, s - s' = q * (2 * Real.pi) := by
    intro t ht l l' s s' he
    have h1 := hP.injOn (hwP t ht l s) (hwP t ht l' s')
      (Prod.ext he ((hwh t ht l s).trans (hwh t ht l' s').symm))
    obtain ⟨hl, -, hq⟩ := hw.collarPoint_inj (hmem t ht l s) (hmem t ht l' s') h1
    exact ⟨hl, hq⟩
  let F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1) := fun t =>
    if ht : t ∈ J then
      Link.ofContDiff (fun l θ => f (w t l θ)) (fun l => hP.contDiff_map.comp (hwc t ht l))
        (fun l θ => congrArg f (hper t ht l θ)) (hne t ht) (hinj t ht)
    else k
  have hF : ∀ t ∈ J, ∀ l θ, F t l θ = f (w t l θ) := fun t ht l θ => by
    simp only [F, dif_pos ht]
    rfl
  have hTJ : T ∈ J := ⟨hT.1, hT.2.le⟩
  have hhalf : (1 / 2 : ℝ) ∈ J := ⟨by linarith, le_rfl⟩
  have hFk : F (1 / 2) = k := by
    refine Link.ext fun l θ => ?_
    rw [hF _ hhalf, hk, ← collarPoint_depth_zero]
    show f (collarPoint c r l (D l (1 / 2, θ), θ)) = _
    rw [← (hD _ (hJ _ hhalf) l θ).2.2.1 0 ⟨by linarith [hw.pos], hw.pos.le⟩
      (by rw [collarPoint_depth_zero, hP.apply_holeCircle])]
  have hiso : (F T).IsotopicB k := by
    rw [← hFk]
    refine Link.isotopic_of_contMDiffOn_family ordConnected_Ioc (fun l => ?_) hTJ hhalf
    refine ContMDiffOn.congr ?_ fun p hp => hF p.1 hp.1 l p.2
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    refine (hP.contDiff_map.comp_contDiffOn ((contDiff_collarPoint l).comp_contDiffOn
      (((hsm l).mono fun p hp => ⟨hJ p.1 hp.1, trivial⟩).prodMk contDiffOn_snd))).contMDiffOn
  -- every component runs in one collar
  have hone : ∀ a, ∃ l, ∀ s, ∃ θ, z a s = w T l θ := by
    intro a
    let A : Fin (m + 1) → Set ℝ := fun l => {s | z a s ∈ w T l '' Icc 0 (2 * Real.pi)}
    have hA : ∀ l, IsClosed (A l) := fun l =>
      ((isCompact_Icc.image (hwc T hTJ l).continuous).isClosed).preimage (hz a).continuous
    have hcover : ∀ s, ∃ l, s ∈ A l := by
      intro s
      obtain ⟨l, θ, u, hu, he⟩ := hsurj T hT _ (hzL a s).1 (hzL a s).2.1
      obtain ⟨θ', hθ', he'⟩ := (hper T hTJ l).exists_mem_Ico₀ Real.two_pi_pos θ
      refine ⟨l, θ', Ico_subset_Icc_self hθ', ?_⟩
      rw [← he', he]
      show collarPoint c r l (D l (T, θ), θ) = _
      rw [← (hD T (hJ T hTJ) l θ).2.2.1 u (Icc_subset_Icc (by linarith [hw.pos]) le_rfl hu)
        (he ▸ (hzL a s).2.1)]
    obtain ⟨l, hl⟩ := hcover 0
    have hcompl : (A l)ᶜ = ⋃ l' : {l' // l' ≠ l}, A l'.1 := by
      ext s
      simp only [mem_compl_iff, mem_iUnion, Subtype.exists, exists_prop]
      constructor
      · intro hs
        obtain ⟨l', hl'⟩ := hcover s
        exact ⟨l', fun h => hs (h ▸ hl'), hl'⟩
      · rintro ⟨l', hne', θ', -, he'⟩ ⟨θ, -, he⟩
        exact hne' (hinj T hTJ l' l θ' θ (by rw [he, he'])).1
    have huniv : A l = univ := ((isClopen_iff (s := A l)).1 ⟨hA l,
      isClosed_compl_iff.1 (hcompl ▸ isClosed_iUnion_of_finite fun _ => hA _)⟩).resolve_left
      (nonempty_iff_ne_empty.1 ⟨0, hl⟩)
    refine ⟨l, fun s => ?_⟩
    obtain ⟨θ, -, he⟩ : s ∈ A l := huniv ▸ mem_univ s
    exact ⟨θ, he.symm⟩
  choose ι hι using hone
  have hrange : ∀ a, range (L a) ⊆ range (F T (ι a)) := by
    rintro a - ⟨s, rfl⟩
    obtain ⟨θ, hθ⟩ := hι a s
    exact ⟨θ, by rw [hF T hTJ, (hzL a s).2.2, hθ]⟩
  -- the direction
  have horient : ∀ a, ∃ s t, L a s = F T (ι a) t ∧
      ∃ q : ℝ, 0 < q ∧ deriv (L a) s = q • deriv (F T (ι a)) t := by
    intro a
    obtain ⟨θ, hθ⟩ := hι a 0
    refine ⟨0, θ, by rw [hF T hTJ, (hzL a 0).2.2, hθ], ?_⟩
    obtain ⟨hneg, hzero⟩ := hwd T hTJ (ι a) θ
    set v := deriv (w T (ι a)) θ
    have hv : v ≠ 0 := fun h0 => by rw [h0, mul_zero, map_zero] at hneg; exact lt_irrefl _ hneg
    obtain ⟨q, hq⟩ : ∃ q : ℂ, deriv (z a) 0 = q * v := ⟨_, (div_mul_cancel₀ _ hv).symm⟩
    have hd0 : fderiv ℝ h (w T (ι a) θ) (q * v) = 0 := by
      have h1 : HasDerivAt (fun s => h (z a s)) (fderiv ℝ h (z a 0) (deriv (z a) 0)) 0 :=
        (hP.contDiff_height.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          ((hz a).differentiable (by simp) 0).hasDerivAt
      have h2 : HasDerivAt (fun s => h (z a s)) 0 0 := by
        rw [show (fun s => h (z a s)) = fun _ => T from funext fun s => (hzL a s).2.1]
        exact hasDerivAt_const 0 T
      rw [← hθ, ← hq]
      exact h1.unique h2
    have e : ∀ q : ℂ, q * v = q.re • v + q.im • (Complex.I * v) := fun q => by
      conv_lhs => rw [← Complex.re_add_im q]
      rw [Complex.real_smul, Complex.real_smul]
      ring
    have him : q.im = 0 := by
      rw [e, map_add, map_smul, map_smul, hzero, smul_zero, zero_add, smul_eq_mul] at hd0
      exact (mul_eq_zero.1 hd0).resolve_right hneg.ne
    have hre : deriv (z a) 0 = q.re • v := by rw [hq, e, him, zero_smul, add_zero]
    refine ⟨q.re, ?_, ?_⟩
    · have h1 := hdir a 0
      rw [hre, mul_smul_comm, map_smul, hθ, smul_eq_mul] at h1
      nlinarith
    · rw [show L a = fun s => f (z a s) from funext fun s => (hzL a s).2.2,
        show F T (ι a) = fun s => f (w T (ι a) s) from funext fun s => hF T hTJ _ s,
        hfz _ 0 ((hz a).differentiable (by simp) 0),
        hfz _ θ ((hwc T hTJ _).differentiable (by simp) θ), hre, map_smul, hθ]
  -- one component in each collar
  have hbij : Function.Bijective ι := by
    refine ⟨fun a b hab => ?_, fun l => ?_⟩
    · obtain ⟨φ, hφ, hpos, hφper, hφeq⟩ := Link.exists_reparam_of_range_subset
        ((F T).contDiff (ι a)) ((F T).periodic (ι a)) ((F T).deriv_ne_zero (ι a))
        (fun _ _ h => ((F T).injective h).2) (L.contDiff a) (L.periodic a) (L.deriv_ne_zero a)
        (fun _ _ h => (L.injective h).2) (hrange a) (horient a)
      have hcar := Link.carrier_reparam ((F T).component (ι a)) (fun _ => φ) (fun _ => hφ)
        (fun _ => hpos) fun _ => hφper
      have hmem : L b 0 ∈ ((F T).component (ι a)).carrier := by
        obtain ⟨x, hx⟩ := hrange b ⟨0, rfl⟩
        exact Link.mem_carrier.2 ⟨0, x, by rw [Link.component_apply, hab, hx]⟩
      rw [← hcar, Link.mem_carrier] at hmem
      obtain ⟨_, x, hx⟩ := hmem
      rw [Link.reparam_apply, Link.component_apply, ← hφeq] at hx
      exact (L.injective hx).1
    · obtain ⟨a, s, hs⟩ := hcov (w T l 0) (hwP T hTJ l 0) (hwh T hTJ l 0)
      obtain ⟨θ, hθ⟩ := hι a s
      exact ⟨a, (hinj T hTJ (ι a) l θ 0 (by rw [← hθ, hs])).1⟩
  refine ⟨(Equiv.ofBijective ι hbij).symm, ?_⟩
  set e := (Equiv.ofBijective ι hbij).symm
  have he : ∀ l, ι (e l) = l := fun l => Equiv.ofBijective_apply_symm_apply ι hbij l
  refine (Link.isotopic_of_range_subset (F T) (L.sublink e.toEmbedding) (fun l => ?_)
    fun l => ?_).symm.trans hiso
  · have h1 := hrange (e l)
    rw [he l] at h1
    exact h1
  · have h1 := horient (e l)
    rw [he l] at h1
    exact h1

end IsPlanarEmbedding

end Kirby.ExoticTrace
