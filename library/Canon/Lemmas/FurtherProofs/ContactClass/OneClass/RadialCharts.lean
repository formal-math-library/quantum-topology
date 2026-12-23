/-
Charts of a contact manifold in which the contact structure is that of a line times a plane.
-/
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.FurtherProofs.ContactClass.BookPage
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.GermExtension
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.RadialGerms

/-!
# Radial charts

Near a point of a page of an open book the contact structure is the kernel of `C dt + r² dθ`, where
`t` is the angle.  Two charts of this kind at one point are matched by a contact isotopy, up to a
rotation of the plane: read in each other they are a germ that keeps the contact structure, and this
germ is joined to a rotation.

## Main definitions

* `FurtherProofs.ContactClass.IsRadialChart`: radial charts.

## Main results

* `FurtherProofs.ContactClass.IsRadialChart.exists_isContactIsotopy`: two charts are matched.
* `FurtherProofs.ContactClass.IsBookPage.exists_isRadialChart`: the chart at the centre of a page.
-/

open Set Function Filter Topology Complex Manifold3 GaugeAnalysis.ContactExistence ContactClass
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {w : M}

/-- The chart `Θ` at `w` is *radial* for the contact structure of `α`: there it is the kernel of
`C dt + r² dθ`. -/
structure IsRadialChart (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (w : M) (C : ℝ)
    (Θ : ℝ × ℂ → M) : Prop where
  /-- The factor is positive. -/
  pos : 0 < C
  /-- The centre. -/
  apply_zero : Θ 0 = w
  /-- The chart is smooth. -/
  contMDiffAt : ∀ᶠ p in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Θ p
  /-- The contact form in the chart. -/
  exists_pos : ∀ᶠ p in 𝓝 0, ∃ r : ℝ, 0 < r ∧ ∀ v : ℝ × ℂ,
    α (Θ p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Θ p v] =
      r * (C * v.1 + (p.2.re * v.2.im - p.2.im * v.2.re))

/-- A radial chart is a local diffeomorphism. -/
theorem IsRadialChart.isLocalDiffeomorphAt (hα : IsContactForm o α) {C : ℝ} {Θ : ℝ × ℂ → M}
    (h : IsRadialChart α w C Θ) : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Θ 0 := by
  let A : ℝ × ℂ →L[ℝ] Space3 := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Θ 0
  let β : ℝ × ℂ → (ℝ × ℂ) [⋀^Fin 1]→L[ℝ] ℝ := Manifold.pullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Θ α
  have hβv : ∀ p (v : ℝ × ℂ), β p ![v] = α (Θ p) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Θ p v] := fun p v =>
    (Manifold.pullback_apply Θ α p ![v]).trans (congrArg _ (funext fun i => by fin_cases i; rfl))
  have hβ : DifferentiableAt ℝ β 0 := by
    have h1 := Manifold.contDiffWithinAt_formInChart_pullback h.contMDiffAt
      (hα.1.contDiffWithinAt (Θ 0))
    rw [Manifold.formInChart_modelSpace] at h1
    have h2 : ContDiffWithinAt ℝ ∞ β (range 𝓘(ℝ, ℝ × ℂ)) 0 := h1
    rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h2
    exact h2.differentiableAt (by simp)
  let r : ℝ × ℂ → ℝ := fun p => β p ![((1 : ℝ), (0 : ℂ))] * C⁻¹
  have hr : DifferentiableAt ℝ r 0 := by
    have h1 : DifferentiableAt ℝ (fun p => β p ![((1 : ℝ), (0 : ℂ))]) 0 :=
      ((ContinuousAlternatingMap.apply ℝ (ℝ × ℂ) ℝ
        ![((1 : ℝ), (0 : ℂ))]).differentiableAt).comp 0 hβ
    exact h1.mul_const C⁻¹
  have hβr : ∀ᶠ p in 𝓝 0, 0 < r p ∧ ∀ v : ℝ × ℂ,
      β p ![v] = r p * (C * v.1 + (p.2.re * v.2.im - p.2.im * v.2.re)) := by
    filter_upwards [h.exists_pos] with p ⟨q, hq, hq'⟩
    have hrq : r p = q := by
      simp only [r, hβv, hq']
      have := h.pos.ne'
      field_simp
      simp
    rw [hrq]
    exact ⟨hq, fun v => (hβv p v).trans (hq' v)⟩
  have hinj : Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun u hu => ?_
    have h1 : ∀ v : ℝ × ℂ, fderiv ℝ (fun y => β y ![v]) 0 u = fderiv ℝ (fun y => β y ![u]) 0 v := by
      intro v
      refine sub_eq_zero.1 ((Manifold.extDeriv_oneForm_apply hβ u v).symm.trans ?_)
      refine (congrArg (fun η : (ℝ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ => η ![u, v])
        (Manifold.extDeriv_pullback_apply h.contMDiffAt ((hα.1.contDiffWithinAt
          (Θ 0)).differentiableWithinAt (by simp)))).trans ?_
      exact (Manifold.extDeriv (𝓡 3) α (Θ 0)).map_coord_zero (0 : Fin 2) hu
    have h2 : ∀ v x : ℝ × ℂ, v.1 = 0 → fderiv ℝ (fun y => β y ![v]) 0 x =
        r 0 * (x.2.re * v.2.im - x.2.im * v.2.re) := by
      intro v x hv
      let l : ℝ × ℂ →L[ℝ] ℝ := v.2.im • reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ) -
        v.2.re • imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)
      have hl : ∀ p, l p = p.2.re * v.2.im - p.2.im * v.2.re := fun p => by
        simp [l]
        ring
      have h3 : (fun y => β y ![v]) =ᶠ[𝓝 0] fun y => r y * l y := by
        filter_upwards [hβr] with y hy
        rw [hy.2, hv, mul_zero, zero_add, hl]
      rw [h3.fderiv_eq, fderiv_fun_mul hr l.differentiableAt, l.fderiv]
      simp [hl]
    have h3 : u.1 = 0 := by
      have h4 := hβr.self_of_nhds.2 u
      have h5 : β 0 ![u] = 0 := (hβv 0 u).trans ((α (Θ 0)).map_coord_zero (0 : Fin 1) hu)
      rw [h5] at h4
      have h6 := mul_pos hβr.self_of_nhds.1 h.pos
      simp only [Prod.snd_zero, zero_re, zero_im, zero_mul, sub_zero, add_zero] at h4
      rw [← mul_assoc] at h4
      exact (mul_eq_zero.1 h4.symm).resolve_left h6.ne'
    have h4 : ∀ z : ℂ, u.2.re * z.im - u.2.im * z.re = 0 := fun z => by
      have h5 := h1 (0, z)
      rw [h2 _ _ rfl, h2 _ _ h3] at h5
      have h6 := mul_left_cancel₀ hβr.self_of_nhds.1.ne' h5
      simp only at h6
      linarith
    have h5 := h4 1
    have h6 := h4 I
    simp at h5 h6
    exact Prod.ext h3 (Complex.ext h6 h5)
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint h.contMDiffAt ⟨hinj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap)
        (by simp)).1 hinj⟩

section Page

variable {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y] {B : BandedPlane e Y}
  {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {C : ℝ}

/-- **The slab chart at the centre of the disc is radial.** -/
theorem exists_isRadialChart_of_isSlabChart (hα : IsContactForm o α) (hlam : B.IsLiouville lam)
    {W : Set M} {τ : M → ℝ} {q : M → Y} (hW : B.IsSlabChart lam α C W τ q) (hw : w ∈ W)
    (hτ : τ w = 0) (hq : q w = B.disc 0) : ∃ Θ : ℝ × ℂ → M, IsRadialChart α w C Θ ∧
      ∀ᶠ p in 𝓝 0, τ (Θ p) = p.1 ∧ q (Θ p) = B.disc p.2 := by
  have hD := B.isLocalDiffeomorphAt_disc 0 (by simp)
  let S : M → ℝ × ℂ := fun x => (τ x, hD.localInverse (q x))
  have hWn : W ∈ 𝓝 w := hW.isOpen.mem_nhds hw
  have hqw : Tendsto q (𝓝 w) (𝓝 (B.disc 0)) := by
    rw [← hq]
    exact (hW.contMDiffOn_snd.contMDiffAt hWn).continuousAt
  have hS : ∀ᶠ x in 𝓝 w, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ S x := by
    filter_upwards [hW.isOpen.eventually_mem hw, hqw.eventually
      (hD.localInverse_open_source.eventually_mem hD.localInverse_mem_source)] with x hx hx'
    have hx2 := hW.isOpen.mem_nhds hx
    exact (hW.contMDiffOn_fst.contMDiffAt hx2).prodMk_space
      ((hD.localInverse_contMDiffOn.contMDiffAt (hD.localInverse_open_source.mem_nhds hx')).comp x
        (hW.contMDiffOn_snd.contMDiffAt hx2))
  have hSb : Bijective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) S w) := by
    have hDl : IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ hD.localInverse (q w) := by
      rw [hq]
      exact hD.localInverse_isLocalDiffeomorphAt
    have h1 := ((hW.contMDiffOn_fst.contMDiffAt hWn).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := (hDl.mdifferentiableAt (by simp)).hasMFDerivAt.comp w
      ((hW.contMDiffOn_snd.contMDiffAt hWn).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) S w ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) τ w).prod
        ((mfderiv (𝓡 2) 𝓘(ℝ, ℂ) hD.localInverse (q w)).comp (mfderiv (𝓡 3) (𝓡 2) q w))) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact h1.prodMk h2
    rw [h3.mfderiv]
    exact (bijective_id.prodMap (hDl.mfderivToContinuousLinearEquiv (by simp)).bijective).comp
      (hW.bijective hα hlam.isSmoothForm hw)
  have hSl : IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ S w :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint hS hSb
  have hSw : S w = 0 := by
    show (τ w, hD.localInverse (q w)) = 0
    rw [hτ, hq, hD.localInverse_left_inv hD.localInverse_mem_target]
    rfl
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℝ × ℂ → M, Θ = hSl.localInverse := ⟨_, rfl⟩
  have hΘ0 : Θ 0 = w := by
    rw [hΘ, ← hSw, hSl.localInverse_left_inv hSl.localInverse_mem_target]
  have hΘs : ∀ᶠ p in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ Θ p := by
    rw [hΘ, ← hSw]
    filter_upwards [hSl.localInverse_open_source.mem_nhds hSl.localInverse_mem_source] with p hp
    exact hSl.localInverse_contMDiffOn.contMDiffAt (hSl.localInverse_open_source.mem_nhds hp)
  have hΘc : Tendsto Θ (𝓝 0) (𝓝 w) := by
    rw [← hΘ0]
    exact hΘs.self_of_nhds.continuousAt
  have hSΘ : ∀ᶠ p in 𝓝 0, S (Θ p) = p := by
    rw [hΘ, ← hSw]
    exact hSl.localInverse_eventuallyEq_right
  have hcoord : ∀ᶠ p in 𝓝 0, τ (Θ p) = p.1 ∧ q (Θ p) = B.disc p.2 := by
    filter_upwards [hSΘ, hΘc.eventually (hqw.eventually
      (hD.localInverse_open_source.eventually_mem hD.localInverse_mem_source))] with p hp hp'
    refine ⟨congrArg Prod.fst hp, ?_⟩
    rw [← hD.localInverse_right_inv hp']
    exact congrArg (fun r : ℝ × ℂ => B.disc r.2) hp
  refine ⟨Θ, ⟨hW.pos, hΘ0, hΘs, ?_⟩, hcoord⟩
  have hsq : ∀ᶠ p : ℝ × ℂ in 𝓝 0, normSq p.2 < 9 / 2 :=
    ((continuous_normSq.comp continuous_snd).tendsto (0 : ℝ × ℂ)).eventually_lt_const (by
      simp)
  filter_upwards [hcoord.eventually_nhds, hΘs, hΘc.eventually hWn, hsq] with p hp hΘp hpW hp2
  refine ⟨1, one_pos, fun v => ?_⟩
  have hx : W ∈ 𝓝 (Θ p) := hW.isOpen.mem_nhds hpW
  have hΘd := hΘp.mdifferentiableAt (n := ∞) (by simp)
  have h1 := mfderiv_comp_apply p ((hW.contMDiffOn_fst.contMDiffAt hx).mdifferentiableAt (by simp))
    hΘd v
  have h2 := mfderiv_comp_apply p ((hW.contMDiffOn_snd.contMDiffAt hx).mdifferentiableAt (by simp))
    hΘd v
  have h3 : τ ∘ Θ =ᶠ[𝓝 p] Prod.fst := hp.mono fun y hy => hy.1
  have h4 : q ∘ Θ =ᶠ[𝓝 p] B.disc ∘ Prod.snd := hp.mono fun y hy => hy.2
  have h5 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ × ℂ)) p ((B.isLocalDiffeomorphAt_disc p.2
    (by linarith)).mdifferentiableAt (by simp)) (contDiff_snd.contMDiff.mdifferentiable
      (n := ∞) (by simp) p) v
  have h6 : (mfderiv (𝓡 3) (𝓡 2) q (Θ p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Θ p v) :
      EuclideanSpace ℝ (Fin 2)) = mfderiv 𝓘(ℝ, ℂ) (𝓡 2) B.disc p.2 v.2 := by
    refine h2.symm.trans ((congrArg (fun L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L v)
      h4.mfderiv_eq).trans (h5.trans ?_))
    rw [mfderiv_eq_fderiv, fderiv_snd]
    rfl
  have h7 : lam (q (Θ p)) ![mfderiv (𝓡 3) (𝓡 2) q (Θ p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Θ p v)] =
      p.2.re * v.2.im - p.2.im * v.2.re :=
    ((congrArg (fun u : EuclideanSpace ℝ (Fin 2) => lam (q (Θ p)) ![u]) h6).trans
      (congrArg (fun y => lam y ![(mfderiv 𝓘(ℝ, ℂ) (𝓡 2) B.disc p.2 v.2 :
        EuclideanSpace ℝ (Fin 2))]) hp.self_of_nhds.2)).trans (hlam.apply_disc p.2 hp2.le v.2)
  rw [hW.apply_eq _ hpW, h7, ← h1, h3.mfderiv_eq, mfderiv_eq_fderiv, fderiv_fst, one_mul]
  rfl

variable {n : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {π : M → ℂ} {P : Type}
  [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P] [Nonempty P] {H : ℝ → M → M}
  {j : P → M} {φ : P → Y}

/-- **The slab chart at the centre of the disc is radial.** -/
theorem IsBookPage.exists_isRadialChart (hα : IsContactForm o α)
    (h : IsBookPage o π T H j B lam φ)
    (hW : B.IsSlabChart lam α C
      {x | x ∉ (T.scale (1 / 2) (by norm_num)).closedTube ∧ |seamAngle (-1) (π x)| < 1 / 4}
      (fun x => seamAngle (-1) (π x)) (pageCoord π H j φ (-1)))
    {p : P} (hp : j p = w) (hp0 : φ p = B.disc 0)
    (hpT : w ∉ (T.scale (1 / 2) (by norm_num)).closedTube) :
    ∃ Θ : ℝ × ℂ → M, IsRadialChart α w C Θ ∧
      ∀ᶠ p in 𝓝 0, seamAngle (-1) (π (Θ p)) = p.1 ∧ pageCoord π H j φ (-1) (Θ p) = B.disc p.2 := by
  have hπ : π w = -1 := by
    have h1 : w ∈ range j := ⟨p, hp⟩
    rw [h.range_page] at h1
    refine h1.resolve_left fun h2 => hpT ?_
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h2
    exact mem_iUnion.2 ⟨i, (t, 0), ⟨mem_univ _, by simp⟩, Knot.Tube.core _ i t⟩
  have hs : seamAngle (-1) (π w) = 0 := by simp [seamAngle, hπ]
  refine exists_isRadialChart_of_isSlabChart hα h.isLiouville hW ⟨hpT, ?_⟩ hs ?_
  · rw [hs]
    norm_num
  · rw [pageCoord, hs, neg_zero, h.turn_zero, ← hp, leftInverse_invFun h.injective_page, hp0]

end Page

variable [T2Space M] [CompactSpace M]

/-- **A path of radial charts** at a point is followed by a contact isotopy that fixes the point and
rests off a given neighbourhood. -/
theorem exists_isContactIsotopy_of_path (hα : IsContactForm o α) {C : ℝ} (hC : 0 < C)
    {N : ℝ × (ℝ × ℂ) → M}
    (hN : ∀ᶠ q in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ × ℂ)}),
      ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℂ)) (𝓡 3) ∞ N q)
    (hN0 : ∀ s ∈ Icc (0 : ℝ) 1, N (s, 0) = w)
    (hNα : ∀ᶠ q in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ × ℂ)}), ∃ r : ℝ, 0 < r ∧ ∀ v : ℝ × ℂ,
      α (N q) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p => N (q.1, p)) q.2 v] =
        r * (C * v.1 + (q.2.2.re * v.2.im - q.2.2.im * v.2.re)))
    {U : Set M} (hU : U ∈ 𝓝 w) :
    ∃ Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsContactIsotopy α Φ ∧ (∀ t, Φ t w = w) ∧
      (∀ t, ∀ x ∉ U, Φ t x = x) ∧ ∀ᶠ p : ℝ × ℂ in 𝓝 0, Φ 1 (N (0, p)) = N (1, p) := by
  have hslice : ∀ (s : ℝ) (p : ℝ × ℂ), ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × (ℝ × ℂ)) ∞
      (fun p : ℝ × ℂ => (s, p)) p := fun s p => (contDiff_prodMk_right s).contMDiff.contMDiffAt
  have hnear : ∀ s ∈ Icc (0 : ℝ) 1, ∀ {P : ℝ × (ℝ × ℂ) → Prop},
      (∀ᶠ q in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ × ℂ)}), P q) → ∀ᶠ p in 𝓝 0, P (s, p) := fun s hs P hP =>
    (Continuous.prodMk_right s).continuousAt.eventually
      (nhds_le_nhdsSet (show (s, (0 : ℝ × ℂ)) ∈ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ × ℂ)} from ⟨hs, rfl⟩) hP)
  have hrad : ∀ s ∈ Icc (0 : ℝ) 1, IsRadialChart α w C fun p => N (s, p) := fun s hs =>
    ⟨hC, hN0 s hs, (hnear s hs hN).mono fun p hp => hp.comp p (hslice s p), hnear s hs hNα⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hloc := fun s hs => (hrad s hs).isLocalDiffeomorphAt hα
  -- the inverse of the first chart
  set L := hloc 0 h01
  obtain ⟨G, hG⟩ : ∃ G : M → ℝ × ℂ, G = L.localInverse := ⟨_, rfl⟩
  have hLw : N (0, 0) = w := hN0 0 h01
  have hGd : IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ G w := by
    rw [hG, ← hLw]
    exact L.localInverse_isLocalDiffeomorphAt
  have hGw : G w = 0 := by
    rw [hG, ← hLw]
    exact L.localInverse_left_inv L.localInverse_mem_target
  have hNG : ∀ᶠ x in 𝓝 w, N (0, G x) = x := by
    rw [hG, ← hLw]
    exact L.localInverse_eventuallyEq_right
  have hGN : ∀ᶠ p in 𝓝 0, G (N (0, p)) = p := by
    rw [hG]
    exact L.localInverse_eventuallyEq_left
  have hGs : ∀ᶠ x in 𝓝 w, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ G x := by
    rw [hG, ← hLw]
    filter_upwards [L.localInverse_open_source.mem_nhds L.localInverse_mem_source] with x hx
    exact L.localInverse_contMDiffOn.contMDiffAt (L.localInverse_open_source.mem_nhds hx)
  have htrans : ∀ {P : ℝ × (ℝ × ℂ) → Prop} {Q : M → Prop},
      (∀ᶠ q in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ × ℂ)}), P q) → (∀ᶠ x in 𝓝 w, Q x) →
      ∀ᶠ q in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ {w}), P (q.1, G q.2) ∧ Q q.2 := fun {P Q} hP hQ => by
    refine eventually_nhdsSet_iff_forall.2 ?_
    rintro ⟨s, x⟩ ⟨hs, rfl⟩
    have h1 : ContinuousAt (fun q : ℝ × M => (q.1, G q.2)) (s, x) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (g := G) (f := Prod.snd) (x := (s, x))
        hGd.contMDiffAt.continuousAt continuousAt_snd)
    refine (h1.eventually (nhds_le_nhdsSet (show (s, G x) ∈ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ × ℂ)} from
      ⟨hs, hGw⟩) hP)).and (continuousAt_snd.eventually hQ)
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ ({w} : Set M),
      Bijective (mfderiv (𝓡 3) (𝓡 3) (fun y => N (s, G y)) x) := fun s hs x hx => by
    obtain rfl : x = w := hx
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (fun p => N (s, p)) (G x) :=
      hGw.symm ▸ hloc s hs
    exact ((hGd.comp (𝓡 3) M h1).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hNα' : ∀ᶠ q in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ {w}), ∃ r : ℝ, r ≠ 0 ∧ ∀ v : TangentSpace (𝓡 3) q.2,
      α (N (q.1, G q.2)) ![mfderiv (𝓡 3) (𝓡 3) (fun y => N (q.1, G y)) q.2 v] =
        r * α q.2 ![v] := by
    have hG0 : ∀ {P : ℝ × (ℝ × ℂ) → Prop},
        (∀ᶠ q in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ × ℂ)}), P q) → ∀ᶠ x in 𝓝 w, P (0, G x) := fun hP =>
      hGd.contMDiffAt.continuousAt.eventually (hGw.symm ▸ hnear 0 h01 hP)
    filter_upwards [htrans (hN.and hNα)
      ((hNG.eventually_nhds.and hGs).and ((hG0 hN).and (hG0 hNα)))] with q hq
    obtain ⟨⟨hs, r, hr0, hr⟩, ⟨hx, hGx⟩, h0, r₀, hr₀, hr₀'⟩ := hq
    obtain ⟨s, x⟩ := q
    have hchain : ∀ s, ContMDiffAt 𝓘(ℝ, ℝ × (ℝ × ℂ)) (𝓡 3) ∞ N (s, G x) →
        ∀ v : TangentSpace (𝓡 3) x, mfderiv (𝓡 3) (𝓡 3) (fun y => N (s, G y)) x v =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p => N (s, p)) (G x)
            (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) G x v) := fun s hs v =>
      mfderiv_comp_apply x ((hs.comp (G x) (hslice s _)).mdifferentiableAt (by simp))
        (hGx.mdifferentiableAt (by simp)) v
    refine ⟨r / r₀, (div_pos hr0 hr₀).ne', fun v => ?_⟩
    have hid : (fun y => N (0, G y)) =ᶠ[𝓝 x] id := hx
    have h1 : α (N (0, G x)) ![mfderiv (𝓡 3) (𝓡 3) (fun y => N (0, G y)) x v] = α x ![v] := by
      rw [hid.mfderiv_eq, mfderiv_id]
      exact congrArg (fun y => α y ![(v : Space3)]) hid.eq_of_nhds
    rw [hchain 0 h0] at h1
    rw [hchain s hs, ← h1]
    refine (hr (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) G x v)).trans ?_
    rw [hr₀' (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) G x v), ← mul_assoc, div_mul_cancel₀ _ hr₀.ne']
  obtain ⟨Φ, τ, hΦ, hΦU, -, hτ1, hτI, hΦF⟩ := exists_isContactIsotopy_extending_germ hα
    (F := fun q => N (q.1, G q.2)) (A := {w}) isCompact_singleton (isOpen_interior (s := U))
    ((htrans hN hGs).mono fun q hq =>
      hq.1.comp q (contMDiffAt_fst.prodMk_space (hq.2.comp q contMDiffAt_snd)))
    (by rwa [nhdsSet_singleton]) (fun s _ => injOn_singleton _ _) hd (fun s hs x hx => by
      obtain rfl : x = w := hx
      rw [hGw, hN0 s hs]
      exact mem_interior_iff_mem_nhds.2 hU) hNα'
  rw [nhdsSet_singleton] at hΦF
  refine ⟨Φ, hΦ, fun t => ?_, fun t x hx => hΦU t x fun h => hx (interior_subset h), ?_⟩
  · rw [hΦF.self_of_nhds t, hGw, hN0 _ (hτI t)]
  · have h1 : Tendsto (fun p : ℝ × ℂ => N (0, p)) (𝓝 0) (𝓝 w) := by
      have h2 := (hrad 0 h01).contMDiffAt.self_of_nhds.continuousAt.tendsto
      rwa [hLw] at h2
    filter_upwards [h1.eventually hΦF, hGN] with p hp hp'
    rw [hp 1, hτ1, hp']

/-- **Two radial charts are matched** by a contact isotopy that fixes their centre and rests off
a given neighbourhood, up to a rotation by a given angle. -/
theorem IsRadialChart.exists_isContactIsotopy (hα : IsContactForm o α) {C C' : ℝ} {Θ Θ' : ℝ × ℂ → M}
    (h : IsRadialChart α w C Θ) (h' : IsRadialChart α w C' Θ') {U : Set M} (hU : U ∈ 𝓝 w) {ζ : ℂ}
    (hζ : ‖ζ‖ = 1) :
    ∃ Φ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsContactIsotopy α Φ ∧ (∀ t, Φ t w = w) ∧
      (∀ t, ∀ x ∉ U, Φ t x = x) ∧
      ∀ᶠ p : ℝ × ℂ in 𝓝 0, Φ 1 (Θ' p) = Θ (C' / C * p.1, ζ * p.2) := by
  have L := h.isLocalDiffeomorphAt hα
  have hw : Θ 0 = w := h.apply_zero
  have hcont' : Tendsto Θ' (𝓝 0) (𝓝 w) := by
    have h1 := h'.contMDiffAt.self_of_nhds.continuousAt.tendsto
    rwa [h'.apply_zero] at h1
  -- the second chart read in the first one
  obtain ⟨k, hk, hkΘ, hk0⟩ : ∃ k : ℝ × ℂ → ℝ × ℂ, ContDiff ℝ ∞ k ∧ (∀ᶠ p in 𝓝 0, Θ (k p) = Θ' p) ∧
      k 0 = 0 := by
    have hG : ∀ᶠ x in 𝓝 w, x ∈ L.localInverse.source := by
      rw [← hw]
      exact L.localInverse_open_source.mem_nhds L.localInverse_mem_source
    obtain ⟨V, hV, hVo, h0V⟩ := eventually_nhds_iff.1 ((hcont'.eventually hG).and h'.contMDiffAt)
    obtain ⟨χ, hχ, -, hχ1, K, hK, hKV, hχ0⟩ := Manifold.exists_contDiff_eq_one_near
      (isCompact_singleton (x := (0 : ℝ × ℂ))) hVo (singleton_subset_iff.2 h0V)
    rw [nhdsSet_singleton] at hχ1
    refine ⟨fun p => χ p • L.localInverse (Θ' p), contDiff_iff_contDiffAt.2 fun p => ?_, ?_, ?_⟩
    · by_cases hp : p ∈ V
      · refine hχ.contDiffAt.smul (contMDiffAt_iff_contDiffAt.1 ?_)
        exact (L.localInverse_contMDiffOn.contMDiffAt
          (L.localInverse_open_source.mem_nhds (hV p hp).1)).comp p (hV p hp).2
      · refine (contDiffAt_const (c := (0 : ℝ × ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hp (hKV h)] with y hy
        rw [hχ0 y hy, zero_smul]
    · filter_upwards [hχ1, hVo.mem_nhds h0V] with p hp hpV
      rw [hp, one_smul, L.localInverse_right_inv (hV p hpV).1]
    · show χ 0 • L.localInverse (Θ' 0) = 0
      rw [h'.apply_zero, ← hw, L.localInverse_left_inv L.localInverse_mem_target, smul_zero]
  have hkc : Tendsto k (𝓝 0) (𝓝 0) := by
    have h1 := hk.continuous.tendsto 0
    rwa [hk0] at h1
  have hkα : ∀ᶠ p in 𝓝 0, ∃ r : ℝ, 0 < r ∧ ∀ v,
      radialForm C (k p) (fderiv ℝ k p v) = r * radialForm C' p v := by
    filter_upwards [hkΘ.eventually_nhds, h'.exists_pos,
      hkc.eventually (h.exists_pos.and h.contMDiffAt)] with p hp hp' hq
    obtain ⟨r', hr', hr''⟩ := hp'
    obtain ⟨⟨r, hr, hr₀⟩, hΘ⟩ := hq
    refine ⟨r' / r, div_pos hr' hr, fun v => ?_⟩
    have h1 : α (Θ (k p)) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p => Θ (k p)) p v] =
        r' * radialForm C' p v := by
      have h2 : (fun p => Θ (k p)) =ᶠ[𝓝 p] Θ' := hp
      rw [h2.mfderiv_eq]
      refine Eq.trans ?_ (hr'' v)
      exact congrArg (fun y => α y ![(mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Θ' p v : Space3)]) h2.eq_of_nhds
    have h2 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ × ℂ)) (I' := 𝓘(ℝ, ℝ × ℂ)) (I'' := 𝓡 3) p
      (f := k) (g := Θ) (hΘ.mdifferentiableAt (by simp))
      (hk.contMDiff.mdifferentiableAt (by simp)) v
    rw [mfderiv_eq_fderiv] at h2
    have h3 := (congrArg (fun u : Space3 => α (Θ (k p)) ![u]) h2).symm.trans h1
    rw [div_mul_eq_mul_div, eq_div_iff hr.ne', ← h3, mul_comm]
    exact (hr₀ _).symm
  obtain ⟨P, hP, hP0, hPk, hP1, hPα⟩ := exists_radial_path hk hk0 h.pos h'.pos hkα hζ
  have hPc : ∀ {Q : ℝ × ℂ → Prop}, (∀ᶠ p in 𝓝 0, Q p) →
      ∀ᶠ q in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ × ℂ)}), Q (P q) := fun hQ => by
    refine eventually_nhdsSet_iff_forall.2 ?_
    rintro ⟨s, p⟩ ⟨-, rfl⟩
    have h1 := hP.continuous.tendsto (s, (0 : ℝ × ℂ))
    rw [hP0] at h1
    exact h1.eventually hQ
  have hNα : ∀ᶠ q in 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ × ℂ)}), ∃ r : ℝ, 0 < r ∧ ∀ v : ℝ × ℂ,
      α (Θ (P q)) ![mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun p => Θ (P (q.1, p))) q.2 v] =
        r * (C' * v.1 + (q.2.2.re * v.2.im - q.2.2.im * v.2.re)) := by
    filter_upwards [hPα, hPc (h.exists_pos.and h.contMDiffAt)] with q hq hq'
    obtain ⟨r, hr, hr'⟩ := hq
    obtain ⟨⟨r₀, hr₀, hr₀'⟩, hΘ⟩ := hq'
    refine ⟨r₀ * r, mul_pos hr₀ hr, fun v => ?_⟩
    have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ × ℂ)) (I' := 𝓘(ℝ, ℝ × ℂ)) (I'' := 𝓡 3) q.2
      (f := fun p => P (q.1, p)) (g := Θ) (hΘ.mdifferentiableAt (by simp))
      ((hP.comp (contDiff_prodMk_right q.1)).contMDiff.mdifferentiableAt (by simp)) v
    rw [mfderiv_eq_fderiv] at h1
    rw [mul_assoc]
    refine Eq.trans ?_ ((hr₀' _).trans (congrArg (r₀ * ·) (hr' v)))
    exact congrArg (fun u : Space3 => α (Θ (P q)) ![u]) h1
  obtain ⟨Φ, hΦ, hΦw, hΦU, hΦN⟩ := exists_isContactIsotopy_of_path hα h'.pos
    (N := fun q => Θ (P q)) ((hPc h.contMDiffAt).mono fun q hq =>
      hq.comp q hP.contMDiff.contMDiffAt) (fun s _ => by rw [hP0, hw]) hNα hU
  refine ⟨Φ, hΦ, hΦw, hΦU, ?_⟩
  filter_upwards [hΦN, hkΘ] with p hp hp'
  rwa [hPk, hp', hP1] at hp

end FurtherProofs.ContactClass
