/-
A link of space with a meridian added, and the meridian bands adjoined in the complement.
-/
import Canon.Export.Skein.MeridianBand
import Canon.Lemmas.Manifold3.SlamDunk.HasMeridian
import Canon.Lemmas.Skein.MeridianBand

/-!
# Adding a meridian

`Knot.Link.HasMeridian L j L'` says that the link `L'` is the link `L` with a meridian of the
component `j` as a last component.  The official `Export.IsMeridianAdjoined` adjoins a meridian,
thickened to a band in a boundary torus, to a framed link of the complement.  The two agree: the
last component of `L'` runs counterclockwise along a circle of a band that is adjoined to the empty
framed link of the complement of `L`.

## Main results

* `Published3.Links.hasMeridian_iff_isMeridianAdjoined`: the agreement.
* `Published3.Links.exists_tube_slide`: the discs of a tube can be slid so that the meridian at a
  position along the component becomes the meridian at the position `0`.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Published3.Links

open Knot

variable {n : ℕ}

/-- A tube can be slid along its core, by an amount that grows with the squared distance to the
core, and stretched by the factor two. -/
theorem exists_tube_slide {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {L : Link (𝓡 3) M n}
    {o : Manifold.Orientation (𝓡 3) M} {T : Tube L} (hT : T.PreservesOrientation o) (θ : ℝ) :
    ∃ T' : Tube L, T'.PreservesOrientation o ∧
      ∀ i t w, T' i (t, w) = T i (t + θ * ‖2 * w‖ ^ 2, 2 * w) := by
  set f : ℝ × ℂ → ℝ × ℂ := fun p => (p.1 + θ * ‖2 * p.2‖ ^ 2, 2 * p.2) with hfdef
  set g : ℝ × ℂ → ℝ × ℂ := fun p => (p.1 - θ * ‖p.2‖ ^ 2, p.2 / 2)
  have hf : ContDiff ℝ ∞ f :=
    (contDiff_fst.add (contDiff_const.mul ((contDiff_const.mul contDiff_snd).norm_sq ℝ))).prodMk
      (contDiff_const.mul contDiff_snd)
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_fst.sub (contDiff_const.mul (contDiff_snd.norm_sq ℝ))).prodMk
      (contDiff_snd.div_const 2)
  have hgf : g ∘ f = id := funext fun p => Prod.ext (by simp [f, g]) (by simp [f, g])
  have hinj : ∀ p, Function.Injective (fderiv ℝ f p) := fun p => by
    have h := fderiv_comp p (hg.differentiable (by simp) (f p)) (hf.differentiable (by simp) p)
    rw [hgf, fderiv_id] at h
    intro a b hab
    have ha := congrArg (fun A => A a) h
    have hb := congrArg (fun A => A b) h
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at ha hb
    rw [ha, hb, hab]
  have hTf : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ fun p => T i (f p) := fun i =>
    (T.contMDiff_self i).comp hf.contMDiff
  let T' : Tube L :=
    { toFun := fun i p => T i (f p)
      contMDiff' := fun i => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact hTf i
      periodic' := fun i t w => by
        change T i (t + 2 * Real.pi + θ * ‖2 * w‖ ^ 2, 2 * w) = _
        rw [add_right_comm, T.periodic]
      mfderiv_injective' := fun i p => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        change Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ f) p)
        rw [mfderiv_comp p ((T.contMDiff_self i).mdifferentiableAt (by simp))
          ((hf.differentiable (by simp) p).mdifferentiableAt), mfderiv_eq_fderiv]
        exact (T.mfderiv_self_bijective i _).1.comp (hinj p)
      injective' := fun i j s t w w' h => by
        obtain ⟨rfl, hw, k, hk⟩ := T.injective h
        have hw' : w = w' := by simpa using hw
        subst hw'
        exact ⟨rfl, rfl, k, by simpa using hk⟩
      core' := fun i t => by
        rw [← T.core i t]
        exact congrArg (T i) (Prod.ext (by simp [f]) (by simp [f])) }
  refine ⟨T', (Tube.preservesOrientation_iff_forall_exists _ o).2 fun i => ⟨0, ?_⟩,
    fun i t w => rfl⟩
  have hd : HasFDerivAt f ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℂ)) 0 := by
    have h2 : HasFDerivAt (fun p : ℝ × ℂ => 2 * p.2) ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℂ) 0 :=
      (hasFDerivAt_snd.const_mul (2 : ℂ)).congr_fderiv (by ext <;> simp)
    exact ((hasFDerivAt_fst.add (h2.norm_sq.const_mul θ)).prodMk h2).congr_fderiv
      (by ext <;> simp)
  refine Manifold.Orientation.PreservesAt.comp (g := T i) (f := f) (hT i _) ?_
    ((T.contMDiff_self i).mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  rw [hd.fderiv]
  change 0 < LinearMap.det (LinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
    ((2 : ℝ) • (LinearMap.id : ℂ →ₗ[ℝ] ℂ)))
  rw [LinearMap.det_prodMap]
  simp

variable {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {j : Fin n}
  {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + 1)}

/-- **Adding a meridian, in space and in the complement.**  The link `L'` is `L` with a meridian of
the component `j` added exactly when it starts with `L` and its last component runs
counterclockwise along a meridian circle of a tube that preserves orientation, and this circle lies
in a meridian band adjoined, in the official sense, to the empty framed link of the complement. -/
theorem hasMeridian_iff_isMeridianAdjoined : L.HasMeridian j L' ↔
    (∀ i t, L' (Fin.castSucc i) t = L i t) ∧
      ∃ T : Tube L.toSphere, T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
        ∃ θ : ℝ, (∀ t : ℝ, stereoInv (L' (Fin.last n) t) = T j (θ, Complex.exp (t * Complex.I))) ∧
          ∃ U : Skein.FramedLink (𝓡 3) L.toSphere.complement,
            Export.IsMeridianAdjoined T j ∅ U ∧
              ∀ t : ℝ, stereoInv (L' (Fin.last n) t) ∈
                Subtype.val '' (U : Set L.toSphere.complement) := by
  constructor
  · rintro ⟨hL, T, hT, hm⟩
    have h3 : ∀ _ : Fin n, (0 : ℝ) ≤ 3 := fun _ => by norm_num
    have hm' : ∀ t : ℝ, stereoInv (L' (Fin.last n) t) =
        T.squash (fun _ => 3) h3 j (0, Complex.exp (t * Complex.I)) := fun t => by
      rw [hm, Tube.squash_apply, Tube.radialShrink_three_exp]
    have hπ : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
    obtain ⟨U, hU, -⟩ := Skein.FramedLink.exists_union_meridianBand (T.squash (fun _ => 3) h3) j
      one_pos hπ ∅ (by simp [Skein.FramedLink.coe_empty])
    refine ⟨hL, T.squash (fun _ => 3) h3, Tube.squash_preservesOrientation hT _ h3, 0, hm', U,
      ⟨0, 1, one_pos, hπ, by simp [Skein.FramedLink.coe_empty], by rw [zero_sub, zero_add, hU]⟩,
      fun t => ?_⟩
    rw [hU, hm']
    exact Or.inr ⟨(0, Complex.exp (t * Complex.I)), ⟨by simp, by simp⟩, rfl⟩
  · rintro ⟨hL, T, hT, θ, hm, -⟩
    obtain ⟨T', hT', h⟩ := exists_tube_slide hT θ
    refine ⟨hL, T', hT', fun t => ?_⟩
    rw [hm, h, mul_div_cancel₀ _ two_ne_zero, Complex.norm_exp_ofReal_mul_I]
    simp

end Published3.Links
