/-
The surfaces that a map to the Hopf link describes, and their slices.
-/
import Canon.Lemmas.FurtherProofs.SingularForms.SphereMap
import Canon.Lemmas.FurtherProofs.SingularModel.HopfMapAlong
import Canon.Lemmas.FurtherProofs.SingularModel.ModelMap

/-!
# Surfaces of maps to the Hopf link, and their slices

A map of `ℝ × S³` to the Hopf link describes a smooth surface.  At a time when the map does not
move, it carries the link and the arc of that time to the Hopf link with its arc.

## Main results

* `FurtherProofs.SingularModel.IsHopfMapAlong.isSurface`: the surface.
* `FurtherProofs.SingularModel.IsHopfMapAlong.isModelMap`: the slices.
-/

open scoped Quaternion ContDiff Topology Real Manifold ComplexOrder
open Metric Filter SingularInstanton

noncomputable section

namespace FurtherProofs.SingularModel

attribute [local instance] fact_finrank_four

/-- The differential of a function on `ℝ × S³` in the frame. -/
theorem surfaceDeriv_eq_of_hasFDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ × ℍ[ℝ] → F} {D : ℝ × ℍ[ℝ] →L[ℝ] F} {p : ℝ × ℍ[ℝ]} (hg : HasFDerivAt g D p)
    (c : Fin 4 → ℝ) : surfaceDeriv (fun t x => g (t, x)) p c =
      D (c 0, ∑ k : Fin 3, c k.succ • (p.2 * imUnit k)) := by
  have h1 : deriv (fun s => g (s, p.2)) p.1 = D (1, 0) :=
    (hg.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  have h2 (k : Fin 3) : frameDeriv k (fun x => g (p.1, x)) p.2 = D (0, p.2 * imUnit k) :=
    frameDeriv_eq_of_hasFDerivAt k (hg.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2))
  have h3 : ((c 0, ∑ k : Fin 3, c k.succ • (p.2 * imUnit k)) : ℝ × ℍ[ℝ]) =
      c 0 • ((1 : ℝ), (0 : ℍ[ℝ])) + ∑ k : Fin 3, c k.succ • ((0 : ℝ), p.2 * imUnit k) := by
    ext : 1 <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [h3, map_add, map_smul, map_sum]
  simp only [map_smul, surfaceDeriv, h1, h2]

variable {S R : Set (ℝ × ℍ[ℝ])} {Ψ : ℝ × ℍ[ℝ] → ℂ × ℂ}

/-- The product of the two numbers of a map to the Hopf link is a defining function of the surface
that the map describes. -/
theorem IsHopfMapAlong.isSurfaceFunctionOn (h : IsHopfMapAlong S R Ψ) (hS : ∀ p ∈ S, ‖p.2‖ = 1) :
    IsSurfaceFunctionOn S Set.univ fun t x => (Ψ (t, x)).1 * (Ψ (t, x)).2 := by
  refine ⟨isOpen_univ, ?_, fun t x hx _ => ?_, fun p hp => ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (p.1, ‖p.2‖⁻¹ • p.2))
        {p | p.2 ≠ 0 ∧ (p.1, ‖p.2‖⁻¹ • p.2) ∈ Set.univ} := fun p hp =>
      (contDiffAt_fst.prodMk (((contDiffAt_norm ℝ hp.1).comp p contDiffAt_snd |>.inv
        (norm_ne_zero_iff.2 hp.1)).smul contDiffAt_snd)).contDiffWithinAt
    exact (h.contDiff.fst.mul h.contDiff.snd).comp_contDiffOn h1
  · rw [mul_eq_zero]
    exact (h.mem_surface_iff (t, x) hx).symm
  · have hp1 := hS p hp.1
    have hd := (h.contDiff.differentiable (by simp) p).hasFDerivAt
    have h3 (c) : surfaceDeriv (fun t x => (Ψ (t, x)).1 * (Ψ (t, x)).2) p c =
        (Ψ p).1 * surfaceDeriv (fun t x => (Ψ (t, x)).2) p c +
          (Ψ p).2 * surfaceDeriv (fun t x => (Ψ (t, x)).1) p c := by
      rw [surfaceDeriv_eq_of_hasFDerivAt (g := fun q => (Ψ q).1 * (Ψ q).2) (hd.fst.mul hd.snd),
        surfaceDeriv_eq_of_hasFDerivAt (g := fun q => (Ψ q).1) hd.fst,
        surfaceDeriv_eq_of_hasFDerivAt (g := fun q => (Ψ q).2) hd.snd]
      rfl
    intro z
    obtain h4 | h4 := (h.mem_surface_iff p hp1).1 hp.1
    · have h5 : (Ψ p).2 ≠ 0 := fun h5 => h.ne_zero p hp1 (Prod.ext h4 h5)
      obtain ⟨c, hc⟩ := h.surjective_fst p hp1 h4 (z / (Ψ p).2)
      exact ⟨c, by rw [h3, h4, zero_mul, zero_add, hc, mul_div_cancel₀ _ h5]⟩
    · have h5 : (Ψ p).1 ≠ 0 := fun h5 => h.ne_zero p hp1 (Prod.ext h5 h4)
      obtain ⟨c, hc⟩ := h.surjective_snd p hp1 h4 (z / (Ψ p).1)
      exact ⟨c, by rw [h3, h4, zero_mul, add_zero, hc, mul_div_cancel₀ _ h5]⟩

/-- A set in `ℝ × S³` which a map to the Hopf link describes is a surface. -/
theorem IsHopfMapAlong.isSurface (h : IsHopfMapAlong S R Ψ) (hS : ∀ p ∈ S, ‖p.2‖ = 1) :
    IsSurface S :=
  ⟨hS, fun _ _ _ => ⟨Set.univ, _, trivial, h.isSurfaceFunctionOn hS⟩⟩

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- At a time when the map does not move, its differential in the sphere is onto where that in
`ℝ × S³` is. -/
private theorem exists_fderiv_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hΨ : ContDiff ℝ ∞ Ψ) {t : ℝ} (ht : ∀ᶠ s in 𝓝 t, ∀ x, Ψ (s, x) = Ψ (t, x)) {x : ℍ[ℝ]}
    {T : ℂ × ℂ →L[ℝ] W} (h : Function.Surjective (surfaceDeriv (fun t x => T (Ψ (t, x))) (t, x)))
    (z : W) : ∃ v, inner ℝ x v = (0 : ℝ) ∧ fderiv ℝ (fun x => T (Ψ (t, x))) x v = z := by
  obtain ⟨c, rfl⟩ := h z
  refine ⟨∑ k : Fin 3, c k.succ • (x * imUnit k), ?_, ?_⟩
  · simp [inner_sum, inner_smul_right, InstantonKnot.inner_mul_imUnit]
  · have h1 := (hΨ.differentiable (by simp) (t, x)).hasFDerivAt
    have h2 : HasFDerivAt (fun x => T (Ψ (t, x))) _ x :=
      T.hasFDerivAt.comp x (h1.comp x (hasFDerivAt_prodMk_right t x))
    have h3 : fderiv ℝ Ψ (t, x) (1, 0) = 0 :=
      (h1.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).unique
        ((hasDerivAt_const t (Ψ (t, x))).congr_of_eventuallyEq (ht.mono fun s hs => hs x))
    rw [surfaceDeriv_eq_of_hasFDerivAt (g := fun q => T (Ψ q)) (T.hasFDerivAt.comp (t, x) h1),
      h2.fderiv]
    have h4 (v : ℍ[ℝ]) : fderiv ℝ Ψ (t, x) (0, v) = fderiv ℝ Ψ (t, x) (c 0, v) := by
      have h5 : ((c 0, v) : ℝ × ℍ[ℝ]) = c 0 • ((1 : ℝ), (0 : ℍ[ℝ])) + (0, v) := by simp
      rw [h5, map_add, map_smul, h3, smul_zero, zero_add]
    exact congrArg T (h4 _)

/-- If a function vanishes along a curve on the sphere and is a submersion there, then the velocity
of the curve spans the kernel of its differential. -/
private theorem exists_eq_smul_deriv {ζ : ℍ[ℝ] → ℂ} (hζ : ContDiff ℝ ∞ ζ)
    {c : ℝ → EuclideanSpace ℝ (Fin 4)} (hc : ContDiff ℝ ∞ c) (hn : ∀ s, ‖toQuaternion (c s)‖ = 1)
    {s : ℝ} (hc0 : deriv c s ≠ 0) (h0 : ∀ᶠ r in 𝓝 s, ζ (toQuaternion (c r)) = 0)
    (hs : IsSubmersive ζ (toQuaternion (c s))) {v : ℍ[ℝ]}
    (hv : inner ℝ (toQuaternion (c s)) v = (0 : ℝ)) (h : fderiv ℝ ζ (toQuaternion (c s)) v = 0) :
    ∃ l : ℝ, v = l • toQuaternion (deriv c s) := by
  have h1 := hasDerivAt_toQuaternion (hc.differentiable (by simp) s).hasDerivAt
  refine hs.exists_eq_smul (hn s) (fun h2 => hc0 ?_)
    (inner_deriv_eq_zero_of_norm_eq_one hn h1) ?_ hv h
  · exact Quaternion.linearIsometryEquivTuple.symm.injective (h2.trans (map_zero _).symm)
  · exact ((hζ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h1).unique
      ((hasDerivAt_const s 0).congr_of_eventuallyEq h0)

/-- At a time when it does not move, the map describes the link with the arc that are the parts of
the surface and of the sheet at this time. -/
theorem IsHopfMapAlong.isModelMap (h : IsHopfMapAlong S R Ψ) {t : ℝ}
    (ht : ∀ᶠ s in 𝓝 t, ∀ x, Ψ (s, x) = Ψ (t, x))
    (hS : ∀ x, (t, x) ∈ S ↔ (t, x) ∈ Γ.linkCylinder)
    (hR : ∀ x, (t, x) ∈ R ↔ (t, x) ∈ Γ.arcCylinder) :
    IsModelMap Γ (fun x => Ψ (t, x)) ∧ ∀ x ∈ Γ.complement, Ψ (t, x) ∈ twoCone := by
  have hΨ : ContDiff ℝ ∞ fun x => Ψ (t, x) := h.contDiff.comp (contDiff_prodMk_right t)
  have hmem : ∀ x ∈ Γ.complement, Ψ (t, x) ∈ twoCone := fun x hx =>
    h.mem_twoCone ⟨hx.1, fun h1 => hx.2 (.inl ((hS x).1 h1)), fun h1 => hx.2 (.inr ((hR x).1 h1))⟩
  refine ⟨⟨hΨ, ?_, fun x _ => .of_forall hmem, fun i θ => ?_, fun s hs => ?_⟩, hmem⟩
  · rintro _ (⟨i, θ, rfl⟩ | ⟨s, -, rfl⟩)
    exacts [h.ne_zero _ (ArcLink.norm_link i θ), h.ne_zero _ (ArcLink.norm_arc s)]
  · have h1 (s) := (h.mem_surface_iff (t, toQuaternion (Γ.link i s)) (ArcLink.norm_link i s)).1
      ((hS _).2 ⟨i, s, rfl⟩)
    have hc : ContDiff ℝ ∞ fun s => (Γ.link i s : EuclideanSpace ℝ (Fin 4)) :=
      contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp (Γ.link.contMDiff i))
    obtain ⟨T, T', hT, h2, h3, h4⟩ : ∃ T T' : ℂ × ℂ →L[ℝ] ℂ,
        (T = .snd ℝ ℂ ℂ ∧ T' = .fst ℝ ℂ ℂ ∨ T = .fst ℝ ℂ ℂ ∧ T' = .snd ℝ ℂ ℂ) ∧
          T (Ψ (t, toQuaternion (Γ.link i θ))) = 0 ∧ T' (Ψ (t, toQuaternion (Γ.link i θ))) ≠ 0 ∧
            Function.Surjective (surfaceDeriv (fun t x => T (Ψ (t, x)))
              (t, toQuaternion (Γ.link i θ))) := by
      have h2 := h.ne_zero (t, toQuaternion (Γ.link i θ)) (ArcLink.norm_link i θ)
      obtain h3 | h3 := h1 θ
      · exact ⟨_, _, .inr ⟨rfl, rfl⟩, h3, fun h4 => h2 (Prod.ext h3 h4),
          h.surjective_fst _ (ArcLink.norm_link i θ) h3⟩
      · exact ⟨_, _, .inl ⟨rfl, rfl⟩, h3, fun h4 => h2 (Prod.ext h4 h3),
          h.surjective_snd _ (ArcLink.norm_link i θ) h3⟩
    refine ⟨T, hT.imp And.left And.left, h2, fun v hv hv' => ?_⟩
    refine exists_eq_smul_deriv (ζ := fun x => T (Ψ (t, x))) (T.contDiff.comp hΨ) hc
      (fun s => ArcLink.norm_link i s) ?_ ?_ (exists_fderiv_eq h.contDiff ht h4) hv ?_
    · exact Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
        ((Γ.link.contMDiff i).mdifferentiableAt (by simp)) (Γ.link.mfderiv_ne_zero i θ)
    · have h5 : Continuous fun s => T' (Ψ (t, toQuaternion (Γ.link i s))) :=
        T'.continuous.comp (hΨ.continuous.comp (continuous_toQuaternion.comp hc.continuous))
      filter_upwards [h5.continuousAt.eventually_ne h3] with s hs
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hT
      exacts [(h1 s).resolve_left hs, (h1 s).resolve_right hs]
    · exact (congrArg (fun L : ℍ[ℝ] →L[ℝ] ℂ => L v) (T.hasFDerivAt.comp _
        (hΨ.differentiable (by simp) _).hasFDerivAt).fderiv).trans hv'
  · have h1 {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :=
      (h.mem_sheet_iff (t, toQuaternion (Γ.arcCoe r)) (ArcLink.norm_arc r)).1
        ((hR _).2 ⟨r, hr, rfl⟩)
    have hs' := Set.Ioo_subset_Icc_self hs
    have h2 : (t, toQuaternion (Γ.arcCoe s)) ∉ S := fun h2 => by
      obtain ⟨i, θ, h2⟩ := (hS _).1 h2
      exact Γ.arcCoe_ne_link hs i θ (Quaternion.linearIsometryEquivTuple.symm.injective h2)
    have h3 := not_or.1 ((h.mem_surface_iff _ (ArcLink.norm_arc s)).not.1 h2)
    have h4 {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
        imPair (Ψ (t, toQuaternion (Γ.arcCoe r))) = 0 :=
      Prod.ext (Complex.nonneg_iff.1 (h1 hr).1).2.symm (Complex.nonneg_iff.1 (h1 hr).2).2.symm
    refine ⟨⟨(Complex.pos_iff.1 ((h1 hs').1.lt_of_ne' h3.1)).1,
      (Complex.pos_iff.1 ((h1 hs').2.lt_of_ne' h3.2)).1⟩, h4 hs', fun v hv hv' => ?_⟩
    let e : (ℝ × ℝ) ≃L[ℝ] ℂ := Complex.equivRealProdCLM.symm
    have h5 (w) : fderiv ℝ (fun x => e (imPair (Ψ (t, x)))) (toQuaternion (Γ.arcCoe s)) w =
        e (fderiv ℝ (fun x => imPair (Ψ (t, x))) (toQuaternion (Γ.arcCoe s)) w) :=
      congrArg (fun L : ℍ[ℝ] →L[ℝ] ℂ => L w) (e.comp_fderiv (f := fun x => imPair (Ψ (t, x))))
    refine exists_eq_smul_deriv (e.contDiff.comp (imPair.contDiff.comp hΨ)) Γ.contDiff_arcCoe
      ArcLink.norm_arc (Γ.deriv_arcCoe_ne_zero hs') ?_ (fun z => ?_) hv ((h5 v).trans ?_)
    · filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr
      exact (congrArg e (h4 hr)).trans e.map_zero
    · obtain ⟨w, hw, hw1⟩ := exists_fderiv_eq h.contDiff ht
        (h.surjective_im _ (ArcLink.norm_arc s) ((hR _).2 ⟨s, hs', rfl⟩) h2) (e.symm z)
      exact ⟨w, hw, (h5 w).trans (hw1 ▸ e.apply_symm_apply z)⟩
    · exact (congrArg (fun L : ℍ[ℝ] →L[ℝ] ℝ × ℝ => e (L v)) (imPair.hasFDerivAt.comp _
        (hΨ.differentiable (by simp) _).hasFDerivAt).fderiv).trans
          ((congrArg e hv').trans e.map_zero)

end FurtherProofs.SingularModel
