/-
A knot together with the boundary circles of twisted discs.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.RimTube
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Twist

/-!
# A knot with its rings

A knot that avoids the circles of sites forms a link with them.

## Main definitions

* `FurtherProofs.HaydenSundberg.ringLink`: the knot and the circles of the sites.
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

namespace FurtherProofs.HaydenSundberg

section Rim

variable {s : ℝ} (hs : 0 ≤ s)
include hs

/-- The tube about the boundary circle of the unit disc, read on the line, is smooth. -/
theorem contDiff_rimTube_exp :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => rimTube s (Circle.exp p.1, p.2) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℂ => Knot.radialShrink s p.2 :=
    Knot.contDiff_radialShrink (g := fun _ => s) contDiff_const contDiff_snd fun _ => hs
  have he : ContDiff ℝ ∞ fun p : ℝ × ℂ => Complex.exp (p.1 * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp
  exact (he.mul (Complex.ofRealCLM.contDiff.comp
    (Complex.reCLM.contDiff.comp h).exp)).prodMk (Complex.imCLM.contDiff.comp h)

/-- The differential of the tube is injective. -/
theorem injective_fderiv_rimTube_exp (p : ℝ × ℂ) :
    Injective (fderiv ℝ (fun p : ℝ × ℂ => rimTube s (Circle.exp p.1, p.2)) p) := by
  let l : ℝ × ℂ →L[ℝ] ℂ := (Complex.ofRealCLM.comp (.fst ℝ ℝ ℂ)).smulRight Complex.I +
    Complex.ofRealCLM.comp (Complex.reCLM.comp (.snd ℝ ℝ ℂ))
  have hl : ∀ v, l v = v.1 * Complex.I + v.2.re := fun v => by simp [l]
  let S : ℝ × ℂ → ℝ × ℂ := fun p => (p.1, Knot.radialShrink s p.2)
  have hS : DifferentiableAt ℝ S p := (contDiff_fst.prodMk (Knot.contDiff_radialShrink
    (g := fun _ => s) contDiff_const contDiff_snd fun _ => hs)).differentiable (by simp) p
  have hG := ((l.hasFDerivAt (x := S p)).cexp.prodMk
    (Complex.imCLM.hasFDerivAt.comp (S p) (hasFDerivAt_snd (𝕜 := ℝ)))).comp p hS.hasFDerivAt
  have he : (fun p : ℝ × ℂ => rimTube s (Circle.exp p.1, p.2)) =
      (fun q => (Complex.exp (l q), (Complex.imCLM ∘ Prod.snd) q)) ∘ S := by
    funext p
    simp [rimTube, hl, S, Complex.exp_add]
  rw [he, hG.fderiv]
  refine Injective.comp (g := ContinuousLinearMap.prod _ _) ?_
    (Knot.fderiv_prod_radialShrink_injective hs p)
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h1 : l v = 0 := (smul_eq_zero.1 (congrArg Prod.fst hv)).resolve_left (Complex.exp_ne_zero _)
  have h2 : v.2.im = 0 := congrArg Prod.snd hv
  obtain ⟨h3, h4⟩ : v.2.re = 0 ∧ v.1 = 0 := by simpa [hl, Complex.ext_iff] using h1
  exact Prod.ext h4 (Complex.ext h3 h2)

end Rim

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {r : ℕ}
  {κ : Fin r → ℂ × ℝ → N}

section Site

variable (hκ : IsTwistSites (𝓡 3) κ) (i : Fin r) {s : ℝ} (hs : 0 ≤ s)
include hκ hs

/-- The tube about the circle of a site is smooth. -/
theorem contMDiff_site_rimTube : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞
    fun p : ℝ × ℂ => κ i (rimTube s (Circle.exp p.1, p.2)) := by
  have h := (hκ.isLocalDiffeomorph i).contMDiff.comp (contDiff_rimTube_exp hs).contMDiff
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact h

/-- The differential of the tube about the circle of a site is injective. -/
theorem injective_mfderiv_site_rimTube (p : ℝ × ℂ) :
    Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3)
      (fun p : ℝ × ℂ => κ i (rimTube s (Circle.exp p.1, p.2))) p) := by
  have h := mfderiv_comp p ((hκ.isLocalDiffeomorph i).contMDiff.mdifferentiable (by simp) _)
    ((contDiff_rimTube_exp hs).contMDiff.mdifferentiable (by simp) p)
  have hi := ((hκ.isLocalDiffeomorph i
    (rimTube s (Circle.exp p.1, p.2))).mfderivToContinuousLinearEquiv (by simp)).injective
  rw [mfderiv_eq_fderiv] at h
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  intro v w e
  exact injective_fderiv_rimTube_exp hs p (hi ((DFunLike.congr_fun h v).symm.trans
    (e.trans (DFunLike.congr_fun h w))))

end Site

/-- The core of a tube with injective differential is an immersed curve. -/
theorem mfderiv_core_ne_zero {f : ℝ × ℂ → N}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f) (t : ℝ)
    (hi : Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) f (t, 0))) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => f (t, 0)) t ≠ 0 := by
  have h := (hf.mdifferentiable (by simp) (t, 0)).hasMFDerivAt.comp t
    ((hasMFDerivAt_id t).prodMk (hasMFDerivAt_const (0 : ℂ) t))
  intro h0
  have h1 := DFunLike.congr_fun (h.mfderiv.symm.trans h0) (1 : ℝ)
  have h2 := hi (h1.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.fst h2)

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The circle of a site is the core of the tube about it. -/
theorem site_circle_eq (i : Fin r) (s : ℝ) :
    (fun t => κ i (Circle.exp t, 0)) = fun t => κ i (rimTube s (Circle.exp t, 0)) :=
  funext fun t => by simp [rimTube]

variable {K : Knot.Link (𝓡 3) N 1}

/-- The link that consists of a knot and the circles of the sites, the knot first. -/
def ringLink (hκ : IsTwistSites (𝓡 3) κ) (hK : Disjoint K.carrier (twistCircles κ)) :
    Knot.Link (𝓡 3) N (r + 1) where
  isManifold := K.isManifold
  t2Space := K.t2Space
  toFun := Fin.cases (K 0) fun i t => κ i (Circle.exp t, 0)
  contMDiff' := Fin.cases (K.contMDiff 0) fun i => by
    show ContMDiff _ _ _ fun t => κ i (Circle.exp t, 0)
    rw [site_circle_eq i 0]
    exact (contMDiff_site_rimTube hκ i le_rfl).comp
      (contMDiff_id.prodMk (contMDiff_const (c := (0 : ℂ))))
  periodic' := Fin.cases (K.periodic 0) fun i t =>
    congrArg (fun a : Circle => κ i (a, 0)) (Circle.periodic_exp t)
  mfderiv_ne_zero' := Fin.cases (K.mfderiv_ne_zero 0) fun i t => by
    show mfderiv _ _ (fun t => κ i (Circle.exp t, 0)) t ≠ 0
    rw [site_circle_eq i 0]
    exact mfderiv_core_ne_zero (contMDiff_site_rimTube hκ i le_rfl) t
      (injective_mfderiv_site_rimTube hκ i le_rfl _)
  injective' := by
    have hc : ∀ i t s, K 0 s ≠ κ i (Circle.exp t, 0) := fun i t s h =>
      notMem_twistCircles hK 0 s (h ▸ mem_iUnion.2 ⟨i, _, ⟨(Circle.exp t).norm_coe, rfl⟩, rfl⟩)
    refine Fin.cases (Fin.cases (fun s t h => ⟨rfl, (K.injective h).2⟩) fun j s t h => ?_)
      fun i => Fin.cases (fun s t h => ?_) fun j s t h => ?_
    · exact absurd h (hc j t s)
    · exact absurd h.symm (hc i s t)
    · have h : κ i (Circle.exp s, 0) = κ j (Circle.exp t, 0) := h
      obtain rfl : i = j := by
        by_contra hij
        exact disjoint_left.1 (hκ.disjoint hij)
          ⟨_, twistCircle_subset ⟨(Circle.exp s).norm_coe, rfl⟩, rfl⟩
          ⟨_, twistCircle_subset ⟨(Circle.exp t).norm_coe, rfl⟩, h.symm⟩
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.ext (congrArg Prod.fst (hκ.injective i h)))
      exact ⟨rfl, m, by linarith⟩

variable (hκ : IsTwistSites (𝓡 3) κ) (hK : Disjoint K.carrier (twistCircles κ))

@[simp] theorem ringLink_zero (t : ℝ) : ringLink hκ hK 0 t = K 0 t := rfl

@[simp] theorem ringLink_succ (i : Fin r) (t : ℝ) :
    ringLink hκ hK i.succ t = κ i (Circle.exp t, 0) := rfl

/-- The points of the knot and of the circles. -/
theorem carrier_ringLink : (ringLink hκ hK).carrier = K.carrier ∪ twistCircles κ := by
  ext x
  have hk : x ∈ K.carrier ↔ ∃ t, K 0 t = x := by simp [Knot.Link.carrier]
  rw [mem_union, hk]
  simp only [Knot.Link.carrier, twistCircles, mem_iUnion, mem_range, Fin.exists_fin_succ,
    ringLink_zero, ringLink_succ]
  refine or_congr_right (exists_congr fun i => ⟨?_, ?_⟩)
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨(Circle.exp t).norm_coe, rfl⟩, rfl⟩
  · rintro ⟨⟨w, _⟩, ⟨hw, rfl⟩, rfl⟩
    obtain ⟨t, ht⟩ := Circle.exp_surjective ⟨w, mem_sphere_zero_iff_norm.2 hw⟩
    exact ⟨t, by rw [ht]⟩

end FurtherProofs.HaydenSundberg

end
