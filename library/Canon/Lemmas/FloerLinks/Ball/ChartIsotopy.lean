/-
The isotopy of the link seen along a path of charts, and its track.
-/
import Canon.Lemmas.FloerLinks.Ball.ChartStandard
import Canon.Lemmas.FloerLinks.Ball.SeenPoint
import Canon.Lemmas.Knot.Cobordism.IsotopyTrack
import Canon.Lemmas.Manifold.InverseDiffeomorph

/-!
# The isotopy along a path of charts

Along a smooth path of charts the link of a linked ball is seen as a smooth motion of links of
space: the path is a rotated projection after a smooth family of diffeomorphisms of space, whose
inverse family is smooth.

## Main results

* `FloerLinks.Ball.exists_isotopy_of_chartPath`: the isotopy, and its track.
-/

open scoped Manifold ContDiff Topology
open Module Metric Set Manifold Function

noncomputable section

namespace FloerLinks.Ball

open FoamCat

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- Euclidean space of four dimensions. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S₃ : Type := sphere (0 : E₄) 1

variable {X : BallLink}

/-- A family of links seen in the charts of a path depends smoothly on time and parameter. -/
theorem contMDiff_seen {φ : E₄ → X.space} (h : IsBallParametrization X.orientation φ)
    {c c' : LinkChart X} {q : ℝ → X.space} {χ : ℝ → E₃ → X.space}
    (hp : BallLink.IsChartPath c c' q χ)
    (K : ℝ → Knot.Link (𝓡 3) E₃ X.numComponents) (hK : ∀ t, X.IsLinkInChart (χ t) (K t))
    (i : Fin X.numComponents) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ fun p : ℝ × ℝ => K p.1 i p.2 := by
  obtain ⟨hq, hχ, hchart, -, -⟩ := hp
  obtain ⟨v, hv, hve⟩ := exists_lift h hq fun t => (hchart t).1
  obtain ⟨σ, hσ, hσe⟩ := exists_lift h hχ fun p : ℝ × E₃ =>
    ((hchart p.1).2.2.2.2.2.1.le (mem_range_self p.2)).1
  obtain ⟨γ, hγ, hγe⟩ := exists_lift h (X.link.contMDiff i) fun s =>
    X.link_subset_boundary' (mem_iUnion.2 ⟨i, s, rfl⟩)
  have hinj := (sphereEmbedding h).2.1.injective
  have hσv : ∀ p : ℝ × E₃, σ p ≠ v p.1 := fun p e =>
    ((hchart p.1).2.2.2.2.2.1.le (mem_range_self p.2)).2
      (mem_singleton_iff.2 (by rw [← hσe p, ← hve p.1, e]))
  have hγv : ∀ t s, γ s ≠ v t := fun t s e =>
    (hchart t).2.1 (mem_iUnion.2 ⟨i, s, by rw [← hγe s, ← hve t, e]⟩)
  let G : ℝ × E₃ → E₃ := fun p => seenFrom (v p.1) (σ p)
  have hslice : ∀ t, ∃ g : E₃ → E₃, IsPositiveDiffeo g ∧ ∀ x, G (t, x) = g x := fun t => by
    obtain ⟨g, hg, hge⟩ := exists_transition h (det_poleRot (v t)) (R := poleRot (v t))
      (ψ := χ t) (by rw [poleRot_pole, hve]; exact hchart t)
    refine ⟨g, hg, fun x => ?_⟩
    let y : S₃ := ⟨poleRot (v t) (Knot.stereoInv (g x) : E₄),
      mem_sphere_zero_iff_norm.2 (norm_rotated _ _)⟩
    have e : σ (t, x) = y := hinj ((hσe (t, x)).trans (hge x).symm)
    show Knot.stereoProj (Lasagna.Pole.turn (v t) (σ (t, x) : E₄)) = g x
    rw [e]
    show Knot.stereoProj (Lasagna.Pole.turn (v t)
      ((Lasagna.Pole.turn (v t)).symm (Knot.stereoInv (g x) : E₄))) = g x
    rw [LinearIsometryEquiv.apply_symm_apply, Knot.stereoProj_stereoInv]
  have hvc : ContDiff ℝ ∞ fun t => (v t : E₄) :=
    ((contMDiff_coe_sphere (n := 3) (m := ∞)).comp hv).contDiff
  have hσc : ContDiff ℝ ∞ fun p : ℝ × E₃ => (σ p : E₄) := by
    have := (contMDiff_coe_sphere (n := 3) (m := ∞)).comp hσ
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this
    exact this.contDiff
  have hGs : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.2 fun p =>
    ContDiffAt.comp (g := fun a : E₄ × E₄ => seenFrom a.1 a.2)
      (f := fun p : ℝ × E₃ => ((v p.1 : E₄), (σ p : E₄))) p
      (contDiffAt_seenFrom (mulConj_three_ne_one (hσv p)))
      ((hvc.comp contDiff_fst).prodMk hσc).contDiffAt
  let F : ℝ × E₃ → ℝ × E₃ := fun p => (p.1, G p)
  have hFs : ContDiff ℝ ∞ F := contDiff_fst.prodMk hGs
  have hFb : Bijective F := by
    refine ⟨fun a b e => ?_, fun a => ?_⟩
    · obtain ⟨g, hg, hge⟩ := hslice a.1
      have e1 : a.1 = b.1 := (congrArg Prod.fst e : (F a).1 = (F b).1)
      have e2 : G (a.1, a.2) = G (b.1, b.2) := (congrArg Prod.snd e : (F a).2 = (F b).2)
      rw [← e1, hge, hge] at e2
      exact Prod.ext e1 (hg.2.1.injective e2)
    · obtain ⟨g, hg, hge⟩ := hslice a.1
      obtain ⟨x, hx⟩ := hg.2.1.surjective a.2
      exact ⟨(a.1, x), Prod.ext rfl ((hge x).trans hx)⟩
  have hFd : ∀ p, Bijective (mfderiv 𝓘(ℝ, ℝ × E₃) 𝓘(ℝ, ℝ × E₃) F p) := fun p => by
    rw [mfderiv_eq_fderiv]
    have hfd : fderiv ℝ F p = (ContinuousLinearMap.fst ℝ ℝ E₃).prod (fderiv ℝ G p) :=
      (hasFDerivAt_fst.prodMk ((hGs.differentiable (by simp)) p).hasFDerivAt).fderiv
    have hi : Injective (fderiv ℝ F p) := by
      rw [hfd, injective_iff_map_eq_zero]
      rintro ⟨a, b⟩ hab
      obtain ⟨ha, hb⟩ := Prod.ext_iff.1 hab
      have ha' : a = 0 := ha
      subst ha'
      obtain ⟨g, hg, hge⟩ := hslice p.1
      have hgd : fderiv ℝ g p.2 b = fderiv ℝ G p ((0 : ℝ), b) := by
        have hc : HasFDerivAt (fun x => G (p.1, x))
            ((fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ ℝ E₃)) p.2 :=
          HasFDerivAt.comp (g := G) (f := fun x => (p.1, x)) p.2
            ((hGs.differentiable (by simp)) p).hasFDerivAt (hasFDerivAt_prodMk_right p.1 p.2)
        rw [show g = fun x => G (p.1, x) from funext fun x => (hge x).symm, hc.fderiv]
        rfl
      have hb0 : fderiv ℝ g p.2 b = 0 := hgd.trans hb
      have hgi : Injective (fderiv ℝ g p.2) :=
        ((fderiv ℝ g p.2 : E₃ →ₗ[ℝ] E₃).equivOfDetNeZero (hg.2.2 p.2).ne').injective
      rw [hgi (hb0.trans (map_zero _).symm)]
      rfl
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := (fderiv ℝ F p).toLinearMap)).1 hi⟩
  obtain ⟨Φ, hΦ⟩ := Manifold.exists_diffeomorph_of_bijective_mfderiv (n := ∞) (by simp)
    hFs.contMDiff hFb hFd
  let a : ℝ × ℝ → ℝ × E₃ := fun p => (p.1, seenFrom (v p.1) (γ p.2))
  have hγc : ContDiff ℝ ∞ fun s => (γ s : E₄) :=
    ((contMDiff_coe_sphere (n := 3) (m := ∞)).comp hγ).contDiff
  have ha : ContDiff ℝ ∞ a := contDiff_fst.prodMk (contDiff_iff_contDiffAt.2 fun p =>
    ContDiffAt.comp (g := fun b : E₄ × E₄ => seenFrom b.1 b.2)
      (f := fun p : ℝ × ℝ => ((v p.1 : E₄), (γ p.2 : E₄))) p
      (contDiffAt_seenFrom (mulConj_three_ne_one (hγv p.1 p.2)))
      ((hvc.comp contDiff_fst).prodMk (hγc.comp contDiff_snd)).contDiffAt)
  have hformula : ∀ p : ℝ × ℝ, K p.1 i p.2 = (Φ.symm (a p)).2 := fun p => by
    have e : σ (p.1, K p.1 i p.2) = γ p.2 :=
      hinj ((hσe _).trans (((hK p.1).2 i p.2).trans (hγe p.2).symm))
    have e' : Φ (p.1, K p.1 i p.2) = a p := by
      rw [hΦ]
      exact Prod.ext rfl (by show seenFrom (v p.1) (σ (p.1, K p.1 i p.2)) = _; rw [e])
    rw [← e', Φ.symm_apply_apply]
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Φ.symm (a p)).2 :=
    contDiff_snd.comp (Φ.symm.contMDiff.contDiff.comp ha)
  exact (hsm.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)).congr hformula

/-- **Along a path of charts the link moves by an isotopy, which has a track.** -/
theorem exists_isotopy_of_chartPath {c c' : LinkChart X} {q : ℝ → X.space}
    {χ : ℝ → E₃ → X.space} (hp : BallLink.IsChartPath c c' q χ) :
    (∃ φ : Knot.Link.Isotopy c.link c'.link, ∀ t, X.IsLinkInChart (χ t) (φ.toFun t)) ∧
      ∀ φ : Knot.Link.Isotopy c.link c'.link,
        ∃ S : Knot.LinkCobordism c.link c'.link, S.IsTrackOf φ := by
  refine ⟨?_, fun f =>
    ⟨f.track (Equiv.refl _) fun _ _ => rfl, f.isTrackOf_track _ _⟩⟩
  obtain ⟨φ, h⟩ := X.exists_parametrization'
  choose l hl hl' using fun t => exists_linkChart X (q t) (χ t) (hp.2.2.1 t)
  have hK : ∀ t, X.IsLinkInChart (χ t) (l t).link := fun t => hl' t ▸ (l t).isLinkInChart'
  have hsmooth := contMDiff_seen h hp (fun t => (l t).link) hK
  have same : ∀ t (d : LinkChart X), χ t = d.toFun → (l t).link = d.link := fun t d e =>
    Knot.Link.ext fun i s => d.isChart'.2.2.2.1
      ((e ▸ (hK t).2 i s).trans (d.isLinkInChart'.2 i s).symm)
  obtain ⟨-, -, -, ⟨ε, hε, h0⟩, ε', hε', h1⟩ := hp
  refine ⟨⟨fun t => (l t).link, hsmooth, ⟨ε, hε, fun t ht => same t c (h0 t ht).2⟩,
    ⟨ε', hε', fun t ht => (same t c' (h1 t ht).2).trans (same 1 c' (h1 1 (by linarith)).2).symm⟩,
    ?_⟩, hK⟩
  rw [same 1 c' (h1 1 (by linarith)).2]
  exact ⟨1, fun _ => id, fun i => ⟨contDiff_id, fun t => by simp, fun _ => rfl, fun _ => rfl⟩⟩

end FloerLinks.Ball
