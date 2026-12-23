/-
The comparison along a path of charts depends only on the ends of the path.
-/
import Canon.Lemmas.FloerLinks.Ball.ChartIsotopy
import Canon.Lemmas.FloerLinks.Ball.ChartLoop.Functor
import Canon.Lemmas.FloerLinks.Ball.ChartLoop.IsotopySegment
import Canon.Lemmas.FloerLinks.Ball.Comparison
import Canon.Lemmas.FloerLinks.Ball.TrackInverse
import Canon.Lemmas.Analysis.SphereGeneralPosition
import Canon.Lemmas.Lasagna.DiffeoIsotopy.SphereInvariant
import Canon.Lemmas.Lasagna.DiffeoIsotopy.TurnLoops

/-!
# Independence of the path of charts

Along a path of charts the link is moved by a motion of space from its views from the moving point
left out.  If the maps of tracks do not see the point at infinity, the views contribute only
through the two ends of the path, and if they forget full turns, so does the motion.

## Main results

* `FloerLinks.Ball.exists_motion_of_chartPath`: the point and the motion of a path of charts.
* `FloerLinks.Ball.segTo_view_eq`: views from moving points with the same ends have one value.
* `FloerLinks.Ball.isPathIndependent_of_blind`: the map does not depend on the path.
-/

open scoped Manifold ContDiff
open FoamCat Knot Metric Set CategoryTheory

noncomputable section

namespace FloerLinks.Ball

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- Euclidean space of four dimensions. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S₃ : Type := sphere (0 : E₄) 1

variable {X : BallLink} {φ : E₄ → X.space} {c c' : LinkChart X}

/-- The link of a linked ball in a parametrisation is a link of the sphere. -/
theorem exists_sphereLink (h : IsBallParametrization X.orientation φ) :
    ∃ L : Link (𝓡 3) S₃ X.numComponents, ∀ i s, φ (L i s) = X.link i s := by
  choose γ hγ hγe using fun i => exists_lift h (X.link.contMDiff i) fun s =>
    X.link_subset_boundary' (mem_iUnion.2 ⟨i, s, rfl⟩)
  obtain ⟨hs, he, -⟩ := sphereEmbedding h
  refine ⟨⟨γ, hγ, fun i s => he.injective ?_, fun i s h0 => ?_, fun i j s t e => ?_⟩, hγe⟩
  · show φ (γ i (s + 2 * Real.pi)) = φ (γ i s)
    rw [hγe, hγe, X.link.periodic i s]
  · refine X.link.mfderiv_ne_zero i s ?_
    rw [show X.link i = (fun y : S₃ => φ y) ∘ γ i from funext fun u => (hγe i u).symm,
      mfderiv_comp s ((hs _).mdifferentiableAt (by simp))
        ((hγ i s).mdifferentiableAt (by simp)), h0, ContinuousLinearMap.comp_zero]
  · exact X.link.injective (by rw [← hγe, ← hγe, e])

/-- A path of charts is given by a moving point of the sphere and a motion of space after the
projections from it. -/
theorem exists_motion_of_chartPath (h : IsBallParametrization X.orientation φ) {q : ℝ → X.space}
    {χ : ℝ → E₃ → X.space} (hp : BallLink.IsChartPath c c' q χ) :
    ∃ (v : ℝ → S₃) (G : Lasagna.SpaceMotion ℝ), ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ v ∧
      (∀ t, φ (v t) = q t) ∧ (∀ t, IsPositiveDiffeo (G.toFun t)) ∧
      ∀ t x, φ (poleRot (v t) (stereoInv (G.toFun t x) : E₄)) = χ t x := by
  obtain ⟨hq, hχ, hchart, -, -⟩ := hp
  obtain ⟨v, hv, hve⟩ := exists_lift h hq fun t => (hchart t).1
  obtain ⟨σ, hσ, hσe⟩ := exists_lift h hχ fun p : ℝ × E₃ =>
    ((hchart p.1).2.2.2.2.2.1.le (mem_range_self p.2)).1
  have hσv : ∀ p : ℝ × E₃, σ p ≠ v p.1 := fun p e =>
    ((hchart p.1).2.2.2.2.2.1.le (mem_range_self p.2)).2
      (mem_singleton_iff.2 (by rw [← hσe p, ← hve p.1, e]))
  let G : ℝ → E₃ → E₃ := fun t x => seenFrom (v t) (σ (t, x))
  have hslice : ∀ t, IsPositiveDiffeo (G t) ∧
      ∀ x, φ (poleRot (v t) (stereoInv (G t x) : E₄)) = χ t x := fun t => by
    obtain ⟨g, hg, hge⟩ := exists_transition h (det_poleRot (v t)) (R := poleRot (v t))
      (ψ := χ t) (by rw [poleRot_pole, hve]; exact hchart t)
    have hG : G t = g := funext fun x => by
      let y : S₃ := ⟨poleRot (v t) (stereoInv (g x) : E₄),
        mem_sphere_zero_iff_norm.2 (norm_rotated _ _)⟩
      have e : σ (t, x) = y :=
        (sphereEmbedding h).2.1.injective ((hσe (t, x)).trans (hge x).symm)
      show stereoProj (Lasagna.Pole.turn (v t) (σ (t, x) : E₄)) = g x
      rw [e]
      show stereoProj (Lasagna.Pole.turn (v t)
        ((Lasagna.Pole.turn (v t)).symm (stereoInv (g x) : E₄))) = g x
      rw [LinearIsometryEquiv.apply_symm_apply, stereoProj_stereoInv]
    exact ⟨hG.symm ▸ hg, fun x => by rw [hG]; exact hge x⟩
  have hvc : ContDiff ℝ ∞ fun t => (v t : E₄) :=
    ((contMDiff_coe_sphere (n := 3) (m := ∞)).comp hv).contDiff
  have hσc : ContDiff ℝ ∞ fun p : ℝ × E₃ => (σ p : E₄) := by
    have := (contMDiff_coe_sphere (n := 3) (m := ∞)).comp hσ
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this
    exact this.contDiff
  have hGs : ContDiff ℝ ∞ fun p : ℝ × E₃ => G p.1 p.2 := contDiff_iff_contDiffAt.2 fun p =>
    ContDiffAt.comp (g := fun a : E₄ × E₄ => seenFrom a.1 a.2)
      (f := fun p : ℝ × E₃ => ((v p.1 : E₄), (σ p : E₄))) p
      (contDiffAt_seenFrom (mulConj_three_ne_one (hσv p)))
      ((hvc.comp contDiff_fst).prodMk hσc).contDiffAt
  exact ⟨v, ⟨G, hGs, fun t => (hslice t).1.2.1.injective,
    fun t x => ((hslice t).1.derivEquiv x).injective⟩, hv, hve, fun t => (hslice t).1,
    fun t => (hslice t).2⟩

/-- A positive diffeomorphism of space is the end of a motion from the identity. -/
theorem exists_spaceMotion_to {g : E₃ → E₃} (hg : IsPositiveDiffeo g) :
    ∃ H : Lasagna.SpaceMotion ℝ, (∀ x, H.toFun 0 x = x) ∧ ∀ x, H.toFun 1 x = g x := by
  obtain ⟨H, hH, hHd, h0, h1⟩ := exists_motion_to_id hg
  exact ⟨⟨H, hH, fun t => (hHd t).2.1.injective, fun t x => ((hHd t).derivEquiv x).injective⟩,
    fun x => congrFun (h0 0 (by norm_num)) x, fun x => congrFun (h1 1 (by norm_num)) x⟩

variable {n : ℕ} {C : Type*} [Category C] {Ψ : Link.IsotopyFunctor (𝓡 3) E₃ n C}

/-- Moving along one motion and on along another has the value of any motion with the same
end. -/
theorem segTo_motion_comp (hT : Lasagna.ForgetsTurns Ψ) (M : Link (𝓡 3) E₃ n)
    {M₁ M₂ : Link (𝓡 3) E₃ n} (H G K : Lasagna.SpaceMotion ℝ) (hH : ∀ x, H.toFun 0 x = x)
    (hK : ∀ x, K.toFun 0 x = x) (hHG : ∀ x, H.toFun 1 x = G.toFun 0 x)
    (hGK : ∀ x, G.toFun 1 x = K.toFun 1 x) (a : H.move M 1 = M₁) (a' : G.move M 0 = M₁)
    (b : G.move M 1 = M₂) (b' : K.move M 1 = M₂) :
    Ψ.segTo (H.isLinkFamily_move M) 0 1 (H.move_eq_self M hH) a ≫
        Ψ.segTo (G.isLinkFamily_move M) 0 1 a' b =
      Ψ.segTo (K.isLinkFamily_move M) 0 1 (K.move_eq_self M hK) b' := by
  let A : Lasagna.SpaceMotion (ℝ × ℝ) :=
    (H.reparam Prod.snd contDiff_snd).concat (G.reparam Prod.snd contDiff_snd) fun _ x => hHG x
  let J : Lasagna.SpaceMotion ℝ := A.reparam (fun t => ((0 : ℝ), t))
    (contDiff_const.prodMk contDiff_id)
  have hlo : ∀ s ≤ (1 : ℝ), ∀ x,
      J.toFun (s / 2) x = H.toFun (Link.Isotopy.profile s) x := fun s hs x => by
    refine (Lasagna.SpaceMotion.concat_of_le (H.reparam Prod.snd contDiff_snd)
      (G.reparam Prod.snd contDiff_snd) (fun _ x => hHG x)
      (q := ((0 : ℝ), s / 2)) (by show s / 2 ≤ 1 / 2; linarith) x).trans ?_
    show H.toFun (Link.Isotopy.profile (2 * (s / 2))) x = _
    rw [mul_div_cancel₀ _ two_ne_zero]
  have hhi : ∀ s, (0 : ℝ) ≤ s → ∀ x,
      J.toFun (1 / 2 + s / 2) x = G.toFun (Link.Isotopy.profile s) x := fun s hs x => by
    refine (Lasagna.SpaceMotion.concat_of_ge (H.reparam Prod.snd contDiff_snd)
      (G.reparam Prod.snd contDiff_snd) (fun _ x => hHG x)
      (q := ((0 : ℝ), 1 / 2 + s / 2)) (by show (1 : ℝ) / 2 ≤ 1 / 2 + s / 2; linarith) x).trans ?_
    show G.toFun (Link.Isotopy.profile (2 * (1 / 2 + s / 2) - 1)) x = _
    ring_nf
  have p0 : Link.Isotopy.profile 0 = 0 := Link.Isotopy.profile_of_le (by norm_num)
  have p1 : Link.Isotopy.profile 1 = 1 := Link.Isotopy.profile_of_ge (by norm_num)
  have hJ0 : ∀ x, J.toFun 0 x = x := fun x => by
    simpa [p0, hH] using hlo 0 zero_le_one x
  have hJ1 : ∀ x, J.toFun 1 x = K.toFun 1 x := fun x => by
    have := hhi 1 zero_le_one x
    rw [p1, hGK, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num] at this
    exact this
  have c₁ : J.move M (1 / 2) = M₁ := ((J.move_congr G M (p' := 0) fun x => by
    simpa [p0] using hhi 0 le_rfl x).trans a')
  have c₂ : J.move M 1 = M₂ := (J.move_congr K M hJ1).trans b'
  rw [← Lasagna.segTo_motion_eq hT M J K hJ0 hK hJ1 c₂ b',
    ← Ψ.segTo_comp (J.isLinkFamily_move M) (J.move_eq_self M hJ0) c₁ c₂]
  have hp := Link.Isotopy.contDiff_profile
  congr 1
  · rw [← Ψ.segTo_congr (H.isLinkFamily_move M) (H.isLinkFamily_move M)
        (a := Link.Isotopy.profile 0)
        (b := Link.Isotopy.profile 1) (a' := 0) (b' := 1) (fun s => by rw [p0, p1])
        (by rw [p0]; exact H.move_eq_self M hH) (by rw [p1]; exact a),
      ← Ψ.segTo_comp_path (H.isLinkFamily_move M) hp]
    refine (Ψ.segTo_congr_Icc _ _ (fun s hs => ?_) _ _ _ _).symm
    refine J.move_congr H M fun x => ?_
    simpa [div_eq_inv_mul, mul_comm] using hlo s hs.2 x
  · rw [← Ψ.segTo_congr (G.isLinkFamily_move M) (G.isLinkFamily_move M)
        (a := Link.Isotopy.profile 0)
        (b := Link.Isotopy.profile 1) (a' := 0) (b' := 1) (fun s => by rw [p0, p1])
        (by rw [p0]; exact a') (by rw [p1]; exact b),
      ← Ψ.segTo_comp_path (G.isLinkFamily_move M) hp]
    refine (Ψ.segTo_congr_Icc _ _ (fun s hs => ?_) _ _ _ _).symm
    refine J.move_congr G M fun x => ?_
    rw [show (0 : ℝ) + s • ((1 : ℝ) - 0) = s by simp, ← hhi s hs.1 x]
    norm_num [div_eq_inv_mul, mul_comm]

/-- An isotopy moved along by the end of a motion, with the motion at both sides. -/
theorem segTo_family_eq (hT : Lasagna.ForgetsTurns Ψ) {M M' : Link (𝓡 3) E₃ n}
    (f : Link.Isotopy M M') (h₀ : f.toFun 0 = M) (h₁ : f.toFun 1 = M')
    (G H H' : Lasagna.SpaceMotion ℝ) (hH : ∀ x, H.toFun 0 x = x) (hH' : ∀ x, H'.toFun 0 x = x)
    (hg : ∀ x, H.toFun 1 x = G.toFun 0 x) (hg' : ∀ x, G.toFun 1 x = H'.toFun 1 x)
    {A B : Link (𝓡 3) E₃ n} (a : H.move M 1 = A) (b : H'.move M' 1 = B)
    (a' : G.move (f.toFun 0) 0 = A) (b' : G.move (f.toFun 1) 1 = B) :
    Ψ.map f ≫ Ψ.segTo (H'.isLinkFamily_move M') 0 1 (H'.move_eq_self M' hH') b =
      Ψ.segTo (H.isLinkFamily_move M) 0 1 (H.move_eq_self M hH) a ≫
        Ψ.segTo (G.isLinkFamily_move_family (isLinkFamily_toFun f)) 0 1 a' b' := by
  have hf : Link.IsLinkFamily fun p : ℝ × ℝ => f.toFun p.2 :=
    (isLinkFamily_toFun f).comp contDiff_snd
  have hR := (H.reparam Prod.fst contDiff_fst).isLinkFamily_move_family hf
  have hS := (G.reparam Prod.fst contDiff_fst).isLinkFamily_move_family hf
  let D := H.move M' 1
  have r00 : (H.reparam Prod.fst contDiff_fst).move (f.toFun ((0 : ℝ), (0 : ℝ)).2)
      ((0 : ℝ), (0 : ℝ)) = M := by
    show (H.reparam Prod.fst contDiff_fst).move (f.toFun 0) _ = M
    rw [h₀]
    exact Lasagna.SpaceMotion.move_eq_self _ M hH
  have r01 : (H.reparam Prod.fst contDiff_fst).move (f.toFun ((0 : ℝ), (1 : ℝ)).2)
      ((0 : ℝ), (1 : ℝ)) = M' := by
    show (H.reparam Prod.fst contDiff_fst).move (f.toFun 1) _ = M'
    rw [h₁]
    exact Lasagna.SpaceMotion.move_eq_self _ M' hH
  have r10 : (H.reparam Prod.fst contDiff_fst).move (f.toFun ((1 : ℝ), (0 : ℝ)).2)
      ((1 : ℝ), (0 : ℝ)) = A := by
    show (H.reparam Prod.fst contDiff_fst).move (f.toFun 0) _ = A
    rw [h₀]
    exact a
  have r11 : (H.reparam Prod.fst contDiff_fst).move (f.toFun ((1 : ℝ), (1 : ℝ)).2)
      ((1 : ℝ), (1 : ℝ)) = D := by
    show (H.reparam Prod.fst contDiff_fst).move (f.toFun 1) _ = D
    rw [h₁]
    rfl
  have hHG : ∀ L : Link (𝓡 3) E₃ n, H.move L 1 = G.move L 0 := fun L => H.move_congr G L hg
  have s00 : (G.reparam Prod.fst contDiff_fst).move (f.toFun ((0 : ℝ), (0 : ℝ)).2)
      ((0 : ℝ), (0 : ℝ)) = A := a'
  have s01 : (G.reparam Prod.fst contDiff_fst).move (f.toFun ((0 : ℝ), (1 : ℝ)).2)
      ((0 : ℝ), (1 : ℝ)) = D := by
    show G.move (f.toFun 1) 0 = D
    rw [h₁, ← hHG]
  have s11 : (G.reparam Prod.fst contDiff_fst).move (f.toFun ((1 : ℝ), (1 : ℝ)).2)
      ((1 : ℝ), (1 : ℝ)) = B := b'
  have hd : G.move M' 0 = D := (hHG M').symm
  have hb : G.move M' 1 = B := by rw [← h₁]; exact b'
  rw [← segTo_motion_comp hT M' H G H' hH hH' hg hg' rfl hd hb b, map_eq_segTo f h₀ h₁,
    ← Category.assoc]
  rw [Ψ.segTo_congr (isLinkFamily_toFun f) hR (a := 0) (b := 1) (a' := ((0 : ℝ), (0 : ℝ)))
      (b' := ((0 : ℝ), (1 : ℝ))) (fun s => Link.ext fun i u => by simp [hH,
        Lasagna.SpaceMotion.reparam]) h₀ h₁ r00 r01,
    Ψ.segTo_congr (H.isLinkFamily_move M') hR (a := 0) (b := 1) (a' := ((0 : ℝ), (1 : ℝ)))
      (b' := ((1 : ℝ), (1 : ℝ))) (fun s => Link.ext fun i u => by simp [h₁,
        Lasagna.SpaceMotion.reparam]) (H.move_eq_self M' hH) rfl r01 r11,
    Ψ.segTo_comp hR r00 r01 r11, ← Ψ.segTo_comp hR r00 r10 r11,
    ← Ψ.segTo_congr (H.isLinkFamily_move M) hR (a := 0) (b := 1) (a' := ((0 : ℝ), (0 : ℝ)))
      (b' := ((1 : ℝ), (0 : ℝ))) (fun s => Link.ext fun i u => by simp [h₀,
        Lasagna.SpaceMotion.reparam]) (H.move_eq_self M hH) a r00 r10,
    Category.assoc]
  congr 1
  rw [Ψ.segTo_congr hR hS (a := ((1 : ℝ), (0 : ℝ))) (b := ((1 : ℝ), (1 : ℝ)))
      (a' := ((0 : ℝ), (0 : ℝ))) (b' := ((0 : ℝ), (1 : ℝ))) (fun s => Link.ext fun i u => by
        simp [Lasagna.SpaceMotion.reparam, hg]) r10 r11 s00 s01,
    Ψ.segTo_congr (G.isLinkFamily_move M') hS (a := 0) (b := 1) (a' := ((0 : ℝ), (1 : ℝ)))
      (b' := ((1 : ℝ), (1 : ℝ))) (fun s => Link.ext fun i u => by simp [h₁,
        Lasagna.SpaceMotion.reparam]) hd hb s01 s11,
    Ψ.segTo_comp hS s00 s01 s11]
  exact Ψ.segTo_congr hS (G.isLinkFamily_move_family (isLinkFamily_toFun f))
    (a := ((0 : ℝ), (0 : ℝ))) (b := ((1 : ℝ), (1 : ℝ))) (a' := (0 : ℝ)) (b' := (1 : ℝ))
    (fun s => Link.ext fun i u => by simp [Lasagna.SpaceMotion.reparam]) s00 s11 a' b'

/-- Views of one link of the sphere from two moving points with the same ends have one value. -/
theorem segTo_view_eq (hS : Lasagna.SphereBlind Ψ) (L : Link (𝓡 3) S₃ n) {v v' : ℝ → S₃}
    (hv : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ v) (hv' : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ v')
    (h₀ : v 0 = v' 0) (h₁ : v 1 = v' 1) {Q Q' : ℝ → Link (𝓡 3) E₃ n}
    (hQ : Link.IsLinkFamily Q) (hQ' : Link.IsLinkFamily Q')
    (e : ∀ t, (Q t).toSphere = L.rotate (Lasagna.Pole.turn (v t)))
    (e' : ∀ t, (Q' t).toSphere = L.rotate (Lasagna.Pole.turn (v' t)))
    {A B : Link (𝓡 3) E₃ n} (a : Q 0 = A) (b : Q 1 = B) (a' : Q' 0 = A) (b' : Q' 1 = B) :
    Ψ.segTo hQ 0 1 a b = Ψ.segTo hQ' 0 1 a' b' := by
  have hc : ∀ {w : ℝ → S₃}, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ w → ContDiff ℝ ∞ fun t => (w t : E₄) :=
    fun hw => ((contMDiff_coe_sphere (n := 3) (m := ∞)).comp hw).contDiff
  obtain ⟨ξ, hξ, -, hξv⟩ := GeneralPosition.exists_mem_sphere_notMem_range (F := ℝ)
    (G := fun (b : Bool) t => if b then (v t : E₄) else (v' t : E₄))
    (fun b => by cases b; exacts [((hc hv').of_le (by simp)), ((hc hv).of_le (by simp))])
    (by rw [Module.finrank_self, finrank_euclideanSpace_fin]; norm_num)
    (x := EuclideanSpace.single 3 (1 : ℝ)) (by simp) one_pos
  let ξ' : S₃ := ⟨ξ, mem_sphere_zero_iff_norm.2 hξ⟩
  have hne : ∀ t, v t ≠ ξ' ∧ v' t ≠ ξ' := fun t =>
    ⟨fun e => hξv true ⟨t, by simpa using congrArg Subtype.val e⟩,
      fun e => hξv false ⟨t, by simpa using congrArg Subtype.val e⟩⟩
  let p : E₃ → S₃ := fun a =>
    ⟨poleRot ξ' (stereoInv a : E₄), mem_sphere_zero_iff_norm.2 (norm_rotated _ _)⟩
  have hp : ∀ {y : S₃}, y ≠ ξ' → p (seenFrom ξ y) = y := fun {y} hy => by
    refine Subtype.ext ?_
    have hn : Lasagna.Pole.mulConj ξ y ≠ EuclideanSpace.single 3 1 := fun e => hy (by
      refine (Lasagna.Pole.sphereTurn_eq_pole_iff ξ' y).1 (Subtype.ext ?_)
      rw [Lasagna.Pole.coe_sphereTurn, e]
      rfl)
    obtain ⟨x, hx⟩ := exists_stereoInv_eq
      (by rw [Lasagna.Pole.norm_mulConj, hξ, norm_eq_of_mem_sphere, one_mul]) hn
    show (Lasagna.Pole.turn ξ').symm (stereoInv (seenFrom ξ y) : E₄) = y
    rw [LinearIsometryEquiv.symm_apply_eq, seenFrom, ← hx, stereoProj_stereoInv, hx]
    rfl
  let T : E₃ → E₄ ≃ₗᵢ[ℝ] E₄ := fun a => Lasagna.Pole.turn (p a)
  have hT : ContDiff ℝ ∞ fun z : E₃ × E₄ => T z.1 z.2 := by
    have h1 : ContDiff ℝ ∞ fun z : E₃ × E₄ =>
        Lasagna.Pole.mulConj (Lasagna.Pole.conj ξ) (stereoInv z.1 : E₄) :=
      Lasagna.Pole.contDiff_mulConj.comp
        (contDiff_const.prodMk (contDiff_coe_stereoInv.comp contDiff_fst))
    exact Lasagna.Pole.contDiff_mulConj.comp (h1.prodMk contDiff_snd)
  have hU : Link.IsLinkFamily fun a => L.rotate (T a) :=
    (Lasagna.isLinkFamily_rotate (P := ℝ) hT (U := fun _ => L)
      fun i => (L.contMDiff i).comp contMDiff_snd).comp (φ := fun a => (a, (0 : ℝ)))
        (contDiff_id.prodMk contDiff_const)
  have hw : ∀ {w : ℝ → S₃}, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ w → (∀ t, w t ≠ ξ') →
      ContDiff ℝ ∞ fun t => seenFrom ξ (w t) := fun {w} hw hwne =>
    contDiff_iff_contDiffAt.2 fun t => ContDiffAt.comp (g := fun a : E₄ × E₄ => seenFrom a.1 a.2)
      (f := fun t => (ξ, (w t : E₄))) t
      (contDiffAt_seenFrom (mulConj_three_ne_one (v := ξ') (hwne t)))
      (contDiff_const.prodMk (hc hw)).contDiffAt
  refine hS.segTo_eq hU hQ hQ' (hw hv fun t => (hne t).1) (hw hv' fun t => (hne t).2)
    (fun t _ => ?_) (fun t _ => ?_) ?_ ?_ a b a' b'
  · show _ = L.rotate (Lasagna.Pole.turn (p (seenFrom ξ (v t))))
    rw [hp (hne t).1, e]
  · show _ = L.rotate (Lasagna.Pole.turn (p (seenFrom ξ (v' t))))
    rw [hp (hne t).2, e']
  · show seenFrom ξ (v 0) = seenFrom ξ (v' 0)
    rw [h₀]
  · show seenFrom ξ (v 1) = seenFrom ξ (v' 1)
    rw [h₁]

variable {N : ℕ} {k : Type} [CommRing k]

/-- **The comparison does not depend on the path**, when the maps of tracks do not see the point
at infinity and forget full turns. -/
theorem isPathIndependent_of_blind (hM : HasLinkMaps N k)
    (hS : ∀ n, Lasagna.SphereBlind (linkFunctor hM n))
    (hT : ∀ n, Lasagna.ForgetsTurns (linkFunctor hM n)) : IsPathIndependent N k := by
  intro X c c' q q' χ χ' f f' S S' g hp hp' hf hf' hS₀ hS' hg
  suffices key : (linkFunctor hM _).map f = (linkFunctor hM _).map f' by
    obtain ⟨g₀, -, hu⟩ := hM.existsUnique S
    rw [show g = ((linkFunctor hM _).map f').hom by
      rw [← key, hu g hg, hu _ (isKhRMap_linkFunctor_map hM f hS₀)]]
    exact isKhRMap_linkFunctor_map hM f' hS'
  obtain ⟨φ, h⟩ := X.exists_parametrization'
  obtain ⟨L, hL⟩ := exists_sphereLink h
  obtain ⟨v, G, hv, hve, hGd, hGe⟩ := exists_motion_of_chartPath h hp
  obtain ⟨v', G', hv', hve', hGd', hGe'⟩ := exists_motion_of_chartPath h hp'
  have hinj := (sphereEmbedding h).2.1.injective
  obtain ⟨-, -, hchart, ⟨ε, hε, h0⟩, ⟨δ, hδ, h1⟩⟩ := hp
  obtain ⟨-, -, hchart', ⟨ε', hε', h0'⟩, ⟨δ', hδ', h1'⟩⟩ := hp'
  have same : ∀ {t : ℝ} {p : X.space} {ψ : E₃ → X.space}, q t = p ∧ χ t = ψ →
      q' t = p ∧ χ' t = ψ → v t = v' t ∧ ∀ x, G.toFun t x = G'.toFun t x := fun {t p ψ} ht ht' => by
    have e : v t = v' t := hinj (by
      show φ (v t) = φ (v' t)
      rw [hve, hve', ht.1, ht'.1])
    refine ⟨e, fun x => stereoInv_injective (Subtype.ext ?_)⟩
    have := (hGe t x).trans ((congrFun (ht.2.trans ht'.2.symm) x).trans (hGe' t x).symm)
    rw [e] at this
    exact (poleRot (v' t)).injective (congrArg Subtype.val (hinj (a₁ := (⟨_,
      mem_sphere_zero_iff_norm.2 (norm_rotated (poleRot (v' t)) (G.toFun t x))⟩ : S₃))
      (a₂ := (⟨_, mem_sphere_zero_iff_norm.2
        (norm_rotated (poleRot (v' t)) (G'.toFun t x))⟩ : S₃)) this))
  obtain ⟨e₀, hG₀⟩ := same (h0 0 hε) (h0' 0 hε')
  obtain ⟨e₁, hG₁⟩ := same (h1 1 (by linarith)) (h1' 1 (by linarith))
  have ends : ∀ {r : ℝ → X.space} {w : ℝ → E₃ → X.space}
      (F : Link.Isotopy c.link c'.link), (∀ t, X.IsLinkInChart (w t) (F.toFun t)) →
      (∀ t, X.IsChart (r t) (w t)) → w 0 = c.toFun → w 1 = c'.toFun →
      F.toFun 0 = c.link ∧ F.toFun 1 = c'.link := fun F hF hw hw0 hw1 =>
    ⟨link_eq_of_isLinkInChart (hw 0) (hF 0) (hw0 ▸ c.isLinkInChart'),
      link_eq_of_isLinkInChart (hw 1) (hF 1) (hw1 ▸ c'.isLinkInChart')⟩
  obtain ⟨f0, f1⟩ := ends f hf hchart (h0 0 hε).2 (h1 1 (by linarith)).2
  obtain ⟨f0', f1'⟩ := ends f' hf' hchart' (h0' 0 hε').2 (h1' 1 (by linarith)).2
  obtain ⟨H, hH, hHg⟩ := exists_spaceMotion_to (hGd 0)
  obtain ⟨H', hH', hHg'⟩ := exists_spaceMotion_to (hGd 1)
  have seen : ∀ {w : ℝ → S₃} {K : Lasagna.SpaceMotion ℝ} {r : ℝ → E₃ → X.space}
      (F : Link.Isotopy c.link c'.link), (∀ t, X.IsLinkInChart (r t) (F.toFun t)) →
      (∀ t x, φ (poleRot (w t) (stereoInv (K.toFun t x) : E₄)) = r t x) → ∀ t,
      (K.move (F.toFun t) t).toSphere = L.rotate (Lasagna.Pole.turn (w t)) := by
    intro w K r F hF hK t
    refine Link.ext fun i s => Subtype.ext ?_
    rw [Link.toSphere_apply, Link.coe_rotate_apply]
    have e := (hK t (F.toFun t i s)).trans (((hF t).2 i s).trans (hL i s).symm)
    have e' := congrArg Subtype.val (hinj (a₁ := (⟨_, mem_sphere_zero_iff_norm.2
      (norm_rotated (poleRot (w t)) (K.toFun t (F.toFun t i s)))⟩ : S₃)) (a₂ := L i s) e)
    show (stereoInv (K.toFun t (F.toFun t i s)) : E₄) = _
    rw [← e']
    exact ((Lasagna.Pole.turn (w t)).apply_symm_apply _).symm
  have b₀ : G.move (f.toFun 1) 1 = H'.move c'.link 1 := by
    rw [f1]; exact G.move_congr H' _ fun x => (hHg' x).symm
  have a₀ : G.move (f.toFun 0) 0 = H.move c.link 1 := by
    rw [f0]; exact G.move_congr H _ fun x => (hHg x).symm
  have b₀' : G'.move (f'.toFun 1) 1 = H'.move c'.link 1 := by
    rw [f1']; exact G'.move_congr H' _ fun x => ((hHg' x).trans (hG₁ x)).symm
  have a₀' : G'.move (f'.toFun 0) 0 = H.move c.link 1 := by
    rw [f0']; exact G'.move_congr H _ fun x => ((hHg x).trans (hG₀ x)).symm
  have key := segTo_family_eq (hT _) f f0 f1 G H H' hH hH' hHg (fun x => (hHg' x).symm) rfl rfl
    a₀ b₀
  have key' := segTo_family_eq (hT _) f' f0' f1' G' H H' hH hH'
    (fun x => (hHg x).trans (hG₀ x)) (fun x => ((hHg' x).trans (hG₁ x)).symm) rfl rfl a₀' b₀'
  rw [segTo_view_eq (hS _) L hv hv' e₀ e₁
    (G.isLinkFamily_move_family (isLinkFamily_toFun f))
    (G'.isLinkFamily_move_family (isLinkFamily_toFun f')) (seen f hf hGe) (seen f' hf' hGe')
    a₀ b₀ a₀' b₀', ← key'] at key
  have := congrArg (fun m => m ≫ (linkFunctor hM _).segTo (H'.isLinkFamily_move c'.link) 1 0 rfl
    (H'.move_eq_self c'.link hH')) key
  simpa [Category.assoc, Link.IsotopyFunctor.segTo_comp, Link.IsotopyFunctor.segTo_self]
    using this

end FloerLinks.Ball

end
