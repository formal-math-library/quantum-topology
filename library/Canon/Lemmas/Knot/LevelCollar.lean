/-
Strip coordinates and the collar of a surface in `ℝ³ × ℝ` along its boundary knot on a level.
-/
import Canon.Lemmas.Knot.CollarCoordinates
import Canon.Lemmas.Knot.LevelChart
import Canon.Lemmas.Manifold.LocalCollar
import Canon.Lemmas.Manifold.StripCollarNormal

/-!
# The collar of a surface below a level along its boundary knot

Let `F` be a surface in `ℝ³ × ℝ` below the level `b` whose boundary is a knot `K` of `ℝ³` lifted
to the level `b`, described near the lifted knot by level charts (`Knot.IsLevelChart`).  Then a
neighbourhood of the lifted knot in `F` is a strip `[0, ε) × ℝ`, periodic in the second
variable, on which the first coordinate is the depth `b - u` below the level
(`Knot.exists_levelStripCoordinates`).  The two coordinates are the depth and the circle
parameter of a tube around `K` in `ℝ³`, read at the first component; in a level chart they are
coordinates of the surface near each point of the lifted knot
(`Manifold.exists_localCollar_of_param`), and the local coordinates fit together
(`Manifold.exists_stripCoordinates`).

If `F` carries a structure of smooth surface with boundary for which the inclusion is a smooth
domain, the strip gives a collar of the boundary on which the depth is the collar coordinate
(`Knot.exists_levelCollar`).
-/

open scoped Manifold ContDiff Topology
open Set

namespace Knot

open Manifold

/-- **Strip coordinates of a surface below a level, along its knot on the level.**  Let `F` be a
subset of `ℝ³ × ℝ` below the level `b` which contains the knot `K` of `ℝ³` lifted to the level
`b` and has a level chart at every point of the lifted knot.  Then a neighbourhood of the lifted
knot in `F` is a strip whose first coordinate is the depth `b - u` below the level: there are
`ε > 0`, an open set `U` and a map `β`, smooth on the half-open strip `[0, ε) × ℝ` and
`2π`-periodic in the second variable, such that `β (0, t) = (K t, b)`, `β` maps the strip into
`F ∩ U` with `β (s, t)` at depth `s`, two points of the strip on the same level have the same
image only if they differ by a period, and near every point of `F ∩ U` a smooth real function
`θ` gives the second coordinate: `β (b - y.2, θ y) = y`. -/
theorem exists_levelStripCoordinates {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} {b : ℝ} (hFb : ∀ x ∈ F, x.2 ≤ b)
    (hK : ∀ t, (K 0 t, b) ∈ F)
    (hchart : ∀ t, ∃ φ, IsLevelChart F b φ ∧ (K 0 t, b) ∈ φ.source) :
    ∃ (ε : ℝ) (β : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ)
      (U : Set (EuclideanSpace ℝ (Fin 3) × ℝ)), 0 < ε ∧ IsOpen U ∧
      ContDiffOn ℝ ∞ β (Ico 0 ε ×ˢ univ) ∧
      (∀ s t, β (s, t + 2 * Real.pi) = β (s, t)) ∧
      (∀ t, β (0, t) = (K 0 t, b)) ∧
      (∀ s t, 0 ≤ s → s < ε → β (s, t) ∈ F ∩ U ∧ b - (β (s, t)).2 = s) ∧
      (∀ s t t', 0 ≤ s → s < ε → β (s, t) = β (s, t') →
        ∃ m : ℤ, t - t' = m * (2 * Real.pi)) ∧
      ∀ x ∈ F ∩ U, 0 ≤ b - x.2 ∧ b - x.2 < ε ∧
        ∃ N ∈ 𝓝 x, ∃ θ : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ, ContDiffOn ℝ ∞ θ N ∧
          ∀ y ∈ F ∩ N, β (b - y.2, θ y) = y := by
  obtain ⟨T⟩ := Tube.nonempty K
  have hKs : ContDiff ℝ ∞ (K 0) := contMDiff_iff_contDiff.1 (K.contMDiff 0)
  have hloc : ∀ t₀ : ℝ, ∃ (W : Set (EuclideanSpace ℝ (Fin 3) × ℝ))
      (lam : EuclideanSpace ℝ (Fin 3) × ℝ → ℝ) (O : Set (ℝ × ℝ))
      (bb : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ),
      IsOpen W ∧ (K 0 t₀, b) ∈ W ∧ lam (K 0 t₀, b) = t₀ ∧ ContDiffOn ℝ ∞ lam W ∧
      (∀ x ∈ W, |lam x - t₀| < 1 ∧ T.angleCoordE 0 x.1 = Circle.exp (lam x)) ∧
      IsOpen O ∧ ContDiffOn ℝ ∞ bb O ∧
      (∀ q ∈ O, bb q ∈ W ∧ b - (bb q).2 = q.1 ∧ lam (bb q) = q.2 ∧ (0 ≤ q.1 → bb q ∈ F)) ∧
      ∀ x ∈ F ∩ W, (b - x.2, lam x) ∈ O ∧ bb (b - x.2, lam x) = x := by
    intro t₀
    obtain ⟨Vl, lam, hVlo, hlamV, hlam1, hlam2⟩ := T.exists_longitude 0 t₀
    obtain ⟨φ, hφ, hpφ⟩ := hchart t₀
    have hKV : ∀ t, |t - t₀| < 1 → K 0 t ∈ Vl ∧ lam (K 0 t) = t := fun t ht => by
      have h1 := hlam1 t 0 ht
      rwa [T.core 0 t] at h1
    have hKV₀ := hKV t₀ (by simp)
    -- the domain of the parametrisation of the surface by the half-plane
    set N : Set (EuclideanSpace ℝ (Fin 3) × ℝ) := φ.source ∩ Prod.fst ⁻¹' Vl with hN
    have hNo : IsOpen N := φ.open_source.inter (hVlo.preimage continuous_fst)
    have hpN : (K 0 t₀, b) ∈ N := ⟨hpφ, hKV₀.1⟩
    set T₀ : Set (EuclideanSpace ℝ (Fin 4)) := φ.target ∩ φ.symm ⁻¹' N with hT₀
    have hT₀o : IsOpen T₀ := φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hNo
    set D : Set (ℝ × ℝ) := levelPlane ⁻¹' T₀ with hD
    have hDo : IsOpen D := hT₀o.preimage levelPlane.continuous
    set a : ℝ × ℝ := ((φ (K 0 t₀, b)) 0, (φ (K 0 t₀, b)) 1) with ha
    have hpF := hφ.apply_of_mem hpφ (hK t₀)
    have hιa : levelPlane a = φ (K 0 t₀, b) := levelPlane_eq hpF.2.1 hpF.2.2
    have hpT₀ : φ (K 0 t₀, b) ∈ T₀ :=
      ⟨φ.map_source hpφ, by rw [mem_preimage, φ.left_inv hpφ]; exact hpN⟩
    have haD : a ∈ D := by
      show levelPlane a ∈ T₀
      rw [hιa]
      exact hpT₀
    have ha0 : a.1 = 0 := hφ.apply_zero_eq hpφ rfl
    have hι : ContDiffOn ℝ ∞ (fun y => φ.symm (levelPlane y)) D :=
      hφ.contDiffOn_symm.comp levelPlane.contDiff.contDiffOn fun y hy => hy.1
    have hsymmd : DifferentiableAt ℝ φ.symm (φ (K 0 t₀, b)) :=
      (hφ.contDiffOn_symm.contDiffAt (φ.open_target.mem_nhds hpT₀.1)).differentiableAt (by simp)
    have hlamd : DifferentiableAt ℝ lam (K 0 t₀) :=
      (hlamV.contDiffAt (hVlo.mem_nhds hKV₀.1)).differentiableAt (by simp)
    have he0 : levelPlane ((1 : ℝ), (0 : ℝ)) = EuclideanSpace.single (0 : Fin 4) (1 : ℝ) := by
      simp [levelPlane_apply]
    have he1 : levelPlane ((0 : ℝ), (1 : ℝ)) = EuclideanSpace.single (1 : Fin 4) (1 : ℝ) := by
      simp [levelPlane_apply]
    obtain ⟨W, O, bb, hWo, hpW, hWN, hOo, hbb, hbO, hFW⟩ :=
      exists_localCollar_of_param (F := F) (N := N) (D := D)
        (ι := fun y => φ.symm (levelPlane y)) (π := fun x => ((φ x) 0, (φ x) 1))
        (h := fun x => b - x.2) (lam := fun x => lam x.1) (a := a) hDo haD ha0 hNo hι
        (fun y hy => hy.2)
        (((EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).continuous
            |>.comp_continuousOn (φ.continuousOn.mono inter_subset_left)).prodMk
          ((EuclideanSpace.proj (1 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).continuous
            |>.comp_continuousOn (φ.continuousOn.mono inter_subset_left)))
        (fun y hy => by
          show ((φ (φ.symm (levelPlane y))) 0, (φ (φ.symm (levelPlane y))) 1) = y
          rw [φ.right_inv hy.1]
          simp)
        (fun y hy h0 => hφ.symm_mem hy.1 (by simpa using h0) (by simp) (by simp))
        (by
          rintro x ⟨hxF, hxN⟩
          have h1 := hφ.apply_of_mem hxN.1 hxF
          have hιx : levelPlane ((φ x) 0, (φ x) 1) = φ x := levelPlane_eq h1.2.1 h1.2.2
          refine ⟨?_, h1.1, ?_⟩
          · show levelPlane ((φ x) 0, (φ x) 1) ∈ T₀
            rw [hιx]
            exact ⟨φ.map_source hxN.1, by rw [mem_preimage, φ.left_inv hxN.1]; exact hxN⟩
          · show φ.symm (levelPlane ((φ x) 0, (φ x) 1)) = x
            rw [hιx, φ.left_inv hxN.1])
        (contDiffOn_const.sub (contDiff_snd.comp_contDiffOn hι))
        (hlamV.comp (contDiff_fst.comp_contDiffOn hι) fun y hy => hy.2.2)
        (fun y hy h0 => by
          show b - (φ.symm (levelPlane y)).2 = 0
          rw [hφ.snd_symm_eq hy.1 (by simpa using h0), sub_self])
        (by
          have hG : DifferentiableAt ℝ (fun z => b - (φ.symm z).2) (levelPlane a) := by
            rw [hιa]
            have h2 : DifferentiableAt ℝ (fun z => (φ.symm z).2) (φ (K 0 t₀, b)) :=
              differentiableAt_snd.comp (φ (K 0 t₀, b)) hsymmd
            exact (differentiableAt_const b).sub h2
          have h1 := (hG.hasFDerivAt.comp a levelPlane.hasFDerivAt).fderiv
          have h2 : fderiv ℝ (fun y => b - (φ.symm (levelPlane y)).2) a ((1 : ℝ), (0 : ℝ)) =
              fderiv ℝ (fun z => b - (φ.symm z).2) (levelPlane a) (levelPlane (1, 0)) :=
            DFunLike.congr_fun h1 _
          rw [h2, he0, hιa]
          exact hφ.fderiv_depth_pos hpφ rfl)
        (by
          have hL : DifferentiableAt ℝ (fun z => lam (φ.symm z).1) (levelPlane a) := by
            rw [hιa]
            have h1 : DifferentiableAt ℝ lam (φ.symm (φ (K 0 t₀, b))).1 := by
              rw [φ.left_inv hpφ]
              exact hlamd
            have h2 : DifferentiableAt ℝ (fun z => (φ.symm z).1) (φ (K 0 t₀, b)) :=
              differentiableAt_fst.comp (φ (K 0 t₀, b)) hsymmd
            exact h1.comp (φ (K 0 t₀, b)) h2
          have h1 := (hL.hasFDerivAt.comp a levelPlane.hasFDerivAt).fderiv
          have h2 : fderiv ℝ (fun y => lam (φ.symm (levelPlane y)).1) a ((0 : ℝ), (1 : ℝ)) =
              fderiv ℝ (fun z => lam (φ.symm z).1) (levelPlane a) (levelPlane (0, 1)) :=
            DFunLike.congr_fun h1 _
          rw [h2, he1, hιa]
          refine hφ.fderiv_longitude_ne_zero (c := K 0) (hKs.differentiable (by simp) t₀) hpφ
            (Filter.Eventually.of_forall hK) hlamd ?_
          filter_upwards [Ioo_mem_nhds (show t₀ - 1 < t₀ by linarith)
            (show t₀ < t₀ + 1 by linarith)] with t ht
          exact (hKV t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])).2)
    have hpW' : φ.symm (levelPlane a) ∈ W := hpW
    rw [hιa, φ.left_inv hpφ] at hpW'
    refine ⟨W, fun x => lam x.1, O, bb, hWo, hpW', hKV₀.2,
      hlamV.comp contDiffOn_fst fun x hx => (hWN hx).2, fun x hx => ?_, hOo, hbb, hbO, hFW⟩
    obtain ⟨h1, w, hw⟩ := hlam2 x.1 (hWN hx).2
    refine ⟨h1, ?_⟩
    have h2 := T.angleCoordE_apply 0 (lam x.1) w
    rwa [hw] at h2
  obtain ⟨ε, β, U, hε, hUo, hβ, hβper, hβ0, hβmem, hβinj, hβloc⟩ :=
    exists_stripCoordinates (k := fun t => (K 0 t, b)) (h := fun x => b - x.2)
      (τ := fun x => T.angleCoordE 0 x.1) ((K.contMDiff 0).continuous.prodMk continuous_const)
      (fun t => Prod.ext (K.periodic 0 t) rfl) hK (contDiff_const.sub contDiff_snd)
      (fun x hx => sub_nonneg.2 (hFb x hx)) (fun t => sub_self b)
      (fun t => by
        show T.angleCoordE 0 (K 0 t) = Circle.exp t
        rw [← T.core 0 t, T.angleCoordE_apply])
      hloc
  exact ⟨ε, β, U, hε, hUo, hβ, hβper, hβ0,
    fun s t hs hsε => ⟨(hβmem s t hs hsε).1, (hβmem s t hs hsε).2.1⟩, hβinj, hβloc⟩

/-- **The collar of a surface below a level along its boundary knot.**  Let `F` be a subset of
`ℝ³ × ℝ` below the level `b` with a structure of smooth surface with boundary for which the
inclusion is a smooth domain, and suppose that `F` contains the knot `K` of `ℝ³` lifted to the
level `b` and has a level chart at every point of the lifted knot.  Then the lifted knot has a
collar in `F` on which the depth below the level is the collar coordinate: an injective local
diffeomorphism `c` of `[0, ∞) × S¹` into `F` with `c (s, z)` at the height `b - s` for small `s`
and `c (0, e^{it}) = (K t, b)`, so that `c` maps `{0} × S¹` onto the lifted knot. -/
theorem exists_levelCollar {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set (EuclideanSpace ℝ (Fin 3) × ℝ)} {b : ℝ} [ChartedSpace (EuclideanHalfSpace 2) F]
    (hsd : IsSmoothDomain (𝓡∂ 2) (Subtype.val : F → EuclideanSpace ℝ (Fin 3) × ℝ))
    (hFb : ∀ x ∈ F, x.2 ≤ b) (hK : ∀ t, (K 0 t, b) ∈ F)
    (hchart : ∀ t, ∃ φ, IsLevelChart F b φ ∧ (K 0 t, b) ∈ φ.source) :
    ∃ c : EuclideanHalfSpace 1 × Circle → F,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c ∧ Function.Injective c ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ p : EuclideanHalfSpace 1 × Circle, p.1.1 0 < δ →
        (c p : EuclideanSpace ℝ (Fin 3) × ℝ).2 = b - p.1.1 0) ∧
      (∀ t : ℝ, (c (halfLineMk 0, Circle.exp t) : EuclideanSpace ℝ (Fin 3) × ℝ) = (K 0 t, b)) ∧
      c '' {p | p.1.1 0 = 0} = Subtype.val ⁻¹' range fun t : ℝ => (K 0 t, b) := by
  obtain ⟨ε, β, U, hε, hUo, hβ, hβper, hβ0, hβmem, hβinj, hβloc⟩ :=
    exists_levelStripCoordinates hFb hK hchart
  obtain ⟨c, hc, hci, -, hcv⟩ := hsd.exists_collar_of_strip_eq (h := fun x => b - x.2) hε hUo hβ
    hβper hβmem hβinj (contDiff_const.sub contDiff_snd) hβloc
  have hc0 : ∀ p : EuclideanHalfSpace 1 × Circle, p.1.1 0 = 0 →
      (c p : EuclideanSpace ℝ (Fin 3) × ℝ) = (K 0 (Complex.arg p.2), b) := fun p hp => by
    have h0 : halfLineCoord p.1 = 0 := hp
    rw [hcv p (by rw [h0]; positivity), h0, hβ0]
  have hKarg : ∀ t : ℝ, K 0 (Complex.arg (Circle.exp t)) = K 0 t := fun t =>
    eq_of_circleExp_eq (K.periodic 0) (Circle.exp_arg _)
  have hct : ∀ t : ℝ,
      (c (halfLineMk 0, Circle.exp t) : EuclideanSpace ℝ (Fin 3) × ℝ) = (K 0 t, b) := fun t => by
    rw [hc0 _ (halfLineCoord_mk_of_nonneg le_rfl), hKarg]
  refine ⟨c, hc, hci, ⟨ε / 4, by positivity, fun p hp => ?_⟩, hct, Subset.antisymm ?_ ?_⟩
  · have hs : halfLineCoord p.1 < ε / 4 := hp
    have hs0 := halfLineCoord_nonneg p.1
    rw [hcv p hs.le]
    have h1 := (hβmem (halfLineCoord p.1) (Complex.arg p.2) hs0 (by linarith)).2
    show (β (halfLineCoord p.1, Complex.arg p.2)).2 = b - halfLineCoord p.1
    linarith
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨Complex.arg p.2, (hc0 p hp).symm⟩
  · rintro x ⟨t, ht⟩
    exact ⟨(halfLineMk 0, Circle.exp t), halfLineCoord_mk_of_nonneg le_rfl,
      Subtype.ext ((hct t).trans ht)⟩

end Knot
