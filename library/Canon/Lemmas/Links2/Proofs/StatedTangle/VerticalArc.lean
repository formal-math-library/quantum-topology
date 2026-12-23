/-
Vertical arcs as framed curves and as bands.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.CoreBands
import Canon.Lemmas.QuantumTrace.SquareArc
import Canon.Lemmas.Skein.BigonWallExchange.ThinGerm
import Canon.Other.Proofs.Skein.QuantumTrace.Axioms

/-!
# Vertical arcs as framed curves and as bands

A vertical arc is a tangle with one component, an arc over an embedded arc of the surface with the
framing vertical and upwards everywhere.  `Canon.Skein.Tangle.IsVerticalArc` says this for framed
curves in `F × (0, 1)`, and `Skein.StatedSurfaceTangle.IsVerticalArc` for the points of bands in
`F × ℝ`, with the end points and their states.  The two notions correspond under the relation of
framed curves and bands.  The bands may touch the boundary of the surface at their ends, where the
framed curves have to be transversal to it: for this reason a band is first pushed inwards.

## Main results

* `Published2.Links.StatedTangle.exists_isBandsOf_isVerticalArc`: a vertical band runs along every
  vertical framed arc.
* `Published2.Links.StatedTangle.exists_represents_isVerticalArc`: every vertical band is
  represented by a vertical framed arc.
-/

noncomputable section

open Set Manifold Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

section Band

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The velocity across a band whose cross segments are vertical. -/
theorem bandAcross_of_vertical {f : ℝ × ℝ → F × ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ f (Icc 0 1 ×ˢ univ)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : ∀ s, (f (t, s)).1 = (f (t, 0)).1) :
    bandAcross f (t, 0) = (0, deriv (fun s => (f (t, s)).2) 0) := by
  unfold bandAcross
  rw [mfderivWithin_bandRect_eq_strip]
  exact mfderivWithin_strip_apply_zero_one_of_vertical ht
    ((hf _ ⟨ht, mem_univ _⟩).mdifferentiableWithinAt (by simp)) h

/-- The velocity of an arc lies over the velocity of its projection to the surface. -/
theorem arcVelocity_fst {c : ℝ → F × ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hc : MDifferentiableWithinAt 𝓘(ℝ) thickeningModel c (Icc 0 1) t) :
    (arcVelocity c t).1 = mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (fun u => (c u).1) (Icc 0 1) t (1 : ℝ) :=
  (DFunLike.congr_fun (((hasMFDerivAt_fst (c t)).comp_hasMFDerivWithinAt t
    hc.hasMFDerivWithinAt).mfderivWithin
      (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt) (1 : ℝ)).symm

/-- Two vertical vectors are dependent. -/
theorem not_linearIndependent_of_vertical {u v : Vec3} (hu : u.1 = 0) (hv : v.1 = 0) :
    ¬LinearIndependent ℝ ![u, v] := fun h => by
  have h1 := LinearIndependent.pair_iff.1 h v.2 (-u.2) (by
    ext <;> simp [hu, hv, mul_comm])
  exact h.ne_zero 0 (Prod.ext hu (neg_eq_zero.1 h1.2))

omit [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- Two points are different components of the set of the two. -/
theorem connectedComponentIn_pair_ne [T1Space F] {x y : F} (h : x ≠ y) :
    connectedComponentIn {x, y} x ≠ connectedComponentIn {x, y} y := fun e =>
  (isPreconnected_connectedComponentIn.infinite_of_nontrivial
    ⟨x, mem_connectedComponentIn (by simp), y, e ▸ mem_connectedComponentIn (by simp), h⟩)
    ((toFinite {x, y}).subset (connectedComponentIn_subset _ _))

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- **A vertical arc is pushed to one which enters the surface transversally.**  The pushed band
still consists of vertical segments over an embedded arc, with the same heights and the same
ends. -/
theorem exists_entersAcross_vertical [T2Space F] {a : ℝ × ℝ → F × ℝ}
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (fun i : Fin 0 => i.elim0) fun _ : Fin 1 => a)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, (a (t, s)).1 = (a (t, 0)).1)
    (hinj : InjOn (fun t => (a (t, 0)).1) (Icc 0 1)) :
    ∃ A : ℝ → Fin 1 → ℝ × ℝ → F × ℝ, A 0 = clampArc (fun _ => a) ∧
      IsTangleGermFamily (𝓡∂ 2) ((𝓡∂ 2).boundary F) (fun _ (i : Fin 0) => i.elim0) A ∧
      EntersAcross (A 1) ∧ InjOn (fun t => (A 1 0 (t, 0)).1) (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ s, (A 1 0 (t, s)).1 = (A 1 0 (t, 0)).1) ∧
      (∀ p, (A 1 0 p).2 = (a (p.1, bandClamp p.2)).2) ∧
      ∀ b, A 1 0 (endTime b, 0) = a (endTime b, 0) := by
  set γ : ℝ → F := fun t => (a (t, 0)).1 with hγ
  have hg := h.isTangleGerm_clampArc
  have hrect : ∀ t ∈ Icc (0 : ℝ) 1, ((t, 0) : ℝ × ℝ) ∈ bandRect := fun t ht =>
    ⟨ht, by norm_num, zero_le_one⟩
  have hcore : ContMDiffOn 𝓘(ℝ) thickeningModel ∞ (fun t => a (t, 0)) (Icc 0 1) :=
    (h.1.2.1 0).comp (f := fun t : ℝ => (t, (0 : ℝ)))
      (contMDiff_iff_contDiff.2 (by fun_prop)).contMDiffOn hrect
  have hsm : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1) := contMDiff_fst.comp_contMDiffOn hcore
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, (clampArc (fun _ : Fin 1 => a) 0 (t, s)).1 = γ t :=
    fun t ht s => hv t ht _ (bandClamp_mem_Icc s)
  have hγ' : ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ) (𝓡∂ 2) γ (Icc 0 1) t ≠ 0 := by
    intro t ht h0
    have e : bandAcross (clampArc (fun _ : Fin 1 => a) 0) (t, 0) = bandAcross a (t, 0) :=
      DFunLike.congr_fun (mfderivWithin_clampArc (fun _ : Fin 1 => a) 0 t) ((0 : ℝ), (1 : ℝ))
    refine not_linearIndependent_of_vertical (u := bandVel a (t, 0)) (v := bandAcross a (t, 0))
      ?_ ?_ (linearIndependent_pair_of_injective (v := (1, 0)) (w := (0, 1))
        (h.1.2.2.1 0 _ (hrect t ht)) (by simp))
    · rw [← arcVelocity_core (h.1.2.1 0) ht, arcVelocity_fst ht
        ((hcore t ht).mdifferentiableWithinAt (by simp))]
      exact DFunLike.congr_fun h0 (1 : ℝ)
    · rw [← e, bandAcross_of_vertical (hg.contMDiffOn 0) ht
        fun s => (hseg t ht s).trans (hseg t ht 0).symm]
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, (γ t ∈ (𝓡∂ 2).boundary F ↔ t = 0 ∨ t = 1) := fun t ht => by
    rw [← h.1.2.2.2.2.1 0 (t, 0) (hrect t ht)]
    exact (TangleStack.mem_boundary_prod_real_iff (p := a (t, 0))).symm
  have hne : γ 0 ≠ γ 1 := fun e => zero_ne_one
    (hinj (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) e)
  have hflat := (isTangleParam_verticalArc (X := {γ 0, γ 1}) (η := fun _ => 0) (r := 1)
    (fun i : Fin 0 => i.elim0) hsm hγ' contDiffOn_const one_pos hinj hbd (by simp) (by simp)
    fun e => absurd e (connectedComponentIn_pair_ne hne)).isTangleGerm_clampArc
  obtain ⟨V, Ψ, -, hKV, hΨ⟩ := exists_isInwardPush_of_isCompact (n := 2)
    (toFinite {γ 0, γ 1}).isCompact
  obtain ⟨κ₁, hκ₁, h₁⟩ := exists_pos_forall_isTangleGerm_pushBand hΨ.contMDiff hΨ.zero
    hΨ.isInteriorPoint hg.isTangleGermFamily_const
  obtain ⟨κ₂, hκ₂, h₂⟩ := exists_pos_forall_isTangleGerm_pushBand hΨ.contMDiff hΨ.zero
    hΨ.isInteriorPoint hflat.isTangleGermFamily_const
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  set κ := min κ₁ κ₂ with hκdef
  have hκ : 0 < κ := lt_min hκ₁ hκ₂
  have hκ1 : |κ * 1| = κ := by rw [mul_one, abs_of_pos hκ]
  refine ⟨fun u j => pushBand Ψ (κ * u) (clampArc (fun _ => a) j), ?_, ⟨fun i => i.elim0,
    fun j => ?_, fun u hu => h₁ _ ?_ 0 h0I⟩, ?_, fun t ht t' ht' e => ?_, fun t ht s => ?_,
    fun _ => rfl, fun b => ?_⟩
  · funext j
    show pushBand Ψ (κ * 0) _ = _
    rw [mul_zero, pushBand_zero hΨ.zero]
  · have hT : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => pushTime (κ * x.1) x.2.1 := by
      unfold pushTime
      fun_prop
    have hA : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞
        (fun x : ℝ × ℝ × ℝ => clampArc (fun _ : Fin 1 => a) j x.2)
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
      (hg.contMDiffOn j).comp contDiff_snd.contMDiff.contMDiffOn fun x hx => hx.2
    exact contMDiffOn_timedPush hΨ.contMDiff (T := fun x p => pushTime (κ * x.1) p.1)
      hT.contDiffOn (fun x hx => pushTime_nonneg _ hx.2.1) hA
  · rw [abs_mul, abs_of_pos hκ, abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_right hκ.le hu.2).trans (min_le_left _ _)
  · refine entersAcross_pushBand hΨ.contMDiff hΨ.zero hg (fun j b => hΨ.normalSpeed_pos _
      (hg.end_vertical j _ (endTime_mem_pair b) 0).2 (hKV ?_)) (.inl (by simpa using hκ.ne'))
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [hseg _ (endTime_mem_Icc b)]
    cases b <;> simp [endTime]
  · have hp : ∀ u ∈ Icc (0 : ℝ) 1, (pushBand Ψ (κ * 1) (clampArc (fun _ : Fin 1 => a) 0) (u, 0)).1 =
        Ψ (halfLineMk (pushTime (κ * 1) u), γ u) := fun u hu =>
      congrArg (fun x => Ψ (halfLineMk (pushTime (κ * 1) u), x)) (hseg u hu 0)
    exact ((h₂ _ (hκ1.trans_le (min_le_right _ _)) 0 h0I).arc_injective 0 0 t ht t' ht'
      (Prod.ext ((hp t ht).symm.trans (e.trans (hp t' ht'))) rfl)).2
  · exact congrArg (fun x => Ψ (halfLineMk (pushTime (κ * 1) t), x))
      ((hseg t ht s).trans (hseg t ht 0).symm)
  · exact (timedPush_of_eq_zero hΨ.zero _ (pushTime_end _ (endTime_mem_pair b))).trans
      (clampArc_zero _ _ _)

end Band

variable {S : MarkedSurface}

/-- **A vertical band runs along every vertical framed arc**, with the same end points and the same
states. -/
theorem exists_isBandsOf_isVerticalArc {α : Canon.Skein.StatedTangle S.punctured}
    (h : α.toTangle.IsVerticalArc) (i : Fin α.numArcs) :
    ∃ T : StatedSurfaceTangle (𝓡∂ 2) S.punctured, IsBandsOf α T ∧
      T.IsVerticalArc (α.arc i 0).proj (α.arc i 1).proj (α.state (i, false))
        (α.state (i, true)) := by
  obtain ⟨⟨n, m, loop, arc, hα⟩, σ⟩ := α
  obtain ⟨h0, h1, hv⟩ := h
  dsimp only at h0 h1 hv i
  subst h0 h1
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain ⟨hinj, hvert⟩ := hv 0
  set γ : ℝ → S.punctured := fun t => (arc 0 t).proj.1 with hγ
  set η : ℝ → ℝ := fun t => (arc 0 t).proj.2 with hη
  have hproj := (Bundle.contMDiff_proj (IB := thickeningModel)
    (TangentSpace thickeningModel : S.punctured × ℝ → Type _)).comp_contMDiffOn (hα.smooth 0)
  have hsm : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ γ (Icc 0 1) := contMDiff_fst.comp_contMDiffOn hproj
  have hsη : ContDiffOn ℝ ∞ η (Icc 0 1) := (contMDiff_snd.comp_contMDiffOn hproj).contDiffOn
  have hbd : ∀ b, (arc 0 (endTime b)).proj.1 ∈ (𝓡∂ 2).boundary S.punctured := hα.end_boundary 0
  -- the curve of the surface is immersed
  have hγ' : ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ) (𝓡∂ 2) γ (Icc 0 1) t ≠ 0 := by
    intro t ht h0
    obtain ⟨c, -, e⟩ := hvert t ht
    exact not_linearIndependent_of_vertical
      ((arcVelocity_fst ht ((hproj t ht).mdifferentiableWithinAt (by simp))).trans
        (DFunLike.congr_fun h0 (1 : ℝ))) (congrArg Prod.fst e) (hα.independent 0 t ht)
  -- the width of the band
  obtain ⟨r, hr, hr'⟩ : ∃ r > 0, η 0 ≠ η 1 → 2 * r < |η 0 - η 1| := by
    by_cases he : η 0 = η 1
    · exact ⟨1, one_pos, fun h => absurd he h⟩
    · have := abs_pos.2 (sub_ne_zero.2 he)
      exact ⟨|η 0 - η 1| / 4, by positivity, fun _ => by linarith⟩
  have hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S.punctured) (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand γ η r) := by
    refine isTangleParam_verticalArc _ hsm hγ' hsη hr hinj (fun t ht => ⟨fun hb => ?_, ?_⟩)
      (hbd false) (hbd true) fun hc => hr' (hα.heights_ne (0, false) (0, true) (by simp) ?_)
    · by_contra hc
      push Not at hc
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hα.arc_interior 0 t
        ⟨lt_of_le_of_ne ht.1 hc.1.symm, lt_of_le_of_ne ht.2 hc.2⟩) hb
    · rintro (rfl | rfl)
      exacts [hbd false, hbd true]
    · show γ 1 ∈ connectedComponentIn _ (γ 0)
      rw [hc]
      exact mem_connectedComponentIn (hbd true)
  have hstrip : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (verticalBand γ η r)
      (Icc 0 1 ×ˢ univ) :=
    contMDiffOn_curve_height (D := Icc 0 1) (ζ := fun p => η p.1 + r * p.2) (fun p hp => hp.1) hsm
      ((hsη.comp (t := Icc 0 1) contDiff_fst.contDiffOn fun p hp => hp.1).add
        (contDiff_const.mul contDiff_snd).contDiffOn)
  refine ⟨arcTangle hp (σ (0, false)) (σ (0, true)), ⟨_, _, hp, ?_, fun i => i.elim0,
    fun j t ht => ?_⟩, isVerticalArc_arcTangle_verticalBand hr hp hinj _ _⟩
  · have e : (fun (j : Fin 1) b => σ (j, b)) =
        fun _ b => bif b then σ (0, true) else σ (0, false) := by
      funext j b
      obtain rfl : j = 0 := Subsingleton.elim _ _
      cases b <;> rfl
    rw [e]
    rfl
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    obtain ⟨c, hc, e⟩ := hvert t ht
    refine follows_of_smul (div_pos hc hr) (Prod.ext rfl (by simp [hη])) ?_
      (linearIndependent_pair_of_injective (v := (1, 0)) (w := (0, 1))
        (hp.1.2.2.1 0 (t, 0) ⟨ht, by norm_num, zero_le_one⟩) (by simp))
    show (arc 0 t).vector = (c / r) • bandAcross (verticalBand γ η r) (t, 0)
    rw [e, bandAcross_of_vertical hstrip ht fun _ => rfl]
    ext <;> simp [verticalBand, hr.ne']

/-- **Every vertical band is represented by a vertical framed arc**, with the same states and with
the same end points after the change of height `h ↦ sigmoid h`. -/
theorem exists_represents_isVerticalArc {T : StatedSurfaceTangle (𝓡∂ 2) S.punctured}
    {p₁ p₂ : S.punctured × ℝ} {ε₁ ε₂ : ℤˣ} (h : T.IsVerticalArc p₁ p₂ ε₁ ε₂) :
    ∃ (α : Canon.Skein.StatedTangle S.punctured) (i : Fin α.numArcs), α.toTangle.IsVerticalArc ∧
      Represents α T ∧ (α.arc i 0).proj = squashMap p₁ ∧ (α.arc i 1).proj = squashMap p₂ ∧
      α.state (i, false) = ε₁ ∧ α.state (i, true) = ε₂ := by
  obtain ⟨a, hp, hT, hv, hmono, hinj, rfl, rfl⟩ := h
  obtain ⟨A, hA0, hG, hent, hinj', hv', hheight, hends⟩ := exists_entersAcross_vertical hp hv hinj
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set σ : Fin 1 → Bool → ℤˣ := fun _ b => bif b then ε₂ else ε₁ with hσ
  obtain ⟨w₀, hw₀, hthin⟩ := hG.thinIsotopic (L := ℤˣ)
  obtain ⟨w₁, hw₁, hpar⟩ := hG.exists_pos_forall_isTangleParam_thinBand
  obtain ⟨w, hw, hww₀, hww₁, hw2⟩ : ∃ w > 0, w ≤ w₀ ∧ w ≤ w₁ ∧ w ≤ 1 / 2 :=
    ⟨min w₀ (min w₁ (1 / 2)), lt_min hw₀ (lt_min hw₁ (by norm_num)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨hp₀, i₀⟩ := hp.exists_isotopicB_thinBand_clampArc σ hT hw hw2
  have hp₁ := hpar 1 h1I w hw hww₁
  have i₁ := hthin w hw hww₀ σ (Skein.StatedTangle.ofParam hp₀ σ) (Skein.StatedTangle.ofParam hp₁ σ)
    (by rw [hA0]; rfl) rfl
  have hg := (hG.isTangleGerm h1I).thinBand hw
  have hcore : ∀ j t, thinBand w (A 1) j (t, 0) = A 1 j (t, 0) := fun j t => by
    rw [thinBand_apply, mul_zero]
  have hvel : EntersAcross (thinBand w (A 1)) := fun j b => by
    have e : bandVel (thinBand w (A 1) j) (endTime b, 0) = bandVel (A 1 j) (endTime b, 0) := by
      rw [← arcVelocity_core (contMDiffOn_bandRect hg j) (endTime_mem_Icc b),
        ← arcVelocity_core (contMDiffOn_bandRect (hG.isTangleGerm h1I) j) (endTime_mem_Icc b)]
      simp only [hcore]
    rw [e]
    exact hent j b
  have ht := isTallTangle_core hg hvel
  have hvert : ∀ t ∈ Icc (0 : ℝ) 1, ∃ d > 0, bandAcross (thinBand w (A 1) 0) (t, 0) = (0, d) := by
    intro t ht'
    have e := bandAcross_of_vertical (hg.contMDiffOn 0) ht' fun s => by
      rw [hcore, thinBand_apply, hv' t ht']
    refine ⟨_, lt_of_le_of_ne ?_ fun h0 => ?_, e⟩
    · have hm : MonotoneOn (fun s => (thinBand w (A 1) 0 (t, s)).2) (Icc (-1) 1) := by
        have hw' : ∀ s ∈ Icc (-1 : ℝ) 1, |w * s| ≤ 1 / 2 := fun s hs => by
          rw [abs_mul, abs_of_pos hw]
          exact (mul_le_of_le_one_right hw.le (abs_le.2 hs)).trans hw2
        intro s hs s' hs' hss'
        simp only [thinBand_apply, hheight, bandClamp_of_abs_le (hw' s hs),
          bandClamp_of_abs_le (hw' s' hs')]
        have hI : ∀ s ∈ Icc (-1 : ℝ) 1, w * s ∈ Icc (-1 : ℝ) 1 := fun s hs =>
          abs_le.1 ((hw' s hs).trans (by norm_num))
        exact (hmono t ht').monotoneOn (hI s hs) (hI s' hs') (mul_le_mul_of_nonneg_left hss' hw.le)
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos)]
      exact hm.derivWithin_nonneg
    · rw [← h0] at e
      exact (ht.isMarkedCurves.independent 0 t ht').ne_zero 1 e
  obtain ⟨β, T', h1, h2, h3⟩ := represents_core hp₁ ht σ
    (T := Skein.StatedTangle.ofParam hp₁ σ) rfl
  refine ⟨lower ht σ, (0 : Fin 1), ⟨rfl, rfl, fun i => ?_⟩,
    ⟨β, T', h1, h2, h3.trans (i₀.trans i₁).symm⟩, ?_, ?_, rfl, rfl⟩
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine ⟨fun t ht t' ht' e => hinj' ht ht' ?_, fun t ht => ?_⟩
    · have e' : (thinBand w (A 1) 0 (t, 0)).1 = (thinBand w (A 1) 0 (t', 0)).1 := e
      rwa [hcore, hcore] at e'
    · obtain ⟨d, hd, e⟩ := hvert t ht
      refine ⟨_, mul_pos (squashSpeed_pos (thinBand w (A 1) 0 (t, 0)).2) hd, ?_⟩
      show squashLinear (thinBand w (A 1) 0 (t, 0)).2 (bandAcross (thinBand w (A 1) 0) (t, 0)) = _
      rw [e]
      rfl
  · exact congrArg squashMap ((hcore 0 0).trans (hends false))
  · exact congrArg squashMap ((hcore 0 1).trans (hends true))

end Published2.Links.StatedTangle
