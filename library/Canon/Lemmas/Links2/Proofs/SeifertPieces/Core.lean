/-
The pieces of the model of a Seifert decomposition form the surgery link of Seifert type.
-/
import Canon.Bridge.Proofs.Export.Surgery.SeifertSurgery
import Canon.Export.Surgery.SeifertSurgeryLink
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Links2.Proofs.SeifertPieces.Placing
import Canon.Lemmas.Links2.Proofs.SeifertPieces.Realisation
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.ModelTubes

/-!
# The cores of the pieces of a Seifert decomposition

The subsets `Canon.pieceCore y ρ x` of space are the components of the surgery link of Seifert
type, for any placing of the blocks: with suitable orientations they form a link `K`, the framed
links that satisfy `Export.IsSeifertSurgeryLink` are exactly those isotopic to `K` with the framings
of that link, and the piece `x` is the component numbered `strand x`.

## Main results

* `Published2.Links.SeifertPieces.isotopicB_of_coreCurve`: the placing does not matter.
* `Published2.Links.SeifertPieces.exists_isSeifertSurgeryLink_iff`
-/

open Canon Export Metric Set
open scoped ContDiff Manifold

namespace Published2.Links.SeifertPieces

attribute [local instance] finrank_real_complex_fact'

variable {cs : List (List ℤ)} {h : ℕ}

/-- The core of a piece as a closed curve of period `2π`. -/
noncomputable def coreCurve (y : Fin (cs.length + 1 + h) → ℂ) (ρ : ℝ) (x : SeifertPiece cs h)
    (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  pieceTube y ρ (1 / 20) 1 x (Link.tubeCover ((2 * Real.pi)⁻¹ * t, 0))

theorem pieceTube_zero {y : Fin (cs.length + 1 + h) → ℂ} {ρ r : ℝ} (c c' : ℝ)
    (x : SeifertPiece cs h) (z : Circle) :
    pieceTube y ρ r c x (z, 0) = pieceTube y ρ r c' x (z, 0) := by
  rcases x with x | x
  · simp only [pieceTube, Sum.elim_inl, centreDisc_zero]
  · rfl

theorem range_coreCurve (y : Fin (cs.length + 1 + h) → ℂ) (ρ : ℝ) (x : SeifertPiece cs h) :
    range (coreCurve y ρ x) = pieceCore y ρ x := by
  rw [← range_pieceTube_zero (r := 1 / 20) (c := 1)]
  exact (mul_left_surjective₀ (inv_ne_zero Real.two_pi_pos.ne')).range_comp
    fun t : ℝ => pieceTube y ρ (1 / 20) 1 x (Link.tubeCover (t, 0))

/-- The cores of the pieces are the components of a link. -/
theorem exists_link {y : Fin (cs.length + 1 + h) → ℂ} {ρ : ℝ} (hy : IsBlockPlacing y ρ) :
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (1 + cs.flatten.length + 2 * h),
      ∀ x t, L (strand cs h x) t = coreCurve y ρ x t := by
  obtain ⟨R, ⟨hR0, hR1⟩, hsub⟩ := exists_pos_lt_subset_ball (s := ⋃ i, closedBall (y i) (2 * ρ))
    one_pos (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)
    (iUnion_subset hy.subset_ball)
  set c := √(1 - R ^ 2) / 2 with hcdef
  have hc : 0 < c := by
    have : 0 < 1 - R ^ 2 := by nlinarith
    positivity
  have hc4 : R ^ 2 + 4 * c ^ 2 = 1 := by
    rw [hcdef, div_pow, Real.sq_sqrt (by nlinarith)]; ring
  have hc' : 2 * c ≤ 1 := by nlinarith
  have hr : (0 : ℝ) < 1 / 20 := by norm_num
  have hd : ∀ i j p q, pieceTube y ρ (1 / 20) c ((strand cs h).symm i) p =
      pieceTube y ρ (1 / 20) c ((strand cs h).symm j) q → i = j ∧ p = q := fun i j p q e => by
    obtain ⟨hij, hpq⟩ := pieceTube_eq_imp hy hr le_rfl hc hc' (iUnion_subset_iff.1 hsub) hc4.le e
    exact ⟨(strand cs h).symm.injective hij, hpq⟩
  have hsys : IsTubeSystem fun i =>
      pieceTube y ρ (1 / 20) c ((strand cs h).symm i) ∘ Link.tubeCover :=
    isTubeSystem_comp_tubeCover (fun i => isLocalDiffeomorph_pieceTube hy hr le_rfl hc hc' _)
      (fun i p q e => (hd i i p q e).2) fun i j p q e => (hd i j p q e).1
  refine ⟨Knot.Link.ofPeriodOne hsys.coreLink (Equiv.refl _), fun x t => ?_⟩
  show pieceTube y ρ (1 / 20) c ((strand cs h).symm (strand cs h x)) (Link.tubeCover _) = _
  rw [Equiv.symm_apply_apply]
  exact pieceTube_zero _ _ _ _

theorem contMDiff_innerTube (x : (Σ i : Fin cs.length, Fin (cs.get i).length) ⊕ Fin h × Fin 2) :
    ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ fun t : ℝ =>
      innerTube (1 / 20) x (squeezeTorus (Link.tubeCover ((2 * Real.pi)⁻¹ * t, 0))) := by
  have h1 : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (innerTube (1 / 20) x ∘ squeezeTorus) := by
    rcases x with x | x
    · exact (isLocalDiffeomorph_chainTube_squeezeTorus _).contMDiff
    · exact (SeifertHandle.isLocalDiffeomorph_handleTube_squeezeTorus (by norm_num) le_rfl
        _).contMDiff
  have h2 : ContDiff ℝ ∞ fun t : ℝ => ((2 * Real.pi)⁻¹ * t, (0 : ℂ)) := by fun_prop
  exact h1.comp (CircleSurgery.isLocalDiffeomorph_tubeCover.contMDiff.comp h2.contMDiff)

/-- The links of the cores for the members of a smooth family of placings are isotopic. -/
theorem isotopicB_of_family {y : ℝ → Fin (cs.length + 1 + h) → ℂ} {ρ : ℝ → ℝ}
    (hy : ∀ u, IsBlockPlacing (y u) (ρ u)) (hys : ∀ i, ContDiff ℝ ∞ fun u => y u i)
    (hρ : ContDiff ℝ ∞ ρ)
    {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (1 + cs.flatten.length + 2 * h)}
    (hL : ∀ x t, L (strand cs h x) t = coreCurve (y 0) (ρ 0) x t)
    (hL' : ∀ x t, L' (strand cs h x) t = coreCurve (y 1) (ρ 1) x t) : L.IsotopicB L' := by
  choose F hF using fun u => exists_link (hy u)
  refine ⟨F, fun i => ?_, Knot.Link.ext fun i t => ?_, Knot.Link.ext fun i t => ?_⟩
  · obtain ⟨x, rfl⟩ := (strand cs h).surjective i
    rcases x with x | x
    · have e : ∀ u t, F u (strand cs h (.inl x)) t = F 0 (strand cs h (.inl x)) t := fun u t =>
        (hF u (.inl x) t).trans (hF 0 (.inl x) t).symm
      simp only [e]
      exact ((F 0).contMDiff _).comp contMDiff_snd
    · simp only [hF]
      have h1 := (contMDiff_innerTube x).comp
        (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ)) (M := ℝ) (N := ℝ))
      have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × ℝ =>
          y p.1 (pieceIndex x) := (hys _).contMDiff.comp contMDiff_fst
      have h3 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × ℝ => ρ p.1 :=
        hρ.contMDiff.comp contMDiff_fst
      refine contMDiffOn_exteriorChart.comp_contMDiff ((contMDiff_fst.comp h1).prodMk
        (h2.add (h3.smul (contMDiff_snd.comp h1)))) fun p => ?_
      exact (hy p.1).mem_chartDomain _ _
        ((norm_innerTube_snd_lt (by norm_num) le_rfl x _).le.trans one_le_two)
  · obtain ⟨x, rfl⟩ := (strand cs h).surjective i
    rw [hF, hL]
  · obtain ⟨x, rfl⟩ := (strand cs h).surjective i
    rw [hF, hL']

/-- The placing of the blocks does not matter: the links of the cores are isotopic. -/
theorem isotopicB_of_coreCurve {y y' : Fin (cs.length + 1 + h) → ℂ} {ρ ρ' : ℝ}
    (hy : IsBlockPlacing y ρ) (hy' : IsBlockPlacing y' ρ')
    {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (1 + cs.flatten.length + 2 * h)}
    (hL : ∀ x t, L (strand cs h x) t = coreCurve y ρ x t)
    (hL' : ∀ x t, L' (strand cs h x) t = coreCurve y' ρ' x t) : L.IsotopicB L' := by
  obtain ⟨ε, z, hε, hερ, hερ', hz, rfl, rfl, hzε⟩ := exists_path hy hy'
  -- the discs of one placing are made small
  have key : ∀ {y : Fin (cs.length + 1 + h) → ℂ} {ρ : ℝ} (_ : IsBlockPlacing y ρ) (_ : ε ≤ ρ)
      {L M : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (1 + cs.flatten.length + 2 * h)},
      (∀ x t, L (strand cs h x) t = coreCurve y ρ x t) →
        (∀ x t, M (strand cs h x) t = coreCurve y ε x t) → L.IsotopicB M := by
    intro y ρ hy hle L M hL hM
    refine isotopicB_of_family (y := fun _ => y)
      (ρ := fun u => ρ + Real.smoothTransition u * (ε - ρ)) (fun u => ?_)
      (fun _ => contDiff_const) (contDiff_const.add (Real.smoothTransition.contDiff.mul
        contDiff_const)) (fun x t => ?_) fun x t => ?_
    · have h0 := Real.smoothTransition.nonneg u
      have h1 := Real.smoothTransition.le_one u
      exact isBlockPlacing_of_le hy (by nlinarith [hy.pos]) (by nlinarith)
    · rw [hL, Real.smoothTransition.zero, zero_mul, add_zero]
    · rw [hM, Real.smoothTransition.one, one_mul, add_sub_cancel]
  obtain ⟨M, hM⟩ := exists_link (hzε 0)
  obtain ⟨M', hM'⟩ := exists_link (hzε 1)
  exact (key hy hερ hL hM).trans ((isotopicB_of_family hzε hz contDiff_const hM hM').trans
    (key hy' hερ' hL' hM').symm)

/-- A link whose components run along those of another is isotopic to it after reversals. -/
theorem exists_reorient_isotopicB {n : ℕ} (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (hr : ∀ i, range (L' i) ⊆ range (L i)) : ∃ ε, (L.reorient ε).IsotopicB L' := by
  have key : ∀ i, ∃ b : Bool, ∃ t, L' i 0 = L i (Knot.Link.flip b t) ∧ ∃ c : ℝ, 0 < c ∧
      deriv (L' i) 0 = c • deriv (fun t => L i (Knot.Link.flip b t)) t := fun i => by
    obtain ⟨t, c, hv, hc, hd⟩ := Knot.Link.exists_ne_zero_smul_deriv_of_range_subset (L.contDiff i)
      (L.periodic i) (L.deriv_ne_zero i) (fun _ _ h => (L.injective h).2) (L'.contDiff i) (hr i)
      (L'.deriv_ne_zero i 0)
    rcases hc.lt_or_gt with hc | hc
    · refine ⟨true, -t, by rw [hv, Knot.Link.flip_true, neg_neg], -c, neg_pos.2 hc, ?_⟩
      simp only [Knot.Link.flip_true]
      rw [deriv_comp_neg, neg_neg, smul_neg, neg_smul, neg_neg, hd]
    · exact ⟨false, t, hv, c, hc, hd⟩
  choose ε t hv hc using key
  refine ⟨ε, Knot.Link.isotopic_of_range_subset _ _ (fun i => ?_) fun i => ⟨0, t i, hv i, hc i⟩⟩
  rintro x hx
  obtain ⟨t, rfl⟩ := hr i hx
  exact ⟨Knot.Link.flip (ε i) t, congrArg (L i) (Knot.Link.flip_flip _ _)⟩

/-- The link of a realisation of the model is the closed braid of every word of the surgery
braid. -/
theorem exists_isClosedBraidFrom {F : SpatialFramedLink}
    {e : Fin (seifertStrands cs h) ≃ Fin F.numComponents} (hF : F.IsSeifertModel cs h e)
    {w : List (Fin (1 + cs.flatten.length + 2 * h - 1) × Bool)}
    (hw : Braid.BraidGroup.mk _ (FreeGroup.mk w) = seifertSurgeryBraid cs h) :
    ∃ L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (1 + cs.flatten.length + 2 * h),
      Braid.IsClosedBraidFrom w id L₀ ∧
        (Knot.Link.ofPeriodOne F.toLink e).toSphere.IsotopicB L₀.toSphere := by
  obtain ⟨⟨φ, hφ, hF⟩, hfr⟩ := hF
  rw [← groupEquiv_seifertSurgeryBraid, ← hw, Braid.groupEquiv_mk] at hF
  have hsame : ∀ p q, e p = e q ↔ (Braid.strandPerm w).SameCycle p q := fun p q => by
    rw [hF.apply_eq_iff, ← Braid.track_perm_eq_strandPerm]
    exact Equiv.Perm.sameCycle_inv.symm
  obtain ⟨e', ⟨f, L₀, hf, hiso, hef, -⟩, he'⟩ :=
    Braid.exists_isFramedClosure_of_isLabelledClosure hF
      (L := ⟨(Knot.Link.ofPeriodOne F.toLink e).toSphere,
        fun c => (⟨F.toLink, φ, hφ⟩ : SpatialFramedLink).framingNumber (e c)⟩)
      e (Knot.Link.IsotopicB.refl _) fun _ => rfl
  obtain rfl : f = id := funext fun c => e.injective ((hsame _ _).2 (Quotient.exact
    ((hef c).symm.trans ((congrArg e' (e.symm_apply_apply c)).symm.trans (he' c)))))
  exact ⟨L₀, hf, hiso⟩

/-- **The cores of the pieces form the surgery link of Seifert type.** With suitable orientations
the subsets `pieceCore y ρ x` are the components of a link `K`, the piece `x` being the component
`strand cs h x`, and the surgery links of Seifert type with central decoration `b` are the framed
links isotopic to `K` with the framings of that type. -/
theorem exists_isSeifertSurgeryLink_iff {y : Fin (cs.length + 1 + h) → ℂ} {ρ : ℝ}
    (hy : IsBlockPlacing y ρ) :
    ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (1 + cs.flatten.length + 2 * h),
      (∀ x, range (K (strand cs h x)) = pieceCore y ρ x) ∧
        ∀ (b : ℤ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (1 + cs.flatten.length + 2 * h)), IsSeifertSurgeryLink cs h b L ↔
            L.framing = seifertSurgeryFraming cs h b ∧ L.toLink.IsotopicB K.toSphere := by
  obtain ⟨y₀, ρ₀, hy₀, F, e, hF, hF'⟩ := exists_isSeifertModel_strand cs h
  obtain ⟨P, hP⟩ := exists_link hy
  obtain ⟨P₀, hP₀⟩ := exists_link hy₀
  obtain ⟨ε, hε⟩ := exists_reorient_isotopicB P₀ (Knot.Link.ofPeriodOne F.toLink e) fun i => by
    obtain ⟨x, rfl⟩ := (strand cs h).surjective i
    rw [show P₀ (strand cs h x) = coreCurve y₀ ρ₀ x from funext (hP₀ x), range_coreCurve,
      ← hF' x]
    rintro _ ⟨t, rfl⟩
    exact ⟨_, rfl⟩
  have hK : (P.reorient ε).toSphere.IsotopicB (Knot.Link.ofPeriodOne F.toLink e).toSphere :=
    (((isotopicB_of_coreCurve hy hy₀ hP hP₀).reorient ε).trans hε).toSphere
  refine ⟨P.reorient ε, fun x => ?_, fun b L => ⟨fun ⟨hf, w, L₀, hw, hL₀, hi⟩ => ⟨hf, ?_⟩,
    fun ⟨hf, hi⟩ => ?_⟩⟩
  · rw [← range_coreCurve, ← show P (strand cs h x) = coreCurve y ρ x from funext (hP x)]
    exact (Function.Involutive.surjective (Knot.Link.flip_flip (ε _))).range_comp
      (P (strand cs h x))
  · obtain ⟨L₁, hL₁, hi₁⟩ := exists_isClosedBraidFrom hF hw
    obtain rfl : L₀ = L₁ := Knot.Link.ext fun c t => (hL₀.2 c t).trans (hL₁.2 c t).symm
    exact hi.trans (hi₁.symm.trans hK.symm)
  · obtain ⟨x, hx⟩ := Braid.BraidGroup.mk_surjective _ (seifertSurgeryBraid cs h)
    obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.mk w = x := Quot.exists_rep x
    obtain ⟨L₀, hL₀, hi₀⟩ := exists_isClosedBraidFrom hF hx
    exact ⟨hf, w, L₀, hx, hL₀, hi.trans (hK.trans hi₀)⟩

end Published2.Links.SeifertPieces
