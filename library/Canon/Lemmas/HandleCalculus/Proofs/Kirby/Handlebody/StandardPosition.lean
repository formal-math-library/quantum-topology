/-
Every Kirby diagram is isotopic to one in standard position.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.Tubes
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Births.SpatialDiagram
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Handlebody.StandardPosition.Moves
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.TubeSqueeze

/-!
# Standard position of Kirby diagrams

A diagram is isotopic to one whose dotted components are round circles `{w = c}`, with a tube
whose solid tori are round neighbourhoods of these circles on the dotted components and read the
framings on the others.

## Main results

* `HandleCalculus.exists_tube_standardPosition`: the tube of round dotted circles.
* `HandleCalculus.KirbyDiagram.exists_isIsotopic_standardPosition`: the standard position.
-/

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The 3-sphere. -/
private abbrev S3 := sphere (0 : E4) 1

variable {n : ℕ}

/-- Every link in the sphere has, inside a neighbourhood of it, a tube with prescribed framings
whose whole parameter spaces go into a compact part of the neighbourhood. -/
private theorem exists_thinTube (L : Knot.Link (𝓡 3) S3 n) (k : Fin n → ℤ) {U : Set S3}
    (hU : IsOpen U) (hLU : L.carrier ⊆ U) :
    ∃ (T : Knot.Tube L) (K : Set S3), IsCompact K ∧ K ⊆ U ∧ (∀ i p, T i p ∈ K) ∧
      ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = k i := by
  obtain ⟨T₀, hz, ho, hTU⟩ :=
    Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere L hU hLU
  set T₁ := T₀.squeeze (fun _ => 1) (fun _ => zero_le_one) with hT₁
  have hg : HasFDerivAt (fun q : ℝ × ℂ => (q.1, Knot.radialShrink 1 q.2))
      (ContinuousLinearMap.id ℝ (ℝ × ℂ)) (0 : ℝ × ℂ) :=
    (hasFDerivAt_fst.prodMk ((Knot.hasFDerivAt_radialShrink_zero 1).comp (0 : ℝ × ℂ)
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ)))).congr_fderiv (by ext <;> simp)
  have ho₁ : T₁.PreservesOrientation (Manifold.sphereOrientation 3) := by
    refine (Knot.Tube.preservesOrientation_sphere_iff_forall_exists _).2 fun i => ⟨(0 : ℝ × ℂ), ?_⟩
    have hi := (Knot.Tube.preservesOrientation_sphere_iff _).1 ho i (0 : ℝ × ℂ)
    have hs : ContDiff ℝ ∞ fun y => (T₀ i y : E4) :=
      contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp (T₀.contMDiff_self i))
    have h0 : ((0 : ℝ × ℂ).1, Knot.radialShrink 1 (0 : ℝ × ℂ).2) = (0 : ℝ × ℂ) := by
      simp [Knot.radialShrink_zero]
    have hd : HasFDerivAt (fun y => (T₁ i y : E4))
        (fderiv ℝ (fun y => (T₀ i y : E4)) (0 : ℝ × ℂ)) (0 : ℝ × ℂ) := by
      have h := (hs.differentiable (by simp) _).hasFDerivAt.comp (0 : ℝ × ℂ) hg
      rw [ContinuousLinearMap.comp_id, h0] at h
      exact h
    rw [hd.fderiv]
    have hv : T₁ i (0 : ℝ × ℂ) = T₀ i (0 : ℝ × ℂ) := congrArg (T₀ i) h0
    rwa [hv]
  refine ⟨T₁.twist k, T₀.closedTube, T₀.isCompact_closedTube, hTU, fun i p => ?_,
    Knot.Tube.sphereLinkingNumber_corePair_twist_of_isZeroFramed
      ((T₀.isZeroFramed_squeeze_iff _ _).2 hz) ho₁ k⟩
  refine mem_iUnion.2 ⟨i, ?_⟩
  rw [← Prod.mk.eta (p := p), Knot.Tube.twist_apply, hT₁, Knot.Tube.squeeze_apply]
  refine mem_image_of_mem _ ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩
  set w := Complex.exp (k i * (p.1 : ℂ) * Complex.I) * p.2
  have h := Knot.mul_normSq_radialShrink_lt zero_le_one w
  rw [one_mul, Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (Knot.radialShrink 1 w)]

/-- A link whose components in a set are round circles `{w = c i}` has a tube whose solid tori at
these components are round neighbourhoods and whose parallels at the others have prescribed
linking numbers. -/
theorem exists_tube_standardPosition (L : Knot.Link (𝓡 3) S3 n) (d : Set (Fin n))
    (k : Fin n → ℤ) {c : Fin n → ℂ} (hc : ∀ i ∈ d, ‖c i‖ < 1) (hinj : InjOn c d)
    (hdot : ∀ i ∈ d, ∀ t : ℝ, (L i t : E4) = Kirby.overDisc ((Circle.exp t : ℂ), c i)) :
    ∃ (T : Knot.Tube L) (ε : ℝ) (m : ℕ) (f : Fin m ↪ Fin n),
      Kirby.IsDotConfiguration (c '' d) ε ∧ range f = dᶜ ∧
      (∀ i ∈ d, T i '' (univ ×ˢ closedBall (0 : ℂ) 1) =
        {x : S3 | ‖Kirby.secondCoord x - c i‖ ≤ ε}) ∧
      ∀ i ∉ d, (T.corePair i).sphereLinkingNumber 0 1 = k i := by
  classical
  let f : Fin (Fintype.card ↥dᶜ) ↪ Fin n :=
    (Fintype.equivFin ↥dᶜ).symm.toEmbedding.trans (Embedding.subtype _)
  have hfd : ∀ j, f j ∈ dᶜ := fun j => ((Fintype.equivFin ↥dᶜ).symm j).2
  have hfex : ∀ i, i ∈ dᶜ → ∃ j, f j = i := fun i hi =>
    ⟨Fintype.equivFin ↥dᶜ ⟨i, hi⟩, by simp [f]⟩
  choose g hg using hfex
  -- the other components avoid the round circles
  let U : Set S3 := {x | ∀ i ∈ d, Kirby.secondCoord (x : E4) ≠ c i}
  have hU : IsOpen U := by
    rw [show U = ⋂ i ∈ d, {x : S3 | Kirby.secondCoord (x : E4) ≠ c i} by ext; simp [U]]
    exact d.toFinite.isOpen_biInter fun i _ =>
      isOpen_ne.preimage (Kirby.continuous_secondCoord.comp continuous_subtype_val)
  have hLU : (L.sublink f).carrier ⊆ U := by
    rintro x hx i hi e
    obtain ⟨j, t, rfl⟩ := Knot.Link.mem_carrier.1 hx
    obtain ⟨ζ, -, hζ⟩ :=
      Kirby.exists_overDisc_eq (mem_sphere_zero_iff_norm.1 (L (f j) t).2).le
    rw [Knot.Link.sublink_apply] at e
    rw [e] at hζ
    have hζ1 : ‖ζ‖ = 1 :=
      (Kirby.norm_overDisc_eq_one_iff (q := (ζ, c i)) (hc i hi)).1
        (by rw [hζ]; exact mem_sphere_zero_iff_norm.1 (L (f j) t).2)
    have he : (Circle.exp (Complex.arg ζ) : ℂ) = ζ := by
      have := Complex.norm_mul_exp_arg_mul_I ζ
      rw [hζ1, Complex.ofReal_one, one_mul] at this
      rw [Circle.coe_exp, this]
    have h : L i (Complex.arg ζ) = L (f j) t := Subtype.ext (by rw [hdot i hi, he, hζ])
    exact hfd j ((L.injective h).1 ▸ hi)
  obtain ⟨T₂, K, hK, hKU, hT₂K, hlk⟩ := exists_thinTube (L.sublink f) (k ∘ f) hU hLU
  -- the radius of the round neighbourhoods
  obtain ⟨ρ, ⟨⟨h1, h2⟩, h3⟩, hρ : 0 < ρ⟩ :
      ∃ ρ, (((∀ i ∈ d, ‖c i‖ + ρ < 1) ∧ ∀ i ∈ d, ∀ j ∈ d, i ≠ j → 2 * ρ < ‖c i - c j‖) ∧
        ∀ i ∈ d, ∀ x ∈ K, ρ < ‖Kirby.secondCoord (x : E4) - c i‖) ∧ 0 < ρ := by
    refine (((Eventually.and ?_ ?_).and ?_).and self_mem_nhdsWithin :
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), _).exists
    · exact (eventually_all_finite d.toFinite).2 fun i hi =>
        ((continuous_const.add continuous_id).continuousAt.eventually_lt continuousAt_const
          (by simpa using hc i hi)).filter_mono nhdsWithin_le_nhds
    · refine (eventually_all_finite d.toFinite).2 fun i hi =>
        (eventually_all_finite d.toFinite).2 fun j hj => ?_
      by_cases hne : i = j
      · exact Eventually.of_forall fun _ h' => absurd hne h'
      · exact (((continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
          (by simpa using sub_ne_zero.2 fun e => hne (hinj hi hj e))).filter_mono
            nhdsWithin_le_nhds).mono fun _ h' _ => h'
    · refine (eventually_all_finite d.toFinite).2 fun i hi => ?_
      have hcont : ContinuousOn (fun x : S3 => ‖Kirby.secondCoord (x : E4) - c i‖) K :=
        (((Kirby.continuous_secondCoord.comp continuous_subtype_val).sub
          continuous_const).norm).continuousOn
      obtain ⟨b, hb, hbK⟩ := hK.exists_forall_le' hcont fun x hx =>
        norm_pos_iff.2 (sub_ne_zero.2 (hKU hx i hi))
      exact ((eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds).mono
        fun _ h x hx => h.trans_le (hbK x hx)
  -- all tubes
  have hε : 0 < ρ / 2 := by positivity
  have hερ : ρ / 2 < ρ := half_lt_self hρ
  let F : Fin n → ℝ × ℂ → E4 := fun i p =>
    if h : i ∈ d then Kirby.dotPoint (c i) (ρ / 2) ρ p else (T₂ (g i h) p : E4)
  have hFd : ∀ i (h : i ∈ d), F i = Kirby.dotPoint (c i) (ρ / 2) ρ := fun i h =>
    funext fun p => dif_pos h
  have hFu : ∀ i (h : i ∉ d), F i = fun p => (T₂ (g i h) p : E4) := fun i h =>
    funext fun p => dif_neg h
  have hnear : ∀ i ∈ d, ∀ p, ‖Kirby.secondCoord (F i p) - c i‖ < ρ := fun i hi p => by
    rw [hFd i hi, Kirby.secondCoord_dotPoint, add_sub_cancel_left]
    exact Kirby.norm_dotDisc_lt hε hερ _
  have hfar : ∀ i ∈ d, ∀ j ∉ d, ∀ p, ρ < ‖Kirby.secondCoord (F j p) - c i‖ :=
    fun i hi j hj p => by
      rw [hFu j hj]
      exact h3 i hi _ (hT₂K _ p)
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨L', T, hT⟩ := Kirby.exists_link_tube F
    (fun i p => by
      by_cases h : i ∈ d
      · rw [hFd i h]; exact Kirby.norm_dotPoint hε hερ (h1 i h) p
      · rw [hFu i h]; exact mem_sphere_zero_iff_norm.1 (T₂ _ p).2)
    (fun i => by
      by_cases h : i ∈ d
      · rw [hFd i h]; exact Kirby.contDiff_dotPoint hε hερ (h1 i h)
      · rw [hFu i h]
        exact contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp (T₂.contMDiff_self _)))
    (fun i t z => by
      by_cases h : i ∈ d
      · simp only [hFd i h, Kirby.dotPoint, Circle.periodic_exp t]
      · simp only [hFu i h, T₂.periodic])
    (fun i p => by
      by_cases h : i ∈ d
      · rw [hFd i h]; exact Kirby.injective_fderiv_dotPoint hε hερ (h1 i h) p
      · rw [hFu i h, ← mfderiv_eq_fderiv,
          show (fun p => (T₂ (g i h) p : E4)) = ((↑) : S3 → E4) ∘ T₂ (g i h) from rfl,
          mfderiv_comp p (contMDiff_coe_sphere.mdifferentiableAt (n := ∞) (by simp))
            ((T₂.contMDiff_self _).mdifferentiableAt (by simp))]
        intro u v e
        exact T₂.mfderiv_self_injective _ _ (injective_mvfderiv_subtypeVal_sphere _ e))
    (fun i j p q e => by
      by_cases hi : i ∈ d <;> by_cases hj : j ∈ d
      · by_cases hij : i = j
        · subst hij
          rw [hFd i hi] at e
          exact ⟨rfl, Kirby.eq_of_dotPoint_eq hε hερ (h1 i hi) e⟩
        · have ha := hnear i hi p
          rw [e] at ha
          linarith [hnear j hj q, h2 i hi j hj hij,
            norm_sub_le_norm_sub_add_norm_sub (c i) (Kirby.secondCoord (F j q)) (c j),
            norm_sub_rev (c i) (Kirby.secondCoord (F j q))]
      · have ha := hnear i hi p
        rw [e] at ha
        linarith [hfar i hi j hj q]
      · have ha := hfar j hj i hi p
        rw [e] at ha
        linarith [hnear j hj q]
      · rw [hFu i hi, hFu j hj] at e
        obtain ⟨hij, hw, hk⟩ := T₂.injective (s := p.1) (t := q.1) (w := p.2) (w' := q.2)
          (Subtype.ext e)
        exact ⟨by rw [← hg i hi, ← hg j hj, hij], hw, hk⟩)
  obtain rfl : L' = L := Knot.Link.ext fun i t => Subtype.ext <| by
    rw [← T.core i t, hT]
    by_cases h : i ∈ d
    · rw [hFd i h, hdot i h, Kirby.dotPoint, Kirby.dotDisc_eq hε hερ, smul_zero, add_zero]
    · rw [hFu i h]
      exact congrArg Subtype.val ((T₂.core _ t).trans (by rw [Knot.Link.sublink_apply, hg i h]))
  refine ⟨T, ρ / 2, _, f, ⟨d.toFinite.image c, hε, ?_, ?_⟩, ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rintro _ ⟨i, hi, rfl⟩
    linarith [h1 i hi]
  · rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩ hij
    linarith [h2 i hi j hj fun e => hij (e ▸ rfl)]
  · ext i
    exact ⟨fun ⟨j, e⟩ => e ▸ hfd j, fun hi => ⟨g i hi, hg i hi⟩⟩
  · ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      show ‖Kirby.secondCoord (T i p : E4) - c i‖ ≤ ρ / 2
      rw [hT, hFd i hi, Kirby.secondCoord_dotPoint, add_sub_cancel_left]
      exact (Kirby.norm_dotDisc_le_iff hε hερ _).2 (mem_closedBall_zero_iff.1 hp.2)
    · intro hx
      obtain ⟨t, z, hz, hzx⟩ :=
        Kirby.exists_dotPoint_eq hε hερ (h1 i hi) (mem_sphere_zero_iff_norm.1 x.2) hx
      exact ⟨(t, z), ⟨trivial, mem_closedBall_zero_iff.2 hz⟩,
        Subtype.ext (by rw [hT, hFd i hi, hzx])⟩
  · have he : T.corePair i = T₂.corePair (g i hi) := Knot.Link.ext fun a t =>
      Subtype.ext (show (T i (t, ((a : ℕ) : ℂ)) : E4) = _ by rw [hT, hFu i hi]; rfl)
    rw [he, hlk, comp_apply, hg i hi]

namespace KirbyDiagram

/-- Every Kirby diagram is isotopic to one in standard position: its dotted components are round
circles with round tubes, and tubes of the framings run along the other components. -/
theorem exists_isIsotopic_standardPosition (D : KirbyDiagram) :
    ∃ (D' : KirbyDiagram) (T : Knot.Tube D'.link.toLink) (c : Fin D'.numComponents → ℂ) (ε : ℝ)
      (m : ℕ) (f : Fin m ↪ Fin D'.numComponents),
      D.IsIsotopic D' ∧ Kirby.IsDotConfiguration (c '' D'.dotted) ε ∧ range f = D'.dottedᶜ ∧
      (∀ i ∈ D'.dotted, T i '' (univ ×ˢ closedBall (0 : ℂ) 1) =
        {x : S3 | ‖Kirby.secondCoord x - c i‖ ≤ ε}) ∧
      ∀ i ∉ D'.dotted, (T.corePair i).sphereLinkingNumber 0 1 = D'.link.framing i := by
  obtain ⟨L', c, hiso, hc, hinj, hdot⟩ :=
    exists_isotopicB_roundDots D.link.toLink D.exists_discs
  have hiso' : ((D.link.toLink.sublink (Equiv.refl _).toEmbedding).reorient
      fun _ => false).IsotopicB L' := hiso
  let D' : KirbyDiagram :=
    { numComponents := D.numComponents
      link := ⟨L', D.link.framing⟩
      dotted := D.dotted
      framing_dotted := D.framing_dotted
      exists_discs := exists_discs_of_isotopicB D.exists_discs (Equiv.refl _) _ hiso' }
  obtain ⟨T, ε, m, f, hconf, hrange, hdisc, hlk⟩ :=
    exists_tube_standardPosition L' D.dotted D.link.framing hc hinj hdot
  exact ⟨D', T, c, ε, m, f, ⟨Equiv.refl _, fun _ => false, hiso', fun _ => rfl, fun _ => Iff.rfl⟩,
    hconf, hrange, hdisc, hlk⟩

end KirbyDiagram

end HandleCalculus

end
