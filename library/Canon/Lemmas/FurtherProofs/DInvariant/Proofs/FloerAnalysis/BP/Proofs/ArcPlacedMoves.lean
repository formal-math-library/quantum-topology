import Canon.Lemmas.FloerAnalysis.BP.CircleIsotopyExtension
import Canon.Lemmas.FloerAnalysis.BP.PantsNormal
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlaced
import Canon.Lemmas.FloerAnalysis.BP.SlidePants

/-!
# Arc placed diagrams follow isotopies and handleslides

An isotopy of circles off the marked points is carried out by diffeomorphisms of the surface
fixing these points, which drag the shadows along.  In a handleslide the two old circles of the
pair of pants bound discs off the knot, so the pants are capped: the new circle bounds a disc, and
a shadow is pushed off it through the cap.  In both cases nothing moves in the three-manifold.
-/

noncomputable section

open Set Function Topology

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.FloerAnalysis.BP

open _root_.FloerAnalysis _root_.FloerAnalysis.BP

open FurtherProofs.DInvariant

open Canon MOV

variable {M : ClosedOrientedManifold 3} {K : Circle → M.carrier} {A : Set M.carrier}

/-- A shadow follows a homotopy of its path which stays in the side and meets the knot only at
the ends. -/
theorem HasShadow.prepend {S : Type*} [TopologicalSpace S] {e : S → M.carrier}
    {avoid avoid' : Set S} {θ θ' : ℝ} (h : HasShadow K A e avoid θ θ')
    (hpush : ∀ σ : ℝ → S, ContinuousOn σ (Icc 0 1) → (∀ s ∈ Icc (0 : ℝ) 1, σ s ∉ avoid) →
      e (σ 0) ∈ range K → e (σ 1) ∈ range K →
      (∀ s ∈ Ioo (0 : ℝ) 1, e (σ s) ∈ A ∧ e (σ s) ∉ range K) →
      ∃ (σ' : ℝ → S) (H : ℝ × ℝ → M.carrier), ContinuousOn σ' (Icc 0 1) ∧
        ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, σ' s ∉ avoid') ∧
        (∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = e (σ' s) ∧ H (s, 1) = e (σ s)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, H (0, t) = e (σ 0) ∧ H (1, t) = e (σ 1)) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          H (s, t) ∈ A ∧ (s ∈ Ioo (0 : ℝ) 1 → H (s, t) ∉ range K)) :
    HasShadow K A e avoid' θ θ' := by
  obtain ⟨σ, G, hσ, hG, hav, hedge, hends, hA, hK⟩ := h
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hσ0 : e (σ 0) = K (Circle.exp θ) := ((hedge 0 h00).1).symm.trans (hends 0 h00).1
  have hσ1 : e (σ 1) = K (Circle.exp θ') := ((hedge 1 h11).1).symm.trans (hends 0 h00).2
  obtain ⟨σ', H, hσ', hH, hav', hedge', hends', hin⟩ := hpush σ hσ hav ⟨_, hσ0.symm⟩
    ⟨_, hσ1.symm⟩ fun s hs => (hedge s (Ioo_subset_Icc_self hs)).1 ▸
      ⟨hA (s, 0) ⟨Ioo_subset_Icc_self hs, h00⟩, hK s hs 0 ⟨le_rfl, one_pos⟩⟩
  classical
  let G' : ℝ × ℝ → M.carrier := fun p =>
    if p.2 ≤ 1 / 2 then H (p.1, 2 * p.2) else G (p.1, 2 * p.2 - 1)
  have hfst : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → t ≤ 1 / 2 → 2 * t ∈ Icc (0 : ℝ) 1 :=
    fun ht h => ⟨by linarith [ht.1], by linarith⟩
  have hsnd : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → 1 / 2 ≤ t → 2 * t - 1 ∈ Icc (0 : ℝ) 1 :=
    fun ht h => ⟨by linarith, by linarith [ht.2]⟩
  have hG'c : ContinuousOn G' (Icc 0 1 ×ˢ Icc 0 1) := by
    have hle : IsClosed {p : ℝ × ℝ | p.2 ≤ 1 / 2} := isClosed_le continuous_snd continuous_const
    have hge : IsClosed {p : ℝ × ℝ | 1 / 2 ≤ p.2} := isClosed_le continuous_const continuous_snd
    refine ContinuousOn.mono (s := (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {p | p.2 ≤ 1 / 2} ∪
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {p | 1 / 2 ≤ p.2}) ?_ fun p hp =>
        (le_total p.2 (1 / 2)).imp (fun h => ⟨hp, h⟩) fun h => ⟨hp, h⟩
    refine ContinuousOn.union_of_isClosed ?_ ?_ ((isClosed_Icc.prod isClosed_Icc).inter hle)
      ((isClosed_Icc.prod isClosed_Icc).inter hge)
    · refine (hH.comp ((continuous_fst.prodMk (continuous_const.mul continuous_snd)).continuousOn)
        fun p hp => ⟨hp.1.1, hfst hp.1.2 hp.2⟩).congr fun p hp => if_pos hp.2
    · refine (hG.comp ((continuous_fst.prodMk
        ((continuous_const.mul continuous_snd).sub continuous_const)).continuousOn)
        fun p hp => ⟨hp.1.1, hsnd hp.1.2 hp.2⟩).congr fun p hp => ?_
      show G' p = G (p.1, 2 * p.2 - 1)
      by_cases hle' : p.2 ≤ 1 / 2
      · have he : p.2 = 1 / 2 := le_antisymm hle' hp.2
        refine (if_pos hle').trans ?_
        rw [he, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self]
        exact (hedge' _ hp.1.1).2.trans (hedge _ hp.1.1).1.symm
      · exact if_neg hle'
  refine ⟨σ', G', hσ', hG'c, hav', fun s hs => ⟨?_, ?_⟩, fun t ht => ?_, fun p hp => ?_,
    fun s hs t ht => ?_⟩
  · show (if (0 : ℝ) ≤ 1 / 2 then _ else _) = _
    rw [if_pos (by norm_num), mul_zero]
    exact (hedge' s hs).1
  · show (if (1 : ℝ) ≤ 1 / 2 then _ else _) = _
    rw [if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num]
    exact (hedge s hs).2
  · by_cases hle : t ≤ 1 / 2
    · exact ⟨(if_pos hle).trans ((hends' _ (hfst ht hle)).1.trans hσ0),
        (if_pos hle).trans ((hends' _ (hfst ht hle)).2.trans hσ1)⟩
    · exact ⟨(if_neg hle).trans (hends _ (hsnd ht (not_le.1 hle).le)).1,
        (if_neg hle).trans (hends _ (hsnd ht (not_le.1 hle).le)).2⟩
  · by_cases hle : p.2 ≤ 1 / 2
    · rw [show G' p = _ from if_pos hle]
      exact (hin _ hp.1 _ (hfst hp.2 hle)).1
    · rw [show G' p = _ from if_neg hle]
      exact hA _ ⟨hp.1, hsnd hp.2 (not_le.1 hle).le⟩
  · have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
    by_cases hle : t ≤ 1 / 2
    · rw [show G' (s, t) = _ from if_pos hle]
      exact (hin _ (Ioo_subset_Icc_self hs) _ (hfst ht' hle)).2 hs
    · rw [show G' (s, t) = _ from if_neg hle]
      exact hK s hs _ ⟨(hsnd ht' (not_le.1 hle).le).1, by linarith [ht.2]⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {e : S → M.carrier} {n m : ℕ} {γ : Fin n → Circle → S} {γ' : Fin m → Circle → S}

/-- An isotopy of the circles of one side off a closed set `R` keeps their discs off `R` and, for
every knot in `R`, the shadows in the part `A'` of the side which meets `R` in the knot only. -/
theorem discs_and_shadows_of_isotopy {R : Set M.carrier} (hR : IsClosed R) (he : IsEmbedding e)
    (heA : ∀ x, e x ∈ A) (hγ : ∀ i, IsEmbedding (γ i)) (hγ' : ∀ j, Continuous (γ' j))
    (h : IsSmoothCircleIsotopy (e ⁻¹' R) γ γ')
    (hd : ∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A \ R ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (γ i u)) :
    (∀ j, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A \ R ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (γ' j u)) ∧
    ∀ {K : Circle → M.carrier} {A' : Set M.carrier}, range K ⊆ R →
      (∀ x, x ∈ A' ↔ x ∈ A ∧ (x ∈ R → x ∈ range K)) →
      ∀ θ θ', HasShadow K A' e (⋃ i, range (γ i)) θ θ' →
        HasShadow K A' e (⋃ j, range (γ' j)) θ θ' := by
  refine ⟨fun j => exists_disc_of_isSmoothCircleIsotopy (A := A \ R) he
    (fun x hx => ⟨heA x, hx⟩) hγ hγ' h hd j, fun {K A'} hKR hA' θ θ' hs => ?_⟩
  obtain ⟨T, hT, -, hid, hfix, hcarry⟩ := exists_diffeotopy_of_isSmoothCircleIsotopy
    (hR.preimage he.continuous) isCompact_univ (subset_univ _) h
  have himg : T 1 '' (⋃ i, range (γ i)) = ⋃ j, range (γ' j) := by
    rw [image_iUnion, ← sUnion_range, hcarry, sUnion_range]
    rfl
  refine hs.prepend fun σ hσ hav h0 h1 hmid => ?_
  have hc : Continuous fun p : ℝ × S => T p.1 p.2 := hT.continuous
  refine ⟨fun s => T 1 (σ s), fun p => e (T (1 - p.2) (σ p.1)),
    (T 1).continuous.comp_continuousOn hσ, ?_, fun s hs' hm => hav s hs' ?_,
    fun s _ => ⟨by simp, by simp [hid]⟩,
    fun t _ => ⟨congrArg e (hfix _ _ (hKR h0)), congrArg e (hfix _ _ (hKR h1))⟩,
    fun s hs' t _ => ?_⟩
  · refine he.continuous.comp_continuousOn (hc.comp_continuousOn
      (f := fun p : ℝ × ℝ => (1 - p.2, σ p.1)) ?_)
    exact (continuous_const.sub continuous_snd).continuousOn.prodMk
      (hσ.comp continuous_fst.continuousOn fun p hp => hp.1)
  · exact (T 1).injective.mem_set_image.1 (himg.symm ▸ hm)
  -- a moved point of the path which is in `R` has not moved
  have hstay : e (T (1 - t) (σ s)) ∈ R → T (1 - t) (σ s) = σ s := fun hm =>
    (T (1 - t)).injective (hfix _ _ hm)
  have hoff : s ∈ Ioo (0 : ℝ) 1 → e (T (1 - t) (σ s)) ∉ R := fun hs hm =>
    (hmid s hs).2 (((hA' _).1 (hmid s hs).1).2 (hstay hm ▸ hm))
  refine ⟨(hA' _).2 ⟨heA _, fun hm => ?_⟩, fun hs hm => hoff hs (hKR hm)⟩
  show e (T (1 - t) (σ s)) ∈ range K
  rw [hstay hm]
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs' with rfl | rfl | hs
  exacts [h0, h1, absurd hm (hoff hs)]

omit [RiemannSurface S] [CompactSpace S] in
/-- A handleslide of the circles of one side off a closed set `R` keeps their discs off `R` and,
for every knot in `R`, the shadows in the part `A'` of the side which meets `R` in the knot only. -/
theorem discs_and_shadows_of_handleslide [T2Space S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
    {R : Set M.carrier} (hR : IsClosed R) (he : IsEmbedding e) (heA : ∀ x, e x ∈ A)
    (hγ : ∀ i, IsEmbedding (γ i)) (hγ' : ∀ j, Continuous (γ' j))
    (h : IsSmoothHandleslide (e ⁻¹' R) γ γ')
    (hd : ∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A \ R ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (γ i u)) :
    (∀ j, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A \ R ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (γ' j u)) ∧
    ∀ {K : Circle → M.carrier} {A' : Set M.carrier}, range K ⊆ R →
      (∀ x, x ∈ A' ↔ x ∈ A ∧ (x ∈ R → x ∈ range K)) →
      ∀ θ θ', HasShadow K A' e (⋃ i, range (γ i)) θ θ' →
        HasShadow K A' e (⋃ j, range (γ' j)) θ θ' := by
  obtain ⟨π, i, j, hij, hsame, U, P, hU, hsub, hinj, hP, hdiff, havoid, hdis, hbd⟩ := h
  have ho : ∀ O ⊆ U, IsOpen O → IsOpen (P '' O) := fun O hOU hO =>
    Manifold.isOpen_image_of_isLocalDiffeomorphAt hO fun x hx =>
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        (Filter.eventually_of_mem (hU.mem_nhds (hOU hx)) fun y hy =>
          hP.contMDiffAt (hU.mem_nhds hy))
        ⟨hdiff x (hOU hx), surjective_of_injective_plane (hdiff x (hOU hx))⟩
  have hbd' : boundaryImages P = {range (γ i), range (γ j), range (γ' (π j))} := hbd
  obtain
    ⟨U', P', ρ₀, a, ρ, hU', hc', hi', ho', hρ, hin, hsep, h0, hQ', hrange, hout, hholes, hall⟩ :=
    exists_pants_outer hU hP.continuousOn hinj ho hsub
      (show range (γ' (π j)) ∈ boundaryImages P by rw [hbd']; simp)
  have hρ₀ : 0 < ρ₀ := by
    obtain ⟨k, -⟩ := h0
    linarith [hin k, hρ k, norm_nonneg (a k)]
  have hcircle : ∀ (c : ℂ) {r : ℝ}, 0 < r →
      range (fun u : Circle => c + r • (u : ℂ)) = Metric.sphere c r := by
    intro c r hr
    ext z
    rw [mem_sphere_iff_norm]
    refine ⟨?_, fun hz => ⟨⟨r⁻¹ • (z - c), mem_sphere_zero_iff_norm.2 ?_⟩, ?_⟩⟩
    · rintro ⟨u, rfl⟩
      rw [add_sub_cancel_left, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le]
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, hz, inv_mul_cancel₀ hr.ne']
    · show c + r • (r⁻¹ • (z - c)) = z
      rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
  have hhole : ∀ k, P' '' Metric.sphere (a k) (ρ k) = range (γ i) ∨
      P' '' Metric.sphere (a k) (ρ k) = range (γ j) := fun k => by
    have hk := hholes k
    rw [hbd'] at hk
    rcases hk with hk | hk | hk
    · exact Or.inl hk
    · exact Or.inr hk
    · -- a hole does not go to the outer image
      exfalso
      obtain ⟨x, hx⟩ : (Metric.sphere (a k) (ρ k)).Nonempty :=
        NormedSpace.sphere_nonempty.2 (hρ k).le
      obtain ⟨y, hy, hxy⟩ := (hk.trans hout.symm).le (mem_image_of_mem P' hx)
      have hyQ : y ∈ holedDisc a ρ ρ₀ := ⟨(mem_sphere_zero_iff_norm.1 hy).le,
        fun l => (lt_dist_hole (hin l) (mem_sphere_zero_iff_norm.1 hy).ge).le⟩
      have hxQ : x ∈ holedDisc a ρ ρ₀ := by
        refine ⟨?_, fun l => ?_⟩
        · have := norm_sub_norm_le x (a k)
          rw [← dist_eq_norm, Metric.mem_sphere.1 hx] at this
          linarith [hin k]
        · have h' := dist_triangle_left (a 0) (a 1) x
          have hx' := Metric.mem_sphere.1 hx
          fin_cases l <;> fin_cases k <;> simp at * <;> linarith
      rw [hi' (hQ' hyQ) (hQ' hxQ) hxy] at hy
      exact absurd (Metric.mem_sphere.1 hx)
        (lt_dist_hole (hin k) (mem_sphere_zero_iff_norm.1 hy).ge).ne'
  set B : Set M.carrier := A \ R
  set obs : Set S := e ⁻¹' R ∪ ⋃ l ∈ {l | l ≠ i ∧ l ≠ j}, range (γ l) with hobsd
  have hobs : IsClosed obs := (hR.preimage he.continuous).union
    ((toFinite _).isClosed_biUnion fun l _ => (isCompact_range (hγ l).continuous).isClosed)
  have hdisj : ∀ w ∈ holedDisc a ρ ρ₀, P' w ∉ obs := by
    rintro w hw (hm | hm)
    · exact disjoint_left.1 havoid (hrange w hw) hm
    · obtain ⟨l, hl, hlm⟩ := mem_iUnion₂.1 hm
      exact disjoint_left.1 (hdis l hl.1 hl.2) (hrange w hw) hlm
  have hcont : ∀ (c : ℂ) (r : ℝ), 0 < r → (∀ z ∈ Metric.sphere c r, z ∈ U') →
      Continuous fun u : Circle => P' (c + r • (u : ℂ)) := fun c r hr hz =>
    hc'.comp_continuous (by fun_prop) fun u => hz _ ((hcircle c hr).le (mem_range_self u))
  have hrim : ∀ z ∈ Metric.sphere (0 : ℂ) ρ₀, z ∈ holedDisc a ρ ρ₀ := fun z hz =>
    ⟨(mem_sphere_zero_iff_norm.1 hz).le,
      fun l => (lt_dist_hole (hin l) (mem_sphere_zero_iff_norm.1 hz).ge).le⟩
  have hcap : ∀ k, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ B ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u →
        F ζ = e (P' (a k + ρ k • (u : ℂ))) := by
    intro k
    have hsubU : ∀ z ∈ Metric.sphere (a k) (ρ k), z ∈ U' := by
      intro z hz
      refine hQ' ⟨?_, fun l => ?_⟩
      · have := norm_sub_norm_le z (a k)
        rw [← dist_eq_norm, Metric.mem_sphere.1 hz] at this
        linarith [hin k]
      · have h' := dist_triangle_left (a 0) (a 1) z
        have hz' := Metric.mem_sphere.1 hz
        fin_cases l <;> fin_cases k <;> simp at * <;> linarith
    have hr : range (fun u : Circle => P' (a k + ρ k • (u : ℂ))) =
        P' '' Metric.sphere (a k) (ρ k) := by
      rw [← hcircle (a k) (hρ k), ← range_comp]
      rfl
    obtain ⟨l, hl⟩ : ∃ l, range (fun u : Circle => P' (a k + ρ k • (u : ℂ))) = range (γ l) :=
      (hhole k).elim (fun h' => ⟨i, hr.trans h'⟩) fun h' => ⟨j, hr.trans h'⟩
    exact exists_disc_of_range_eq (g := fun u => e (P' (a k + ρ k • (u : ℂ)))) (he.comp (hγ l))
      (he.continuous.comp (hcont _ _ (hρ k) hsubU))
      (by rw [show (fun u : Circle => e (P' (a k + ρ k • (u : ℂ)))) =
            e ∘ fun u : Circle => P' (a k + ρ k • (u : ℂ)) from rfl, range_comp, range_comp, hl])
      (hd l)
  obtain ⟨houter, hpush⟩ := exists_cap_of_holes hU' hc' hi' ho' hρ hin hsep h0 hQ' hobs hdisj
    he.continuous (B := B) (fun x hx => ⟨heA x, fun hx' => hx (Or.inl hx')⟩) hcap
  refine ⟨fun l' => ?_, fun {K A'} hKR hA' θ θ' hs =>
    hs.prepend fun σ hσ hav h0' h1' hmid => ?_⟩
  · obtain ⟨l, rfl⟩ := π.surjective l'
    by_cases hl : l = j
    · subst hl
      have hemb : IsEmbedding fun u : Circle => e (P' (ρ₀ • (u : ℂ))) := by
        refine he.comp (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
        · simpa using hcont 0 ρ₀ hρ₀ fun z hz => hQ' (hrim z hz)
        · intro u v huv
          have hm : ∀ u : Circle, ρ₀ • (u : ℂ) ∈ holedDisc a ρ ρ₀ := fun u =>
            hrim _ (mem_sphere_zero_iff_norm.2
              (by rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hρ₀.le]))
          exact Circle.ext (smul_right_injective ℂ hρ₀.ne' (hi' (hQ' (hm u)) (hQ' (hm v)) huv))
      refine exists_disc_of_range_eq (g := fun u => e (γ' (π l) u)) hemb
        (he.continuous.comp (hγ' _)) ?_ houter
      rw [show (fun u => e (γ' (π l) u)) = e ∘ γ' (π l) from rfl, range_comp, ← hout,
        ← hcircle 0 hρ₀, ← range_comp, ← range_comp]
      simp only [zero_add]
      exact Subset.rfl
    · exact exists_disc_of_range_eq (g := fun u => e (γ' (π l) u)) (he.comp (hγ l))
        (he.continuous.comp (hγ' _))
        (by rw [show (fun u => e (γ' (π l) u)) = e ∘ γ' (π l) from rfl, range_comp, range_comp,
              hsame l hl]) (hd l)
  · have hσhole : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, σ s ∉ P' '' Metric.sphere (a k) (ρ k) := by
      intro s hs k hm
      rcases hhole k with h' | h' <;> rw [h'] at hm <;> exact hav s hs (mem_iUnion.2 ⟨_, hm⟩)
    obtain ⟨σ', H, hσ', hH, hσ'out, hedge, hends, hin'⟩ :=
      hpush σ hσ hσhole (Or.inl (hKR h0')) (Or.inl (hKR h1'))
    refine ⟨σ', H, hσ', hH, fun s hs hm => ?_, hedge, hends, fun s hs t ht => ?_⟩
    · obtain ⟨hC, hrest⟩ := hσ'out s hs
      obtain ⟨l', hl'⟩ := mem_iUnion.1 hm
      obtain ⟨l, rfl⟩ := π.surjective l'
      by_cases hlj : l = j
      · subst hlj
        exact hC (hout.ge hl')
      rw [hsame l hlj] at hl'
      rcases hrest with heq | ⟨hobs', hholes'⟩
      · exact hav s hs (mem_iUnion.2 ⟨l, heq ▸ hl'⟩)
      by_cases hli : l = i
      · subst hli
        rcases hall (range (γ l)) (by rw [hbd']; simp) with h' | ⟨k, h'⟩
        · exact hC (hout.ge (h'.le hl'))
        · exact hholes' k (h'.le hl')
      · exact hobs' (Or.inr (mem_iUnion₂.2 ⟨l, ⟨hli, hlj⟩, hl'⟩))
    · rcases hin' s hs t ht with h' | h'
      · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
        · exact ⟨h' ▸ (hA' _).2 ⟨heA _, fun _ => h0'⟩, fun h => absurd h.1 (lt_irrefl _)⟩
        · exact ⟨h' ▸ (hA' _).2 ⟨heA _, fun _ => h1'⟩, fun h => absurd h.2 (lt_irrefl _)⟩
        · exact ⟨h' ▸ (hmid s hs').1, fun _ => h' ▸ (hmid s hs').2⟩
      · exact ⟨(hA' _).2 ⟨h'.1, fun h => absurd h h'.2⟩, fun _ hm => h'.2 (hKR hm)⟩

omit [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] in
/-- Families with the same circles have the same discs and shadows. -/
theorem discs_and_shadows_of_range_eq {R : Set M.carrier} (he : IsEmbedding e)
    (hγ : ∀ i, IsEmbedding (γ i)) (hγ' : ∀ j, Continuous (γ' j))
    (h : range (range ∘ γ) = range (range ∘ γ'))
    (hd : ∀ i, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A \ R ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (γ i u)) :
    (∀ j, ∃ F : C(Metric.closedBall (0 : ℂ) 1, M.carrier), range F ⊆ A \ R ∧
      ∀ (ζ : Metric.closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (γ' j u)) ∧
    ∀ {K : Circle → M.carrier} {A' : Set M.carrier} θ θ',
      HasShadow K A' e (⋃ i, range (γ i)) θ θ' → HasShadow K A' e (⋃ j, range (γ' j)) θ θ' := by
  refine ⟨fun l' => ?_, fun θ θ' hs => hs.mono ?_⟩
  · obtain ⟨l, hl : range (γ l) = range (γ' l')⟩ := h.ge (mem_range_self l')
    exact exists_disc_of_range_eq (g := fun u => e (γ' l' u)) (he.comp (hγ l))
      (he.continuous.comp (hγ' _))
      (by rw [show (fun u => e (γ' l' u)) = e ∘ γ' l' from rfl, range_comp, range_comp, hl]) (hd l)
  · exact iUnion_subset fun l' => by
      obtain ⟨l, hl : range (γ l) = range (γ' l')⟩ := h.ge (mem_range_self l')
      exact hl ▸ subset_iUnion (fun i => range (γ i)) l

end FurtherProofs.DInvariant.FloerAnalysis.BP

end
