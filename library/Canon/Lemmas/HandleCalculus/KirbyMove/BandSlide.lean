/-
Band sums of dotted circles are handle slides of the framed link.
-/
import Canon.HandleCalculus.KirbyDiagram
import Canon.Kirby.HandleSlide
import Canon.Lemmas.HandleCalculus.KirbyDiagram.Basic
import Canon.Lemmas.HandleCalculus.KirbyMove.Direction
import Canon.Lemmas.Kirby.BandSumChart
import Canon.Lemmas.Kirby.SlideLink
import Canon.Lemmas.Kirby.SlideLinking
import Canon.Lemmas.Knot.LinkingNumber

/-!
# Band sums of dotted circles as handle slides

A band sum runs along each of its two knots in one direction: where the curves agree their
velocities differ by a factor of one sign.  So after reorienting the two circles a band sum of a
dotted circle and a parallel of another is a handle slide of the framed link, the framings and
the linking number of the two circles being zero.  The statement does not mention the discs of
the circles, so that it serves wherever the moves are defined with other conditions on them.

## Main results

* `HandleCalculus.exists_codirected`
* `HandleCalculus.isHandleSlideAt_of_isBandSum`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace

namespace HandleCalculus

/-- The three-sphere. -/
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Along a parametrization of an arc of one curve by another the velocities are proportional,
with a factor of the sign of the change of parameter. -/
theorem exists_deriv_eq_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : ℝ → E} {φ : ℝ → ℝ} {a b σ t : ℝ} {f' g' : E} (ht : t ∈ Icc a b) (hab : a < b)
    (hφ : ContinuousOn φ (Icc a b))
    (hmono : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u < v → 0 < σ * (φ v - φ u))
    (hfg : ∀ u ∈ Icc a b, f u = g (φ u)) (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' (φ t)) (hf0 : f' ≠ 0) (hg0 : g' ≠ 0) :
    ∃ c : ℝ, 0 < σ * c ∧ f' = c • g' := by
  set l := 𝓝[Icc a b \ {t}] t
  have : l.NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rcases eq_or_ne t a with rfl | h
    · have hs : Ioc t b ⊆ Icc t b \ {t} := fun x hx => ⟨Ioc_subset_Icc_self hx, hx.1.ne'⟩
      exact closure_mono hs (by rw [closure_Ioc hab.ne]; exact left_mem_Icc.2 hab.le)
    · have hat : a < t := lt_of_le_of_ne ht.1 (Ne.symm h)
      have hs : Ico a t ⊆ Icc a b \ {t} := fun x hx => ⟨⟨hx.1, hx.2.le.trans ht.2⟩, hx.2.ne⟩
      exact closure_mono hs (by rw [closure_Ico hat.ne]; exact right_mem_Icc.2 hat.le)
  have hne : ∀ u ∈ Icc a b \ {t}, 0 < σ * ((φ u - φ t) / (u - t)) := fun u hu => by
    rcases lt_or_gt_of_ne hu.2 with h | h
    · rw [← neg_sub (φ t), ← neg_sub t u, neg_div_neg_eq, mul_div_assoc']
      exact div_pos (hmono u hu.1 t ht h) (sub_pos.2 h)
    · rw [mul_div_assoc']
      exact div_pos (hmono t ht u hu.1 h) (sub_pos.2 h)
  have hto : Tendsto φ l (𝓝[≠] (φ t)) := tendsto_nhdsWithin_iff.2
    ⟨((hφ t ht).mono sdiff_subset),
      eventually_mem_nhdsWithin.mono fun u hu h => by
        have := hne u hu
        rw [mem_singleton_iff.1 h, sub_self, zero_div, mul_zero] at this
        exact this.false⟩
  have h₁ : Tendsto (slope f t) l (𝓝 f') :=
    hf.tendsto_slope.mono_left (nhdsWithin_mono _ fun u hu => hu.2)
  have h₂ : Tendsto (fun u => slope g (φ t) (φ u)) l (𝓝 g') := hg.tendsto_slope.comp hto
  have heq : ∀ᶠ u in l, slope f t u = ((φ u - φ t) / (u - t)) • slope g (φ t) (φ u) := by
    filter_upwards [eventually_mem_nhdsWithin] with u hu
    have hφu : φ u - φ t ≠ 0 := fun h => by
      have := hne u hu
      rw [h, zero_div, mul_zero] at this
      exact this.false
    rw [slope_def_module, slope_def_module, smul_smul, hfg u hu.1, hfg t ht, div_mul_eq_mul_div,
      mul_inv_cancel₀ hφu, one_div]
  -- the factor is read off with the velocity of the second curve
  have hgg : ⟪g', g'⟫ ≠ 0 := inner_self_ne_zero.2 hg0
  have hr : Tendsto (fun u => (φ u - φ t) / (u - t)) l (𝓝 (⟪g', f'⟫ / ⟪g', g'⟫)) := by
    refine Tendsto.congr' ?_ ((tendsto_const_nhds.inner h₁).div (tendsto_const_nhds.inner h₂) hgg)
    filter_upwards [heq, (tendsto_const_nhds.inner h₂).eventually_ne hgg] with u hu hu'
    simp only [Pi.div_apply]
    rw [hu, inner_smul_right, mul_div_assoc, div_self hu', mul_one]
  have hc := tendsto_nhds_unique h₁ ((hr.smul h₂).congr' (heq.mono fun u hu => hu.symm))
  refine ⟨_, ?_, hc⟩
  refine lt_of_le_of_ne (ge_of_tendsto (hr.const_mul σ)
    (eventually_mem_nhdsWithin.mono fun u hu => (hne u hu).le)) fun h => ?_
  rcases mul_eq_zero.1 h.symm with h | h
  · have := hmono a (left_mem_Icc.2 hab.le) b (right_mem_Icc.2 hab.le) hab
    rw [h, zero_mul] at this
    exact this.false
  · exact hf0 (by rw [hc, h, zero_smul])

/-- The velocity of a curve in the sphere as a vector of space. -/
private theorem coe_velocity {K : ℝ → S3} (hK : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ K) (t : ℝ) :
    HasDerivAt (fun s => (K s : EuclideanSpace ℝ (Fin 4)))
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) (K t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) K t (1 : ℝ))) t := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) (K t) :=
    contMDiff_coe_sphere.contMDiffAt.mdifferentiableAt one_ne_zero
  have h := (contMDiff_iff_contDiff.1 ((contMDiff_coe_sphere.of_le le_top).comp hK)).differentiable
    (by simp) t |>.hasDerivAt
  refine h.congr_deriv ?_
  rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv,
    mfderiv_comp t hd (hK.mdifferentiableAt (by simp))]
  rfl

/-- The velocity of a knot in the sphere is not zero as a vector of space. -/
private theorem coe_velocity_ne_zero (L : Knot.Link (𝓡 3) S3 1) (x : ℝ) :
    mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) (L 0 x)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L 0) x (1 : ℝ)) ≠ 0 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact fun h0 => L.mfderiv_ne_zero 0 x (ContinuousLinearMap.ext_ring
    (injective_mvfderiv_subtypeVal_sphere (L 0 x) (h0.trans (map_zero _).symm)))

/-- A derivative moved by a period. -/
private theorem hasDerivAt_of_period {f : ℝ → EuclideanSpace ℝ (Fin 4)}
    {v : EuclideanSpace ℝ (Fin 4)} {x y c : ℝ} (hp : ∀ z, f (z + c) = f z) (hy : y = x + c)
    (h : HasDerivAt f v y) : HasDerivAt f v x := by
  subst hy
  have h2 := HasDerivAt.comp_add_const x c h
  rwa [show (fun z => f (z + c)) = f from funext hp] at h2

/-- Vectors of the sphere at one point with proportional images in space are proportional. -/
private theorem eq_inv_smul_of_coe {p q : S3} {v : TangentSpace (𝓡 3) p}
    {w : TangentSpace (𝓡 3) q} {r : ℝ} (hpq : p = q) (hr : r ≠ 0)
    (h : mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) p v =
      r • mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) q w) : w = r⁻¹ • v := by
  subst hpq
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  rw [injective_mvfderiv_subtypeVal_sphere p (h.trans (map_smul _ r w).symm)]
  exact (inv_smul_smul₀ hr w).symm

/-- **A band sum runs along a knot in one direction**: a knot that contains another but an open
arc and avoids that arc is, after reversing the other or not, codirected with it. -/
theorem exists_codirected {K K₁ : Knot.Link (𝓡 3) S3 1} {e : ℝ → S3}
    (he : ContinuousOn e (Icc 0 1)) (hei : InjOn e (Icc 0 1))
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, e t ∈ range (K₁ 0))
    (hsub : range (K₁ 0) \ e '' Ioo 0 1 ⊆ range (K 0))
    (havoid : Disjoint (range (K 0)) (e '' Ioo 0 1)) :
    ∃ δ : Bool, ∀ K₁' : Knot.Link (𝓡 3) S3 1,
      (∀ t, K₁' 0 t = K₁ 0 (Knot.Link.flip δ t)) → Kirby.Codirected K K₁' := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hπ : 0 < 2 * Real.pi := Real.two_pi_pos
  have hper₁ := K₁.periodic 0
  have hinj₁ : ∀ s t, K₁ 0 s = K₁ 0 t → ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun s t h =>
    (K₁.injective h).2
  have hinj : ∀ s t, K 0 s = K 0 t → ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun s t h =>
    (K.injective h).2
  obtain ⟨s₁, s₂, h12, h21, hgap, harc⟩ :=
    Kirby.exists_arc_of_injOn (K₁.contMDiff 0).continuous hper₁ hinj₁ he hei hmem
  -- the arc is run through by the first knot
  obtain ⟨Φ, hΦ, hΦe⟩ := Knot.Link.exists_continuous_lift_of_range_subset
    (K.contMDiff 0).continuous (K.periodic 0) hinj
    (γ' := fun s => K₁ 0 (projIcc s₁ s₂ h12.le s))
    ((K₁.contMDiff 0).continuous.comp continuous_projIcc.subtype_val) (by
      rintro _ ⟨s, rfl⟩
      exact hsub ⟨mem_range_self _, harc _ (projIcc s₁ s₂ h12.le s).2⟩)
  have hΦe' : ∀ s ∈ Icc s₁ s₂, K₁ 0 s = K 0 (Φ s) := fun s hs => by
    have := hΦe s
    rwa [projIcc_of_mem h12.le hs] at this
  have hΦi : InjOn Φ (Icc s₁ s₂) := by
    intro s hs s' hs' h
    obtain ⟨k, hk⟩ := hinj₁ s s' (by rw [hΦe' s hs, hΦe' s' hs', h])
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact Kirby.ne_int_mul_two_pi_of_neg (by linarith [hs.1, hs'.2]) (by linarith) k hk
    · exact Kirby.ne_int_mul_two_pi_of_pos (by linarith) (by linarith [hs.2, hs'.1]) k hk
  obtain ⟨δ, hσ⟩ : ∃ δ : Bool, ∀ u ∈ Icc s₁ s₂, ∀ v ∈ Icc s₁ s₂, u < v →
      0 < (bif δ then (-1 : ℝ) else 1) * (Φ v - Φ u) := by
    rcases hΦ.continuousOn.strictMonoOn_of_injOn_Icc' h12.le hΦi with hm | hm
    · exact ⟨false, fun u hu v hv h => by simpa using hm hu hv h⟩
    · exact ⟨true, fun u hu v hv h => by simpa using hm hu hv h⟩
  -- every common point lies on the arc
  have hcong : ∀ u, K₁ 0 u ∈ range (K 0) → ∃ t ∈ Icc s₁ s₂, ∃ k : ℤ,
      u = t + k * (2 * Real.pi) := by
    intro u hu
    obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico hπ u s₁
    rw [zsmul_eq_mul] at hk
    rcases le_or_gt (u - k * (2 * Real.pi)) s₂ with h | h
    · exact ⟨_, ⟨hk.1, h⟩, k, by ring⟩
    -- otherwise it is an end of the arc
    obtain ⟨x, hx, hxe⟩ := hgap _ ⟨h.le, hk.2.le⟩
    rw [show K₁ 0 (u - k * (2 * Real.pi)) = K₁ 0 u from hper₁.sub_int_mul_eq k] at hxe
    have hend : ∀ y ∈ Icc (0 : ℝ) 1, y ∉ Ioo (0 : ℝ) 1 → y = 0 ∨ y = 1 := fun y hy hn =>
      (eq_or_lt_of_le hy.1).imp Eq.symm fun h0 =>
        (eq_or_lt_of_le hy.2).resolve_right fun h1 => hn ⟨h0, h1⟩
    have hx01 := hend x hx fun hx' =>
      Set.disjoint_left.1 havoid hu ⟨x, hx', hxe⟩
    obtain ⟨y, hy, hye⟩ := hgap s₂ ⟨le_rfl, h21.le⟩
    have hy01 := hend y hy fun hy' => harc s₂ (right_mem_Icc.2 h12.le) ⟨y, hy', hye⟩
    obtain ⟨z, hz, hze⟩ := hgap (s₁ + 2 * Real.pi) ⟨h21.le, le_rfl⟩
    rw [hper₁ s₁] at hze
    have hz01 := hend z hz fun hz' => harc s₁ (left_mem_Icc.2 h12.le) ⟨z, hz', hze⟩
    have hyz : y ≠ z := fun e' => by
      obtain ⟨m, hm⟩ := hinj₁ s₂ s₁ (hye.symm.trans (e' ▸ hze))
      exact Kirby.ne_int_mul_two_pi_of_pos (by linarith) (by linarith) m hm
    have : x = y ∨ x = z := by
      rcases hx01 with rfl | rfl <;> rcases hy01 with rfl | rfl <;>
        rcases hz01 with rfl | rfl <;> simp_all
    rcases this with rfl | rfl
    · obtain ⟨m, hm⟩ := hinj₁ u s₂ (hxe.symm.trans hye)
      exact ⟨s₂, right_mem_Icc.2 h12.le, m, by linarith⟩
    · obtain ⟨m, hm⟩ := hinj₁ u s₁ (hxe.symm.trans hze)
      exact ⟨s₁, left_mem_Icc.2 h12.le, m, by linarith⟩
  refine ⟨δ, fun K₁' hK₁' s t hst => ?_⟩
  rw [hK₁'] at hst
  obtain ⟨u, hu, k, hk⟩ := hcong (Knot.Link.flip δ t) ⟨s, hst⟩
  have hu₁ : K₁ 0 (Knot.Link.flip δ t) = K₁ 0 u := by
    rw [hk]; exact hper₁.int_mul k u
  obtain ⟨l, hl⟩ := hinj s (Φ u) (hst.trans (hu₁.trans (hΦe' u hu)))
  set κ : ℝ → EuclideanSpace ℝ (Fin 4) := fun s => (K 0 s : EuclideanSpace ℝ (Fin 4))
  set κ₁ : ℝ → EuclideanSpace ℝ (Fin 4) := fun s => (K₁ 0 s : EuclideanSpace ℝ (Fin 4))
  have hκper : ∀ m : ℤ, ∀ x, κ (x + m * (2 * Real.pi)) = κ x := fun m x =>
    congrArg Subtype.val ((K.periodic 0).int_mul m x)
  have hκ₁per : ∀ m : ℤ, ∀ x, κ₁ (x + m * (2 * Real.pi)) = κ₁ x := fun m x =>
    congrArg Subtype.val (hper₁.int_mul m x)
  have d₁ := coe_velocity (K₁.contMDiff 0) (Knot.Link.flip δ t)
  have d₁u := hasDerivAt_of_period (f := κ₁) (hκ₁per k) hk d₁
  have dΦ := hasDerivAt_of_period (f := κ) (x := Φ u) (hκper l) (by linarith)
    (coe_velocity (K.contMDiff 0) s)
  obtain ⟨c, hc, hcv⟩ := exists_deriv_eq_smul hu h12 hΦ.continuousOn hσ
    (fun x hx => congrArg Subtype.val (hΦe' x hx)) d₁u dΦ (coe_velocity_ne_zero K₁ _)
    (coe_velocity_ne_zero K s)
  -- back to the reoriented knot
  have d' := coe_velocity (K₁'.contMDiff 0) t
  have d'' : HasDerivAt (fun x => (K₁' 0 x : EuclideanSpace ℝ (Fin 4)))
      ((bif δ then (-1 : ℝ) else 1) • (c • mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) (K 0 s)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K 0) s (1 : ℝ)))) t := by
    rw [hcv] at d₁
    have hfl : HasDerivAt (Knot.Link.flip δ) (bif δ then (-1 : ℝ) else 1) t := by
      cases δ
      · exact hasDerivAt_id t
      · exact hasDerivAt_neg' t
    have := d₁.scomp t hfl
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun x =>
      congrArg Subtype.val (hK₁' x))
  have hpos : 0 < (bif δ then (-1 : ℝ) else 1) * c := hc
  refine ⟨((bif δ then (-1 : ℝ) else 1) * c)⁻¹, inv_pos.2 hpos, ?_⟩
  have hpt : K₁' 0 t = K 0 s := (hK₁' t).trans hst.symm
  have key := d'.unique d''
  rw [smul_smul] at key
  exact eq_inv_smul_of_coe hpt hpos.ne' key

/-- A tube of a link gives one of the link with some components reversed. -/
theorem exists_tube_reorient {n : ℕ} {L : Knot.Link (𝓡 3) S3 n} (T : Knot.Tube L)
    (ε : Fin n → Bool) :
    ∃ T' : Knot.Tube (L.reorient ε), ∀ k p, T' k p =
      T k ((bif ε k then Knot.Tube.halfTurn else ContinuousLinearEquiv.refl ℝ (ℝ × ℂ)) p) := by
  refine ⟨{
    toFun := fun k p =>
      T k ((bif ε k then Knot.Tube.halfTurn else ContinuousLinearEquiv.refl ℝ (ℝ × ℂ)) p)
    contMDiff' := fun k => Knot.Tube.contMDiff_comp_cle (T.contMDiff k) _
    periodic' := fun k t w => ?_
    mfderiv_injective' := fun k p =>
      Knot.Tube.mfderiv_comp_cle_injective (T.contMDiff k) _ p (T.mfderiv_injective k _)
    injective' := fun i j s t w w' h => ?_
    core' := fun k t => ?_ }, fun k p => rfl⟩
  · cases ε k
    · exact T.periodic k t w
    · show T k (-(t + 2 * Real.pi), _) = T k (-t, _)
      rw [← T.periodic k (-(t + 2 * Real.pi))]
      congr 2
      ring
  · obtain rfl : i = j := by
      cases hi : ε i <;> cases hj : ε j <;> rw [hi, hj] at h <;> exact (T.injective h).1
    cases hi : ε i <;> rw [hi] at h
    · exact ⟨rfl, (T.injective h).2⟩
    · obtain ⟨-, hw, k, hk⟩ := T.injective h
      refine ⟨rfl, (starRingEnd ℂ).injective hw, -k, ?_⟩
      simp at hk
      push_cast
      linarith
  · show _ = L k (Knot.Link.flip (ε k) t)
    cases ε k
    · exact T.core k t
    · show T k (-t, (starRingEnd ℂ) 0) = L k (-t)
      rw [map_zero, T.core]

/-- **A band sum of dotted circles is a handle slide of the framed link**, whatever discs they
span. -/
theorem isHandleSlideAt_of_isBandSum {D D' : KirbyDiagram}
    {e : Fin D.numComponents ≃ Fin D'.numComponents} {i j : Fin D.numComponents}
    (hd : D'.dotted = e '' D.dotted) (hij : i ≠ j) (hi : i ∈ D.dotted) (hj : j ∈ D.dotted)
    (hkeep : ∀ k, k ≠ i → D'.link.toLink (e k) = D.link.toLink k ∧
      D'.link.framing (e k) = D.link.framing k)
    (T : Knot.Tube D.link.toLink) (b : ℝ × ℝ → S3)
    (hlk : (T.corePair j).sphereLinkingNumber 0 1 = 0)
    (hbk : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ∀ k, k ≠ i → b p ∉ range (D.link.toLink k))
    (htube : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, b p ∉ T j '' (univ ×ˢ ball (0 : ℂ) 1))
    (hsum : Kirby.IsBandSum b (D.link.toLink.component i) (T.parallel j)
      (D'.link.toLink.component (e i))) :
    Kirby.IsHandleSlideAt e i j D.link D'.link := by
  classical
  obtain ⟨hband, hdisj, hsub, h₁, h₂, hne⟩ := id hsum
  obtain ⟨hb, hbi, -, hb₁, hb₂⟩ := hband
  have hedge : ∀ x : ℝ,
      b '' {p | p.1 = x ∧ p.2 ∈ Ioo (0 : ℝ) 1} = (fun t => b (x, t)) '' Ioo 0 1 := fun x => by
    ext y
    constructor
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
      exact ⟨q.2, hq2, by rw [← hq1]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨(x, t), ⟨rfl, ht⟩, rfl⟩
  have hdir : ∀ (x : ℝ) (K₁ : Knot.Link (𝓡 3) S3 1), x = 0 ∨ x = 1 →
      (∀ t ∈ Icc (0 : ℝ) 1, b (x, t) ∈ K₁.carrier) →
      K₁.carrier \ b '' {p | p.1 = x ∧ p.2 ∈ Ioo 0 1} ⊆
        (D'.link.toLink.component (e i)).carrier →
      ∃ δ : Bool, ∀ K₁' : Knot.Link (𝓡 3) S3 1,
        (∀ t, K₁' 0 t = K₁ 0 (Knot.Link.flip δ t)) →
          Kirby.Codirected (D'.link.toLink.component (e i)) K₁' := by
    intro x K₁ hx hxC hCK
    have hx' : x ∈ Icc (0 : ℝ) 1 := by rcases hx with rfl | rfl <;> simp
    rw [hedge, Kirby.carrier_eq_range_zero K₁,
      Kirby.carrier_eq_range_zero (D'.link.toLink.component (e i))] at hCK
    refine exists_codirected
      ((hb.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
      (fun t ht t' ht' he => (Prod.mk.inj (hbi ⟨⟨hx'.1, ht.1⟩, hx'.2, ht.2⟩
        ⟨⟨hx'.1, ht'.1⟩, hx'.2, ht'.2⟩ he)).2)
      (fun t ht => Kirby.carrier_eq_range_zero K₁ ▸ hxC t ht) hCK ?_
    rw [← Kirby.carrier_eq_range_zero (D'.link.toLink.component (e i))]
    refine hne.mono_right ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨(x, t), ⟨hx, ht⟩, rfl⟩
  obtain ⟨δ₁, hδ₁⟩ := hdir 0 (D.link.toLink.component i) (.inl rfl)
    (fun t ht => (hb₁ (0, t) ⟨⟨le_rfl, ht.1⟩, zero_le_one, ht.2⟩).2 rfl) h₁
  obtain ⟨δ₂, hδ₂⟩ := hdir 1 (T.parallel j) (.inr rfl)
    (fun t ht => (hb₂ (1, t) ⟨⟨zero_le_one, ht.1⟩, le_rfl, ht.2⟩).2 rfl) h₂
  set ε : Fin D.numComponents → Bool := update (fun _ => δ₂) i δ₁ with hε
  have hεj : ε j = δ₂ := by rw [hε, update_of_ne (Ne.symm hij)]
  have hεi : ε i = δ₁ := by rw [hε, update_self]
  obtain ⟨T', hT'⟩ := exists_tube_reorient T ε
  have hpar : ∀ t, T'.parallel j 0 t = T.parallel j 0 (Knot.Link.flip δ₂ t) := fun t => by
    show T' j (t, 1) = T j (_, 1)
    rw [hT', hεj]
    cases δ₂
    · rfl
    · show T j (-t, (starRingEnd ℂ) 1) = T j (-t, 1)
      rw [map_one]
  have hcore : T'.corePair j = (T.corePair j).reorient fun _ => δ₂ :=
    Knot.Link.ext fun l t => by
      show T' j (t, _) = T j (Knot.Link.flip δ₂ t, _)
      rw [hT', hεj]
      cases δ₂
      · rfl
      · show T j (-t, (starRingEnd ℂ) _) = T j (-t, _)
        rw [map_natCast]
  have hball : T' j '' (univ ×ˢ ball (0 : ℂ) 1) = T j '' (univ ×ˢ ball (0 : ℂ) 1) := by
    rw [show T' j = T j ∘ _ from funext (hT' j), image_comp]
    congr 1
    rw [hεj]
    cases δ₂
    · exact image_id _
    · ext ⟨s, w⟩
      constructor
      · rintro ⟨p, ⟨-, hp⟩, hps⟩
        rw [← hps]
        exact ⟨mem_univ _, by simpa [Complex.norm_conj] using hp⟩
      · rintro ⟨-, hw⟩
        exact ⟨(-s, (starRingEnd ℂ) w), ⟨mem_univ _, by simpa [Complex.norm_conj] using hw⟩,
          by simp⟩
  have hc₁ : ((D.link.toLink.reorient ε).component i).carrier =
      (D.link.toLink.component i).carrier := by
    rw [Knot.Link.carrier_component, Knot.Link.carrier_component]
    exact (show Surjective (Knot.Link.flip (ε i)) from fun t => ⟨_, Knot.Link.flip_flip _ t⟩)
      |>.range_comp (D.link.toLink i)
  have hc₂ : (T'.parallel j).carrier = (T.parallel j).carrier := by
    rw [Kirby.carrier_eq_range_zero (T'.parallel j), Kirby.carrier_eq_range_zero (T.parallel j)]
    rw [show (T'.parallel j) 0 = (T.parallel j 0) ∘ Knot.Link.flip δ₂ from funext hpar]
    exact (show Surjective (Knot.Link.flip δ₂) from fun t => ⟨_, Knot.Link.flip_flip _ t⟩)
      |>.range_comp _
  refine ⟨hij, hkeep, ε, T', b, ?_, hbk, fun p hp => hball ▸ htube p hp,
    hsum.of_carrier_eq hc₁ hc₂ rfl, hδ₁ _ fun t => ?_, hδ₂ _ hpar, ?_⟩
  · rw [hcore, Knot.Link.sphereLinkingNumber_reorient_of_eq (T.corePair j)
      (ε := fun _ => δ₂) (i := 0) (j := 1) rfl, hlk, D.framing_dotted j hj]
  · show D.link.toLink i (Knot.Link.flip (ε i) t) = D.link.toLink i (Knot.Link.flip δ₁ t)
    rw [hεi]
  · rw [D'.framing_dotted (e i) (hd ▸ mem_image_of_mem e hi), D.framing_dotted i hi,
      D.framing_dotted j hj, Knot.Link.sphereLinkingNumber_reorient,
      D.sphereLinkingNumber_eq_zero_of_mem_dotted hi hj]
    ring


end HandleCalculus

end
