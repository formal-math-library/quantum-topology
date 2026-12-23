import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Match.BandPuncture
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Match.SquashHomotopy

/-!
# The relation on the squashed surface

Let the points where a closed cochain of a surface is not defined be finitely many points off the
circles of a triple and points of closed discs which are inside.  Pulled back by the map squashing
each disc from a centre, the cochain lives off these points and the centres.  So its values on
the squashed circles, weighted by the jumps of a periodic domain, are its values round the points
weighted by those of the domain, and its value round a centre is the difference of those on the
two squashed edges of a strip that holds it.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.sum_periodic_squash_eq`: the relation.
-/

open Set Function Metric Filter AlgebraicTopology FloerAnalysis FloerAnalysis.Isotopy HeegaardFloer
  HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk

open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {P : S → ℤ} {ja jb jc : Fin d → ℤ}
  {κ : Type} [Fintype κ] {e : κ → OpenPartialHomeomorph S ℂ}

omit [RiemannSurface S] [CompactSpace S] in
/-- The circles round finitely many points in disjoint discs, off all of them. -/
theorem exists_coordLoops {E : Finset S} {r : S → ℝ}
    (hr : ∀ p ∈ E, 0 < r p ∧ closedBall (chartAt ℂ p p) (r p) ⊆ (chartAt ℂ p).target)
    (hdisj : (E : Set S).PairwiseDisjoint
      fun p => (chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) (r p)) :
    ∃ ρ : E → C(Circle, ↥(E : Set S)ᶜ), ∀ p w, (ρ p w : S) = coordCircle (p : S) (r p) w := by
  have hball : ∀ (p : E) (w : Circle),
      chartAt ℂ (p : S) p + r p * (w : ℂ) ∈ closedBall (chartAt ℂ (p : S) p) (r p) := fun p w => by
    simp [Complex.norm_real, abs_of_pos (hr p p.2).1, Circle.norm_coe]
  have hmem : ∀ (p : E) w, coordCircle (p : S) (r p) w ∈ (E : Set S)ᶜ := fun p w hm => by
    have heq : coordCircle (p : S) (r p) w = p := by
      by_contra hne
      exact disjoint_left.1 (hdisj p.2 hm (Ne.symm hne)) ⟨_, hball p w, rfl⟩ ⟨_,
        mem_closedBall_self (hr _ hm).1.le, (chartAt ℂ _).left_inv (mem_chart_source ℂ _)⟩
    have := congrArg (chartAt ℂ (p : S)) heq
    rw [coordCircle, (chartAt ℂ (p : S)).right_inv ((hr p p.2).2 (hball p w)), add_eq_left,
      mul_eq_zero] at this
    rcases this with h' | h'
    · exact (hr p p.2).1.ne' (by exact_mod_cast h')
    · exact Circle.coe_ne_zero w h'
  exact ⟨fun p => ⟨fun w => ⟨_, hmem p w⟩,
    (((chartAt ℂ (p : S)).continuousOn_symm.mono (hr p p.2).2).comp_continuous (by fun_prop)
      (hball p)).subtype_mk _⟩, fun _ _ => rfl⟩

open scoped Classical in
/-- **The relation on the squashed surface.**  `va`, `vb`, `vc` are the values on the squashed
circles, `zv` those round the points, and `cv` those round the centres of nonzero weight. -/
theorem sum_periodic_squash_eq (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hac : Crosses a c) (hbc : Crosses b c)
    (hP : HasPeriodicBoundary a b c z P ja jb jc) (he : ∀ k, closedBall (0 : ℂ) 1 ⊆ (e k).target)
    (hd : Pairwise fun j k => Disjoint (closedDisc e j) (closedDisc e k))
    {q : κ → ℂ} (hq : ∀ k, ‖q k‖ < 1) (hqoff : ∀ k, (e k).symm (q k) ∈ offTriple a b c)
    {Zs : Finset S} (hZoff : ∀ p ∈ Zs, p ∈ offTriple a b c)
    (hZd : ∀ p ∈ Zs, ∀ k, p ∉ closedDisc e k) {B : Set S}
    (hB : ∀ p ∈ B, (∀ k, p ∉ openDisc e k) → p ∈ Zs)
    {φ : singularCochain ↥Bᶜ ℚ 1} (hφ : singularCoboundary ℚ ↥Bᶜ ℚ 1 φ = 0)
    {va vb vc : Fin d → ℚ}
    (hva : ∀ i (g : C(Circle, ↥Bᶜ)), (∀ w, (g w : S) = squash e q (a i w)) →
      loopValue φ g = va i)
    (hvb : ∀ i (g : C(Circle, ↥Bᶜ)), (∀ w, (g w : S) = squash e q (b i w)) →
      loopValue φ g = vb i)
    (hvc : ∀ i (g : C(Circle, ↥Bᶜ)), (∀ w, (g w : S) = squash e q (c i w)) →
      loopValue φ g = vc i)
    {zv : S → ℚ} (hzv : ∀ p ∈ Zs, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ g : C(Circle, ↥Bᶜ),
      (∀ w, (g w : S) = squash e q (coordCircle p r w)) → loopValue φ g = zv p)
    {cv : κ → ℚ}
    (hcv : ∀ k, P ((e k).symm (q k)) = 0 ∨ ∃ (Γ : ℝ × ℝ → S) (o : ℤ) (h : ℝ) (vn vp : ℚ),
      IsBand Γ ∧ (o = 1 ∨ o = -1) ∧
      (∀ p : ℝ × ℝ, |p.2| < 1 →
        0 < (o : ℝ) * (conj (bandDeriv Γ p (1, 0)) * bandDeriv Γ p (0, 1)).im) ∧
      0 < h ∧ h < 1 ∧ (e k).symm (q k) ∈ Γ '' (univ ×ˢ Ioo (-h) h) ∧
      (∀ p ∈ Zs, p ∉ Γ '' (univ ×ˢ Icc (-h) h)) ∧
      (∀ l, l ≠ k → (e l).symm (q l) ∉ Γ '' (univ ×ˢ Icc (-h) h)) ∧
      (∀ g : C(Circle, ↥Bᶜ), (∀ t : ℝ, (g (Circle.exp t) : S) = squash e q (Γ (t, -h))) →
        loopValue φ g = vn) ∧
      (∀ g : C(Circle, ↥Bᶜ), (∀ t : ℝ, (g (Circle.exp t) : S) = squash e q (Γ (t, h))) →
        loopValue φ g = vp) ∧ (o : ℚ) * cv k = vn - vp) :
    ∑ i, (ja i : ℚ) * va i + ∑ i, (jb i : ℚ) * vb i + ∑ i, (jc i : ℚ) * vc i =
      ∑ p ∈ Zs, (P p : ℚ) * zv p + ∑ k, (P ((e k).symm (q k)) : ℚ) * cv k := by
  set cp : κ → S := fun k => (e k).symm (q k) with hcp
  have hcd : ∀ k, cp k ∈ closedDisc e k := fun k =>
    ⟨q k, mem_closedBall_zero_iff.2 (hq k).le, rfl⟩
  have hcinj : Injective cp := fun j k h => by
    by_contra hne
    exact disjoint_left.1 (hd hne) (hcd j) (h ▸ hcd k)
  have hcZ : ∀ k, cp k ∉ Zs := fun k h => hZd _ h k (hcd k)
  set E : Finset S := Zs ∪ Finset.univ.image cp with hE
  have hEk : ∀ k, cp k ∈ E := fun k =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  have hEoff : ∀ p ∈ E, p ∈ offTriple a b c := fun p hp => by
    rcases Finset.mem_union.1 hp with h | h
    · exact hZoff p h
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 h
      exact hqoff k
  have hBs : ∀ k u, ‖u‖ = 1 → (e k).symm u ∉ B := fun k u hu hBu => by
    have hu1 : u ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hu.le
    refine hZd _ (hB _ hBu fun j hj => ?_) k ⟨u, hu1, rfl⟩
    obtain ⟨v, hv, hvu⟩ := hj
    obtain rfl : j = k := by
      by_contra hne
      exact disjoint_left.1 (hd hne) ⟨v, ball_subset_closedBall hv, hvu⟩ ⟨u, hu1, rfl⟩
    rw [(e j).symm.injOn (he j (ball_subset_closedBall hv)) (he j hu1) hvu,
      mem_ball_zero_iff, hu] at hv
    exact lt_irrefl _ hv
  obtain ⟨sq, hsq⟩ := exists_squashMap he hd hq (E := (E : Set S)) hEk
    (fun p hp h => Finset.mem_union_left _ (hB p hp h)) hBs
  -- the pulled back cochain
  set φ' := singularCochainMap ℚ ℚ 1 sq φ with hφ'
  have hφc : singularCoboundary ℚ _ ℚ 1 φ' = 0 := by
    rw [hφ', ← singularCochainMap_singularCoboundary, hφ, map_zero]
  have hval : ∀ f : C(Circle, ↥(E : Set S)ᶜ),
      loopValue φ' f = loopValue φ (sq.comp f) := fun f => loopValue_map ..
  -- lines of strips
  have hlineE : ∀ {Γ : ℝ × ℝ → S} {h : ℝ} {k : κ}, IsBand Γ → 0 < h → h < 1 →
      cp k ∈ Γ '' (univ ×ˢ Ioo (-h) h) → (∀ p ∈ Zs, p ∉ Γ '' (univ ×ˢ Icc (-h) h)) →
      (∀ l, l ≠ k → cp l ∉ Γ '' (univ ×ˢ Icc (-h) h)) →
      ∀ (t y : ℝ), y = h ∨ y = -h → Γ (t, y) ∉ E := by
    intro Γ h k hΓ h0 h1 hck hZ hl t y hy hmem
    have hyI : y ∈ Icc (-h) h := by rcases hy with rfl | rfl <;> constructor <;> linarith
    rcases Finset.mem_union.1 hmem with h' | h'
    · exact hZ _ h' ⟨(t, y), ⟨mem_univ _, hyI⟩, rfl⟩
    · obtain ⟨l, -, hle⟩ := Finset.mem_image.1 h'
      by_cases hlk : l = k
      · subst hlk
        obtain ⟨⟨t', y'⟩, ⟨-, hy'⟩, e'⟩ := hck
        have : y' = y := (hΓ.injective (t', y') (t, y)
          (abs_lt.2 ⟨by linarith [hy'.1], by linarith [hy'.2]⟩)
          (abs_lt.2 ⟨by linarith [hyI.1], by linarith [hyI.2]⟩) (e'.trans hle)).1
        rcases hy with rfl | rfl <;> subst this <;> linarith [hy'.1, hy'.2]
      · exact hl l hlk (hle ▸ ⟨(t, y), ⟨mem_univ _, hyI⟩, rfl⟩)
  -- one closed set of all lines
  have hK : ∀ k, ∃ K : Set S, IsClosed K ∧ (∀ p ∈ E, p ∉ K) ∧
      (P (cp k) = 0 ∨ ∀ (ρ : E → C(Circle, ↥(E : Set S)ᶜ)) (r : S → ℝ),
        (∀ p ∈ E, 0 < r p ∧ closedBall (chartAt ℂ p p) (r p) ⊆ (chartAt ℂ p).target) →
        (E : Set S).PairwiseDisjoint
          (fun p => (chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) (r p)) →
        (∀ p ∈ E, Disjoint ((chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) (r p)) K) →
        (∀ p w, (ρ p w : S) = coordCircle (p : S) (r p) w) →
        loopValue φ' (ρ ⟨cp k, hEk k⟩) = cv k) := by
    intro k
    rcases hcv k with h0 | ⟨Γ, o, h, vn, vp, hΓ, ho, hor, h0, h1, hck, hZ, hl, hn, hp, hcvk⟩
    · exact ⟨∅, isClosed_empty, fun p _ => id, Or.inl h0⟩
    set K : Set S := Γ '' (univ ×ˢ Icc h h) ∪ Γ '' (univ ×ˢ Icc (-h) (-h)) with hKdef
    refine ⟨K, (isCompact_image_strip hΓ _ _).isClosed.union
      (isCompact_image_strip hΓ _ _).isClosed, fun p hpE => ?_, Or.inr ?_⟩
    · rintro (⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩ | ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩)
      exacts [hlineE hΓ h0 h1 hck hZ hl t y (Or.inl (le_antisymm hy.2 hy.1)) hpE,
        hlineE hΓ h0 h1 hck hZ hl t y (Or.inr (le_antisymm hy.2 hy.1)) hpE]
    intro ρ r hr hdisj hrK hρ
    have hloop : ∀ y : ℝ, y = h ∨ y = -h → ∃ f : C(Circle, ↥(E : Set S)ᶜ),
        ∀ t : ℝ, (f (Circle.exp t) : S) = Γ (t, y) := fun y hy => by
      have hc : ∀ t, Γ (Complex.arg (Circle.exp t : ℂ), y) = Γ (t, y) := fun t => by
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
        rw [hm, hΓ.periodic_int]
      refine ⟨⟨fun w => ⟨Γ (Complex.arg (w : ℂ), y), hlineE hΓ h0 h1 hck hZ hl _ y hy⟩, ?_⟩, hc⟩
      exact Continuous.subtype_mk (isQuotientMap_exp.continuous_iff.2
        ((hΓ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)).congr
          fun t => by simp only [comp_apply, id]; exact (hc t).symm)) _
    obtain ⟨γn, hγn⟩ := hloop (-h) (Or.inr rfl)
    obtain ⟨γp, hγp⟩ := hloop h (Or.inl rfl)
    have hd' := loopValue_lines_sub hΓ ho hor h0 h1 (hEk k) hck
      (fun p hp hne => by
        rcases Finset.mem_union.1 hp with h' | h'
        · exact hZ p h'
        · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 h'
          exact hl l fun hlk => hne (hlk ▸ rfl))
      hr hdisj (fun p hp t => ⟨fun hm => disjoint_left.1 (hrK p hp) hm
          (Or.inr ⟨(t, -h), ⟨mem_univ _, le_rfl, le_rfl⟩, rfl⟩),
        fun hm => disjoint_left.1 (hrK p hp) hm
          (Or.inl ⟨(t, h), ⟨mem_univ _, le_rfl, le_rfl⟩, rfl⟩)⟩) hφc hγn hγp hρ
    rw [hval, hval, hn _ (fun t => by rw [ContinuousMap.comp_apply, hsq, hγn]),
      hp _ (fun t => by rw [ContinuousMap.comp_apply, hsq, hγp]), ← hcvk] at hd'
    exact (mul_left_cancel₀ (by rcases ho with rfl | rfl <;> norm_num) hd').symm
  choose K hKc hKE hKv using hK
  -- the radii
  have hopen : IsOpen (offTriple a b c \ ⋃ k, K k) :=
    (((((isClosed_iUnion_of_finite ha.isClosed_range).union
      (isClosed_iUnion_of_finite hb.isClosed_range)).union
        (isClosed_iUnion_of_finite hc.isClosed_range)).isOpen_compl :) :
      IsOpen (offTriple a b c)).sdiff (isClosed_iUnion_of_finite hKc)
  obtain ⟨O, hO, hOd⟩ := E.finite_toSet.t2_separation
  have hrad : ∀ p : S, ∃ r : ℝ, p ∈ E → 0 < r ∧ closedBall (chartAt ℂ p p) r ⊆
      (chartAt ℂ p).target ∩ (chartAt ℂ p).symm ⁻¹' (O p ∩ (offTriple a b c \ ⋃ k, K k)) ∧
      (p ∈ Zs → ∀ g : C(Circle, ↥Bᶜ),
        (∀ w, (g w : S) = squash e q (coordCircle p r w)) → loopValue φ g = zv p) := by
    intro p
    by_cases hp : p ∈ E
    · obtain ⟨r₁, hr₁, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
        ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p))
        (((chartAt ℂ p).continuousAt_symm (mem_chart_target ℂ p)).preimage_mem_nhds
          (((hO p).2.inter hopen).mem_nhds (by
            rw [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
            exact ⟨(hO p).1, hEoff p hp, fun h => by
              obtain ⟨k, hk⟩ := mem_iUnion.1 h; exact hKE k p hp hk⟩))))
      have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, p ∈ Zs → ∀ g : C(Circle, ↥Bᶜ),
          (∀ w, (g w : S) = squash e q (coordCircle p r w)) → loopValue φ g = zv p := by
        by_cases hpZ : p ∈ Zs
        · exact (hzv p hpZ).mono fun r hr _ => hr
        · exact Eventually.of_forall fun r h => absurd h hpZ
      obtain ⟨r, hr, hw⟩ :=
        (Filter.Eventually.and (p := fun r => r ∈ Ioc 0 r₁) (Ioc_mem_nhdsGT hr₁) hev).exists
      exact ⟨r, fun _ => ⟨hr.1, (closedBall_subset_closedBall hr.2).trans hsub, hw⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose r hr using hrad
  set Dp : S → Set S := fun p => (chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) (r p) with hDp
  have hball : ∀ p ∈ E, 0 < r p ∧ closedBall (chartAt ℂ p p) (r p) ⊆ (chartAt ℂ p).target :=
    fun p hp => ⟨(hr p hp).1, (hr p hp).2.1.trans inter_subset_left⟩
  have hsubD : ∀ p ∈ E, Dp p ⊆ O p ∩ (offTriple a b c \ ⋃ k, K k) := fun p hp =>
    image_subset_iff.2 ((hr p hp).2.1.trans inter_subset_right)
  have hdisj : (E : Set S).PairwiseDisjoint Dp := fun p hp p' hp' hne =>
    ((hOd hp hp' hne).mono_left (fun x hx => (hsubD p hp hx).1)).mono_right
      fun x hx => (hsubD p' hp' hx).1
  obtain ⟨ρ, hρ⟩ := exists_coordLoops hball hdisj
  have hcirc : ∀ {g : Fin d → Circle → S}, IsCurveFamily g →
      (∀ p ∈ E, ∀ i w, g i w ≠ p) → ∀ i, ∃ f : C(Circle, ↥(E : Set S)ᶜ),
        ∀ w, (f w : S) = g i w := fun {g} hg hgE i =>
    ⟨⟨fun w => ⟨g i w, fun h => hgE _ h i w rfl⟩, (hg.continuous i).subtype_mk _⟩, fun _ => rfl⟩
  have hnot : ∀ p ∈ E, ∀ i w, a i w ≠ p ∧ b i w ≠ p ∧ c i w ≠ p := fun p hp i w => by
    have h := hEoff p hp
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;>
      simp [offTriple, Manifold3.circleSet] at h
    exacts [h.1.1 i w rfl, h.1.2 i w rfl, h.2 i w rfl]
  choose γa hγa using hcirc ha fun p hp i w => (hnot p hp i w).1
  choose γb hγb using hcirc hb fun p hp i w => (hnot p hp i w).2.1
  choose γc hγc using hcirc hc fun p hp i w => (hnot p hp i w).2.2
  have hrel := sum_periodic_loopValue_eq ha hb hc hab hac hbc hP (E := E) hball hdisj
    (fun p hp => (hsubD p hp).trans fun x hx => hx.2.1) hφc hγa hγb hγc (ρ := ρ) hρ
  have ea : ∀ i, loopValue φ' (γa i) = va i := fun i =>
    (hval _).trans (hva i _ fun w => by rw [ContinuousMap.comp_apply, hsq, hγa])
  have eb : ∀ i, loopValue φ' (γb i) = vb i := fun i =>
    (hval _).trans (hvb i _ fun w => by rw [ContinuousMap.comp_apply, hsq, hγb])
  have ec : ∀ i, loopValue φ' (γc i) = vc i := fun i =>
    (hval _).trans (hvc i _ fun w => by rw [ContinuousMap.comp_apply, hsq, hγc])
  simp only [ea, eb, ec] at hrel
  rw [hrel]
  set F : S → ℚ := fun p => if hp : p ∈ E then (P p : ℚ) * loopValue φ' (ρ ⟨p, hp⟩) else 0 with hF
  rw [show ∑ p : E, (P p : ℚ) * loopValue φ' (ρ p) = ∑ p ∈ E, F p by
      rw [← Finset.sum_coe_sort E F]
      exact Finset.sum_congr rfl fun p _ => by simp only [hF, p.2, ↓reduceDIte]]
  rw [hE, Finset.sum_union (Finset.disjoint_left.2 fun p hp hp' => by
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hp'
      exact hcZ k hp), Finset.sum_image fun j _ k _ h => hcinj h]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p hp => ?_)
    (Finset.sum_congr rfl fun k _ => ?_)
  · have hpE : p ∈ E := Finset.mem_union_left _ hp
    simp only [hF, hpE, ↓reduceDIte, hval]
    rw [(hr p hpE).2.2 hp _ fun w => by rw [ContinuousMap.comp_apply, hsq, hρ]]
  · simp only [hF, hEk k, ↓reduceDIte]
    rcases hKv k with h0 | hk
    · simp [hcp] at h0 ⊢
      simp [h0]
    · rw [hk ρ r hball hdisj (fun p hp => disjoint_left.2 fun x hx hxK =>
        (hsubD p hp hx).2.2 (mem_iUnion.2 ⟨k, hxK⟩)) hρ]

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite
