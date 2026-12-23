/-
The values of vertical bands depend on the projections of their cores alone.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.PointValues

/-!
# Values of vertical bands

At a point of decorated space the value of a knot or an arc with vertical framing is read off a
lift of the projection of its core and off the velocity of this projection, whether the projection
crosses itself or not.  So the value of a link with vertical framing forgets all heights.

## Main results

* `FurtherTheory.RogerYang.knotValue_eq_of_core`, `arcBandValue_eq_of_core`: the values of bands.
* `FurtherTheory.RogerYang.exists_linkValue_of_core`: the values of links.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Topology Teichmuller FundamentalGroup Skein Skein.FrameSign
open Skein.RogerYang Skein.RogerYang.Classical

noncomputable section

namespace FurtherTheory.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {S : Type*} [TopologicalSpace S] {ι : S → Sbar} {j N : Sbar → EuclideanSpace ℝ (Fin 3)}
  {p : ℍ → S} {Γ : Subgroup SL(2, ℝ)} {β β' : ℝ × ℝ → Sbar × ℝ}

/-- The horizontal part of the velocity of a rectangle is the velocity of its projected core. -/
theorem mfderivWithin_core (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ β bandRect)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (fun s => (β (s, 0)).1) (Icc 0 1) t (1 : ℝ) =
      (coreVelocity β t).1 := by
  have hd : HasFDerivWithinAt (fun s : ℝ => ((s, 0) : ℝ × ℝ))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) (Icc 0 1) t :=
    ((hasFDerivAt_id t).prodMk (hasFDerivAt_const (0 : ℝ) t)).hasFDerivWithinAt
  have h2 := HasMFDerivWithinAt.comp (f := fun s : ℝ => ((s, 0) : ℝ × ℝ)) t
    ((hβ (t, 0) (core_mem_bandRect ht)).mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt hd.hasMFDerivWithinAt fun s hs => core_mem_bandRect hs
  have h3 := (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ)) (β (t, 0))).comp_hasMFDerivWithinAt t h2
  erw [h3.mfderivWithin ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t ht)]
  rfl

variable [IsManifold (𝓡 2) ∞ Sbar]

/-- **The value of a vertical knot** depends on the projection of its core alone. -/
theorem knotValue_eq_of_core (hΓ : IsSpinGroup ι j N p Γ) (hι : IsEmbedding ι)
    (hτ : IsParallelization ((𝓡 2).prod 𝓘(ℝ, ℝ)) (thickenedParallelization (𝓡 2) j N))
    (hN : Continuous N) {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
    {a : Fin m → ℝ × ℝ → Sbar × ℝ} {c' : Fin n' → ℝ × ℝ → Sbar × ℝ}
    {a' : Fin m' → ℝ × ℝ → Sbar × ℝ} (h : IsLinkParam (range ι)ᶜ c a)
    (h' : IsLinkParam (range ι)ᶜ c' a') (i : Fin n) (i' : Fin n')
    (hv : ∀ s t, |t| ≤ 1 → (c i (s, t)).1 = (c i (s, 0)).1)
    (hv' : ∀ s t, |t| ≤ 1 → (c' i' (s, t)).1 = (c' i' (s, 0)).1)
    (hc : ∀ s, (c i (s, 0)).1 = (c' i' (s, 0)).1) :
    knotValue ι j N p Γ (c i) = knotValue ι j N p Γ (c' i') := by
  obtain ⟨L, M, hM, hL, hLM, hval⟩ := exists_level_lift hΓ hι h i
  obtain ⟨⟨hs, hper, himm, -⟩, -⟩ := h
  obtain ⟨⟨hs', hper', himm', -⟩, -⟩ := h'
  rw [hval, knotValue_eq (β := c' i') hΓ hι.injective
      (l := L.comp ⟨fun s => (0, s), by fun_prop⟩)
      (fun s => (hL 0 s (by simp)).trans (hc s)) hM (by simpa using hLM 0 0),
    bandLoop_of_vertical hτ hN (hs i) (hper i) (fun s => himm i s 0 (by simp)) hv,
    bandLoop_of_vertical hτ hN (hs' i') (hper' i') (fun s => himm' i' s 0 (by simp)) hv']
  exact congrArg (fun k : ℝ → Sbar => (((seg (fun s => immersionFrame (𝓡 2) j N
    ⟨k s, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) k s (1 : ℝ)⟩) 0 1 : ℤˣ) : ℤ) : ℂ) * _) (funext hc)

/-- **The value of a vertical arc** depends on the projection of its core alone. -/
theorem arcBandValue_eq_of_core [T2Space Sbar] {H : Puncture ι → ℝ}
    {E : ∀ v, EndModel ι j N p Γ v (H v)} (hΓ : IsSpinGroup ι j N p Γ) (hι : IsEmbedding ι)
    (hfin : (range ι)ᶜ.Finite) (hj : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ j)
    (hN : Continuous N)
    (hinj : ∀ x, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (htr : ∀ x, N x ∉ range (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) j x))
    (hβ : IsLinkParam (range ι)ᶜ Fin.elim0 (fun _ : Fin 1 => β))
    (hβ' : IsLinkParam (range ι)ᶜ Fin.elim0 (fun _ : Fin 1 => β'))
    (hv : ∀ q ∈ bandRect, (β q).1 = (β (q.1, 0)).1)
    (hv' : ∀ q ∈ bandRect, (β' q).1 = (β' (q.1, 0)).1)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, (β (t, 0)).1 = (β' (t, 0)).1) :
    arcBandValue E β = arcBandValue E β' := by
  have hs : ∀ {β}, IsLinkParam (range ι)ᶜ Fin.elim0 (fun _ : Fin 1 => β) →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ β bandRect := fun {β} hβ => by
    obtain ⟨-, -, hs, -⟩ := hβ
    exact hs 0
  have hvel : ∀ t ∈ Icc (0 : ℝ) 1, (coreVelocity β t).1 = (coreVelocity β' t).1 := fun t ht => by
    rw [← mfderivWithin_core (hs hβ) ht, ← mfderivWithin_core (hs hβ') ht]
    exact congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => A 1)
      (mfderivWithin_congr hc (hc t ht))
  obtain ⟨V, -, hV, hflat⟩ := exists_flatten hj hN hinj htr hβ hv
  obtain ⟨V', -, hV', hflat'⟩ := exists_flatten hj hN hinj htr hβ' hv'
  have hVV : seg (fun t => vectorFrame j N (V t)) 0 1 = seg (fun t => vectorFrame j N (V' t)) 0 1 :=
    segValue_congr fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      refine congrArg _ (Subtype.ext ?_)
      rw [hV t ht, hV' t ht]
      exact Bundle.TotalSpace.ext (hc t ht) (heq_of_eq (hvel t ht))
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- a lift of the common core and its two ends
  obtain ⟨-, α, v₀, v₁, e₀, e₁, hα, hp, -, -⟩ := exists_isArcData (E := E) hι hfin hΓ hβ
  have hk : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun t => (β (t, 0)).1) (Icc 0 1) :=
    contMDiff_fst.comp_contMDiffOn ((hs hβ).comp (f := fun t : ℝ => ((t, 0) : ℝ × ℝ))
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn fun t ht => core_mem_bandRect ht)
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, (coreVelocity β t).1 ≠ 0 := fun t ht e => by
    have h := (V t).2
    rw [hV t ht] at h
    exact h e
  have hu := uniqueDiffOn_Icc zero_lt_one (0 : ℝ) h0
  have hrev : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht =>
    ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  have hd₀ := (hasDerivWithinAt_chart_core (hs hβ) (c := fun t => t) (c' := 1)
    (hasDerivWithinAt_id _ _) (mapsTo_id _)).derivWithin hu
  have hd₁ := (hasDerivWithinAt_chart_core (hs hβ) (c := fun t => 1 - t) (c' := -1)
    ((hasDerivWithinAt_id _ _).const_sub 1) hrev).derivWithin hu
  rw [one_smul, ← e₀] at hd₀
  simp only [sub_zero] at hd₁
  rw [neg_one_smul ℝ, ← e₁] at hd₁
  obtain ⟨-, θ₀, -, -, M₀, -, -, -, -, -, -, -, -, -, ⟨s₀, hs₀, hθ₀⟩, hvec₀⟩ :=
    (E v₀).exists_logEnd hΓ hι.injective hk e₀.symm (by rw [hd₀]; exact hne 0 h0) (α := α)
      one_half_pos (hα.mono fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
      fun t ht => hp t ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨-, θ₁, -, -, M₁, -, -, -, -, -, -, -, -, -, ⟨s₁, hs₁, hθ₁⟩, hvec₁⟩ :=
    (E v₁).exists_logEnd hΓ hι.injective (k := fun t => (β (1 - t, 0)).1)
      (hk.comp (contDiff_const.sub contDiff_id).contMDiff.contMDiffOn hrev)
      (by simpa using e₁.symm) (by rw [hd₁]; exact neg_ne_zero.2 (hne 1 h1))
      (α := fun t => α (1 - t)) one_half_pos
      (hα.comp (Continuous.continuousOn (by fun_prop))
        fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      fun t ht => hp (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [hd₀] at hθ₀
  replace hθ₁ : (coreVelocity β 1).1 = s₁ • planeDir (E v₁).coord (θ₁ + Real.pi) := by
    rw [planeDir_add_pi, smul_neg, ← hθ₁, hd₁, neg_neg]
  have hdet : ∀ (x y : ℤˣ) (X Y : ℝ × ℝ),
      vecDet ((x : ℤ) • X) ((y : ℤ) • Y) = ((x : ℤ) : ℝ) * ((y : ℤ) : ℝ) * vecDet X Y :=
    fun x y X Y => by
      rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl <;>
        simp [vecDet] <;> ring
  have key := hflat (E v₀).coord (E v₁).coord θ₀ (θ₁ + Real.pi) s₀ s₁ hs₀ hs₁ hθ₀ hθ₁
  have key' := hflat' (E v₀).coord (E v₁).coord θ₀ (θ₁ + Real.pi) s₀ s₁ hs₀ hs₁
    ((hvel 0 h0).symm.trans hθ₀) ((hvel 1 h1).symm.trans hθ₁)
  rw [← hc 0 h0, ← hc 1 h1, ← hVV, ← key, ← e₀, ← e₁] at key'
  rw [arcBandValue_eq (u := (_, _)) hΓ hι.injective hinj htr
      ⟨α, v₀, v₁, e₀, e₁, hα, hp, hvec₀ 0 (endSlope β 0), hvec₁ Real.pi (endSlope β 1)⟩,
    arcBandValue_eq (u := (_, _)) hΓ hι.injective hinj htr
      ⟨α, v₀, v₁, e₀.trans (hc 0 h0), e₁.trans (hc 1 h1), hα,
        fun t ht => (hp t ht).trans (hc t (Ioo_subset_Icc_self ht)),
        hvec₀ 0 (endSlope β' 0), hvec₁ Real.pi (endSlope β' 1)⟩]
  simp only [hdet, add_zero, Complex.ofReal_mul, Complex.ofReal_intCast, ← mul_assoc,
    ← Int.cast_mul, ← Units.val_mul]
  exact congrArg (fun x : ℤˣ => ((x : ℤ) : ℂ) * _) key'.symm

variable [T2Space Sbar] {g n : ℕ}

/-- **The values of links with vertical framing.**  At every point of decorated space there are
values of links that satisfy the relations at `q ^ (1/2) = 1`, extend the generalized traces of
the crossingless links, and are equal for two links with vertical framing over the same curves. -/
theorem exists_linkValue_of_core (o : Manifold.Orientation (𝓡 2) Sbar)
    (hS : Surface.IsPuncturedSurface ι g n) (hn : 1 ≤ n) (x : DecoratedSpace ι) :
    ∃ W : Link (range ι)ᶜ → ℂ,
      ((∀ L L', L.IsotopicB L' → W L = W L') ∧
        (∀ Lp LA LB, IsCrossingTriple o Lp LA LB → W Lp = W LA + W LB) ∧
        (∀ (v : ↥(range ι)ᶜ) Lp Ll Lr, IsPunctureTriple o v.1 Lp Ll Lr →
          ((x.horocycleLength ⟨v.1, v.2⟩).1 : ℂ) * W Lp = W Ll + W Lr) ∧
        (∀ L L', IsTrivialLoopUnion o L L' → W L' = -2 * W L) ∧
        (∀ (v : ↥(range ι)ᶜ) L L', IsPunctureLoopUnion o v.1 L L' → W L' = 2 * W L) ∧
        ∀ (L : Link (range ι)ᶜ) (p q : ℕ) (c : Fin p → ℝ × ℝ → Sbar × ℝ)
          (a : Fin q → ℝ × ℝ → Sbar × ℝ), L.IsCrossingless c a → W L = classicalValue x c a) ∧
      ∀ (L L' : Link (range ι)ᶜ) (p q : ℕ) (c c' : Fin p → ℝ × ℝ → Sbar × ℝ)
        (a a' : Fin q → ℝ × ℝ → Sbar × ℝ),
        IsLinkParam (range ι)ᶜ c a → L.1 = bandSystemSet c a →
        IsLinkParam (range ι)ᶜ c' a' → L'.1 = bandSystemSet c' a' →
        (∀ i s t, |t| ≤ 1 → (c i (s, t)).1 = (c' i (s, 0)).1 ∧
          (c' i (s, t)).1 = (c' i (s, 0)).1) →
        (∀ i, ∀ p ∈ bandRect, (a i p).1 = (a' i (p.1, 0)).1 ∧ (a' i p).1 = (a' i (p.1, 0)).1) →
        W L = W L' := by
  obtain ⟨p, hpA, j, N, D, Ψ, hx, hj, hN, hinj, htr, hτ, -, hD, hΨ, hΓ, ⟨E₀⟩⟩ :=
    exists_pointModels o hS hn x
  have hι : Topology.IsEmbedding ι := hS.2.1.isEmbedding
  obtain ⟨E, hE⟩ := exists_areSigned hι hS.2.2.1 hj hN hinj htr hD hΨ hΓ E₀
  have : T2Space S := hι.t2Space
  obtain ⟨W, hW, hiso, -, -⟩ := exists_linkValue_of_bandValue (V := (range ι)ᶜ)
    (knotValue ι j N p (spinLifts ι p Ψ)) (arcBandValue E) (knotValue_eq_of_reparam hΓ hι hτ)
    (arcBandValue_eq_of_reparam hι hS.2.2.1 hΓ hinj htr hτ) (knotValue_eq_of_family hΓ hι hτ)
    (arcBandValue_eq_of_family hι hS.2.2.1 hΓ hinj htr hτ)
  refine ⟨W, ⟨hiso, fun _ _ _ h => linkValue_crossingTriple hS hτ hΓ E hW h,
    fun v _ _ _ h => linkValue_puncture hι hS.2.2.1 hΓ hinj htr hτ
      (fun v => (x.horocycleLength v).2) hW v h,
    fun _ _ h => linkValue_trivialLoopUnion hW hΓ hι hτ h,
    fun _ _ _ h => linkValue_punctureLoopUnion hW hΓ hS hpA hτ h, fun L p q c a h => ?_⟩,
    fun L L' p q c c' a a' h e h' e' hc ha => ?_⟩
  · rw [hW L p q c a h.1 h.2.1, classicalValue]
    exact congrArg₂ _ (Finset.prod_congr rfl fun i _ => knotValue_eq_loopValue hΓ hι hτ hN hx h i)
      (Finset.prod_congr rfl fun k _ => arcBandValue_eq_arcValue_of_nonneg hS hΓ hx hinj htr h k
        (hE.nonneg_of_isCrossingless hι hS.2.2.1 hΓ hinj htr h k))
  · rw [hW L p q c a h e, hW L' p q c' a' h' e']
    have hc0 : ∀ i s, (c i (s, 0)).1 = (c' i (s, 0)).1 := fun i s => (hc i s 0 (by simp)).1
    refine congrArg₂ _ (Finset.prod_congr rfl fun i _ => ?_) (Finset.prod_congr rfl fun i _ => ?_)
    · exact knotValue_eq_of_core hΓ hι hτ hN h h' i i
        (fun s t ht => (hc i s t ht).1.trans (hc0 i s).symm) (fun s t ht => (hc i s t ht).2) (hc0 i)
    · have ha0 : ∀ t ∈ Icc (0 : ℝ) 1, (a i (t, 0)).1 = (a' i (t, 0)).1 := fun t ht =>
        (ha i (t, 0) (core_mem_bandRect ht)).1
      exact arcBandValue_eq_of_core hΓ hι hS.2.2.1 hj hN hinj htr (h.single_rect i)
        (h'.single_rect i) (fun q hq => (ha i q hq).1.trans (ha0 q.1 hq.1).symm)
        (fun q hq => (ha i q hq).2) ha0

end FurtherTheory.RogerYang
