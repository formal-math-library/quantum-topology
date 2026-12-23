/-
The slice of a join at time zero.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Fold

/-!
# The slice of a join

Let the tubes in the cylinder over `Y` come from collars of two copies of `S`.  Near time zero the
join of the cylinder is the cylinder over the manifold that is `Y` cut along both copies of `S` and
glued again crosswise.

## Main results

* `FurtherProofs.InstantonKnot.Join.isTubePair_collarTube`: the tubes.
* `FurtherProofs.InstantonKnot.Join.exists_slice`: the slice.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology

noncomputable section

namespace FurtherProofs.InstantonKnot.Join

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {S Y Y' Z : Type} [TopologicalSpace S] [ChartedSpace H' S]

/-- The product with the plane as a cylinder over the product with the line. -/
def planeProd (J : ModelWithCorners ℝ E' H') (S : Type) [TopologicalSpace S] [ChartedSpace H' S] :
    (S × ℂ) ≃ₘ⟮J.prod 𝓘(ℝ, ℂ), 𝓘(ℝ, ℝ).prod (J.prod 𝓘(ℝ, ℝ))⟯ (ℝ × (S × ℝ)) where
  toFun p := (p.2.im, p.1, p.2.re)
  invFun q := (q.2.1, ⟨q.2.2, q.1⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := (Complex.imCLM.contMDiff.comp contMDiff_snd).prodMk
    (contMDiff_fst.prodMk (Complex.reCLM.contMDiff.comp contMDiff_snd))
  contMDiff_invFun := (contMDiff_fst.comp contMDiff_snd).prodMk
    (Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp
      ((contMDiff_snd.comp contMDiff_snd).prodMk_space contMDiff_fst))

variable [TopologicalSpace Y] [ChartedSpace H Y] [TopologicalSpace Y'] [ChartedSpace H Y']
  [TopologicalSpace Z] [ChartedSpace (ModelProd ℝ H) Z]

/-- A collar gives a local diffeomorphism of the product with the plane into the cylinder. -/
theorem isLocalDiffeomorph_collar {u : S × ℝ → Y} (hu : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ u) :
    IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod I) ∞
      fun p : S × ℂ => (p.2.im, u (p.1, p.2.re)) := fun p =>
  IsLocalDiffeomorphAt.comp _ _ ((planeProd J S).isLocalDiffeomorph p)
    (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph _) (hu _))

/-- The tubes that collars of two copies of `S` give. -/
theorem isTubePair_collarTube {u : (S ⊕ S) × ℝ → Y} (hu : IsOpenEmbedding u)
    (hl : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ fun p : S × ℝ => u (.inl p.1, p.2))
    (hr : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ fun p : S × ℝ => u (.inr p.1, p.2)) :
    IsTubePair (𝓘(ℝ, ℝ).prod I) J (collarTube u) := by
  refine ⟨?_, isLocalDiffeomorph_collar hl, isLocalDiffeomorph_collar hr⟩
  let A : ((S ⊕ S) × ℂ) ≃ₜ (ℝ × ((S ⊕ S) × ℝ)) :=
    { toFun := fun p => (p.2.im, p.1, p.2.re)
      invFun := fun q => (q.2.1, ⟨q.2.2, q.1⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := (continuous_fst.comp continuous_snd).prodMk
        (Complex.equivRealProdCLM.symm.continuous.comp
          ((continuous_snd.comp continuous_snd).prodMk continuous_fst)) }
  exact (IsOpenEmbedding.id.prodMap hu).comp A.isOpenEmbedding

/-- The other point over a point of the plane. -/
theorem fold_neg_inv (u : ℂ) : fold (-u⁻¹) = fold u := by
  rw [fold, fold, inv_neg, inv_inv]
  ring

/-- The part of the covering that is glued to the two sides of a copy of `S`. -/
def sheet (p : S ⊕ S) (z : ℂ) : S × ℂ :=
  p.elim (fun s => (s, -(unfold z)⁻¹)) fun s => (s, unfold z)

/-- Over the slit the covering is the unit circle. -/
theorem norm_unfold_eq_one_iff {z : ℂ} (hz : |z.im| < 1) : ‖unfold z‖ = 1 ↔ z.re = 0 := by
  rw [← fold_mem_slit_iff (unfold_ne_zero _), fold_unfold]
  exact ⟨fun h => h.1, fun h => ⟨h, hz.le⟩⟩

/-- The two points over a point of the plane lie in opposite half planes. -/
theorem re_neg_inv_pos_iff {w : ℂ} (hw : w ≠ 0) : 0 < (-w⁻¹).re ↔ w.re < 0 := by
  rw [Complex.neg_re, Complex.inv_re, neg_pos, div_lt_iff₀ (Complex.normSq_pos.2 hw), zero_mul]

omit [TopologicalSpace S] in
/-- The parts of the covering are disjoint and embedded. -/
theorem sheet_injective {p p' : S ⊕ S} {z z' : ℂ} (hz : |z.im| < 1) (hz' : |z'.im| < 1)
    (h : sheet p z = sheet p' z') : p = p' ∧ z = z' := by
  have h1 := re_unfold_pos hz
  have h2 := re_unfold_pos hz'
  have key : unfold z = unfold z' → z = z' := fun h => by
    rw [← fold_unfold z, h, fold_unfold]
  rcases p with s | s <;> rcases p' with s' | s' <;> obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h
  · exact ⟨congrArg _ h3, key (inv_injective (neg_injective h4))⟩
  · have h5 : -(unfold z)⁻¹ = unfold z' := h4
    rw [← h5, re_neg_inv_pos_iff (unfold_ne_zero z)] at h2
    exact absurd h1 h2.not_gt
  · have h5 : unfold z = -(unfold z')⁻¹ := h4
    rw [h5, re_neg_inv_pos_iff (unfold_ne_zero z')] at h1
    exact absurd h2 h1.not_gt
  · exact ⟨congrArg _ h3, key h4⟩

omit [TopologicalSpace S] in
/-- The parts of the covering over the slit make the unit circle without two points. -/
theorem exists_sheet_eq (s : S) {w : ℂ} (hw : ‖w‖ = 1) (hre : w.re ≠ 0) :
    ∃ (p : S ⊕ S) (t : ℝ), |t| < 1 ∧ sheet p ⟨0, t⟩ = (s, w) := by
  -- a point of the right half plane
  have key : ∀ w : ℂ, ‖w‖ = 1 → 0 < w.re → ∃ t : ℝ, |t| < 1 ∧ unfold ⟨0, t⟩ = w := by
    intro w hw hre
    have h0 : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hw]; exact one_ne_zero)
    have h1 := (fold_mem_slit_iff h0).2 hw
    have h2 : |(fold w).im| < 1 := by
      rw [im_fold, Complex.normSq_eq_norm_sq, hw, one_pow, inv_one, one_add_one_eq_two,
        mul_div_assoc, div_self two_ne_zero, mul_one, ← hw]
      exact Complex.abs_im_lt_norm.2 hre.ne'
    have h3 : fold w = ⟨0, (fold w).im⟩ := Complex.ext h1.1 rfl
    refine ⟨(fold w).im, h2, ?_⟩
    rw [← h3]
    refine ((fold_eq_fold_iff (unfold_ne_zero _) h0).1 (fold_unfold _)).resolve_right fun h4 => ?_
    have h5 := re_unfold_pos h2
    rw [h4, re_neg_inv_pos_iff h0] at h5
    exact hre.not_gt h5
  rcases lt_or_gt_of_ne hre with h | h
  · have h0 : w ≠ 0 := norm_ne_zero_iff.1 (by rw [hw]; exact one_ne_zero)
    obtain ⟨t, ht, h1⟩ := key (-w⁻¹) (by rw [norm_neg, norm_inv, hw, inv_one])
      ((re_neg_inv_pos_iff h0).2 h)
    refine ⟨.inl s, t, ht, Prod.ext rfl ?_⟩
    show -(unfold _)⁻¹ = w
    rw [h1, inv_neg, inv_inv, neg_neg]
  · obtain ⟨t, ht, h1⟩ := key w hw h
    exact ⟨.inr s, t, ht, Prod.ext rfl h1⟩

omit [TopologicalSpace S] in
/-- The parts of the covering over the slit lie on the unit circle. -/
theorem norm_sheet (p : S ⊕ S) {t : ℝ} (ht : |t| < 1) :
    ‖(sheet p ⟨0, t⟩).2‖ = 1 ∧ (sheet p ⟨0, t⟩).2.re ≠ 0 := by
  have hz : |(⟨0, t⟩ : ℂ).im| < 1 := ht
  have h1 := (norm_unfold_eq_one_iff hz).2 rfl
  have h2 := re_unfold_pos hz
  rcases p with s | s
  · refine ⟨(by rw [norm_neg, norm_inv, h1, inv_one] : ‖-(unfold ⟨0, t⟩)⁻¹‖ = 1), fun h3 => ?_⟩
    have h4 : (-(unfold ⟨0, t⟩)⁻¹).re = 0 := h3
    rw [Complex.neg_re, Complex.inv_re, neg_eq_zero, div_eq_zero_iff] at h4
    exact h4.elim h2.ne' (Complex.normSq_pos.2 (unfold_ne_zero _)).ne'
  · exact ⟨h1, h2.ne'⟩

/-- The parts of the covering are local diffeomorphisms. -/
theorem isLocalDiffeomorphAt_sheet (s : S) {z : ℂ} (hz : |z.im| < 1) :
    IsLocalDiffeomorphAt (J.prod 𝓘(ℝ, ℂ)) (J.prod 𝓘(ℝ, ℂ)) ∞
        (fun p : S × ℂ => sheet (.inl p.1) p.2) (s, z) ∧
      IsLocalDiffeomorphAt (J.prod 𝓘(ℝ, ℂ)) (J.prod 𝓘(ℝ, ℂ)) ∞
        (fun p : S × ℂ => sheet (.inr p.1) p.2) (s, z) := by
  have h0 := unfold_ne_zero z
  have h1 := re_unfold_pos hz
  have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fold (unfold z) := by
    refine Manifold.isLocalDiffeomorphAt_of_analyticAt
      ((analyticAt_id.sub (analyticAt_id.inv h0)).div_const) ?_
    have h3 : HasDerivAt fold ((1 - -(unfold z ^ 2)⁻¹) / 2) (unfold z) :=
      ((hasDerivAt_id _).sub (hasDerivAt_inv h0)).div_const 2
    rw [h3.deriv, sub_neg_eq_add]
    refine div_ne_zero (fun h4 => ?_) two_ne_zero
    have h5 : unfold z = -(unfold z)⁻¹ := by
      field_simp at h4 ⊢
      linear_combination h4
    have h6 := h1
    rw [h5, re_neg_inv_pos_iff h0] at h6
    exact h1.not_gt h6
  have h3 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ unfold z :=
    .of_comp_left (contDiffAt_unfold hz).continuousAt h2 (by
      rw [show fold ∘ unfold = id from funext fold_unfold]
      exact (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph z)
  have h4 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w : ℂ => -w⁻¹) (unfold z) := by
    refine Manifold.isLocalDiffeomorphAt_of_analyticAt (analyticAt_id.inv h0).neg ?_
    have h5 : HasDerivAt (fun w : ℂ => -w⁻¹) (- -(unfold z ^ 2)⁻¹) (unfold z) :=
      (hasDerivAt_inv h0).neg
    rw [h5.deriv, neg_neg]
    exact inv_ne_zero (pow_ne_zero 2 h0)
  exact ⟨IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl J S ∞).isLocalDiffeomorph s)
      (IsLocalDiffeomorphAt.comp _ _ h3 h4),
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl J S ∞).isLocalDiffeomorph s) h3⟩

/-- The exchange of the sides is not continuous at the middle. -/
theorem not_continuousAt_of_isReglued {u : (S ⊕ S) × ℝ → Y} {v : (S ⊕ S) × ℝ → Y'} {Ψ : Y ≃ Y'}
    (hΨ : IsReglued u v (Homeomorph.sumComm S S) Ψ) (p : S ⊕ S) : ¬ContinuousAt Ψ (u (p, 0)) := by
  intro h
  have h1 : Tendsto (fun x : ℝ => (p, x)) (𝓝[>] 0) (𝓝 (p, 0)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun x : ℝ => v (p.swap, x)) (𝓝[>] 0) (𝓝 (v (p, 0))) := by
    rw [← hΨ.apply_of_nonpos p 0 le_rfl]
    refine ((h.tendsto.comp (hΨ.isOpenEmbedding_source.continuous.tendsto _)).comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hΨ.apply_of_pos p x hx
  have h3 : Tendsto (fun _ : ℝ => p.swap) (𝓝[>] 0) (𝓝 p) :=
    (continuous_fst.tendsto _).comp (hΨ.isOpenEmbedding_target.isInducing.tendsto_nhds_iff.2 h2)
  rcases p with s | s
  · obtain ⟨_, _, h4⟩ := (h3.eventually (isOpen_range_inl.mem_nhds ⟨s, rfl⟩)).exists
    exact Sum.inl_ne_inr h4
  · obtain ⟨_, _, h4⟩ := (h3.eventually (isOpen_range_inr.mem_nhds ⟨s, rfl⟩)).exists
    exact Sum.inr_ne_inl h4

/-- **The slice of a join.** -/
theorem exists_slice {u : (S ⊕ S) × ℝ → Y} {v : (S ⊕ S) × ℝ → Y'} {Ψ : Y ≃ Y'}
    (hΨ : IsReglued u v (Homeomorph.sumComm S S) Ψ)
    (hvl : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ fun p : S × ℝ => v (.inl p.1, p.2))
    (hvr : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ fun p : S × ℝ => v (.inr p.1, p.2))
    (hΨ' : ∀ y ∉ range fun p => u (p, 0), IsLocalDiffeomorphAt I I ∞ Ψ y)
    {i : ℝ × Y → Z} {r : S × ℂ → Z} (h : IsJoin (𝓘(ℝ, ℝ).prod I) J (collarTube u) i r) :
    ∃ k : ℝ × Y' → Z,
      (∀ p, |p.1| < 1 → IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ k p) ∧
      InjOn k {p | |p.1| < 1} ∧
      (∀ t y, |t| < 1 → y ∉ range (fun p => u (p, 0)) → k (t, Ψ y) = i (t, y)) ∧
      k '' {p | |p.1| < 1} = i '' {p | |p.1| < 1 ∧ p ∉ slits (collarTube u)} ∪
        r '' {p | ‖p.2‖ = 1 ∧ p.2.re ≠ 0} := by
  classical
  -- the covering over the slit
  have hlt : ∀ {z : ℂ}, |z.im| < 1 → z.re < 0 → ‖unfold z‖ < 1 := fun {z} hz h0 =>
    (lt_or_eq_of_le (not_lt.1 fun h1 => h0.not_gt ((one_lt_norm_unfold_iff hz).1 h1))).resolve_right
      fun h1 => h0.ne ((norm_unfold_eq_one_iff hz).1 h1)
  -- off the slit the covering is the cylinder
  have hr : ∀ (p : S ⊕ S) (x t : ℝ), |t| < 1 → x ≠ 0 →
      r (sheet p ⟨x, t⟩) = i (t, Ψ.symm (v (p, x))) := by
    intro p x t ht hx
    have hz : |(⟨x, t⟩ : ℂ).im| < 1 := ht
    have h0 := unfold_ne_zero ⟨x, t⟩
    rcases lt_or_gt_of_ne hx with hx | hx
    · have h1 := hlt hz hx
      rw [← hΨ.apply_of_nonpos p x hx.le, Equiv.symm_apply_apply]
      rcases p with s | s
      · refine (h.apply_eq_inl s _ ?_).trans ?_
        · rw [norm_neg, norm_inv]
          exact (one_lt_inv₀ (norm_pos_iff.2 h0)).2 h1
        · rw [fold_neg_inv, fold_unfold]
          rfl
      · refine (h.apply_eq_inr s _ h0 h1).trans ?_
        rw [fold_unfold]
        rfl
    · have h1 := (one_lt_norm_unfold_iff hz).2 hx
      rcases p with s | s
      · rw [show v (.inl s, x) = Ψ (u (.inr s, x)) from (hΨ.apply_of_pos (.inr s) x hx).symm,
          Equiv.symm_apply_apply]
        refine (h.apply_eq_inr s _ (neg_ne_zero.2 (inv_ne_zero h0)) ?_).trans ?_
        · rw [norm_neg, norm_inv]
          exact inv_lt_one_of_one_lt₀ h1
        · rw [fold_neg_inv, fold_unfold]
          rfl
      · rw [show v (.inr s, x) = Ψ (u (.inl s, x)) from (hΨ.apply_of_pos (.inl s) x hx).symm,
          Equiv.symm_apply_apply]
        refine (h.apply_eq_inl s _ h1).trans ?_
        rw [fold_unfold]
        rfl
  -- the map
  let k : ℝ × Y' → Z := fun q =>
    if h : ∃ p, v (p, 0) = q.2 then r (sheet h.choose ⟨0, q.1⟩) else i (q.1, Ψ.symm q.2)
  have hk0 : ∀ p t, k (t, v (p, 0)) = r (sheet p ⟨0, t⟩) := fun p t => by
    have h1 : ∃ p', v (p', 0) = v (p, 0) := ⟨p, rfl⟩
    have h2 : h1.choose = p :=
      congrArg Prod.fst (hΨ.isOpenEmbedding_target.injective h1.choose_spec)
    refine (dif_pos h1).trans ?_
    rw [h2]
  have hk1 : ∀ t, ∀ y' ∉ range fun p => v (p, 0), k (t, y') = i (t, Ψ.symm y') :=
    fun t y' hy => dif_neg hy
  have hkv : ∀ p x t, |t| < 1 → k (t, v (p, x)) = r (sheet p ⟨x, t⟩) := by
    intro p x t ht
    rcases eq_or_ne x 0 with rfl | hx
    · exact hk0 p t
    · rw [hr p x t ht hx]
      refine hk1 t _ ?_
      rintro ⟨p', hp'⟩
      exact hx (congrArg Prod.snd (hΨ.isOpenEmbedding_target.injective hp')).symm
  -- the slits
  have hslit : ∀ t y, |t| < 1 → ((t, y) ∈ slits (collarTube u) ↔ y ∈ range fun p => u (p, 0)) := by
    intro t y ht
    constructor
    · rintro ⟨⟨p, z⟩, hz, he⟩
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
      exact ⟨p, (congrArg (fun x => u (p, x)) hz.1.symm).trans h2⟩
    · rintro ⟨p, rfl⟩
      exact ⟨(p, ⟨0, t⟩), ⟨rfl, ht.le⟩, rfl⟩
  -- the middle goes to the unit circle, the rest to the complement of the slits
  have hmid : ∀ p t, |t| < 1 → k (t, v (p, 0)) ∉ i '' (slits (collarTube u))ᶜ := fun p t ht => by
    rw [hk0]
    exact h.notMem _ _ (norm_sheet p ht).1
  have hoff : ∀ t, |t| < 1 → ∀ y' ∉ range (fun p => v (p, 0)),
      (t, Ψ.symm y') ∉ slits (collarTube u) := fun t ht y' hy' => by
    rwa [hslit _ _ ht, ← hΨ.apply_mem_iff, Equiv.apply_symm_apply]
  have hne : ∀ (p : S ⊕ S) t, |t| < 1 → (sheet p ⟨0, t⟩).2 ≠ 0 := fun p t ht h0 =>
    (norm_sheet p ht).2 (by rw [h0, Complex.zero_re])
  refine ⟨k, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, y'⟩ ht
    by_cases hy : y' ∈ range fun p => v (p, 0)
    · obtain ⟨p, rfl⟩ := hy
      have h1 : ∀ s : S, ∀ᶠ q : S × ℂ in 𝓝 (s, (⟨0, t⟩ : ℂ)), |q.2.im| < 1 := fun s =>
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds ht
      rcases p with s | s
      · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (w := (s, (⟨0, t⟩ : ℂ)))
          (isLocalDiffeomorph_collar hvl _)
          (IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_sheet (J := J) s ht).1
            (h.isLocalDiffeomorphAt_right _ (hne (.inl s) t ht)))
          ((h1 s).mono fun q hq => hkv (.inl q.1) _ _ hq)
      · exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (w := (s, (⟨0, t⟩ : ℂ)))
          (isLocalDiffeomorph_collar hvr _)
          (IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_sheet (J := J) s ht).2
            (h.isLocalDiffeomorphAt_right _ (hne (.inr s) t ht)))
          ((h1 s).mono fun q hq => hkv (.inr q.1) _ _ hq)
    · obtain ⟨y, rfl⟩ := Ψ.surjective y'
      rw [hΨ.apply_mem_iff] at hy
      have h1 := hΨ' y hy
      refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (w := (t, y))
        (IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t) h1)
        (h.isLocalDiffeomorphAt_left (t, y) ((hslit t y ht).not.2 hy)) ?_
      have h2 : ∀ᶠ y in 𝓝 y, y ∉ range fun p => u (p, 0) := by
        obtain ⟨Φ, hΦy, hΦ⟩ := h1
        filter_upwards [Φ.open_source.mem_nhds hΦy]
        rintro _ hy ⟨p, rfl⟩
        exact not_continuousAt_of_isReglued hΨ p
          (IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, hy, hΦ⟩).continuousAt
      filter_upwards [(continuous_snd.tendsto (t, y)).eventually h2] with q hq
      refine (hk1 q.1 _ ((hΨ.apply_mem_iff q.2).not.2 hq)).trans ?_
      rw [Equiv.symm_apply_apply]
  · rintro ⟨t, y⟩ ht ⟨t', y'⟩ ht' he
    by_cases hy : y ∈ range fun p => v (p, 0) <;> by_cases hy' : y' ∈ range fun p => v (p, 0)
    · obtain ⟨p, rfl⟩ := hy
      obtain ⟨p', rfl⟩ := hy'
      rw [hk0, hk0] at he
      obtain ⟨h1, h2⟩ := sheet_injective (z := ⟨0, t⟩) (z' := ⟨0, t'⟩) ht ht'
        (h.injOn_right (hne p t ht) (hne p' t' ht') he)
      rw [h1, show t = t' from congrArg Complex.im h2]
    · obtain ⟨p, rfl⟩ := hy
      exact absurd ⟨_, hoff t' ht' y' hy', (hk1 t' y' hy').symm.trans he.symm⟩ (hmid p t ht)
    · obtain ⟨p, rfl⟩ := hy'
      exact absurd ⟨_, hoff t ht y hy, (hk1 t y hy).symm.trans he⟩ (hmid p t' ht')
    · rw [hk1 t y hy, hk1 t' y' hy'] at he
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (h.injOn_left (hoff t ht y hy) (hoff t' ht' y' hy') he)
      exact Prod.ext h1 (Ψ.symm.injective h2)
  · intro t y ht hy
    rw [hk1 t _ ((hΨ.apply_mem_iff y).not.2 hy), Equiv.symm_apply_apply]
  · ext z
    constructor
    · rintro ⟨⟨t, y'⟩, ht, rfl⟩
      by_cases hy : y' ∈ range fun p => v (p, 0)
      · obtain ⟨p, rfl⟩ := hy
        exact .inr ⟨_, norm_sheet p ht, (hk0 p t).symm⟩
      · exact .inl ⟨(t, Ψ.symm y'), ⟨ht, hoff t ht y' hy⟩, (hk1 t y' hy).symm⟩
    · rintro (⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩ | ⟨⟨s, w⟩, ⟨hw, hre⟩, rfl⟩)
      · refine ⟨(t, Ψ y), ht, ?_⟩
        rw [hk1 t _ ((hΨ.apply_mem_iff y).not.2 ((hslit t y ht).not.1 hy)), Equiv.symm_apply_apply]
      · obtain ⟨p, t, ht, h1⟩ := exists_sheet_eq s hw hre
        exact ⟨(t, v (p, 0)), ht, by rw [hk0, h1]⟩

end FurtherProofs.InstantonKnot.Join
