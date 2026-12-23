/-
Two copies of a cylinder make up the cylinder.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.LineComposite
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Squeeze
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.JoinedHalves

/-!
# Composites of cylinders

A cylinder over a family of slices is cut at the time zero.  Both halves are cylinders again, so the
composite of the cylinder with itself is diffeomorphic to it.

## Main results

* `FurtherProofs.MonopoleKnot.Bordism.IsCylinder.exists_changeOfTime`: changes of the time.
* `FurtherProofs.MonopoleKnot.Bordism.IsCylinder.exists_isComposite`: the theorem.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.MonopoleKnot.Bordism

open InstantonKnot

/-- The line as a half line, which ends like one half of a neck. -/
private theorem exists_time : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
    (∀ t ≤ -(1 / 2), φ t = t - 1) ∧ (∀ t, 0 ≤ t → φ t = -(1 + t)⁻¹ / 2) ∧ range φ = Iio 0 := by
  have h1 {t : ℝ} (ht : t ∈ Ioi (-1)) : 0 < 1 + t := by linarith [mem_Ioi.1 ht]
  have h2 {t : ℝ} (ht : t ∈ Ioi (-1)) :
      HasDerivAt (fun t => -(1 + t)⁻¹ / 2) (((1 + t) ^ 2)⁻¹ / 2) t :=
    ((((hasDerivAt_id t).const_add 1).inv (h1 ht).ne').neg.div_const 2).congr_deriv
      (by simp [neg_div])
  obtain ⟨φ, hφ, hd, hl, hr⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := -(1 / 2)) (b := 0) (f₀ := fun t => t - 1) (f₁ := fun t => -(1 + t)⁻¹ / 2) (by norm_num)
    isOpen_univ isOpen_Ioi (subset_univ _) (Ici_subset_Ioi.2 (by norm_num))
    (contDiff_id.sub contDiff_const).contDiffOn
    (((contDiff_const.add contDiff_id).contDiffOn.inv fun t ht => (h1 ht).ne').neg.div_const 2)
    (fun t _ => by simp) (fun t ht => by rw [(h2 ht).deriv]; have := h1 ht; positivity)
    fun t ht => by
      have h3 := h1 (show -1 < t by linarith [ht.1])
      rw [neg_div, le_neg, ← one_div, div_div, div_le_iff₀ (by positivity)]
      show 1 ≤ -(t - 1) * ((1 + t) * 2)
      nlinarith [ht.1, ht.2]
  refine ⟨φ, hφ, hd, hl, hr, Subset.antisymm (range_subset_iff.2 fun t => ?_) fun s hs => ?_⟩
  · refine (strictMono_of_deriv_pos hd ((le_max_left t 0).trans_lt (lt_add_one _))).trans ?_
    rw [hr _ (by positivity)]
    have : 0 < 1 + (max t 0 + 1) := by positivity
    exact div_neg_of_neg_of_pos (neg_lt_zero.2 (inv_pos.2 this)) two_pos
  · have hs : 0 < -(2 * s) := by linarith [mem_Iio.1 hs]
    refine mem_range_of_exists_le_of_exists_ge hφ.continuous ⟨min s (-(1 / 2)), ?_⟩
      ⟨(-(2 * s))⁻¹, ?_⟩
    · rw [hl _ (min_le_right _ _)]
      linarith [min_le_left s (-(1 / 2))]
    · have h3 := inv_anti₀ (inv_pos.2 hs) (le_add_of_nonneg_left zero_le_one)
      rw [inv_inv] at h3
      rw [hr _ (by positivity)]
      linarith

/-- The empty bordism consists of two copies of itself. -/
private theorem isComposite_of_isEmpty {m : ℕ} {Y : Fin m → FramedSlice} (X : Bordism Y Y)
    [IsEmpty (Fin m)] [IsEmpty X.Space] :
    X.IsComposite X X (.refl X.Space) (.refl X.Space) := by
  obtain ⟨b, hb, hb0, hb1⟩ := exists_neckPlace (ℓ := 2 * 1 + 6) (T := 2) (by norm_num)
  have ht : X.frame.IsNeckTime fun _ => 0 := ⟨contMDiff_const, isEmptyElim⟩
  have hi : X.frame.IsIdentification X.frame (.refl X.Space) :=
    MetricFrame.isIdentification_refl_iff.2 rfl
  have hh : X.frame.IsNeckHalf X.frame (.refl X.Space) (fun _ => 0) (fun _ => 0) 1 :=
    ⟨hi, Subsingleton.elim _ _, Subsingleton.elim _ _, isEmptyElim⟩
  exact ⟨⟨id, id, isEmptyElim, fun _ => 0, fun _ => 0, 1, b,
    ⟨⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩, isEmptyElim, isEmptyElim, injective_id,
      injective_id, disjoint_left.2 isEmptyElim, isEmptyElim, fun p => isEmptyElim p.1,
      Subsingleton.elim _ _, isEmptyElim, isEmptyElim⟩,
    ⟨ht, isEmptyElim, isEmptyElim⟩, ⟨ht, isEmptyElim, isEmptyElim⟩,
    ⟨isEmptyElim, isEmptyElim, fun t ht => (hb t ht).1, isEmptyElim, isEmptyElim, isEmptyElim⟩,
    ⟨fun t ht => (hb t ht).2.1, fun t ht => (hb t ht).2.2, hb0, hb1⟩,
    ⟨.refl _, .refl _, fun _ => 0, one_pos, ht, ht, ht, hh, by simpa using hh⟩, rfl, rfl⟩,
    isEmptyElim, isEmptyElim⟩

namespace IsCylinder

variable {m : ℕ} {Y : Fin m → FramedSlice} {X : Bordism Y Y}
  {c : ∀ i, OpenPartialHomeomorph (ℝ × (Y i).Slice) X.Space}

private theorem mem_source (h : X.IsCylinder c) (i : Fin m) (p : ℝ × (Y i).Slice) :
    p ∈ (c i).source := (h.source_eq i).ge trivial

private theorem exists_eq (h : X.IsCylinder c) (x : X.Space) : ∃ i p, c i p = x := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (h.iUnion_target.ge (mem_univ x))
  exact ⟨i, _, (c i).right_inv hi⟩

private theorem eq_of_apply_eq (h : X.IsCylinder c) {i j : Fin m} {p : ℝ × (Y i).Slice}
    {q : ℝ × (Y j).Slice} (hpq : c i p = c j q) : i = j := by_contra fun hij =>
  disjoint_left.1 (h.disjoint hij) ((c i).map_source (h.mem_source i p))
    (hpq ▸ (c j).map_source (h.mem_source j q))

/-- Changes of the time on a cylinder.  The new times need not be all. -/
theorem exists_changeOfTime [Nonempty X.Space] (h : X.IsCylinder c) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t) :
    ∃ a : OpenPartialHomeomorph X.Space X.Space, X.frame.IsPositive X.frame a ∧ a.source = univ ∧
      a.target = ⋃ i, c i '' (range φ ×ˢ univ) ∧ ∀ i p, a (c i p) = c i (φ p.1, p.2) := by
  have hs := h.mem_source
  have hp (i) := (h.isIdentification i).isPositive
  choose e he hes _ hef using fun i => exists_isPositive_prodMap (Y i).metric hφ hd
  let ψ i : OpenPartialHomeomorph X.Space X.Space := (c i).symm.trans ((e i).trans (c i))
  have hψs (i) {x} (hx : x ∈ (c i).target) : x ∈ (ψ i).source :=
    ⟨hx, (hes i).ge trivial, hs i _⟩
  have hψ (i) : X.frame.IsPositive X.frame (ψ i) := (hp i).symm.trans ((he i).trans (hp i))
  obtain ⟨f, hf, -⟩ := exists_eqOn_of_pairwise_disjoint h.disjoint (fun i => ψ i) id
  have hfc (i p) : f (c i p) = c i (φ p.1, p.2) := by
    rw [hf i ((c i).map_source (hs i p))]
    show c i (e i ((c i).symm (c i p))) = _
    rw [(c i).left_inv (hs i p), hef]
    rfl
  have hx := h.exists_eq
  have hloc (x) : ∃ i, x ∈ (ψ i).source ∧ ψ i =ᶠ[𝓝 x] f := by
    obtain ⟨i, p, rfl⟩ := hx x
    have h1 := (c i).map_source (hs i p)
    exact ⟨i, hψs i h1, (hf i).symm.eventuallyEq_of_mem ((c i).open_target.mem_nhds h1)⟩
  obtain ⟨a, ha, hat, rfl, ha1, ha2⟩ := exists_openPartialHomeomorph_of_injOn
    (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (J := 𝓘(ℝ, ℝ).prod (𝓡 3)) (n := ∞) (f := f) isOpen_univ
    (fun x _ y _ hxy => by
      obtain ⟨i, p, rfl⟩ := hx x
      obtain ⟨j, q, rfl⟩ := hx y
      rw [hfc, hfc] at hxy
      obtain rfl := h.eq_of_apply_eq hxy
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((c i).injOn (hs i _) (hs i _) hxy)
      rw [Prod.ext ((strictMono_of_deriv_pos hd).injective h1) h2])
    fun x _ => by
      obtain ⟨i, hi, hif⟩ := hloc x
      exact isLocalDiffeomorphAt_congr_of_eventuallyEq (isLocalDiffeomorphAt_of_symm_contMDiffOn
        (ψ i) (hψ i).contMDiffOn (hψ i).contMDiffOn_symm hi) hif
  refine ⟨a, .of_forall ha1 ha2 fun x _ => ?_, ha, ?_, hfc⟩
  · obtain ⟨i, hi, hif⟩ := hloc x
    exact ⟨ψ i, hi, hif, hψ i⟩
  · rw [hat, image_univ]
    ext x
    simp only [mem_range, mem_iUnion, mem_image, mem_prod, mem_univ, and_true]
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨i, p, rfl⟩ := hx y
      exact ⟨i, _, ⟨_, rfl⟩, (hfc i p).symm⟩
    · rintro ⟨i, ⟨_, y⟩, ⟨t, rfl⟩, rfl⟩
      exact ⟨_, hfc i (t, y)⟩

/-- **Two copies of a cylinder** make up the cylinder. -/
theorem exists_isComposite (h : X.IsCylinder c) : ∃ (Z : Bordism Y Y) (j : _) (j' : _) (i : _),
    Z.IsComposite X X j j' ∧ X.IsDiffeomorphism Z i := by
  rcases isEmpty_or_nonempty X.Space with h0 | h0
  · have : IsEmpty (Fin m) := ⟨fun i => h0.elim (c i (0, Classical.arbitrary _))⟩
    exact ⟨X, _, _, .refl _, X.isComposite_of_isEmpty, (MetricFrame.isIdentification_refl_iff.2
      rfl).isPositive, rfl, rfl, isEmptyElim, isEmptyElim⟩
  obtain ⟨r, hr⟩ := h.exists_shift
  obtain ⟨φ, hφ, hφd, hφl, hφr, hφt⟩ := exists_time
  have hd {t} := (hφ.differentiable (by simp) t).hasDerivAt
  obtain ⟨a, ha, has, hat, hac⟩ := h.exists_changeOfTime (φ := fun t => φ (t - r))
    (hφ.comp (contDiff_id.sub contDiff_const)) fun t =>
      (hφd _).trans_eq (hd.comp_sub_const t r).deriv.symm
  obtain ⟨b, hb, hbs, hbt, hbc⟩ := h.exists_changeOfTime (φ := fun t => -φ (-t - r))
    (hφ.comp (contDiff_neg.sub contDiff_const)).neg fun t => by
      have h1 := (hd.comp t ((hasDerivAt_neg t).sub_const r)).fun_neg
      rw [mul_neg_one, neg_neg] at h1
      exact (hφd _).trans_eq h1.deriv.symm
  obtain ⟨β, -, hβ, hβl, hβr, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := -(|r| + 1)) (b := |r| + 1) (α₀ := 1) (β₀ := -r - 1) (α₁ := 1) (β₁ := r + 1)
    (by linarith [abs_nonneg r]) one_pos one_pos (by linarith [neg_abs_le r])
  obtain ⟨i, hi, his, hit, hic⟩ := h.exists_changeOfTime (φ := β) β.contMDiff_toFun.contDiff hβ
  have hs := h.mem_source
  have hx := h.exists_eq
  have hmem {S : Set ℝ} {i p} : c i p ∈ ⋃ i, c i '' (S ×ˢ univ) ↔ p.1 ∈ S := by
    refine ⟨fun h1 => ?_, fun h1 => mem_iUnion.2 ⟨i, p, ⟨h1, trivial⟩, rfl⟩⟩
    obtain ⟨j, q, hq, hpq⟩ := mem_iUnion.1 h1
    obtain rfl := h.eq_of_apply_eq hpq
    exact (c j).injOn (hs j _) (hs j _) hpq ▸ hq.1
  have hR : range (fun t => φ (t - r)) = Iio 0 :=
    ((Equiv.subRight r).surjective.range_comp φ).trans hφt
  have hR' : range (fun t => -φ (-t - r)) = Ioi 0 := by
    refine (range_comp Neg.neg fun t => φ (-t - r)).trans ?_
    rw [show range (fun t => φ (-t - r)) = Iio 0 from
      (((Equiv.neg ℝ).trans (Equiv.subRight r)).surjective.range_comp φ).trans hφt]
    simp
  have hin (i) {p} (hp : p.1 < 0) := (hr i p).1 hp
  have hout (i) {p} (hp : 0 < p.1) := (hr i p).2 hp
  obtain ⟨Z, j, j', f, hZ, hf⟩ := exists_isComposite_of_halves (L := X) (R := X)
    (T := X.frame) (c := fun k => c k) (a := a) (b := b) (U := ⋃ i, c i '' (Iio 0 ×ˢ univ))
    (V := ⋃ i, c i '' (Ioi 0 ×ˢ univ)) (e := fun i p => a ((X.incoming i).map p))
    (e' := fun i p => b ((X.outgoing i).map p))
    ⟨ha, has, hat.trans (by rw [hR]), fun _ _ _ => rfl, fun i p hp => by
      rw [hout i hp, hac, add_sub_cancel_right, hφr _ hp.le]⟩
    ⟨hb, hbs, hbt.trans (by rw [hR']), fun i p hp => by
      rw [hin i hp, hbc, neg_sub, sub_sub_cancel_left, hφr _ (neg_nonneg.2 hp.le), neg_div, neg_neg,
        ← sub_eq_add_neg], fun _ _ _ => rfl⟩
    (disjoint_left.2 fun x h1 h2 => by
      obtain ⟨i, p, rfl⟩ := hx x
      exact lt_asymm (mem_Iio.1 (hmem.1 h1)) (mem_Ioi.1 (hmem.1 h2)))
    (fun k y => isLocalDiffeomorphAt_of_symm_contMDiffOn (c k) (h.isIdentification k).1
      (h.isIdentification k).2 (hs k _))
    (fun ⟨k, y⟩ ⟨l, z⟩ hyz => by
      obtain rfl := h.eq_of_apply_eq hyz
      exact congrArg (Sigma.mk k) (Prod.ext_iff.1 ((c k).injOn (hs k _) (hs k _) hyz)).2)
    (by
      ext x
      obtain ⟨i, p, rfl⟩ := hx x
      rw [mem_compl_iff, mem_union, hmem, hmem, mem_iUnion, mem_Iio, mem_Ioi, not_or, not_lt,
        not_lt]
      refine ⟨fun h1 => ⟨i, p.2, congrArg (c i) (Prod.ext (le_antisymm h1.1 h1.2) rfl)⟩, ?_⟩
      rintro ⟨k, y, hy⟩
      obtain rfl := h.eq_of_apply_eq hy
      rw [← (c k).injOn (hs k _) (hs k _) hy]
      exact ⟨le_rfl, le_rfl⟩)
    fun x => by
      obtain ⟨i, p, rfl⟩ := hx x
      refine ⟨c i (φ (-1 - r - r), p.2), ?_, .inl ⟨i, (-1, p.2), by norm_num, ?_⟩⟩
      · exact (isPreconnected_univ.image (fun t => c i (t, p.2)) ((c i).continuousOn.comp
          (by fun_prop) fun t _ => hs i _)).subset_connectedComponent ⟨p.1, trivial, rfl⟩
            ⟨_, trivial, rfl⟩
      · rw [hin i (by norm_num), hac]
  have hr0 := abs_nonneg r
  have hr1 := neg_abs_le r
  have hr2 := le_abs_self r
  refine ⟨Z, j, j', i.trans f.symm, hZ, hi.trans hf.toIsPositive.symm, ?_, ?_,
    fun k => ⟨2 * |r| + 1, by positivity, fun p hp => ?_⟩,
    fun k => ⟨2 * |r| + 1, by positivity, fun p hp => ?_⟩⟩
  · simp [his, hf.target_eq]
  · refine eq_univ_of_forall fun x => ⟨hf.source_eq.ge trivial, ?_⟩
    obtain ⟨k, p, hp⟩ := hx (f.symm.symm x)
    rw [mem_preimage, ← hp, hit, hmem]
    exact β.surjective p.1
  · refine Eq.trans (congrArg f.symm ?_) (f.left_inv (hf.source_eq.ge trivial))
    show i _ = _
    rw [hf.incoming k p (by linarith), hin k (by linarith), hic, hac, hβl _ (by linarith),
      hφl _ (by linarith)]
    exact congrArg (fun t => c k (t, p.2)) (by ring)
  · refine Eq.trans (congrArg f.symm ?_) (f.left_inv (hf.source_eq.ge trivial))
    show i _ = _
    rw [hf.outgoing k p (by linarith), hout k (by linarith), hic, hbc, hβr _ (by linarith),
      hφl _ (by linarith)]
    exact congrArg (fun t => c k (t, p.2)) (by ring)

end IsCylinder

end FurtherProofs.MonopoleKnot.Bordism
