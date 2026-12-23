/-
Further marked points on nodal curves near nodal data.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.NodalLimit
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.OfLe

/-!
# Further marked points on nodal curves

A nodal curve that is nearly within data without some of the marks, with a point in the disc of each
of these marks, is with these points as marks nearly within the data.

## Main definitions

* `StableMappingClass.Moduli.NodalCurve.addMarks`: a nodal curve with further marked points.

## Main results

* `StableMappingClass.Moduli.NodalCurve.IsNearlyWithinBy.addMarks`.
-/

open Function Set Metric
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace StableMappingClass.Moduli

/-- A homeomorphism of the closed unit disc that moves the centre to a given inner point. -/
theorem exists_homeomorph_closedBall {c : ℂ} (hc : ‖c‖ < 1) :
    ∃ f : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (f ⟨0, mem_closedBall_self zero_le_one⟩ : ℂ) = c ∧ ∀ w, ‖(f w : ℂ)‖ = 1 ↔ ‖(w : ℂ)‖ = 1 := by
  have hsq : ∀ c w : ℂ, ‖1 + conj c * w‖ ^ 2 - ‖w + c‖ ^ 2 =
      (1 - ‖c‖ ^ 2) * (1 - ‖w‖ ^ 2) := fun c w => by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
      Complex.one_im]
    ring
  have hne : ∀ {c w : ℂ}, ‖c‖ < 1 → ‖w‖ ≤ 1 → 0 < ‖1 + conj c * w‖ := fun {c w} hc hw => by
    refine norm_pos_iff.2 fun h => ?_
    have h1 : ‖conj c * w‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
    rw [norm_mul, RCLike.norm_conj] at h1
    nlinarith [norm_nonneg c, norm_nonneg w]
  let T : ∀ c : ℂ, ‖c‖ < 1 → closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun c hc w =>
    ⟨(w + c) / (1 + conj c * w), by
      have hw := mem_closedBall_zero_iff.1 w.2
      rw [mem_closedBall_zero_iff, norm_div, div_le_one (hne hc hw)]
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      nlinarith [hsq c w, norm_nonneg c, norm_nonneg (w : ℂ), mul_nonneg
        (sub_nonneg.2 (pow_le_one₀ (n := 2) (norm_nonneg c) hc.le))
        (sub_nonneg.2 (pow_le_one₀ (n := 2) (norm_nonneg (w : ℂ)) hw))]⟩
  have hT : ∀ c hc w, (T c hc w : ℂ) * (1 + conj c * w) = w + c := fun c hc w =>
    div_mul_cancel₀ _ (norm_pos_iff.1 (hne hc (mem_closedBall_zero_iff.1 w.2)))
  have hinv : ∀ (c : ℂ) (hc : ‖c‖ < 1) (hc' : ‖-c‖ < 1) w, T (-c) hc' (T c hc w) = w := by
    intro c hc hc' w
    have h0 := norm_pos_iff.1 (hne hc (mem_closedBall_zero_iff.1 w.2))
    have h1 := norm_pos_iff.1 (hne hc' (mem_closedBall_zero_iff.1 (T c hc w).2))
    have h2 := hT c hc w
    refine Subtype.ext ((div_eq_iff h1).2 (mul_right_cancel₀ h0 ?_))
    rw [map_neg]
    linear_combination (1 + conj c * (w : ℂ)) * h2
  have hc' : ‖-c‖ < 1 := by rwa [norm_neg]
  have hcont : ∀ c hc, Continuous (T c hc) := fun c hc =>
    Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun w =>
      norm_pos_iff.1 (hne hc (mem_closedBall_zero_iff.1 w.2))) _
  refine ⟨⟨⟨T c hc, T (-c) hc', hinv c hc hc', fun w => ?_⟩, hcont c hc, hcont _ hc'⟩, ?_,
    fun w => ?_⟩
  · have h := hinv (-c) hc' (by rwa [neg_neg]) w
    simpa only [neg_neg] using h
  · show (0 + c) / (1 + conj c * 0) = c
    simp
  · have hw := hne hc (mem_closedBall_zero_iff.1 w.2)
    show ‖((w : ℂ) + c) / (1 + conj c * w)‖ = 1 ↔ _
    have hc2 : 1 - ‖c‖ ^ 2 ≠ 0 := sub_ne_zero.2 (pow_lt_one₀ (norm_nonneg c) hc two_ne_zero).ne'
    rw [norm_div, div_eq_one_iff_eq hw.ne', ← sq_eq_sq₀ (norm_nonneg _) hw.le, eq_comm,
      ← sub_eq_zero, hsq, mul_eq_zero, or_iff_right hc2, sub_eq_zero, eq_comm,
      pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

namespace NodalCurve

variable {n m : ℕ}

/-- The nodal curve `C` with the **further marked points** `x`, after its own. -/
abbrev addMarks (C : NodalCurve n) (x : Fin m → C.carrier) (hx : Injective x)
    (hs : ∀ j, x j ∉ C.specialSet) : NodalCurve (n + m) where
  carrier := C.carrier
  nodes := C.nodes
  node := C.node
  mark := Fin.append C.mark x
  injective_branch := C.injective_branch
  injective_mark := Fin.append_injective_iff.2
    ⟨C.injective_mark, hx, fun i j h => hs j (Or.inr ⟨i, h⟩)⟩
  mark_ne_branch i p := by
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact C.mark_ne_branch i p
    | right j =>
      rw [Fin.append_right]
      exact fun h => hs j (Or.inl ⟨p, h.symm⟩)

variable {D : NodalCurve n} {y : Fin m → D.carrier} {hy : Injective y}
  {hs : ∀ j, y j ∉ D.specialSet}

/-- The old marks. -/
theorem mark_addMarks_castAdd (i : Fin n) :
    (D.addMarks y hy hs).mark (Fin.castAdd m i) = D.mark i :=
  Fin.append_left _ _ i

/-- The further marks. -/
theorem mark_addMarks_natAdd (j : Fin m) : (D.addMarks y hy hs).mark (Fin.natAdd n j) = y j :=
  Fin.append_right _ _ j

/-- The special points of the curve with further marks. -/
theorem specialSet_addMarks : (D.addMarks y hy hs).specialSet = D.specialSet ∪ range y := by
  change D.branchSet ∪ range (Fin.append D.mark y) = D.branchSet ∪ range D.mark ∪ range y
  rw [union_assoc]
  congr 1
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, (Fin.append_left _ _ i).symm⟩
    | right j => exact Or.inr ⟨j, (Fin.append_right _ _ j).symm⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    exacts [⟨_, Fin.append_left _ _ i⟩, ⟨_, Fin.append_right _ _ j⟩]

/-- A marked disc without further marks. -/
theorem IsMarkedDisc.addMarks {A N : Set D.carrier} {p : D.carrier} (h : D.IsMarkedDisc A p N)
    (hN : ∀ j, y j ∉ N) : (D.addMarks y hy hs).IsMarkedDisc A p N := by
  obtain ⟨a, ha, haN, haA, hap, hsp⟩ := h
  refine ⟨a, ha, haN, haA, hap, ?_⟩
  rw [specialSet_addMarks, inter_union_distrib_left]
  refine (congrArg (· ∪ _) hsp).trans (union_eq_left.2 ?_)
  rintro _ ⟨hx, j, rfl⟩
  exact absurd hx (hN j)

/-- A neck without further marks. -/
theorem IsNeck.addMarks {A B N : Set D.carrier} (h : D.IsNeck A B N) (hN : ∀ j, y j ∉ N) :
    (D.addMarks y hy hs).IsNeck A B N := by
  obtain ⟨a, ha, haN, haA, haB, hd⟩ | ⟨p, q, P, Q, hpq, hPQ, rfl, hP, hQ⟩ := h
  · refine Or.inl ⟨a, ha, haN, haA, haB, ?_⟩
    rw [specialSet_addMarks]
    refine disjoint_union_right.2 ⟨hd, Set.disjoint_right.2 ?_⟩
    rintro _ ⟨j, rfl⟩
    exact hN j
  · exact Or.inr ⟨p, q, P, Q, hpq, hPQ, rfl, hP.addMarks fun j h => hN j (Or.inl h),
      hQ.addMarks fun j h => hN j (Or.inr h)⟩

/-- The image of a disc of a chart is a marked disc when one point inside is its special point. -/
theorem isMarkedDisc_image_symm {C : NodalCurve n} {X : Type*} [TopologicalSpace X]
    {ζ : OpenPartialHomeomorph X ℂ} {r : ℝ} (hr : 0 < r) (ht : closedBall 0 r ⊆ ζ.target)
    {h : X → C.carrier} (hh : ContinuousOn h (ζ.symm '' closedBall 0 r))
    (hinj : InjOn h (ζ.symm '' closedBall 0 r)) {x : C.carrier}
    (hx : x ∈ h '' (ζ.symm '' ball 0 r))
    (hsp : h '' (ζ.symm '' closedBall 0 r) ∩ C.specialSet = {x}) :
    C.IsMarkedDisc (h '' rim ζ r) x (h '' (ζ.symm '' closedBall 0 r)) := by
  obtain ⟨_, ⟨v, hv, rfl⟩, hvx⟩ := hx
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  obtain ⟨f, hf0, hf1⟩ := exists_homeomorph_closedBall (c := v / r) (by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr]
    exact mem_ball_zero_iff.1 hv)
  have hmem : ∀ w : closedBall (0 : ℂ) 1, (r : ℂ) * f w ∈ closedBall (0 : ℂ) r := fun w => by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 (f w).2)
  have hsurj : ∀ v' : ℂ, ‖v'‖ ≤ r → ∃ w, (r : ℂ) * f w = v' := fun v' hv' => by
    obtain ⟨w, hw⟩ := f.surjective ⟨v' / r, by
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
        div_le_one hr]
      exact hv'⟩
    exact ⟨w, by rw [hw, mul_div_cancel₀ _ hr0]⟩
  refine ⟨⟨fun w => h (ζ.symm (r * f w)), ?_⟩, fun w w' hw => ?_, ?_, ?_, ?_, hsp⟩
  · exact continuousOn_univ.1 (hh.comp (ζ.continuousOn_symm.comp (by fun_prop)
      fun w _ => ht (hmem w)) fun w _ => ⟨_, hmem w, rfl⟩)
  · have h1 := ζ.symm.injOn (ht (hmem w)) (ht (hmem w'))
      (hinj ⟨_, hmem w, rfl⟩ ⟨_, hmem w', rfl⟩ hw)
    exact f.injective (Subtype.ext (mul_left_cancel₀ hr0 h1))
  · refine Subset.antisymm (range_subset_iff.2 fun w => ⟨_, ⟨_, hmem w, rfl⟩, rfl⟩) ?_
    rintro _ ⟨_, ⟨v', hv', rfl⟩, rfl⟩
    obtain ⟨w, hw⟩ := hsurj v' (mem_closedBall_zero_iff.1 hv')
    exact ⟨w, by rw [← hw]; rfl⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨_, ⟨r * f w, mem_sphere_zero_iff_norm.2 ?_, rfl⟩, rfl⟩
      rw [norm_mul, (hf1 w).2 hw, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
    · rintro _ ⟨_, ⟨v', hv', rfl⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hv'
      obtain ⟨w, hw⟩ := hsurj v' hv'.le
      refine ⟨w, (hf1 w).1 ?_, by rw [← hw]; rfl⟩
      rw [← hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at hv'
      exact mul_left_cancel₀ hr.ne' (hv'.trans (mul_one r).symm)
  · change h (ζ.symm (r * f ⟨0, _⟩)) = x
    rw [hf0, mul_div_cancel₀ _ hr0, hvx]

/-- **Further marks.**  A curve nearly within data without some of the marks, with points in the
discs of these marks, is with these points as marks nearly within the data. -/
theorem IsNearlyWithinBy.addMarks {X ι : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {p : (ι × Bool) ⊕ Fin (n + m) → X}
    {z : (ι × Bool) ⊕ Fin (n + m) → OpenPartialHomeomorph X ℂ} (hz : IsCoordinateSystem p z)
    {r ε : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {h : X → D.carrier}
    (hD : D.IsNearlyWithinBy (fun s => z (Sum.map id (Fin.castAdd m) s)) r ε h)
    (hyz : ∀ j, y j ∈ h '' ((z (.inr (Fin.natAdd n j))).symm '' ball 0 r)) :
    (D.addMarks y hy hs).IsNearlyWithinBy z r ε h := by
  obtain ⟨U, neck, cap, hU, hKU, hh, hinj, hdil, hfree, hneck, hcap, hdisj, hcov⟩ := hD
  set z₀ : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ :=
    fun s => z (Sum.map id (Fin.castAdd m) s)
  have hKK : core z r ⊆ core z₀ r := fun x hx s => hx _
  -- the discs of the further marks
  set disc : Fin m → Set X := fun j => (z (.inr (Fin.natAdd n j))).symm '' closedBall 0 r
  have hne : ∀ (j : Fin m) (s : (ι × Bool) ⊕ Fin n),
      (.inr (Fin.natAdd n j) : (ι × Bool) ⊕ Fin (n + m)) ≠ Sum.map id (Fin.castAdd m) s := by
    rintro j (k | i) h
    · simp at h
    · have h1 := congrArg Fin.val (Sum.inr_injective h)
      simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
      omega
  have hoff : ∀ j s, Disjoint (disc j) ((z₀ s).symm '' closedBall 0 r) := fun j s =>
    (hz.2 (hne j s)).mono (image_mono (closedBall_subset_closedBall hr1))
      (image_mono (closedBall_subset_closedBall hr1))
  have hdK : ∀ j, disc j ⊆ core z₀ r := fun j x hx s hxs =>
    Set.disjoint_left.1 (hoff j s) hx (image_mono ball_subset_closedBall hxs)
  have himg : ∀ {S T : Set X}, S ⊆ core z₀ r → T ⊆ core z₀ r → Disjoint S T →
      Disjoint (h '' S) (h '' T) := fun {S T} hS hT hd => by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
    exact Set.disjoint_left.1 hd hx (hinj (hKU (hT hx')) (hKU (hS hx)) he ▸ hx')
  have hz₀ : IsCoordinateSystem (fun s => p (Sum.map id (Fin.castAdd m) s)) z₀ :=
    ⟨fun s => hz.1 _, hz.2.comp_of_injective (injective_id.sumMap (Fin.castAdd_injective n m))⟩
  have hrim : ∀ j s, Disjoint (h '' disc j) (h '' rim (z₀ s) r) := fun j s =>
    himg (hdK j) (hz₀.rim_subset_core hr1 s)
      ((hoff j s).mono_right (image_mono sphere_subset_closedBall))
  have hnd : ∀ j k, Disjoint (h '' disc j) (neck k) := fun j k => by
    refine Set.disjoint_left.2 fun x hx hxk => ?_
    obtain h1 | h1 := (hneck k).2.subset ⟨hxk, image_mono (hdK j) hx⟩
    exacts [Set.disjoint_left.1 (hrim j _) hx h1, Set.disjoint_left.1 (hrim j _) hx h1]
  have hcd : ∀ j i, Disjoint (h '' disc j) (cap i) := fun j i =>
    Set.disjoint_left.2 fun x hx hxi => Set.disjoint_left.1 (hrim j (.inr i)) hx
      ((hcap i).2.subset ⟨hxi, image_mono (hdK j) hx⟩)
  have hdd : ∀ {j j'}, j ≠ j' → Disjoint (h '' disc j) (h '' disc j') := fun {j j'} hj =>
    himg (hdK j) (hdK j') ((hz.2 fun h => hj (Fin.natAdd_injective m n (Sum.inr_injective h))).mono
      (image_mono (closedBall_subset_closedBall hr1))
      (image_mono (closedBall_subset_closedBall hr1)))
  have hyd : ∀ j, y j ∈ h '' disc j := fun j =>
    image_mono (image_mono ball_subset_closedBall) (hyz j)
  -- the discs of the further marks are marked discs
  have hnew : ∀ j, (D.addMarks y hy hs).IsMarkedDisc (h '' rim (z (.inr (Fin.natAdd n j))) r)
      (y j) (h '' disc j) := fun j => by
    refine isMarkedDisc_image_symm (C := D.addMarks y hy hs) hr
      ((closedBall_subset_closedBall hr1).trans (hz.1 _).2.2.2)
      (hh.continuousOn.mono ((hdK j).trans hKU)) (hinj.mono ((hdK j).trans hKU)) (hyz j) ?_
    rw [specialSet_addMarks]
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hyd j, Or.inr ⟨j, rfl⟩⟩)
    rintro x ⟨hx, hx' | ⟨j', rfl⟩⟩
    · exact absurd hx' (Set.disjoint_left.1 hfree (image_mono (hdK j) hx))
    · by_contra hne'
      exact Set.disjoint_left.1 (hdd fun h => hne' (by rw [h]; rfl)) hx (hyd j')
  refine ⟨U, neck, Fin.append cap fun j => h '' disc j, hU, hKK.trans hKU, hh, hinj,
    hdil.mono hKK le_rfl, ?_, fun k => ⟨(hneck k).1.addMarks fun j h =>
      Set.disjoint_left.1 (hnd j k) (hyd j) h, ?_⟩, fun i => ?_, ?_, ?_⟩
  · rw [specialSet_addMarks]
    refine disjoint_union_right.2 ⟨hfree.mono_left (image_mono hKK), Set.disjoint_right.2 ?_⟩
    rintro _ ⟨j, rfl⟩ ⟨x, hx, hxy⟩
    obtain ⟨x', hx', he⟩ := hyz j
    obtain rfl := hinj (hKU (hKK hx)) (hKU (hdK j (image_mono ball_subset_closedBall hx')))
      (hxy.trans he.symm)
    exact hx _ hx'
  · refine Subset.antisymm ((inter_subset_inter_right _ (image_mono hKK)).trans
      (hneck k).2.subset) fun x hx => ⟨((hneck k).2.superset hx).1, ?_⟩
    obtain h1 | h1 := hx
    exacts [image_mono (hz.rim_subset_core hr1 _) h1, image_mono (hz.rim_subset_core hr1 _) h1]
  · induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left, mark_addMarks_castAdd]
      refine ⟨(hcap i).1.addMarks fun j h => Set.disjoint_left.1 (hcd j i) (hyd j) h,
        Subset.antisymm ((inter_subset_inter_right _ (image_mono hKK)).trans (hcap i).2.subset)
          fun x hx => ⟨((hcap i).2.superset hx).1, image_mono (hz.rim_subset_core hr1 _) hx⟩⟩
    | right j =>
      rw [Fin.append_right, mark_addMarks_natAdd]
      refine ⟨hnew j, Subset.antisymm ?_ fun x hx => ⟨image_mono (image_mono
        sphere_subset_closedBall) hx, image_mono (hz.rim_subset_core hr1 _) hx⟩⟩
      rintro _ ⟨⟨x, hx, rfl⟩, x', hx', he⟩
      obtain rfl := hinj (hKU (hKK hx')) (hKU (hdK j hx)) he
      obtain ⟨v, hv, rfl⟩ := hx
      rw [mem_closedBall_zero_iff] at hv
      exact ⟨_, ⟨v, mem_sphere_zero_iff_norm.2 (hv.antisymm
        ((hz.symm_mem_core_iff hr1 (hv.trans hr1)).1 hx')), rfl⟩, rfl⟩
  · have hnewold : ∀ j (s : ι ⊕ Fin n), Disjoint (h '' disc j) (Sum.elim neck cap s) :=
      fun j s => s.rec (hnd j) (hcd j)
    set cap' := Fin.append cap fun j => h '' disc j
    have key : ∀ s : ι ⊕ Fin (n + m), (∃ t, s = Sum.map id (Fin.castAdd m) t ∧
        Sum.elim neck cap' s = Sum.elim neck cap t) ∨
          ∃ j, s = .inr (Fin.natAdd n j) ∧ Sum.elim neck cap' s = h '' disc j := by
      rintro (k | i)
      · exact Or.inl ⟨.inl k, rfl, rfl⟩
      · induction i using Fin.addCases with
        | left i => exact Or.inl ⟨.inr i, rfl, Fin.append_left _ _ i⟩
        | right j => exact Or.inr ⟨j, rfl, Fin.append_right _ _ j⟩
    intro s s' hss
    rw [onFun]
    obtain ⟨t, rfl, ht⟩ | ⟨j, rfl, hj⟩ := key s <;> obtain ⟨t', rfl, ht'⟩ | ⟨j', rfl, hj'⟩ := key s'
    · rw [ht, ht']
      exact hdisj fun h => hss (congrArg _ h)
    · rw [ht, hj']
      exact (hnewold j' t).symm
    · rw [hj, ht']
      exact hnewold j t'
    · rw [hj, hj']
      exact hdd fun h => hss (by rw [h])
  · refine univ_subset_iff.1 (hcov.symm.subset.trans ?_)
    rintro x ((⟨x, hx, rfl⟩ | hx) | hx)
    · by_cases hxz : x ∈ core z r
      · exact Or.inl (Or.inl ⟨x, hxz, rfl⟩)
      obtain ⟨s, hxs⟩ := not_forall_not.1 hxz
      obtain k | i := s
      · exact absurd hxs (hx (.inl k))
      induction i using Fin.addCases with
      | left i => exact absurd hxs (hx (.inr i))
      | right j =>
        refine Or.inr (mem_iUnion.2 ⟨Fin.natAdd n j, ?_⟩)
        rw [Fin.append_right]
        exact ⟨x, image_mono ball_subset_closedBall hxs, rfl⟩
    · exact Or.inl (Or.inr hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact Or.inr (mem_iUnion.2 ⟨Fin.castAdd m i, (Fin.append_left cap _ i).symm ▸ hi⟩)

end NodalCurve

end StableMappingClass.Moduli
