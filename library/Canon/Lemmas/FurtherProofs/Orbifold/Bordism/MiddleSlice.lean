/-
Slices in the middle of cylinders over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.MarkedCylinder
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Slices in the middle of a cylinder

A slice `K` with an isomorphic bundle may be put into the middle of the cylinder over the slice `N`.
So the cylinder is a composite of a bordism from `N` to `K` and one from `K` to `N`.

## Main results

* `FurtherProofs.Orbifold.SliceType.isMarkedCut_middle`: the neck in the cylinder.
* `FurtherProofs.Orbifold.SliceType.exists_isEmbedded_middle`: the parts of the cylinder.
* `FurtherProofs.Orbifold.SliceType.exists_isComposite_middle`: **cylinders are composites.**
-/

open Function Manifold Set
open scoped Quaternion ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot.Join (earlyEnd lateEnd)
open SliceType

/-- The times before zero, moved back. -/
def earlyTimes : OpenPartialHomeomorph ℝ ℝ :=
  (Homeomorph.subRight 1).toOpenPartialHomeomorph.restrOpen (Iio 0) isOpen_Iio

/-- The times after zero, moved on. -/
def lateTimes : OpenPartialHomeomorph ℝ ℝ :=
  (Homeomorph.addRight 1).toOpenPartialHomeomorph.restrOpen (Ioi 0) isOpen_Ioi

/-- The times in the middle. -/
def middleTimes : OpenPartialHomeomorph ℝ ℝ := .ofSet (Ioo (-1) 1) isOpen_Ioo

/-- The change of time is smooth and keeps the direction. -/
private structure IsGood (τ : OpenPartialHomeomorph ℝ ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ τ τ.source
  contDiffOn_symm : ContDiffOn ℝ ∞ τ.symm τ.target
  deriv_pos : ∀ t ∈ τ.source, 0 < deriv τ t

private theorem isGood_early : IsGood earlyTimes where
  contDiffOn := (contDiff_id.sub contDiff_const).contDiffOn
  contDiffOn_symm := (contDiff_id.add contDiff_const).contDiffOn
  deriv_pos t _ := by
    show 0 < deriv (fun t : ℝ => t - 1) t
    simp

private theorem isGood_late : IsGood lateTimes where
  contDiffOn := (contDiff_id.add contDiff_const).contDiffOn
  contDiffOn_symm := (contDiff_id.sub contDiff_const).contDiffOn
  deriv_pos t _ := by
    show 0 < deriv (fun t : ℝ => t + 1) t
    simp

private theorem isGood_middle : IsGood middleTimes where
  contDiffOn := contDiff_id.contDiffOn
  contDiffOn_symm := contDiff_id.contDiffOn
  deriv_pos t _ := by
    show 0 < deriv (fun t : ℝ => t) t
    simp

section

variable {Y : Type} [TopologicalSpace Y]

private theorem source_early : (earlyTimes.prod (.refl Y)).source = {p | p.1 < 0} :=
  ext fun _ => ⟨fun h => h.1.2, fun h => ⟨⟨mem_univ _, h⟩, mem_univ _⟩⟩

private theorem source_late : (lateTimes.prod (.refl Y)).source = {p | 0 < p.1} :=
  ext fun _ => ⟨fun h => h.1.2, fun h => ⟨⟨mem_univ _, h⟩, mem_univ _⟩⟩

private theorem lt_of_mem_early {p : ℝ × Y} (hp : p ∈ (earlyTimes.prod (.refl Y)).target) :
    p.1 < -1 := by
  have h : p.1 + 1 < 0 := hp.1.2
  exact lt_neg_iff_add_neg.2 h

private theorem lt_of_mem_late {p : ℝ × Y} (hp : p ∈ (lateTimes.prod (.refl Y)).target) :
    1 < p.1 := sub_pos.1 hp.1.2

private theorem image_early (s : Set ℝ) :
    earlyTimes.prod (.refl Y) '' {p | p.1 ∈ s} = {p | p.1 + 1 ∈ s} := by
  refine Subset.antisymm ?_ fun p hp =>
    ⟨(p.1 + 1, p.2), hp, Prod.ext (add_sub_cancel_right _ _) rfl⟩
  rintro _ ⟨p, hp, rfl⟩
  show p.1 - 1 + 1 ∈ s
  rwa [sub_add_cancel]

private theorem image_late (s : Set ℝ) :
    lateTimes.prod (.refl Y) '' {p | p.1 ∈ s} = {p | p.1 - 1 ∈ s} := by
  refine Subset.antisymm ?_ fun p hp => ⟨(p.1 - 1, p.2), hp, Prod.ext (sub_add_cancel _ _) rfl⟩
  rintro _ ⟨p, hp, rfl⟩
  show p.1 + 1 - 1 ∈ s
  rwa [add_sub_cancel_right]

end

/-- Sets are disjoint if their points tell them apart. -/
private theorem pairwise_disjoint_of_index {α ι : Type*} {A : ι → Set α} (g : α → ι)
    (h : ∀ i, ∀ p ∈ A i, g p = i) : Pairwise (onFun Disjoint A) := fun i j hij =>
  disjoint_left.2 fun p hi hj => hij ((h i p hi).symm.trans (h j p hj))

variable {𝒮 : Type*} [SliceType 𝒮] {N K : 𝒮}
  {φ : OpenPartialHomeomorph (datum K).Slice (datum N).Slice}
  {U : (datum K).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

private theorem IsGood.isMark {τ : OpenPartialHomeomorph ℝ ℝ} (hτ : IsGood τ)
    (h : (datum K).frame.IsPositive (datum N).frame φ) (hU : ∀ x p q, U x (p * q) = U x p * U x q)
    (hF : (datum K).bundle.IsCovered (datum N).bundle.toMetricBundle φ U) :
    IsMark (datum N).bundle.cylinder K (τ.prod φ) fun p => U p.2 where
  isPositive := h.prod hτ.contDiffOn hτ.contDiffOn_symm hτ.deriv_pos
  map_mul p := hU p.2
  isCovered := hF.prod hτ.contDiffOn hτ.contDiffOn_symm

variable [ConnectedSpace (datum N).Slice]

/-- **A slice in the middle** of a cylinder: the cylinder over `N` has a neck which is a piece of
the cylinder over `K`, if the bundles are isomorphic. -/
theorem SliceType.isMarkedCut_middle (hN : HasIndexStep (indexStep 𝒮) (𝓡 3) (datum N).Slice)
    (hs : φ.source = univ) (ht : φ.target = univ)
    (h : (datum K).frame.IsPositive (datum N).frame φ) (hU : ∀ x p q, U x (p * q) = U x p * U x q)
    (hF : (datum K).bundle.IsCovered (datum N).bundle.toMetricBundle φ U) :
    IsMarkedCut (datum N).bundle.cylinder (N₁ := fun _ : Unit => N) (N₂ := noSlice)
      (N₁' := noSlice) (N₂' := fun _ : Unit => N) (K := fun _ : Unit => K)
      (Sum.rec (fun _ => earlyTimes.prod (.refl (datum N).Slice)) fun k => k.elim)
      (Sum.rec (fun k => k.elim) fun _ => lateTimes.prod (.refl (datum N).Slice))
      (fun _ _ => .refl ℝ ℍ[ℝ]) (fun _ _ => .refl ℝ ℍ[ℝ])
      (fun _ => middleTimes.prod φ) (fun _ p => U p.2) {p | p.1 < 0} {p | 0 < p.1} := by
  have hN' := MetricBundle.AgreesAlong.refl (datum N).bundle.toMetricBundle
  have h0 {τ : OpenPartialHomeomorph ℝ ℝ} (hτ : IsGood τ) :
      IsMark (datum N).bundle.cylinder N (τ.prod (.refl (datum N).Slice)) fun _ => .refl ℝ ℍ[ℝ] :=
    hτ.isMark hN'.isPositive (fun _ _ _ => rfl) hN'.isCovered
  exact
    { hasIndexStep := hN.prod
      source_incoming := by
        rintro (i | i)
        · exact source_early
        · exact i.elim
      source_outgoing := by
        rintro (i | i)
        · exact i.elim
        · exact source_late
      isMark_incoming := by
        rintro (i | i)
        · exact h0 isGood_early
        · exact i.elim
      isMark_outgoing := by
        rintro (i | i)
        · exact i.elim
        · exact h0 isGood_late
      isClosed_incoming := by
        rintro (i | i)
        · exact (congrArg IsClosed (image_early (Iic (-1)))).mpr
            (isClosed_Iic.preimage (continuous_fst.add continuous_const))
        · exact i.elim
      isClosed_outgoing := by
        rintro (i | i)
        · exact i.elim
        · exact (congrArg IsClosed (image_late (Ici 1))).mpr
            (isClosed_Ici.preimage (continuous_fst.sub continuous_const))
      disjoint := pairwise_disjoint_of_index (fun p => if p.1 < 0 then .inl (.inl ())
        else .inr (.inr ())) (by
          rintro ((i | i) | (i | i)) p hp
          · exact if_pos ((lt_of_mem_early hp).trans (by norm_num))
          · exact i.elim
          · exact i.elim
          · exact if_neg (one_pos.trans (lt_of_mem_late hp)).not_gt)
      isCompact r hr := by
        refine (congrArg IsCompact (ext fun p => ?_)).mp
          ((isCompact_Icc (a := -(r + 1)) (b := r + 1)).prod isCompact_univ)
        have h1 := Set.ext_iff.1 (image_early (Y := (datum N).Slice) (Iio (-r))) p
        have h2 := Set.ext_iff.1 (image_late (Y := (datum N).Slice) (Ioi r)) p
        constructor
        · rintro ⟨⟨ha, hb⟩, -⟩ (h3 | h3) <;> obtain ⟨i | i, hi⟩ := mem_iUnion.1 h3
          · have h4 : p.1 + 1 < -r := h1.1 hi
            linarith
          · exact i.elim
          · exact i.elim
          · have h4 : r < p.1 - 1 := h2.1 hi
            exact hb.not_gt (lt_sub_iff_add_lt.1 h4)
        · refine fun h3 => ⟨⟨not_lt.1 fun h4 => h3 (.inl (mem_iUnion.2 ⟨.inl (), h1.2 ?_⟩)),
            not_lt.1 fun h4 => h3 (.inr (mem_iUnion.2 ⟨.inr (), h2.2 ?_⟩))⟩, mem_univ _⟩
          · show p.1 + 1 < -r
            linarith
          · show r < p.1 - 1
            exact lt_sub_iff_add_lt.2 h4
      exists_mem_target := fun V hV ⟨p, hp⟩ => ⟨(-2, p.2), (hV.mem_iff p.2 _ _).1 hp,
        .inl ⟨.inl (), ⟨mem_univ _, by show (-2 : ℝ) + 1 < 0; norm_num⟩, mem_univ _⟩⟩
      isCut :=
        { isOpen_left := isOpen_lt continuous_fst continuous_const
          isOpen_right := isOpen_lt continuous_const continuous_fst
          disjoint := disjoint_left.2 fun p hp hp' => lt_asymm (show p.1 < 0 from hp) hp'
          compl_eq := by
            refine Subset.antisymm (fun p hp => .inl (mem_iUnion.2 ⟨(), φ.symm p.2, Prod.ext
              (le_antisymm (not_lt.1 fun h3 => hp (.inl h3)) (not_lt.1 fun h3 => hp (.inr h3)))
              (φ.right_inv (ht ▸ mem_univ _))⟩)) ?_
            rintro p (hp | hp)
            · obtain ⟨-, y, rfl⟩ := mem_iUnion.1 hp
              rintro (h3 | h3) <;> exact lt_irrefl (0 : ℝ) h3
            · exact (mem_iUnion.1 hp).elim fun k => k.elim
          source_eq _ := congrArg (Ioo (-1 : ℝ) 1 ×ˢ ·) hs
          source_eq' k := k.elim
          mem_left _ _ _ _ h := h
          mem_right _ _ _ h _ := h
          mem_right' k := k.elim
          mem_left' k := k.elim }
      nonempty_left := ⟨(-1, Classical.arbitrary (datum N).Slice), by simp⟩
      nonempty_right := ⟨(1, Classical.arbitrary (datum N).Slice), by simp⟩
      isMark _ := isGood_middle.isMark h hU hF
      disjoint_neck := pairwise_disjoint_of_index (fun p => if p.1 < -1 then .inr (.inl (.inl ()))
        else if p.1 < 1 then .inl () else .inr (.inr (.inr ()))) (by
          rintro (i | (i | i) | (i | i)) p hp
          · exact (if_neg hp.1.1.not_gt).trans (if_pos hp.1.2)
          · exact if_pos (lt_of_mem_early hp)
          · exact i.elim
          · exact i.elim
          · exact (if_neg ((le_trans (by norm_num) (lt_of_mem_late hp).le).not_gt)).trans
              (if_neg (lt_of_mem_late hp).not_gt))
      incoming_inl _ _ hp := (lt_of_mem_early hp).trans (by norm_num)
      incoming_inr k := k.elim
      outgoing_inl k := k.elim
      outgoing_inr _ _ hp := one_pos.trans (lt_of_mem_late hp) }

/-- **A slice in the middle** whose bundle agrees with that of the slice `N`: the cylinder and its
two parts lie in the product of the line with `N`. -/
theorem SliceType.exists_isEmbedded_middle
    (hN : HasIndexStep (indexStep 𝒮) (𝓡 3) (datum N).Slice) (hs : φ.source = univ)
    (ht : φ.target = univ) (h : (datum K).bundle.AgreesAlong (datum N).bundle.toMetricBundle φ) :
    ∃ (X : Bordism (Sum.elim (fun _ : Unit => N) noSlice) (Sum.elim noSlice fun _ : Unit => N))
      (L : Bordism (Sum.elim (fun _ : Unit => N) noSlice) (Sum.elim noSlice fun _ : Unit => K))
      (R : Bordism (Sum.elim noSlice fun _ : Unit => K) (Sum.elim (fun _ : Unit => N) noSlice))
      (a : _) (a₁ : _) (a₂ : _) (b : _) (b' : _),
      X.IsComposite L R (a₁.trans a.symm) (a₂.trans a.symm) b b' ∧
      X.IsEmbedded (datum N).bundle.cylinder univ
        (Sum.rec (fun _ => earlyTimes.prod (.refl (datum N).Slice)) fun k => k.elim)
        (Sum.rec (fun k => k.elim) fun _ => lateTimes.prod (.refl (datum N).Slice)) a ∧
      L.IsEmbedded (datum N).bundle.cylinder {p | p.1 < 0}
        (Sum.rec (fun _ => earlyTimes.prod (.refl (datum N).Slice)) fun k => k.elim)
        (Sum.rec (fun k => k.elim) fun _ => lateEnd (middleTimes.prod φ)) a₁ ∧
      R.IsEmbedded (datum N).bundle.cylinder {p | 0 < p.1}
        (Sum.rec (fun k => k.elim) fun _ => earlyEnd (middleTimes.prod φ))
        (Sum.rec (fun _ => lateTimes.prod (.refl (datum N).Slice)) fun k => k.elim) a₂ := by
  have h0 {K : 𝒮} {φ : OpenPartialHomeomorph (datum K).Slice (datum N).Slice}
      (h : (datum K).bundle.AgreesAlong (datum N).bundle.toMetricBundle φ)
      {τ : OpenPartialHomeomorph ℝ ℝ} (hτ : IsGood τ) :=
    h.prod hτ.contDiffOn hτ.contDiffOn_symm hτ.deriv_pos
  have hN' := MetricBundle.AgreesAlong.refl (datum N).bundle.toMetricBundle
  obtain ⟨X, L, R, a, a₁, a₂, b, hX, hXF, hL, hR⟩ := (isMarkedCut_middle hN hs ht h.isPositive
    (fun _ _ _ => rfl) h.isCovered).exists_isEmbedded (F₁ := (datum N).bundle.cylinder) (by
      rintro (i | i)
      · exact h0 hN' isGood_early
      · exact i.elim) (by
      rintro (i | i)
      · exact i.elim
      · exact h0 hN' isGood_late) fun _ => h0 h isGood_middle
  exact ⟨X, L, R, a, a₁, a₂, _, b, hX, hXF,
    ⟨hL.source_eq, hL.target_eq, hL.agreesAlong, Sum.rec (fun i => hL.incoming (.inl i)) (·.elim),
      Sum.rec (·.elim) fun k => hL.outgoing (.inr k)⟩,
    ⟨hR.source_eq, hR.target_eq, hR.agreesAlong, Sum.rec (·.elim) fun i => hR.incoming (.inr i),
      Sum.rec (fun k => hR.outgoing (.inl k)) (·.elim)⟩⟩

/-- **Cylinders are composites** along slices with isomorphic bundles. -/
theorem SliceType.exists_isComposite_middle
    (hN : HasIndexStep (indexStep 𝒮) (𝓡 3) (datum N).Slice) (hs : φ.source = univ)
    (ht : φ.target = univ) (h : (datum K).frame.IsPositive (datum N).frame φ)
    (hU : ∀ x p q, U x (p * q) = U x p * U x q)
    (hF : (datum K).bundle.IsCovered (datum N).bundle.toMetricBundle φ U) :
    ∃ (X : Bordism (Sum.elim (fun _ : Unit => N) noSlice) (Sum.elim noSlice fun _ : Unit => N))
      (L : Bordism (Sum.elim (fun _ : Unit => N) noSlice) (Sum.elim noSlice fun _ : Unit => K))
      (R : Bordism (Sum.elim noSlice fun _ : Unit => K) (Sum.elim (fun _ : Unit => N) noSlice))
      (Y : Bordism (fun _ : Unit => N) fun _ : Unit => N) (left : _) (right : _) (b : _) (b' : _)
      (j : _) (V : _), X.IsComposite L R left right b b' ∧ Y.IsCylinder ∧
        (X.reindex (Equiv.sumEmpty Unit Empty).symm (Equiv.emptySum Empty Unit).symm :
          Bordism (fun _ : Unit => N) fun _ : Unit => N).IsIsomorphism Y j V := by
  have hN' := MetricBundle.AgreesAlong.refl (datum N).bundle.cylinder.toMetricBundle
  obtain ⟨X, L, R, left, right, b, b', a, -, -, S, -, -, hX, hXF, -, -⟩ :=
    (isMarkedCut_middle hN hs ht h hU hF).exists_isComposite
  obtain ⟨Y, hY⟩ := exists_isCylinder N hN
  obtain ⟨a', S', hYF⟩ := IsMark.exists_isPart (F := (datum N).bundle.cylinder) (N := N)
    (c := .refl _) (m := fun _ => .refl ℝ ℍ[ℝ])
    ⟨hN'.isPositive, fun _ _ _ => rfl, hN'.isCovered⟩ rfl zero_le_one hY
  obtain ⟨V, hV⟩ := (hXF.reindex (Equiv.sumEmpty Unit Empty).symm
    (Equiv.emptySum Empty Unit).symm).isIsomorphism hYF
  exact ⟨X, L, R, Y, left, right, b, b', _, V, hX, hY, hV⟩

end FurtherProofs.Orbifold
