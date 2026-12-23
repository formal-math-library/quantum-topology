/-
The sheets of a map to the strip over convex sets, up to the edges.
-/
import Canon.Lemmas.RiemannSurface.StripSheets
import Canon.Lemmas.RiemannSurface.UnbranchedSheets

/-!
# Sheets over the closed strip

Off finitely many values in the open strip a map to the strip has over each convex part of the
closed strip as many continuous sheets as its degree.  Two systems of sheets agree near a common
point up to the order, so that sums over all sheets are functions on the strip.  Off finitely many
heights there are even sheets over the whole strip at once.

## Main definitions

* `BorderedFloer.Isotopy.IsSheeting`: a system of sheets.
* `BorderedFloer.Isotopy.sheetSum`: the sum over the sheets.

## Main results

* `BorderedFloer.Isotopy.exists_stripSections`: the sheets.
* `BorderedFloer.Isotopy.IsSheeting.exists_perm`: two systems of sheets.
* `BorderedFloer.Isotopy.exists_sheeting_heights`: sheets off finitely many heights.
-/

open scoped Topology Manifold ContDiff
open Set Filter StripCover

noncomputable section

namespace BorderedFloer.Isotopy

/-- The closed strip. -/
def planeStrip : Set ℂ := Complex.re ⁻¹' Icc (0 : ℝ) 1

theorem isClosed_planeStrip : IsClosed planeStrip := isClosed_Icc.preimage Complex.continuous_re

theorem convex_planeStrip : Convex ℝ planeStrip :=
  (convex_Icc (0 : ℝ) 1).linear_preimage Complex.reLm

variable {X : Type*} [TopologicalSpace X] {v : X → ℂ} {P : Set X} {d : ℕ} {C C' : Set ℂ}
  {S S' : Fin d → ℂ → X}

/-- A system of sheets of `v` over `C`: continuous sections, different at each point, which exhaust
the fibres off the punctures `P`. -/
structure IsSheeting (v : X → ℂ) (P : Set X) (C : Set ℂ) (S : Fin d → ℂ → X) : Prop where
  /-- The sections are continuous. -/
  continuousOn : ∀ j, ContinuousOn (S j) C
  /-- They avoid the punctures. -/
  notMem : ∀ j, ∀ z ∈ C, S j z ∉ P
  /-- They are sections. -/
  section_eq : ∀ j, ∀ z ∈ C, v (S j z) = z
  /-- They are different. -/
  injective : ∀ z ∈ C, Function.Injective fun j => S j z
  /-- They exhaust the fibres. -/
  fibre : ∀ z ∈ C, ∀ q ∉ P, v q = z → ∃ j, S j z = q

namespace IsSheeting

/-- Sheets restrict. -/
theorem mono (h : IsSheeting v P C S) (hC : C' ⊆ C) : IsSheeting v P C' S :=
  ⟨fun j => (h.continuousOn j).mono hC, fun j z hz => h.notMem j z (hC hz),
    fun j z hz => h.section_eq j z (hC hz), fun z hz => h.injective z (hC hz),
    fun z hz => h.fibre z (hC hz)⟩

/-- A continuous section agrees with one of the sheets near each point. -/
theorem eventuallyEq [T2Space X] (h : IsSheeting v P C S) {σ : ℂ → X} {z : ℂ} (hz : z ∈ C)
    (hσ : ContinuousWithinAt σ C z) (hσP : ∀ w ∈ C, σ w ∉ P) (hσv : ∀ w ∈ C, v (σ w) = w)
    {j : Fin d} (hj : S j z = σ z) : σ =ᶠ[𝓝[C] z] S j := by
  have hne : ∀ᶠ w in 𝓝[C] z, ∀ i, i ≠ j → S i w ≠ σ w := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : i = j
    · exact Eventually.of_forall fun w h' => (h' hi).elim
    · have h1 : S i z ≠ σ z := fun h' => hi (h.injective z hz (h'.trans hj.symm))
      exact (((h.continuousOn i z hz).tendsto.prodMk_nhds hσ.tendsto).eventually
        (isClosed_diagonal.isOpen_compl.mem_nhds h1)).mono fun w hw _ => hw
  filter_upwards [hne, self_mem_nhdsWithin] with w hw hwC
  obtain ⟨i, hi⟩ := h.fibre w hwC (σ w) (hσP w hwC) (hσv w hwC)
  by_cases hij : i = j
  · rw [← hi, hij]
  · exact (hw i hij hi).elim

/-- **Two systems of sheets** agree near a common point up to the order. -/
theorem exists_perm [T2Space X] (h : IsSheeting v P C S) (h' : IsSheeting v P C S') {z : ℂ}
    (hz : z ∈ C) : ∃ π : Equiv.Perm (Fin d), ∀ j, S j =ᶠ[𝓝[C] z] S' (π j) := by
  choose π hπ using fun j => h'.fibre z hz (S j z) (h.notMem j z hz) (h.section_eq j z hz)
  have hinj : Function.Injective π := fun i j hij => h.injective z hz (by
    show S i z = S j z
    rw [← hπ i, ← hπ j, hij])
  exact ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 hinj), fun j =>
    h'.eventuallyEq hz (h.continuousOn j z hz) (h.notMem j) (h.section_eq j) (hπ j)⟩

end IsSheeting

/-- The sum of a local expression in the sheets `S z` near `z`. -/
def sheetSum (S : ℂ → Fin d → ℂ → X) (Ψ : (ℂ → X) → ℂ → ℝ) (z : ℂ) : ℝ := ∑ j, Ψ (S z j) z

/-- **The sum over the sheets** may be taken over any system of sheets near the point. -/
theorem sheetSum_eq [T2Space X] {S : ℂ → Fin d → ℂ → X} {O : Set ℂ} {Ψ : (ℂ → X) → ℂ → ℝ} {z : ℂ}
    (hΨ : ∀ σ τ : ℂ → X, σ =ᶠ[𝓝[O] z] τ → Ψ σ z = Ψ τ z) (h : IsSheeting v P C (S z))
    (hC : C ∈ 𝓝[O] z) (h' : IsSheeting v P C' S') (hC' : C' ∈ 𝓝[O] z) (hz : z ∈ C) (hz' : z ∈ C') :
    sheetSum S Ψ z = ∑ j, Ψ (S' j) z := by
  obtain ⟨π, hπ⟩ := (h.mono (inter_subset_left (t := C'))).exists_perm
    (h'.mono (inter_subset_right (s := C))) ⟨hz, hz'⟩
  rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun j _ => hΨ _ _ ?_
  exact (hπ j).filter_mono (nhdsWithin_le_iff.2 (inter_mem hC hC'))

/-- **Sheets off finitely many heights.**  If there are sheets over every convex part of the strip
that avoids a finite set, there are sheets over the closed strip less the heights of its points. -/
theorem exists_sheeting_heights {B : Set ℂ} (hB : B.Finite) [Nonempty X]
    (h : ∀ C ⊆ planeStrip \ B, Convex ℝ C → C.Nonempty →
      ∃ S : Fin d → ℂ → X, IsSheeting v P C S) :
    ∃ S : Fin d → ℂ → X, IsSheeting v P (planeStrip ∩ {z | z.im ∉ Complex.im '' B}) S := by
  classical
  set T := Complex.im '' B
  have hT : T.Finite := hB.image _
  set O := planeStrip ∩ {z : ℂ | z.im ∉ T}
  -- the parts between two heights
  set I : ℂ → Set ℝ := fun z => {s | ∀ t ∈ T, (t < z.im → t < s) ∧ (z.im < t → s < t)}
  set C : ℂ → Set ℂ := fun z => planeStrip ∩ Complex.im ⁻¹' I z
  have hI : ∀ z, (I z).OrdConnected := fun z => ⟨fun a ha b hb s hs t ht =>
    ⟨fun h => ((ha t ht).1 h).trans_le hs.1, fun h => hs.2.trans_lt ((hb t ht).2 h)⟩⟩
  have hmem : ∀ z ∈ O, z ∈ C z := fun z hz => ⟨hz.1, fun t _ => ⟨id, id⟩⟩
  have hsub : ∀ z ∈ O, C z ⊆ planeStrip \ B := fun z hz w hw => ⟨hw.1, fun hwB => by
    have h1 := hw.2 _ (mem_image_of_mem _ hwB)
    rcases lt_trichotomy w.im z.im with h2 | h2 | h2
    · exact lt_irrefl _ (h1.1 h2)
    · exact hz.2 (h2 ▸ mem_image_of_mem _ hwB)
    · exact lt_irrefl _ (h1.2 h2)⟩
  have hne : ∀ z ∈ O, ∃ S : Fin d → ℂ → X, IsSheeting v P (C z) S := fun z hz => h _ (hsub z hz)
    (convex_planeStrip.inter ((hI z).convex.linear_preimage Complex.imLm)) ⟨z, hmem z hz⟩
  have hnhds : ∀ z ∈ O, ∀ᶠ w in 𝓝[O] z, w ∈ C z ∧ C w = C z := fun z hz => by
    have h1 : ∀ᶠ w in 𝓝 z, ∀ t ∈ T, (t < z.im → t < w.im) ∧ (z.im < t → w.im < t) :=
      (eventually_all_finite hT).2 fun t _ => (eventually_imp_distrib_left.2 fun h' =>
        Complex.continuous_im.continuousAt.eventually_const_lt h').and
        (eventually_imp_distrib_left.2 fun h' =>
          Complex.continuous_im.continuousAt.eventually_lt_const h')
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with w hw hwO
    refine ⟨⟨hwO.1, hw⟩, ?_⟩
    have h2 : ∀ t ∈ T, (t < w.im ↔ t < z.im) ∧ (w.im < t ↔ z.im < t) := fun t ht => by
      have h3 : z.im ≠ t := fun h' => hz.2 (h' ▸ ht)
      constructor <;> constructor
      · exact fun h4 => h3.lt_or_gt.resolve_left fun h5 => lt_asymm h4 ((hw t ht).2 h5)
      · exact (hw t ht).1
      · exact fun h4 => h3.lt_or_gt.resolve_right fun h5 => lt_asymm h4 ((hw t ht).1 h5)
      · exact (hw t ht).2
    have h3 : I w = I z := by
      ext s
      exact forall₂_congr fun t ht => by rw [(h2 t ht).1, (h2 t ht).2]
    simp only [C, h3]
  set F : Set ℂ → Fin d → ℂ → X := fun D =>
    if hD : ∃ S : Fin d → ℂ → X, IsSheeting v P D S then hD.choose else Classical.arbitrary _
  have hF : ∀ z ∈ O, IsSheeting v P (C z) (F (C z)) := fun z hz => by
    simp only [F, dif_pos (hne z hz)]
    exact (hne z hz).choose_spec
  refine ⟨fun j z => F (C z) j z, fun j z hz => ?_, fun j z hz => (hF z hz).notMem j z (hmem z hz),
    fun j z hz => (hF z hz).section_eq j z (hmem z hz),
    fun z hz => (hF z hz).injective z (hmem z hz), fun z hz => (hF z hz).fibre z (hmem z hz)⟩
  have h1 := ((hF z hz).continuousOn j z (hmem z hz)).mono_of_mem_nhdsWithin (s := O)
    ((hnhds z hz).mono fun w hw => hw.1)
  exact h1.congr_of_eventuallyEq ((hnhds z hz).mono fun w hw =>
    show F (C w) j w = F (C z) j w by rw [hw.2]) rfl

variable [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] [CompactSpace X]
  {Q : Set X}

/-- **The sheets over the closed strip.** -/
theorem exists_stripSections (hv : IsStripMap v P Q) :
    ∃ B : Set ℂ, B.Finite ∧ (∀ w ∈ B, w.re ∈ Ioo (0 : ℝ) 1) ∧
      ∀ C ⊆ planeStrip \ B, Convex ℝ C → C.Nonempty →
        ∃ S : Fin P.ncard → ℂ → X, IsSheeting v (P ∪ Q) C S := by
  obtain ⟨d, hd⟩ := hv.isDiscMap.exists_degree hv.isNowhereConstant
  obtain ⟨d', hP, -, -, hline, B, hB, hfull⟩ := hv.exists_degree
  have hdd : d' = d := by
    have h0 : ((0 : ℂ)).re ∈ Icc (0 : ℝ) 1 := by simp
    rw [← hline 0 (.inl rfl), ← hv.completion_fibre h0]
    exact (hd _ (norm_toDisc_le h0)).2 fun q hq =>
      hv.isDiscMap.isSimplePoint_of_mem_boundary hv.isNowhereConstant
        (hv.isDiscMap.mem_boundary_of_norm_eq_one hv.isNowhereConstant
          (by rw [hq, norm_toDisc_of_line (.inl rfl)]))
  subst hdd hP
  refine ⟨{w ∈ B | w.re ∈ Ioo (0 : ℝ) 1}, hB.subset (sep_subset _ _), fun w hw => hw.2,
    fun C hC hCc hCne => ?_⟩
  have hfib : ∀ w ∈ C, {q | q ∉ P ∪ Q ∧ v q = w}.ncard = P.ncard := fun w hw => by
    have h1 : w.re ∈ Icc (0 : ℝ) 1 := (hC hw).1
    by_cases hI : w.re ∈ Ioo (0 : ℝ) 1
    · exact hfull w h1 fun h => (hC hw).2 ⟨h, hI⟩
    · refine hline w ?_
      by_contra! h
      exact hI ⟨h1.1.lt_of_ne' h.1, h1.2.lt_of_ne h.2⟩
  obtain ⟨S, hSc, hSv, hSi, hSf⟩ := hv.isDiscMap.exists_sections hv.isNowhereConstant
    (fun w hw => (hd w hw).1) hCc hCne (g := toDisc)
    (fun w hw => by
      have : ContinuousAt toDisc w := by
        refine ContinuousAt.div ?_ ?_ (exp_add_I_ne_zero (hC hw).1) <;> fun_prop
      exact this.continuousWithinAt) (fun w hw => norm_toDisc_le (hC hw).1)
    fun w hw => by rw [hv.completion_fibre (hC hw).1, hfib w hw]
  have hmem : ∀ i, ∀ w ∈ C, S i w ∉ P ∪ Q ∧ v (S i w) = w := fun i w hw =>
    (hv.completion_fibre (hC hw).1).subset (hSv i w hw)
  exact ⟨S, hSc, fun j z hz => (hmem j z hz).1, fun j z hz => (hmem j z hz).2, hSi,
    fun z hz q hq hqz => hSf z hz q (by rw [IsStripMap.completion_of_notMem hq, hqz])⟩

end BorderedFloer.Isotopy
