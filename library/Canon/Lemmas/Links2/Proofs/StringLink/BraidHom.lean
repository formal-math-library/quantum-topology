import Canon.Lemmas.Clasper.PureBraidInverse
import Canon.Lemmas.Links2.Proofs.StringLink.PureCurves

/-!
# Pure braids as classes of tangles

The proofs send a pure braid to a class of tangles in the slab modulo heavy box moves,
`Canon.SlabTangle.braidHom`.  Tangles in the slab are string links over the plane.  The value at a
pure braid is the class of every string link that is a geometric braid of this class, and the values
are the classes of the string links in the official submonoid of pure braids.

## Main results

* `Published2.Links.StringLink.braidHom_eq_cls`: the value at a pure braid.
* `Published2.Links.StringLink.range_braidHom`: the values are the classes of pure braids.
-/

open Set
open scoped ContDiff
open Canon (SlabTangle BraidWord)
open Canon.BraidGroup (ofWord toPerm)
open Canon.SlabTangle (braidHom braidHom_ofWord braidTangle cls)
open Checks.GeometricBraid
open Clasper (StringLinkClass)
open Published2.Links.PureCurves

namespace Published2.Links.StringLink

variable {m : ℕ}

/-- A connected set that meets one of finitely many disjoint closed sets and is covered by them lies
in this set. -/
theorem subset_of_subset_iUnion {X : Type*} [TopologicalSpace X] {A : Set X} {B : Fin m → Set X}
    (hA : IsPreconnected A) (hB : ∀ k, IsClosed (B k)) (hd : ∀ k l x, x ∈ B k → x ∈ B l → k = l)
    (h : A ⊆ ⋃ k, B k) {k : Fin m} (hk : (A ∩ B k).Nonempty) : A ⊆ B k := by
  have hV : IsClosed (⋃ l : {l : Fin m // l ≠ k}, B l) := isClosed_iUnion_of_finite fun l => hB l
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 hA (B k) _ (hB k) hV (fun x hx => ?_)
    (eq_empty_of_forall_notMem fun x hx => ?_)).resolve_right fun hV' => ?_
  · obtain ⟨l, hl⟩ := mem_iUnion.1 (h hx)
    by_cases e : l = k
    · exact .inl (e ▸ hl)
    · exact .inr (mem_iUnion.2 ⟨⟨l, e⟩, hl⟩)
  · obtain ⟨l, hl⟩ := mem_iUnion.1 hx.2.2
    exact l.2 (hd _ _ x hl hx.2.1)
  · obtain ⟨x, hx, hxk⟩ := hk
    obtain ⟨l, hl⟩ := mem_iUnion.1 (hV' hx)
    exact l.2 (hd _ _ x hl hxk)

/-- **A tangle whose image is a geometric braid is the tangle of a word** for this braid. -/
theorem isIsotopic_of_isGeometricBraidOf {b : Braid.BraidGroup m} {γ : SlabTangle m 0}
    (h : Braid.IsGeometricBraidOf b ((· - EuclideanSpace.single 0 1) '' γ.image)) :
    ∃ (w : BraidWord m) (hw : toPerm (ofWord w) = 1),
      Braid.BraidGroup.mk m (FreeGroup.mk w) = b ∧ γ.IsIsotopic (braidTangle w hw) := by
  obtain ⟨w, Γ, rfl, hΓ, hgeo, himage⟩ := isGeometricBraidOf_iff.1 h
  have h0 := hΓ.isStrands 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hΓ.isStrands 1 ⟨zero_le_one, le_rfl⟩
  set β := Γ 1
  -- the arcs of the tangle are the strands
  let g : Fin m → ℝ → EuclideanSpace ℝ (Fin 3) := fun k t =>
    !₂[(β k (1 - t)).re + 1, (β k (1 - t)).im, t]
  have hg : ∀ k, Continuous (g k) := fun k => by
    have hβ : Continuous fun t => β k (1 - t) :=
      (h1.contDiff k).continuous.comp (continuous_const.sub continuous_id)
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    fin_cases j
    · exact (Complex.continuous_re.comp hβ).add continuous_const
    · exact Complex.continuous_im.comp hβ
    · exact continuous_id
  have hgi : ∀ k l t t', t ∈ Icc (0 : ℝ) 1 → g k t = g l t' → k = l ∧ t = t' :=
    fun k l t t' ht e => by
      obtain rfl : t = t' := by simpa [g] using congrArg (fun x => x 2) e
      refine ⟨(h1.mem (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).1 (Complex.ext ?_ ?_), rfl⟩
      · simpa [g] using congrArg (fun x => x 0) e
      · simpa [g] using congrArg (fun x => x 1) e
  have hunion : γ.image = ⋃ k, g k '' Icc 0 1 := by
    ext x
    have hx : x ∈ γ.image ↔ x - EuclideanSpace.single 0 1 ∈ strandSet β := by
      rw [← himage]
      exact (sub_left_injective (b := EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).mem_set_image.symm
    rw [hx, mem_iUnion]
    constructor
    · rintro ⟨k, s, hs0, hs1, e⟩
      refine ⟨k, 1 - s, ⟨by linarith, by linarith⟩, ?_⟩
      rw [sub_eq_iff_eq_add] at e
      rw [e]
      ext j
      fin_cases j <;> simp [g]
    · rintro ⟨k, t, ht, rfl⟩
      refine ⟨k, 1 - t, by linarith [ht.2], by linarith [ht.1], ?_⟩
      ext j
      fin_cases j <;> simp [g]
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hout : ∀ k t, t ∉ Ioo (0 : ℝ) 1 → γ.toFun k t = !₂[(k : ℝ) + 1, 0, t] := fun k t =>
    SlabTangle.toFun_of_notMem γ k
  have harc : ∀ k, γ.toFun k '' Icc 0 1 = g k '' Icc 0 1 := fun k => by
    have htop : (γ.toFun k '' Icc 0 1 ∩ g k '' Icc 0 1).Nonempty :=
      ⟨_, mem_image_of_mem _ h11, 1, h11, by
        rw [hout k 1 (by simp)]
        simp [g, h1.top]⟩
    refine Subset.antisymm (subset_of_subset_iUnion
      (isPreconnected_Icc.image _ (γ.smooth k).continuous.continuousOn)
      (fun l => (isCompact_Icc.image (hg l)).isClosed) ?_ ?_ htop) (subset_of_subset_iUnion
      (isPreconnected_Icc.image _ (hg k).continuousOn)
      (fun l => (isCompact_Icc.image (γ.smooth l).continuous).isClosed) ?_ ?_
      (inter_comm _ _ ▸ htop))
    · rintro k l _ ⟨t, ht, rfl⟩ ⟨t', -, e⟩
      exact (hgi k l t t' ht e.symm).1
    · rw [← hunion]
      exact subset_iUnion (fun k => γ.toFun k '' Icc 0 1) k
    · rintro k l _ ⟨t, ht, rfl⟩ ⟨t', ht', e⟩
      exact (γ.injective k l t ht t' ht' e.symm).1
    · refine (subset_iUnion (fun k => g k '' Icc 0 1) k).trans ?_
      rw [← hunion]
      exact subset_rfl
  -- the strands rest near the ends
  obtain ⟨δ, hδ, hv⟩ := γ.vertical
  have hβ : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, t < δ ∨ 1 - δ < t → β k (1 - t) = (k.val : ℂ) :=
    fun k t ht ht' => by
      obtain ⟨t', -, e⟩ := (harc k).subset (mem_image_of_mem _ ht)
      rw [hv k t ht'] at e
      obtain rfl : t' = t := by simpa [g] using congrArg (fun x => x 2) e
      refine Complex.ext ?_ ?_
      · simpa [g] using congrArg (fun x => x 0) e
      · simpa [g] using congrArg (fun x => x 1) e
  classical
  let f : Fin m → ℝ → ℂ := fun k t => if t ∈ Icc (0 : ℝ) 1 then β k (1 - t) else (k.val : ℂ)
  have hfβ : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, f k t = β k (1 - t) := fun k t ht => if_pos ht
  have hfv : ∀ k t, t < δ ∨ 1 - δ < t → f k t = (k.val : ℂ) := fun k t ht => by
    by_cases ht' : t ∈ Icc (0 : ℝ) 1
    · rw [hfβ k t ht', hβ k t ht' ht]
    · exact if_neg ht'
  have hf : IsLevelCurves δ f := by
    refine ⟨fun k => contDiff_iff_contDiffAt.2 fun t => ?_, fun t ht => ?_, hfv⟩
    · by_cases ht : t < δ ∨ 1 - δ < t
      · refine (contDiffAt_const (c := (k.val : ℂ))).congr_of_eventuallyEq ?_
        have hU : IsOpen {t : ℝ | t < δ ∨ 1 - δ < t} := (isOpen_lt continuous_id
          continuous_const).union (isOpen_lt continuous_const continuous_id)
        filter_upwards [hU.mem_nhds ht] with t' ht' using hfv k t' ht'
      · push Not at ht
        have hc : ContDiff ℝ ∞ fun t => β k (1 - t) :=
          (h1.contDiff k).comp (contDiff_const.sub contDiff_id)
        refine hc.contDiffAt.congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds (hδ.trans_le ht.1) (show t < 1 by linarith)] with t' ht' using
          hfβ k t' (Ioo_subset_Icc_self ht')
    · simp only [hfβ _ t ht]
      exact (h1.mem (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).1
  have hγ : γ.IsIsotopic (levelTangle hδ hf) :=
    Canon.SlabTangle.isIsotopic_of_image_eq fun k => by
      rw [harc]
      exact image_congr fun t ht => by simp only [levelTangle, hfβ k t ht, g]
  have hH : (wordLoop w).Homotopic (pureLoop (hf.isPureCurves hδ)) := by
    have e0 : wordLoop w = strandLoop h0 :=
      (strandLoop_eq (isStrands_word w) h0 hgeo : strandLoop (isStrands_word w) = _)
    have e1 : pureLoop (hf.isPureCurves hδ) = strandLoop h1 := by
      refine Path.ext (funext fun t => congrArg UnorderedConfigurationSpace.mk (Subtype.ext
        (funext fun k => congrArg place ?_)))
      show f k (1 - t) = β k t
      rw [hfβ k _ ⟨by linarith [t.2.2], by linarith [t.2.1]⟩, sub_sub_cancel]
    rw [e0, e1]
    exact hΓ.homotopic h0 h1
  obtain ⟨hw, hi⟩ := isIsotopic_of_homotopic_wordLoop (hf.isPureCurves hδ) hH
  exact ⟨w, hw, rfl, .trans _ _ _ hγ (.trans _ _ _ (isIsotopic_levelTangle hδ hf) hi)⟩

/-- A tangle whose arcs have the height as parameter is the tangle of a word. -/
theorem exists_isIsotopic_of_height_eq {γ : SlabTangle m 0} (h : ∀ k t, γ.toFun k t 2 = t) :
    ∃ (w : BraidWord m) (hw : toPerm (ofWord w) = 1), γ.IsIsotopic (braidTangle w hw) := by
  obtain ⟨δ, hδ, hv⟩ := γ.vertical
  let f : Fin m → ℝ → ℂ := fun k t =>
    ((γ.toFun k t 0 - 1 : ℝ) : ℂ) + (γ.toFun k t 1 : ℂ) * Complex.I
  have hf : IsLevelCurves δ f := by
    refine ⟨fun k => ?_, fun t ht k l e => ?_, fun k t ht => ?_⟩
    · have hc := contDiff_euclidean.1 (γ.smooth k)
      exact (Complex.ofRealCLM.contDiff.comp ((hc 0).sub contDiff_const)).add
        ((Complex.ofRealCLM.contDiff.comp (hc 1)).mul contDiff_const)
    · refine (γ.injective k l t ht t ht (PiLp.ext fun j => ?_)).1
      have e' : f k t = f l t := e
      have hr := congrArg Complex.re e'
      have hi := congrArg Complex.im e'
      simp [f] at hr hi
      fin_cases j
      · exact hr
      · exact hi
      · exact (h k t).trans (h l t).symm
    · simp [f, hv k t ht]
  have hγ : levelTangle hδ hf = γ := SlabTangle.eq_of_eqOn fun k t _ => PiLp.ext fun j => by
    fin_cases j <;> simp [levelTangle, f, h]
  obtain ⟨w, hw, hi⟩ := exists_isIsotopic_braidTangle (hf.isPureCurves hδ)
  exact ⟨w, hw, hγ ▸ .trans _ _ _ (isIsotopic_levelTangle hδ hf) hi⟩

/-- **The class of a pure braid** in the sense of the proofs is the class of every tangle whose
image is a geometric braid that represents it. -/
theorem braidHom_eq_cls (N : ℕ) {g : Canon.BraidGroup.pureBraidGroup m} {γ : SlabTangle m 0}
    (h : Braid.IsGeometricBraidOf ((Bridge.Braid.groupEquiv m).symm g)
      ((· - EuclideanSpace.single 0 1) '' γ.image)) :
    braidHom N g = cls N γ := by
  obtain ⟨w, hw, hb, hi⟩ := isIsotopic_of_isGeometricBraidOf h
  obtain rfl : ⟨ofWord w, hw⟩ = g := Subtype.ext ((Braid.groupEquiv_mk w).symm.trans
    ((congrArg _ hb).trans (MulEquiv.apply_symm_apply _ _)))
  rw [braidHom_ofWord]
  exact (Canon.SlabTangle.IsIsotopic.cls_congr hi).symm

/-- **The classes of pure braids** in the sense of the proofs are the classes of the tangles that
are, up to isotopy, pure braids in the official sense. -/
theorem range_braidHom (N : ℕ) : range (braidHom (m := m) N) =
    cls N '' {γ | StringLinkClass.mk (SlabTangle.equiv γ) ∈ StringLinkClass.pureBraids} := by
  ext q
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨w, hw, hg⟩ := Canon.SlabTangle.exists_word g
    obtain rfl : ⟨ofWord w, hg⟩ = g := Subtype.ext hw
    refine ⟨braidTangle w hg, ⟨_, fun k t => ?_, rfl⟩, (braidHom_ofWord N w hg).symm⟩
    show 0 < deriv (fun t : ℝ => t) t
    rw [deriv_id'']
    exact one_pos
  · rintro ⟨γ, ⟨β, hβ, e⟩, rfl⟩
    obtain ⟨β', hi, hh⟩ := hβ.exists_isotopic_height_eq
    obtain ⟨w, hw, hi'⟩ := exists_isIsotopic_of_height_eq (γ := SlabTangle.equiv.symm β') hh
    have hγ : γ.IsIsotopic (SlabTangle.equiv.symm β') :=
      .rel _ _ (SlabTangle.joined_iff_isotopic.2 (by
        rw [Equiv.apply_symm_apply]
        exact (StringLinkClass.mk_eq_mk_iff.1 e.symm).trans hi))
    exact ⟨⟨ofWord w, hw⟩, (braidHom_ofWord N w hw).trans
      (Canon.SlabTangle.IsIsotopic.cls_congr (.trans _ _ _ hγ hi')).symm⟩

end Published2.Links.StringLink
