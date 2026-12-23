import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CurveIsotopy.Proofs.Component
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CurveIsotopy.Proofs.Stack

/-!
# Homotopic families of curves

Two families of disjoint simple closed curves of a surface without boundary that are homotopic curve
by curve, none of them null-homotopic, are carried onto each other by one isotopy.  Some of the
curves may be parallel.  The first curves are made equal, the others lie off a band about them, and
those homotopic to the core of the band are put into it as parallels.

## Main results

* `FurtherProofs.DInvariant.CurveIsotopy.exists_isotopy_iUnion`
-/

noncomputable section

open Set Function Surface Canon TopologicalSpace

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.CurveIsotopy

open FurtherProofs.DInvariant

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]

/-- Curves that are isotopic inside an open piece of a surface are homotopic there. -/
theorem isHomotopicTo_lift {G : Type} [TopologicalSpace G] [T2Space G]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) G] [IsManifold (𝓡 2) ∞ G] {f : G → F}
    (hf : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ f) (hi : Injective f) {h : F → F}
    (hh : IsIsotopicToIdIn (𝓡 2) (range f) h) {a' b' : SimpleClosedCurve (𝓡 2) G}
    {a b : SimpleClosedCurve (𝓡 2) F} (ha : ∀ t, f (a' t) = a t) (hb : ∀ t, f (b' t) = b t)
    (hab : h '' a.range = b.range) : IsHomotopicTo a' b' := by
  obtain ⟨Φ, hΦ, -, h0, rfl, K, -, hK, hfix⟩ := hh
  have hmem : ∀ u, ∀ x ∈ range f, Φ u x ∈ range f := fun u x hx => by
    by_contra hn
    have hux : Φ u x = x := (Φ u).injective (hfix u _ fun h => hn (hK h))
    exact hn (hux.symm ▸ hx)
  have hat : ∀ t, a t ∈ range f := fun t => ⟨_, ha t⟩
  obtain ⟨c', hc'⟩ := exists_lift_curve hf hi (a.mapDiffeomorph (Φ 1)) (by
    rintro _ ⟨t, rfl⟩
    exact hmem 1 _ (hat t))
  refine IsHomotopicTo.trans (b := c') ⟨1, .inl rfl,
    loopHomotopic_lift hf hi (η := fun q : ℝ × ℝ => Φ q.1 (a q.2)) (hΦ.continuous.comp
      (continuous_fst.prodMk (a.contMDiff_toFun.continuous.comp continuous_snd)))
      (fun t => (h0 _).trans (ha t).symm) (fun t => by
        rw [one_mul, hc']
        rfl) (fun u t => congrArg (Φ u) (a.periodic t)) fun q => hmem _ _ (hat _)⟩
    (isHomotopicTo_of_range_eq (hi.image_injective ?_))
  have hr : ∀ {d' : SimpleClosedCurve (𝓡 2) G} {d : SimpleClosedCurve (𝓡 2) F},
      (∀ t, f (d' t) = d t) → f '' d'.range = d.range := fun h => by
    rw [SimpleClosedCurve.range, ← range_comp]
    exact congrArg range (funext h)
  rw [hr hc', hr hb, SimpleClosedCurve.range_mapDiffeomorph, hab]

variable [T2Space F] [SecondCountableTopology F] [IsManifold (𝓡 2) ∞ F]

/-- Off a band a curve is isotopic to a homotopic one if this is not homotopic to the core, and to
a parallel of the core at a height of given size if it is. -/
theorem exists_target (o : ManifoldOrientation (𝓡 2) F) {e : ℝ × ℝ → F}
    (he : IsAnnularBand (𝓡 2) e) (hn₀ : ∀ z, ¬ LoopHomotopic (he.parallel 0).toFun fun _ => z)
    {m : ℝ} (hm : 0 < m) {a b : SimpleClosedCurve (𝓡 2) F} (hae : Disjoint a.range (range e))
    (hbe : Disjoint b.range (range e)) (hab : IsHomotopicTo a b)
    (hn : ∀ z, ¬ LoopHomotopic a.toFun fun _ => z) :
    ∃ r : ℝ, |r| = m ∧ ∃ h, IsIsotopicToIdIn (𝓡 2) (core e)ᶜ h ∧
      (IsHomotopicTo b (he.parallel 0) → h '' a.range = (he.parallel r).range) ∧
      (¬ IsHomotopicTo b (he.parallel 0) → h '' a.range = b.range) := by
  have hce : core e ⊆ range e := fun x ⟨t, ht⟩ => ⟨_, ht⟩
  by_cases hb : IsHomotopicTo b (he.parallel 0)
  · obtain ⟨s, hs, h, hh, him⟩ := exists_isotopy_to_parallel o he hae (hab.trans hb) hn
    -- to the height of the given size on the same side
    obtain ⟨W, r, hW, hWc, hsW, hrW, h0, hr⟩ : ∃ (W : Set ℝ) (r : ℝ), IsOpen W ∧ Convex ℝ W ∧
        s ∈ W ∧ r ∈ W ∧ (0 : ℝ) ∉ W ∧ |r| = m := by
      rcases hs.lt_or_gt with h | h
      · exact ⟨Iio 0, -m, isOpen_Iio, convex_Iio 0, h, neg_lt_zero.2 hm, by simp,
          by rw [abs_neg, abs_of_pos hm]⟩
      · exact ⟨Ioi 0, m, isOpen_Ioi, convex_Ioi 0, h, hm, by simp, abs_of_pos hm⟩
    obtain ⟨k, hk, hmove⟩ := exists_isotopy_height o he hW hWc hsW hrW
    refine ⟨r, hr, k ∘ h, (hk.mono ?_).comp hh, fun _ => ?_, fun h => absurd hb h⟩
    · rintro _ ⟨q, hq, rfl⟩ ⟨t, ht⟩
      have hq0 : 0 = q.2 := (he.injective_mod _ _ ht).1
      exact h0 (hq0 ▸ hq.2)
    · rw [image_comp, him, SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
      exact congrArg range (funext hmove)
  · obtain ⟨h, hh, him⟩ := exists_isotopy_of_homotopic o (isClosed_core he).isOpen_compl
      (disjoint_left.1 (hae.mono_right hce)) (disjoint_left.1 (hbe.mono_right hce)) hab hn
      fun x hx => ⟨he.parallel 0, not_notMem.1 hx, disjoint_compl_right, hn₀,
        fun h => hb (hab.symm.trans h.symm)⟩
    exact ⟨m, abs_of_pos hm, h, hh, fun h => absurd h hb, fun _ => him⟩

/-- **Homotopic families of curves are isotopic.**  Two families of disjoint curves, homotopic up to
direction curve by curve and none of them null-homotopic, are carried onto each other by one isotopy
with compact support. -/
theorem exists_isotopy_iUnion (o : ManifoldOrientation (𝓡 2) F) {n : ℕ}
    {x y : Fin n → SimpleClosedCurve (𝓡 2) F}
    (hx : Pairwise fun i j => Disjoint (x i).range (x j).range)
    (hy : Pairwise fun i j => Disjoint (y i).range (y j).range)
    (hh : ∀ i, IsHomotopicTo (x i) (y i)) (hn : ∀ i z, ¬ LoopHomotopic (x i).toFun fun _ => z) :
    ∃ h, IsIsotopicToIdIn (𝓡 2) univ h ∧ h '' (⋃ i, (x i).range) = ⋃ i, (y i).range := by
  classical
  induction n generalizing F with
  | zero => exact ⟨id, .id, by simp⟩
  | succ n ih =>
    have hyn : ∀ i z, ¬ LoopHomotopic (y i).toFun fun _ => z := fun i =>
      (hh i).symm.not_null (hn i)
    -- the first curves are made equal
    obtain ⟨h₀, hh₀, him₀⟩ := exists_isotopy_of_homotopic o isOpen_univ (subset_univ _)
      (subset_univ _) (hh 0) (hn 0) fun x hx => absurd (mem_univ x) hx
    obtain ⟨φ, rfl⟩ := hh₀.exists_diffeomorph
    set x' : Fin n → SimpleClosedCurve (𝓡 2) F := fun i => (x i.succ).mapDiffeomorph φ
    have hx' : ∀ i, (x' i).range = φ '' (x i.succ).range := fun i =>
      SimpleClosedCurve.range_mapDiffeomorph _ _
    -- a band about the first curve
    obtain ⟨e, he, hey, heA⟩ := exists_annularBand_subset o (γ := y 0)
      (U := (⋃ i, (x' i).range ∪ (y i.succ).range)ᶜ)
      (isClosed_iUnion_of_finite fun i => (x' i).isCompact_range.isClosed.union
        (y i.succ).isCompact_range.isClosed).isOpen_compl (by
        refine disjoint_left.1 (disjoint_iUnion_right.2 fun i => disjoint_union_right.2 ⟨?_,
          hy (Fin.succ_ne_zero i).symm⟩)
        rw [hx', ← him₀]
        exact (disjoint_image_iff φ.injective).2 (hx (Fin.succ_ne_zero i).symm))
    have hxe : ∀ i, Disjoint (x' i).range (range e) := fun i => disjoint_right.2 fun z hz h =>
      heA hz (mem_iUnion.2 ⟨i, .inl h⟩)
    have hye : ∀ i, Disjoint (y (Fin.succ i)).range (range e) := fun i =>
      disjoint_right.2 fun z hz h => heA hz (mem_iUnion.2 ⟨i, .inr h⟩)
    have hn₀ : ∀ z, ¬ LoopHomotopic (he.parallel 0).toFun fun _ => z := by rw [hey]; exact hyn 0
    have hcore : core e = (y 0).range := by rw [← hey]; rfl
    have hpe : ∀ r, (he.parallel r).range ⊆ range e := fun r x ⟨t, ht⟩ => ⟨(t, r), ht⟩
    have hce : core e ⊆ range e := hpe 0
    -- curves off the band: those parallel to the core go into the band
    let J : Fin n → Prop := fun i => IsHomotopicTo (y i.succ) (he.parallel 0)
    have key : ∀ w : Fin n → SimpleClosedCurve (𝓡 2) F,
        (Pairwise fun i j => Disjoint (w i).range (w j).range) →
        (∀ i, Disjoint (w i).range (range e)) → (∀ i, IsHomotopicTo (w i) (y i.succ)) →
        ∃ R : Finset ℝ, 0 ∉ R ∧ R.card = (Finset.univ.filter J).card ∧
          ∃ h, IsIsotopicToIdIn (𝓡 2) (core e)ᶜ h ∧ h '' (⋃ i, (w i).range) =
            e '' (univ ×ˢ (R : Set ℝ)) ∪ ⋃ i, ⋃ (_ : ¬ J i), (y i.succ).range := by
      intro w hw hwe hwy
      have hwn : ∀ i z, ¬ LoopHomotopic (w i).toFun fun _ => z := fun i =>
        (hwy i).not_null (hyn _)
      choose ρ hρ h hhV hJ hnJ using fun i : Fin n => exists_target o he hn₀
        (m := (i : ℕ) + 1) (by positivity) (hwe i) (hye i) (hwy i) (hwn i)
      let z : Fin n → SimpleClosedCurve (𝓡 2) F := fun i =>
        if J i then he.parallel (ρ i) else y i.succ
      have hzJ : ∀ i, J i → z i = he.parallel (ρ i) := fun i hi => if_pos hi
      have hzJ' : ∀ i, ¬ J i → z i = y i.succ := fun i hi => if_neg hi
      have hz : ∀ i, h i '' (w i).range = (z i).range := fun i => by
        by_cases hi : J i
        · rw [hzJ i hi, hJ i hi]
        · rw [hzJ' i hi, hnJ i hi]
      have hρ0 : ∀ i, ρ i ≠ 0 := fun i hi => by
        have := hρ i
        rw [hi, abs_zero] at this
        exact absurd this (by positivity)
      have hρi : Injective ρ := fun i j hij => Fin.ext (by
        have := (hρ i).symm.trans ((congrArg abs hij).trans (hρ j))
        exact_mod_cast add_right_cancel this)
      have hzd : Pairwise fun i j => Disjoint (z i).range (z j).range := fun i j hij => by
        show Disjoint (z i).range (z j).range
        by_cases hi : J i <;> by_cases hj : J j
        · rw [hzJ i hi, hzJ j hj]
          refine disjoint_left.2 ?_
          rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
          exact hij (hρi (he.injective_mod _ _ ht).1.symm)
        · rw [hzJ i hi, hzJ' j hj]
          exact (hye j).symm.mono_left (hpe _)
        · rw [hzJ' i hi, hzJ j hj]
          exact (hye i).mono_right (hpe _)
        · rw [hzJ' i hi, hzJ' j hj]
          exact hy fun h => hij (Fin.succ_injective _ h)
      -- the surface less the core
      let V : Opens F := ⟨(core e)ᶜ, (isClosed_core he).isOpen_compl⟩
      have hval : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (Subtype.val : V → F) := V.isLocalDiffeomorph_val
      have hr : range (Subtype.val : V → F) = (core e)ᶜ := Subtype.range_coe
      have hwV : ∀ i, (w i).range ⊆ (core e)ᶜ := fun i => disjoint_left.1 ((hwe i).mono_right hce)
      choose w' hw' using fun i => exists_lift_curve hval Subtype.val_injective (w i)
        (hr ▸ hwV i)
      choose z' hz' using fun i => exists_lift_curve hval Subtype.val_injective (z i) (by
        rw [hr, ← hz i]
        rintro _ ⟨x, hx, rfl⟩
        exact (hhV i).mapsTo (hwV i hx))
      have him : ∀ {c' : SimpleClosedCurve (𝓡 2) V} {c : SimpleClosedCurve (𝓡 2) F},
          (∀ t, (c' t : F) = c t) → Subtype.val '' c'.range = c.range := fun h => by
        rw [SimpleClosedCurve.range, ← range_comp]
        exact congrArg range (funext h)
      have hdis : ∀ {c : Fin n → SimpleClosedCurve (𝓡 2) F}
          {c' : Fin n → SimpleClosedCurve (𝓡 2) V}, (∀ i t, (c' i t : F) = c i t) →
          (Pairwise fun i j => Disjoint (c i).range (c j).range) →
          Pairwise fun i j => Disjoint (c' i).range (c' j).range := fun hc h i j hij =>
        (disjoint_image_iff Subtype.val_injective).1 (by
          rw [him (hc i), him (hc j)]
          exact h hij)
      obtain ⟨k, hk, hkm⟩ := ih (o.restrict V) (hdis hw' hw) (hdis hz' hzd)
        (fun i => isHomotopicTo_lift hval Subtype.val_injective (hr ▸ hhV i) (hw' i) (hz' i) (hz i))
        fun i => not_null_lift continuous_subtype_val (hw' i) (hwn i)
      obtain ⟨l, hl, hlk⟩ := exists_isotopy_of_injective hval Subtype.val_injective hk
      refine ⟨(Finset.univ.filter J).image ρ, ?_, Finset.card_image_of_injective _ hρi, l,
        hl.mono (by rw [image_univ, hr]), ?_⟩
      · rw [Finset.mem_image]
        rintro ⟨i, -, hi⟩
        exact hρ0 i hi
      · have h1 : l '' (⋃ i, (w i).range) = ⋃ i, (z i).range := by
          rw [← iUnion_congr fun i => him (hw' i), ← iUnion_congr fun i => him (hz' i),
            ← image_iUnion, ← image_iUnion, ← hkm, ← image_comp, ← image_comp]
          exact image_congr fun x _ => hlk x
        rw [h1]
        ext p
        simp only [mem_iUnion, mem_union, mem_image, Finset.coe_image, Finset.coe_filter,
          Finset.mem_univ, true_and, exists_prop]
        constructor
        · rintro ⟨i, hi⟩
          by_cases hJi : J i
          · rw [hzJ i hJi] at hi
            obtain ⟨t, rfl⟩ := hi
            exact .inl ⟨(t, ρ i), ⟨trivial, i, hJi, rfl⟩, rfl⟩
          · exact .inr ⟨i, hJi, hzJ' i hJi ▸ hi⟩
        · rintro (⟨⟨t, _⟩, ⟨-, i, hJi, rfl⟩, rfl⟩ | ⟨i, hJi, hi⟩)
          · exact ⟨i, (hzJ i hJi).symm ▸ ⟨t, rfl⟩⟩
          · exact ⟨i, (hzJ' i hJi).symm ▸ hi⟩
    obtain ⟨R, hR, hRJ, h₁, hh₁, him₁⟩ := key x' (fun i j hij => by
      show Disjoint (x' i).range (x' j).range
      rw [hx', hx']
      exact (disjoint_image_iff φ.injective).2 (hx fun h => hij (Fin.succ_injective _ h))) hxe
      fun i => (isHomotopicTo_of_isotopy hh₀ (hx' i).symm).symm.trans (hh _)
    obtain ⟨R', hR', hRJ', h₂, hh₂, him₂⟩ := key (fun i => y i.succ)
      (fun i j hij => hy fun h => hij (Fin.succ_injective _ h)) hye
      fun i => isHomotopicTo_of_range_eq rfl
    -- the parallels in the band
    obtain ⟨k, hk, hkm⟩ := exists_isotopy_stack o he (R := insert 0 R) (R' := insert 0 R') (by
      rw [Finset.card_insert_of_notMem hR, Finset.card_insert_of_notMem hR', hRJ, hRJ'])
    obtain ⟨g, hg, hgl, -⟩ := hh₂.exists_inverse
    have hfix : ∀ {l}, IsIsotopicToIdIn (𝓡 2) (core e)ᶜ l → l '' core e = core e := fun hl => by
      rw [image_congr fun x hx => hl.apply_of_notMem fun h => h hx, image_id']
    have hstack : ∀ S : Finset ℝ, e '' (univ ×ˢ ((insert 0 S : Finset ℝ) : Set ℝ)) =
        core e ∪ e '' (univ ×ˢ (S : Set ℝ)) := fun S => by
      rw [Finset.coe_insert, insert_eq, prod_union, image_union]
      congr 1
      ext p
      exact ⟨fun ⟨⟨t, _⟩, ⟨_, h⟩, hp⟩ => ⟨t, h ▸ hp⟩, fun ⟨t, ht⟩ => ⟨(t, 0), ⟨trivial, rfl⟩, ht⟩⟩
    refine ⟨g ∘ k ∘ h₁ ∘ φ, (hg.mono (subset_univ _)).comp ((hk.mono (subset_univ _)).comp
      ((hh₁.mono (subset_univ _)).comp hh₀)), ?_⟩
    have hY : k '' (⋃ i, ⋃ (_ : ¬ J i), (y (Fin.succ i)).range) =
        ⋃ i, ⋃ (_ : ¬ J i), (y i.succ).range := by
      refine (image_congr fun x hx => hk.apply_of_notMem fun h => ?_).trans (image_id' _)
      obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 hx
      exact disjoint_left.1 (hye i) hi h
    have h₁' : φ '' (⋃ i, (x i).range) = core e ∪ ⋃ i, (x' i).range := by
      rw [iUnion_fin_add_one_eq_iUnion_succ, image_union, him₀, ← hcore, image_iUnion]
      exact congrArg _ (iUnion_congr fun i => (hx' i).symm)
    have h₂' : (⋃ i, (y i).range) = core e ∪ ⋃ i, (y (Fin.succ i)).range := by
      rw [iUnion_fin_add_one_eq_iUnion_succ, ← hcore]
      rfl
    rw [image_comp, image_comp, image_comp, h₁', image_union, hfix hh₁, him₁, ← union_assoc,
      ← hstack, image_union, hkm, hY, hstack, union_assoc, ← him₂, h₂']
    conv_lhs => rw [← hfix hh₂, ← image_union, hgl.image_image]

end FurtherProofs.DInvariant.CurveIsotopy
