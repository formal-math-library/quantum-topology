/-
Entries at coloured resolutions of one pigment outside pass from one completion to another.
-/
import Canon.Lemmas.FloerLinks.Locality.InnerCopies
import Canon.Lemmas.FloerLinks.Locality.InsideVertices
import Canon.Lemmas.FloerLinks.Locality.RigidArcs

/-!
# Transfer of entries

An entry of a map of pieces that is not zero joins coloured resolutions that are alike outside, so
if one is oriented and of one pigment outside then so is the other.  The entry between their
copies in another completion differs by one factor, so it is not zero either.

## Main results

* `FloerLinks.Locality.exists_entry_ratio`: one factor between copies.
* `FloerLinks.Locality.exists_entry_transfer`, `exists_entry_transfer'`: **entries at the
  oriented resolution of one pigment pass on.**
-/

open GlFoam GlFoam.FoamBetween FoamCat FloerLinks.OneLine
open FloerLinks.RootValue FloerLinks.Monochrome FloerLinks.Sweep

noncomputable section

namespace FloerLinks.Locality

set_option maxSynthPendingDepth 3

variable {N : ℕ} {D D' E E' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m m' : ℕ} {d : ℤ}
  {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} {f : GradedChainMap N D D' d}
  {F : GradedChainMap N E E' d} {a : Fin N}

/-- Coloured resolutions of one pigment outside agree there. -/
theorem sameOuterColours_of_plain {x : Coloured N D} {y : Coloured N D'}
    (hx : IsPlainOutside U m a x) (hy : IsPlainOutside U m a y) :
    SameOuterColours U x.2.1 y.2.1 := fun e e' he ht hh => by
  rw [hx.2 e he, hy.2 e' (by rw [LeavesDisc, ht, hh]; exact he)]

/-- **One factor between copies:** the entry between two coloured resolutions plain outside is a
multiple of the entry between their copies in another completion. -/
theorem exists_entry_ratio (hA : AgreeOutside D D' U m) (hA' : AgreeOutside E E' U m')
    (hs : SameInside D E U m m') (hs' : SameInside D' E' U m m') (hf : IsLocalMapWith U m tf f)
    (hF : IsLocalMapWith U m' tf F) {x₀ : Coloured N D} {y₀ : Coloured N D'} {x : Coloured N E}
    {y : Coloured N E'} (hx₀ : IsPlainOutside U m a x₀) (hy₀ : IsPlainOutside U m a y₀)
    (hx : IsPlainOutside U m' a x) (hy : IsPlainOutside U m' a y)
    (hcx : IsInnerCopy U m m' x₀ x) (hcy : IsInnerCopy U m m' y₀ y) :
    ∃ κ, componentEntries F x y = κ * componentEntries f x₀ y₀ := by
  classical
  obtain ⟨hU, hUc, hne, hDu, hDu', hD, hD', -⟩ := id hA
  obtain ⟨-, -, -, hEu, hEu', hE, hE', -⟩ := id hA'
  have ho : SameOuter D D' m x₀.1 y₀.1 := fun c c' h hc =>
    (hx₀.1 c hc).trans (hy₀.1 c' (h ▸ hc)).symm
  have ho' : SameOuter E E' m' x.1 y.1 := fun c c' h hc =>
    (hx.1 c hc).trans (hy.1 c' (h ▸ hc)).symm
  obtain ⟨W, hW, hfW⟩ := exists_component_listMatrix hf (funext hcx.1) (funext hcy.1) ho
  obtain ⟨V, hV, hFV⟩ := exists_component_listMatrix hF rfl rfl ho'
  have col : ∀ {X : DrawnDiagram} (z : Coloured N X), (X.resolution z.1).IsColouring z.2.1 :=
    fun z => (Finset.mem_filter.1 z.2.2).2
  have C : IsContext U x₀.2.1 y₀.2.1 x.2.1 y.2.1 :=
    { strict := hU
      closed := hUc.isClosed
      arcs := isArcEnd_of_plain hU hne hDu hD hx₀.1
      arcsTop := isArcEnd_of_plain hU hne hDu' hD' hy₀.1
      arcs' := isArcEnd_of_plain hU hne hEu hE hx.1
      arcsTop' := isArcEnd_of_plain hU hne hEu' hE' hy.1
      inner := innerSegments_resolution_congr hU.convex hne hDu hEu hs hD hE _ _ hcx.1
      innerTop := innerSegments_resolution_congr hU.convex hne hDu' hEu' hs' hD' hE' _ _ hcy.1
      outer := outerSegments_resolution_congr hA _ _ ho
      outer' := outerSegments_resolution_congr hA' _ _ ho'
      fillable := D.isFillable_resolution _ _ (col x₀)
      fillableTop := D'.isFillable_resolution _ _ (col y₀)
      fillable' := E.isFillable_resolution _ _ (col x)
      fillableTop' := E'.isFillable_resolution _ _ (col y)
      colours := hcx.2
      coloursTop := hcy.2
      coloursOuter := sameOuterColours_of_plain hx₀ hy₀
      coloursOuter' := sameOuterColours_of_plain hx hy }
  obtain ⟨κ, hκ⟩ := C.exists_ratio_of_inside (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨fun p hp => mem_interior_of_isVertex hU.convex hDu hD hx₀.1 hp,
      fun p hp => mem_interior_of_isVertex hU.convex hDu' hD' hy₀.1 hp,
      fun p hp => mem_interior_of_isVertex hU.convex hEu hE hx.1 hp,
      fun p hp => mem_interior_of_isVertex hU.convex hEu' hE' hy.1 hp⟩)
  refine ⟨κ, ?_⟩
  rw [componentEntries, componentEntries, mapEntries_eq_listMatrix hfW,
    mapEntries_eq_listMatrix hFV]
  show listMatrix _ V x.2.1 y.2.1 = κ * listMatrix _ W x₀.2.1 y₀.2.1
  rw [listMatrix, listMatrix, Matrix.sum_apply, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, hκ _ _ _ (hW k) (hV k), smul_eq_mul, smul_eq_mul,
    mul_left_comm]

/-- An entry that is not zero joins coloured resolutions alike outside. -/
theorem sameOuter_of_entry_ne_zero (hA : AgreeOutside E E' U m') (hF : IsLocalMapWith U m' tf F)
    {x : Coloured N E} {y : Coloured N E'} (h : componentEntries F x y ≠ 0) :
    SameOuter E E' m' x.1 y.1 ∧ SameOuterColours U x.2.1 y.2.1 := by
  classical
  have ho : SameOuter E E' m' x.1 y.1 :=
    by_contra fun q => component_ne_zero h ((hF x.1 y.1).1 q)
  obtain ⟨W, hW, hFW⟩ := exists_component_listMatrix hF rfl rfl ho
  rw [componentEntries, mapEntries_eq_listMatrix hFW] at h
  exact ⟨ho, (colours_of_listMatrix_ne_zero hA.1 hA.2.1.isClosed hW h).2.2⟩

/-- If the target of an entry that is not zero is plain outside, so is the source. -/
theorem isPlainOutside_source (hA : AgreeOutside E E' U m') (hF : IsLocalMapWith U m' tf F)
    {x : Coloured N E} {y : Coloured N E'} (h : componentEntries F x y ≠ 0)
    (hy : IsPlainOutside U m' a y) : IsPlainOutside U m' a x := by
  obtain ⟨ho, hc⟩ := sameOuter_of_entry_ne_zero hA hF h
  refine ⟨fun c hcm => ?_, fun e he => ?_⟩
  · let c' : Fin E'.numCrossings := ⟨c, lt_of_lt_of_le hcm hA.2.2.2.2.2.2.1.1⟩
    exact (ho c c' rfl hcm).trans (hy.1 c' hcm)
  · obtain ⟨e', ht, hh⟩ := exists_sameSegment (outerSegments_resolution_congr hA _ _ ho) he
    rw [hc e e' he ht hh, hy.2 e' (by rw [LeavesDisc, ht, hh]; exact he)]

/-- If the source of an entry that is not zero is plain outside, so is the target. -/
theorem isPlainOutside_target (hA : AgreeOutside E E' U m') (hF : IsLocalMapWith U m' tf F)
    {x : Coloured N E} {y : Coloured N E'} (h : componentEntries F x y ≠ 0)
    (hx : IsPlainOutside U m' a x) : IsPlainOutside U m' a y := by
  obtain ⟨ho, hc⟩ := sameOuter_of_entry_ne_zero hA hF h
  refine ⟨fun c hcm => ?_, fun e he => ?_⟩
  · let c' : Fin E.numCrossings := ⟨c, lt_of_lt_of_le hcm hA.2.2.2.2.2.1.1⟩
    exact (ho c' c rfl hcm).symm.trans (hx.1 c' hcm)
  · obtain ⟨e', ht, hh⟩ :=
      exists_sameSegment (outerSegments_resolution_congr hA _ _ ho).symm he
    have he' : LeavesDisc U (E.resolution x.1) e' := by rw [LeavesDisc, ht, hh]; exact he
    rw [← hc e' e he' ht.symm hh.symm, hx.2 e' he']

/-- **Entries into the oriented resolution of one pigment pass on** to another completion, from
coloured resolutions that keep the pigments at the crossings to such ones, and the oriented one of
one pigment comes from that alone. -/
theorem exists_entry_transfer (hA : AgreeOutside D D' U m) (hA' : AgreeOutside E E' U m')
    (hs : SameInside D E U m m') (hs' : SameInside D' E' U m m') (hf : IsLocalMapWith U m tf f)
    (hF : IsLocalMapWith U m' tf F) {x : Coloured N E} (hx : ∀ c, slideWeight c x = 0)
    (h : componentEntries F x (orientedColoured hA'.2.2.2.2.1 a) ≠ 0) :
    ∃ x₀ : Coloured N D, (∀ c, slideWeight c x₀ = 0) ∧
      componentEntries f x₀ (orientedColoured hA.2.2.2.2.1 a) ≠ 0 ∧
      (x₀ = orientedColoured hA.2.2.2.1 a → x = orientedColoured hA'.2.2.2.1 a) := by
  obtain ⟨hU, -, hne, hDu, hDu', hD, -⟩ := id hA
  obtain ⟨-, -, -, hEu, hEu', hE, -⟩ := id hA'
  have hpx := isPlainOutside_source hA' hF h (isPlainOutside_orientedColoured hEu')
  obtain ⟨x₀, hp₀, hc₀⟩ := exists_innerCopy hU hne hDu hEu hD hE hs hpx
  refine ⟨x₀, slideWeight_innerCopy hU.convex hne hDu hEu hD hs hc₀ hp₀ hx, fun h₀ => ?_,
    fun e => ?_⟩
  · obtain ⟨κ, hκ⟩ := exists_entry_ratio hA hA' hs hs' hf hF hp₀
      (isPlainOutside_orientedColoured hDu') hpx (isPlainOutside_orientedColoured hEu') hc₀
      (isInnerCopy_orientedColoured hDu' hEu')
    rw [h₀, mul_zero] at hκ
    exact h hκ
  · subst e
    exact hc₀.symm.unique hU.convex hne hEu hDu hE hD (sameInside_symm hs)
      (isInnerCopy_orientedColoured hEu hDu) hpx (isPlainOutside_orientedColoured hEu)

/-- **Entries out of the oriented resolution of one pigment pass on** to another completion. -/
theorem exists_entry_transfer' (hA : AgreeOutside D D' U m) (hA' : AgreeOutside E E' U m')
    (hs : SameInside D E U m m') (hs' : SameInside D' E' U m m') (hf : IsLocalMapWith U m tf f)
    (hF : IsLocalMapWith U m' tf F) {y : Coloured N E'} (hy : ∀ c, slideWeight c y = 0)
    (h : componentEntries F (orientedColoured hA'.2.2.2.1 a) y ≠ 0) :
    ∃ y₀ : Coloured N D', (∀ c, slideWeight c y₀ = 0) ∧
      componentEntries f (orientedColoured hA.2.2.2.1 a) y₀ ≠ 0 ∧
      (y₀ = orientedColoured hA.2.2.2.2.1 a → y = orientedColoured hA'.2.2.2.2.1 a) := by
  obtain ⟨hU, -, hne, hDu, hDu', -, hD', -⟩ := id hA
  obtain ⟨-, -, -, hEu, hEu', -, hE', -⟩ := id hA'
  have hpy := isPlainOutside_target hA' hF h (isPlainOutside_orientedColoured hEu)
  obtain ⟨y₀, hp₀, hc₀⟩ := exists_innerCopy hU hne hDu' hEu' hD' hE' hs' hpy
  refine ⟨y₀, slideWeight_innerCopy hU.convex hne hDu' hEu' hD' hs' hc₀ hp₀ hy, fun h₀ => ?_,
    fun e => ?_⟩
  · obtain ⟨κ, hκ⟩ := exists_entry_ratio hA hA' hs hs' hf hF (isPlainOutside_orientedColoured hDu)
      hp₀ (isPlainOutside_orientedColoured hEu) hpy (isInnerCopy_orientedColoured hDu hEu) hc₀
    rw [h₀, mul_zero] at hκ
    exact h hκ
  · subst e
    exact hc₀.symm.unique hU.convex hne hEu' hDu' hE' hD' (sameInside_symm hs')
      (isInnerCopy_orientedColoured hEu' hDu') hpy (isPlainOutside_orientedColoured hEu')

end FloerLinks.Locality
