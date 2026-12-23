/-
Orientations of trajectories which do not depend on the allowed monopoles.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.DifferentialSigns

/-!
# Orientations for all sets of allowed monopoles

The data of monopole Floer theory may be regular for several sets of allowed pairs.  The union of
these sets has regular trajectories, too.  So all these data have common official signs.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.allow D A hA`: the datum `D` with the allowed pairs `A`.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.officialLine`: the common signs.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.isOfficialLine`: they are official signs.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.officialSigns_allow`: **the signs of the
  differential** do not depend on the allowed pairs.
-/

open Set Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {A : Set (MonopoleFloer.Field D.Slice)}
  {hA : ∀ g x, g ∈ gaugeGroup D.Slice → x ∈ A → gaugeField D.isLocalFrameOn D.field g x ∈ A}

/-- The datum `D` with the allowed pairs `A`. -/
abbrev allow (D : SliceDatum) (A : Set (MonopoleFloer.Field D.Slice))
    (hA : ∀ g x, g ∈ gaugeGroup D.Slice → x ∈ A → gaugeField D.isLocalFrameOn D.field g x ∈ A) :
    SliceDatum :=
  { D with
    allowed := A
    gaugeField_mem := hA }

/-- The datum `D` with all pairs which are allowed in some regular datum. -/
private abbrev largest (D : SliceDatum) : SliceDatum :=
  D.allow {x | ∃ A hA, (D.allow A hA).IsRegular ∧ x ∈ A}
    fun g x hg ⟨A, hA, h, hx⟩ => ⟨A, hA, h, hA g x hg hx⟩

private theorem IsRegular.allowed_subset (hD : D.IsRegular) : D.allowed ⊆ D.largest.allowed :=
  fun _ hx => ⟨D.allowed, D.gaugeField_mem, hD, hx⟩

private theorem IsRegular.hasRegularLines_largest (hD : D.IsRegular) :
    D.largest.HasRegularLines where
  isMorse := hD.isMorse
  isRegular a b γ hγ := by
    obtain ⟨x, y, z, ha, hb, hz, -⟩ := isTrajectory_iff.1 hγ
    obtain ⟨A, hA, h, hx⟩ := ha.isGenerator.mem_allowed
    exact h.isRegular ⟨a.1, x, hx, ha⟩ ⟨b.1, y, h.mem_allowed hx hz, hb⟩ γ hγ

namespace Label

/-- The limits for `D` are limits for the datum with more allowed pairs. -/
def allow (h : D.allowed ⊆ A) : D.Label → (D.allow A hA).Label
  | .inl x => .inl ⟨x.1, x.2.toIsMonopole, h x.2.mem_allowed⟩
  | .inr β => .inr β

theorem term_allow (h : D.allowed ⊆ A) (s : D.Label) : (s.allow (hA := hA) h).term = s.term :=
  match s with
  | .inl _ => rfl
  | .inr _ => rfl

private theorem smul_allow (h : D.allowed ⊆ A) (g : D.turns) (s : D.Label) :
    (g • s).allow (hA := hA) h = (show (D.allow A hA).turns from g) • s.allow h :=
  match s with
  | .inl _ => rfl
  | .inr _ => rfl

end Label

section Subset

variable (h : D.allowed ⊆ A) {d : D.OrientationData} {σ : (D.allow A hA).LineSigns}
  (hσ : (D.allow A hA).IsOfficialLine d σ)

include hσ

private theorem isKept_allow (g : D.turns) (s t : D.Label) :
    IsMultiple 1 (D.lines (-1) (by norm_num) s.term t.term) (σ (s.allow h) (t.allow h))
      ((σ ((g • s).allow h) ((g • t).allow h)).carried (D.jetTurns g).symm (D.lpTurns g).symm) := by
  have h1 := hσ.isNormalLine.isKept g (s.allow h) (t.allow h)
  simp only [Label.term_allow] at h1
  rw [Label.smul_allow, Label.smul_allow]
  exact h1

private theorem isNormalLine_allow :
    IsNormalLine atTop (fun a : Ioi (0 : ℝ) => D.cuts (-1) (by norm_num) a)
      (fun s t : D.Label => D.lines (-1) (by norm_num) s.term t.term) D.jetTurns D.lpTurns
      (range .inr) (fun _ _ => complexSigns D.jetsI D.lpI)
      fun s t => σ (s.allow h) (t.allow h) where
  orients s t := by
    have h1 := hσ.isNormalLine.orients (s.allow h) (t.allow h)
    simp only [Label.term_allow] at h1
    exact h1
  multiplies r s t := by
    have h1 := hσ.isNormalLine.multiplies (r.allow h) (s.allow h) (t.allow h)
    simp only [Label.term_allow] at h1
    exact h1
  isKept g s t := isKept_allow h hσ g s t
  eq_given := by
    rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
    exact hσ.isNormalLine.eq_given (mem_range_self s) (mem_range_self t)

/-- Official signs are official signs for fewer allowed pairs. -/
private theorem IsOfficialLine.of_subset :
    D.IsOfficialLine d fun s t => σ (s.allow h) (t.allow h) where
  isNormalLine := isNormalLine_allow h hσ
  isGluingSign_iff {x y _ _ _} hz hg hg' hx hy {_ _ _ _ _} hΛ hb s :=
    hσ.isGluingSign_iff (x := ⟨x.1, x.2.toIsMonopole, h x.2.mem_allowed⟩)
      (y := ⟨y.1, y.2.toIsMonopole, h y.2.mem_allowed⟩) hz hg hg' hx hy hΛ
        ⟨hb.1, hb.2, hb.3, hb.4, hb.5, hb.6⟩ s

end Subset

/-- Official signs of regular data which do not depend on the allowed pairs. -/
def IsRegular.officialLine (hD : D.IsRegular) (d : D.OrientationData) : D.LineSigns := fun s t =>
  (exists_isOfficialLine hD.hasRegularLines_largest d).choose (s.allow hD.allowed_subset)
    (t.allow hD.allowed_subset)

theorem IsRegular.isOfficialLine (hD : D.IsRegular) (d : D.OrientationData) :
    D.IsOfficialLine d (hD.officialLine d) :=
  (exists_isOfficialLine hD.hasRegularLines_largest d).choose_spec.of_subset hD.allowed_subset

/-- **The signs of the differential** which they give do not depend on the allowed pairs. -/
theorem IsRegular.officialSigns_allow (hD : D.IsRegular) (hA' : (D.allow A hA).IsRegular)
    (h : D.allowed ⊆ A) (d : D.OrientationData) (s t : D.Label) :
    (D.allow A hA).officialSigns d (hA'.officialLine d) (s.allow h) (t.allow h) =
      D.officialSigns d (hD.officialLine d) s t := by
  rcases s with s | s <;> rcases t with t | t <;> rfl

end FurtherProofs.MonopoleKnot.SliceDatum
