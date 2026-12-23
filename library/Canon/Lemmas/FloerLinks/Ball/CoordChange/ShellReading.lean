/-
Readings of a cobordism moved by a map of the shell.
-/
import Canon.Lemmas.FloerLinks.Ball.CoordChange.Agree
import Canon.Lemmas.FloerLinks.Ball.CoordChange.EndLevels
import Canon.Lemmas.FloerLinks.Ball.CoordChange.EndMaps
import Canon.Lemmas.FloerLinks.BallCoordinates.EndCharts
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Homotopy

/-!
# Readings through maps of the shell

A frame is one reading of a morphism of linked balls with the parametrisations of the two spheres.
A map of the shell and a sphere chart whose point has its segment off the surface give a second
reading: its charts are the moved ones, its cobordism is the pulled back one run along the rested
height.  It exists and is unique up to isotopy, and only values on the shell count.

## Main definitions and results

* `FloerLinks.Ball.ShellFrame X Y`: the frames.
* `FloerLinks.Ball.ShellFrame.SegmentOff`, `.HasEndCharts`, `.IsShellReading`.
* `FloerLinks.Ball.ShellFrame.exists_isShellReading`: existence.
* `FloerLinks.Ball.ShellFrame.IsShellReading.isotopicB`: uniqueness.
-/

open FoamCat Set Function Metric Filter Module Lasagna.GlTwo
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

/-- Euclidean four-space. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : E₄) 1

/-- A cobordism between links in charts of two linked balls, the charts made from parametrisations
of the two boundary spheres and one chart of `S³` less a point. -/
structure ShellFrame (X Y : BallLink) where
  /-- The point of the sphere left out. -/
  omitted : S₃
  /-- The chart of the sphere. -/
  chart : R3 → S₃
  /-- It is a chart. -/
  isSphereChart' : IsSphereChart omitted chart
  /-- The parametrisation of the first boundary. -/
  bottom : S₃ → X.space
  /-- It is smooth. -/
  contMDiff_bottom' : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ bottom
  /-- It is the positive boundary. -/
  isBoundary_bottom' : (Manifold.sphereOrientation 3).IsBoundary bottom X.orientation
  /-- The parametrisation of the second boundary. -/
  top : S₃ → Y.space
  /-- It is smooth. -/
  contMDiff_top' : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ top
  /-- It is the positive boundary. -/
  isBoundary_top' : (Manifold.sphereOrientation 3).IsBoundary top Y.orientation
  /-- The chart of the first ball. -/
  lower : LinkChart X
  /-- The chart of the second ball. -/
  upper : LinkChart Y
  /-- The point of the first chart. -/
  lower_point' : lower.point = bottom omitted
  /-- The map of the first chart. -/
  lower_toFun' : ∀ x, lower.toFun x = bottom (chart x)
  /-- The point of the second chart. -/
  upper_point' : upper.point = top omitted
  /-- The map of the second chart. -/
  upper_toFun' : ∀ x, upper.toFun x = top (chart x)
  /-- The cobordism. -/
  cobordism : Knot.LinkCobordism lower.link upper.link

namespace ShellFrame

variable {X Y : BallLink} (R : ShellFrame X Y)

/-- The cobordism laid in four-space. -/
def cone : Set E₄ :=
  surfaceCone (L := ⟨_, R.lower.link⟩) (M := ⟨_, R.upper.link⟩) R.cobordism R.omitted R.chart

/-- The map carries the segment of a direction off the surface. -/
def SegmentOff (D : E₄ → E₄) (q : S₃) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, D (shellAt q t) ∉ R.cone

/-- The charts are those of the frame moved by the map on the two spheres. -/
def HasEndCharts (D : E₄ → E₄) (q : S₃) (τ : R3 → S₃) (a : LinkChart X) (b : LinkChart Y) : Prop :=
  a.point = R.bottom (endMap D 0 q) ∧ (∀ x, a.toFun x = R.bottom (endMap D 0 (τ x))) ∧
    b.point = R.top (endMap D 1 q) ∧ ∀ x, b.toFun x = R.top (endMap D 1 (τ x))

/-- The cobordism of the frame pulled back by a family of maps of the shell. -/
def family {F : ℝ → E₄ → E₄} (hF : IsShellFamily F) {q : S₃} {τ : R3 → S₃}
    (hτ : IsSphereChart q τ) : LevelFamily (ℝ × ℝ) :=
  pulledFamily (L := ⟨_, R.lower.link⟩) (M := ⟨_, R.upper.link⟩) R.cobordism hF R.isSphereChart' hτ

/-- The cobordism `T` is that of the frame pulled back by `D` in the chart `τ`, between the moved
charts. -/
def IsShellReading (D : E₄ → E₄) (q : S₃) (τ : R3 → S₃) {a : LinkChart X} {b : LinkChart Y}
    (T : Knot.LinkCobordism a.link b.link) : Prop :=
  ∃ (hD : IsShellMap D) (hτ : IsSphereChart q τ), R.SegmentOff D q ∧ R.HasEndCharts D q τ a b ∧
    (R.family hD.isShellFamily hτ).IsPathCobordism (L := ⟨_, a.link⟩) (M := ⟨_, b.link⟩)
      (fun t => (0, restProfile t)) T

variable {R} {D D' : E₄ → E₄} {q : S₃} {τ : R3 → S₃}

/-- Only values on the shell decide whether a segment is off. -/
theorem SegmentOff.congr (h : R.SegmentOff D q) (he : EqOn D' D roundShell) :
    R.SegmentOff D' q := fun t ht => by
  rw [he (shellAt_mem_roundShell q ht)]
  exact h t ht

/-- The moved charts depend only on the map. -/
theorem HasEndCharts.eq {a a' : LinkChart X} {b b' : LinkChart Y}
    (h : R.HasEndCharts D q τ a b) (h' : R.HasEndCharts D q τ a' b') : a = a' ∧ b = b' :=
  ⟨linkChart_ext (h.1.trans h'.1.symm) (funext fun x => (h.2.1 x).trans (h'.2.1 x).symm),
    linkChart_ext (h.2.2.1.trans h'.2.2.1.symm)
      (funext fun x => (h.2.2.2 x).trans (h'.2.2.2 x).symm)⟩

/-- At the height of a sphere a point off the laid cobordism is not sent onto the link. -/
theorem notMem_link {Z : BallLink} {j : S₃ → Z.space} (hj : Injective j) {c : LinkChart Z}
    (hc : ∀ x, c.toFun x = j (R.chart x)) {t : ℝ} (ht : -1 < t)
    (hS : ∀ x ∈ c.link.carrier, (x, t) ∈ R.cobordism.carrier) {p : S₃}
    (hp : shellAt p t ∉ R.cone) : j p ∉ Z.link.carrier := fun h => by
  obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
  obtain rfl : R.chart (c.link i s) = p :=
    hj ((hc _).symm.trans ((c.isLinkInChart'.2 i s).trans hs))
  refine hp ⟨polarPoint_mem_polarDomain (p := (t, c.link i s)) R.isSphereChart' ht, ?_⟩
  show polarChart R.chart (polarPoint R.chart (t, c.link i s)) ∈
    (LevelFamily.ofCobordism (L := ⟨_, R.lower.link⟩) (M := ⟨_, R.upper.link⟩) R.cobordism).carrier
  rw [polarChart_polarPoint R.isSphereChart' (p := (t, c.link i s)) ht]
  exact hS _ (mem_iUnion.2 ⟨i, s, rfl⟩)

/-- The cobordism of the frame starts with the first link and ends with the second. -/
theorem isLevelLink_ends :
    (LevelFamily.ofCobordism (L := ⟨_, R.lower.link⟩) (M := ⟨_, R.upper.link⟩)
        R.cobordism).IsLevelLink 0 ⟨_, R.lower.link⟩ ∧
      (LevelFamily.ofCobordism (L := ⟨_, R.lower.link⟩) (M := ⟨_, R.upper.link⟩)
        R.cobordism).IsLevelLink 1 ⟨_, R.upper.link⟩ := by
  obtain ⟨γ, h0, h1, -, -, -, -, -, hγ, hS⟩ :=
    LevelFamily.exists_profile (L := ⟨_, R.lower.link⟩) (M := ⟨_, R.upper.link⟩) R.cobordism
  exact ⟨h0 ▸ hS.isLevelLink_zero hγ, h1 ▸ hS.isLevelLink_one hγ⟩

/-- The moved charts exist. -/
theorem exists_hasEndCharts (hD : IsShellMap D) (hτ : IsSphereChart q τ) (hq : R.SegmentOff D q) :
    ∃ a b, R.HasEndCharts D q τ a b := by
  have h0 : shellAt (endMap D 0 q) 0 ∉ R.cone := by
    rw [← hD.apply_shellAt (Or.inl rfl)]
    exact hq 0 ⟨le_rfl, zero_le_one⟩
  have h1 : shellAt (endMap D 1 q) 1 ∉ R.cone := by
    rw [← hD.apply_shellAt (Or.inr rfl)]
    exact hq 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨hl, hu⟩ := R.isLevelLink_ends
  obtain ⟨a, ha, ha'⟩ := exists_linkChart X _ _ (isChart_comp_sphereChart R.contMDiff_bottom'
    R.isBoundary_bottom' (hD.isSphereChart_endMap (Or.inl rfl) hτ)
    (notMem_link (t := 0) R.isBoundary_bottom'.2.1.injective R.lower_toFun' (by norm_num)
      (fun x hx => (Set.ext_iff.1 hl.1 x).1 hx) h0))
  obtain ⟨b, hb, hb'⟩ := exists_linkChart Y _ _ (isChart_comp_sphereChart R.contMDiff_top'
    R.isBoundary_top' (hD.isSphereChart_endMap (Or.inr rfl) hτ)
    (notMem_link (t := 1) R.isBoundary_top'.2.1.injective R.upper_toFun' (by norm_num)
      (fun x hx => (Set.ext_iff.1 hu.1 x).1 hx) h1))
  exact ⟨a, b, ha, fun x => congrFun ha' x, hb, fun x => congrFun hb' x⟩

/-- The rested height at one time of a family is a transversal path, as soon as the segment is
off. -/
theorem isTransversal_restProfile {F : ℝ → E₄ → E₄} (hF : IsShellFamily F)
    (hτ : IsSphereChart q τ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hq : R.SegmentOff (F u) q) :
    (R.family hF hτ).IsTransversal fun t => (u, restProfile t) := by
  refine isTransversal_pulledFamily contDiff_const contDiff_restProfile
    ⟨1 / 8, by norm_num, fun t ht => ⟨rfl, ?_⟩, fun t ht => ⟨rfl, ?_⟩⟩ (fun _ => hu)
    restProfile_mem_Icc (fun t => hq _ (restProfile_mem_Icc t)) fun t => ?_
  · rw [restProfile_of_le ht.le, restProfile_of_le (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  · rw [restProfile_of_ge (by linarith : 7 / 8 ≤ t),
      restProfile_of_ge (by norm_num : (7 / 8 : ℝ) ≤ 1)]
  · rcases le_or_gt t (1 / 8) with h | h
    · exact Or.inl (Or.inl (restProfile_of_le h))
    rcases le_or_gt (7 / 8) t with h' | h'
    · exact Or.inl (Or.inr (restProfile_of_ge h'))
    exact Or.inr ⟨deriv_const _ _, (deriv_restProfile_pos h h').ne'⟩

/-- At a time of a family the two heights of the spheres have the moved links. -/
theorem isLevelLink_family {F : ℝ → E₄ → E₄} (hF : IsShellFamily F) (hτ : IsSphereChart q τ)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {a : LinkChart X} {b : LinkChart Y}
    (h : R.HasEndCharts (F u) q τ a b) :
    (R.family hF hτ).IsLevelLink (u, 0) ⟨_, a.link⟩ ∧
      (R.family hF hτ).IsLevelLink (u, 1) ⟨_, b.link⟩ :=
  ⟨isLevelLink_pulledFamily hu (Or.inl rfl) R.lower_point' R.lower_toFun'
      (fun x => h.2.1 x) R.isLevelLink_ends.1,
    isLevelLink_pulledFamily hu (Or.inr rfl) R.upper_point' R.upper_toFun'
      (fun x => h.2.2.2 x) R.isLevelLink_ends.2⟩

/-- **Readings exist.** -/
theorem exists_isShellReading (hD : IsShellMap D) (hτ : IsSphereChart q τ)
    (hq : R.SegmentOff D q) :
    ∃ (a : LinkChart X) (b : LinkChart Y) (T : Knot.LinkCobordism a.link b.link),
      R.IsShellReading D q τ T := by
  obtain ⟨a, b, hab⟩ := exists_hasEndCharts hD hτ hq
  obtain ⟨h0, h1⟩ := isLevelLink_family hD.isShellFamily hτ (u := 0) ⟨le_rfl, zero_le_one⟩ hab
  obtain ⟨T, hT⟩ := LevelFamily.exists_pathCobordism
    (isTransversal_restProfile hD.isShellFamily hτ (u := 0) ⟨le_rfl, zero_le_one⟩ hq)
    (L := ⟨_, a.link⟩) (M := ⟨_, b.link⟩)
    (by simpa [restProfile_of_le (by norm_num : (0 : ℝ) ≤ 1 / 8)] using h0)
    (by simpa [restProfile_of_ge (by norm_num : (7 / 8 : ℝ) ≤ 1)] using h1)
  exact ⟨a, b, T, hD, hτ, hq, hab, hT⟩

/-- **Readings between the same charts are isotopic.** -/
theorem IsShellReading.isotopicB {a : LinkChart X} {b : LinkChart Y}
    {T T' : Knot.LinkCobordism a.link b.link} (h : R.IsShellReading D q τ T)
    (h' : R.IsShellReading D q τ T') : T.IsotopicB T' := by
  obtain ⟨hD, hτ, hq, -, hT⟩ := h
  obtain ⟨_, _, _, _, hT'⟩ := h'
  exact hT.isotopicB hT' (isTransversal_restProfile hD.isShellFamily hτ ⟨le_rfl, zero_le_one⟩ hq)

end ShellFrame

end FloerLinks.Ball

end
