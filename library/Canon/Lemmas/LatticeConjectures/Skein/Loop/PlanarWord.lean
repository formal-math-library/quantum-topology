import Canon.Lemmas.RibbonGraph.Eval.Drawing.PlanarTangle
import Canon.Lemmas.RibbonGraph.Surface.CubeBoundary
import Canon.Lemmas.Tangle.MorseWordStatics

/-!
# The word of a planar diagram with nondegenerate heights

A diagram without coupons in the plane of the centres, all whose critical points of the height
are nondegenerate and at different heights, reads as a word of cups and caps: the cups come from
minima and the caps from maxima.

## Main results

* `LatticeConjectures.Skein.exists_isMorseWord_of_nondegenerate`: the word.
* `LatticeConjectures.Skein.exists_isMorseWord_of_minima`,
  `LatticeConjectures.Skein.exists_isMorseWord_of_maxima`: words of cups alone and of caps alone.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB Autonomous.WordCat
open scoped ContDiff

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

/-- At a free end a ribbon is not horizontal. -/
theorem deriv_strand_level_height_ne_zero (h0 : D.graph.coupons = 0)
    {r : Fin D.graph.ribbons} (hr : D.graph.annular r = false) (e : Bool) :
    (deriv (D.strand r) (level e)).2.2 ≠ 0 := by
  obtain ⟨top, a, -, -, -, hv⟩ := D.free_end (r, e) (D.isFree_of_coupons_eq_zero h0 hr e)
  intro hz
  have hd := hv.deriv_eq ((D.strand_contDiff r).differentiable (by simp))
  rw [hz] at hd
  exact (D.framing_independent r (level e) (level_mem_Icc e)).ne_zero 0 hd

/-- A point at which a ribbon is horizontal lies in the open cube. -/
theorem strand_mem_openCube_of_horizontal (h0 : D.graph.coupons = 0)
    {r : Fin D.graph.ribbons} (hr : D.graph.annular r = false) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hd : (deriv (D.strand r) s).2.2 = 0) :
    D.strand r s ∈ openCube :=
  D.strand_mem_openCube r s hs fun e _ he =>
    deriv_strand_level_height_ne_zero h0 hr e (he ▸ hd)

/-- The velocity of a ribbon run against its direction, in height. -/
theorem deriv_course_height (r : Fin D.graph.ribbons) (t : ℝ) :
    (deriv (D.course r) t).2.2 = outward (!D.graph.dir r) *
      (deriv (D.strand r) (dirParam (!D.graph.dir r) t)).2.2 := by
  have hdiff : Differentiable ℝ (D.strand r) := (D.strand_contDiff r).differentiable (by simp)
  have h : HasDerivAt (fun t => (D.strand r (dirParam (!D.graph.dir r) t)).2.2)
      (outward (!D.graph.dir r) *
        (deriv (D.strand r) (dirParam (!D.graph.dir r) t)).2.2) t := by
    have h1 : HasDerivAt (fun t => D.strand r (dirParam (!D.graph.dir r) t))
        (outward (!D.graph.dir r) • deriv (D.strand r) (dirParam (!D.graph.dir r) t)) t := by
      rw [← deriv_comp_dirParam hdiff]
      exact ((hdiff.comp ((contDiff_dirParam _).differentiable (by simp))) t).hasDerivAt
    exact h1.snd.snd
  have h2 : HasDerivAt (fun t => (D.course r t).2.2) (deriv (D.course r) t).2.2 t :=
    (((D.contDiff_course r).differentiable (by simp)) t).hasDerivAt.snd.snd
  exact h2.unique h

/-- The height profile of a ribbon run against its direction has the second derivative of the
profile of the ribbon. -/
theorem iteratedDeriv_two_course_height (r : Fin D.graph.ribbons) (t : ℝ) :
    iteratedDeriv 2 (fun τ => (D.course r τ).2.2) t =
      iteratedDeriv 2 (fun s => (D.strand r s).2.2) (dirParam (!D.graph.dir r) t) := by
  change iteratedDeriv 2 (fun τ => (D.strand r (dirParam (!D.graph.dir r) τ)).2.2) t = _
  cases !D.graph.dir r
  · change iteratedDeriv 2 (fun τ => (fun s => (D.strand r s).2.2) (1 - τ)) t = _
    refine (congrFun (iteratedDeriv_comp_const_sub (n := 2)
      (f := fun s => (D.strand r s).2.2) (s := (1 : ℝ))) t).trans ?_
    simp [dirParam]
  · rfl

/-- A ribbon run against its direction is horizontal only where the ribbon is. -/
theorem strand_horizontal_of_course (r : Fin D.graph.ribbons) (t : ℝ)
    (h : (deriv (D.course r) t).2.2 = 0) :
    (deriv (D.strand r) (dirParam (!D.graph.dir r) t)).2.2 = 0 := by
  rw [deriv_course_height] at h
  exact (mul_eq_zero.1 h).resolve_left (outward_ne_zero _)

/-- A ribbon run against its direction is not horizontal at its ends. -/
theorem deriv_course_ends_height_ne_zero (h0 : D.graph.coupons = 0) {r : Fin D.graph.ribbons}
    (hr : D.graph.annular r = false) :
    (deriv (D.course r) 0).2.2 ≠ 0 ∧ (deriv (D.course r) 1).2.2 ≠ 0 := by
  rw [deriv_course_height, deriv_course_height, dirParam_zero, dirParam_one]
  exact ⟨mul_ne_zero (outward_ne_zero _) (deriv_strand_level_height_ne_zero h0 hr _),
    mul_ne_zero (outward_ne_zero _) (deriv_strand_level_height_ne_zero h0 hr _)⟩

variable (h0 : D.graph.coupons = 0) (hA : A.IsCentred) (hB : B.IsCentred)

/-- **The word of a planar diagram with nondegenerate heights.** If every critical point of the
height on the ribbons is nondegenerate and no two have the same height, the tangle of the
diagram reads as a word of cups at minima and caps at maxima. -/
theorem exists_isMorseWord_of_nondegenerate (hann : ∀ r, D.graph.annular r = false)
    (hplane : D.InCentrePlane)
    (hcrit : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 = 0 →
      iteratedDeriv 2 (fun s => (D.strand r s).2.2) s ≠ 0)
    (hheight : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      (deriv (D.strand r) s).2.2 = 0 → (deriv (D.strand r') s').2.2 = 0 →
      (D.strand r s).2.2 = (D.strand r' s').2.2 → r = r' ∧ s = s') :
    ∃ W, (D.tangle h0 hA hB).toTangleB.IsMorseWord W ∧ ∀ s ∈ W,
      (∃ b, s.gen = Gen.cup b ∧ ∃ r, ∃ u ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) u).2.2 = 0 ∧
        0 < iteratedDeriv 2 (fun s => (D.strand r s).2.2) u) ∨
      ∃ b, s.gen = Gen.cap b ∧ ∃ r, ∃ u ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) u).2.2 = 0 ∧
        iteratedDeriv 2 (fun s => (D.strand r s).2.2) u < 0 := by
  set T := (D.tangle h0 hA hB).toTangleB with hT
  have hcomp : ∀ κ, ∃ r, T.comp κ = D.course r := by
    rintro (i | j)
    · exact ⟨_, rfl⟩
    · exact (Diagram.InCentrePlane.isEmpty_circles hann).elim j
  have hsign : ∀ κ, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.comp κ) t).2.2 = 0 →
      ∃ r, ∃ u ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) u).2.2 = 0 ∧
        iteratedDeriv 2 (fun τ => (T.comp κ τ).2.2) t =
          iteratedDeriv 2 (fun s => (D.strand r s).2.2) u := fun κ t ht h => by
    obtain ⟨r, hr⟩ := hcomp κ
    rw [hr] at h ⊢
    exact ⟨r, _, dirParam_mem_Icc ht, strand_horizontal_of_course r t h,
      iteratedDeriv_two_course_height r t⟩
  have hmin : ∀ κ, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (T.comp κ) t).2.2 = 0 →
      iteratedDeriv 2 (fun τ => (T.comp κ τ).2.2) t ≠ 0 := fun κ t ht h => by
    obtain ⟨r, u, hu, hd, he⟩ := hsign κ t ht h
    exact he ▸ hcrit r u hu hd
  have hdepth : ∀ j ∈ T.jets, j.1.2.1 = 0 := fun j hj => hplane.jets_snd_fst h0 hA hB hann hj
  have halone : ∀ j ∈ T.jets, ∀ j' ∈ T.jets, TangleB.proj j'.1 = TangleB.proj j.1 → j'.1 = j.1 :=
    fun j hj j' hj' hp =>
      TangleB.eq_of_proj_eq_of_depth_eq hp ((hdepth j' hj').trans (hdepth j hj).symm)
  have hfin : ∀ z, {j | j ∈ T.jets ∧ j.1.2.2 = z}.Finite := fun z =>
    T.finite_jets_height_eq_of_nondegenerate fun κ t ht _ h => hmin κ t ht h
  have hsame : ∀ j ∈ T.jets, ∀ j' ∈ T.jets, j.2.2.2 = 0 → j'.2.2.2 = 0 →
      j.1.2.2 = j'.1.2.2 → j.1 = j'.1 := by
    intro j hj j' hj' h h' hz
    obtain ⟨κ, t, ht, rfl⟩ := T.mem_jets_iff_comp.1 hj
    obtain ⟨κ', t', ht', rfl⟩ := T.mem_jets_iff_comp.1 hj'
    obtain ⟨r, hr⟩ := hcomp κ
    obtain ⟨r', hr'⟩ := hcomp κ'
    rw [hr] at h hz ⊢
    rw [hr'] at h' hz ⊢
    obtain ⟨e, e'⟩ := hheight r r' _ (dirParam_mem_Icc ht) _ (dirParam_mem_Icc ht')
      (strand_horizontal_of_course r t h) (strand_horizontal_of_course r' t' h') hz
    subst e
    exact congrArg (fun u => toBox (D.strand r u)) e'
  have hlevels : ∀ z, (∃ l, T.IsLevelWord 0 T.width z l) ∨ ∃ s, T.IsLayerAt 0 T.width z s := by
    intro z
    by_cases hz : ∃ j₀ ∈ T.jets, j₀.1.2.2 = z ∧ j₀.2.2.2 = 0
    · obtain ⟨j₀, hj₀, hjz, hj0⟩ := hz
      refine T.exists_isLevelWord_or_isLayerAt (x := j₀.1.1) (hfin z) (fun j hj hjz' hne =>
        ⟨fun hj' => hne (congrArg Prod.fst (hsame j hj j₀ hj₀ hj' hj0 (hjz'.trans hjz.symm))),
          halone j hj⟩) fun j hj hq hor => ?_
      rcases hor with hjd | ⟨j', hj', hne, hp⟩
      · obtain ⟨κ, t, ht, rfl⟩ := T.mem_jets_iff_comp.1 hj
        rw [← hq]
        refine T.exists_isNode_of_critical ht (fun hp => ?_) hjd (hmin κ t ht hjd)
          fun j' hj' hp => halone _ hj j' hj' hp
        obtain ⟨r, hr⟩ := hcomp κ
        rw [hr] at hp
        rcases hplane.deriv_course_ne_zero' r ht with h | h
        · exact h (congrArg Prod.fst hp)
        · exact h (congrArg Prod.snd hp)
      · exact absurd (halone j hj j' hj' (hp.trans hq.symm)) hne
    · push Not at hz
      exact Or.inl (T.exists_isLevelWord_of_alone fun j hj hjz =>
        ⟨hz j hj hjz, halone j hj⟩)
  have hends : ∀ i, (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0 := fun i =>
    deriv_course_ends_height_ne_zero h0 (hann (D.graph.arcEquiv i).1)
  obtain ⟨l, hl⟩ := T.exists_isLevelWord_of_face hends (Or.inl rfl)
  obtain ⟨l', hl'⟩ := T.exists_isLevelWord_of_face hends (Or.inr rfl)
  obtain ⟨W, hW⟩ := TangleB.exists_isWordIn T.height_pos.le le_rfl le_rfl hl hl'
    fun z _ => hlevels z
  refine ⟨W, hW, fun s hs => ?_⟩
  obtain ⟨zs, ws, -, -, hitems, rfl, -⟩ := hW
  obtain ⟨wz, hwz, hswz⟩ := List.mem_flatten.1 hs
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hwz
  have hitem := List.Forall₂.get hitems (hitems.length_eq ▸ hk) hk
  obtain ⟨s', ⟨-, x, -, -, hnode, -, -⟩, e⟩ := TangleB.isItemAt_nil_iff.1 hitem
  rw [List.get_eq_getElem, List.get_eq_getElem] at *
  obtain rfl : s = s' := List.mem_singleton.1 (e ▸ hswz)
  obtain ⟨L, g, R⟩ := s
  rcases g with ⟨p, a, b⟩ | b | b
  · obtain ⟨j, hj, j', hj', -, -, hy, -⟩ := hnode
    exact absurd ((hdepth j hj).trans (hdepth j' hj').symm) hy
  all_goals
    obtain ⟨κ, t, ht, -, hd, h2, -⟩ := hnode
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rcases κ with i | j
      · exact ht
      · exact (Diagram.InCentrePlane.isEmpty_circles hann).elim j
    obtain ⟨r, u, hu, hd', he⟩ := hsign κ t ht' hd
  · rw [if_neg (by simp), he] at h2
    exact Or.inl ⟨b, rfl, r, u, hu, hd', h2⟩
  · rw [if_pos rfl, he] at h2
    exact Or.inr ⟨b, rfl, r, u, hu, hd', h2⟩

/-- **The word of a planar diagram with minima alone.** If every critical point of the height on
the ribbons is a nondegenerate minimum and no two have the same height, the tangle of the
diagram reads as a word of cups. -/
theorem exists_isMorseWord_of_minima (hann : ∀ r, D.graph.annular r = false)
    (hplane : D.InCentrePlane)
    (hcrit : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 = 0 →
      0 < iteratedDeriv 2 (fun s => (D.strand r s).2.2) s)
    (hheight : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      (deriv (D.strand r) s).2.2 = 0 → (deriv (D.strand r') s').2.2 = 0 →
      (D.strand r s).2.2 = (D.strand r' s').2.2 → r = r' ∧ s = s') :
    ∃ W, (D.tangle h0 hA hB).toTangleB.IsMorseWord W ∧ ∀ s ∈ W, ∃ b, s.gen = Gen.cup b := by
  obtain ⟨W, hW, h⟩ := exists_isMorseWord_of_nondegenerate h0 hA hB hann hplane
    (fun r s hs hd => (hcrit r s hs hd).ne') hheight
  refine ⟨W, hW, fun s hs => ?_⟩
  rcases h s hs with ⟨b, hb, -⟩ | ⟨b, -, r, u, hu, hd, hlt⟩
  · exact ⟨b, hb⟩
  · exact absurd (hcrit r u hu hd) hlt.not_gt

/-- **The word of a planar diagram with maxima alone.** If every critical point of the height on
the ribbons is a nondegenerate maximum and no two have the same height, the tangle of the
diagram reads as a word of caps. -/
theorem exists_isMorseWord_of_maxima (hann : ∀ r, D.graph.annular r = false)
    (hplane : D.InCentrePlane)
    (hcrit : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 = 0 →
      iteratedDeriv 2 (fun s => (D.strand r s).2.2) s < 0)
    (hheight : ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      (deriv (D.strand r) s).2.2 = 0 → (deriv (D.strand r') s').2.2 = 0 →
      (D.strand r s).2.2 = (D.strand r' s').2.2 → r = r' ∧ s = s') :
    ∃ W, (D.tangle h0 hA hB).toTangleB.IsMorseWord W ∧ ∀ s ∈ W, ∃ b, s.gen = Gen.cap b := by
  obtain ⟨W, hW, h⟩ := exists_isMorseWord_of_nondegenerate h0 hA hB hann hplane
    (fun r s hs hd => (hcrit r s hs hd).ne) hheight
  refine ⟨W, hW, fun s hs => ?_⟩
  rcases h s hs with ⟨b, -, r, u, hu, hd, hlt⟩ | ⟨b, hb, -⟩
  · exact absurd (hcrit r u hu hd) hlt.not_gt
  · exact ⟨b, hb⟩

end LatticeConjectures.Skein
