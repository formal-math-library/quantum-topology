/-
An edge between two disk-leaves, and the two edges into which it is cut.
-/
import Canon.Lemmas.Links2.Clasper.EdgeCut
import Canon.Published2.GraphClasper.Image
import Canon.Published2.GraphClasper.Standard
import Canon.Published2.GraphClasper.Union

/-!
# An edge between two disk-leaves, and the two edges into which it is cut

## Main definitions

* `Published2.GraphClasper.longChord`: a long flat edge between two disk-leaves.
* `Published2.GraphClasper.cutChord`: two edges between a disk-leaf and a leaf, whose leaves are clasped.

## Main results

* `Published2.GraphClasper.clasped_true_ne_clasped_false`: the clasped leaves and their edges are disjoint.
* `Published2.GraphClasper.range_longChord`, `Published2.GraphClasper.range_cutChord`: the pieces.
-/

open Clasper Real Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.GraphClasper

/-- Where one point of the first and one of the second clasped leaf have the same projection to the plane,
they have opposite imaginary parts, and the second one is higher by a multiple of the imaginary part. -/
theorem clasped_height {p q : ℝ × ℂ} (hp : p.1 = 0) (hq : q.1 = 0)
    (h : (clasped true p).2 = (clasped false q).2) :
    ∃ c > 0, (clasped false q).1 = (clasped true p).1 + c * p.2.im := by
  have h1 : p.2.re + 4 * smoothTransition (p.2.re + 1 / 2) =
      -(q.2.re + 4 * smoothTransition (q.2.re + 1 / 2)) := by
    simpa [clasped] using congrArg Complex.re h
  have h2 : p.2.im = -q.2.im := by simpa [clasped] using congrArg Complex.im h
  refine ⟨2 - smoothTransition (p.2.re + 1 / 2) - smoothTransition (q.2.re + 1 / 2), ?_, ?_⟩
  · by_contra h3
    have h4 := smoothTransition.le_one (p.2.re + 1 / 2)
    have h5 := smoothTransition.le_one (q.2.re + 1 / 2)
    have h6 : smoothTransition (p.2.re + 1 / 2) = 1 := by linarith
    have h7 : smoothTransition (q.2.re + 1 / 2) = 1 := by linarith
    rw [h6, h7] at h1
    rw [smoothTransition.eq_one_iff_one_le] at h6 h7
    linarith
  · simp only [clasped, hp, hq]
    rw [h2]
    ring

/-- The two clasped leaves and their edges are disjoint. -/
theorem clasped_true_ne_clasped_false {p q : ℝ × ℂ} (hp : p.1 = 0) (hq : q.1 = 0)
    (hp' : -3 < p.2.re) (hq' : -3 < q.2.re) (hp0 : 1 / 2 ≤ ‖p.2‖) (hq0 : 1 / 2 ≤ ‖q.2‖) :
    clasped true p ≠ clasped false q := fun h => by
  obtain ⟨c, hc, h1⟩ := clasped_height hp hq (congrArg Prod.snd h)
  have h2 : p.2.im = 0 := by
    rw [h] at h1
    exact (mul_eq_zero.1 (left_eq_add.1 h1)).resolve_left hc.ne'
  have h3 : p.2.im = -q.2.im := by simpa [clasped] using congrArg (fun x : ℝ × ℂ => x.2.im) h
  have h4 : p.2.re + 4 * smoothTransition (p.2.re + 1 / 2) =
      -(q.2.re + 4 * smoothTransition (q.2.re + 1 / 2)) := by
    simpa [clasped] using congrArg (fun x : ℝ × ℂ => x.2.re) h
  have key : ∀ z : ℂ, z.im = 0 → 1 / 2 ≤ ‖z‖ →
      (z.re ≤ -(1 / 2) ∧ smoothTransition (z.re + 1 / 2) = 0) ∨
        1 / 2 ≤ z.re ∧ smoothTransition (z.re + 1 / 2) = 1 := fun z hz hn => by
    have h5 : ‖z‖ = |z.re| := by
      rw [← Complex.re_add_im z, hz]
      simp
    rw [h5, le_abs'] at hn
    rcases hn with hn | hn
    · exact Or.inl ⟨hn, smoothTransition.zero_of_nonpos (by linarith)⟩
    · exact Or.inr ⟨hn, smoothTransition.one_of_one_le (by linarith)⟩
  rcases key p.2 h2 hp0 with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
    rcases key q.2 (by linarith) hq0 with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;>
    rw [h6, h8] at h4 <;> linarith

/-- The function by which the standard band is stretched to the edge that is cut. -/
private def spread (x : ℝ) : ℝ := 66 / 5 * smoothTransition (5 / 6 * (x - 2)) - 46 / 5

private theorem contDiff_spread : ContDiff ℝ ∞ spread :=
  (contDiff_const.mul (smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const)))).sub contDiff_const

private theorem monotone_spread : Monotone spread := fun x y h => by
  have := smoothTransition.monotone (show 5 / 6 * (x - 2) ≤ 5 / 6 * (y - 2) by linarith)
  simp only [spread]
  linarith

private theorem spread_of_le {x : ℝ} (h : x ≤ 2) : spread x = -(46 / 5) := by
  rw [spread, smoothTransition.zero_of_nonpos (by linarith)]
  ring

private theorem spread_of_ge {x : ℝ} (h : 16 / 5 ≤ x) : spread x = 4 := by
  rw [spread, smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The stretched standard band is the edge that is cut. -/
private theorem stretch_image_stdBand : stretch spread '' stdBand = longBand := by
  refine Subset.antisymm ?_ fun q hq => ?_
  · rintro _ ⟨p, ⟨h0, h1, h2, h3⟩, rfl⟩
    have h4 := monotone_spread h1
    have h5 := monotone_spread h2
    rw [spread_of_le le_rfl] at h4
    rw [spread_of_ge le_rfl] at h5
    refine ⟨h0, abs_le.2 ?_, by simpa [stretch] using h3⟩
    simp only [stretch, Complex.add_re, Complex.ofReal_re]
    constructor <;> linarith
  · obtain ⟨h1, h2, h3⟩ := hq
    obtain ⟨x, hx, hx1⟩ : q.2.re ∈ (fun x => x + spread x) '' Icc 2 (16 / 5) := by
      refine intermediate_value_Icc (by norm_num)
        (f := fun x => x + spread x) (continuous_id.add contDiff_spread.continuous).continuousOn ?_
      simp only [spread_of_le le_rfl, spread_of_ge le_rfl]
      have := abs_le.1 h2
      constructor <;> linarith
    refine ⟨(0, ⟨x, q.2.im⟩), ⟨rfl, hx.1, hx.2, h3⟩, Prod.ext h1.symm (Complex.ext ?_ ?_)⟩
    · simpa [stretch] using hx1
    · simp [stretch]

/-- A smooth embedding of the model that preserves the orientation can be applied to graph claspers for the
empty link. -/
private theorem embeds {φ : ℝ × ℂ → ℝ × ℂ} (h1 : ContDiff ℝ ∞ φ) (h2 : Function.Injective φ)
    (h3 : stdOr.Preserves stdOr φ) (S : Set (ℝ × ℂ)) : ∃ U : Set (ℝ × ℂ), IsOpen U ∧ S ⊆ U ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ φ U ∧ InjOn φ U ∧
      ∀ x ∈ U, φ x ∈ 𝓘(ℝ, ℝ × ℂ).interior (ℝ × ℂ) ∧ stdOr.PreservesAt stdOr φ x ∧
        (φ x ∈ (∅ : Set (ℝ × ℂ)) ↔ x ∈ (∅ : Set (ℝ × ℂ))) :=
  ⟨univ, isOpen_univ, subset_univ _, h1.contMDiff.contMDiffOn, h2.injOn, fun x _ =>
    ⟨by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _, h3 x, Iff.rfl⟩⟩

/-- The flat graph clasper with one edge, for the empty link. -/
private def flat {l d : ℕ} (e : Fin l ⊕ Fin d ≃ Bool) :
    Clasper.GraphClasper stdOr (∅ : Set (ℝ × ℂ)) :=
  chord e ∅ (fun _ _ _ => notMem_empty _) fun _ => ⟨∅, by simp, by simp⟩

/-- An edge between two disk-leaves. -/
def longChord : Clasper.GraphClasper stdOr (∅ : Set (ℝ × ℂ)) :=
  image (flat (l := 0) (d := 2) (finSumFinEquiv.trans finTwoEquiv)) stdOr ∅ (stretch spread)
    (embeds (contDiff_stretch contDiff_spread) (injective_stretch monotone_spread)
      (preserves_stretch contDiff_spread monotone_spread) _)

/-- An edge between a disk-leaf and one of two clasped leaves. -/
private def claspedChord (b : Bool) : Clasper.GraphClasper stdOr (∅ : Set (ℝ × ℂ)) :=
  image (flat (l := 1) (d := 1) (finSumFinEquiv.trans finTwoEquiv)) stdOr ∅ (clasped b)
    (embeds (contDiff_clasped b) (injective_clasped b) (preserves_clasped b) _)

/-- The pieces of the edge between a disk-leaf and a clasped leaf. -/
private theorem claspedChord_pieces (b : Bool) :
    (∀ i : Fin 1, (claspedChord b).leaf i = clasped b '' stdAnnulus) ∧
    (∀ i : Fin 1, (claspedChord b).diskLeaf i = clasped b '' (stdFlip false '' stdDisc)) ∧
    ∀ i : Fin 1, (claspedChord b).edge i = clasped b '' stdBand := by
  refine ⟨fun i => ?_, fun i => ?_, fun _ => rfl⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact congrArg (clasped b '' ·) (image_id stdAnnulus)
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl

/-- The two halves are disjoint. -/
private theorem disjoint_claspedChord :
    Disjoint (claspedChord true).carrier (claspedChord false).carrier := by
  have key (b : Bool) : (claspedChord b).carrier ⊆
      clasped b '' {p | p.1 = 0 ∧ -3 < p.2.re ∧ 1 / 2 ≤ ‖p.2‖} := by
    have h1 : stdAnnulus ⊆ {p : ℝ × ℂ | p.1 = 0 ∧ -3 < p.2.re ∧ 1 / 2 ≤ ‖p.2‖} := fun p hp =>
      ⟨hp.1.1, by linarith [(abs_le.1 ((Complex.abs_re_le_norm p.2).trans hp.1.2.1)).1], hp.2⟩
    have h2 : ∀ p : ℝ × ℂ, p.1 = 0 → 2 ≤ p.2.re →
        p ∈ {p : ℝ × ℂ | p.1 = 0 ∧ -3 < p.2.re ∧ 1 / 2 ≤ ‖p.2‖} := fun p h h' =>
      ⟨h, by linarith, by linarith [Complex.re_le_norm p.2]⟩
    obtain ⟨e1, e2, e3⟩ := claspedChord_pieces b
    simp only [Clasper.GraphClasper.carrier, union_subset_iff, iUnion_subset_iff]
    refine ⟨⟨⟨fun i => (e1 i).le.trans (image_mono h1), fun i => (e2 i).le.trans (image_mono ?_)⟩,
      fun v : Fin 0 => v.elim0⟩, fun i => (e3 i).le.trans (image_mono fun p hp => h2 p hp.1 hp.2.1)⟩
    rintro _ ⟨p, hp, rfl⟩
    rw [stdFlip_false]
    refine h2 _ hp.1 ?_
    have h3 := (Complex.re_le_norm p.2).trans hp.2.1
    simp only [Complex.sub_re]
    norm_num
    linarith
  refine disjoint_of_subset (key true) (key false) (disjoint_left.2 ?_)
  rintro _ ⟨p, ⟨hp, hp1, hp2⟩, rfl⟩ ⟨q, ⟨hq, hq1, hq2⟩, h⟩
  exact clasped_true_ne_clasped_false hp hq hp1 hq1 hp2 hq2 h.symm

/-- An edge between two disk-leaves, cut into two. -/
def cutChord : Clasper.GraphClasper stdOr (∅ : Set (ℝ × ℂ)) := union _ _ disjoint_claspedChord

/-- The disk-leaves at the ends of the edge are those at the ends of its halves. -/
private theorem clasped_image_end (b : Bool) : clasped b '' (stdFlip false '' stdDisc) =
    stretch spread '' (bandEnd b '' stdDisc) := by
  rw [image_image, image_image]
  refine image_congr fun p hp => ?_
  have h1 : p.2.re ≤ 2 := by simpa [slotDir_zero] using hp.2.2 0
  have h2 : (26 / 5 - p.2).re = 26 / 5 - p.2.re := by norm_num
  rw [stdFlip_false]
  have h3 : smoothTransition ((26 / 5 - p.2).re + 1 / 2) = 1 :=
    smoothTransition.one_of_one_le (by rw [h2]; linarith)
  cases b
  · have h4 : bandEnd false p = p := rfl
    simp only [h4, clasped, stretch, h3, spread_of_le h1]
    refine Prod.ext (by simp) ?_
    simp
    ring
  · have h4 : spread (26 / 5 - p.2).re = 4 := spread_of_ge (by rw [h2]; linarith)
    simp only [clasped, bandEnd, stretch, h3, if_true, stdFlip_false, h4]
    refine Prod.ext (by simp) ?_
    simp

/-- Two families with one member each in one list. -/
private theorem range_append_one (u v : Fin 1 → Set (ℝ × ℂ)) : range (Fin.append u v) = {u 0, v 0} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl (by rw [Fin.append_left, Subsingleton.elim i 0])
    | right i => exact Or.inr (by rw [Fin.append_right, Subsingleton.elim i 0]; rfl)
  · rintro (rfl | rfl)
    · exact ⟨_, Fin.append_left u v 0⟩
    · exact ⟨_, Fin.append_right u v 0⟩

/-- The pieces of the long edge between two disk-leaves. -/
theorem range_longChord : range longChord.leaf = ∅ ∧ range longChord.diskLeaf =
    {stretch spread '' (bandEnd true '' stdDisc), stretch spread '' (bandEnd false '' stdDisc)} ∧
    range longChord.node = ∅ ∧ range longChord.edge = {longBand} := by
  refine ⟨range_eq_empty (ι := Fin 0) _, ?_, range_eq_empty (ι := Fin 0) _, ?_⟩
  · have h1 : Function.Surjective fun i : Fin 2 =>
        (finSumFinEquiv.trans finTwoEquiv) (.inr i : Fin 0 ⊕ Fin 2) := by decide
    rw [pair_comm, ← Bool.range_eq fun b => stretch spread '' (bandEnd b '' stdDisc)]
    exact h1.range_comp fun b => stretch spread '' (bandEnd b '' stdDisc)
  · rw [← stretch_image_stdBand]
    exact range_const (ι := Fin 1) (c := stretch spread '' stdBand)

/-- The pieces of the cut edge between two disk-leaves. -/
theorem range_cutChord : range cutChord.leaf = range (fun b => clasped b '' stdAnnulus) ∧
    range cutChord.diskLeaf = range longChord.diskLeaf ∧ range cutChord.node = range longChord.node ∧
    range cutChord.edge = range (fun b => clasped b '' stdBand) := by
  obtain ⟨l1, d1, e1⟩ := claspedChord_pieces true
  obtain ⟨l2, d2, e2⟩ := claspedChord_pieces false
  rw [range_longChord.2.1, range_longChord.2.2.1, Bool.range_eq, Bool.range_eq, pair_comm,
    pair_comm (clasped false '' stdBand)]
  exact ⟨(range_append_one (claspedChord true).leaf (claspedChord false).leaf).trans
      (by rw [l1 0, l2 0]),
    (range_append_one (claspedChord true).diskLeaf (claspedChord false).diskLeaf).trans
      (by rw [d1 0, d2 0, clasped_image_end, clasped_image_end]),
    range_eq_empty (ι := Fin 0) _,
    (range_append_one (claspedChord true).edge (claspedChord false).edge).trans (by rw [e1 0, e2 0])⟩

/-- Between the ends of the long edge there is nothing else. -/
theorem mem_longBand_of_mem_longChord {p : ℝ × ℂ} (hp : p ∈ innerBox) (h : p ∈ longChord.carrier) :
    p ∈ longBand := by
  have h1 : ∀ b, ∀ q ∈ stretch spread '' (bandEnd b '' stdDisc), 36 / 5 ≤ |q.2.re| := by
    rintro b _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    have h2 : q.2.re ≤ 2 := by simpa [slotDir_zero] using hq.2.2 0
    cases b
    · have h3 : (stretch spread (bandEnd false q)).2.re = q.2.re + spread q.2.re := by
        simp [stretch, bandEnd]
      rw [h3, spread_of_le h2]
      exact le_abs'.2 (Or.inl (by linarith))
    · have h3 : (stretch spread (bandEnd true q)).2.re =
          26 / 5 - q.2.re + spread (26 / 5 - q.2.re) := by
        simp [stretch, bandEnd, stdFlip_false]
      rw [h3, spread_of_ge (by linarith)]
      exact le_abs'.2 (Or.inr (by linarith))
  obtain ⟨hl, hd, hn, he⟩ := range_longChord
  rcases h with ((h | h) | h) | h <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
  · exact (hl.le (mem_range_self i)).elim
  · rcases hd.le (mem_range_self i) with h2 | h2
    · exact absurd hp.2 (not_lt.2 (h1 true _ (h2 ▸ hi)))
    · exact absurd hp.2 (not_lt.2 (h1 false _ (h2 ▸ hi)))
  · exact (hn.le (mem_range_self i)).elim
  · exact (he.le (mem_range_self i) : longChord.edge i = longBand) ▸ hi

end Published2.GraphClasper
