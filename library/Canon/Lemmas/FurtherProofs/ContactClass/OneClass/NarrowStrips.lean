/-
Strips of an arc basis made narrow about their middles.
-/
import Canon.HeegaardFloer.Contact
import Mathlib.Order.Monotone.Odd

/-!
# Narrow strips

The strips of an arc basis are made narrow about their middles.  The middle lines, the diagonals and
the ends stay, so the strips still form an arc basis.

## Main definitions

* `FurtherProofs.ContactClass.narrowing r s`: the factor of the width, small in the middle.
* `FurtherProofs.ContactClass.narrow r`: the change of the coordinates.

## Main results

* `FurtherProofs.ContactClass.IsArcBasis.narrow`: the narrow strips form an arc basis.
-/

open Set Function HeegaardFloer
open scoped Manifold

noncomputable section

namespace FurtherProofs.ContactClass

/-- A factor that is `r` in the middle half of the unit interval and `1` at its ends. -/
def narrowing (r s : ℝ) : ℝ := r + 4 * (1 - r) * max (|s - 1 / 2| - 1 / 4) 0

/-- The change of the coordinates of a strip that keeps its middle line, its diagonal and its ends
and makes it narrow in the middle half. -/
def narrow (r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (1 / 2 + narrowing r p.1 * (p.1 - 1 / 2), narrowing r p.1 * p.2)

variable {r : ℝ}

/-- The factor is continuous. -/
theorem continuous_narrowing : Continuous (narrowing r) := by
  unfold narrowing
  fun_prop

/-- The change is continuous. -/
theorem continuous_narrow : Continuous (narrow r) := by
  have := continuous_narrowing (r := r)
  unfold narrow
  fun_prop

/-- The factor is `r` in the middle half. -/
theorem narrowing_eq {s : ℝ} (hs : |s - 1 / 2| ≤ 1 / 4) : narrowing r s = r := by
  rw [narrowing, max_eq_right (by linarith), mul_zero, add_zero]

/-- The factor lies between `r` and `1`. -/
theorem narrowing_mem (hr : r ≤ 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    narrowing r s ∈ Icc r 1 := by
  have h1 : |s - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h2 : max (|s - 1 / 2| - 1 / 4) 0 ≤ 1 / 4 := max_le (by linarith) (by norm_num)
  have h3 : 0 ≤ max (|s - 1 / 2| - 1 / 4) 0 := le_max_right _ _
  constructor <;> rw [narrowing] <;> nlinarith

/-- The first coordinate of the change increases. -/
theorem strictMono_narrow (hr : 0 < r) (hr1 : r ≤ 1) :
    StrictMono fun s => 1 / 2 + narrowing r s * (s - 1 / 2) := by
  have h : StrictMono fun x => (r + 4 * (1 - r) * max (|x| - 1 / 4) 0) * x := by
    refine strictMono_of_odd_strictMonoOn_nonneg (fun x => by rw [abs_neg]; ring) ?_
    intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
    dsimp only
    rw [abs_of_nonneg hx, abs_of_nonneg hy]
    have h1 : max (x - 1 / 4) 0 ≤ max (y - 1 / 4) 0 := max_le_max (by linarith) le_rfl
    have h2 : 0 ≤ max (x - 1 / 4) 0 := le_max_right _ _
    have h3 : 0 ≤ 1 - r := sub_nonneg.2 hr1
    calc _ ≤ (r + 4 * (1 - r) * max (y - 1 / 4) 0) * x := by gcongr
      _ < _ := by gcongr
  exact fun s t hst => by
    have := h (sub_lt_sub_right hst (1 / 2))
    simpa [narrowing] using this

/-- The ends stay. -/
theorem narrow_of_eq {s : ℝ} (hs : |s - 1 / 2| = 1 / 2) (u : ℝ) : narrow r (s, u) = (s, u) := by
  have h : narrowing r s = 1 := by
    rw [narrowing, hs, max_eq_left (by norm_num)]
    ring
  simp [narrow, h]

/-- The first coordinate is the same at the ends. -/
theorem narrow_ends (r : ℝ) : 1 / 2 + narrowing r 0 * (0 - 1 / 2) = 0 ∧
    1 / 2 + narrowing r 1 * (1 - 1 / 2) = 1 :=
  ⟨congrArg Prod.fst (narrow_of_eq (s := 0) (by norm_num) 0),
    congrArg Prod.fst (narrow_of_eq (s := 1) (by norm_num) 0)⟩

/-- The first coordinate runs through the unit interval. -/
theorem image_narrow (hr : 0 < r) (hr1 : r ≤ 1) :
    (fun s => 1 / 2 + narrowing r s * (s - 1 / 2)) '' Icc 0 1 = Icc 0 1 := by
  have hm := strictMono_narrow hr hr1
  obtain ⟨h0, h1⟩ := narrow_ends r
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨h0.symm.le.trans (hm.monotone hs.1), (hm.monotone hs.2).trans h1.le⟩
  · have hc : Continuous fun s => 1 / 2 + narrowing r s * (s - 1 / 2) := by
      have := continuous_narrowing (r := r)
      fun_prop
    have := intermediate_value_Icc zero_le_one hc.continuousOn
    rwa [h0, h1] at this

/-- The change keeps the box. -/
theorem mapsTo_narrow (hr : 0 < r) (hr1 : r ≤ 1) :
    MapsTo (narrow r) (Icc 0 1 ×ˢ Icc (-1) 1) (Icc 0 1 ×ˢ Icc (-1) 1) := fun p hp => by
  have h := narrowing_mem hr1 hp.1
  refine ⟨(image_narrow hr hr1).le (mem_image_of_mem _ hp.1), ?_⟩
  have h0 := hr.le.trans h.1
  constructor <;> simp only [narrow] <;> nlinarith [hp.2.1, hp.2.2, h.2]

/-- The middle line is the same. -/
theorem arc_narrow {M : Type*} (hr : 0 < r) (hr1 : r ≤ 1) (f : ℝ × ℝ → M) :
    IsContactDiagram.arc (fun p => f (narrow r p)) = IsContactDiagram.arc f := by
  have h := image_image (fun s => f (s, (0 : ℝ)))
    (fun s => 1 / 2 + narrowing r s * (s - 1 / 2)) (Icc 0 1)
  rw [image_narrow hr hr1] at h
  simpa [IsContactDiagram.arc, narrow] using h.symm

/-- The diagonal is the same. -/
theorem push_narrow {M : Type*} (hr : 0 < r) (hr1 : r ≤ 1) (f : ℝ × ℝ → M) :
    IsContactDiagram.push (fun p => f (narrow r p)) = IsContactDiagram.push f := by
  have h := image_image (fun s => f (s, 2 * s - 1))
    (fun s => 1 / 2 + narrowing r s * (s - 1 / 2)) (Icc 0 1)
  rw [image_narrow hr hr1] at h
  refine (image_congr fun s _ => ?_).trans h.symm
  exact congrArg f (Prod.ext rfl (by simp only [narrow]; ring))

/-- **Narrow strips form an arc basis** if the strips do. -/
theorem IsArcBasis.narrow {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n d : ℕ} {L : Knot.Link (𝓡 3) M n} {P : Set M}
    {F : Fin d → ℝ × ℝ → M} (hr : 0 < r) (hr1 : r ≤ 1) (h : IsContactDiagram.IsArcBasis L P F) :
    IsContactDiagram.IsArcBasis L P fun i p => F i (narrow r p) := by
  have hm := mapsTo_narrow hr hr1
  have hsub : ∀ i, (fun p => F i (ContactClass.narrow r p)) '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆
      F i '' (Icc 0 1 ×ˢ Icc (-1) 1) := fun i => by
    rintro _ ⟨p, hp, rfl⟩
    exact mem_image_of_mem _ (hm hp)
  refine ⟨fun i => ⟨(h.1 i).1.comp continuous_narrow.continuousOn hm, fun p hp q hq e => ?_, ?_, ?_,
    ?_⟩, fun i j hij => (h.2.1 hij).mono (hsub i) (hsub j), ?_⟩
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 ((h.1 i).2.1 (hm hp) (hm hq) e)
    have e3 := (strictMono_narrow hr hr1).injective e1
    have e4 : narrowing r p.1 * p.2 = narrowing r q.1 * q.2 := e2
    rw [← e3] at e4
    exact Prod.ext e3 (mul_left_cancel₀ (hr.trans_le (narrowing_mem hr1 hp.1).1).ne' e4)
  · rintro _ ⟨p, hp, rfl⟩
    have hs := strictMono_narrow hr hr1
    obtain ⟨h0, h1⟩ := narrow_ends r
    exact (h.1 i).2.2.1 ⟨_, ⟨⟨h0.symm.le.trans_lt (hs hp.1.1), (hs hp.1.2).trans_le h1.le⟩,
      (hm ⟨Ioo_subset_Icc_self hp.1, hp.2⟩).2⟩, rfl⟩
  · simpa only [narrow_of_eq (r := r) (s := 1) (by norm_num)] using (h.1 i).2.2.2.1
  · simpa only [narrow_of_eq (r := r) (s := 0) (by norm_num)] using (h.1 i).2.2.2.2
  · rw [iUnion_congr fun i => arc_narrow hr hr1 (F i)]
    exact h.2.2

end FurtherProofs.ContactClass
