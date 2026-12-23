import Canon.Lemmas.HigherFusion.Ribbon.Framings.Operators
import Canon.Lemmas.HigherFusion.Ribbon.Framings.Parts

/-!
# Gluing straightened frames

Straightened frames pull back along smooth maps of the parameters.  If those of finitely many
closed parts of the parameters are restrictions of the same matrices, these are straightened frames
over the union.

## Main definitions

* `HigherFusion.WalledBundle.FrameData.pull`: matrices over other parameters.

## Main results

* `HigherFusion.WalledBundle.FrameData.IsStraight.of_pull`
-/

open Set Filter

noncomputable section

namespace HigherFusion

open ParameterSpace (cube IsSmooth)
open Region (face)

/-- A map is continuous on the part of a set in finitely many closed sets if it is so on the part in
each. -/
theorem continuousOn_inter_iUnion {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Finite ι] {S : Set X} {C : ι → Set X} (hC : ∀ i, IsClosed (C i)) {f : X → Y}
    (h : ∀ i, ContinuousOn f (S ∩ C i)) : ContinuousOn f (S ∩ ⋃ i, C i) := by
  intro x hx
  rw [inter_iUnion, ContinuousWithinAt, nhdsWithin_iUnion, tendsto_iSup]
  intro i
  by_cases hi : x ∈ C i
  · exact h i x ⟨hx.1, hi⟩
  · exact continuousWithinAt_of_notMem_closure fun hc =>
      hi (closure_minimal inter_subset_right (hC i) hc)

/-- A map is continuous on a set covered by finitely many closed sets if it is so, on the part in
each of these, after a map that leaves the points there where they are. -/
theorem continuousOn_of_subset_iUnion {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Finite ι] {S : Set X} {C : ι → Set X} (hC : ∀ i, IsClosed (C i)) (hS : ∀ x ∈ S, ∃ i, x ∈ C i)
    {f : X → Y} {g : ι → X → X} (hg : ∀ i, ∀ x ∈ C i, g i x = x)
    (h : ∀ i, ContinuousOn (fun x => f (g i x)) (S ∩ C i)) : ContinuousOn f S :=
  (continuousOn_inter_iUnion hC fun i => (h i).congr fun x hx => congrArg f (hg i x hx.2).symm).mono
    fun x hx => ⟨hx, mem_iUnion.2 (hS x hx)⟩

namespace WalledBundle

variable {P Q : ParameterSpace} {n : ℕ} {ι : Type*} [Finite ι] {A : ι → Set P.Point}
  {g : ι → P.Point → P.Point}


/-- The matrices over the parameters `P` given by matrices over `Q`. -/
def FrameData.pull {B : WalledBundle Q n} (D : B.FrameData) (g : P.Point → Q.Point)
    (hg : IsSmooth g) : (B.pull g hg).FrameData where
  frame j w := D.frame j (w.1, g w.2.1, w.2.2)
  homotopy i j h w := D.homotopy i j h (w.1, g w.2.1, w.2.2)
  straight j w := D.straight j (w.1, g w.2.1, w.2.2)

/-- Matrices are straightened frames over a finite union of closed sets of parameters if they are so
after maps of the parameters that leave the points of these sets where they are. -/
theorem FrameData.IsStraight.of_pull {B : WalledBundle P n} {G : B.SolidFraming} {D : B.FrameData}
    (hA : ∀ i, IsClosed (A i)) (hg : ∀ i, IsSmooth (g i)) (hfix : ∀ i, ∀ x ∈ A i, g i x = x)
    (h : ∀ i, (D.pull (g i) (hg i)).IsStraight (G.pull (g i) (hg i)) univ) :
    D.IsStraight G (⋃ i, A i) := by
  have key {p : P.Point} (hp : p ∈ ⋃ i, A i) : ∃ i p', g i p' = p :=
    (mem_iUnion.1 hp).imp fun i hi => ⟨p, hfix i p hi⟩
  have hT (i : ι) {N j : ℕ} (w : (P.prod (cube j)).Points N) (hw : w.2.1 ∈ A i) :
      (w.1, g i w.2.1, w.2.2) = w := Prod.ext rfl (Prod.ext (hfix i _ hw) rfl)
  refine ⟨fun j => ?_, fun j w hw hwA => ?_, fun i j hij => ?_, fun i j hij x hx hxA hi L hL => ?_,
    fun i j hij w hw hwA hi => ?_, fun i j hij w hw hwA hi => ?_, fun j w hw hwA => ?_,
    fun i j k hij hjk w hw hwA hi hj => ?_, fun j => ?_, fun j x hx hxA => ?_, fun j w hw hwA => ?_,
    fun j w hw hwA => ?_, fun i j hij w hw hwA hi => ?_⟩
  · exact continuousOn_of_subset_iUnion (fun i => (hA i).preimage (by fun_prop))
      (fun w hw => by simpa using hw.2) (fun i w => hT i w) fun i =>
        ((h i).continuousOn_frame j).mono fun w hw =>
          ⟨(congrArg (· ∈ (B.unzip j).space) (hT i w hw.2)).mpr hw.1.1, mem_univ _⟩
  · obtain ⟨y, p, c⟩ := w
    obtain ⟨l, p', rfl⟩ := key hwA
    exact (h l).injOn_frame j (y, p', c) hw (mem_univ _)
  · exact continuousOn_of_subset_iUnion (fun i => (hA i).preimage (by fun_prop))
      (fun z hz => by simpa using hz.1.2.1) (g := fun l z => ((z.1.1, g l z.1.2.1, z.1.2.2), z.2))
      (fun l z hz => Prod.ext (hT l z.1 hz) rfl) fun l =>
        ((h l).continuousOn_homotopy i j hij).mono fun z hz => ⟨⟨(congrArg (· ∈ (B.unzip j).space)
          (hT l z.1 hz.2)).mpr hz.1.1.1, mem_univ _, hz.1.1.2.2⟩, mem_univ _⟩
  · obtain ⟨⟨y, p, c⟩, v⟩ := x
    obtain ⟨l, p', rfl⟩ := key hxA
    exact (h l).homotopy_zero i j hij ((y, p', c), v) hx (mem_univ _) hi L hL
  · obtain ⟨y, p, c⟩ := w
    obtain ⟨l, p', rfl⟩ := key hwA
    exact (h l).homotopy_one i j hij (y, p', c) hw (mem_univ _) hi
  · obtain ⟨y, p, c⟩ := w
    obtain ⟨l, p', rfl⟩ := key hwA
    exact (h l).det_homotopy_pos i j hij (y, p', c) hw (mem_univ _) hi
  · obtain ⟨y, p, c⟩ := w
    obtain ⟨l, p', rfl⟩ := key hwA
    exact (h l).homotopy_refl j (y, p', c) hw (mem_univ _)
  · obtain ⟨y, p, c⟩ := w
    obtain ⟨l, p', rfl⟩ := key hwA
    exact (h l).homotopy_trans i j k hij hjk (y, p', c) hw (mem_univ _) hi hj
  · exact continuousOn_of_subset_iUnion (fun i => (hA i).preimage (by fun_prop))
      (fun z hz => by simpa using hz.1.2) (g := fun l z => ((z.1.1, g l z.1.2.1, z.1.2.2), z.2))
      (fun l z hz => Prod.ext (hT l z.1 hz) rfl) fun l =>
        ((h l).continuousOn_straight j).mono fun z hz => ⟨⟨(congrArg (· ∈ (B.unzip j).space)
          (hT l z.1 hz.2)).mpr hz.1.1.1, mem_univ _⟩, mem_univ _⟩
  · obtain ⟨⟨y, p, c⟩, v⟩ := x
    obtain ⟨l, p', rfl⟩ := key hxA
    exact (h l).straight_zero j ((y, p', c), v) hx (mem_univ _)
  · obtain ⟨y, p, c⟩ := w
    obtain ⟨l, p', rfl⟩ := key hwA
    exact (h l).straight_one j (y, p', c) hw (mem_univ _)
  · obtain ⟨y, p, c⟩ := w
    obtain ⟨l, p', rfl⟩ := key hwA
    exact (h l).det_straight_pos j (y, p', c) hw (mem_univ _)
  · obtain ⟨y, p, c⟩ := w
    obtain ⟨l, p', rfl⟩ := key hwA
    exact (h l).straight_link i j hij (y, p', c) hw (mem_univ _) hi

end WalledBundle

end HigherFusion

end
