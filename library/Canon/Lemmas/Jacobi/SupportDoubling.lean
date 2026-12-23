import Canon.Jacobi.SupportDoubling
import Canon.Lemmas.Jacobi.SupportZeroPart
import Canon.Lemmas.Jacobi.SupportExchange

/-!
# Lemmas on the doubling map of chord diagrams

The value of `Jacobi.SupportSpace.doubling` on a chord diagram, and on a diagram without
univalent vertices on the doubled component, where it is the inclusion of the support as either
copy. The part of the image without univalent vertices on one of the two copies is the inclusion
of the support as the other copy, and the image is fixed by the exchange of the two copies. The
map on the completed space acts on every term.
-/

noncomputable section

namespace Jacobi

namespace SupportSpace

open ListedDiagram

variable {k : Type*} [CommRing k] {X : Type} [DecidableEq X] {closed : X → Bool}

/-- The doubling map on a chord diagram: the sum of the doubled diagrams over the sets of
univalent vertices on the component that are put on the first copy. -/
@[simp]
theorem doubling_of (c : X) (D : ListedDiagram X) :
    doubling k closed c (of k closed D)
      = ∑ A ∈ (D.legs c).toFinset.powerset, of k (doubledClosed closed c) (D.split c A) :=
  lift_of _ _ _ _ _ D

/-- A diagram without univalent vertices on the component is sent to itself, on the doubled
support. -/
theorem doubling_of_of_legs_eq_nil (c : X) (D : ListedDiagram X) (h : D.legs c = []) :
    doubling k closed c (of k closed D) = of k (doubledClosed closed c) (D.split c ∅) := by
  rw [doubling_of, h, List.toFinset_nil, Finset.powerset_empty, Finset.sum_singleton]

/-- A diagram with one univalent vertex on the component is sent to the sum of two diagrams:
the vertex on the first copy, and the vertex on the second copy. -/
theorem doubling_of_of_legs_eq_singleton (c : X) (D : ListedDiagram X) (l : D.L)
    (h : D.legs c = [l]) :
    doubling k closed c (of k closed D)
      = of k (doubledClosed closed c) (D.split c {l})
        + of k (doubledClosed closed c) (D.split c ∅) := by
  have hs : (D.legs c).toFinset = insert l ∅ := by
    rw [h, List.toFinset_cons, List.toFinset_nil]
  rw [doubling_of, hs, Finset.sum_powerset_insert (Finset.notMem_empty l), Finset.powerset_empty,
    Finset.sum_singleton, Finset.sum_singleton, add_comm]
  rfl

/-- A diagram with two univalent vertices on the component is sent to the sum of four diagrams:
both vertices on the first copy, both on the second copy, and either of them on the first copy
with the other one on the second copy. -/
theorem doubling_of_of_legs_eq_pair (c : X) (D : ListedDiagram X) (l₁ l₂ : D.L)
    (h : D.legs c = [l₁, l₂]) :
    doubling k closed c (of k closed D)
      = of k (doubledClosed closed c) (D.split c {l₁, l₂})
        + of k (doubledClosed closed c) (D.split c ∅)
        + (of k (doubledClosed closed c) (D.split c {l₁})
          + of k (doubledClosed closed c) (D.split c {l₂})) := by
  have hne : l₁ ∉ insert l₂ (∅ : Finset D.L) := by
    have hn := D.legs_nodup c
    rw [h] at hn
    simpa using hn
  have hs : (D.legs c).toFinset = insert l₁ (insert l₂ ∅) := by
    rw [h, List.toFinset_cons, List.toFinset_cons, List.toFinset_nil]
  rw [doubling_of, hs, Finset.sum_powerset_insert hne,
    Finset.sum_powerset_insert (Finset.notMem_empty l₂),
    Finset.sum_powerset_insert (Finset.notMem_empty l₂)]
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.insert_empty]
  abel

/-- Without univalent vertices on the component, the two inclusions of the support give the
same diagram. -/
theorem split_univ_eq_split_empty (c : X) (D : ListedDiagram X) (h : D.legs c = []) :
    D.split c Finset.univ = D.split c ∅ := by
  refine mk_congr_legs D.V D.L D.graph ?_ _ _ _ _ _ _
  rintro (_ | x)
  · change (D.legs c).filter _ = (D.legs c).filter _
    rw [h]
    rfl
  · change (if x = c then (D.legs x).filter _ else D.legs x)
      = (if x = c then (D.legs x).filter _ else D.legs x)
    split_ifs with hx
    · rw [hx, h]
      rfl
    · rfl

/-- On a diagram without univalent vertices on the component, the doubling map is the inclusion
of the support as the first copy, and as the second copy. -/
theorem doubling_of_eq_firstCopy (c : X) (D : ListedDiagram X) (h : D.legs c = []) :
    doubling k closed c (of k closed D) = firstCopy k closed c (of k closed D) ∧
      doubling k closed c (of k closed D) = secondCopy k closed c (of k closed D) := by
  rw [doubling_of_of_legs_eq_nil c D h, firstCopy_of, secondCopy_of,
    split_univ_eq_split_empty c D h]
  exact ⟨rfl, rfl⟩

/-- On a diagram, the part of the image without univalent vertices on the second copy is the
diagram on the first copy. -/
theorem zeroPart_none_doubling_of (c : X) (D : ListedDiagram X) :
    zeroPart none (doubling k closed c (of k closed D))
      = firstCopy k closed c (of k closed D) := by
  have hu : D.split c (D.legs c).toFinset = D.split c Finset.univ := by
    refine mk_congr_legs D.V D.L D.graph ?_ _ _ _ _ _ _
    rintro (_ | x)
    · exact List.filter_congr fun l hl => by simp [hl]
    · change (if x = c then (D.legs x).filter (· ∈ (D.legs c).toFinset) else D.legs x)
        = (if x = c then (D.legs x).filter (· ∈ Finset.univ) else D.legs x)
      split_ifs with hx
      · rw [hx]
        exact List.filter_congr fun l hl => by simp [hl]
      · rfl
  rw [doubling_of, map_sum, firstCopy_of, ← hu, Finset.sum_eq_single (D.legs c).toFinset]
  · rw [zeroPart_of, if_pos]
    exact List.filter_eq_nil_iff.mpr fun l hl => by simp [hl]
  · intro A hA hne
    rw [zeroPart_of, if_neg]
    intro h
    refine hne (Finset.Subset.antisymm (Finset.mem_powerset.mp hA) fun l hl => ?_)
    have h1 := List.filter_eq_nil_iff.mp h l (List.mem_toFinset.mp hl)
    simpa using h1
  · intro h
    exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl _)) h

/-- On a diagram, the part of the image without univalent vertices on the first copy is the
diagram on the second copy. -/
theorem zeroPart_some_doubling_of (c : X) (D : ListedDiagram X) :
    zeroPart (some c) (doubling k closed c (of k closed D))
      = secondCopy k closed c (of k closed D) := by
  rw [doubling_of, map_sum, secondCopy_of, Finset.sum_eq_single ∅]
  · rw [zeroPart_of, if_pos]
    rw [D.legs_split_some_self c ∅]
    exact List.filter_eq_nil_iff.mpr fun l _ => by simp
  · intro A hA hne
    rw [zeroPart_of, if_neg]
    intro h
    rw [D.legs_split_some_self c A] at h
    refine hne (Finset.eq_empty_of_forall_notMem fun l hl => ?_)
    have h1 := List.filter_eq_nil_iff.mp h l
      (List.mem_toFinset.mp (Finset.mem_powerset.mp hA hl))
    simp [hl] at h1
  · intro h
    exact absurd (Finset.empty_mem_powerset _) h

/-- The part of the image of the doubling map without univalent vertices on the second copy is
the inclusion of the support as the first copy. -/
theorem zeroPart_none_doubling (c : X) (a : SupportSpace k closed) :
    zeroPart none (doubling k closed c a) = firstCopy k closed c a :=
  LinearMap.congr_fun (hom_ext (f := (zeroPart none).comp (doubling k closed c))
    (g := firstCopy k closed c) fun D => zeroPart_none_doubling_of c D) a

/-- The part of the image of the doubling map without univalent vertices on the first copy is
the inclusion of the support as the second copy. -/
theorem zeroPart_some_doubling (c : X) (a : SupportSpace k closed) :
    zeroPart (some c) (doubling k closed c a) = secondCopy k closed c a :=
  LinearMap.congr_fun (hom_ext (f := (zeroPart (some c)).comp (doubling k closed c))
    (g := secondCopy k closed c) fun D => zeroPart_some_doubling_of c D) a

/-- The image of the doubling map is fixed by the exchange of the two copies. -/
theorem exchangeCopies_doubling (c : X) (a : SupportSpace k closed) :
    exchangeCopies k closed c (doubling k closed c a) = doubling k closed c a :=
  LinearMap.congr_fun (hom_ext (f := (exchangeCopies k closed c).comp (doubling k closed c))
    (g := doubling k closed c) fun D => by
      rw [LinearMap.comp_apply, doubling_of]
      exact exchangeCopies_sum_split c D) a

/-- The doubling map on the completed space acts on every term. -/
@[simp]
theorem completedDoubling_apply (c : X) (a : Completed k closed) (n : ℕ) :
    (completedDoubling k closed c a).1 n = doubling k closed c (a.1 n) :=
  rfl

end SupportSpace

end Jacobi
