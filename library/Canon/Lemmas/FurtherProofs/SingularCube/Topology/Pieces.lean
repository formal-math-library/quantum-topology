/-
The components of a link that is cut into pieces.
-/
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Knot.Isotopy

/-!
# The components of a link that is cut into pieces

If the image of a link is the union of finitely many closed connected pieces, then its components
correspond to the classes of pieces that hang together.

## Main result

* `FurtherProofs.SingularCube.exists_equiv_of_pieces`: the components are the classes of pieces.
-/

open Set

namespace FurtherProofs.SingularCube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A connected set in a finite union of closed pieces meets only pieces with one label, if pieces
that meet have the same label. -/
theorem label_eq_of_isPreconnected {X ι C : Type*} [TopologicalSpace X] [Finite ι] {S : ι → Set X}
    (hS : ∀ i, IsClosed (S i)) {lab : ι → C} (h : ∀ i j, (S i ∩ S j).Nonempty → lab i = lab j)
    {T : Set X} (hT : IsPreconnected T) (hTS : T ⊆ ⋃ i, S i) {i j : ι} (hi : (T ∩ S i).Nonempty)
    (hj : (T ∩ S j).Nonempty) : lab i = lab j := by
  by_contra hne
  obtain ⟨x, -, hx, hx'⟩ := isPreconnected_closed_iff.1 hT
    (⋃ k ∈ {k | lab k = lab i}, S k) (⋃ k ∈ {k | lab k ≠ lab i}, S k)
    ((toFinite _).isClosed_biUnion fun k _ => hS k) ((toFinite _).isClosed_biUnion fun k _ => hS k)
    (fun x hx => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hTS hx)
      by_cases hl : lab k = lab i
      · exact Or.inl (mem_biUnion (show k ∈ {k | lab k = lab i} from hl) hk)
      · exact Or.inr (mem_biUnion (show k ∈ {k | lab k ≠ lab i} from hl) hk))
    (hi.mono (inter_subset_inter_right _
      (subset_biUnion_of_mem (u := S) (show i ∈ {k | lab k = lab i} from rfl))))
    (hj.mono (inter_subset_inter_right _
      (subset_biUnion_of_mem (u := S) (show j ∈ {k | lab k ≠ lab i} from fun hl => hne hl.symm))))
  obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.1 hx
  obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hx'
  exact hl ((h l k ⟨x, hxl, hxk⟩).trans hk)

/-- **The components of a link that is cut into pieces.**  Let the image of a link be the union of
finitely many closed connected pieces with labels, such that pieces that meet have the same label
and pieces with the same label hang together.  Then the components are the labels. -/
theorem exists_equiv_of_pieces [T2Space M] {m : ℕ} (L : Knot.Link I M m) {ι C : Type*} [Finite ι]
    {S : ι → Set M} (hS : ∀ i, IsClosed (S i)) (hconn : ∀ i, IsConnected (S i))
    (hL : L.carrier = ⋃ i, S i) {lab : ι → C} (hlab : Function.Surjective lab)
    (h1 : ∀ i j, (S i ∩ S j).Nonempty → lab i = lab j)
    (h2 : ∀ f : ι → Fin m, (∀ i j, (S i ∩ S j).Nonempty → f i = f j) →
      ∀ i j, lab i = lab j → f i = f j) :
    ∃ F : C ≃ Fin m, ∀ i, S i ⊆ range (L (F (lab i))) := by
  choose f hf using fun i => L.exists_subset_range_of_subset_carrier (hconn i).isPreconnected
    (hconn i).nonempty (hL ▸ subset_iUnion S i)
  have hf1 : ∀ i j, (S i ∩ S j).Nonempty → f i = f j := by
    rintro i j ⟨x, hi, hj⟩
    by_contra hne
    exact disjoint_left.1 (L.pairwise_disjoint_range hne) (hf i hi) (hf j hj)
  have hf2 : ∀ i j, f i = f j → lab i = lab j := fun i j he => by
    obtain ⟨x, hx⟩ := (hconn i).nonempty
    obtain ⟨y, hy⟩ := (hconn j).nonempty
    exact label_eq_of_isPreconnected hS h1 (L.isConnected_range (f i)).isPreconnected
      (hL ▸ subset_iUnion (fun k => range (L k)) (f i)) ⟨x, hf i hx, hx⟩ ⟨y, he ▸ hf j hy, hy⟩
  let g : C → Fin m := fun c => f (Function.surjInv hlab c)
  have hg : ∀ i, g (lab i) = f i := fun i => h2 f hf1 _ _ (Function.surjInv_eq hlab _)
  have hbij : Function.Bijective g := by
    refine ⟨fun c c' he => ?_, fun k => ?_⟩
    · exact (Function.surjInv_eq hlab c).symm.trans
        ((hf2 _ _ he).trans (Function.surjInv_eq hlab c'))
    · obtain ⟨x, hx⟩ := (L.isConnected_range k).nonempty
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hL ▸ mem_iUnion.2 ⟨k, hx⟩ : x ∈ ⋃ i, S i)
      refine ⟨lab i, (hg i).trans ?_⟩
      by_contra hne
      exact disjoint_left.1 (L.pairwise_disjoint_range hne) (hf i hi) hx
  refine ⟨Equiv.ofBijective g hbij, fun i => ?_⟩
  show S i ⊆ range (L (g (lab i)))
  rw [hg]
  exact hf i

end FurtherProofs.SingularCube
