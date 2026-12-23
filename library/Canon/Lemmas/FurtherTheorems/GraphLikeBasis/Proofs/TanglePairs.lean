/-
The curves of a planar tangle join its ends in pairs.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PlanarRealisation
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.JoinedPairs

/-!
# The pairs of ends of a planar tangle

* `FurtherTheorems.GraphLikeBasis.joinsApart_of_isPlanarTangle`: if the matching of a planar tangle
  pairs points of different labels, so do the curves of the tangle.
-/

open Set
open Canon (PlanarMatching)
open Canon.Skein (IsPlanarTangle)

namespace FurtherTheorems.GraphLikeBasis

/-- The curves of a planar tangle without circles join ends of different labels, if its matching
does. -/
theorem joinsApart_of_isPlanarTangle {m n : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ} {a b : ℝ}
    {Y : Set (ℝ × ℝ)} {M : PlanarMatching m n} (hY : IsPlanarTangle x y a b Y M 0) {ι : Type*}
    {label : Fin m ⊕ Fin n → ι} (hM : ∀ z, label (M.partner z) ≠ label z) :
    JoinsApart Y fun l => Canon.Skein.stripEnd x y a b '' (label ⁻¹' {l}) := by
  obtain ⟨K, O, rfl, hK, -, hd, -, -⟩ := hY.exists_pieces
  intro p hp
  obtain ⟨z, hz⟩ : ∃ z, p ∈ K z := by simpa using hp
  have hends : ∀ w, Canon.Skein.stripEnd x y a b w ∈
      ⋃ l, Canon.Skein.stripEnd x y a b '' (label ⁻¹' {l}) := fun w =>
    mem_iUnion.2 ⟨label w, w, rfl, rfl⟩
  have hp' : Canon.Skein.stripEnd x y a b (M.partner z) ∈ K z :=
    (hK z).2.2.2.1 ▸ (hK (M.partner z)).2.2.1
  refine ⟨label z, label (M.partner z), (hM z).symm, _, ⟨z, rfl, rfl⟩, _, ⟨_, rfl, rfl⟩, ?_⟩
  have hcomp : connectedComponentIn ((⋃ w, K w) ∪ ⋃ i, O i) p = K z := by
    refine connectedComponentIn_eq_of_isClosed (hK z).2.1.isPreconnected (hK z).1.isClosed
      (Z' := ⋃ w ∈ {w | w ≠ z ∧ w ≠ M.partner z}, K w)
      ((toFinite _).isClosed_biUnion fun w _ => (hK w).1.isClosed)
      (inter_eq_right.2 ((subset_iUnion K z).trans subset_union_left)) ?_ hz
    ext q
    simp only [mem_inter_iff, mem_union, mem_iUnion, IsEmpty.exists_iff, or_false, mem_sdiff,
      exists_prop, mem_ofPred_eq]
    constructor
    · rintro ⟨h, w, ⟨h1, h2⟩, hq⟩
      exact ⟨h, fun h' => disjoint_left.1 (hd z w h1 h2) h' hq⟩
    · rintro ⟨⟨w, hw⟩, h⟩
      refine ⟨⟨w, hw⟩, w, ⟨?_, ?_⟩, hw⟩
      · rintro rfl
        exact h hw
      · rintro rfl
        exact h ((hK z).2.2.2.1 ▸ hw)
  rw [hcomp]
  refine Subset.antisymm ?_ (pair_subset ⟨(hK z).2.2.1, hends z⟩ ⟨hp', hends _⟩)
  rintro q ⟨hq, hq'⟩
  obtain ⟨l, w, -, rfl⟩ := mem_iUnion.1 hq'
  exact ((hK z).2.2.2.2 _ hq).2 (w.rec (fun _ => Or.inl rfl) fun _ => Or.inr rfl)

end FurtherTheorems.GraphLikeBasis
