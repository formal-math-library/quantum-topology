import Canon.Lemmas.Surface.NielsenThurston

/-!
# Isotopies piece by piece

A diffeomorphism that is the identity outside finitely many disjoint connected open pieces is the
product of its parts in the pieces, so it is isotopic to the identity if these parts are.

## Main result

* `Published.Links.PseudoAnosov.smoothIsotopicThrough_one_of_pieces`
-/

noncomputable section

open Set Function Topology Surface
open scoped Manifold ContDiff

namespace Published.Links.PseudoAnosov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {ι : Type*} {s : Finset ι} {V C : ι → Set S}

/-- A diffeomorphism supported in finitely many disjoint connected open pieces, in each of which it
has a fixed point, maps each piece into itself. -/
theorem mapsTo_piece (hV : ∀ i, IsOpen (V i)) (hVc : ∀ i, IsPreconnected (V i))
    (hd : Pairwise (Disjoint on V)) (hCV : ∀ i, C i ⊆ V i) {g : S ≃ₜ S}
    (hgC : ∀ x, (∀ i ∈ s, x ∉ C i) → g x = x) (hfix : ∀ i, ∃ x ∈ V i, g x = x) (i : ι) :
    MapsTo g (V i) (V i) := by
  obtain ⟨x₀, hx₀, hgx₀⟩ := hfix i
  refine IsPreconnected.subset_left_of_subset_union ((hV i).preimage g.continuous)
    ((isOpen_iUnion fun j : {j // j ≠ i} => hV j).preimage g.continuous) ?_ ?_
    ⟨x₀, hx₀, (hgx₀.symm ▸ hx₀ : g x₀ ∈ V i)⟩ (hVc i)
  · refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨⟨j, hj⟩, hxj⟩ := mem_iUnion.1 hx'
    exact disjoint_left.1 (hd hj) hxj hx
  · intro x hx
    by_cases h : ∀ j ∈ s, g x ∉ C j
    · exact .inl ((g.injective (hgC _ h)).symm ▸ hx : g x ∈ V i)
    · push Not at h
      obtain ⟨j, -, hj⟩ := h
      by_cases hij : j = i
      · exact .inl (hij ▸ hCV j hj)
      · exact .inr (mem_iUnion.2 ⟨⟨j, hij⟩, hCV j hj⟩)

variable [IsManifold I ∞ S] {o : Manifold.Orientation I S} {P : Set S}

/-- The part in one piece of a diffeomorphism supported in finitely many pieces. -/
theorem exists_part (hV : ∀ i, IsOpen (V i)) (hVc : ∀ i, IsPreconnected (V i))
    (hd : Pairwise (Disjoint on V)) (hC : ∀ i, IsClosed (C i)) (hCV : ∀ i, C i ⊆ V i)
    {g : S ≃ₜ S} (hg : g ∈ orientationPreserving o) (hgP : ∀ p ∈ P, g p = p)
    (hgC : ∀ x, (∀ i ∈ s, x ∉ C i) → g x = x) (hfix : ∀ i, ∃ x ∈ V i, g x = x) (i : ι) :
    ∃ k ∈ orientationPreserving o ⊓ Homeomorph.preserving P, (∀ x ∈ V i, k x = g x) ∧
      (∀ x ∉ V i, k x = x) ∧ ∀ x ∉ C i, k x = x := by
  classical
  have hm := mapsTo_piece hV hVc hd hCV hgC hfix
  have hms := mapsTo_piece hV hVc hd hCV (g := g.symm)
    (fun x hx => by rw [Homeomorph.symm_apply_eq, hgC x hx])
    fun i => (hfix i).imp fun x hx => ⟨hx.1, by rw [Homeomorph.symm_apply_eq, hx.2]⟩
  let κ : (S ≃ₜ S) → S → S := fun g x => if x ∈ V i then g x else x
  have hin : ∀ (g : S ≃ₜ S) (x), x ∈ V i → κ g x = g x := fun g x hx => if_pos hx
  have hout : ∀ (g : S ≃ₜ S) (x), x ∉ V i → κ g x = x := fun g x hx => if_neg hx
  have hoff : ∀ (g : S ≃ₜ S), (∀ x, (∀ i ∈ s, x ∉ C i) → g x = x) → ∀ x ∉ C i, κ g x = x :=
    fun g hg x hx => by
      by_cases h : x ∈ V i
      · rw [hin g x h]
        refine hg x fun j _ hj => ?_
        by_cases hij : j = i
        · exact hx (hij ▸ hj)
        · exact disjoint_left.1 (hd hij) (hCV j hj) h
      · exact hout g x h
  have hgerm : ∀ (g : S ≃ₜ S), (∀ x, (∀ i ∈ s, x ∉ C i) → g x = x) → ∀ x,
      κ g =ᶠ[𝓝 x] g ∨ κ g =ᶠ[𝓝 x] id := fun g hg x => by
    by_cases h : x ∈ V i
    · exact .inl (Filter.mem_of_superset ((hV i).mem_nhds h) (hin g))
    · exact .inr (Filter.mem_of_superset ((hC i).isOpen_compl.mem_nhds fun h' => h (hCV i h'))
        (hoff g hg))
  have hgsC : ∀ x, (∀ i ∈ s, x ∉ C i) → g.symm x = x := fun x hx => by
    rw [Homeomorph.symm_apply_eq, hgC x hx]
  have hsm : ∀ (g : S ≃ₜ S), ContMDiff I I ∞ g → (∀ x, (∀ i ∈ s, x ∉ C i) → g x = x) →
      ContMDiff I I ∞ (κ g) := fun g hgs hg x =>
    (hgerm g hg x).elim (fun h => (hgs x).congr_of_eventuallyEq h)
      fun h => contMDiffAt_id.congr_of_eventuallyEq h
  have hinv : ∀ (g g' : S ≃ₜ S), (∀ x, g' (g x) = x) → MapsTo g (V i) (V i) →
      LeftInverse (κ g') (κ g) := fun g g' h hg x => by
    by_cases hx : x ∈ V i
    · rw [hin g x hx, hin g' _ (hg hx), h]
    · rw [hout g x hx, hout g' x hx]
  have h1 := hsm g hg.1 hgC
  have h2 := hsm g.symm hg.2.1 hgsC
  refine ⟨⟨⟨κ g, κ g.symm, hinv g g.symm g.symm_apply_apply (hm i),
    hinv g.symm g g.apply_symm_apply (hms i)⟩, h1.continuous, h2.continuous⟩,
    ⟨⟨h1, h2, fun x => ?_⟩, (image_congr fun p hp => ?_).trans (image_id P)⟩, hin g, hout g,
    hoff g hgC⟩
  · exact (hgerm g hgC x).elim (fun h => (hg.2.2 x).congr_of_eventuallyEq h.symm)
      fun h => (o.preservesAt_id x).congr_of_eventuallyEq h.symm
  · show κ g p = p
    by_cases hp' : p ∈ V i
    · rw [hin g p hp', hgP p hp]
    · exact hout g p hp'

/-- **Isotopies piece by piece.** A diffeomorphism supported in finitely many disjoint connected
open pieces, in each of which it has a fixed point, is isotopic to the identity if its parts in the
pieces are. -/
theorem smoothIsotopicThrough_one_of_pieces {G : Subgroup (S ≃ₜ S)} (hV : ∀ i, IsOpen (V i))
    (hVc : ∀ i, IsPreconnected (V i)) (hd : Pairwise (Disjoint on V)) (hC : ∀ i, IsClosed (C i))
    (hCV : ∀ i, C i ⊆ V i) {g : S ≃ₜ S} (hg : g ∈ orientationPreserving o)
    (hgP : ∀ p ∈ P, g p = p) (hgC : ∀ x, (∀ i ∈ s, x ∉ C i) → g x = x)
    (hfix : ∀ i, ∃ x ∈ V i, g x = x)
    (hloc : ∀ i ∈ s, ∀ k ∈ orientationPreserving o ⊓ Homeomorph.preserving P,
      (∀ x ∈ V i, k x = g x) → (∀ x ∉ C i, k x = x) → SmoothIsotopicThrough I G k 1) :
    SmoothIsotopicThrough I G g 1 := by
  classical
  induction s using Finset.induction_on generalizing g with
  | empty =>
    obtain rfl : g = 1 := Homeomorph.ext fun x => hgC x (by simp)
    exact .refl (one_mem _) contMDiff_id
  | insert i s his ih =>
    obtain ⟨k, hk, hkV, hkV', hkC⟩ := exists_part (P := P) hV hVc hd hC hCV hg hgP hgC hfix i
    have hm := mapsTo_piece hV hVc hd hCV hgC hfix
    have hms := mapsTo_piece hV hVc hd hCV (g := g.symm)
      (fun x hx => by rw [Homeomorph.symm_apply_eq, hgC x hx])
      fun i => (hfix i).imp fun x hx => ⟨hx.1, by rw [Homeomorph.symm_apply_eq, hx.2]⟩
    -- what is left
    have hin : ∀ x ∈ V i, (k⁻¹ * g) x = x := fun x hx => by
      show k.symm (g x) = x
      rw [Homeomorph.symm_apply_eq, hkV x hx]
    have hout : ∀ x ∉ V i, (k⁻¹ * g) x = g x := fun x hx => by
      show k.symm (g x) = g x
      rw [Homeomorph.symm_apply_eq, hkV' _ fun h => hx (by simpa using hms i h)]
    have h1 := ih (g := k⁻¹ * g) (mul_mem (inv_mem hk.1) hg) (fun p hp => ?_) (fun x hx => ?_)
      (fun j => ?_) fun j hj k' hk' hk'V hk'C => ?_
    · have h2 := (hloc i (Finset.mem_insert_self i s) k hk hkV hkC).mul h1
      rwa [mul_inv_cancel_left, one_mul] at h2
    · by_cases hpi : p ∈ V i
      · exact hin p hpi
      · rw [hout p hpi, hgP p hp]
    · by_cases hxi : x ∈ V i
      · exact hin x hxi
      · rw [hout x hxi]
        refine hgC x fun j hj hxj => ?_
        obtain rfl | hj := Finset.mem_insert.1 hj
        · exact hxi (hCV _ hxj)
        · exact hx j hj hxj
    · obtain ⟨x, hx, hgx⟩ := hfix j
      refine ⟨x, hx, ?_⟩
      by_cases hxi : x ∈ V i
      · exact hin x hxi
      · rw [hout x hxi, hgx]
    · refine hloc j (Finset.mem_insert_of_mem hj) k' hk' (fun x hx => ?_) hk'C
      rw [hk'V x hx, hout x fun h => disjoint_left.1 (hd fun h' : i = j => his (h' ▸ hj)) h hx]

end Published.Links.PseudoAnosov
