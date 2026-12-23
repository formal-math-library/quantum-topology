/-
The type of a staircase over a surface.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.SurfaceDomain
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.StairsCovering

/-!
# The type of a staircase

The closed staircase is a closed surface.  The staircase over a compact surface in a closed one is a
domain in it, and outside lies one copy of what lies outside of the compact surface.

## Main result

* `InstantonKnot.exists_isOfType_stairs`: the type of a staircase, and its boundary.
-/

open Function Set Topology AlgebraicTopology Surface

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {g h n k : ℕ} {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
  {e : Fin n → C(Circle, T)} {j : T → S} {b : Circle × ℝ → S}

/-- **The type of a staircase.**  Its lowest floor is a compact part of a closed surface. -/
theorem exists_isOfType_stairs (hS : IsOfType S g 0 0) (hT : IsOfType T h n 0)
    (he : ∀ i, IsEmbedding (e i)) (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    (hbd : TopManifold.boundary 2 T = ⋃ i, range (e i)) (hj : IsEmbedding j)
    (hb : IsOpenEmbedding b) (hbj : range b ⊆ j '' (TopManifold.boundary 2 T)ᶜ)
    (hc : IsConnected (range fun z => b (z, 0))ᶜ) (hk : 0 < k) :
    ∃ g' : ℕ, IsOfType (stairs k b (range j)) g' n 0 ∧
      (g' : ℤ) = h + (k - 1) * (g - 1) ∧
      Subtype.val '' TopManifold.boundary 2 (stairs k b (range j)) =
        (fun x => (x, 1)) '' (j '' TopManifold.boundary 2 T) := by
  have := hS.t2Space
  have := hS.compactSpace
  have := hT.compactSpace
  have := hT.connectedSpace
  have hA : IsClosed (range j) := (isCompact_range hj.continuous).isClosed
  have hcon : IsConnected (range j) := isConnected_range hj.continuous
  have hbA : range b ⊆ range j := hbj.trans (image_subset_range _ _)
  obtain ⟨hint, hfr, hreg⟩ := frontier_range_of_isEmbedding hS hT hj
  -- what lies outside of the compact surface
  obtain ⟨h', hh', -, hχ⟩ := exists_isOfType_of_frontier hS hA hcon hreg
    (γ := fun i => j ∘ e i) (fun i => hj.comp (he i))
    (fun i l hil => by
      simpa only [range_comp] using disjoint_image_of_injective hj.injective (hd hil))
    (by simp only [hfr, hbd, image_iUnion, range_comp])
  obtain rfl : h' = h := hh'.genus_unique (hT.of_homeomorph hj.toHomeomorph)
  -- the staircase in the closed staircase
  obtain ⟨g₁, hE, hg₁⟩ := exists_isOfType_stairs_univ hS hb hc hk
  have hsub : stairs k b (range j) ⊆ stairs k b univ := fun p hp => ⟨hp.1, Or.inl trivial⟩
  let D : Set (stairs k b univ) := Subtype.val ⁻¹' stairs k b (range j)
  have hD : IsClosed D := (isClosed_stairs hb hA hbA hk).preimage continuous_subtype_val
  have hvD : Subtype.val '' D = stairs k b (range j) := by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]
  have hDcon : IsConnected D := by
    have := isConnected_stairs hb hcon hbA hc hk
    rw [← hvD] at this
    exact ⟨this.nonempty.of_image, IsEmbedding.subtypeVal.isInducing.isPreconnected_image.1
      this.isPreconnected⟩
  -- the outside, in the lowest floor
  let R : Set S := closure (range j)ᶜ
  have hR : ∀ x ∈ R, x ∉ range b := fun x hx hxb => by
    have := hint.superset (hbj hxb)
    rw [interior_eq_compl_closure_compl] at this
    exact this hx
  let σ : R → stairs k b univ := fun x =>
    ⟨(x.1, 1), mem_stairs_univ.2 (by rw [one_pow, wind_of_notMem (hR x x.2)])⟩
  have hσc : Continuous σ := by fun_prop
  have : CompactSpace R := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have hσ : IsClosedEmbedding σ := hσc.isClosedEmbedding fun x y hxy =>
    Subtype.ext (congrArg (fun p => p.1.1) hxy)
  have hDσ : ∀ x, σ x ∈ D ↔ x.1 ∈ range j := fun x =>
    ⟨fun hx => hx.2.resolve_right fun h1 => h1 rfl, fun hx => ⟨(σ x).2.1, Or.inl hx⟩⟩
  have hDc : closure Dᶜ = range σ := by
    refine (closure_minimal (fun p hp => ?_) hσ.isClosed_range).antisymm ?_
    · have h1 : p.1.1 ∉ range j := fun h1 => hp ⟨p.2.1, Or.inl h1⟩
      have h2 : p.1.2 = 1 := not_not.1 fun h2 => hp ⟨p.2.1, Or.inr h2⟩
      exact ⟨⟨p.1.1, subset_closure h1⟩, Subtype.ext (Prod.ext rfl h2.symm)⟩
    · have h1 : Dense {x : R | x.1 ∉ range j} := Subtype.dense_iff.2 <| closure_mono fun x hx =>
        ⟨⟨x, subset_closure hx⟩, hx, rfl⟩
      refine (hσc.range_subset_closure_image_dense h1).trans (closure_mono ?_)
      rintro _ ⟨x, hx, rfl⟩
      exact fun hxD => hx ((hDσ x).1 hxD)
  have hDf : Subtype.val '' frontier D = (fun x => (x, 1)) '' frontier (range j) := by
    rw [← frontier_compl D, hD.isOpen_compl.frontier_eq, hDc, ← frontier_compl (range j),
      hA.isOpen_compl.frontier_eq]
    ext p
    constructor
    · rintro ⟨_, ⟨⟨x, rfl⟩, hx⟩, rfl⟩
      exact ⟨x.1, ⟨x.2, fun h => hx fun h' => h ((hDσ x).1 h')⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      exact ⟨σ ⟨x, hx⟩, ⟨mem_range_self _, fun h => h ((hDσ ⟨x, hx⟩).2 (not_not.1 hx'))⟩, rfl⟩
  have hDreg : closure (interior D) = D := by
    obtain ⟨G, _, _, -, hcov⟩ := exists_isQuotientCoveringMap_stairs_univ hb hk
    refine (closure_minimal interior_subset hD).antisymm fun p hp => ?_
    by_cases h1 : p.1.1 ∈ range j
    · have h2 : (fun p : stairs k b univ => p.1.1) ⁻¹' range j ⊆ D := fun q hq =>
        ⟨q.2.1, Or.inl hq⟩
      refine closure_mono (interior_mono h2) ?_
      rw [← hcov.isOpenQuotientMap.isOpenMap.preimage_interior_eq_interior_preimage
        hcov.continuous, ← hcov.isOpenQuotientMap.isOpenMap.preimage_closure_eq_closure_preimage
        hcov.continuous, hreg]
      exact h1
    · exact subset_closure (mem_interior.2 ⟨{q | q.1.2 ≠ 1}, fun q hq => ⟨q.2.1, Or.inr hq⟩,
        isOpen_ne.preimage (by fun_prop), hp.2.resolve_left h1⟩)
  have hjR : ∀ i z, j (e i z) ∈ R := fun i z => by
    have h1 : j (e i z) ∈ frontier (range j)ᶜ := by
      rw [frontier_compl, hfr, hbd]
      exact mem_image_of_mem _ (mem_iUnion_of_mem i (mem_range_self z))
    exact frontier_subset_closure h1
  obtain ⟨g', hg', hbd', hχ'⟩ := exists_isOfType_of_frontier hE hD hDcon hDreg
    (γ := fun i => σ ∘ codRestrict (j ∘ e i) R (hjR i))
    (fun i => hσ.isEmbedding.comp ((hj.comp (he i)).codRestrict R _))
    (fun i l hil => disjoint_left.2 <| by
      rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
      exact disjoint_left.1 (hd hil) ⟨z, rfl⟩
        ⟨w, hj.injective (congrArg Subtype.val (hσ.injective hw))⟩)
    (Subtype.val_injective.image_injective <| by
      simp only [hDf, hfr, hbd, image_iUnion, ← range_comp]
      rfl)
  let u : D ≃ₜ stairs k b (range j) :=
    (IsEmbedding.subtypeVal.homeomorphImage D).trans (.setCongr hvD)
  have hu := hg'.of_homeomorph u
  refine ⟨g', hu, ?_, ?_⟩
  · rw [← eulerCharacteristic_eq_of_homeomorph
      (hσ.isEmbedding.toHomeomorph.trans (.setCongr hDc.symm)), hχ] at hχ'
    linarith
  · have h1 : TopManifold.boundary 2 (stairs k b (range j)) = u '' TopManifold.boundary 2 D := by
      rw [hu.topManifold_boundary_eq_setOf_not_isPlanarAt,
        hg'.topManifold_boundary_eq_setOf_not_isPlanarAt]
      ext q
      obtain ⟨y, rfl⟩ := u.surjective q
      rw [u.injective.mem_set_image]
      exact not_congr (isPlanarAt_homeomorph_iff u)
    rw [h1, ← hfr, ← hDf, ← hbd', image_image, image_image]
    rfl

end FurtherProofs.InstantonKnot
