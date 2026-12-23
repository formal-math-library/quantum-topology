/-
The pieces of a surface cut along disjoint curves: their number and their types.
-/
import Canon.Lemmas.FurtherTheory.CutPieces.Minimal
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Basic
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.PlaneCylinderType
import Canon.Surface.Basic.Witnesses.TypeUnique

/-!
# Counting the pieces of a cut surface

Finitely many disjoint curves cut a surface of genus `g` with `n` boundary circles into open
surfaces.  The numbers of their ends add up to twice the number of curves plus `n`, and the numbers
`1 - h`, where `h` is the genus, to `1 - g` plus the number of curves.  This is known for closed
surfaces.  A surface with boundary is a closed one cut along `n` more curves, without `n` discs.

## Main result

* `FurtherTheorems.MaximalMarkings.IsCutSystem.exists_pieces`
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings Topology Function
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A compact surface with boundary lies in a closed one, its interior being what is outside the
closed discs whose insides are missing. -/
theorem exists_closedModel (hE : Module.finrank ℝ E = 2) {g n : ℕ} (hS : IsOfType S g n 0) :
    ∃ (D : Fin n → EuclideanSpace ℝ (Fin 2) → standard g) (f : S → standard g),
      (∀ j, IsOpenEmbedding (D j)) ∧
      Pairwise (fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1)) ∧
      IsEmbedding f ∧ range f = (⋃ j, D j '' ball 0 1)ᶜ ∧
      ∀ x, x ∉ I.boundary S ↔ f x ∈ (⋃ j, D j '' closedBall 0 1)ᶜ := by
  obtain ⟨D, P, hD, hdisj, hDP, hcard, ⟨e⟩⟩ := hS
  obtain rfl := Finset.card_eq_zero.1 hcard
  refine ⟨D, fun x => (e x : standard g), hD, hdisj, IsEmbedding.subtypeVal.comp e.isEmbedding, ?_,
    fun x => ?_⟩
  · rw [show (fun x => (e x : standard g)) = Subtype.val ∘ e from rfl, range_comp,
      e.surjective.range_eq, image_univ, Subtype.range_coe]
    simp
  · have h1 : x ∉ I.boundary S ↔ IsPlanarAt x := by
      rw [← mem_compl_iff, ModelWithCorners.compl_boundary, interior_eq_setOf_isPlanarAt I hE]
      rfl
    have hT : T2Space (standard g) := inferInstance
    have hM : ∀ x : standard g, IsPlanarAt x := fun x => StandardModel.exists_chart g x
    have h2 := isPlanarAt_compl_discs_iff D _ hM (fun j => (hD j).continuous)
      (Finset.finite_toSet ∅) (e x)
    rw [h1, ← isPlanarAt_homeomorph_iff e, h2]
    simp

/-- The image of the unit circle under an embedding of the plane is a simple closed curve. -/
theorem isSimpleClosedCurve_image_sphere {Y : Type*} [TopologicalSpace Y]
    {D : EuclideanSpace ℝ (Fin 2) → Y} (hD : IsEmbedding D) :
    IsSimpleClosedCurve (D '' sphere 0 1) := by
  let L := Complex.orthonormalBasisOneI.repr
  refine ⟨fun z : Circle => D (L z), hD.comp (L.toHomeomorph.isEmbedding.comp
    IsEmbedding.subtypeVal), ?_⟩
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨L z, by simp [z.norm_coe], rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨⟨L.symm x, mem_sphere_zero_iff_norm.2 ?_⟩, congrArg D (L.apply_symm_apply x)⟩
    rw [LinearIsometryEquiv.norm_map]
    simpa using hx

variable [IsManifold I ∞ S]

/-- **The pieces of a cut surface.**  Finitely many disjoint curves cut a compact surface of genus
`g` with `n` boundary circles into finitely many open surfaces of types `(h j, 0, k j)`.  The
numbers `k j` of ends add up to `n` plus twice the number of curves, and the numbers `1 - h j` to
`1 - g` plus the number of curves. -/
theorem IsCutSystem.exists_pieces (X : ESurface I S) {C : Set (Set S)} {P : Set S}
    (hC : IsCutSystem I C P) {g n : ℕ} (hS : IsOfType S g n 0) :
    ∃ (J : Type) (_ : Fintype J) (U : J → Set S) (h k : J → ℕ), Injective U ∧
      (∀ V, IsCutComponent I C V ↔ ∃ j, U j = V) ∧ (∀ j, IsOfType (U j) (h j) 0 (k j)) ∧
      ∑ j, k j = 2 * C.ncard + n ∧ ∑ j, (1 - h j : ℤ) = 1 - g + C.ncard := by
  classical
  have := X.t2Space
  have hCf : Finite C := hC.finite
  have hT : IsOfType (standard g) g 0 0 := isOfType_of_homeomorph_standard (Homeomorph.refl _)
  obtain ⟨D, f, hD, hdisj, hf, hfr, hfb⟩ := exists_closedModel (I := I) X.finrank_eq_two hS
  have hsb : ∀ j, D j '' sphere 0 1 ⊆ D j '' closedBall 0 1 := fun j =>
    image_mono sphere_subset_closedBall
  have hbb : ∀ j, D j '' ball 0 1 ⊆ D j '' closedBall 0 1 := fun j =>
    image_mono ball_subset_closedBall
  -- the curves and the boundary circles in the closed surface
  let c : C ⊕ Fin n → Set (standard g) := Sum.elim (fun c => f '' c) fun j => D j '' sphere 0 1
  have hcC : ∀ c ∈ C, ∀ j, Disjoint (f '' c) (D j '' closedBall 0 1) := fun c hc j => by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ hxj
    exact (hfb x).1 (disjoint_left.1 (hC.disjoint_boundary c hc) hx) (mem_iUnion.2 ⟨j, hxj⟩)
  have hc : ∀ i, IsSimpleClosedCurve (c i) := by
    rintro (⟨c, hc⟩ | j)
    · obtain ⟨γ, hγ, rfl⟩ := hC.isSimpleClosedCurve c hc
      exact ⟨f ∘ γ, hf.comp hγ, range_comp f γ⟩
    · exact isSimpleClosedCurve_image_sphere (hD j).isEmbedding
  have hcd : Pairwise (Disjoint on c) := by
    rintro (⟨c, hc⟩ | i) (⟨d, hd⟩ | j) hij
    · exact (disjoint_image_iff hf.injective).2
        (hC.pairwise_disjoint hc hd fun e => hij (by simp [e]))
    · exact (hcC c hc j).mono_right (hsb j)
    · exact ((hcC d hd i).mono_right (hsb i)).symm
    · exact (hdisj fun e => hij (by simp [e])).mono (hsb i) (hsb j)
  obtain ⟨b, hb, hbd, hbc⟩ := CutPieces.exists_annuli hT hc hcd
  obtain ⟨J, hJ, K, h, k, hK, hKd, hKu, hKt, hsum, hχ⟩ := CutPieces.exists_pieces hT hb hbd
  simp only [hbc] at hKu
  have hKc : ∀ j, IsConnected (K j) := fun j =>
    isConnected_iff_connectedSpace.2 (hKt j).connectedSpace
  have hKK : ∀ {i j x}, x ∈ K i → x ∈ K j → i = j := fun {i j x} hi hj => by
    by_contra h
    exact disjoint_left.1 (hKd h) hi hj
  have hKcs : ∀ j i, Disjoint (K j) (c i) := fun j i => disjoint_left.2 fun x hx hxi =>
    (hKu.le (mem_iUnion.2 ⟨j, hx⟩) : x ∈ (⋃ i, c i)ᶜ) (mem_iUnion.2 ⟨i, hxi⟩)
  -- the discs are pieces
  have hdisc : ∀ i, ∃ j, K j = D i '' ball 0 1 := fun i => by
    have hB : IsConnected (D i '' ball 0 1) :=
      (isConnected_ball one_pos).image _ (hD i).continuous.continuousOn
    obtain ⟨j, hj⟩ := CutPieces.exists_subset_of_isPreconnected hK hKd hB (by
      rw [hKu, subset_compl_iff_disjoint_right, disjoint_iUnion_right]
      rintro (⟨c, hc⟩ | j)
      · exact ((hcC c hc i).mono_right (hbb i)).symm
      · by_cases hij : i = j
        · subst hij
          exact (disjoint_image_iff (hD i).injective).2 sphere_disjoint_ball.symm
        · exact (hdisj hij).mono (hbb i) (hsb j))
    refine ⟨j, subset_antisymm ?_ hj⟩
    refine IsPreconnected.subset_left_of_subset_union ((hD i).isOpenMap _ isOpen_ball)
      (((isCompact_closedBall 0 1).image (hD i).continuous).isClosed.isOpen_compl)
      (disjoint_compl_right.mono_left (hbb i)) (fun x hx => ?_) ?_ (hKc j).isPreconnected
    · by_contra hn
      rw [mem_union, not_or, notMem_compl_iff] at hn
      obtain ⟨u, hu, rfl⟩ := hn.2
      refine disjoint_left.1 (hKcs j (.inr i)) hx ⟨u, ?_, rfl⟩
      exact mem_sphere.2 (hu.antisymm (not_lt.1 fun h => hn.1 ⟨u, h, rfl⟩))
    · exact hB.nonempty.mono fun x hx => ⟨hj hx, hx⟩
  choose d hd using hdisc
  have hdinj : Injective d := fun i j hij => by
    by_contra hne
    obtain ⟨x, hx⟩ := (hKc (d i)).nonempty
    exact disjoint_left.1 (hdisj hne) (hbb i (hd i ▸ hx)) (hbb j (hd j ▸ hij ▸ hx))
  have htd : ∀ i, h (d i) = 0 ∧ k (d i) = 1 := fun i => by
    have h1 : IsOfType (K (d i)) 0 0 1 := isOfType_plane.of_homeomorph
      (Homeomorph.unitBall.trans (((hD i).isEmbedding.homeomorphImage _).trans
        (Homeomorph.setCongr (hd i).symm)))
    obtain ⟨h2, -, h3⟩ := (hKt (d i)).type_unique h1
    exact ⟨h2, h3⟩
  -- the other pieces lie in the surface
  have hout : ∀ j ∉ range d, K j ⊆ (⋃ i, D i '' closedBall 0 1)ᶜ := fun j hj x hx hxu => by
    obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hxu
    rcases (mem_closedBall.1 hu).lt_or_eq with h | h
    · exact hj ⟨i, hKK (hd i ▸ ⟨u, h, rfl⟩) hx⟩
    · exact disjoint_left.1 (hKcs j (.inr i)) hx ⟨u, h, rfl⟩
  have hfU : ∀ j ∉ range d, f '' (f ⁻¹' K j) = K j := fun j hj =>
    image_preimage_eq_of_subset fun x hx => hfr ▸ fun hxb => hout j hj hx
      (iUnion_mono hbb hxb)
  have hUreg : ∀ j ∉ range d, f ⁻¹' K j ⊆ region I C := fun j hj x hx =>
    mem_region.2 ⟨(hfb x).2 (hout j hj hx), fun c hc hxc =>
      disjoint_left.1 (hKcs j (.inl ⟨c, hc⟩)) hx ⟨x, hxc, rfl⟩⟩
  have hUc : ∀ j ∉ range d, IsConnected (f ⁻¹' K j) := fun j hj => by
    refine ⟨?_, hf.isInducing.isPreconnected_image.1 ((hfU j hj).symm ▸ (hKc j).isPreconnected)⟩
    exact image_nonempty.1 ((hfU j hj).symm ▸ (hKc j).nonempty)
  have hcomp : ∀ V, IsCutComponent I C V → ∃ j ∉ range d, f ⁻¹' K j = V := fun V hV => by
    have hVr := subset_region hV
    have hVo : ∀ x ∈ V, f x ∈ (⋃ i, D i '' closedBall 0 1)ᶜ := fun x hx =>
      (hfb x).1 (mem_region.1 (hVr hx)).1
    have hVc := isConnected_of_isCutComponent hV
    obtain ⟨j, hj⟩ := CutPieces.exists_subset_of_isPreconnected hK hKd
      (hVc.image f hf.continuous.continuousOn) (by
        rw [hKu]
        rintro _ ⟨x, hx, rfl⟩ hxu
        obtain ⟨⟨c, hc⟩ | i, hxi⟩ := mem_iUnion.1 hxu
        · exact (mem_region.1 (hVr hx)).2 c hc ((hf.injective.mem_set_image).1 hxi)
        · exact hVo x hx (mem_iUnion.2 ⟨i, hsb i hxi⟩))
    have hjd : j ∉ range d := by
      rintro ⟨i, rfl⟩
      obtain ⟨x, hx⟩ := hVc.nonempty
      exact hVo x hx (mem_iUnion.2 ⟨i, hbb i (hd i ▸ hj (mem_image_of_mem f hx))⟩)
    refine ⟨j, hjd, subset_antisymm ?_ (image_subset_iff.1 hj)⟩
    refine subset_of_isPreconnected hV (hUc j hjd).isPreconnected (hUreg j hjd) ?_
    exact hVc.nonempty.mono fun x hx => ⟨hj (mem_image_of_mem f hx), hx⟩
  refine ⟨{j // j ∉ range d}, inferInstance, fun j => f ⁻¹' K j, fun j => h j, fun j => k j,
    fun i j hij => ?_, fun V => ⟨fun hV => ?_, ?_⟩, fun j => ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := (hUc i i.2).nonempty
    exact Subtype.ext (hKK hx (hij.le hx))
  · obtain ⟨j, hj, rfl⟩ := hcomp V hV
    exact ⟨⟨j, hj⟩, rfl⟩
  · rintro ⟨j, rfl⟩
    obtain ⟨x, hx⟩ := (hUc j j.2).nonempty
    have hV : IsCutComponent I C (connectedComponentIn (region I C) x) := ⟨x, hUreg j j.2 hx, rfl⟩
    obtain ⟨i, -, hi⟩ := hcomp _ hV
    have hxi : f x ∈ K i := hi.ge (mem_connectedComponentIn (hUreg j j.2 hx))
    obtain rfl := hKK hxi hx
    exact (congrArg (IsCutComponent I C) hi).mpr hV
  · exact (hKt j).of_homeomorph
      ((hf.homeomorphImage _).trans (Homeomorph.setCongr (hfU j j.2))).symm
  · have h1 : ∑ i : {j // j ∈ range d}, k i = n := by
      rw [← (Equiv.ofInjective d hdinj).sum_comp]
      simp [htd]
    have h2 : ∑ i : {j // j ∈ range d}, k i + ∑ i : {j // j ∉ range d}, k i =
        2 * Nat.card (C ⊕ Fin n) := by
      rw [← hsum]
      convert Fintype.sum_subtype_add_sum_subtype (· ∈ range d) k
    rw [h1, Nat.card_sum, Nat.card_coe_set_eq, Nat.card_fin] at h2
    change ∑ i : {j // j ∉ range d}, k i = _
    omega
  · have h1 : ∑ i : {j // j ∈ range d}, (1 - h i : ℤ) = n := by
      rw [← (Equiv.ofInjective d hdinj).sum_comp]
      simp [htd]
    have h2 : ∑ i : {j // j ∈ range d}, (1 - h i : ℤ) + ∑ i : {j // j ∉ range d}, (1 - h i : ℤ) =
        1 - g + Nat.card (C ⊕ Fin n) := by
      rw [← hχ]
      convert Fintype.sum_subtype_add_sum_subtype (· ∈ range d) fun j => (1 - h j : ℤ)
    rw [h1, Nat.card_sum, Nat.card_coe_set_eq, Nat.card_fin] at h2
    push_cast at h2
    change ∑ i : {j // j ∉ range d}, (1 - h i : ℤ) = _
    linarith

end FurtherTheorems.MaximalMarkings
