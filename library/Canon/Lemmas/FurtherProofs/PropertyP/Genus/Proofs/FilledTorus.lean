/-
Spaces in which an odd torus is filled in again.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.FilledEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TorusRemoval
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CutOut
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HoledHalf

/-!
# Numbers of a space without an odd torus

A twisted space is another one without odd tori, and near its ends at these tori it is the product
of a torus and the plane without points.  Then the numbers of both spaces agree up to a sign, if
the insertions are away from the tori.  Such torus ends can be filled if there are others.

## Main definition

* `FurtherProofs.PropertyP.IsTorusExit ψ`: the product of a torus and a plane with holes goes out
  along torus ends.

## Main results

* `FurtherProofs.PropertyP.exists_number_eq_of_range_eq`: the numbers of both spaces.
* `FurtherProofs.PropertyP.TwistedSpace.exists_filledTorus`: the torus ends are filled.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- A map is a rotation if it respects the frames near a point. -/
theorem Piece.isRotationAt_of_eventuallyEq {G : Type} [Group G] {q : G → ℍ[ℝ]}
    {X Y : Piece G q} {f f' : X → Y} {x : X} (h : f =ᶠ[𝓝 x] f')
    (h' : ∀ i, mfderiv (𝓡 4) (𝓡 4) f' x (X.frame i x) = Y.frame i (f' x)) : IsRotationAt f x := by
  refine ⟨1, one_mem _, fun i => ?_⟩
  rw [h.mfderiv_eq, h.self_of_nhds]
  exact (h' i).trans (by simp [Matrix.one_apply])

variable {X Y : TwistedSpace} {F : X.toPiece → Y.toPiece} {m : Fin 2 → ℤ} {Z : PuncturedPlane 1}
  {φ : (torusHalf (.whole 1) m).toPiece → Y.toPiece} {ψ : (torusHalf Z m).toPiece → X.toPiece}

/-- **The numbers of a space without odd tori** are those of the whole space, up to a sign. -/
theorem exists_number_eq_of_range_eq (hX : X.IsConnected) (hY : Y.IsConnected)
    (hF : Piece.IsPart F) (hφ : Piece.IsPart φ)
    (hφc : Piece.CarriesField φ (fun _ => unitI) Y.complexField)
    (hφK : IsCompact (closure (range φ))) (hψ : Piece.IsPart ψ)
    (hψF : ∀ x, F (ψ x) = φ (torusFill Z m x)) (hr : range F = (φ '' (range (torusFill Z m))ᶜ)ᶜ)
    {C : Set X.toPiece} (hC : IsCompact C)
    (hFC : ∀ x ∉ C, F x ∉ closure (range φ) → Piece.IsRotationAt F x) {r : ℝ}
    (hψr : ∀ x, r < (torusHalf Z m).time x → Piece.IsRotationAt ψ x) :
    ∃ ε : ℤˣ, ∀ (a : List (Place X.toPiece)) a', IsSeparated a →
      List.Forall₂ (Place.IsImage F) a a' → (∀ p ∈ a', Disjoint p.zeros (closure (range φ))) →
      number X a = ε * number Y a' := by
  obtain ⟨L, l, hL⟩ := Y.exists_isComplement_torusHalf hφ hφc
  have hg := isNeckPart_torusFill Z m
  set g := torusFill Z m
  obtain ⟨Y', i, k, hu⟩ := L.exists_isUnion (torusHalf Z m) le_rfl
  have hY' := hL.isConnected_torusHalf hφ hu hY
  obtain ⟨ψ', hψ', -, hψr', hψk, hψi, ε, hε⟩ := hL.exists_isPart_right hφ hu hg.isPart
    hg.neckTime_eq hg.apply_neck hg.exists_matrix hg.complexField_eq isInvariant_number hY hY'
    fun X' i' k' h' hX' => exists_forall_number_torusHalf_eq h' hu hX' hY'
  obtain ⟨σ, hσ⟩ := hu.exists_isLongNeck
  have : Nonempty Y'.toPiece := ⟨k ((torusHalf Z m).neck (1, slicePoint 1 0))⟩
  -- the map to the union
  obtain ⟨v, hv, hvψ⟩ := (Piece.isPartOn_univ.2 hψ').exists_inverse
  rw [image_univ] at hv
  have hrr : range F = range ψ' := hr.trans hψr'.symm
  have hH : Piece.IsPart fun x => v (F x) := Piece.isPartOn_univ.1
    (hv.comp (Piece.isPartOn_univ.2 hF) fun x _ => hrr.subset ⟨x, rfl⟩)
  have hψH (x) : ψ' (v (F x)) = F x := by
    obtain ⟨y, hy⟩ := hrr.subset ⟨x, rfl⟩
    rw [← hy, hvψ y trivial]
  have hψF' : (ψ' ∘ fun x => v (F x)) = F := funext hψH
  have hHs : Surjective fun x => v (F x) := fun y => by
    obtain ⟨x, hx⟩ := hrr.superset ⟨y, rfl⟩
    exact ⟨x, hψ'.injective ((hψH x).trans hx)⟩
  -- the frames near the torus end
  set ρ := max r 1
  have hK := (torusHalf Z m).isCompact_le ρ
  set O := φ '' ({x | (torusHalf (.whole 1) m).neckTime x < 1 / 4} \
    g '' {x | (torusHalf Z m).time x ≤ ρ ∧ (torusHalf Z m).neckTime x ≤ ρ})
  have hO : IsOpen O := hφ.isOpenEmbedding.isOpenMap _ ((isOpen_lt
    (torusHalf (.whole 1) m).isNeckTimeFunction.contMDiff.continuous continuous_const).sdiff
      (hK.image hg.isPart.contMDiff.continuous).isClosed)
  have hOF : closure (range φ) \ O ⊆ range F := fun y hy => by
    rw [hr]
    rintro ⟨w, hw, rfl⟩
    refine hy.2 ⟨w, ⟨?_, fun ⟨x, _, hx⟩ => hw ⟨x, hx⟩⟩, rfl⟩
    show (torusHalf (.whole 1) m).neckTime w < 1 / 4
    by_contra! h
    exact hw (hg.mem_range (by linarith))
  have h1 (x) (hx : F x ∈ O) : Piece.IsRotationAt (X := X.toPiece) (Y := Y'.toPiece)
      (fun x => v (F x)) x := by
    obtain ⟨w, ⟨hw, hwK⟩, hwx⟩ := hx
    obtain ⟨p, rfl⟩ : w ∈ range g := by
      by_contra h
      exact hr.subset ⟨x, rfl⟩ ⟨w, h, hwx⟩
    have h3 : (torusHalf Z m).neckTime p < 1 / 4 := (hg.neckTime_eq p).symm.trans_lt hw
    have h4 : r < (torusHalf Z m).time p := by
      by_contra! h
      exact hwK ⟨p, ⟨h.trans (le_max_left _ _), by linarith [le_max_right r 1]⟩, rfl⟩
    obtain rfl : ψ p = x := hF.injective ((hψF p).trans hwx)
    refine Piece.IsRotationAt.of_comp hH hψ (Piece.isRotationAt_of_eventuallyEq ?_
      (hσ.right.identification.mfderiv_eq p (hσ.right.source_eq.superset ?_))) (hψr p h4)
    · filter_upwards [(isOpen_lt (torusHalf Z m).isNeckTimeFunction.contMDiff.continuous
        continuous_const).mem_nhds h3] with q hq
      refine hψ'.injective ((hψH _).trans ((hψF q).trans (hψk q ?_).symm))
      exact lt_trans hq (by norm_num)
    · show (torusHalf Z m).neckTime p < 2 * 1
      linarith
  have h2 (x) (hx : Piece.IsRotationAt F x) (hx' : F x ∉ closure (range φ)) :
      Piece.IsRotationAt (X := X.toPiece) (Y := Y'.toPiece) (fun x => v (F x)) x := by
    obtain ⟨z, hz⟩ := hL.compl_subset fun h => hx' (subset_closure h)
    have h3 : ψ' (i z) = l z := hψi z fun h => hx' (hz ▸ subset_closure h)
    have h4 : v (F x) = i z := hψ'.injective ((hψH x).trans (hz.symm.trans h3.symm))
    have h5 : Piece.IsRotationAt ψ' (i z) := by
      have h6 : z ∈ i.source := hσ.left.source_eq.superset (by
        show L.neckTime z < 2 * 1
        rw [hL.neckTime_eq z fun h => hx' (hz ▸ subset_closure h)]
        norm_num)
      refine (Piece.isRotationAt_comp_iff ((hψ'.contMDiff _).mdifferentiableAt (by simp))
        ((hσ.left.identification.contMDiffOn.contMDiffAt
          (i.open_source.mem_nhds h6)).mdifferentiableAt (by simp))
        (hσ.left.identification.mfderiv_eq z h6)).1 (Piece.isRotationAt_of_eventuallyEq ?_
          fun m => hL.mfderiv_frame m z fun h => hx' (hz ▸ subset_closure h))
      filter_upwards [(isClosed_closure.isOpen_compl.preimage
        hL.isPart.contMDiff.continuous).mem_nhds (x := z) fun h => hx' (hz ▸ h)] with w hw
      exact hψi w fun h => hw (subset_closure h)
    exact Piece.IsRotationAt.of_comp_left hψ' hH (by rwa [hψF']) (h4 ▸ h5)
  obtain ⟨ε', hε'⟩ := isInvariant_number.part hX hH hHs
    ⟨C ∪ F ⁻¹' (closure (range φ) \ O), hC.union
      ((hF.isOpenEmbedding.isInducing.isCompact_preimage_iff hOF).2 (hφK.diff hO)), fun x hx => by
        rw [mem_union, not_or] at hx
        by_cases h : F x ∈ closure (range φ)
        · exact h1 x (by_contra fun h3 => hx.2 ⟨h, h3⟩)
        · exact h2 x (hFC x hx.1 h) h⟩
  refine ⟨ε' * ε, fun a a' ha haa had => ?_⟩
  have h3 : List.Forall₂ (Place.IsImage fun x => v (F x)) a (a.map (Place.map hH)) :=
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun p _ => Place.isImage_map hH p)
  have h4 : List.Forall₂ (Place.IsImage ψ') (a.map (Place.map hH)) a' :=
    List.forall₂_map_left_iff.2 (haa.imp fun _ _ hp => Place.IsImage.of_comp hH (by rwa [hψF']))
  have h5 := hε' a _ ha h3
  rw [hε _ a' ((IsSeparated.of_isImage hH h3).1 ha) h4 had] at h5
  rw [Units.val_mul, mul_assoc, h5, ← mul_assoc, Int.units_coe_mul_self, one_mul]

/-- The product of a torus and a plane with holes is a part of the twisted space `X`, and goes out
along torus ends of `X`.  Far out the metric is kept. -/
structure IsTorusExit (ψ : (torusHalf Z m).toPiece → X.toPiece) : Prop where
  isPart : Piece.IsPart ψ
  exists_isRotationAt : ∃ r, ∀ x, r < (torusHalf Z m).time x → Piece.IsRotationAt ψ x
  exists_notMem {P : Set X.toPiece} : IsCompact P → ∃ r, ∀ x, r < (torusHalf Z m).time x → ψ x ∉ P

/-- **A torus end is filled**, if the space has other ends. -/
theorem TwistedSpace.exists_filledTorus (hX : X.IsConnected) {W : Piece (Fin 2 → ℤˣ) pairTwist}
    {w : W → ℍ[ℝ]} (hw : Piece.IsField w) {φ : (torusHalf (.whole 1) m).toPiece → W}
    (hφ : Piece.IsPart φ) (hφw : Piece.CarriesField φ (fun _ => unitI) w)
    (hφK : IsCompact (closure (range φ))) (hψ : IsTorusExit ψ) {U : Opens W}
    {hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U}
    (hUφ : (U : Set W) = (φ '' (range (torusFill Z m))ᶜ)ᶜ) {σ : W.restrict U hU → X.toPiece}
    (hσ : Piece.IsPart σ)
    (hσw : Piece.CarriesField σ (fun x : U => w x) X.complexField)
    (hσψ : ∀ x (h : φ (torusFill Z m x) ∈ U), σ ⟨_, h⟩ = ψ x)
    (hend : ∀ r, ∃ x ∉ range σ, r < X.time x) :
    ∃ (Y : TwistedSpace) (F : X.toPiece → Y.toPiece) (s : W → Y.toPiece), Y.IsConnected ∧
      Piece.IsPart F ∧ Piece.CarriesField F X.complexField Y.complexField ∧ Piece.IsPart s ∧
      Piece.CarriesField s w Y.complexField ∧ (∀ x (hx : x ∈ U), F (σ ⟨x, hx⟩) = s x) ∧
      range F = (s '' (U : Set W)ᶜ)ᶜ ∧
      (∀ r, ∃ r', ∀ x : X.toPiece, r' < X.time x → F x ∈ range (s ∘ φ) ∨
        r < Y.time (F x) ∧ Piece.IsRotationAt F x) ∧
      ∃ ε : ℤˣ, ∀ (a : List (Place X.toPiece)) a', IsSeparated a →
        List.Forall₂ (Place.IsImage F) a a' →
        (∀ p ∈ a', Disjoint p.zeros (closure (range (s ∘ φ)))) → number X a = ε * number Y a' := by
  have hg := isNeckPart_torusFill Z m
  have hgc := hg.isPart.contMDiff.continuous
  have hφc := hφ.contMDiff.continuous
  have hWc := (torusHalf (.whole 1) m).isNeckTimeFunction.contMDiff.continuous
  set g := torusFill Z m
  have hUc : (U : Set W)ᶜ = φ '' (range g)ᶜ := by rw [hUφ, compl_compl]
  have hgU (x) : φ (g x) ∈ U := hUφ.superset fun ⟨y, hy, hyx⟩ => hy ⟨x, hφ.injective hyx.symm⟩
  have hgt (y) (hy : y ∉ range g) : (torusHalf (.whole 1) m).neckTime y ≤ 0 :=
    not_lt.1 fun h => hy (hg.mem_range h)
  have h1 : IsCompact (U : Set W)ᶜ := by
    rw [hUc]
    exact (((torusHalf (.whole 1) m).isCompact_neckTime_le rfl 0).of_isClosed_subset
      hg.isPart.isOpenEmbedding.isOpen_range.isClosed_compl hgt).image hφc
  have h2 (z) (hz : z ∉ U) : ∃ y ∈ U, Joined z y := by
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4))
      (torusHalf (.whole 1) m).toPiece
    obtain ⟨y, -, rfl⟩ := hUc.subset hz
    by_contra! h
    refine (torusHalf_eq_univ_of_isClopen (IsClopen.pathComponent y).compl (r := 0)
      fun x hx hxy => ?_).superset (mem_univ y) (mem_pathComponent_self y)
    obtain ⟨x, rfl⟩ := hg.mem_range hx
    exact h _ (hgU x) (hxy.map hφc)
  have h3 {P : Set X.toPiece} (hP : IsCompact P) :
      ∀ᶠ x in 𝓝ˢ (U : Set W)ᶜ, ∀ h : x ∈ U, σ ⟨x, h⟩ ∉ P := by
    obtain ⟨r, hr⟩ := hψ.exists_notMem hP
    set ρ := max r 1
    have h4 : IsOpen (φ '' ({x | (torusHalf (.whole 1) m).neckTime x < 1} \
        g '' {x | (torusHalf Z m).time x ≤ ρ ∧ (torusHalf Z m).neckTime x ≤ ρ})) :=
      hφ.isOpenEmbedding.isOpenMap _ ((isOpen_lt hWc continuous_const).sdiff
        (((torusHalf Z m).isCompact_le ρ).image hgc).isClosed)
    filter_upwards [h4.mem_nhdsSet.2 (hUc ▸ image_mono fun y hy => ⟨(hgt y hy).trans_lt one_pos,
      fun ⟨x, _, hx⟩ => hy ⟨x, hx⟩⟩)] with x hx h
    obtain ⟨y, ⟨hy, hy'⟩, rfl⟩ := hx
    obtain ⟨p, rfl⟩ : y ∈ range g := by
      by_contra h5
      exact hUφ.subset h ⟨y, h5, rfl⟩
    rw [hσψ p h]
    refine hr p ((le_max_left r 1).trans_lt (not_le.1 fun h5 => hy' ⟨p, ⟨h5, ?_⟩, rfl⟩))
    exact (hg.neckTime_eq p).symm.trans_le (le_of_lt hy |>.trans (le_max_right r 1))
  obtain ⟨Y, F, s, hY, hF, hFX, hs, hsw, hFs, hFr, hfar⟩ :=
    exists_filledEnds hX hw h1 h2 hσ hσw h3 hend
  refine ⟨Y, F, s, hY, hF, hFX, hs, hsw, hFs, hFr, fun r => ?_, ?_⟩
  · obtain ⟨r', hr'⟩ := hfar (range φ) hφ.isOpenEmbedding.isOpen_range
      (hUc ▸ image_subset_range _ _) r
    refine ⟨r', fun x hx => (hr' x hx).imp_left ?_⟩
    rintro ⟨_, hy, ⟨y, rfl⟩, rfl⟩
    exact ⟨y, (hFs _ hy).symm⟩
  · obtain ⟨r, hr⟩ := hψ.exists_isRotationAt
    obtain ⟨r', hr'⟩ := hfar (range φ) hφ.isOpenEmbedding.isOpen_range
      (hUc ▸ image_subset_range _ _) 0
    have h4 := hφK.image hs.contMDiff.continuous
    refine exists_number_eq_of_range_eq hX hY hF (hs.comp hφ) (hsw.comp hφw hs hφ)
      (h4.of_isClosed_subset isClosed_closure (closure_minimal ?_ h4.isClosed)) hψ.isPart
      (fun x => ?_) (hFr.trans ?_) (X.isEndSystem.isCompact_le r') (fun x hx hx' => ?_) hr
    · rw [range_comp]
      exact image_mono subset_closure
    · rw [← hσψ x (hgU x)]
      exact hFs _ _
    · rw [hUc, image_comp]
    · obtain ⟨_, hy, ⟨y, rfl⟩, rfl⟩ | h5 := hr' x (not_le.1 hx)
      · exact absurd (subset_closure (mem_range.2 ⟨y, (hFs _ hy).symm⟩)) hx'
      · exact h5.2

end FurtherProofs.PropertyP
