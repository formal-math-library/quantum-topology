/-
Coverings of open parts of framed four-manifolds as pieces.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CoverPiece
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Restrict

/-!
# Coverings of open parts

Two complex functions on a framed four-manifold give a piece over every open set on which they have
no zeros: the covering on which they have square roots.

## Main definitions

* `FurtherProofs.PropertyP.IsLabelling I A U`: the two functions are smooth and without zeros on
  the open set `U`.
* `FurtherProofs.PropertyP.IsLabelling.piece`: the covering as a piece, with its projection
  `FurtherProofs.PropertyP.IsLabelling.base`.
* `FurtherProofs.PropertyP.IsLabelling.map`: the lift of a map.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

section CodRestrict

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {W' : Type*} [TopologicalSpace W'] [ChartedSpace H' W']
  {U : Opens W} {U' : Opens W'} {g : W → W'} (hg : MapsTo g U U') (hgs : ContMDiffOn I I' ∞ g U)

include hgs

/-- A map between open sets is smooth. -/
theorem contMDiff_codRestrict : ContMDiff I I' ∞ fun w : U => (⟨g w, hg w.2⟩ : U') :=
  (ContMDiff.subtypeVal_comp_iff U' _).1 (hgs.comp_contMDiff contMDiff_subtype_val fun w => w.2)

/-- A map between open sets has the derivative of the map between the manifolds. -/
theorem mfderiv_codRestrict (w : U) (v : TangentSpace I w) :
    (mfderiv I I' (fun w : U => (⟨g w, hg w.2⟩ : U')) w v : E') = mfderiv I I' g (w : W) v := by
  have h1 := mfderiv_comp_apply w ((contMDiff_subtype_val (U := U') (I := I') (n := ∞)
    ⟨g w, hg w.2⟩).mdifferentiableAt (by simp))
    ((contMDiff_codRestrict hg hgs w).mdifferentiableAt (by simp)) v
  have h2 := mfderiv_comp_apply w ((hgs.contMDiffAt (U.isOpen.mem_nhds w.2)).mdifferentiableAt
    (by simp)) ((contMDiff_subtype_val (U := U) (I := I) (n := ∞) w).mdifferentiableAt (by simp)) v
  rw [mfderiv_opens_subtype_val] at h1 h2
  exact h1.symm.trans h2

end CodRestrict

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {W : Type} [TopologicalSpace W] [T2Space W] [SigmaCompactSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] {e : Fin 4 → (w : W) → TangentSpace I w}
  {A : Fin 2 → W → ℂ} {U : Opens W}

variable (I) in
/-- The two functions are smooth and without zeros on the open set. -/
structure IsLabelling (A : Fin 2 → W → ℂ) (U : Opens W) : Prop where
  contMDiffOn (i : Fin 2) : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (A i) U
  ne_zero (i : Fin 2) : ∀ w ∈ U, A i w ≠ 0

namespace IsLabelling

variable (hA : IsLabelling I A U) (hE : finrank ℝ E = 4) (he : IsLocalFrameOn I E ∞ e univ)

include hA in
omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space W]
  [SigmaCompactSpace W] [IsManifold I ∞ W] in
/-- The two functions on the open set. -/
def rootData : RootData (Fin 2) U where
  toFun i w := A i w
  continuous_toFun i := continuousOn_iff_continuous_domRestrict.1 (hA.contMDiffOn i).continuousOn
  ne_zero i w := hA.ne_zero i w w.2

omit [I.Boundaryless] [T2Space W] [SigmaCompactSpace W] in
include he in
theorem isLocalFrameOn_restrict (U : Opens W) :
    IsLocalFrameOn (V := fun x : U => TangentSpace I x) I E ∞ (fun i (x : U) => (e i (x : W) : E))
      univ := by
  have h := isLocalFrameOn_opens (S := U) he (a := fun _ _ => 1) (fun _ => contMDiff_const)
    fun _ _ => one_ne_zero
  simpa only [one_smul] using h

omit [T2Space W] [IsManifold I ∞ W] in
variable (I) in
include I in
/-- Open sets are countable unions of compact sets. -/
theorem sigmaCompactSpace_opens (U : Opens W) : SigmaCompactSpace U := by
  have := FiniteDimensional.proper ℝ E
  have := I.toHomeomorph.isEmbedding.secondCountableTopology
  have := Manifold.locallyCompact_of_finiteDimensional (M := W) I
  have := ChartedSpace.secondCountable_of_sigmaCompact H W
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  infer_instance

/-- **The covering of the open set** on which the two functions have square roots, as a piece. -/
abbrev piece : Piece (Fin 2 → ℤˣ) pairTwist :=
  haveI := sigmaCompactSpace_opens I U
  hA.rootData.piece hE (isLocalFrameOn_restrict he U)

/-- The projection of the piece. -/
def base (x : hA.piece hE he) : W :=
  haveI := sigmaCompactSpace_opens I U
  (hA.rootData.base hE (isLocalFrameOn_restrict he U) x).1

variable {hA hE he}

theorem base_mem (x : hA.piece hE he) : hA.base hE he x ∈ U :=
  haveI := sigmaCompactSpace_opens I U
  (hA.rootData.base hE (isLocalFrameOn_restrict he U) x).2

@[simp] theorem base_smul (g : Fin 2 → ℤˣ) (x : hA.piece hE he) :
    hA.base hE he (g • x) = hA.base hE he x :=
  haveI := sigmaCompactSpace_opens I U
  congrArg Subtype.val (RootData.base_smul g x)

theorem contMDiff_base : ContMDiff (𝓡 4) I ∞ (hA.base hE he) :=
  haveI := sigmaCompactSpace_opens I U
  contMDiff_subtype_val.comp RootData.contMDiff_base

theorem isLocalDiffeomorph_base : IsLocalDiffeomorph (𝓡 4) I ∞ (hA.base hE he) := fun x =>
  haveI := sigmaCompactSpace_opens I U
  (RootData.isLocalDiffeomorph_base x).comp I W (isLocalDiffeomorph_subtype_val U _)

theorem mfderiv_base_frame (i : Fin 4) (x : hA.piece hE he) :
    mfderiv (𝓡 4) I (hA.base hE he) x ((hA.piece hE he).frame i x) = e i (hA.base hE he x) := by
  have := sigmaCompactSpace_opens I U
  have h1 := mfderiv_comp_apply x ((contMDiff_subtype_val (U := U) (I := I) (n := ∞)
    (hA.rootData.base hE (isLocalFrameOn_restrict he U) x)).mdifferentiableAt (by simp))
    ((RootData.contMDiff_base x).mdifferentiableAt (by simp)) ((hA.piece hE he).frame i x)
  rw [mfderiv_opens_subtype_val] at h1
  exact h1.trans (RootData.mfderiv_base_frame i x)

/-- The points of the piece over one point are an orbit. -/
theorem base_eq_iff {x y : hA.piece hE he} :
    hA.base hE he x = hA.base hE he y ↔ ∃ g : Fin 2 → ℤˣ, g • x = y :=
  haveI := sigmaCompactSpace_opens I U
  Subtype.val_injective.eq_iff.trans RootData.base_eq_iff

theorem range_base : range (hA.base hE he) = U := by
  have := sigmaCompactSpace_opens I U
  refine Subset.antisymm (range_subset_iff.2 base_mem) fun w hw => ?_
  obtain ⟨x, hx⟩ := RootData.surjective_base (a := hA.rootData) (hE := hE)
    (he := isLocalFrameOn_restrict he U) ⟨w, hw⟩
  exact ⟨x, congrArg Subtype.val hx⟩

/-- The part of the piece over a compact set is compact. -/
theorem isCompact_preimage_base {K : Set W} (hK : IsCompact K) (hKU : K ⊆ U) :
    IsCompact (hA.base hE he ⁻¹' K) :=
  haveI := sigmaCompactSpace_opens I U
  RootData.isCompact_preimage_base (W := U) (K := Subtype.val ⁻¹' K)
    (Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by rwa [Subtype.range_coe]))

/-! ### Lifted maps -/

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {W' : Type} [TopologicalSpace W'] [T2Space W'] [SigmaCompactSpace W']
  [ChartedSpace H' W'] [IsManifold I' ∞ W'] {e' : Fin 4 → (w : W') → TangentSpace I' w}
  {A' : Fin 2 → W' → ℂ} {U' : Opens W'} {hA' : IsLabelling I' A' U'} {hE' : finrank ℝ E' = 4}
  {he' : IsLocalFrameOn I' E' ∞ e' univ} {g : W → W'} {r : Fin 2 → W → ℂ}
  (hg : MapsTo g U U') (hr : ∀ i, ∀ w ∈ U, A' i (g w) = r i w ^ 2 * A i w)

variable (hA hE he hA' hE' he') in
/-- The lift of the map `g` to the coverings, given square roots `r` of the ratios. -/
def map (x : hA.piece hE he) : hA'.piece hE' he' :=
  haveI := sigmaCompactSpace_opens I U
  haveI := sigmaCompactSpace_opens I' U'
  RootData.pieceMap hE (isLocalFrameOn_restrict he U) hE' (isLocalFrameOn_restrict he' U')
    (a := hA.rootData) (b := hA'.rootData) (f := fun w => ⟨g w, hg w.2⟩) (r := fun i w => r i w)
    (fun i w => hr i w w.2) x

@[simp] theorem base_map (x : hA.piece hE he) :
    hA'.base hE' he' (map hA hE he hA' hE' he' hg hr x) = g (hA.base hE he x) :=
  haveI := sigmaCompactSpace_opens I U
  haveI := sigmaCompactSpace_opens I' U'
  congrArg Subtype.val (RootData.base_pieceMap _ x)

theorem map_smul (h : Fin 2 → ℤˣ) (x : hA.piece hE he) :
    map hA hE he hA' hE' he' hg hr (h • x) = h • map hA hE he hA' hE' he' hg hr x :=
  haveI := sigmaCompactSpace_opens I U
  haveI := sigmaCompactSpace_opens I' U'
  RootData.pieceMap_smul _ h x

/-- The lift is onto the part over the image of the map. -/
theorem range_map : range (map hA hE he hA' hE' he' hg hr) = hA'.base hE' he' ⁻¹' (g '' U) := by
  have := sigmaCompactSpace_opens I U
  have := sigmaCompactSpace_opens I' U'
  refine Subset.antisymm (range_subset_iff.2 fun x => ⟨_, base_mem x, (base_map hg hr x).symm⟩) ?_
  rintro y ⟨w, hw, hy⟩
  obtain ⟨x, rfl⟩ : y ∈ range (map hA hE he hA' hE' he' hg hr) := by
    have h := RootData.range_pieceMap (hE := hE) (he := isLocalFrameOn_restrict he U) (hE' := hE')
      (he' := isLocalFrameOn_restrict he' U') (a := hA.rootData) (b := hA'.rootData)
      (f := fun w : U => (⟨g w, hg w.2⟩ : U')) (r := fun i w => r i w) (fun i w => hr i w w.2)
    exact h.symm.subset ⟨⟨w, hw⟩, Subtype.ext hy⟩
  exact ⟨x, rfl⟩

variable (hgs : ContMDiffOn I I' ∞ g U) (hrc : ∀ i, ContinuousOn (r i) U)

include hgs hrc

/-- **Maps which preserve the orientation** lift to parts. -/
theorem isPart_map (hgi : InjOn g U) (hB : ∀ w ∈ U, ∃ B : Matrix (Fin 4) (Fin 4) ℝ,
    0 < B.det ∧ ∀ i, mfderiv I I' g w (e i w) = ∑ j, B i j • e' j (g w)) :
    Piece.IsPart (map hA hE he hA' hE' he' hg hr) := by
  have := sigmaCompactSpace_opens I U
  have := sigmaCompactSpace_opens I' U'
  refine RootData.isPart_pieceMap _ (contMDiff_codRestrict hg hgs) (fun i =>
    continuousOn_iff_continuous_domRestrict.1 (hrc i)) (fun w w' h => Subtype.ext
      (hgi w.2 w'.2 (congrArg Subtype.val h))) fun w => ?_
  obtain ⟨B, hB0, hB⟩ := hB w w.2
  exact ⟨B, hB0, fun i => (mfderiv_codRestrict hg hgs w _).trans (hB i)⟩

/-- **Maps which respect the spin structures** of the frames and complex structures lift to such
maps. -/
theorem carriesField_map {u v : W → ℍ[ℝ]} {P : ℝ × W → Matrix (Fin 4) (Fin 4) ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ u U) (hv : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ v U)
    (hP : ∀ i j, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p => P p i j) (univ ×ˢ U))
    (hu1 : ∀ w ∈ U, ‖u w‖ = 1) (hv1 : ∀ w ∈ U, ‖v w‖ = 1) (hP0 : ∀ t, ∀ w ∈ U, (P (t, w)).det ≠ 0)
    (hP1 : ∀ w ∈ U, P (0, w) = 1) (hge : ∀ i, ∀ w ∈ U, mfderiv I I' g w (e i w) =
      ∑ j, (P (1, w) * pairTurn (u w) (v w)) i j • e' j (g w)) {s : W → ℍ[ℝ]} {s' : W' → ℍ[ℝ]}
    (hs : ∀ w ∈ U, s' (g w) = star (u w) * s w * u w) :
    Piece.CarriesField (map hA hE he hA' hE' he' hg hr) (fun x => s (hA.base hE he x))
      fun x => s' (hA'.base hE' he' x) := by
  have := sigmaCompactSpace_opens I U
  have := sigmaCompactSpace_opens I' U'
  exact RootData.carriesField_pieceMap _ (contMDiff_codRestrict hg hgs) (fun i =>
    continuousOn_iff_continuous_domRestrict.1 (hrc i)) (u := fun w => u w) (v := fun w => v w)
    (P := fun p => P (p.1, p.2)) (hu.comp_contMDiff contMDiff_subtype_val fun w => w.2)
    (hv.comp_contMDiff contMDiff_subtype_val fun w => w.2) (fun i j => (hP i j).comp_contMDiff
      (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)) fun p =>
        ⟨mem_univ _, p.2.2⟩)
    (fun w => hu1 w w.2) (fun w => hv1 w w.2) (fun p => hP0 p.1 p.2 p.2.2) (fun w => hP1 w w.2)
    (fun i w => (mfderiv_codRestrict hg hgs w _).trans (hge i w w.2)) (s := fun w => s w)
    (s' := fun w => s' w) fun w => hs w w.2

/-- The same without complex structures. -/
theorem isSpin_map {u v : W → ℍ[ℝ]} {P : ℝ × W → Matrix (Fin 4) (Fin 4) ℝ}
    (hu : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ u U) (hv : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ v U)
    (hP : ∀ i j, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p => P p i j) (univ ×ˢ U))
    (hu1 : ∀ w ∈ U, ‖u w‖ = 1) (hv1 : ∀ w ∈ U, ‖v w‖ = 1) (hP0 : ∀ t, ∀ w ∈ U, (P (t, w)).det ≠ 0)
    (hP1 : ∀ w ∈ U, P (0, w) = 1) (hge : ∀ i, ∀ w ∈ U, mfderiv I I' g w (e i w) =
      ∑ j, (P (1, w) * pairTurn (u w) (v w)) i j • e' j (g w)) :
    Piece.IsSpin (map hA hE he hA' hE' he' hg hr) :=
  (carriesField_map hg hr hgs hrc hu hv hP hu1 hv1 hP0 hP1 hge (s := fun _ => 0) (s' := fun _ => 0)
    fun _ _ => by simp).isSpin

end IsLabelling

end FurtherProofs.PropertyP
