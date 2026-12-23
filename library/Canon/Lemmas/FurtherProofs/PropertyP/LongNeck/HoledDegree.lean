/-
The degree of halves from which odd tori are removed.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.ZeroIndex
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusCharge
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HoledHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Refill
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionDegree
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionMap
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionPart

/-!
# The degree of a half with a hole

An odd torus is removed from a half.  The degree of the half, which is the index of the deformation
operator of the connection zero with a weight on the neck, does not change.  For the proof both
halves are closed up in the same way, and the two closed spaces are cut along the neighbourhood of
the torus.  The rest is the same, and the product of the torus and a plane has the same degree with
holes and without.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsComplement.exists_surjective`: a part of a half in the
  place of the half.
* `FurtherProofs.PropertyP.TwistedHalf.IsHoled.exists_isPart`: unions with a hole.
* `FurtherProofs.PropertyP.TwistedHalf.IsHoled.degree_eq`: the degree.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter TopologicalSpace
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

namespace TwistedHalf

section Exchange

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {L : TwistedHalf f A c} {R R' : TwistedHalf f' A' c} {X Y Y' : TwistedSpace}
  {l : L.toPiece → X.toPiece} {φ : R.toPiece → X.toPiece} {g : R'.toPiece → R.toPiece}
  {F : Y.toPiece → X.toPiece} {τ : R'.toPiece → Y.toPiece}
  {i : OpenPartialHomeomorph L.toPiece Y'} {k : OpenPartialHomeomorph R'.toPiece Y'} {T : ℝ}

/-- **A part of the half in the place of the half.**  The part `φ` of the space `X` is the half `R`,
and the space `Y` is `X` without the points of `R` which do not belong to the part `R'`.  Then `Y`
is the union of the rest of `X` and `R'`, up to the frame on a compact set. -/
theorem IsComplement.exists_surjective [Nonempty N] (hL : L.IsComplement l φ)
    (hφ : Piece.IsPart φ) (hY' : L.IsUnion R' Y' i k T) (hg : IsNeckPart g) (hF : Piece.IsPart F)
    (hFr : range F = (φ '' (range g)ᶜ)ᶜ) (hτ : Piece.IsPart τ) (hFτ : ∀ x, F (τ x) = φ (g x))
    {K : Set Y.toPiece} (hK : ∀ x ∉ K, (∃ y, R'.neckTime y < 1 / 2 ∧ τ y = x ∧
        ∀ a, mfderiv (𝓡 4) (𝓡 4) τ y (R'.toPiece.frame a y) = Y.toPiece.frame a (τ y)) ∨
      F x ∉ closure (range φ) ∧
        ∀ a, mfderiv (𝓡 4) (𝓡 4) F x (Y.toPiece.frame a x) = X.toPiece.frame a (F x)) :
    ∃ σ : Y.toPiece → Y'.toPiece, Piece.IsPart σ ∧ Function.Surjective σ ∧ ∀ x ∉ K, ∀ a,
      mfderiv (𝓡 4) (𝓡 4) σ x (Y.toPiece.frame a x) = Y'.toPiece.frame a (σ x) := by
  obtain ⟨ι, hι, hιR, hιl, hιn⟩ := hL.exists_isPartOn hY'
  obtain ⟨ν, hν⟩ := hY'.exists_isLongNeck
  have hT := hY'.one_le
  have : Nonempty R'.toPiece := ⟨R'.neck (1, Classical.arbitrary N)⟩
  have hks : ∀ x, R'.neckTime x < 1 / 2 → x ∈ k.source := fun x hx =>
    hν.right.source_eq.superset (show R'.neckTime x < 2 * T by linarith)
  have hk : Piece.IsPartOn (X := R'.toPiece) (Y := Y'.toPiece) k {x | R'.neckTime x < 1 / 2} :=
    Piece.isPartOn_of_identification hν.right.identification
      (isOpen_lt R'.isNeckTimeFunction.contMDiff.continuous continuous_const) hks
      (fun a x hx => (R'.isNeckTimeFunction.smul a x).trans_lt hx) fun a x hx =>
        hν.right.map_smul a x (lt_trans (show R'.neckTime x < 1 / 2 from hx) (by linarith))
  have hcore : (τ '' R'.core)ᶜ = F ⁻¹' (φ '' {x | R.neckTime x ≤ 1 / 4})ᶜ := by
    refine congrArg compl (Subset.antisymm ?_ ?_)
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨g x, (hg.neckTime_eq x).trans_le hx, (hFτ x).symm⟩
    · rintro x ⟨y, hy, hyx⟩
      obtain ⟨z, rfl⟩ : y ∈ range g := by
        by_contra h
        exact hFr.subset (mem_range_self x) ⟨y, h, hyx⟩
      exact ⟨z, (hg.neckTime_eq z).symm.trans_le hy, hF.injective ((hFτ z).trans hyx)⟩
  have hFc : Piece.IsPartOn F (τ '' R'.core)ᶜ := by
    rw [hcore]
    exact (Piece.isPartOn_univ.2 hF).mono (hι.isOpen.preimage hF.contMDiff.continuous)
      (fun a x hx => by
        rw [mem_preimage, hF.map_smul]
        exact hι.smul_mem a hx) (subset_univ _)
  have hFm : MapsTo F (τ '' R'.core)ᶜ (φ '' {x | R.neckTime x ≤ 1 / 4})ᶜ := hcore.subset
  obtain ⟨σ, hσ, hσk, hσι⟩ := hτ.exists_union (C := R'.core) (U := {x | R'.neckTime x < 1 / 2})
    (fun x (hx : R'.neckTime x ≤ 1 / 4) => hx.trans_lt (by norm_num)) hk (hι.comp hFc hFm)
    (fun z hz hz' => by
      have h1 : 1 / 4 < R'.neckTime z := not_le.1 hz'
      have h2 : 0 < R'.neckTime z := by linarith
      obtain ⟨y, hy⟩ := R'.isProductEnd.isNeckEnd.exists_eq z h2
      rw [← hy]
      refine (congrArg ι ((hFτ _).trans (congrArg φ (hg.apply_neck _ y h2)))).trans
        (hιn _ ⟨h1, hz⟩ y)) fun x hx => hιR.subset (mem_image_of_mem ι (hFm hx))
  refine ⟨σ, hσ, fun z => ?_, fun x hx a => ?_⟩
  · by_cases hz : z ∈ k '' {x | R'.neckTime x ≤ 1 / 4}
    · obtain ⟨x, hx, rfl⟩ := hz
      exact ⟨τ x, hσk x (lt_of_le_of_lt (show R'.neckTime x ≤ 1 / 4 from hx) (by norm_num))⟩
    · obtain ⟨y, hy, rfl⟩ := hιR.superset hz
      obtain ⟨x, rfl⟩ : y ∈ range F := hFr.superset fun ⟨w, hw, hwy⟩ => hy ⟨w, by
        by_contra h
        exact hw (hg.mem_range (lt_trans (by norm_num) (not_le.1 h))), hwy⟩
      exact ⟨x, hσι x (hcore.superset hy)⟩
  · rcases hK x hx with ⟨y, hy, rfl, hyτ⟩ | ⟨hxφ, hxF⟩
    · have h1 : σ ∘ τ =ᶠ[𝓝 y] k := by
        filter_upwards [hk.isOpen.mem_nhds hy] with w hw using hσk w hw
      rw [← hyτ a, hσk y hy]
      refine (mfderiv_comp_apply y ((hσ.contMDiff _).mdifferentiableAt (by simp))
        ((hτ.contMDiff y).mdifferentiableAt (by simp)) _).symm.trans ?_
      exact (DFunLike.congr_fun h1.mfderiv_eq (R'.toPiece.frame a y)).trans
        (hν.right.identification.mfderiv_eq y (hks y hy) a)
    · let V : Opens X.toPiece := ⟨(closure (range φ))ᶜ, isClosed_closure.isOpen_compl⟩
      have hVR : (V : Set X.toPiece) ⊆ (φ '' {x | R.neckTime x ≤ 1 / 4})ᶜ := fun x hx hx' =>
        hx (subset_closure (image_subset_range _ _ hx'))
      have hVG : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V := fun g x hx h => hx (by
        have h2 := map_mem_closure (t := range φ) (X.toPiece.isTwist.contMDiff_smul g⁻¹).continuous
          h (by
            rintro _ ⟨y, rfl⟩
            exact ⟨g⁻¹ • y, hφ.map_smul _ _⟩)
        rwa [inv_smul_smul] at h2)
      have h1 := hι.mono V.2 hVG hVR
      have h2 := (hL.isEmbedding_restrict hY' h1 hιl (disjoint_left.2 fun x hx hx' =>
        hx (subset_closure hx'))).1.mfderiv_frame a ⟨F x, hxφ⟩
      have h3 := (h1.contMDiffAt hxφ).mdifferentiableAt (n := ∞) (by simp)
      have h4 : σ =ᶠ[𝓝 x] ι ∘ F := by
        filter_upwards [hFc.isOpen.mem_nhds (hcore.superset (hVR hxφ))] with w hw using hσι w hw
      rw [h4.eq_of_nhds]
      refine (DFunLike.congr_fun h4.mfderiv_eq (Y.toPiece.frame a x)).trans ?_
      refine (mfderiv_comp_apply x h3 ((hF.contMDiff x).mdifferentiableAt (by simp)) _).trans ?_
      rw [hxF a]
      exact (congrArg (fun B => B (X.toPiece.frame a (F x))) (Piece.mfderiv_restrict (U := V)
        (x := ⟨F x, hxφ⟩) h3)).symm.trans h2

end Exchange

section Hole

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f₂ : Fin 3 → (y : N) → TangentSpace J y} {A A₂ : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {J' : ModelWithCorners ℝ E'' H''}
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace H'' N'] [MulAction (Fin 2 → ℤˣ) N']
  {f' : Fin 3 → (y : N') → TangentSpace J' y} {A' : N' → Matrix (Fin 4) (Fin 4) ℝ} {c' : N' → ℍ[ℝ]}
  {P W : TwistedHalf f' A' c'} {R L : TwistedHalf f A c} {Q : TwistedHalf f₂ A₂ c}
  {g : P.toPiece → W.toPiece} {φ : W.toPiece → R.toPiece} {j : L.toPiece → R.toPiece}
  {ψ : P.toPiece → L.toPiece} {X Y : TwistedSpace} {i : OpenPartialHomeomorph R.toPiece X}
  {k : OpenPartialHomeomorph Q.toPiece X} {i' : OpenPartialHomeomorph L.toPiece Y}
  {k' : OpenPartialHomeomorph Q.toPiece Y} {T : ℝ}

/-- Every point of a union belongs to the left half or lies in front of the right neck. -/
theorem IsUnion.exists_eq_or_nonpos (h : R.IsUnion Q X i k T) (z : X) :
    (∃ x, R.neckTime x < 2 * T ∧ i x = z) ∨ ∃ w, Q.neckTime w ≤ 0 ∧ k w = z := by
  rcases h.exists_eq_or z with h1 | ⟨w, hw, rfl⟩
  · exact .inl h1
  rcases le_or_gt (Q.neckTime w) 0 with h1 | h1
  · exact .inr ⟨w, h1, rfl⟩
  · obtain ⟨y, hy⟩ := Q.isProductEnd.isNeckEnd.exists_eq w h1
    have h2 : 0 < 2 * T - Q.neckTime w := sub_pos.2 hw
    refine .inl ⟨R.neck (2 * T - Q.neckTime w, y), ?_, ?_⟩
    · rw [R.isProductEnd.height (_, _) h2]
      exact sub_lt_self _ h1
    · rw [h.apply_neck _ y h2 (sub_lt_self _ h1), sub_sub_cancel, hy]

/-- **Parts in front of the neck** are parts of the union. -/
theorem IsUnion.isPart_comp (h : R.IsUnion Q X i k T) {M : Piece (Fin 2 → ℤˣ) pairTwist}
    {a : M → R.toPiece} (ha : Piece.IsPart a) (haR : ∀ x, R.neckTime (a x) < 0) :
    Piece.IsPart (Y := X.toPiece) (fun x => i (a x)) ∧ ∀ {s : M → ℍ[ℝ]},
      Piece.CarriesField a s R.complexField →
        Piece.CarriesField (Y := X.toPiece) (fun x => i (a x)) s X.complexField := by
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  have hT := h.one_le
  let V : Opens R.toPiece := ⟨{x | R.neckTime x < 0},
    isOpen_lt R.isNeckTimeFunction.contMDiff.continuous continuous_const⟩
  have hV (a : Fin 2 → ℤˣ) : ∀ x ∈ V, a • x ∈ V := fun x hx =>
    (R.isNeckTimeFunction.smul a x).trans_lt hx
  have hVi : ∀ x ∈ V, x ∈ i.source := fun x hx =>
    hσ.left.source_eq.superset (lt_trans (show R.neckTime x < 0 from hx) (by linarith))
  have hi : Piece.IsEmbedding (X := R.toPiece.restrict V hV) (Y := X.toPiece) fun x : V => i x :=
    Piece.isEmbedding_of_identification hσ.left.identification hVi fun a x hx =>
      hσ.left.map_smul a x (hσ.left.source_eq.subset (hVi x hx))
  refine ⟨hi.isPart.comp (ha.isPart_codRestrict V hV haR), fun hs => ?_⟩
  have h1 := ha.codRestrict hs V hV haR
  exact (hi.carriesField (s := fun x : V => R.complexField x) (s' := X.complexField) fun x : V =>
    h.complexField_left x (hVi x x.2)).comp h1.2 hi.isPart h1.1

/-- **A hole in a union**: if the left half has a hole, then the union is a part of the union
without the hole, and the frame changes only near the hole. -/
theorem IsHoled.exists_isPart [Nonempty N] (h : IsHoled R g φ L j ψ) (hR : R.card = 0)
    (hg : IsNeckPart g) (hφ : Piece.IsPart φ) (hφR : ∀ x, R.neckTime (φ x) = -1)
    (hX : R.IsUnion Q X i k T) (hY : L.IsUnion Q Y i' k' T) :
    ∃ F : Y.toPiece → X.toPiece, Piece.IsPart F ∧
      range F = ((fun x => i (φ x)) '' (range g)ᶜ)ᶜ ∧ (∀ x, F (i' (ψ x)) = i (φ (g x))) ∧
      ∃ K : Set Y.toPiece, IsCompact K ∧ ∀ x ∉ K, (∃ y, P.neckTime y < 1 / 2 ∧ i' (ψ y) = x ∧
        ∀ a, mfderiv (𝓡 4) (𝓡 4) (fun x => i' (ψ x)) y (P.toPiece.frame a y) =
          Y.toPiece.frame a (i' (ψ y))) ∨ F x ∉ closure (range fun x => i (φ x)) ∧
        ∀ a, mfderiv (𝓡 4) (𝓡 4) F x (Y.toPiece.frame a x) = X.toPiece.frame a (F x) := by
  obtain ⟨σ, hσ⟩ := hX.exists_isLongNeck
  obtain ⟨σ', hσ'⟩ := hY.exists_isLongNeck
  have hT := hX.one_le
  have hi : Piece.IsPartOn (X := R.toPiece) (Y := X.toPiece) i {x | R.neckTime x < 2 * T - 0} :=
    IsLongNeck.isPartOn (L := R.toPiece) (R := Q.toPiece) (X := X.toPiece) hσ le_rfl
  have hk : Piece.IsPartOn (X := Q.toPiece) (Y := X.toPiece) k
      {x | Q.neckTime x < 2 * T - (2 * T - 1)} :=
    IsLongNeck.isPartOn (L := Q.toPiece) (R := R.toPiece) (X := X.toPiece) hσ.symm (by linarith)
  rw [sub_sub_cancel] at hk
  have hj : Piece.IsPartOn j {x | L.neckTime x < 2 * T - 0} :=
    (Piece.isPartOn_univ.2 h.isPart).mono
      (isOpen_lt L.isNeckTimeFunction.contMDiff.continuous continuous_const)
      (fun a x hx => (L.isNeckTimeFunction.smul a x).trans_lt hx) (subset_univ _)
  obtain ⟨F, hF, h1, h2⟩ := hY.exists_isPart_glue (a := 0) (b := 1) le_rfl one_pos (by linarith)
    (hi.comp hj fun x hx => (h.neckTime_eq x).symm.trans_lt hx) hk fun x z hx hz => by
      rw [sub_zero] at hx
      constructor
      · intro hxz
        obtain ⟨t, ht, y, rfl, rfl⟩ := hY.exists_neck_eq hx (hz.trans (by linarith)) hxz
        exact (congrArg i (h.apply_neck t y ht.1)).trans (hX.apply_neck t y ht.1 ht.2)
      · intro hxz
        obtain ⟨t, ht, y, hy, rfl⟩ := hX.exists_neck_eq ((h.neckTime_eq x).symm.trans_lt hx)
          (hz.trans (by linarith)) hxz
        obtain rfl := h.isPart.injective ((h.apply_neck t y ht.1).trans hy)
        exact hY.apply_neck t y ht.1 ht.2
  rw [sub_zero] at h1
  have his (x : R.toPiece) (hx : R.neckTime x < 2 * T) : x ∈ i.source :=
    hσ.left.source_eq.superset hx
  have his' (x : L.toPiece) (hx : L.neckTime x < 2 * T) : x ∈ i'.source :=
    hσ'.left.source_eq.superset hx
  have hLR (x : L.toPiece) (hx : L.neckTime x < 2 * T) : j x ∈ i.source :=
    his _ ((h.neckTime_eq x).symm.trans_lt hx)
  have hψ (x : P.toPiece) : L.neckTime (ψ x) = -1 := by rw [h.neckTime_eq, h.apply_end, hφR]
  -- points in front of the neck of the right half
  have hik (x : R.toPiece) (w : Q.toPiece) (hx : R.neckTime x ≤ 0) (hw : Q.neckTime w ≤ 0) :
      i x ≠ k w := fun hxw => by
    obtain ⟨t, ht, y, rfl, -⟩ := hX.exists_neck_eq (hx.trans_lt (by linarith))
      (hw.trans_lt (by linarith)) hxw
    exact hx.not_gt ((R.isProductEnd.height (t, y) ht.1).symm ▸ ht.1)
  have hcl : closure (range φ) ⊆ {x | R.neckTime x ≤ 0} :=
    closure_minimal (range_subset_iff.2 fun x => (hφR x).trans_le (by norm_num))
      (isClosed_le R.isNeckTimeFunction.contMDiff.continuous continuous_const)
  have hclc : IsCompact (closure (range φ)) :=
    (R.isCompact_neckTime_le hR 0).of_isClosed_subset isClosed_closure hcl
  have hcli : closure (range fun x => i (φ x)) ⊆ i '' closure (range φ) :=
    closure_minimal (range_subset_iff.2 fun x => ⟨φ x, subset_closure ⟨x, rfl⟩, rfl⟩)
      (hclc.image_of_continuousOn (i.continuousOn.mono fun x hx => his x
        ((hcl hx).trans_lt (by linarith)))).isClosed
  have key {M : Piece (Fin 2 → ℤˣ) pairTwist} {u : M → Y.toPiece} {v : M → X.toPiece} {z : M}
      (hu : MDifferentiableAt (𝓡 4) (𝓡 4) u z) (huv : F ∘ u =ᶠ[𝓝 z] v) (a : Fin 4)
      (hua : mfderiv (𝓡 4) (𝓡 4) u z (M.frame a z) = Y.toPiece.frame a (u z))
      (hva : mfderiv (𝓡 4) (𝓡 4) v z (M.frame a z) = X.toPiece.frame a (v z)) :
      mfderiv (𝓡 4) (𝓡 4) F (u z) (Y.toPiece.frame a (u z)) = X.toPiece.frame a (F (u z)) := by
    rw [← hua, show F (u z) = v z from huv.eq_of_nhds]
    exact (mfderiv_comp_apply z ((hF.contMDiff (u z)).mdifferentiableAt (by simp)) hu _).symm.trans
      ((DFunLike.congr_fun huv.mfderiv_eq (M.frame a z)).trans hva)
  refine ⟨F, hF, ?_, fun x => (h1 _ ((hψ x).trans_lt (by linarith))).trans
    (congrArg i (h.apply_end x)),
    i' '' (j ⁻¹' (closure (range φ) \ φ '' {x | W.neckTime x < 1 / 2})), ?_, fun x hx => ?_⟩
  · refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨y, rfl⟩ ⟨w, hw, hwy⟩
      rcases hY.exists_eq_or_nonpos y with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact h.range_eq.subset (mem_range_self x) ⟨w, hw, i.injOn
          (his _ ((hφR w).trans_lt (by linarith))) (hLR x hx) (hwy.trans (h1 x hx))⟩
      · exact hik (φ w) x ((hφR w).trans_le (by norm_num)) hx
          (hwy.trans (h2 x (hx.trans_lt one_pos)))
    · rcases hX.exists_eq_or_nonpos z with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · obtain ⟨y, rfl⟩ : x ∈ range j := h.range_eq.superset fun ⟨w, hw, hwx⟩ =>
          hz ⟨w, hw, congrArg i hwx⟩
        exact ⟨i' y, h1 y ((h.neckTime_eq y).trans_lt hx)⟩
      · exact ⟨k' x, h2 x (hx.trans_lt one_pos)⟩
  · refine IsCompact.image_of_continuousOn ?_ (i'.continuousOn.mono fun x hx => his' x
      ((h.neckTime_eq x).trans_lt ((hcl hx.1).trans_lt (by linarith))))
    exact (h.isPart.isOpenEmbedding.isInducing.isCompact_preimage_iff fun x hx =>
      h.range_eq.superset fun ⟨w, hw, hwx⟩ => hx.2 ⟨w, by
        by_contra h3
        exact hw (hg.mem_range (lt_of_lt_of_le (by norm_num) (not_lt.1 h3))), hwx⟩).2
          (hclc.diff (hφ.isOpenEmbedding.isOpenMap _ (isOpen_lt
            W.isNeckTimeFunction.contMDiff.continuous continuous_const)))
  · rcases hY.exists_eq_or_nonpos x with ⟨z, hz, rfl⟩ | ⟨w, hw, rfl⟩
    · by_cases hjz : j z ∈ closure (range φ)
      · obtain ⟨q, hq, hqz⟩ : j z ∈ φ '' {x | W.neckTime x < 1 / 2} :=
          by_contra fun h3 => hx ⟨z, ⟨hjz, h3⟩, rfl⟩
        obtain ⟨p, rfl⟩ : q ∈ range g := by_contra fun h3 =>
          h.range_eq.subset (mem_range_self z) ⟨q, h3, hqz⟩
        obtain rfl := h.isPart.injective ((h.apply_end p).trans hqz)
        have hp : P.neckTime p < 1 / 2 := (hg.neckTime_eq p).symm.trans_lt hq
        refine .inl ⟨p, hp, rfl, fun a => ?_⟩
        refine (mfderiv_comp_apply p (hσ'.left.identification.mdifferentiableAt (his' _ hz))
          ((h.isPart_end.contMDiff p).mdifferentiableAt (by simp)) _).trans ?_
        rw [h.mfderiv_frame_end a p (hp.trans (by norm_num))]
        exact hσ'.left.identification.mfderiv_eq _ (his' _ hz) a
      · refine .inr ⟨fun h3 => ?_, fun a => ?_⟩
        · obtain ⟨y, hy, hyz⟩ := hcli h3
          exact hjz (i.injOn (his _ ((hcl hy).trans_lt (by linarith))) (hLR z hz)
            (hyz.trans (h1 z hz)) ▸ hy)
        · refine key (hσ'.left.identification.mdifferentiableAt (his' _ hz)) (v := fun x => i (j x))
            ?_ a (hσ'.left.identification.mfderiv_eq _ (his' _ hz) a) ?_
          · filter_upwards [(isOpen_lt L.isNeckTimeFunction.contMDiff.continuous
              continuous_const).mem_nhds hz] with w hw using h1 w hw
          · refine (mfderiv_comp_apply z (hσ.left.identification.mdifferentiableAt (hLR z hz))
              ((h.isPart.contMDiff z).mdifferentiableAt (by simp)) _).trans ?_
            rw [h.mfderiv_frame a z fun h3 => hjz (subset_closure (image_subset_range _ _ h3))]
            exact hσ.left.identification.mfderiv_eq _ (hLR z hz) a
    · have hw1 : w ∈ k.source := hσ.right.source_eq.superset (hw.trans_lt (by linarith))
      have hw2 : w ∈ k'.source := hσ'.right.source_eq.superset (hw.trans_lt (by linarith))
      refine .inr ⟨fun h3 => ?_, fun a => ?_⟩
      · obtain ⟨y, hy, hyz⟩ := hcli h3
        exact hik y w (hcl hy) hw (hyz.trans (h2 w (hw.trans_lt one_pos)))
      · refine key (hσ'.right.identification.mdifferentiableAt hw2) (v := k) ?_ a
          (hσ'.right.identification.mfderiv_eq _ hw2 a) (hσ.right.identification.mfderiv_eq _ hw1 a)
        filter_upwards [(isOpen_lt Q.isNeckTimeFunction.contMDiff.continuous
          continuous_const).mem_nhds (hw.trans_lt one_pos)] with w hw using h2 w hw

end Hole

section Torus

/-- **The degree of the product of a torus and a plane with holes** does not depend on the holes. -/
theorem exists_degree_torusHalf_eq {k : ℕ} [NeZero k] (m : Fin 2 → ℤ) : ∃ (δ : ℝ) (d : ℤ),
    (∀ (L : TwistedHalf (slicesFrame k) (slicesTurn m) fun _ => unitI) [MeasurableSpace L.toPiece]
      [BorelSpace L.toPiece], IsFredholm (L.weightedOperator δ)) ∧
    ∀ (Z : PuncturedPlane k) [MeasurableSpace (torusHalf Z m).toPiece]
      [BorelSpace (torusHalf Z m).toPiece],
      IsFredholm ((torusHalf Z m).weightedOperator (-δ)) ∧ (torusHalf Z m).degree (-δ) = d := by
  borelize (HalfTori k)
  obtain ⟨o, ⟨e, he, he'⟩, hf⟩ := exists_orientedFrame (isLocalFrameOn_slicesFrame k)
  obtain rfl : e = _ := hf
  obtain ⟨o', ⟨e, he₂, he₂'⟩, hf⟩ :=
    exists_orientedFrame (isLocalFrameOn_neg_fun (isLocalFrameOn_slicesFrame k))
  obtain rfl : e = _ := hf
  have hp := isHalfTorusUnion_halfTori (k := k)
  obtain ⟨δ, hδ0, hδ⟩ := exists_forall_injective_sliceOperator_add hp.isTwist he
  have hδ := hδ δ ⟨hδ0, le_rfl⟩
  have key (Z : PuncturedPlane k) [MeasurableSpace (torusHalf Z m).toPiece]
      [BorelSpace (torusHalf Z m).toPiece] := degree_neg_eq_level (f := ⟨_, he, he'⟩)
        (f' := ⟨_, he₂, he₂'⟩) (torusHalf Z m) rfl hp (fun D hD => index_torusHalf Z m hD) hδ
          (isConnection_zero _) fun i j y => curvature_zero _ i j y
  borelize (torusHalf (.whole k) m).toPiece.carrier
  refine ⟨δ, (torusHalf (.whole k) m).degree (-δ), fun L _ _ => ?_, fun Z _ _ => ⟨?_, ?_⟩⟩
  · exact isFredholm_weightedOperator (f := ⟨_, he, he'⟩) L hδ
  · exact isFredholm_weightedOperator (f := ⟨_, he₂, he₂'⟩) (ht := hp.isTwist.neg) (torusHalf Z m)
      (injective_sliceOperator_add_neg (f := ⟨_, he, he'⟩) (f' := ⟨_, he₂, he₂'⟩) rfl hδ)
  · exact_mod_cast (key Z).trans (key (.whole k)).symm

end Torus

section Degree

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N]
  [Nonempty N] [MulAction (Fin 2 → ℤˣ) N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- **The degree of a half does not change with the hole of an odd torus.** -/
theorem IsHoled.degree_eq {R L : TwistedHalf f.toFun A c} [MeasurableSpace R.toPiece]
    [BorelSpace R.toPiece] [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] {m : Fin 2 → ℤ}
    {Z : PuncturedPlane 1} {φ : (torusHalf (.whole 1) m).toPiece → R.toPiece}
    {j : L.toPiece → R.toPiece} {ψ : (torusHalf Z m).toPiece → L.toPiece}
    (h : IsHoled R (torusFill Z m) φ L j ψ) (hR : R.card = 0) (hφ : Piece.IsPart φ)
    (hφc : Piece.CarriesField φ (fun _ => unitI) R.complexField) (hφR : ∀ x, R.neckTime (φ x) = -1)
    (Q : TwistedHalf (fun i y => -f.toFun i y) (fun y => -A y) c)
    {ht : IsTwist f.toFun pairTwist} {δ : ℝ} (hδ : Function.Injective (perturbed (twistedValue
      (twistForm pairTwist) imaginaryForms f.isFrame) (sliceOperator ht f.isFrame)
        (δ • ContinuousLinearMap.id ℝ _))) : L.degree δ = R.degree δ := by
  obtain ⟨o', ⟨e, he, he'⟩, hf⟩ := exists_orientedFrame (isLocalFrameOn_neg_fun f.isFrame)
  obtain rfl : e = _ := hf
  borelize Q.toPiece.carrier
  have hQ : IsFredholm (Q.weightedOperator (-δ)) := isFredholm_weightedOperator
    (f := ⟨_, he, he'⟩) (ht := ht.neg) Q
      (injective_sliceOperator_add_neg (f' := ⟨_, he, he'⟩) rfl hδ)
  have hm := memLp_deformationPotential_zero
  obtain ⟨T₁, h1⟩ := exists_index_zero_eq (L := R) (R := Q) (R.isFredholm_weightedOperator hδ) hQ
  obtain ⟨T₂, h2⟩ := exists_index_zero_eq (L := L) (R := Q) (L.isFredholm_weightedOperator hδ) hQ
  obtain ⟨T, hT⟩ : ∃ T, max T₁ T₂ ≤ T ∧ 1 ≤ T := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨X, i, k, hX⟩ := R.exists_isUnion Q hT.2
  obtain ⟨Y, i', k', hY⟩ := L.exists_isUnion Q hT.2
  have h3 := (h1 X i k T ((le_max_left _ _).trans hT.1) hX (isConnection_zero _) (hm X)).2
  have h4 := (h2 Y i' k' T ((le_max_right _ _).trans hT.1) hY (isConnection_zero _) (hm Y)).2
  -- the torus is cut out
  have hφX := hX.isPart_comp hφ fun x => (hφR x).trans_lt (by norm_num)
  obtain ⟨C, l, hC⟩ := X.exists_isComplement_torusHalf hφX.1 (hφX.2 hφc)
  borelize C.toPiece.carrier
  borelize (torusHalf (.whole 1) m).toPiece.carrier
  borelize (torusHalf Z m).toPiece.carrier
  obtain ⟨δ', d, hδC, hd⟩ := exists_degree_torusHalf_eq (k := 1) m
  obtain ⟨T₃, h5⟩ := exists_index_zero_eq (hδC C) (hd (.whole 1)).1
  obtain ⟨T₄, h6⟩ := exists_index_zero_eq (hδC C) (hd Z).1
  obtain ⟨T', hT'⟩ : ∃ T, max T₃ T₄ ≤ T ∧ 1 ≤ T := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨X', G, i₁, k₁, hX', ⟨hG, hGs, -, K, hK, hGK⟩, -⟩ := hC.exists_isUnion T' hT'.2
  obtain ⟨Y', i₂, k₂, hY'⟩ := C.exists_isUnion (torusHalf Z m) hT'.2
  have h7 := (h5 X' i₁ k₁ T' ((le_max_left _ _).trans hT'.1) hX' (isConnection_zero _) (hm X')).2
  have h8 := (h6 Y' i₂ k₂ T' ((le_max_right _ _).trans hT'.1) hY' (isConnection_zero _) (hm Y')).2
  rw [(hd _).2] at h7 h8
  -- the spaces are the same
  obtain ⟨F, hF, hFr, hFψ, K', hK', hFK⟩ :=
    h.exists_isPart hR (isNeckPart_torusFill Z m) hφ hφR hX hY
  obtain ⟨ι, hι, hιs, hιK⟩ := hC.exists_surjective hφX.1 hY' (isNeckPart_torusFill Z m) hF hFr
    (hY.isPart_comp h.isPart_end fun x => by
      rw [h.neckTime_eq, h.apply_end, hφR]
      norm_num).1 hFψ hFK
  have h9 := hG.index_zero_eq hGs hK hGK (h0 := isConnection_zero _) (hm0 := hm X')
    (h0' := isConnection_zero _) (hm0' := hm X)
  have h10 := hι.index_zero_eq hιs hK' hιK (h0 := isConnection_zero _) (hm0 := hm Y)
    (h0' := isConnection_zero _) (hm0' := hm Y')
  linarith

end Degree

end TwistedHalf

end FurtherProofs.PropertyP
