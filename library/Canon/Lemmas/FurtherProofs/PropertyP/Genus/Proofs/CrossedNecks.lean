/-
Two twisted spaces with copies of a surface of genus two are joined crosswise.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.CrossedNumbers
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.CrossedRests
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.Letters
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.NeckGrowth
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.NeckRests
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.NeckTerms
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TorusInsertion
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TorusTrade
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SidePlaces
import Canon.Lemmas.FurtherProofs.PropertyP.Number.Proofs.CurveLabel

/-!
# Spaces which are joined crosswise at necks of genus two

Two twisted spaces are cut at necks around the same surface of genus two, and the inner half of each
neck is joined to the outer half of the other one.  If the numbers of solutions for both spaces are
not zero for some copies of the surface in the necks, then the number for the new space is not zero
for some copies of the surface in its two necks.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.IsCylinder.exists_number_exchange_ne_zero`
* `FurtherProofs.PropertyP.SurfaceNeck.exists_number_exchange_ne_zero`
-/

open scoped Manifold ContDiff Quaternion
open Set Function Manifold TopologicalSpace
open FarTopology.InstantonClosed SpectralFlow FloerAnalysis.Diag.Hyperelliptic
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MulAction (Fin 2 → ℤˣ) N] [MeasurableSpace N] [BorelSpace N]
  [CompactSpace N] [T2Space N] [ConnectedSpace N]
  {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {K : SurfaceNeck} {Φ : ℝ × N → K.piece}
  {X : Bool → TwistedSpace} {Z Y : TwistedSpace} {e : ∀ i, (X i).toPiece → Z.toPiece}
  {k : ∀ i, K.piece → (X i).toPiece} {d : Bool → K.piece → Y.toPiece} {V : Opens Z.toPiece}
  {hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V} {ι : Z.toPiece.restrict V hV → Y.toPiece}
  {d₁ d₂ : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}

/-- **Two spaces are joined crosswise** at necks which are products of the line and a framed
three-manifold.  There are at least five copies of the surface in each neck. -/
theorem SurfaceNeck.IsCylinder.exists_number_exchange_ne_zero (hK : K.IsCylinder Φ f.toFun)
    (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d₁ d₂ up low)
    (hZ : Z.IsSum X e) (hX : ∀ i, (X i).IsConnected) (hY : Y.IsConnected)
    (hk : ∀ i, K.IsIn (X i) (k i)) (hkc : ∀ i, (K.cut (hk i).isPart).IsConnected)
    (hVe : ∀ i x, e i x ∈ V ↔ x ∈ K.outside (hk i).isPart)
    (h : K.IsExchange (fun i => e i ∘ k i) (fun i => e (!i) ∘ k (!i)) d ι) {m : Bool → ℕ}
    (hm : ∀ i, number (X i) (K.places (hk i).isPart (m i + 5)) ≠ 0) :
    ∃ n : Bool → ℕ, number Y (K.allPlaces (fun i => (h.isIn i).isPart) fun j => n j + 1) ≠ 0 := by
  have ht : IsTwist f.toFun pairTwist := hN.isTwist
  obtain ⟨A, b, π, L, M, j, g, g', ε, ε', ⟨hA, hA', hAg⟩, ⟨hb, hb', hbg⟩, hπ, hπ', hM, hL, hM'⟩ :=
    hK.exists_isRest_exchange f.isFrame ht hZ hX hY hk hkc hVe h
  -- the terms
  obtain ⟨T, hT, hTr⟩ := hN.exists_hasSignLevels (e := f) ht zero_mem_symmOps
  obtain ⟨δ, hδ₀, hδ⟩ := exists_forall_injective_sign ht
  replace hδ := hδ δ ⟨hδ₀, le_rfl⟩
  obtain ⟨Ψ, hΨ⟩ := hN.exists_isColumnSystem
  let W := lowStrip (Fin 2 → ℤˣ) low
  have hW : IsOpen W := isOpen_lowStrip hN.isSheet_low fun g => (ht.contMDiff_smul g).continuous
  have hW' : W.Nonempty := ⟨low (columnCoord 0), 1, columnCoord 0, columnCoord_mem 0,
    (one_smul _ _).symm⟩
  have hWG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ W, g • y ∈ W := fun g y hy => smul_mem_lowStrip g hy
  -- the letter
  obtain ⟨n₁, h1⟩ := hK.isMiddleSurface.exists_letters (Y := Unit) (A := fun _ => A)
    (c := fun _ => b) (T := fun _ _ => T 1) (fun _ => hA) (fun _ => hA') (fun _ => hAg)
    (fun _ => hb) (fun _ => hb')
    (fun _ => hbg) (fun _ _ => (hTr 1).2) (fun _ _ => (hTr 1).1) zero_mem_symmOps hδ hΨ hW hW' hWG
  -- the rests
  let ν := Equiv.ofBijective _ (bijective_crossed_ends hπ')
  let _ : ∀ E : Type, MeasurableSpace (Sheets E N) := fun E => borel _
  have : ∀ E : Type, BorelSpace (Sheets E N) := fun E => ⟨rfl⟩
  let _ : ∀ a, MeasurableSpace (M a).toPiece := fun a => borel _
  have : ∀ a, BorelSpace (M a).toPiece := fun a => ⟨rfl⟩
  borelize (L.toPiece : Type)
  have : IsEmpty (Σ a, Fin ([] : List (Place (M a).toPiece)).length) := ⟨fun i => i.2.elim0⟩
  have : IsEmpty (Fin ([] : List (Place L.toPiece)).length) := Fin.isEmpty
  obtain ⟨n₂, h2⟩ := TwistedHalf.IsSum.exists_forall_isRegular (ν := ν) (σ := Prod.snd)
    (T := fun _ => T 1) (n := fun _ => []) (l := []) (i := Equiv.equivOfIsEmpty _ _) hM
    (fun a => isLocalFrameOn_sheetsFrame f.isFrame) (isLocalFrameOn_sheetsFrame f.isFrame)
    (fun _ => (hTr 1).1) zero_mem_symmOps hδ hΨ hW hWG (fun a => (hM' a).exists_neck_mem (hX a))
    (fun _ => .nil) (by simp) (fun a i => i.elim0)
  obtain ⟨r₁, h1⟩ := h1 (max n₁ n₂) (le_max_left _ _)
  obtain ⟨r₂, h2⟩ := h2 (max n₁ n₂) (le_max_right _ _)
  obtain ⟨p, h1⟩ := h1 (max r₁ r₂) (le_max_left _ _)
  obtain ⟨P, C, Z', _, q, z, ξ, w, P', C', q', z', ξ', w', h2, h3, h4, h5⟩ :=
    h2 (max r₁ r₂) (le_max_right _ _)
  obtain ⟨hp, hpr, hpG⟩ := h1 ()
  obtain ⟨t, τ, htt, htr, hτ⟩ := NetPiece.exists_isTube (ϑ := Fin (max n₁ n₂)) hA hA' hAg hb hb' hbg
    (hTr 1).2 (hTr 1).1 zero_mem_symmOps hδ hW hW' hWG (max r₁ r₂)
  refine hK.exists_number_ne_zero (P := fun a => (M a).netPiece
    (isLocalFrameOn_sheetsFrame f.isFrame) Sheets.mk (P a) (C a) (q a) (z a) (ξ a) (w a))
    (O := L.netPiece (isLocalFrameOn_sheetsFrame f.isFrame) Sheets.mk P' C' q' z' ξ' w')
    (fun a => (hM' a).netPiece_sheets (η := Equiv.prodCongr (Equiv.refl Unit) tubeEnd.symm)
      (e := fun _ => k a) (A := fun _ => A) (c := fun _ => b) (fun l y => congrArg (Sheets.mk · y)
      (Prod.ext rfl (tubeEnd.apply_symm_apply l.2))) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (hX a) (fun _ => (hk a).isPart) Subsingleton.pairwise
      (isLocalFrameOn_sheetsFrame f.isFrame) (by simp))
    (hL.netPiece_sheets (η := Equiv.refl _) (e := d) (A := fun _ => A) (c := fun _ => b)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hY
      (fun i => (h.isIn i).isPart) (fun _ _ => h.disjoint)
      (isLocalFrameOn_sheetsFrame f.isFrame) (by simp))
    (fun _ => rfl) rfl hπ hπ' (Equiv.refl _) h4 (fun v => ⟨_, _, _, h5 v, fun _ _ _ => rfl⟩)
    hp htt hδ (SliceTerm.signFlow ht 0 δ) (hTr 1).1.isLoopSum h2 h3 (hpG.symm ▸ hpr) htr τ hτ
    (fun v => ?_) hm
  obtain ⟨w, j, hw, hl⟩ := hp.exists_isTube
  exact hT.eq_nextSigns (σ := fun _ => 1) hp.hasEnds hw.card_eq hl.length_eq.symm hpr v

/-- **Two spaces are joined crosswise** at necks around a surface of genus two.  If the numbers for
both spaces with copies of the surface are not zero, then the same holds for the new space. -/
theorem SurfaceNeck.exists_number_exchange_ne_zero (hK : K.complexity = 2) {B : BandedSurface}
    {R : ℚ} (hB : B.neck.HasRate number R) (hR : R ≠ 0) (hZ : Z.IsSum X e)
    (hX : ∀ i, (X i).IsConnected) (hY : Y.IsConnected) (hk : ∀ i, K.IsIn (X i) (k i))
    (hkc : ∀ i, (K.cut (hk i).isPart).IsConnected)
    (hVe : ∀ i x, e i x ∈ V ↔ x ∈ K.outside (hk i).isPart)
    (h : K.IsExchange (fun i => e i ∘ k i) (fun i => e (!i) ∘ k (!i)) d ι)
    (hn : ∀ i, ∃ m, number (X i) (K.places (hk i).isPart (m + 1)) ≠ 0) :
    ∃ m m', number Y (K.places (h.isIn false).isPart (m + 1) ++
      K.places (h.isIn true).isPart (m' + 1)) ≠ 0 := by
  obtain ⟨up, low, α, n, u, -, hD, -⟩ := exists_isFramedDoubleTorus_curve
  obtain ⟨oR⟩ := StableMappingClass.Moduli.exists_orientation_real (Curve 2)
  obtain ⟨Φ, hΦ, -⟩ := SurfaceNeck.exists_isCylinder oR (isOfType 2) hD K hK
  obtain ⟨d₁, d₂, p, q, hN, -⟩ := hD.exists_isFramedNeck 0
  have := hN.preconnectedSpace
  have : ConnectedSpace (circleProductRoots α 0).Cover := { toNonempty := ⟨p 0⟩ }
  have : CompactSpace (circleProductRoots α 0).Cover :=
    ⟨by simpa using RootData.isCompact_preimage_proj (a := circleProductRoots α 0) isCompact_univ⟩
  borelize (circleProductRoots α 0).Cover
  obtain ⟨o, f, hf⟩ := exists_orientedFrame
    (f := (circleProductRoots α 0).liftFrame (circleProductFrame n u))
    (RootData.isLocalFrameOn_liftFrame (isLocalFrameOn_circleProductFrame hD.isStableFrame))
  rw [← hf] at hΦ hN
  choose m hm using hn
  have h1 : ∀ i, number (X i) (K.places (hk i).isPart (m i + 4 + 5)) ≠ 0 := fun i => by
    have h1 := hasTrades_number.apply_places_add_nine isInvariant_number vanishesOnTori_number hB hR
      hK (hk i).isPart K.isStableFrame.contMDiff_normalField K.isStableFrame.normal_mul_self
      (hk i).carriesField (hX i) (l := []) .nil (by simp) (m i)
    rw [List.append_nil, List.append_nil] at h1
    have h2 := h1.trans_ne (mul_ne_zero (pow_ne_zero 2 (Rat.cast_ne_zero.2 hR))
      (Int.cast_ne_zero.2 (hm i)))
    exact_mod_cast h2
  obtain ⟨n, h2⟩ := hΦ.exists_number_exchange_ne_zero hN hZ hX hY hk hkc hVe h h1
  refine ⟨n false, n true, ?_⟩
  rwa [number_perm (l' := K.allPlaces (fun i => (h.isIn i).isPart) fun j => n j + 1)
    (Multiset.coe_eq_coe.1 (by
      rw [K.coe_allPlaces, Fintype.sum_bool, ← Multiset.coe_add, add_comm]))]

end FurtherProofs.PropertyP
