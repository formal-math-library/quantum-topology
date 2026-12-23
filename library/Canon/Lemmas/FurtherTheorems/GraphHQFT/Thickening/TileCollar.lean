/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Face
import Canon.Lemmas.Manifold.FollowPush
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Collar.Box
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Collar.Squeeze
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.Germ
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.TileIsotopy

/-!
# Tiles of thick boxes in the boundary

A thick box that ends on the boundary has a tile there.  The boundary has a collar that follows the
lines of finitely many boxes with disjoint tiles, and the tiles are parametrised parts of the
boundary surface.

## Main definitions

* `FurtherTheorems.GraphHQFT.Thickening.tile`: the coordinates of the points of a tile.

## Main results

* `FurtherTheorems.GraphHQFT.Thickening.exists_collar_faces`: collars that follow boxes.
* `FurtherTheorems.GraphHQFT.Thickening.exists_isPatch_face`: tiles as parametrised parts.
* `FurtherTheorems.GraphHQFT.Thickening.face_deriv`: the parametrisations by two boxes with the same
  middle and the same direction of the framing there.
-/

open Set Filter Function Topology Manifold RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphHQFT.Thickening

open FurtherTheory.GraphHQFT (IsThick within face isThick_face)
open FieldTheoryResults.SurgeryHQFT (box)

/-- The coordinates of the points of a tile. -/
def tile : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | q 0 ∈ Icc (0 : ℝ) 1 ∧ q 1 ∈ Icc (-1 : ℝ) 1}

/-- The coordinates of the middle of a tile. -/
def tileMid : EuclideanSpace ℝ (Fin 2) :=
  !₂[1 / 2, 0]

theorem tileMid_mem : tileMid ∈ tile := by
  constructor <;> constructor <;> norm_num [tileMid]

theorem convex_tile : Convex ℝ tile :=
  ((convex_Icc (0 : ℝ) 1).linear_preimage
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap).inter
      ((convex_Icc (-1 : ℝ) 1).linear_preimage
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap)

theorem isCompact_tile : IsCompact tile := by
  have hc : IsCompact (univ.pi ![Icc (0 : ℝ) 1, Icc (-1 : ℝ) 1]) :=
    isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc
  convert (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isCompact_preimage.2 hc
  exact Set.ext fun q => by simp [tile, Fin.forall_fin_two]

variable {W : HQFT.Cobordism.{0} 2}

theorem level_mem_Icc (e : Bool) : level e ∈ Icc (0 : ℝ) 1 := by
  cases e <;> simp [level]

theorem mem_box_of_tile (e : Bool) {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ tile) :
    (q 0, level e, q 1) ∈ box :=
  ⟨hq.1, level_mem_Icc e, hq.2⟩

theorem continuousOn_face {A : ℝ × ℝ × ℝ → W.W} {e : Bool} (hA : IsThick W {e} A) :
    ContinuousOn (face A e) tile := fun _ hq =>
  (isThick_face hA rfl (mem_box_of_tile e hq)).1.continuousAt.continuousWithinAt

variable {ι : Type*} [Finite ι] {e : ι → Bool} {A : ι → ℝ × ℝ × ℝ → W.W}

/-- Disjoint tiles have disjoint neighbourhoods. -/
theorem exists_face_nhds (hA : ∀ j, IsThick W {e j} (A j))
    (hd : Pairwise fun i j => Disjoint (face (A i) (e i) '' tile) (face (A j) (e j) '' tile)) :
    ∃ O : ι → Set W.W, (∀ j, IsOpen (O j)) ∧ (∀ j, MapsTo (face (A j) (e j)) tile (O j)) ∧
      Pairwise fun i j => Disjoint (O i) (O j) := by
  have hc : ∀ j, IsCompact (face (A j) (e j) '' tile) := fun j =>
    isCompact_tile.image_of_continuousOn (continuousOn_face (hA j))
  obtain ⟨O, hO, hOd⟩ := Pairwise.exists_mem_filter_of_disjoint
    (l := fun j => 𝓝ˢ (face (A j) (e j) '' tile))
    fun i j hij => separatedNhds_iff_disjoint.1
      (SeparatedNhds.of_isCompact_isCompact (hc i) (hc j) (hd hij))
  exact ⟨fun j => interior (O j), fun j => isOpen_interior, fun j q hq =>
    subset_interior_iff_mem_nhdsSet.2 (hO j) (mem_image_of_mem _ hq),
    fun i j hij => (hOd hij).mono interior_subset interior_subset⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] {i : M → W.W}

/-- **Collars that follow thick boxes** with disjoint tiles. -/
theorem exists_collar_faces [CompactSpace M] (hA : ∀ j, IsThick W {e j} (A j))
    (hd : Pairwise fun i j => Disjoint (face (A i) (e i) '' tile) (face (A j) (e j) '' tile))
    (hi : ContMDiff (𝓡 2) (𝓡∂ (2 + 1)) ∞ i) (hii : Injective i)
    (hib : ∀ x, (𝓡∂ (2 + 1)).IsBoundaryPoint (i x))
    (hid : ∀ x, Injective (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) i x)) :
    ∃ (c : EuclideanHalfSpace 1 × M → W.W) (ε : ℝ), 0 < ε ∧
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c ∧ Injective c ∧
      (∀ x, c (halfLineMk 0, x) = i x) ∧
      ∀ j, ∀ q ∈ tile, ∀ x, i x = face (A j) (e j) q → ∀ t, halfLineCoord t ≤ ε →
        c (t, x) = A j (q 0, inward (e j) (halfLineCoord t), q 1) := by
  obtain ⟨O, hO, hOt, hOd⟩ := exists_face_nhds hA hd
  have hOt' : ∀ j, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, A j (p.1, level (e j), p.2) ∈ O j :=
    fun j p hp => by
      have h : !₂[p.1, p.2] ∈ tile := ⟨hp.1, hp.2⟩
      exact hOt j h
  choose θ K ε hε hK hKθ hg using fun j => exists_boxCollar (hA j) (hO j) (hOt' j)
  obtain ⟨ε₀, hε₀, hε₀'⟩ : ∃ ε₀ > 0, ∀ j, ε₀ ≤ ε j := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨1, one_pos, fun j => h.elim j⟩
    · obtain ⟨j, hj⟩ := Finite.exists_min ε
      exact ⟨ε j, hε j, hj⟩
  obtain ⟨κ₀, hκ₀, hκ₀d, hκ₀i, hκ₀l⟩ := exists_contDiff_squeeze hε₀
  have hκ₀0 : κ₀ 0 = 0 := hκ₀i 0 (by positivity)
  set g : ι → EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 2) → W.W := fun j =>
    boxCollar (A j) (e j) (θ j) κ₀ with hgdef
  choose hgl hgi hgO hgb using fun j => hg j κ₀ hκ₀ hκ₀d hκ₀0 fun t => (hκ₀l t).trans_le (hε₀' j)
  obtain ⟨Ψ, hΨ, hN⟩ := exists_isBoundaryPush_follow (m := 2) (g := g) hgl hgi
    (fun j l hjl => (hOd hjl).mono (hgO j) (hgO l)) hK
  choose N hNo hKN hN using hN
  set c₀ : EuclideanHalfSpace 1 × M → W.W := fun p => Ψ (p.1, i p.2) with hc₀
  have hc₀0 : ∀ x, c₀ (halfLineMk 0, x) = i x := fun x => hΨ.zero _
  obtain ⟨ε₁, hε₁, hsq⟩ := exists_collar_of_squeeze (c₀ := c₀)
    (hΨ.contMDiff.comp (contMDiff_fst.prodMk (hi.comp contMDiff_snd)))
    (by simpa only [hc₀0] using hii) (by simpa only [hc₀0] using hib)
    (bijective_mfderiv_of_normalSpeed_pos hΨ.contMDiff hΨ.zero hΨ.normalSpeed_pos hi hib hid)
  obtain ⟨κ, hκ, hκd, hκi, hκl⟩ := exists_contDiff_squeeze
    (lt_min hε₁ (show 0 < ε₀ / 4 by positivity))
  have hκ0 : κ 0 = 0 := hκi 0 (by positivity)
  have hκc : ∀ t, halfLineCoord (halfLineMap κ t) = κ (halfLineCoord t) := fun t =>
    halfLineCoord_map (hκ0 ▸ (strictMono_of_deriv_pos hκd).monotone (halfLineCoord_nonneg t))
  obtain ⟨hl, hinj⟩ := hsq κ hκ hκd hκ0 fun t => (hκl t).trans_le (min_le_left _ _)
  refine ⟨_, min ε₁ (ε₀ / 4) / 4, by positivity, hl, hinj, fun x => ?_,
    fun j q hq x hx t ht => ?_⟩
  · have h0 : halfLineMap κ (halfLineMk 0) = halfLineMk 0 := halfLine_ext (by
      rw [hκc, halfLineCoord_mk_of_nonneg le_rfl, hκ0])
    show c₀ (halfLineMap κ (halfLineMk 0), x) = i x
    rw [h0, hc₀0]
  · obtain ⟨q', hq', hqq⟩ := hKθ j (q 0, q 1) ⟨hq.1, hq.2⟩
    have hx' : i x = g j (halfLineMk 0, q') := by
      rw [hx]
      show A j _ = A j ((θ j q').1, inward (e j) (κ₀ (halfLineCoord (halfLineMk 0))), (θ j q').2)
      rw [halfLineCoord_mk_of_nonneg le_rfl, hκ₀0, hqq]
      cases e j <;> simp [inward, level]
    show Ψ (halfLineMap κ t, i x) = _
    rw [hx', hN j _ (hKN j hq')]
    show A j ((θ j q').1, inward (e j) (κ₀ (halfLineCoord (halfLineMap κ t))), (θ j q').2) = _
    rw [hκc, hκ₀i _ ((hκl _).le.trans (min_le_right _ _)), hκi _ ht, hqq]

/-- The derivative of the parametrisation of a face. -/
theorem hasMFDerivAt_face {f : ℝ × ℝ × ℝ → W.W} {e : Bool} {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ f (U ∩ within {e}))
    {q : EuclideanSpace ℝ (Fin 2)} (hq : (q 0, level e, q 1) ∈ U) :
    ContMDiffAt (𝓡 2) (𝓡∂ (2 + 1)) ∞ (face f e) q ∧
      HasMFDerivAt (𝓡 2) (𝓡∂ (2 + 1)) (face f e) q ((derivUpTo {e} f (q 0, level e, q 1)).comp
        ((EuclideanSpace.proj 0).prod ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).prod
          (EuclideanSpace.proj 1)))) := by
  let J : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ × ℝ := fun q => (q 0, level e, q 1)
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ × ℝ := (EuclideanSpace.proj 0).prod
    ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).prod (EuclideanSpace.proj 1))
  have hw : ∀ q, J q ∈ within {e} := fun q =>
    ⟨fun _ => (level_mem_Icc e).1, fun _ => (level_mem_Icc e).2⟩
  have hJ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ J := by
    refine ContDiff.contMDiff ?_
    fun_prop
  have hJU : ∀ᶠ q' in 𝓝 q, J q' ∈ U ∩ within {e} := by
    filter_upwards [hJ.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hq)] with q' h
    exact ⟨h, hw _⟩
  refine ⟨ContMDiffWithinAt.contMDiffAt (s := {q' | J q' ∈ U ∩ within {e}})
    ((hs _ ⟨hq, hw q⟩).comp q (hJ q).contMDiffWithinAt fun q' h => h) hJU, ?_⟩
  have h₁ : HasFDerivAt J L q := by
    have h : J = fun q => (0, level e, 0) + L q := funext fun q => by simp [J, L]
    rw [h]
    exact L.hasFDerivAt.const_add _
  have h₂ : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) f (within {e}) (J q) :=
    ((hs _ ⟨hq, hw q⟩).mdifferentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hq)) self_mem_nhdsWithin)
  exact hasMFDerivWithinAt_univ.1 (HasMFDerivWithinAt.comp (s := univ) (u := within {e}) q
    h₂.hasMFDerivWithinAt h₁.hasMFDerivAt.hasMFDerivWithinAt fun q' _ => hw q')

omit [IsManifold (𝓡 2) ∞ M] in
/-- **The tile of a thick box is a parametrised part** of a surface that contains the boundary
near it. -/
theorem exists_isPatch_face {f : ℝ × ℝ × ℝ → W.W} {e : Bool} (hf : IsThick W {e} f)
    {c : EuclideanHalfSpace 1 × M → W.W}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hci : Injective c)
    (hc0 : ∀ x, c (halfLineMk 0, x) = i x) {O : Set W.W} (hO : IsOpen O)
    (hi : O ∩ (𝓡∂ (2 + 1)).boundary W.W ⊆ range i) (hfO : MapsTo (face f e) tile O) :
    ∃ (Q : EuclideanSpace ℝ (Fin 2) → M) (U : Set (EuclideanSpace ℝ (Fin 2))), IsPatch (𝓡 2) Q U ∧
      tile ⊆ U ∧ ∀ q ∈ U, i (Q q) = face f e q ∧ face f e q ∈ O := by
  obtain ⟨V, hV, hbV, hs, hinj, H⟩ := hf
  have hw : ∀ s z : ℝ, (s, level e, z) ∈ within {e} := fun s z =>
    ⟨fun _ => (level_mem_Icc e).1, fun _ => (level_mem_Icc e).2⟩
  set U₀ : Set (EuclideanSpace ℝ (Fin 2)) := {q | (q 0, level e, q 1) ∈ V} with hU₀
  have hU₀o : IsOpen U₀ := hV.preimage (by fun_prop)
  have hfs : ContinuousOn (face f e) U₀ := fun q hq =>
    (hasMFDerivAt_face hV hs hq).1.continuousAt.continuousWithinAt
  set U : Set (EuclideanSpace ℝ (Fin 2)) := U₀ ∩ face f e ⁻¹' O with hU
  have hUo : IsOpen U := hfs.isOpen_inter_preimage hU₀o hO
  have hx : ∀ q ∈ U, ∃ x, i x = face f e q := fun q hq =>
    hi ⟨hq.2, (H _ ⟨hq.1, hw _ _⟩).2.1.2 ⟨e, rfl, rfl⟩⟩
  have htU : tile ⊆ U := fun q hq => ⟨hbV (mem_box_of_tile e hq), hfO hq⟩
  obtain ⟨x₀, -⟩ := hx tileMid (htU tileMid_mem)
  have : Nonempty (EuclideanHalfSpace 1 × M) := ⟨(halfLineMk 0, x₀)⟩
  set Q : EuclideanSpace ℝ (Fin 2) → M := fun q => (invFun c (face f e q)).2 with hQ
  have hQi : ∀ q ∈ U, i (Q q) = face f e q ∧ face f e q = c (halfLineMk 0, Q q) := fun q hq => by
    obtain ⟨x, hx⟩ := hx q hq
    have h : Q q = x := by
      rw [hQ]
      simp only
      rw [← hx, ← hc0, leftInverse_invFun hci]
    rw [h, hc0]
    exact ⟨hx, hx.symm⟩
  have hQs : ∀ q ∈ U, ContMDiffAt (𝓡 2) (𝓡 2) ∞ Q q := fun q hq => by
    have h := contMDiffAt_of_leftInverse_of_isLocalDiffeomorph hc (leftInverse_invFun hci)
      (halfLineMk 0, Q q)
    rw [← (hQi q hq).2] at h
    exact (h.comp q (hasMFDerivAt_face hV hs hq.1).1).snd
  refine ⟨Q, U, ⟨hUo, fun q hq => (hQs q hq).contMDiffWithinAt, fun q hq q' hq' h => ?_,
    fun q hq => ?_⟩, htU, fun q hq => ⟨(hQi q hq).1, hq.2⟩⟩
  · have h₁ := (hQi q hq).2.trans ((congrArg (fun x => c (halfLineMk 0, x)) h).trans
      (hQi q' hq').2.symm)
    have h₂ := hinj ⟨hq.1, hw _ _⟩ ⟨hq'.1, hw _ _⟩ h₁
    ext k
    fin_cases k
    exacts [congrArg Prod.fst h₂, congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h₂]
  · have his : ContMDiff (𝓡 2) (𝓡∂ (2 + 1)) ∞ i := by
      rw [show i = fun x => c (halfLineMk 0, x) from funext fun x => (hc0 x).symm]
      exact hc.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) Q q
    have hD : HasMFDerivAt (𝓡 2) (𝓡 2) Q q D :=
      ((hQs q hq).mdifferentiableAt (by simp)).hasMFDerivAt
    have h₁ := ((his (Q q)).mdifferentiableAt (by simp)).hasMFDerivAt.comp q hD
    have h₂ := hasMFDerivAt_unique h₁ ((hasMFDerivAt_face hV hs hq.1).2.congr_of_eventuallyEq
      (eventually_of_mem (hUo.mem_nhds hq) fun q' hq' => (hQi q' hq').1))
    have h₃ : Injective D := fun v w hvw => by
      have h := congrArg (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) i (Q q)) hvw
      have h := (DFunLike.congr_fun h₂ v).symm.trans (h.trans (DFunLike.congr_fun h₂ w))
      have h := (H _ ⟨hq.1, hw _ _⟩).1 h
      ext k
      fin_cases k
      exacts [congrArg Prod.fst h, congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h]
    exact ⟨h₃, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 h₃⟩

omit [IsManifold (𝓡 2) ∞ M] in
/-- **Two boxes with the same middle and the same direction of the framing there.**  The derivatives
of the parametrisations of the boundary surface by their tiles agree in the direction of the framing
up to a positive factor, and no vector is turned back between them. -/
theorem face_deriv {A B : ℝ × ℝ × ℝ → W.W} {e : Bool} (hA : IsThick W {e} A) (hB : IsThick W {e} B)
    (hs : SameRay ℝ (speed fun z => A (1 / 2, level e, z)) (speed fun z => B (1 / 2, level e, z)))
    (hi : ContMDiff (𝓡 2) (𝓡∂ (2 + 1)) ∞ i) {Q R : EuclideanSpace ℝ (Fin 2) → M}
    (hQ : ∀ᶠ q in 𝓝 tileMid, i (Q q) = face A e q) (hR : ∀ᶠ q in 𝓝 tileMid, i (R q) = face B e q)
    (hQR : Q tileMid = R tileMid)
    {A' B' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hA' : HasMFDerivAt (𝓡 2) (𝓡 2) Q tileMid A') (hB' : HasMFDerivAt (𝓡 2) (𝓡 2) R tileMid B') :
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ w, A' w + s • (B' w - A' w) = 0 → w = 0) ∧
      ∃ l > (0 : ℝ), B' (EuclideanSpace.single 1 1) = l • A' (EuclideanSpace.single 1 1) := by
  have hbox : ((tileMid 0, level e, tileMid 1) : ℝ × ℝ × ℝ) ∈ box := mem_box_of_tile e tileMid_mem
  have hw : ((tileMid 0, level e, tileMid 1) : ℝ × ℝ × ℝ) ∈ within {e} := box_subset_within _ hbox
  obtain ⟨-, hAb, hA₀⟩ := isThick_face hA rfl hbox
  obtain ⟨-, -, hB₀⟩ := isThick_face hB rfl hbox
  obtain ⟨U, hU, hbU, hA⟩ := hA
  obtain ⟨V, hV, hbV, hB⟩ := hB
  have hAi := (hA.2.2 _ ⟨hbU hbox, hw⟩).1
  have hAd := (hasMFDerivAt_face hU hA.1 (hbU hbox)).2
  have hBd := (hasMFDerivAt_face hV hB.1 (hbV hbox)).2
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv (𝓡 2) (𝓡∂ (2 + 1)) i (Q tileMid)
  have hD : HasMFDerivAt (𝓡 2) (𝓡∂ (2 + 1)) i (Q tileMid) D :=
    ((hi _).mdifferentiableAt (by simp)).hasMFDerivAt
  have hDA := hasMFDerivAt_unique hAd ((hD.comp tileMid hA').congr_of_eventuallyEq
    (hQ.mono fun q hq => hq.symm))
  have hDB := hasMFDerivAt_unique hBd ((HasMFDerivAt.comp tileMid (hQR ▸ hD)
    hB').congr_of_eventuallyEq (hR.mono fun q hq => hq.symm))
  have hAB : face A e tileMid = face B e tileMid := by
    rw [← hQ.self_of_nhds, ← hR.self_of_nhds, hQR]
  -- the derivatives have determinants of the same sign
  have hD₀ : ∀ v, D v 0 = 0 := fun v =>
    Bordism.HQFTBridge.mfderiv_apply_zero_of_mem_boundary hD.mdifferentiableAt
      (by rw [hQ.self_of_nhds]; exact hAb.self_of_nhds) v
  have hdet : 0 < LinearMap.det A'.toLinearMap * LinearMap.det B'.toLinearMap := by
    rw [hAd.mfderiv, hDA] at hA₀
    rw [hBd.mfderiv, hDB, ← hAB] at hB₀
    have h₁ : HQFT.boundaryOrientationDet (D.comp A') = _ :=
      HQFT.boundaryOrientationDet_comp_right hD₀ A'
    have h₂ : HQFT.boundaryOrientationDet (D.comp B') = _ :=
      HQFT.boundaryOrientationDet_comp_right hD₀ B'
    erw [h₁] at hA₀
    erw [h₂] at hB₀
    have h₃ := mul_pos hA₀ hB₀
    refine pos_of_mul_pos_right (a := (cond e (-1) 1 *
      (((W.orientation.sign (face A e tileMid) : ℤ) : ℝ) * HQFT.boundaryOrientationDet D)) ^ 2)
        (h₃.trans_eq (by ring)) (sq_nonneg _)
  have hcoord : ∀ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      LinearMap.det L.toLinearMap = L (EuclideanSpace.single 0 1) 0 *
        L (EuclideanSpace.single 1 1) 1 - L (EuclideanSpace.single 1 1) 0 *
          L (EuclideanSpace.single 0 1) 1 := fun L => by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
  -- the direction of the framing
  have he : ((EuclideanSpace.proj 0).prod ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).prod
      (EuclideanSpace.proj (𝕜 := ℝ) 1))) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) =
        (0, 0, 1) := by
    simp
  have hsA : speed (fun z => A (1 / 2, level e, z)) = D (A' (EuclideanSpace.single 1 1)) := by
    refine (IsThickOn.speed_eq hA hU ⟨hbU hbox, hw⟩ rfl).trans (Eq.trans ?_
      (DFunLike.congr_fun hDA (EuclideanSpace.single 1 1)))
    rw [← he]
    rfl
  have hsB : speed (fun z => B (1 / 2, level e, z)) = D (B' (EuclideanSpace.single 1 1)) := by
    refine (IsThickOn.speed_eq hB hV ⟨hbV hbox, hw⟩ rfl).trans (Eq.trans ?_
      (DFunLike.congr_fun hDB (EuclideanSpace.single 1 1)))
    rw [← he]
    rfl
  have hAb' : Bijective A' :=
    (LinearMap.equivOfDetNeZero A'.toLinearMap (left_ne_zero_of_mul hdet.ne')).bijective
  have hBb' : Bijective B' :=
    (LinearMap.equivOfDetNeZero B'.toLinearMap (right_ne_zero_of_mul hdet.ne')).bijective
  have hDi : Injective D := fun v w hvw => by
    obtain ⟨v, rfl⟩ := hAb'.2 v
    obtain ⟨w, rfl⟩ := hAb'.2 w
    have h := hAi ((DFunLike.congr_fun hDA v).trans (hvw.trans (DFunLike.congr_fun hDA w).symm))
    have h' : v = w := by
      ext k
      fin_cases k
      exacts [congrArg Prod.fst h, congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h]
    rw [h']
  have hne : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ≠ 0 := by simp
  rw [hsA, hsB] at hs
  obtain ⟨l, hl, h⟩ := hs.exists_pos_left ((map_ne_zero_iff D hDi).2
    ((map_ne_zero_iff A' hAb'.1).2 hne)) ((map_ne_zero_iff D hDi).2
      ((map_ne_zero_iff B' hBb'.1).2 hne))
  have hl' : B' (EuclideanSpace.single 1 1) = l • A' (EuclideanSpace.single 1 1) :=
    hDi (by rw [← h, map_smul])
  refine ⟨fun s hs w hw => ?_, l, hl, hl'⟩
  have hw' : w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 := by
    ext k
    fin_cases k <;> simp
  rw [hcoord, hcoord, hl'] at hdet
  rw [hw'] at hw
  simp only [map_add, map_smul, hl'] at hw
  have h₀ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hw
  have h₁ := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hw
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul]
    at h₀ h₁ hdet
  set a := A' (EuclideanSpace.single 0 1) 0
  set b := A' (EuclideanSpace.single 0 1) 1
  set c := A' (EuclideanSpace.single 1 1) 0
  set d := A' (EuclideanSpace.single 1 1) 1
  set a' := B' (EuclideanSpace.single 0 1) 0
  set b' := B' (EuclideanSpace.single 0 1) 1
  have hd₁ : 0 < (a * d - c * b) * (a' * d - c * b') :=
    pos_of_mul_pos_right (a := l) (hdet.trans_eq (by ring)) hl.le
  have hd₀ := left_ne_zero_of_mul hd₁.ne'
  have hd₂ : 0 < (a * d - c * b) * ((1 - s) * (a * d - c * b) + s * (a' * d - c * b')) := by
    have h₂ := sq_pos_of_ne_zero hd₀
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]
      exact h₂.trans_eq (by ring)
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2) h₂.le)
        (mul_pos h hd₁)).trans_eq (by ring)
  have hw₀ : w 0 = 0 := (mul_eq_zero.1 (show w 0 * ((1 - s) * (a * d - c * b) +
    s * (a' * d - c * b')) = 0 by linear_combination d * h₀ - c * h₁)).resolve_right
      (right_ne_zero_of_mul hd₂.ne')
  have hm : 0 < 1 - s + s * l := by
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]
      norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hs.2) (mul_pos h hl)
  rw [hw₀] at h₀ h₁
  have hw₁ : w 1 = 0 := (mul_eq_zero.1 (show w 1 * ((1 - s + s * l) * (a * d - c * b)) = 0 by
    linear_combination a * h₁ - b * h₀)).resolve_right (mul_ne_zero hm.ne' hd₀)
  rw [hw', hw₀, hw₁]
  simp

end FurtherTheorems.GraphHQFT.Thickening

end
