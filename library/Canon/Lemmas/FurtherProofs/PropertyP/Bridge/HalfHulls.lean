/-
The halves in the coverings of rings have hulls with the same coordinates on their necks.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.FilledRing
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.QuarterShell
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingHull
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingMirror
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingRefill
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingRetraction
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SlitCover
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ClampedHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Filling
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.RefilledRetraction

/-!
# Hulls of the halves in rings

The covering of the ring without smooth holes is retracted to a half in it.  So it is retracted to
the mirror image of the half, and the coverings with other fillings are retracted to the halves with
these fillings.  All these retractions have the same coordinates on the neck.

## Main definitions

* `FurtherProofs.PropertyP.TwistedHalf.IsHullMap`: the halves with other fillings.

## Main results

* `FurtherProofs.PropertyP.IsStrandMap.exists_ringHull`: the hulls.
* `FurtherProofs.PropertyP.TwistedHalf.IsRingHalf.isHullMap`,
  `FurtherProofs.PropertyP.SlitFilling.isHullMap`: the halves to which this applies.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate
open Set Function Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {W : Piece (Fin 2 → ℤˣ) pairTwist} {F : RingHole} {m : ℕ} {a b T : ℝ}
  {R R' : TwistedHalf f A c} {L L' : TwistedHalf f' A' c} {τ : R.toPiece → smoothRing.piece m}
  {τ' : R'.toPiece → W} {σ : L.toPiece → smoothRing.piece m} {σ' : L'.toPiece → W}
  {ρ : smoothRing.piece m → R.toPiece} {θ : smoothRing.piece m → smoothRing.piece m}
  {μ : W → smoothRing.piece m} {l : F.piece m → W}

namespace TwistedHalf

/-- The half `R'` lies in the piece `W`, which contains the covering of the ring with the hole `F`.
Off the halves `μ` identifies `W` with the covering of the ring in which the half `R` lies. -/
structure IsHullMap (τ : R.toPiece → smoothRing.piece m) (τ' : R'.toPiece → W)
    (μ : W → smoothRing.piece m) (l : F.piece m → W) : Prop where
  isPart_half : Piece.IsPart τ'
  isPartOn : Piece.IsPartOn μ (τ' '' R'.core)ᶜ
  image_eq : μ '' (τ' '' R'.core)ᶜ = (τ '' R.core)ᶜ
  map_neck (t : ℝ) (y : N) : 1 / 4 < t → μ (τ' (R'.neck (t, y))) = τ (R.neck (t, y))
  isPart_ring : Piece.IsPart l
  exists_isTubeCover : Surjective l ∨ ∃ L O, IsTubeCover l L O
  notMem (x : F.piece m) : 4 < ringHeight (F.base m x) → l x ∉ τ' '' R'.core
  base_eq (x : F.piece m) : 4 < ringHeight (F.base m x) →
    smoothRing.base m (μ (l x)) = F.base m x
  eq_zero (q : ℂ × ℂ) : 4 < ringHeight q → F q = 0 → smoothRing q = 0

/-- Every half in the ring without smooth holes is such a half. -/
theorem IsRingHalf.isHullMap (h : R.IsRingHalf (smoothRing.base m) τ) :
    IsHullMap (R' := R) (F := smoothRing) τ τ id id where
  isPart_half := h.isPart
  isPartOn := by
    refine (Piece.isPartOn_univ.2 Piece.IsPart.id).mono ((R.isCompact_neckTime_le h.card_eq _).image
      h.isPart.contMDiff.continuous).isClosed.isOpen_compl (fun g x hx => ?_) (subset_univ _)
    rintro ⟨z, hz, hzx⟩
    exact hx ⟨g⁻¹ • z, (R.isNeckTimeFunction.smul g⁻¹ z).trans_le hz, by
      rw [h.isPart.map_smul, hzx, inv_smul_smul]⟩
  image_eq := image_id _
  map_neck _ _ _ := rfl
  isPart_ring := Piece.IsPart.id
  exists_isTubeCover := .inl surjective_id
  notMem x hx := fun ⟨z, _, hz⟩ => (h.ringHeight_le z).not_gt (hz ▸ hx)
  base_eq _ _ := rfl
  eq_zero _ _ := id

/-- **Other fillings** give such halves. -/
theorem IsFilling.isHullMap {w : W → ℍ[ℝ]} {O : Opens W}
    {hO : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O, g • x ∈ O} {t : W → ℝ} {Φ : TorusEnd W.frame (Fin 2 → ℤˣ)}
    (h : IsFilling (R := R) (fun _ => unitI) w O μ t Φ τ τ')
    (hl : IsRingMap (smoothRing.base m) (F.base m) w O hO μ l)
    (hlc : ∃ L V, IsTubeCover l L V) (hμ : (μ '' O)ᶜ ⊆ τ '' R.core)
    (hR : R.IsRingHalf (smoothRing.base m) τ)
    (hF : ∀ q, 4 < ringHeight q → (F q = 0 ↔ smoothRing q = 0)) : IsHullMap τ τ' μ l where
  isPart_half := h.isPart_new
  isPartOn := h.isPartOn
  image_eq := by
    refine Subset.antisymm h.mapsTo.image_subset fun p hp => ?_
    obtain ⟨x, hx, rfl⟩ : p ∈ μ '' O := by
      by_contra h1
      exact hp (hμ h1)
    refine ⟨x, ?_, rfl⟩
    rintro ⟨z, hz, rfl⟩
    obtain ⟨v, hv⟩ := h.range_eq.subset ⟨z, rfl⟩ hx
    have h1 : 1 / 4 < R.neckTime v := not_le.1 fun h1 => hp ⟨v, h1, hv⟩
    obtain ⟨y, hy⟩ := R.isProductEnd.isNeckEnd.exists_eq v (show 0 < R.neckTime v by linarith)
    rw [← hy, ← h.apply_neck _ y h1] at hv
    have h2 := h.isPart_new.injective (hl.isPartOn.injOn (h.neck_mem y (by linarith)) hx hv)
    rw [← h2] at hz
    exact ((R'.isProductEnd.height (_, y) (by linarith)).symm.trans_le hz).not_gt h1
  map_neck := h.apply_neck
  isPart_ring := hl.isPart
  exists_isTubeCover := .inr hlc
  notMem x hx := by
    rintro ⟨z, -, hz⟩
    obtain ⟨v, hv⟩ := h.range_eq.subset ⟨z, rfl⟩ (hz ▸ hl.mem x hx)
    have h1 := hR.ringHeight_le v
    rw [hv, hz, hl.apply_eq x hx] at h1
    exact h1.not_gt hx
  base_eq := hl.apply_eq
  eq_zero q hq := (hF q hq).1

/-- Mirror images of halves before their necks. -/
private theorem image_core_subset (hσ : Injective σ)
    (hn : ∀ p, σ (L.neck p) = ringMirror m (τ (R.neck p)))
    (hr : ∀ x, ringMirror m (σ x) ∈ range τ) : σ '' L.core ⊆ ringMirror m '' (τ '' R.core) := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨v, hv⟩ := hr z
  refine ⟨τ v, ⟨v, ?_, rfl⟩, by rw [hv, ringMirror_ringMirror]⟩
  by_contra h1
  have h1 : 1 / 4 < R.neckTime v := not_le.1 h1
  obtain ⟨y, hy⟩ := R.isProductEnd.isNeckEnd.exists_eq v (show 0 < R.neckTime v by linarith)
  have h2 := hn (R.neckTime v, y)
  rw [hy, hv, ringMirror_ringMirror] at h2
  rw [← hσ h2] at hz
  exact ((L.isProductEnd.height (_, y) (by linarith)).symm.trans_le hz).not_gt h1

variable [Nonempty N]

private theorem nonempty_ringHull (hρ : R.IsRetraction τ a b ρ) (hT : 1 / 4 < T) (hTa : T < a)
    (hab : a < b) (hτ : ∀ x, ringHeight (smoothRing.base m (τ x)) ≤ 4) (hσ' : Piece.IsPart σ')
    (e : OpenPartialHomeomorph W (smoothRing.piece m)) (he : e.source = (σ' '' L'.core)ᶜ)
    (he' : e.target = (τ '' R.core)ᶜ) (hes : ContMDiffOn (𝓡 4) (𝓡 4) ∞ e e.source)
    (heg : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ e.source, e (g • x) = g • e x)
    (hn : ∀ t y, 1 / 4 < t → e (σ' (L'.neck (t, y))) = τ (R.neck (t, y))) (hl : Piece.IsPart l)
    (hlc : Surjective l ∨ ∃ L O, IsTubeCover l L O)
    (hle : ∀ x, 4 < ringHeight (F.base m x) → l x ∈ e.source)
    (him : ∀ x, 4 < ringHeight (F.base m x) →
      (smoothRing.base m (e (l x))).2.im = (F.base m x).2.im)
    (hlog : ∀ x, 4 < ringHeight (F.base m x) →
      Real.log ‖(smoothRing.base m (e (l x))).1‖ = Real.log ‖(F.base m x).1‖)
    (hls : (fun x => e (l x)) '' {x | 4 < ringHeight (F.base m x)} =
      {x | 4 < ringHeight (smoothRing.base m x)}) :
    Nonempty (L'.RingHull F m T (fun x => R.neckTime (ρ x)) fun x => (R.neck.symm (ρ x)).2) := by
  have hR := R.isProductEnd
  have hT0 : 0 < T := by linarith
  obtain ⟨ρ', hρ', hn'⟩ := hρ.exists_of_neck_eq (r := 1 / 4) (by norm_num) (hT.trans hTa) hab hσ'
    (isOpen_compl_iff.1 (he ▸ e.open_source)) (he ▸ hes) (he ▸ e.injOn)
    (fun g x hx => heg g x (he ▸ hx)) (fun x hx => he' ▸ e.map_source (he ▸ hx)) hn
  -- the part which is used of the covering
  have hout {x : smoothRing.piece m} (hx : T ≤ R.neckTime (ρ x)) : x ∈ e.target := by
    rw [he']
    rintro ⟨z, hz, rfl⟩
    have hz : R.neckTime z ≤ 1 / 4 := hz
    rw [hρ.apply_eq z (by linarith)] at hx
    linarith
  have hsg (g : Fin 2 → ℤˣ) {x : W} (hx : x ∈ e.source) : g • x ∈ e.source := by
    rw [he] at hx ⊢
    rintro ⟨z, hz, hzx⟩
    exact hx ⟨g⁻¹ • z, (L'.isNeckTimeFunction.smul g⁻¹ z).trans_le hz, by
      rw [hσ'.map_smul, hzx, inv_smul_smul]⟩
  have : Nonempty (F.piece m) := by
    obtain ⟨x, hx, -⟩ := exists_mem_quarterShell m
    obtain ⟨y, -⟩ := hls.superset hx
    exact ⟨y⟩
  have hO : IsOpen {x : F.piece m | 4 < ringHeight (F.base m x)} :=
    isOpen_lt continuous_const RingHole.continuous_ringHeight_base
  let k : OpenPartialHomeomorph (F.piece m) (smoothRing.piece m) :=
    ((hl.isOpenEmbedding.toOpenPartialHomeomorph l).trans e).restrOpen _ hO
  have hk : k.source = {x | 4 < ringHeight (F.base m x)} :=
    Subset.antisymm (fun x hx => hx.2) fun x hx => ⟨⟨trivial, hle x hx⟩, hx⟩
  exact ⟨{
    space := W
    retract := L'.pushNeck T ∘ ρ'
    inner := σ'
    outer := e.symm
    ring := l
    shell := k
    continuous_retract := (L'.continuous_pushNeck hT0).comp hρ'.contMDiff.continuous
    retract_smul := fun g z => (congrArg _ (hρ'.map_smul g z)).trans (L'.pushNeck_smul hT0 g _)
    neckTime_le := fun z => (L'.neckTime_pushNeck hT0 _).trans_le (min_le_right _ _)
    isPart_inner := hσ'
    retract_inner := fun x hx =>
      (congrArg _ (hρ'.apply_eq x (hx.trans hTa.le))).trans (L'.pushNeck_of_le hx)
    continuousOn_outer := e.continuousOn_symm.mono fun x hx => hout hx
    outer_smul := fun g x hx => by
      have h1 := e.map_target (hout hx)
      rw [← e.left_inv (hsg g h1), heg g _ h1, e.right_inv (hout hx)]
    retract_outer := fun x hx => by
      obtain ⟨t, y, ht, hy, hy'⟩ := hn' _ (he.subset (e.map_target (hout hx)))
      have ht0 : 0 < t := by linarith
      rw [e.right_inv (hout hx)] at hy
      rw [hy, hR.height (t, y) ht0] at hx
      show L'.pushNeck T (ρ' (e.symm x)) = _
      rw [hy', L'.pushNeck_neck hT0 hx, hy, R.neck.left_inv (hR.mem_source (p := (t, y)) ht0)]
    outer_eq := fun x hx => by
      obtain ⟨z, hz, rfl⟩ : x ∈ τ '' {x | R.neckTime x ≤ a} := by
        by_contra h1
        exact (hρ.lt_neckTime x h1).not_ge (hx.trans_le hTa.le)
      rw [hρ.apply_eq z hz] at hx ⊢
      have h1 : 0 < R.neckTime z := hT0.trans_eq hx.symm
      have h2 : (T, (R.neck.symm z).2) = R.neck.symm z :=
        Prod.ext (hx.symm.trans (hR.fst_symm h1).symm) rfl
      have h3 := hn T (R.neck.symm z).2 hT
      rw [h2, R.neck.right_inv (hR.target_eq.superset h1)] at h3
      rw [← h3, h2, e.left_inv]
      rw [he, ← h2]
      rintro ⟨w, hw, hwz⟩
      rw [hσ'.injective hwz] at hw
      exact ((L'.isProductEnd.height (T, _) hT0).symm.trans_le hw).not_gt hT
    isPart_ring := hl
    exists_isTubeCover := hlc
    source_eq := hk
    target_eq := by
      rw [← k.image_source_eq_target, hk]
      exact hls
    shell_smul := fun g x hx => by
      show e (l (g • x)) = _
      rw [hl.map_smul, heg g _ (hle x hx)]
      rfl
    im_eq := him
    log_eq := hlog
    le_time := fun x hx => by
      refine hTa.le.trans (hρ.lt_neckTime _ ?_).le
      rintro ⟨z, -, hz⟩
      have h1 : 4 < ringHeight (smoothRing.base m (k x)) := hls.subset ⟨x, hx, rfl⟩
      exact (hτ z).not_gt (hz ▸ h1)
    outer_shell := fun x hx => e.left_inv (hle x hx) }⟩

private theorem IsHullMap.nonempty_ringHull (h : IsHullMap σ σ' μ l)
    (hρ : R.IsRetraction τ a b ρ) (hT : 1 / 4 < T) (hTa : T < a) (hab : a < b)
    (hτ : ∀ x, ringHeight (smoothRing.base m (τ x)) ≤ 4) (hθ : θ = id ∨ θ = ringMirror m)
    (hσ : ∀ p, σ (L.neck p) = θ (τ (R.neck p))) (hσ' : σ '' L.core = θ '' (τ '' R.core)) :
    Nonempty (L'.RingHull F m T (fun x => R.neckTime (ρ x)) fun x => (R.neck.symm (ρ x)).2) := by
  have hθ0 : ContMDiff (𝓡 4) (𝓡 4) ∞ θ := by
    rcases hθ with rfl | rfl
    exacts [contMDiff_id, contMDiff_ringMirror]
  have hθ1 (x) : θ (θ x) = x := by
    rcases hθ with rfl | rfl
    exacts [rfl, ringMirror_ringMirror x]
  have hθ2 (g : Fin 2 → ℤˣ) (x) : θ (g • x) = g • θ x := by
    rcases hθ with rfl | rfl
    exacts [rfl, ringMirror_smul g x]
  have hθ3 (x) : (smoothRing.base m (θ x)).1 = (smoothRing.base m x).1 ∧
      (smoothRing.base m (θ x)).2.im = (smoothRing.base m x).2.im ∧
        ringHeight (smoothRing.base m (θ x)) = ringHeight (smoothRing.base m x) := by
    rcases hθ with rfl | rfl
    · exact ⟨rfl, rfl, rfl⟩
    · rw [base_ringMirror]
      exact ⟨rfl, by simp [mirrorPoint], ringHeight_mirrorPoint _⟩
  have hμ := h.isPartOn
  have hl := h.isPart_ring
  have : Nonempty W := ⟨σ' (L'.neck (1, Classical.arbitrary N))⟩
  obtain ⟨k, hk, hkμ⟩ := hμ.exists_inverse
  let e : OpenPartialHomeomorph W (smoothRing.piece m) :=
    { toFun := θ ∘ μ
      invFun := k ∘ θ
      source := (σ' '' L'.core)ᶜ
      target := θ ⁻¹' (μ '' (σ' '' L'.core)ᶜ)
      map_source' := fun x hx => ⟨x, hx, (hθ1 _).symm⟩
      map_target' := fun x ⟨z, hz, hzx⟩ => by
        show k (θ x) ∈ _
        rwa [← hzx, hkμ z hz]
      left_inv' := fun x hx => (congrArg k (hθ1 _)).trans (hkμ x hx)
      right_inv' := fun x ⟨z, hz, hzx⟩ => by
        show θ (μ (k (θ x))) = x
        rw [← hzx, hkμ z hz, hzx, hθ1]
      open_source := hμ.isOpen
      open_target := hμ.isOpen_image.preimage hθ0.continuous
      continuousOn_toFun := hθ0.continuous.comp_continuousOn hμ.contMDiffOn.continuousOn
      continuousOn_invFun := hk.contMDiffOn.continuousOn.comp hθ0.continuous.continuousOn
        fun _ hx => hx }
  refine TwistedHalf.nonempty_ringHull hρ hT hTa hab hτ h.isPart_half e rfl ?_
    (hθ0.comp_contMDiffOn hμ.contMDiffOn) (fun g x hx => ?_) (fun t y ht => ?_) hl
    h.exists_isTubeCover h.notMem (fun x hx => ?_) (fun x hx => ?_) ?_
  · show θ ⁻¹' (μ '' _) = _
    rw [h.image_eq, hσ', preimage_compl, preimage_image_eq _ (LeftInverse.injective hθ1)]
  · exact (congrArg θ (hμ.map_smul g hx)).trans (hθ2 g _)
  · exact (congrArg θ (h.map_neck t y ht)).trans ((congrArg θ (hσ _)).trans (hθ1 _))
  · exact (hθ3 _).2.1.trans (by rw [h.base_eq x hx])
  · show Real.log ‖(smoothRing.base m (θ (μ (l x)))).1‖ = _
    rw [(hθ3 _).1, h.base_eq x hx]
  · refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact lt_of_lt_of_eq hx ((hθ3 _).2.2.trans (congrArg ringHeight (h.base_eq x hx))).symm
    · have h1 : 4 < ringHeight (smoothRing.base m (θ z)) := lt_of_lt_of_eq hz (hθ3 z).2.2.symm
      have h2 := RingHole.base_mem (θ z)
      obtain ⟨x, hx⟩ := (RingHole.range_base (m := m)).superset
        (show smoothRing.base m (θ z) ∈ F.part from ⟨h2.1, fun h3 => h2.2 (h.eq_zero _ h1 h3)⟩)
      have h3 : 4 < ringHeight (F.base m x) := hx ▸ h1
      obtain ⟨g, hg⟩ := RingHole.base_eq_iff.1 ((h.base_eq x h3).trans hx)
      refine ⟨g • x, h3.trans_eq (congrArg ringHeight (RingHole.base_smul g x)).symm, ?_⟩
      show θ (μ (l (g • x))) = z
      rw [hl.map_smul, hμ.map_smul g (h.notMem x h3), hg, hθ1]

end TwistedHalf

open TwistedHalf

/-- The case of the covering with slits. -/
theorem SlitFilling.isHullMap {F' F₀ : RingHole} (S : SlitFilling F' F₀ m)
    {α : F₀.piece m → smoothRing.piece m} {β : F.piece m → F'.piece m} {τ' : R'.toPiece → S.total}
    (hα : IsRingIsomorphism (F₀.base m) (smoothRing.base m) α)
    (hβ : IsRingIsomorphism (F.base m) (F'.base m) β) (hR : R.IsRingHalf (smoothRing.base m) τ)
    (h : IsFilling (W := S.total) (R := R) (fun _ => unitI) (fun _ => unitI)
      (S.part : Set S.sum) (α ∘ S.toOld) S.time S.torusEnd τ τ')
    (hS : ((α ∘ S.toOld) '' S.part)ᶜ ⊆ τ '' R.core)
    (hF : ∀ q, 4 < ringHeight q → (F q = 0 ↔ smoothRing q = 0)) :
    IsHullMap τ τ' (α ∘ S.toOld) (S.left ∘ S.push ∘ β) := by
  obtain ⟨L, V, hLV⟩ := S.exists_isTubeCover
  have h1 := hLV.comp
    (hβ.isPart.isOpenEmbedding.isEmbedding.toHomeomorphOfSurjective hβ.surjective)
  exact h.isHullMap (S.isRingMap_comp hα hβ) ⟨L, V, h1.1, h1.2, h1.3, h1.4, h1.5, h1.6, h1.7, h1.8⟩
    hS hR hF

/-- **The hulls of the halves in the ring** have the same coordinates on their necks, also for the
mirror image of a half and for other fillings. -/
theorem IsStrandMap.exists_ringHull [Nonempty N] {F₀ G : ℝ × ℂ → ℝ × ℂ} (h : IsStrandMap F₀ G)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 16) (hL : L.IsRingHalf (smoothRing.base m) σ)
    (hR : R.IsRingHalf (smoothRing.base m) τ)
    (hn : ∀ p, σ (L.neck p) = ringMirror m (τ (R.neck p)))
    (hσ : range σ = smoothRing.base m ⁻¹' h.region r (isOpen_Ioi (a := (0 : ℝ))))
    (hτ : range τ = smoothRing.base m ⁻¹' h.region r (isOpen_Ioi (a := (0 : ℝ)))) :
    ∃ (s : smoothRing.piece m → ℝ) (y : smoothRing.piece m → N), Continuous s ∧ (∃ x, s x < 1) ∧
      (∀ {F : RingHole} {W : Piece (Fin 2 → ℤˣ) pairTwist} {L' : TwistedHalf f' A' c}
        {σ' : L'.toPiece → W} {μ : W → smoothRing.piece m} {l : F.piece m → W},
        IsHullMap σ σ' μ l → Nonempty (L'.RingHull F m 1 s y)) ∧
      ∀ {F : RingHole} {W : Piece (Fin 2 → ℤˣ) pairTwist} {R' : TwistedHalf f A c}
        {τ' : R'.toPiece → W} {μ : W → smoothRing.piece m} {l : F.piece m → W},
        IsHullMap τ τ' μ l → Nonempty (R'.RingHull F m 1 s y) := by
  obtain ⟨ρ, hρ⟩ := h.exists_isRetraction hr hr' hR.card_eq hR.isPart hτ two_pos
    (by norm_num : (2 : ℝ) < 3)
  have h1 (x : smoothRing.piece m) :
      smoothRing.base m x ∈ h.region r (isOpen_Ioi (a := (0 : ℝ))) →
        smoothRing.base m (ringMirror m x) ∈ h.region r (isOpen_Ioi (a := (0 : ℝ))) := by
    rintro ⟨p, hp, hpx⟩
    refine ⟨(p.1, (p.2.1, -conj p.2.2)), hp.trans_eq (strandHeight_reflect r p.2).symm, ?_⟩
    rw [base_ringMirror, ← hpx, strandPoint, h.apply_reflect]
    rfl
  have h2 : σ '' L.core = ringMirror m '' (τ '' R.core) := by
    refine Subset.antisymm (image_core_subset hL.isPart.injective hn fun x =>
      hτ.superset (h1 _ (hσ.subset ⟨x, rfl⟩))) ?_
    have h3 := image_core_subset hR.isPart.injective (fun p => by rw [hn, ringMirror_ringMirror])
      fun x => hσ.superset (h1 _ (hτ.subset ⟨x, rfl⟩))
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hzx⟩ := h3 hx
    rwa [← hzx, ringMirror_ringMirror]
  refine ⟨fun x => R.neckTime (ρ x), fun x => (R.neck.symm (ρ x)).2,
    R.isNeckTimeFunction.contMDiff.continuous.comp hρ.contMDiff.continuous, ?_, fun h =>
      h.nonempty_ringHull hρ (by norm_num) (by norm_num) (by norm_num) hR.ringHeight_le (.inr rfl)
        hn h2, fun h => h.nonempty_ringHull hρ (by norm_num) (by norm_num) (by norm_num)
          hR.ringHeight_le (.inl rfl) (fun _ => rfl) (image_id _).symm⟩
  obtain ⟨y⟩ := ‹Nonempty N›
  have h4 := R.isProductEnd.height (1 / 2, y) (by norm_num)
  refine ⟨τ (R.neck (1 / 2, y)), ?_⟩
  show R.neckTime (ρ _) < 1
  rw [hρ.apply_eq _ (h4.trans_le (by norm_num))]
  exact h4.trans_lt (by norm_num)

end FurtherProofs.PropertyP
