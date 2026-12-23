/-
A flow along a sheet for a sign whose zeros cross the rim.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Orbits
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Germ
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.AdaptedDiagram.SaddleHeight
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.SaddleChart

/-!
# Sheet flows exist

On the surface of a sheet the germ at the rim extends to a height and a field whose zeros are
saddles at height zero, and pushed across the rim they are a sheet flow.  No orbit joins two
saddles, as the height would have to increase along it from zero to zero.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_sheetFlow`
-/

noncomputable section

open Set Filter Function Topology Module
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.Canon.Sutured

open _root_.Canon _root_.Canon.Sutured
open FurtherProofs.RationalSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- A sum with a small multiple of a second function is positive where the first is positive, or
zero and the second positive. -/
private theorem exists_pos_forall_add_mul_pos {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {q₁ q₂ : X → ℝ} (h₁ : Continuous q₁) (h₂ : Continuous q₂)
    (hnn : ∀ x ∈ K, 0 ≤ q₁ x) (hpos : ∀ x ∈ K, q₁ x = 0 → 0 < q₂ x) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ K, 0 < q₁ x + κ * q₂ x := by
  rcases (K ∩ {x | q₂ x ≤ 0}).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    have : 0 < q₂ x := not_le.1 fun hle => eq_empty_iff_forall_notMem.1 h x ⟨hx, hle⟩
    linarith [hnn x hx]
  · have hK' : IsCompact (K ∩ {x | q₂ x ≤ 0}) :=
      hK.inter_right (isClosed_le h₂ continuous_const)
    obtain ⟨a, ha, hamin⟩ := hK'.exists_isMinOn h h₁.continuousOn
    obtain ⟨b, -, hbmin⟩ := hK'.exists_isMinOn h h₂.continuousOn
    have ha0 : 0 < q₁ a := (hnn a ha.1).lt_of_ne fun h0 =>
      absurd (hpos a ha.1 h0.symm) (not_lt.2 ha.2)
    refine ⟨q₁ a / (|q₂ b| + 1), by positivity, fun x hx => ?_⟩
    have hκ : 0 < q₁ a / (|q₂ b| + 1) := by positivity
    by_cases hx2 : q₂ x ≤ 0
    · have e1 : q₁ a ≤ q₁ x := hamin ⟨hx, hx2⟩
      have e2 : q₂ b ≤ q₂ x := hbmin ⟨hx, hx2⟩
      have e3 : q₁ a / (|q₂ b| + 1) * (|q₂ b| + 1) = q₁ a := div_mul_cancel₀ _ (by positivity)
      have e4 := mul_le_mul_of_nonneg_left ((neg_abs_le (q₂ b)).trans e2) hκ.le
      nlinarith
    · linarith [hnn x hx, mul_pos hκ (not_le.1 hx2)]

namespace Piece

variable [T2Space N] [CompactSpace N] {P : Sutured.Piece N} {φ : N → ℂ} {s : N → ℝ}

/-- **A sheet flow for a crossing sign.**  If the zeros of a sign cross the rim and meet every
component of the sheet, there is a flow along the sheet for this sign. -/
theorem IsSheet.exists_sheetFlow (o : Manifold.Orientation (𝓡 3) N) (hφ : P.IsSheet φ)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hst : ∀ x ∈ P.rim φ, s x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, s y, (φ y).im)) x))
    (hmeet : ∀ x ∈ P.sheet φ,
      ∃ q ∈ connectedComponentIn (P.sheet φ) x, P.height q = 0 ∧ s q = 0) :
    Nonempty (SheetFlow o P.height s φ) := by
  classical
  obtain ⟨_, hS⟩ := hφ.exists_isSheetSurface
  have := hS.isManifold
  have : CompactSpace (P.sheet φ) := isCompact_iff_compactSpace.1 hφ.isCompact_sheet
  obtain ⟨G, Y, Q, U, μ, hG⟩ := hφ.exists_isRimGerm hs hst hmeet
  have hh := P.isCompactSide.contMDiff
  have hsheet : IsClosed (P.sheet φ) := hφ.isCompact_sheet.isClosed
  have hrim : IsClosed (P.rim φ) := (isClosed_eq hh.continuous continuous_const).inter
    (isClosed_eq hφ.contMDiff.continuous continuous_const)
  let ι : P.sheet φ → N := Subtype.val
  have hι : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ ι := hS.contMDiff_val
  let dι : ∀ p : P.sheet φ, EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun p => mfderiv (𝓡∂ 2) (𝓡 3) ι p
  let dS : (P.sheet φ → ℝ) → ∀ _ : P.sheet φ, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    fun f p => mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f p
  have hchain : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      ∀ (V : N → EuclideanSpace ℝ (Fin 3)) (p : P.sheet φ) (v : EuclideanSpace ℝ (Fin 2)),
        dι p v = V p → dS (f ∘ ι) p v = rateAlong V f p := fun {f} hf V p v hv =>
    (mfderiv_comp_apply p ((hf _).mdifferentiableAt (by simp))
      ((hι p).mdifferentiableAt (by simp)) v).trans
        (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (p : N)) hv)
  have hrimU : ∀ p : P.sheet φ, p ∈ (𝓡∂ 2).boundary (P.sheet φ) → (p : N) ∈ P.rim φ :=
    fun p hp => ⟨(hS.mem_boundary p).1 hp, p.2.2⟩
  obtain ⟨X₀, hX₀, hX₀v⟩ := hS.exists_pullback Y hG.contMDiff_field
    fun y hy => (hG.tangent y hy).1
  obtain ⟨Q₀, hQ₀, hQ₀v⟩ := hS.exists_pullback Q hG.contMDiff_push
    fun y hy => (hG.tangent y hy).2
  obtain ⟨g, X, hg, hX, hgb, -, -, hXfin, hXlin, hXinc⟩ :=
    Sutured.exists_saddleHeight (g₀ := G ∘ ι) (X₀ := X₀) (U := ι ⁻¹' U)
      (E := {p | p ∈ (𝓡∂ 2).boundary (P.sheet φ) ∧ |G p| = 1})
      (hG.contMDiff_height.comp hι) hX₀ (hG.isOpen.preimage hι.continuous)
      (fun p hp => hG.rim_subset (hrimU p hp)) (fun p hp => hp)
      (fun p => hG.abs_le p p.2)
      (fun p hp => hG.abs_lt p p.2 (lt_of_le_of_ne p.2.1 fun h =>
        ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).1 hp
          ((hS.mem_boundary p).2 h.symm)))
      (fun p hp h0 => hG.field_ne p ⟨hp, p.2⟩ ((hX₀v p).symm.trans
        ((congrArg (dι p) h0).trans (map_zero (dι p)))))
      (fun p hp h0 => by
        have hz : ∀ (V : N → EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 2)),
            dι p v = V p → rateAlong V G p = 0 := fun V v hv =>
          (hchain hG.contMDiff_height V p v hv).symm.trans (DFunLike.congr_fun h0 v)
        have hmem : (p : N) ∈ U ∩ P.sheet φ := ⟨hG.rim_subset (hrimU p hp.1), p.2⟩
        exact (hG.exceptional p hmem (hz Y _ (hX₀v p))).2.2.ne' (hz Q _ (hQ₀v p)))
      (fun p hp hpE => by
        show 0 < dS (G ∘ ι) p (X₀ p)
        rw [hchain hG.contMDiff_height Y p _ (hX₀v p)]
        refine (hG.rate_nonneg p ⟨hp, p.2⟩).lt_of_ne fun h0 => hpE ?_
        obtain ⟨e1, e2, -⟩ := hG.exceptional p ⟨hp, p.2⟩ h0.symm
        exact ⟨(hS.mem_boundary p).2 e1, e2⟩)
      (fun p hp hlt => by
        have h0 := (hG.rate_rim p (hrimU p hp)).2.2 hlt
        let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height (p : N)
        have hB : B (dι p (X₀ p)) = 0 := (congrArg B (hX₀v p)).trans h0
        refine ⟨fun hout => ?_, fun hout => ?_⟩
        · exact absurd hB (ne_of_lt (hS.outward p _ hout))
        · have h1 : B (dι p (-(show EuclideanSpace ℝ (Fin 2) from X₀ p))) < 0 :=
            hS.outward p _ hout
          rw [map_neg, map_neg, hB, neg_zero] at h1
          exact lt_irrefl _ h1)
      (fun p r hr => by
        obtain ⟨b, hb, -, hbG⟩ := hG.ends p p.2 r hr
        rw [connectedComponentIn_eq_image p.2] at hb
        obtain ⟨b', hb', rfl⟩ := hb
        exact ⟨b', hb', hbG⟩)
  -- next to the rim they are the germ
  obtain ⟨Wa, hWa, hWaeq⟩ := isOpen_induced_iff.1
    (isOpen_interior (s := {p : P.sheet φ | g p = G p ∧ X p = X₀ p}))
  set W : Set N := Wa ∩ U with hWdef
  have hW : IsOpen W := hWa.inter hG.isOpen
  have hrW : P.rim φ ⊆ W := fun x hx => ⟨by
    have hp : (⟨x, hx.1.ge, hx.2⟩ : P.sheet φ) ∈ (𝓡∂ 2).boundary (P.sheet φ) :=
      (hS.mem_boundary _).2 hx.1
    have : (⟨x, hx.1.ge, hx.2⟩ : P.sheet φ) ∈ Subtype.val ⁻¹' Wa := by
      rw [hWaeq]
      exact mem_interior_iff_mem_nhds.2 ((hgb _ hp).1.and (hgb _ hp).2)
    exact this, hG.rim_subset hx⟩
  have hWnear : ∀ p : P.sheet φ, (p : N) ∈ W →
      g =ᶠ[𝓝 p] G ∘ ι ∧ X p = X₀ p ∧ X p ≠ 0 := fun p hp => by
    have hp' : p ∈ interior {p : P.sheet φ | g p = G p ∧ X p = X₀ p} := by
      rw [← hWaeq]; exact hp.1
    refine ⟨eventually_of_mem (mem_interior_iff_mem_nhds.1 hp') fun q hq => hq.1,
      (interior_subset hp').2, ?_⟩
    rw [(interior_subset hp').2]
    exact fun h0 => hG.field_ne p ⟨hp.2, p.2⟩ ((hX₀v p).symm.trans
      ((congrArg (dι p) h0).trans (map_zero (dι p))))
  -- push across the rim
  obtain ⟨ρ, hρ0, hρ1, hρI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓡 3) (n := ⊤)
    hW.isClosed_compl hrim (disjoint_left.2 fun x hx hxr => hx (hrW hxr))
  obtain ⟨O, hO, hWO, hO0⟩ := eventually_nhdsSet_iff_exists.1 hρ0
  have hρO : closure (support ρ) ⊆ Oᶜ :=
    closure_minimal (fun y hy hyO => hy (hO0 y hyO)) hO.isClosed_compl
  have hρW : ∀ x ∈ closure (support ρ), x ∈ W := fun x hx =>
    by_contra fun h => hρO hx (hWO h)
  set K : Set N := P.sheet φ ∩ closure (support ρ)
  have hKU : ∀ x ∈ K, x ∈ U ∩ P.sheet φ := fun x hx => ⟨(hρW x hx.2).2, hx.1⟩
  have hrate : ∀ {V : N → EuclideanSpace ℝ (Fin 3)},
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) N)) →
      Continuous (rateAlong V G) := fun {V} hV =>
    continuous_iff_continuousAt.2 fun y =>
      (Manifold.contMDiffAt_mfderiv_apply (hG.contMDiff_height y) (hV y)).continuousAt
  obtain ⟨κ, hκ, hκpos⟩ := exists_pos_forall_add_mul_pos
    (hφ.isCompact_sheet.inter_right isClosed_closure) (hrate hG.contMDiff_field)
    (ρ.contMDiff.continuous.mul (hrate hG.contMDiff_push))
    (fun x hx => hG.rate_nonneg x (hKU x hx)) (fun x hx h0 => by
      obtain ⟨e1, -, e3⟩ := hG.exceptional x (hKU x hx) h0
      show 0 < ρ x * rateAlong Q G x
      rw [hρ1.self_of_nhdsSet x ⟨e1, hx.1.2⟩, one_mul]
      exact e3)
  let X' : ∀ p : P.sheet φ, TangentSpace (𝓡∂ 2) p := fun p => X p + (κ * ρ p) • Q₀ p
  let Y' : N → EuclideanSpace ℝ (Fin 3) := fun y => Y y + (κ * ρ y) • Q y
  have hX' : ContMDiff (𝓡∂ 2) (𝓡∂ 2).tangent ∞
      fun p => (⟨p, X' p⟩ : TangentBundle (𝓡∂ 2) (P.sheet φ)) :=
    hX.add_section ((contMDiff_const.mul (ρ.contMDiff.comp hι)).smul_section hQ₀)
  have hY' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, Y' y⟩ : TangentBundle (𝓡 3) N) :=
    hG.contMDiff_field.add_section ((contMDiff_const.mul ρ.contMDiff).smul_section
      hG.contMDiff_push)
  have hXW : ∀ p : P.sheet φ, (p : N) ∈ W → dι p (X' p) = Y' p := fun p hp => by
    show dι p (X p + (κ * ρ p) • Q₀ p) = _
    rw [(hWnear p hp).2.1]
    refine (map_add (dι p) _ _).trans ?_
    exact congrArg₂ (· + ·) (hX₀v p)
      (((dι p).map_smul _ _).trans (congrArg ((κ * ρ (p : N)) • ·) (hQ₀v p)))
  obtain ⟨F, hF, hFv⟩ := hS.exists_extension_field hsheet hW hrW hX' hY' hXW
  obtain ⟨Gh, hGh, hGhv⟩ := hS.exists_extension_function hsheet hW hrW hg hG.contMDiff_height
    fun p hp => (hWnear p hp).1.self_of_nhds
  -- the saddles
  have hzρ : ∀ p : P.sheet φ, X p = 0 → (p : N) ∉ closure (support ρ) := fun p hp hmem =>
    (hWnear p (hρW _ hmem)).2.2 hp
  have hρ_zero : ∀ x, x ∉ closure (support ρ) → ρ x = 0 := fun x hx =>
    by_contra fun h => hx (subset_closure h)
  have hXX' : ∀ p : P.sheet φ, (p : N) ∉ closure (support ρ) → X' p = X p := fun p hp => by
    show X p + (κ * ρ p) • Q₀ p = X p
    rw [hρ_zero _ hp, mul_zero, zero_smul, add_zero]
  let en := hXfin.toFinset.equivFin.symm
  let zs : Fin hXfin.toFinset.card → P.sheet φ := fun i => (en i).1
  have hzs : ∀ i, X (zs i) = 0 := fun i => hXfin.mem_toFinset.1 (en i).2
  have hzs' : ∀ p, X p = 0 → ∃ i, zs i = p := fun p hp =>
    ⟨en.symm ⟨p, hXfin.mem_toFinset.2 hp⟩, congrArg Subtype.val (en.apply_symm_apply _)⟩
  have hch : ∀ i, ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, (zs i : N) ∈ e.source ∧
      e (zs i) = 0 ∧ e.source ⊆ (closure (support ρ))ᶜ ∧
      (∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
          (TangentSpace (𝓡 3) (zs i : N)),
        (∀ k, mfderiv (𝓡 3) (𝓡 3) e (zs i : N) (b k) =
          EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin k) (1 : ℝ)) ∧
        b.orientation = o.toFun (zs i : N)) ∧
      (∀ q ∈ e.source, 0 < P.height q ∧ (φ q = 1 ↔ e q 2 = 0) ∧
        (0 < (φ q).im ↔ 0 < e q 2)) ∧
      ∀ q : P.sheet φ, (q : N) ∈ e.source →
        mfderiv (𝓡 3) (𝓡 3) e (q : N) (dι q (X q)) =
          WithLp.toLp 2 ![e q 0, -(e q 1), 0] := fun i => by
    obtain ⟨-, -, ec, hec, hz, hint, hlin⟩ := hXlin (zs i) (hzs i)
    exact hS.exists_saddleChart hφ o hec hz hint hlin isClosed_closure.isOpen_compl
      (hzρ _ (hzs i))
  choose ch hchA hchmem hch0 hchρ hchb hchS hchX using hch
  have hF0 : ∀ i, F (zs i) = 0 := fun i => by
    refine (hFv (zs i)).trans ?_
    show dι (zs i) (X' (zs i)) = 0
    rw [hXX' _ (hzρ _ (hzs i)), hzs i]
    exact map_zero (dι (zs i))
  have htan : ∀ x, 0 ≤ P.height x → φ x = 1 → rateAlong F (fun y => (φ y).im) x = 0 := by
    intro x hx hx1
    refine (hchain hφ.contMDiff_im F ⟨x, hx, hx1⟩ _ (hFv _).symm).symm.trans ?_
    rw [show ((fun y => (φ y).im) ∘ ι) = fun _ => (0 : ℝ) from funext fun q => by
      simp [ι, q.2.2]]
    show mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun _ => (0 : ℝ)) _ _ = (0 : ℝ)
    rw [mfderiv_const]
    rfl
  have hinc : ∀ x, 0 ≤ P.height x → φ x = 1 → x ∉ range (fun i => (zs i : N)) →
      0 < rateAlong F Gh x := by
    intro x hx hx1 hxz
    let p : P.sheet φ := ⟨x, hx, hx1⟩
    have hXp : X p ≠ 0 := fun h0 => by
      obtain ⟨i, hi⟩ := hzs' p h0
      exact hxz ⟨i, congrArg Subtype.val hi⟩
    rw [← show dS (Gh ∘ ι) p (X' p) = rateAlong F Gh x from hchain hGh F p _ (hFv p).symm,
      show Gh ∘ ι = g from funext hGhv]
    by_cases hρp : x ∈ closure (support ρ)
    · have hpW : (p : N) ∈ W := hρW x hρp
      obtain ⟨hev, -, -⟩ := hWnear p hpW
      rw [show dS g p = dS (G ∘ ι) p from hev.mfderiv_eq,
        hchain hG.contMDiff_height Y' p _ (hXW p hpW)]
      have e := rateAlong_add_smul (fun _ => 1) (fun y => κ * ρ y) Y Q G x
      simp only [one_smul, one_mul] at e
      show 0 < rateAlong (fun y => Y y + (κ * ρ y) • Q y) G x
      rw [e, mul_assoc]
      exact hκpos x ⟨⟨hx, hx1⟩, hρp⟩
    · rw [hXX' p hρp]
      exact hXinc p (fun hE => by
        have := hρ_zero x hρp
        rw [hρ1.self_of_nhdsSet x (hrimU p hE.1)] at this
        exact one_ne_zero this) hXp
  have hrimF : ∀ x ∈ P.rim φ, ∀ u : N → ℝ,
      rateAlong F u x = rateAlong Y u x + κ * rateAlong Q u x := fun x hx u => by
    let p : P.sheet φ := ⟨x, hx.1.ge, hx.2⟩
    have hFx : F x = Y' x := (hFv p).trans (hXW p (hrW hx))
    have e := rateAlong_add_smul (fun _ => 1) (fun y => κ * ρ y) Y Q u x
    simp only [one_smul, one_mul] at e
    rw [show rateAlong F u x = rateAlong Y' u x from
      congrArg (fun v => (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x v)) hFx]
    show rateAlong (fun y => Y y + (κ * ρ y) • Q y) u x = _
    rw [e, hρ1.self_of_nhdsSet x hx, mul_one]
  obtain ⟨θ, hθ⟩ := exists_isFlowOf hF
  -- orbits inside the piece stay on the sheet
  have hstay : ∀ x, 0 < P.height x → φ x = 1 → ∀ᶠ t in 𝓝 (0 : ℝ), φ (θ t x) = 1 := by
    intro x hx hx1
    let p : P.sheet φ := ⟨x, hx.le, hx1⟩
    have hpi : (𝓡∂ 2).IsInteriorPoint p := ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).2
      fun hb => hx.ne' ((hS.mem_boundary p).1 hb)
    obtain ⟨γ, hγ0, hγ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt (t₀ := (0 : ℝ))
      ((hX' p).of_le (by simp)) hpi
    have hγN : IsMIntegralCurveAt (I := 𝓡 3) (ι ∘ γ) (fun y => F y) 0 := by
      filter_upwards [hγ] with t ht
      refine (((hι (γ t)).mdifferentiableAt (by simp)).hasMFDerivAt.comp t ht).congr_mfderiv ?_
      refine ContinuousLinearMap.ext fun a => ?_
      show dι (γ t) ((show ℝ from a) • (show EuclideanSpace ℝ (Fin 2) from X' (γ t))) =
        (show ℝ from a) • (show EuclideanSpace ℝ (Fin 3) from F (γ t))
      exact ((dι (γ t)).map_smul _ _).trans
        (congrArg ((show ℝ from a) • ·) (hFv (γ t)).symm)
    have heq := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless (γ' := ι ∘ γ)
      ((hF (θ 0 x)).of_le (by simp)) ((hθ.isIntegralCurve x).isMIntegralCurveAt 0) hγN
      (by rw [hθ.map_zero, Function.comp_apply, hγ0])
    filter_upwards [heq] with t ht
    rw [ht]
    exact (γ t).2.2
  have hno : ∀ i j, ∀ q ∈ unstableIn P.height F (zs i : N) ∩ stableIn P.height F (zs j : N),
      φ q = 1 → q = zs i := by
    rintro i j q ⟨hu, hs'⟩ hq1
    obtain ⟨hup, hul⟩ := (mem_unstableIn_iff hF hθ).1 hu
    obtain ⟨hsp, hsl⟩ := (mem_stableIn_iff hF hθ).1 hs'
    have hpos : ∀ t, 0 < P.height (θ t q) := fun t =>
      (le_total t 0).elim (hup t) (hsp t)
    have hcont : Continuous fun t => θ t q :=
      hθ.continuous.comp (continuous_id.prodMk continuous_const)
    have hcl : IsClosed {t | φ (θ t q) = 1} :=
      isClosed_eq (hφ.contMDiff.continuous.comp hcont) continuous_const
    have hop : IsOpen {t | φ (θ t q) = 1} := isOpen_iff_mem_nhds.2 fun t ht => by
      have h := (Tendsto.eventually (by
        simpa using (continuous_sub_right t).tendsto t) (hstay _ (hpos t) ht))
      filter_upwards [h] with u hu
      rwa [← hθ.map_add, sub_add_cancel] at hu
    have hall : ∀ t, φ (θ t q) = 1 := fun t => by
      have h : {t | φ (θ t q) = 1} = univ := IsClopen.eq_univ ⟨hcl, hop⟩
        ⟨0, show φ (θ 0 q) = 1 by rw [hθ.map_zero]; exact hq1⟩
      exact h.ge (mem_univ t)
    have hlev : ∀ k, Gh (zs k) = 0 := fun k => (hGhv _).trans (hXlin (zs k) (hzs k)).1
    have hd : ∀ t, HasDerivAt (fun u => Gh (θ u q)) (rateAlong F Gh (θ t q)) t := fun t =>
      hθ.hasDerivAt_comp (hGh.mdifferentiable (by simp)) q t
    have hnn : ∀ t, 0 ≤ rateAlong F Gh (θ t q) := fun t => by
      by_cases hz : θ t q ∈ range fun k => (zs k : N)
      · obtain ⟨k, hk⟩ := hz
        refine le_of_eq (Eq.symm ?_)
        show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) Gh (θ t q) (F (θ t q)) = (0 : ℝ)
        rw [show F (θ t q) = 0 from (congrArg F hk).symm.trans (hF0 k)]
        exact (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) Gh (θ t q)).map_zero
      · exact (hinc _ (hpos t).le (hall t) hz).le
    have hmono : Monotone fun u => Gh (θ u q) := monotone_of_hasDerivAt_nonneg hd hnn
    have hbot : Tendsto (fun u => Gh (θ u q)) atBot (𝓝 0) :=
      hlev i ▸ (hGh.continuous.tendsto _).comp hul
    have htop : Tendsto (fun u => Gh (θ u q)) atTop (𝓝 0) :=
      hlev j ▸ (hGh.continuous.tendsto _).comp hsl
    have hconst : (fun u => Gh (θ u q)) = fun _ => 0 := funext fun u =>
      le_antisymm (hmono.ge_of_tendsto htop u) (hmono.le_of_tendsto hbot u)
    have hq0 : rateAlong F Gh q = 0 := by
      have h := hd 0
      rw [hconst, hθ.map_zero] at h
      exact h.unique (hasDerivAt_const 0 0)
    have hqz : q ∈ range fun k => (zs k : N) := by_contra fun hn =>
      (hinc q (by simpa [hθ.map_zero] using (hpos 0).le) hq1 hn).ne' hq0
    obtain ⟨k, rfl⟩ := hqz
    obtain ⟨hfix, -⟩ := mem_unstableIn_self (X := F)
      (show 0 < P.height (zs k : N) by simpa [hθ.map_zero] using hpos 0) (hF0 k)
    exact tendsto_nhds_unique ((mem_unstableIn_iff hF hθ).1 hfix).2 hul
  exact ⟨{
    field := F
    height := Gh
    size := hXfin.toFinset.card
    saddle := fun i => zs i
    chart := ch
    contMDiff_field := hF
    contMDiff_height := hGh
    tangent := htan
    rate_rim := ⟨fun y => μ y + κ, hG.continuous_speed.add continuous_const, fun x hx hx1 =>
      ⟨add_pos_of_nonneg_of_pos (hG.speed_nonneg x) hκ, by
        rw [hrimF x ⟨hx, hx1⟩, (hG.rate_rim x ⟨hx, hx1⟩).1, (hG.rate_rim x ⟨hx, hx1⟩).2.1]
        ring⟩⟩
    rate_sign := fun x hx hx1 hs0 => by
      obtain ⟨e1, e2⟩ := hG.rate_suture x ⟨hx, hx1⟩ hs0
      rw [hrimF x ⟨hx, hx1⟩, e2, mul_zero, add_zero]
      exact e1
    height_rim := fun x hx hx1 => by
      have hgx : Gh x = G x :=
        (hGhv ⟨x, hx.ge, hx1⟩).trans (hWnear _ (hrW ⟨hx, hx1⟩)).1.self_of_nhds
      rw [hgx]
      exact hG.sign_rim x ⟨hx, hx1⟩
    increases := hinc
    injective := fun a b hab => en.injective (Subtype.ext (Subtype.ext hab))
    saddle_mem := fun i => ⟨(hchS i _ (hchmem i)).1, (zs i).2.2, hF0 i⟩
    chart_mem := fun i => ⟨hchA i, hchmem i, hch0 i⟩
    chart_positive := hchb
    chart_sheet := hchS
    chart_field := fun i q hq hq1 => by
      let p : P.sheet φ := ⟨q, (hchS i q hq).1.le, hq1⟩
      have hFq : F q = dι p (X p) := by
        refine (hFv p).trans ?_
        rw [hXX' p (hchρ i hq)]
        rfl
      rw [hFq]
      exact hchX i p hq
    no_connection := hno }⟩

end Piece

end FurtherProofs.RationalSurgery.Canon.Sutured

end
