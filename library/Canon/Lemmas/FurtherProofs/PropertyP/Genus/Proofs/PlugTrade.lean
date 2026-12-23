/-
Plugs in necks of twisted spaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckLift
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.FamilyTrade
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.LateNeck

/-!
# Necks in which the sheets are separated

Several necks in a twisted space are replaced by coverings with a plug.

## Main results

* `FurtherProofs.PropertyP.BandedSurface.exists_notMem_of_half`: the ends of half a plug.
* `FurtherProofs.PropertyP.HasTrades.exists_isFamilyTrade`: the new twisted space.
-/

open scoped Manifold ContDiff Quaternion
open Set Function Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

theorem planeTime_lt_zero_iff {ζ : ℂ} : planeTime ζ < 0 ↔ ‖ζ‖ < 1 := by
  rw [← sq_lt_one_iff₀ (norm_nonneg ζ), planeTime]
  constructor <;> intro h <;> linarith

theorem zero_lt_planeTime_iff {ζ : ℂ} : 0 < planeTime ζ ↔ 1 < ‖ζ‖ := by
  rw [← one_lt_sq_iff₀ (norm_nonneg ζ), planeTime]
  constructor <;> intro h <;> linarith

namespace BandedSurface

variable {B : BandedSurface} {V : ℂ → ℂ} {hV : IsPlaneFun V} {k : ℕ} [NeZero k]

/-- The part with large roots over a compact set is compact. -/
theorem isCompact_proj_mem {N : Set (ℂ × B)} (hN : IsCompact N)
    (hN' : ∀ p ∈ N, Real.exp (-1) < ‖p.1‖ ∧ ‖p.1‖ < Real.exp 1) {ε : ℝ} (hε : 0 < ε) :
    IsCompact {x : B.piece hV k | (B.base hV k x).proj ∈ N ∧ ε ≤ ‖(B.base hV k x).root‖} := by
  have h3 : {x : B.piece hV k | (B.base hV k x).proj ∈ N ∧ ε ≤ ‖(B.base hV k x).root‖} =
      B.base hV k ⁻¹' (RootSpace.proj ⁻¹' (N ∩ {p | ε ^ k ≤ ‖B.hole hV p‖})) := by
    ext x
    refine and_congr_right fun _ => ?_
    show _ ↔ ε ^ k ≤ ‖B.hole hV (B.base hV k x).proj‖
    rw [← RootSpace.root_pow, norm_pow, pow_le_pow_iff_left₀ hε.le (norm_nonneg _) (NeZero.ne k)]
  rw [h3]
  exact IsLabelling.isCompact_preimage_base (RootSpace.isCompact_preimage_proj (NeZero.ne k)
    (hN.inter_right (isClosed_le continuous_const (B.hole hV).continuous.norm))
    fun p hp => norm_pos_iff.1 ((pow_pos hε k).trans_le hp.2)) fun p hp => hN' _ hp.1

omit [NeZero k] in
theorem isCompact_abs_planeTime_le : IsCompact {p : ℂ × B | |planeTime p.1| ≤ 5} ∧
    ∀ p : ℂ × B, |planeTime p.1| ≤ 5 → Real.exp (-1) < ‖p.1‖ ∧ ‖p.1‖ < Real.exp 1 := by
  have h1 {ζ : ℂ} (h : |planeTime ζ| ≤ 5) : 1 / 2 < ‖ζ‖ ∧ ‖ζ‖ ≤ 2 := by
    obtain ⟨h2, h3⟩ := abs_le.1 h
    unfold planeTime at h2 h3
    exact ⟨by nlinarith [norm_nonneg ζ], by nlinarith [norm_nonneg ζ]⟩
  refine ⟨((isCompact_closedBall (0 : ℂ) 2).prod isCompact_univ).of_isClosed_subset
    (isClosed_le (contDiff_planeTime.continuous.comp continuous_fst).abs continuous_const)
    fun p hp => ⟨mem_closedBall_zero_iff.2 (h1 hp).2, trivial⟩, fun p hp => ?_⟩
  obtain ⟨h4, h5⟩ := h1 hp
  have h6 := Real.exp_one_gt_d9
  have h7 : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ two_pos (by linarith)
  exact ⟨h7.trans h4, h5.trans_lt (by linarith)⟩

/-- The part with large roots near the time `0` is compact. -/
theorem isCompact_le_norm_root {ε : ℝ} (hε : 0 < ε) :
    IsCompact {x : B.piece hV k | |B.time hV k x| ≤ 5 ∧ ε ≤ ‖(B.base hV k x).root‖} :=
  isCompact_proj_mem isCompact_abs_planeTime_le.1 isCompact_abs_planeTime_le.2 hε

/-- The part between two times is compact if there are no zeros. -/
theorem isCompact_abs_time_le_five :
    IsCompact {x : B.piece isPlaneFun_one k | |B.time isPlaneFun_one k x| ≤ 5} ∧
      IsCompact {x : B.piece hV k | 4 ≤ |B.time hV k x| ∧ |B.time hV k x| ≤ 5} := by
  constructor
  · convert isCompact_le_norm_root (hV := isPlaneFun_one) (k := k) (B := B) one_pos using 1
    ext x
    refine (and_iff_left (RootSpace.norm_root _ ?_).ge).symm
    rw [B.hole_one_apply]
    exact Circle.norm_coe _
  · refine (isCompact_le_norm_root one_pos).of_isClosed_subset ((isClosed_le continuous_const
      (B.contMDiff_time hV).continuous.abs).inter (isClosed_le (B.contMDiff_time hV).continuous.abs
        continuous_const)) fun x hx => ⟨hx.2, (norm_root_of_le ?_).ge⟩
    exact le_trans (by norm_num) hx.1

/-- **Every component of half a plug has an end** near a zero of the plane function. -/
theorem exists_notMem_of_half {U : ℂ → ℂ} {hU : IsPlug U} {b : Bool}
    {E : Set (B.piece hU.isPlaneFun k)} (hE : IsOpen E)
    (hEb : E ⊆ Piece.half (B.time hU.isPlaneFun k) b)
    (hE' : IsOpen (Piece.half (B.time hU.isPlaneFun k) b \ E)) (h0 : E.Nonempty)
    {C : Set (B.piece hU.isPlaneFun k)} (hC : IsCompact C) :
    ∃ y ∈ E, |B.time hU.isPlaneFun k y| ≤ 4 ∧ y ∉ C := by
  by_contra! h
  have hr : Continuous fun y : B.piece hU.isPlaneFun k => (B.base hU.isPlaneFun k y).root :=
    RootSpace.continuous_root.comp contMDiff_base.continuous
  -- the roots are bounded from below
  obtain ⟨ε, hε, h1⟩ : ∃ ε > 0, ∀ y ∈ E, ε ≤ ‖(B.base hU.isPlaneFun k y).root‖ := by
    obtain ⟨ε, hε, h1⟩ : ∃ ε > 0, ∀ y ∈ C, ε ≤ ‖(B.base hU.isPlaneFun k y).root‖ := by
      rcases C.eq_empty_or_nonempty with rfl | hC'
      · exact ⟨1, one_pos, fun y hy => hy.elim⟩
      · obtain ⟨x, -, hx⟩ := hC.exists_isMinOn hC' hr.norm.continuousOn
        exact ⟨_, norm_pos_iff.2 (RootSpace.root_ne_zero _), fun y hy => hx hy⟩
    refine ⟨min ε 1, lt_min hε one_pos, fun y hy => ?_⟩
    rcases le_or_gt |B.time hU.isPlaneFun k y| 4 with h2 | h2
    · exact (min_le_left _ _).trans (h1 y (h y hy h2))
    · rw [norm_root_of_le (by linarith)]
      exact min_le_right _ _
  -- the half is the part over an annulus, in which there is a zero
  obtain ⟨α, β, hαβ, h2, p₀, hp₀, hp₀'⟩ : ∃ α β : ℝ,
      (∀ p : ℂ × B, Real.exp α < ‖p.1‖ ∧ ‖p.1‖ < Real.exp β →
        Real.exp (-1) < ‖p.1‖ ∧ ‖p.1‖ < Real.exp 1) ∧
      (∀ y : B.piece hU.isPlaneFun k, y ∈ Piece.half (B.time hU.isPlaneFun k) b ↔
        Real.exp α < ‖(B.base hU.isPlaneFun k y).proj.1‖ ∧
          ‖(B.base hU.isPlaneFun k y).proj.1‖ < Real.exp β) ∧
      ∃ p : ℂ × B, (Real.exp α < ‖p.1‖ ∧ ‖p.1‖ < Real.exp β) ∧ B.hole hU.isPlaneFun p = 0 := by
    have h3 : ∀ y : B.piece hU.isPlaneFun k, Real.exp (-1) < ‖(B.base hU.isPlaneFun k y).proj.1‖ ∧
        ‖(B.base hU.isPlaneFun k y).proj.1‖ < Real.exp 1 := fun y => IsLabelling.base_mem y
    have h4 : ∀ t : ℝ, |t| = 1 → ∃ p : ℂ × B, planeTime p.1 = t ∧
        (Real.exp (-1) < ‖p.1‖ ∧ ‖p.1‖ < Real.exp 1) ∧ B.hole hU.isPlaneFun p = 0 := fun t ht => by
      have h5 : planeTime (√(1 + t / 8) : ℝ) = t := by
        rw [planeTime, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt]
        · ring
        · linarith [neg_abs_le t]
      refine ⟨((√(1 + t / 8) : ℝ), B.band (0, 0)), h5, isCompact_abs_planeTime_le.2 _ ?_, ?_⟩
      · rw [h5, ht]
        norm_num
      · rw [hole_band, h5, (hU.eq_zero_iff _).2, mul_zero]
        rcases (abs_eq zero_le_one).1 ht with rfl | rfl <;> simp
    cases b
    · obtain ⟨p, hp, hp1, hp2⟩ := h4 (-1) (by simp)
      refine ⟨-1, 0, fun p hp => ⟨hp.1, hp.2.trans (Real.exp_lt_exp.2 one_pos)⟩, fun y => ?_, p,
        ⟨hp1.1, ?_⟩, hp2⟩
      · rw [Real.exp_zero, and_iff_right (h3 y).1]
        exact planeTime_lt_zero_iff
      · rw [Real.exp_zero, ← planeTime_lt_zero_iff, hp]
        norm_num
    · obtain ⟨p, hp, hp1, hp2⟩ := h4 1 (by simp)
      refine ⟨0, 1, fun p hp => ⟨(Real.exp_lt_exp.2 (by norm_num)).trans hp.1, hp.2⟩,
        fun y => ?_, p, ⟨?_, hp1.2⟩, hp2⟩
      · rw [Real.exp_zero, and_iff_left (h3 y).2]
        exact zero_lt_planeTime_iff
      · rw [Real.exp_zero, ← zero_lt_planeTime_iff, hp]
        norm_num
  -- so the image of `E` is open and closed in the annulus
  have h3 : IsOpen ((fun y => (B.base hU.isPlaneFun k y).proj) '' E) :=
    isLocalDiffeomorph_proj_base.isOpenMap _ hE
  have h4 := (isPreconnected_annulus (X := B) α β).subset_of_closure_inter_subset h3 (by
    obtain ⟨y, hy⟩ := h0
    exact ⟨_, (h2 y).1 (hEb hy), y, hy, rfl⟩) fun p hp => by
      have hA : IsOpen {p : ℂ × B | Real.exp α < ‖p.1‖ ∧ ‖p.1‖ < Real.exp β} :=
        (isOpen_lt continuous_const continuous_fst.norm).inter
          (isOpen_lt continuous_fst.norm continuous_const)
      obtain ⟨N, hN, hpN, hNA⟩ := exists_compact_subset hA hp.2
      have h5 := ((isCompact_proj_mem (hV := hU.isPlaneFun) (k := k) hN (fun p hp => hαβ p (hNA hp))
        hε).diff hE').image isLocalDiffeomorph_proj_base.contMDiff.continuous
      obtain ⟨y, hy, rfl⟩ := h5.isClosed.closure_subset_iff.2 (by
        rintro _ ⟨hN', y, hy, rfl⟩
        exact ⟨y, ⟨⟨interior_subset hN', h1 y hy⟩, fun hy' => hy'.2 hy⟩, rfl⟩)
          (isOpen_interior.inter_closure ⟨hpN, hp.1⟩)
      exact ⟨y, by_contra fun hyE => hy.2 ⟨(h2 y).2 (hNA hy.1.1), hyE⟩, rfl⟩
  obtain ⟨y, -, hy⟩ := h4 hp₀
  have h5 := (B.base hU.isPlaneFun k y).root_pow
  rw [show (B.base hU.isPlaneFun k y).proj = p₀ from hy, hp₀'] at h5
  exact RootSpace.root_ne_zero _ (pow_eq_zero_iff (NeZero.ne k) |>.1 h5)

variable {n : Counting} {X Y : TwistedSpace}
  {f : B.piece isPlaneFun_one k → B.piece hV k} {κ : B.piece isPlaneFun_one k → X.toPiece}
  {κ' : B.piece hV k → Y.toPiece} {W : Opens X.toPiece}
  {hW : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ W, g • x ∈ W} {ι : X.toPiece.restrict W hW → Y.toPiece}
  (h : B.IsTrade hV n f κ κ' ι) (hκ : Piece.IsPart κ)

include h hκ

theorem IsTrade.mem_iff {x : B.piece isPlaneFun_one k} :
    κ x ∈ W ↔ 4 < |B.time isPlaneFun_one k x| := by
  rw [← SetLike.mem_coe, h.coe_eq, mem_compl_iff, hκ.injective.mem_set_image]
  exact not_le (a := |B.time isPlaneFun_one k x|)

/-- A trade is a swap of one neck. -/
theorem IsTrade.isSwap : Piece.IsSwap (B.time isPlaneFun_one k) (B.time hV k) f (fun _ : Unit => κ)
    (fun _ => κ') ι where
  isPart_old _ := hκ
  disjoint_old := Subsingleton.pairwise
  isPart := h.isPart
  isPart_new _ := h.isPart_piece
  disjoint_new := Subsingleton.pairwise
  mem_iff y := by
    rw [← SetLike.mem_coe, h.coe_eq]
    exact ⟨fun h1 _ x hx hxy => h1 ⟨x, hx, hxy⟩, fun h1 ⟨x, hx, hxy⟩ => h1 () x hx hxy⟩
  mem_range_iff y := by
    rw [h.range_eq]
    exact ⟨fun h1 _ x hx hxy => h1 ⟨x, hx, hxy⟩, fun h1 ⟨x, hx, hxy⟩ => h1 () x hx hxy⟩
  apply_eq _ := h.apply_eq

/-- The coverings agree far out. -/
theorem IsTrade.isFar (hf : ∀ x, 4 < |B.time isPlaneFun_one k x| →
      (B.base hV k (f x)).proj = (B.base isPlaneFun_one k x).proj ∧
      (B.base hV k (f x)).root = (B.base isPlaneFun_one k x).root) :
    Piece.IsFar (B.time isPlaneFun_one k) (B.time hV k) f where
  continuous := (B.contMDiff_time hV).continuous
  apply_smul := B.time_smul hV
  apply_eq {x} hx := congrArg (fun p : ℂ × B => planeTime p.1) (hf x hx).1
  exists_eq {y} hy := by
    obtain ⟨g, x, hx, hxy⟩ := exists_smul_eq hf hy
    have h1 : κ x ∈ W := (h.mem_iff hκ).2 (hx ▸ hy)
    have h2 : κ (g • x) ∈ W := hκ.map_smul g x ▸ hW g _ h1
    refine ⟨g • x, h.isPart_piece.injective ?_, (B.time_smul _ g x).trans hx⟩
    have h3 : ι ⟨κ (g • x), h2⟩ = g • ι ⟨κ x, h1⟩ :=
      (congrArg ι (Subtype.ext (hκ.map_smul g x))).trans (h.isPart.map_smul g _)
    rw [h.apply_eq, h.apply_eq, ← h.isPart_piece.map_smul, hxy] at h3
    exact h3

end BandedSurface

/-- The time on the covering vanishes in the middle of the neck. -/
theorem SurfaceNeck.IsModel.time_iff {K : SurfaceNeck} {B : BandedSurface} {k : ℕ} [NeZero k]
    {G : B.piece isPlaneFun_one k → K.piece} {v : K → ℂ} (hK : K.IsModel B G v)
    (x : B.piece isPlaneFun_one k) : (B.time isPlaneFun_one k x < 0 ↔ ‖K.plane (G x)‖ < 1) ∧
      (0 < B.time isPlaneFun_one k x ↔ 1 < ‖K.plane (G x)‖) := by
  rw [hK.plane_eq, norm_mul, norm_div, BandedSurface.norm_root_eq_one fun _ => rfl, hK.norm_eq_one,
    div_one, mul_one]
  exact ⟨planeTime_lt_zero_iff, zero_lt_planeTime_iff⟩

/-- **All necks are traded.** -/
theorem HasTrades.exists_isFamilyTrade {n : Counting} (hT : HasTrades n) (hn : IsInvariant n)
    {K : SurfaceNeck} {B : BandedSurface} {k : ℕ} [NeZero k]
    {G : B.piece isPlaneFun_one k → K.piece} {v : K → ℂ} (hK : K.IsModel B G v) {U : ℂ → ℂ}
    (hU : IsPlug U) {u : K → ℍ[ℝ]} (hu : ContMDiff (𝓡 2) 𝓘(ℝ, ℍ[ℝ]) ∞ u)
    (hu1 : ∀ s, u s * u s = -1) :
    ∃ (f : B.piece isPlaneFun_one k → B.piece hU.isPlaneFun k)
      (F : Fin 4 → (y : B.piece hU.isPlaneFun k) → TangentSpace (𝓡 4) y)
      (hF : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ F univ) (hFt : IsTwist F pairTwist)
      (w : B.piece hU.isPlaneFun k → ℍ[ℝ]), (∀ x, 4 < |B.time isPlaneFun_one k x| →
        (B.base hU.isPlaneFun k (f x)).proj = (B.base isPlaneFun_one k x).proj ∧
        (B.base hU.isPlaneFun k (f x)).root = (B.base isPlaneFun_one k x).root) ∧
      ∀ ⦃X : TwistedSpace⦄ ⦃J : Type⦄ [Finite J]
        ⦃κ : J → K.piece → X.toPiece⦄, X.IsConnected → (∀ j, Piece.IsPart (κ j)) →
        (∀ j, Piece.CarriesField (κ j) (fun x => u (K.base x).2) X.complexField) →
        (Pairwise (Disjoint on fun j => range (κ j))) →
        (Nonempty J → Piece.IsFar (B.time isPlaneFun_one k) (B.time hU.isPlaneFun k) f) ∧
        ∃ (X' : TwistedSpace) (e' : J → B.piece hU.isPlaneFun k → X'.toPiece) (W : Opens X.toPiece)
          (hW : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ W, g • x ∈ W) (ι : X.toPiece.restrict W hW → X'.toPiece),
          X'.IsConnected ∧ IsFamilyTrade n (B.time isPlaneFun_one k) (B.time hU.isPlaneFun k) f hF
            hFt w (fun j => κ j ∘ G) e' ι := by
  obtain ⟨f, F, hF, hFt, w, hf, h⟩ := hT hU hK hu hu1
  have h1 : ∀ ⦃X : TwistedSpace⦄ ⦃κ : K.piece → X.toPiece⦄, X.IsConnected → Piece.IsPart κ →
      Piece.CarriesField κ (fun x => u (K.base x).2) X.complexField →
      Piece.IsFar (B.time isPlaneFun_one k) (B.time hU.isPlaneFun k) f ∧
      ∃ (X' : TwistedSpace) (κ' : B.piece hU.isPlaneFun k → X'.toPiece) (W : Opens X.toPiece)
        (hW : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ W, g • x ∈ W) (ι : X.toPiece.restrict W hW → X'.toPiece),
        X'.IsConnected ∧ IsFamilyTrade n (B.time isPlaneFun_one k) (B.time hU.isPlaneFun k) f hF
          hFt w (fun _ : Unit => κ ∘ G) (fun _ => κ') ι := fun X κ hX hκ hκu => by
    obtain ⟨Y, κ', V, hV, ι, hY, h2, h3, ε, hε, h4⟩ := h hX hκ hκu
    have h5 := hκ.comp hK.isPart
    obtain ⟨r, hr⟩ := h2.exists_matrix
    refine ⟨h2.isFar h5 hf, Y, κ', V, hV, ι, hY, h2.isSwap h5, h2.carriesField, fun _ => h3,
      ⟨_, X.isEndSystem.isCompact_le r, fun x hx => hr x (not_le.1 hx)⟩, fun _ =>
      ⟨_, BandedSurface.isCompact_le_norm_root hε, fun y hy hy4 => h4 y (not_le.1 fun h6 =>
        hy ⟨hy4.trans (by norm_num), h6⟩)⟩, h2.exists_number⟩
  refine ⟨f, F, hF, hFt, w, hf, fun X J _ κ hX hκ hκu hκd => ⟨fun ⟨j⟩ => (h1 hX (hκ j) (hκu j)).1,
    FurtherProofs.PropertyP.exists_isFamilyTrade hn hK.isPart hK.surjective
      (BandedSurface.isCompact_abs_time_le_five (hV := isPlaneFun_one)).1 h1 hX hκ hκu hκd⟩⟩

end FurtherProofs.PropertyP
