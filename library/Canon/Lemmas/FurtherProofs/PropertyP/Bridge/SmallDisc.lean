/-
A disc with holes in a larger one.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.DiscNecks
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ShrunkDisc
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SubDisc

/-!
# The room around a smaller disc with holes

The covering of the product of a surface and a disc with holes is put into itself, so that there is
room for necks around the holes and near the circle.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.exists_shrunkDisc`: the covering in a smaller disc.
* `FurtherProofs.PropertyP.SurfaceNeck.exists_discNecks`: the necks.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate Topology
open Set Function Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP.SurfaceNeck

variable {K : SurfaceNeck} {m : ℕ} {c : Fin m → ℝ}

/-- The covering is put into a smaller disc. -/
theorem exists_shrunkDisc (hc : Injective c) (hc1 : ∀ i, |c i| < 1) :
    ∃ (γ : ℂ → ℂ) (ε : ℝ) (σ : K.disc c → K.disc c), 0 < ε ∧ (∀ i, |c i| + 4 * ε < 1) ∧
      (∀ i j, i ≠ j → 4 * ε < |c i - c j|) ∧
      (∀ z : ℂ, ‖z‖ < 1 → (∀ i, z ≠ c i) → ContDiffAt ℝ ∞ γ z ∧ 0 < (planeDeriv γ z).det ∧
        ‖γ z‖ < 1 - ε ∧ (∀ i, ε < ‖γ z - c i‖) ∧ (0 < z.im → 0 < (γ z).im)) ∧
      Piece.IsPart σ ∧ Piece.CarriesField σ (fun x => normalField K.normal (K.discBase c x).2)
        (fun x => normalField K.normal (K.discBase c x).2) ∧
      ∀ x, K.discBase c (σ x) = (γ (K.discBase c x).1, (K.discBase c x).2) := by
  obtain ⟨γ, a, ε, hε, h1, h2, hγ, ha, h⟩ := exists_shrink hc hc1
  have hg : MapsTo (fun p : ℂ × K => (γ p.1, p.2)) (K.discRegion c) (K.discRegion c) :=
    fun p hp => by
      obtain ⟨-, -, -, -, h3, h4, -⟩ := h p.1 hp.1 hp.2
      refine ⟨by linarith, fun i (hi : γ p.1 = c i) => (h4 i).not_ge ?_⟩
      rw [hi, sub_self, norm_zero]
      exact hε.le
  have hA : ∀ i, ∀ p ∈ K.discRegion c, 0 < (K.discLabel c i (γ p.1, p.2) *
      conj ((![fun p => a p.1, fun _ => 1] : Fin 2 → ℂ × K → ℂ) i p ^ 2 *
        K.discLabel c i p)).re := by
    have h3 : ∀ i, ∀ p ∈ K.discRegion c, K.discLabel c i (γ p.1, p.2) =
        (![fun p => a p.1, fun _ => 1] : Fin 2 → ℂ × K → ℂ) i p ^ 2 * K.discLabel c i p := by
      refine Fin.forall_fin_two.2 ⟨fun p hp => ?_, fun p _ => by simp [discLabel]⟩
      simp only [discLabel, Matrix.cons_val_zero, ← (h p.1 hp.1 hp.2).2.2.2.1]
      ring
    intro i p hp
    rw [← h3 i p hp, Complex.mul_conj, Complex.ofReal_re]
    exact Complex.normSq_pos.2 ((K.isLabelling_disc c).ne_zero i _ (hg hp))
  obtain ⟨σ, h3, h4, h5⟩ := IsLabelling.exists_map_of_plane (hA := K.isLabelling_disc c)
    (hE := finrank_neck) (he := K.isLocalFrameOn) (hA' := K.isLabelling_disc c)
    (hE' := finrank_neck) (he' := K.isLocalFrameOn) hg (B := fun p => planeDeriv γ p.1)
    (s := fun p => normalField K.normal p.2) (s' := fun p => normalField K.normal p.2)
    (c := fun _ => 1) (a := ![fun p => a p.1, fun _ => 1])
    (K.isStableFrame.contMDiff_normalField.comp contMDiff_snd).contMDiffOn
    (fun p _ => K.isStableFrame.normal_mul_self p.2)
    (fun p hp => K.isStableFrame.isPlaneAt (h p.1 hp.1 hp.2).1 p.2)
    (fun p hp q hq h => Prod.ext (hγ hp hq (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2)
    (fun p hp => (h p.1 hp.1 hp.2).2.1) contMDiffOn_const
    (fun _ _ => one_ne_zero) (fun p hp => by
      simpa [complexMatrix_one] using (h p.1 hp.1 hp.2).2.2.1) (fun _ _ => rfl)
    (Fin.forall_fin_two.2 ⟨ha.comp continuousOn_fst fun p hp => hp, continuousOn_const⟩) hA
  refine ⟨γ, ε, σ, hε, h1, h2, fun z hz hz' => ?_, h4, h5, h3⟩
  obtain ⟨h6, h7, -, -, h8⟩ := h z hz hz'
  exact ⟨h6, h7, h8⟩

/-- **The necks in the covering** around the holes and near the circle. -/
theorem exists_discNecks (hm : Odd m) {ε : ℝ} (hε : 0 < ε) (hc : ∀ i, |c i| + 4 * ε < 1)
    (hc' : ∀ i j, i ≠ j → 4 * ε < |c i - c j|) : ∃ κ : Fin (m + 1) → K.piece → K.disc c,
      (∀ i, Piece.IsPart (κ i) ∧ Piece.CarriesField (κ i)
        (fun y => normalField K.normal (K.base y).2)
        (fun x => normalField K.normal (K.discBase c x).2)) ∧
      (∀ i y, (K.discBase c (κ i y)).2 = (K.base y).2) ∧
      (∀ i j, i ≠ j → Disjoint (range (κ i)) (range (κ j))) ∧
      (∀ i y, ‖(K.discBase c (κ i y)).1‖ ≤ 1 - ε →
        ∃ k, ‖(K.discBase c (κ i y)).1 - c k‖ < ε) ∧
      ∀ x, (‖(K.discBase c x).1‖ = Real.exp (-ε / 2) ∨
          ∃ k, ‖(K.discBase c x).1 - c k‖ = Real.exp (-1) * ε) →
        ∃ i y, ‖K.plane y‖ = 1 ∧ κ i y = x := by
  obtain ⟨κ₀, h0, h0f, h0b⟩ := K.exists_outerNeck hε hc hm
  choose κ₁ h1 h1f h1b using fun i => K.exists_innerNeck (c := c) hε hc hc' i
  have hw : ∀ y : K.piece, Real.exp (-1) < ‖K.plane y‖ ∧ ‖K.plane y‖ < Real.exp 1 := base_mem
  have he : 0 < Real.exp (-1) * ε := mul_pos (Real.exp_pos _) hε
  -- the points of the necks
  have h2 : ∀ i y, ‖(K.discBase c (κ₁ i y)).1 - c i‖ = Real.exp (-1) * ε * ‖K.plane y‖ :=
    fun i y => by
      rw [h1b, add_sub_cancel_left, norm_mul, ← Complex.ofReal_mul, Complex.norm_of_nonneg he.le]
  have h3 : ∀ i y, ‖(K.discBase c (κ₁ i y)).1 - c i‖ < ε := fun i y => by
    rw [h2]
    refine (mul_lt_mul_of_pos_left (hw y).2 he).trans_eq ?_
    rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have h4 : ∀ y, 1 - ε < ‖(K.discBase c (κ₀ y)).1‖ := fun y => by
    obtain ⟨r, hr, hb, hl⟩ := h0b y
    have h5 : 0 < ‖r * K.plane y‖ :=
      norm_pos_iff.2 (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (plane_ne_zero y))
    have h6 := (Real.lt_log_iff_exp_lt (norm_pos_iff.2 (plane_ne_zero y))).2 (hw y).1
    have h7 := Real.log_le_sub_one_of_pos h5
    rw [hb]
    nlinarith
  have h5 : ∀ i y, ‖(K.discBase c (κ₁ i y)).1‖ < 1 - ε := fun i y => by
    have h6 := norm_add_le ((K.discBase c (κ₁ i y)).1 - c i) (c i)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h6
    linarith [h3 i y, hc i]
  -- the middles of the necks
  have h6 : ∀ {f : K.piece → K.disc c} (hf : Piece.IsPart f) {y : K.piece} {x : K.disc c},
      K.discBase c (f y) = K.discBase c x → ‖K.plane y‖ = 1 → ∃ y, ‖K.plane y‖ = 1 ∧ f y = x :=
    fun hf y x h hy => by
      obtain ⟨g, rfl⟩ := IsLabelling.base_eq_iff.1 h
      exact ⟨g • y, by rwa [plane, base_smul], hf.map_smul g y⟩
  have h7 : ∀ w : ℂ, ‖w‖ = 1 → ∀ s, ∃ y, K.base y = (w, s) := fun w hw s => by
    have h8 : (w, s) ∈ K.region := ⟨by simp [hw], by simp [hw]⟩
    rwa [← SetLike.mem_coe, ← range_base] at h8
  have h8 : ∀ i, Disjoint (range κ₀) (range (κ₁ i)) := fun i =>
    disjoint_range_iff.2 fun y y' h => by
      have h9 := h4 y
      rw [h] at h9
      exact lt_asymm h9 (h5 i y')
  have h9 : ∀ y, (K.discBase c (κ₀ y)).2 = (K.base y).2 := fun y => by
    obtain ⟨r, -, hb, -⟩ := h0b y
    rw [hb]
  have h10 : ∀ i y, (K.discBase c (κ₁ i y)).2 = (K.base y).2 := fun i y => by rw [h1b]
  refine ⟨Fin.cons κ₀ κ₁, Fin.cases ⟨h0, h0f⟩ fun i => ⟨h1 i, h1f i⟩, Fin.cases h9 h10, ?_, ?_, ?_⟩
  · refine Fin.cases (Fin.cases (fun h => (h rfl).elim) fun j _ => h8 j)
      fun i => Fin.cases (fun _ => (h8 i).symm) fun j hij => disjoint_range_iff.2 fun y y' h => ?_
    have h9 := h3 i y
    change κ₁ i y = κ₁ j y' at h
    rw [h] at h9
    have h10 := norm_sub_le ((K.discBase c (κ₁ j y')).1 - c j) ((K.discBase c (κ₁ j y')).1 - c i)
    rw [sub_sub_sub_cancel_left, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h10
    linarith [h3 j y', hc' i j fun h => hij (congrArg _ h)]
  · exact Fin.cases (fun y hy => ((h4 y).not_ge hy).elim) fun i y _ => ⟨i, h3 i y⟩
  · rintro x (hx | ⟨k, hx⟩)
    · have hx0 : (K.discBase c x).1 ≠ 0 := norm_pos_iff.1 (hx ▸ Real.exp_pos _)
      obtain ⟨y, hy⟩ := h7 ((K.discBase c x).1 / ‖(K.discBase c x).1‖) (by
        simp [norm_ne_zero_iff.2 hx0]) (K.discBase c x).2
      have hp : K.plane y = (K.discBase c x).1 / ‖(K.discBase c x).1‖ := congrArg Prod.fst hy
      have hn : ‖K.plane y‖ = 1 := by
        rw [hp]
        simp [norm_ne_zero_iff.2 hx0]
      obtain ⟨r, hr, hb, hl⟩ := h0b y
      rw [norm_mul, hn, mul_one, Complex.norm_of_nonneg hr.le, Real.log_one] at hl
      have hrx : r = ‖(K.discBase c x).1‖ := by
        rw [hx, ← Real.exp_log hr, hl]
        congr 1
        ring
      obtain ⟨y', hy', h9⟩ := h6 h0 (x := x) (hb.trans (by
        rw [hp, hrx, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx0)), hy]))
          hn
      exact ⟨0, y', hy', h9⟩
    · obtain ⟨y, hy⟩ := h7 (((K.discBase c x).1 - c k) / (Real.exp (-1) * ε : ℝ)) (by
        rw [norm_div, hx, Complex.norm_of_nonneg he.le, div_self he.ne']) (K.discBase c x).2
      have hp : K.plane y = ((K.discBase c x).1 - c k) / (Real.exp (-1) * ε : ℝ) :=
        congrArg Prod.fst hy
      obtain ⟨y', hy', h9⟩ := h6 (h1 k) (x := x) ((h1b k y).trans (by
        rw [hp, ← Complex.ofReal_mul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 he.ne'), hy,
          add_sub_cancel])) (by
            rw [hp, norm_div, hx, Complex.norm_of_nonneg he.le, div_self he.ne'])
      exact ⟨k.succ, y', hy', h9⟩

/-- The parallel copies lie in the covering. -/
theorem zeros_subset_of_mem_discPlaces {X : TwistedSpace} {j : K.disc c → X.toPiece}
    (hj : Piece.IsPart j) {k : ℕ} {p : Place X.toPiece} (hp : p ∈ discPlaces hj k) :
    p.zeros ⊆ range j := by
  obtain ⟨i, hi⟩ := exists_isPoint_of_mem_discPlaces hj hp
  rw [hi.zeros_eq]
  exact fun x hx => image_subset_range _ _ hx.1

/-- The smaller disc with holes is compact. -/
theorem isCompact_smallDisc {ε : ℝ} (hε : 0 < ε) : IsCompact (K.discBase c ⁻¹'
    {p | ‖p.1‖ ≤ 1 - ε ∧ ∀ i, ε ≤ ‖p.1 - c i‖}) := by
  refine IsLabelling.isCompact_preimage_base ?_ fun p hp =>
    ⟨by linarith [hp.1], fun i hi => (hp.2 i).not_gt (by simp [hi, hε])⟩
  have h0 : {p : ℂ × K | ‖p.1‖ ≤ 1 - ε ∧ ∀ i, ε ≤ ‖p.1 - c i‖} =
      {p : ℂ × K | ‖p.1‖ ≤ 1 - ε} ∩ ⋂ i, {p : ℂ × K | ε ≤ ‖p.1 - c i‖} := by
    ext p
    simp
  refine ((isCompact_closedBall (0 : ℂ) (1 - ε)).prod isCompact_univ).of_isClosed_subset ?_
    fun p hp => ⟨mem_closedBall_zero_iff.2 hp.1, trivial⟩
  rw [h0]
  exact (isClosed_le continuous_fst.norm continuous_const).inter (isClosed_iInter fun i =>
    isClosed_le continuous_const (continuous_fst.sub continuous_const).norm)

/-- The parallel copies in the covering are the images of those in a smaller space. -/
theorem forall₂_isImage_discPlaces {X Y : TwistedSpace} {j : K.disc c → X.toPiece}
    {j' : K.disc c → Y.toPiece} (hj : Piece.IsPart j) (hj' : Piece.IsPart j')
    {f : X.toPiece → Y.toPiece} (hf : ∀ x, f (j x) = j' x) (k : ℕ) :
    List.Forall₂ (Place.IsImage f) (discPlaces hj k) (discPlaces hj' k) := by
  refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun i _ =>
    ⟨?_, ?_⟩))
  · exact ((image_image f j _).trans (image_congr fun x _ => hf x)).symm
  · rintro _ ⟨x, -, rfl⟩
    rw [hf]
    exact (hj'.injective.extend_apply _ _ x).trans (hj.injective.extend_apply _ _ x).symm

end FurtherProofs.PropertyP.SurfaceNeck
