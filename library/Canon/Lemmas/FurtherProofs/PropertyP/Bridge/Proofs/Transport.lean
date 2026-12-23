/-
Insertions in the slices of a cylinder are moved across its holes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.EmptyPlace
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.MovedFibre
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PassingSurface
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.HoleTube
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.TurnedProduct

/-!
# Insertions pass holes

A cylinder over a three-manifold has a hole along the fibre of a map to the circle.  The fibre of
another map in a slice before the hole can be moved to that in a slice behind the hole if it meets
the hole at most in a curve around which there is an odd torus.

## Main definitions

* `FurtherProofs.PropertyP.IsStack.IsPassed`: the fibres which pass a hole.

## Main results

* `FurtherProofs.PropertyP.IsStack.places_eq_of_isPassed`: surfaces pass holes.
* `FurtherProofs.PropertyP.IsCircleProduct.isPassed`: the sheets of a product pass holes along
  such sheets.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- The surfaces of a list lie before the end of the slab. -/
private theorem exists_time_le {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q} {S : Slab X}
    {k : ℕ} {w : List S.angles} {p : Place X} (hp : p ∈ S.places k w) :
    ∃ i, ∀ x ∈ p.zeros, S.time x ≤ slotTime i := by
  induction w generalizing k with
  | nil => simp [Slab.places] at hp
  | cons E w ih =>
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨_, fun x hx => (Slab.time_mem_of_mem_zeros _ _ hx).2.2⟩
    · exact ih hp

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {a b E F : N → ℂ} {c : ℝ}
  {K M : List (ℝ × (N → ℂ))} {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}

/-- Next to the hole at the time `c` along the fibre of `F`, the fibre of `E` over `-1` is empty or
lies in a tube around an odd torus. -/
def IsStack.IsPassed (H : IsStack a b M)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (c : ℝ) (F E : N → ℂ) : Prop :=
  ∀ η > 0, ∃ r : ℝ, 0 < r ∧ r < η ∧ ((∀ y, Complex.normSq (F y - 1) ≤ r ^ 2 → E y ≠ -1) ∨
    ∃ τ : torusPiece 0 isLocalFrameOn_planeFrame → (H.cylinder hf).piece, Piece.IsPart τ ∧
      (∀ x, |((H.cylinder hf).base (τ x)).1 - c| < η) ∧
      ∀ x, (((H.cylinder hf).base x).1 - c) ^ 2 +
        Complex.normSq (F ((H.cylinder hf).base x).2 - 1) = r ^ 2 →
          E ((H.cylinder hf).base x).2 = -1 → x ∈ range τ)

/-- Fibres which do not meet the hole pass it. -/
theorem IsStack.isPassed_of_ne (H : IsStack a b M)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (hF : Continuous F)
    (hE : Continuous E) (h : ∀ y, F y = 1 → E y ≠ -1) : H.IsPassed hf c F E := fun η hη => by
  have h1 : Continuous fun y => Complex.normSq (F y - 1) :=
    Complex.continuous_normSq.comp (hF.sub continuous_const)
  obtain ⟨m, hm, hm'⟩ := (isClosed_singleton.preimage hE).isCompact.exists_forall_le' (a := 0)
    h1.continuousOn fun y hy => Complex.normSq_pos.2 (sub_ne_zero.2 fun h' => h y h' hy)
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ^ 2 < m := mem_nhdsWithin_of_mem_nhds
    (((continuous_pow 2).tendsto' (0 : ℝ) 0 (by simp)).eventually (gt_mem_nhds hm))
  have h3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < η := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hη)
  obtain ⟨r, hr, hrη, hr0⟩ := (h2.and (h3.and self_mem_nhdsWithin)).exists
  exact ⟨r, hr0, hrη, .inl fun y hy hE => ((hm' y hE).trans hy).not_gt hr⟩

variable {n : Counting} (hn : IsInvariant n) (hv : VanishesOnTori n) {X : TwistedSpace}
  (hX : X.IsConnected) {H : IsStack a b M}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ} {v : N → ℍ[ℝ]}
  {j : (H.cylinder hf).piece → X.toPiece} (hj : (H.cylinder hf).IsIn v X j)

include hn hv hX

/-- One surface passes one hole. -/
private theorem IsStack.place_eq_of_isPassed (hF : IsCircleMap F) {α β γ δ : ℝ}
    (hM : ∀ q ∈ M, q.1 ∈ Icc β γ → q = (c, F)) (hp : H.IsPassed hf c F E) (hE : IsCircleMap E)
    (hαβ : α < β) (hβ : β ≤ c) (hγ : c ≤ γ) (hγδ : γ < δ)
    (h₁ : ∀ t ∈ Ioo α β, ∀ y, (t, y) ∈ (H.cylinder hf).part)
    (h₂ : ∀ t ∈ Ioo γ δ, ∀ y, (t, y) ∈ (H.cylinder hf).part)
    {s t s' t' : ℝ} (hst : 0 < s ∧ s < t ∧ t < 1) (hst' : 0 < s' ∧ s' < t' ∧ t' < 1)
    {l : List (Place X.toPiece)} (hl : IsSeparated ((((H.cylinder hf).slab hαβ h₁).map
      hj.isPart).place (((H.cylinder hf).isAngle_slab hαβ h₁ hE).map hj.isPart) hst :: l))
    (hl' : IsSeparated ((((H.cylinder hf).slab hγδ h₂).map hj.isPart).place
      (((H.cylinder hf).isAngle_slab hγδ h₂ hE).map hj.isPart) hst' :: l)) {η : ℝ} (hη : 0 < η)
    (hlη : ∀ q ∈ l, ∀ x, |((H.cylinder hf).base x).1 - c| < η → j x ∉ q.zeros) :
    n X ((((H.cylinder hf).slab hαβ h₁).map hj.isPart).place
      (((H.cylinder hf).isAngle_slab hαβ h₁ hE).map hj.isPart) hst :: l) =
    n X ((((H.cylinder hf).slab hγδ h₂).map hj.isPart).place
      (((H.cylinder hf).isAngle_slab hγδ h₂ hE).map hj.isPart) hst' :: l) := by
  have hjp := hj.isPart
  let C := H.cylinder hf
  have hβα := sub_pos.2 hαβ
  have hδγ := sub_pos.2 hγδ
  set a₀ : ℝ := α + s * (β - α) with ha₀
  set b₀ : ℝ := α + t * (β - α) with hb₀
  set a₁ : ℝ := γ + s' * (δ - γ) with ha₁
  set b₁ : ℝ := γ + t' * (δ - γ) with hb₁
  have k1 : α < a₀ := lt_add_of_pos_right _ (mul_pos hst.1 hβα)
  have k2 : a₀ < b₀ := by nlinarith [hst.2.1]
  have hb₀β : b₀ < β := by nlinarith [hst.2.2]
  have hγa₁ : γ < a₁ := lt_add_of_pos_right _ (mul_pos hst'.1 hδγ)
  have k3 : b₀ < c := hb₀β.trans_le hβ
  have k4 : c < a₁ := hγ.trans_lt hγa₁
  have k5 : a₁ < b₁ := by nlinarith [hst'.2.1]
  have k6 : b₁ < δ := by nlinarith [hst'.2.2]
  have k7 : β < δ := hβ.trans_lt (hγ.trans_lt hγδ)
  have k8 : α < γ := hαβ.trans_le (hβ.trans hγ)
  obtain ⟨r, hr, hrη, hrF⟩ := hp (min (min (c - b₀) (a₁ - c)) η / 2)
    (half_pos (lt_min (lt_min (sub_pos.2 k3) (sub_pos.2 k4)) hη))
  have hr1 : 2 * r < c - b₀ := by
    linarith [min_le_left (min (c - b₀) (a₁ - c)) η, min_le_left (c - b₀) (a₁ - c)]
  have hr2 : 2 * r < a₁ - c := by
    linarith [min_le_left (min (c - b₀) (a₁ - c)) η, min_le_right (c - b₀) (a₁ - c)]
  have hr3 : 2 * r < η := by linarith [min_le_right (min (c - b₀) (a₁ - c)) η]
  let Q (p : ℝ × N) : ℝ := (p.1 - c) ^ 2 + Complex.normSq (F p.2 - 1)
  let κ (p : ℝ × N) : ℝ := 1 - stepBetween (r ^ 2 / 2) (3 * r ^ 2 / 2) (Q p)
  have hQs : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ Q := by
    have h1 : ContDiff ℝ ∞ fun w : ℝ × ℂ => (w.1 - c) ^ 2 + Complex.normSq (w.2 - 1) := by
      simp only [Complex.normSq_apply]
      have h2 : ContDiff ℝ ∞ fun w : ℝ × ℂ => (w.2 - 1).re :=
        Complex.reCLM.contDiff.comp (contDiff_snd.sub contDiff_const)
      have h3 : ContDiff ℝ ∞ fun w : ℝ × ℂ => (w.2 - 1).im :=
        Complex.imCLM.contDiff.comp (contDiff_snd.sub contDiff_const)
      fun_prop
    exact h1.contMDiff.comp (contMDiff_fst.prodMk_space (hF.contMDiff.comp contMDiff_snd))
  have hκs : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ κ :=
    (contDiff_const.sub contDiff_stepBetween).contMDiff.comp hQs
  have hr0 : r ^ 2 / 2 < 3 * r ^ 2 / 2 := by nlinarith [sq_pos_of_pos hr]
  have hQr {p : ℝ × N} (h : Q p < 3 * r ^ 2 / 2) : |p.1 - c| < 2 * r := by
    refine abs_lt_of_sq_lt_sq ?_ (by positivity)
    have h1 : 0 ≤ Complex.normSq (F p.2 - 1) := Complex.normSq_nonneg _
    have h2 : (p.1 - c) ^ 2 + Complex.normSq (F p.2 - 1) < 3 * r ^ 2 / 2 := h
    nlinarith [sq_pos_of_pos hr]
  have hκ0 {p : ℝ × N} (h : κ p ≠ 0) : |p.1 - c| < 2 * r := hQr (not_le.1 fun h1 => h (by
    simp only [κ, stepBetween_of_ge hr0 h1, sub_self]))
  have hκr {p : ℝ × N} : κ p = 1 / 2 ↔ Q p = r ^ 2 := by
    have h1 := stepBetween_eq_half_iff hr0 (t := Q p)
    have h2 : (r ^ 2 / 2 + 3 * r ^ 2 / 2) / 2 = r ^ 2 := by ring
    rw [h2] at h1
    rw [← h1]
    constructor <;> intro h <;> simp only [κ] at h ⊢ <;> linarith
  have hx {V : Type} [Zero V] (g : C.piece → V) (x : C.piece) : Function.extend j g 0 (j x) = g x :=
    hjp.injective.extend_apply _ _ x
  have hs {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : C.piece → V}
      (hg : ContMDiff (𝓡 4) 𝓘(ℝ, V) ∞ g) {S : Set C.piece} :
      ContMDiffOn (𝓡 4) 𝓘(ℝ, V) ∞ (Function.extend j g 0) (j '' S) := by
    rintro _ ⟨x, -, rfl⟩
    refine ((hjp.isLocalDiffeomorph x).contMDiffAt_comp_iff.1 ?_).contMDiffWithinAt
    rw [Function.extend_comp hjp.injective]
    exact hg x
  have hB := HoledCylinder.contMDiff_base (C := C)
  have hstep {α β s t u : ℝ} (h : 0 < β - α) (h' : s < t) :
      stepBetween s t ((u - α) / (β - α)) = stepBetween (α + s * (β - α)) (α + t * (β - α)) u := by
    rw [stepBetween, stepBetween]
    congr 1
    have h1 := (sub_pos.2 h').ne'
    have h2 : α + t * (β - α) - (α + s * (β - α)) = (t - s) * (β - α) := by ring
    rw [h2]
    field_simp
    ring
  refine hn.eq_of_bump hX (U := j '' {x | (C.base x).1 ∈ Ioo α δ})
    (E := Function.extend j (fun x => E (C.base x).2) 0)
    (t := Function.extend j (fun x => (C.base x).1) 0)
    (β := Function.extend j (fun x => κ (C.base x)) 0) k2 (k3.trans k4) k5
    (hjp.isOpenEmbedding.isOpenMap _ (isOpen_Ioo.preimage (continuous_fst.comp hB.continuous)))
    ?_ (hs (hE.contMDiff.comp (contMDiff_snd.comp hB))) ?_ (hs (contMDiff_fst.comp hB))
    (hs (hκs.comp hB)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hl hl' ?_ ?_
  · rintro g _ ⟨x, h, rfl⟩
    rw [← hjp.map_smul]
    simp only [hx, HoledCylinder.base_smul, and_true]
    exact ⟨g • x, by rwa [mem_ofPred, HoledCylinder.base_smul], rfl⟩
  · rintro _ ⟨x, h, rfl⟩
    rw [hx]
    exact hE.norm_eq_one _
  · rintro _ ⟨x, h, rfl⟩
    rw [hx, hx]
    intro h1
    obtain ⟨h2, h3⟩ := abs_lt.1 (hκ0 h1)
    exact ⟨by linarith, by linarith⟩
  · let Z : Set (ℝ × N) := {p | p.1 ∈ Icc a₀ b₁ ∧ κ p ≤ 1 / 2}
    have hZ : IsCompact Z := by
      refine (isCompact_Icc.prod isCompact_univ).of_isClosed_subset
        ((isClosed_Icc.preimage continuous_fst).inter
          (isClosed_le hκs.continuous continuous_const)) fun p hp => ⟨hp.1, trivial⟩
    have hZp : ∀ p ∈ Z, p ∈ C.part := by
      rintro ⟨u, y⟩ ⟨h1, h2⟩
      rcases lt_or_ge u β with h3 | h3
      · exact h₁ u ⟨k1.trans_le h1.1, h3⟩ y
      rcases lt_or_ge γ u with h4 | h4
      · exact h₂ u ⟨h4, h1.2.trans_lt k6⟩ y
      have h5 := (h₁ a₀ ⟨k1, k2.trans hb₀β⟩ y).1.1
      have h6 := (h₂ b₁ ⟨hγa₁.trans k5, k6⟩ y).1.1
      refine ⟨⟨⟨h5.1.trans_le h1.1, h1.2.trans_lt h6.2⟩, trivial⟩, fun h7 => ?_⟩
      obtain ⟨q, hq, h8⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h7)
      have h9 := eq_of_hole_eq_zero ((H.hole q hq).2.norm_eq_one y) h8
      obtain rfl := hM q hq (h9 ▸ ⟨h3, h4⟩)
      have h10 : F y = 1 := by
        have h10 : (1 - ((u : ℂ) - c)) - (1 + (u - c)) * F y = 0 := h8
        rw [show u = c from h9] at h10
        linear_combination -h10
      have h11 : Q (u, y) = 0 := by simp [Q, show u = c from h9, h10]
      have h12 : stepBetween (r ^ 2 / 2) (3 * r ^ 2 / 2) 0 = 0 :=
        stepBetween_of_le hr0 (by positivity)
      simp only [κ, h11, h12] at h2
      norm_num at h2
    convert (HoledCylinder.isCompact_preimage_base (C := C) hZ hZp).image
      hjp.contMDiff.continuous using 1
    ext y
    constructor
    · rintro ⟨⟨x, -, rfl⟩, h1, h2⟩
      rw [hx] at h1 h2
      exact ⟨x, ⟨h1, h2⟩, rfl⟩
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      rw [mem_ofPred, hx, hx]
      exact ⟨⟨x, ⟨k1.trans_le h1.1, h1.2.trans_lt k6⟩, rfl⟩, h1, h2⟩
  · rintro _ ⟨x, h, rfl⟩
    exact ⟨x, ⟨h.1, h.2.trans k7⟩, rfl⟩
  · rintro _ ⟨x, h, rfl⟩
    exact ⟨x, ⟨k8.trans h.1, h.2⟩, rfl⟩
  · rintro _ ⟨x, h, rfl⟩
    rw [hx, hx, ← hstep hβα hst.2.1, ← hx (fun x => ((C.base x).1 - α) / (β - α)),
      ← hx (fun x => E (C.base x).2)]
    rfl
  · rintro _ ⟨x, h, rfl⟩
    rw [hx, hx, ← hstep hδγ hst'.2.1, ← hx (fun x => ((C.base x).1 - γ) / (δ - γ)),
      ← hx (fun x => E (C.base x).2)]
    rfl
  · rintro _ ⟨x, h, rfl⟩
    rw [hx]
    exact fun h1 => ⟨x, ⟨k1.trans h1.1, h1.2.trans hb₀β⟩, rfl⟩
  · rintro _ ⟨x, h, rfl⟩
    rw [hx]
    exact fun h1 => ⟨x, ⟨hγa₁.trans h1.1, h1.2.trans k6⟩, rfl⟩
  · refine fun q hq => disjoint_right.2 ?_
    rintro _ ⟨⟨x, h, rfl⟩, h1, -⟩
    rw [hx] at h1
    exact hlη q hq x ((hκ0 (h1.trans_ne (by norm_num))).trans hr3)
  · intro q hq
    have h1 : ∀ y ∈ q.zeros, ∃ x, j x = y ∧ Q (C.base x) = r ^ 2 ∧ E (C.base x).2 = -1 :=
      fun y hy => by
      obtain ⟨⟨x, -, rfl⟩, h1, h2⟩ := hq hy
      rw [hx] at h1 h2
      exact ⟨x, rfl, hκr.1 h1, h2⟩
    obtain ⟨-, hl₀⟩ := List.pairwise_cons.1 hl
    obtain h2 | ⟨τ, hτ, hτc, hτE⟩ := hrF
    · refine hn.number_eq_zero hX (eq_empty_of_forall_notMem fun y hy => ?_) hl₀
      obtain ⟨x, -, h3, h4⟩ := h1 y hy
      exact h2 _ (by nlinarith [sq_nonneg ((C.base x).1 - c)]) h4
    · refine hv.eq_zero hn hX (hjp.comp hτ) (List.pairwise_cons.2 ⟨fun p hp => ?_, hl₀⟩) ?_ ?_
      · refine disjoint_left.2 fun y hy => ?_
        obtain ⟨x, rfl, h3, h4⟩ := h1 y hy
        refine hlη p hp x (lt_of_lt_of_le ?_ hr3.le)
        exact hQr (p := C.base x) (by linarith)
      · intro y hy
        obtain ⟨x, rfl, h3, h4⟩ := h1 y hy
        obtain ⟨x, rfl⟩ := hτE x h3 h4
        exact ⟨x, rfl⟩
      · refine fun p hp => disjoint_right.2 ?_
        rintro _ ⟨x, rfl⟩
        refine hlη p hp _ ((hτc x).trans_le ?_)
        linarith [min_le_right (min (c - b₀) (a₁ - c)) η]

/-- Surfaces pass one hole. -/
private theorem IsStack.places_eq_of_isPassed_one (hF : IsCircleMap F) {α β γ δ : ℝ}
    (hM : ∀ q ∈ M, q.1 ∈ Icc β γ → q = (c, F)) (hαβ : α < β) (hβ : β ≤ c) (hγ : c ≤ γ) (hγδ : γ < δ)
    (h₁ : ∀ t ∈ Ioo α β, ∀ y, (t, y) ∈ (H.cylinder hf).part)
    (h₂ : ∀ t ∈ Ioo γ δ, ∀ y, (t, y) ∈ (H.cylinder hf).part)
    {w : List {E : N → ℂ // IsCircleMap E}} (hw : ∀ E ∈ w, H.IsPassed hf c F E.1) {k : ℕ}
    {l : List (Place X.toPiece)} (hl : IsSeparated l)
    (hl₁ : (((H.cylinder hf).slab hαβ h₁).map hj.isPart).IsFree l (slotTime (4 * k)) 1)
    (hl₂ : (((H.cylinder hf).slab hγδ h₂).map hj.isPart).IsFree l (slotTime (4 * k)) 1)
    (hlc : ∀ q ∈ l, ∀ᶠ t in 𝓝 c, ∀ x, ((H.cylinder hf).base x).1 = t → j x ∉ q.zeros) :
    n X ((((H.cylinder hf).slab hαβ h₁).map hj.isPart).places k
      (w.map fun E => ⟨_, ((H.cylinder hf).isAngle_slab hαβ h₁ E.2).map hj.isPart⟩) ++ l) =
    n X ((((H.cylinder hf).slab hγδ h₂).map hj.isPart).places k
      (w.map fun E => ⟨_, ((H.cylinder hf).isAngle_slab hγδ h₂ E.2).map hj.isPart⟩) ++ l) := by
  set S₁ := ((H.cylinder hf).slab hαβ h₁).map hj.isPart
  set S₂ := ((H.cylinder hf).slab hγδ h₂).map hj.isPart
  have ht₁ (x) : S₁.time (j x) = (((H.cylinder hf).base x).1 - α) / (β - α) :=
    hj.isPart.injective.extend_apply _ _ x
  have ht₂ (x) : S₂.time (j x) = (((H.cylinder hf).base x).1 - γ) / (δ - γ) :=
    hj.isPart.injective.extend_apply _ _ x
  induction w generalizing k l with
  | nil => rfl
  | cons E w ih =>
    let E₁ (E : {E : N → ℂ // IsCircleMap E}) : S₁.angles :=
      ⟨_, ((H.cylinder hf).isAngle_slab hαβ h₁ E.2).map hj.isPart⟩
    let E₂ (E : {E : N → ℂ // IsCircleMap E}) : S₂.angles :=
      ⟨_, ((H.cylinder hf).isAngle_slab hγδ h₂ E.2).map hj.isPart⟩
    let p₂ := S₂.place (E₂ E).2 (slot_mem (Nat.lt_succ_self (4 * k)))
    let L := S₁.places (k + 1) (w.map E₁) ++ l
    have h1 : slotTime (4 * k) < slotTime (4 * (k + 1)) := slotTime_lt (by lia)
    have h2 : slotTime (4 * k + 1) < slotTime (4 * (k + 1)) := slotTime_lt (by lia)
    have hd : Disjoint S₂.region S₁.region := disjoint_left.2 fun y => by
      rintro ⟨x, hx, rfl⟩ ⟨x', hx', h⟩
      rw [hj.isPart.injective h] at hx'
      exact (hx.1.trans hx'.2).not_ge (hβ.trans hγ)
    have hL₁ : IsSeparated L := Slab.isSeparated_places hl (hl₁.mono h1.le le_rfl)
    have hp₂l : ∀ q ∈ l, Disjoint p₂.zeros q.zeros :=
      (hl₂.mono le_rfl (slotTime_mem _).2.le).disjoint fun _ => Slab.time_mem_of_mem_zeros _ _
    have hL₂ : IsSeparated (p₂ :: L) := List.pairwise_cons.2 ⟨fun q hq =>
      (List.mem_append.1 hq).elim (fun hq => hd.mono (fun x hx => hx.1) fun x hx =>
        (Slab.region_of_mem_places hq).subset hx.1) (hp₂l q), hL₁⟩
    have hl₂' : IsSeparated (p₂ :: l) := List.pairwise_cons.2 ⟨hp₂l, hl⟩
    have hf₂ : S₂.IsFree (p₂ :: l) (slotTime (4 * (k + 1))) 1 :=
      (hl₂.mono h1.le le_rfl).cons_place (.inl h2)
    have hLc : ∀ q ∈ L, ∀ᶠ t in 𝓝 c, ∀ x, ((H.cylinder hf).base x).1 = t → j x ∉ q.zeros :=
      fun q hq => (List.mem_append.1 hq).elim (fun hq => by
        obtain ⟨i, hi⟩ := exists_time_le hq
        have h3 : α + slotTime i * (β - α) < c := by nlinarith [(slotTime_mem i).2]
        filter_upwards [lt_mem_nhds h3] with t ht x hx h4
        have h5 := hi _ h4
        rw [ht₁, div_le_iff₀ (sub_pos.2 hαβ)] at h5
        linarith) (hlc q)
    obtain ⟨η, hη, hLη⟩ := Metric.eventually_nhds_iff.1
      ((eventually_all_finite L.finite_toSet).2 hLc)
    calc n X (S₁.places k ((E :: w).map E₁) ++ l) = n X (p₂ :: L) :=
          H.place_eq_of_isPassed hn hv hX hj hF hM (hw E List.mem_cons_self) E.2 hαβ hβ hγ hγδ h₁
            h₂ _ _ (Slab.isSeparated_places (w := (E :: w).map E₁) hl hl₁) hL₂ hη fun q hq x hx =>
              hLη hx q hq x rfl
      _ = n X (S₁.places (k + 1) (w.map E₁) ++ p₂ :: l) := hn.perm hX hL₂ List.perm_middle.symm
      _ = n X (S₂.places (k + 1) (w.map E₂) ++ p₂ :: l) := by
        refine ih (fun E hE => hw E (List.mem_cons_of_mem _ hE)) hl₂'
          (List.forall_mem_cons.2 ⟨?_, hlc⟩) (Slab.isFree_cons.2
            ⟨fun x hx hxS => (disjoint_left.1 hd hx.1 hxS).elim, hl₁.mono h1.le le_rfl⟩) hf₂
        have h3 : c < γ + slotTime (4 * k) * (δ - γ) := by nlinarith [(slotTime_mem (4 * k)).1]
        filter_upwards [gt_mem_nhds h3] with t ht x hx h4
        have h5 := (Slab.time_mem_of_mem_zeros _ _ h4).2.1
        rw [ht₂, le_div_iff₀ (sub_pos.2 hγδ)] at h5
        linarith
      _ = n X (p₂ :: (S₂.places (k + 1) (w.map E₂) ++ l)) :=
        hn.perm hX (Slab.isSeparated_places hl₂' hf₂) List.perm_middle

/-- **Surfaces pass holes.** -/
theorem IsStack.places_eq_of_isPassed (hM : M.Pairwise fun h h' => h.1 ≠ h'.1) {α β γ δ : ℝ}
    (hαβ : α < β) (hβγ : β ≤ γ) (hγδ : γ < δ)
    (h₁ : ∀ t ∈ Ioo α β, ∀ y, (t, y) ∈ (H.cylinder hf).part)
    (h₂ : ∀ t ∈ Ioo γ δ, ∀ y, (t, y) ∈ (H.cylinder hf).part)
    {w : List {E : N → ℂ // IsCircleMap E}}
    (hw : ∀ q ∈ M, q.1 ∈ Icc β γ → ∀ E ∈ w, H.IsPassed hf q.1 q.2 E.1) {k : ℕ}
    {l : List (Place X.toPiece)} (hl : IsSeparated l)
    (hl₁ : (((H.cylinder hf).slab hαβ h₁).map hj.isPart).IsFree l (slotTime (4 * k)) 1)
    (hl₂ : (((H.cylinder hf).slab hγδ h₂).map hj.isPart).IsFree l (slotTime (4 * k)) 1)
    (hlt : ∀ q ∈ l, ∀ c ∈ Icc β γ, ∀ᶠ t in 𝓝 c, ∀ x, ((H.cylinder hf).base x).1 = t →
      j x ∉ q.zeros) :
    n X ((((H.cylinder hf).slab hαβ h₁).map hj.isPart).places k
      (w.map fun E => ⟨_, ((H.cylinder hf).isAngle_slab hαβ h₁ E.2).map hj.isPart⟩) ++ l) =
    n X ((((H.cylinder hf).slab hγδ h₂).map hj.isPart).places k
      (w.map fun E => ⟨_, ((H.cylinder hf).isAngle_slab hγδ h₂ E.2).map hj.isPart⟩) ++ l) := by
  induction hm : {q | q ∈ M ∧ q.1 ∈ Icc β γ}.ncard using Nat.strong_induction_on
    generalizing γ δ with | _ m ih
  have hfin : {q | q ∈ M ∧ q.1 ∈ Icc β γ}.Finite := M.finite_toSet.subset fun q hq => hq.1
  rcases {q | q ∈ M ∧ q.1 ∈ Icc β γ}.eq_empty_or_nonempty with h0 | h0
  · exact H.places_eq_of_isPassed_one hn hv hX hj (F := fun _ => -1) (c := β)
      ⟨contMDiff_const, fun _ => by simp⟩ (fun q hq hqβ => (h0.subset ⟨hq, hqβ⟩).elim) hαβ le_rfl
      hβγ hγδ h₁ h₂ (fun E _ => H.isPassed_of_ne hf continuous_const E.2.contMDiff.continuous
        fun y hy => by norm_num at hy) hl hl₁ hl₂ fun q hq => hlt q hq β ⟨le_rfl, hβγ⟩
  obtain ⟨⟨c, F⟩, ⟨hc, hcβ⟩, hmax⟩ := exists_max_image _ Prod.fst hfin h0
  have : Std.Symm fun h h' : ℝ × (N → ℂ) => h.1 ≠ h'.1 := ⟨fun _ _ => Ne.symm⟩
  have hu : ∀ q ∈ M, q.1 = c → q = (c, F) := fun q hq h => by
    by_contra h'
    exact hM.forall hq hc h' h
  have hF := (H.hole _ hc).2
  have hlc := fun q hq => hlt q hq c hcβ
  rcases {q | q ∈ M ∧ q.1 ∈ Ico β c}.eq_empty_or_nonempty with h0 | h0
  · refine H.places_eq_of_isPassed_one hn hv hX hj hF (fun q hq hqβ => hu q hq ?_) hαβ hcβ.1 hcβ.2
      hγδ h₁ h₂ (hw _ hc hcβ) hl hl₁ hl₂ hlc
    exact (hmax q ⟨hq, hqβ⟩).eq_of_not_lt fun h => h0.subset ⟨hq, hqβ.1, h⟩
  obtain ⟨⟨d, F'⟩, ⟨hd, hdβ⟩, hmax'⟩ := exists_max_image _ Prod.fst (M.finite_toSet.subset
    fun q hq => hq.1) h0
  -- the slab between the last two holes
  have h₃ : ∀ t ∈ Ioo d c, ∀ y, (t, y) ∈ (H.cylinder hf).part := fun t ht y =>
    ⟨⟨⟨by linarith [(H.hole _ hd).1.1, ht.1], ht.2.trans (H.hole _ hc).1.2⟩, trivial⟩,
      stackHole_ne_zero (fun q hq => (H.hole q hq).2) fun q hq h =>
        (hmax' q ⟨hq, (hdβ.1.trans ht.1.le).trans_eq h.symm, h.trans_lt ht.2⟩).not_gt
          (ht.1.trans_eq h.symm)⟩
  have hl₃ : (((H.cylinder hf).slab hdβ.2 h₃).map hj.isPart).IsFree l (slotTime (4 * k)) 1 := by
    rintro q hq _ hx ⟨x, hx', rfl⟩
    exact ((hlt q hq _ ⟨hdβ.1.trans hx'.1.le, hx'.2.le.trans hcβ.2⟩).self_of_nhds x rfl hx).elim
  have hd1 : Icc β d ⊆ Icc β γ := Icc_subset_Icc_right (hdβ.2.le.trans hcβ.2)
  refine (ih _ ?_ hdβ.1 hdβ.2 h₃ (fun q hq hqβ => hw q hq (hd1 hqβ)) hl₃
    (fun q hq t ht => hlt q hq t (hd1 ht)) rfl).trans
    (H.places_eq_of_isPassed_one hn hv hX hj hF (fun q hq hqβ => hu q hq ?_) hdβ.2 le_rfl hcβ.2
      hγδ h₃ h₂ (hw _ hc hcβ) hl hl₃ hl₂ hlc)
  · rw [← hm]
    refine ncard_lt_ncard (ssubset_iff_exists.2 ⟨fun q hq => ⟨hq.1, hd1 hq.2⟩, (c, F), ⟨hc, hcβ⟩,
      fun h => hdβ.2.not_ge h.2.2⟩) hfin
  · exact (hmax q ⟨hq, hcβ.1.trans hqβ.1, hqβ.2⟩).antisymm hqβ.1

omit hn hv hX

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] {J : S × ℝ → N} {g : S → ℂ} {u z : N → ℂ}

/-- Fibres which meet the hole only in a crossing curve pass it. -/
private theorem IsCircleProduct.isPassed_of_eq (hJ : IsCircleProduct J) (H : IsStack a b M)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (hM : M.Perm ((c, F) :: K))
    (hK : ∀ q ∈ K, q.1 ≠ c) (hF : ∀ s t, F (J (s, t)) = Complex.exp (t * Complex.I))
    (hu : ∀ s t, u (J (s, t)) = g s) (hg : IsCrossing g fun s => b (J (s, 0)))
    (hE : ∀ y, u y = 1 → E y = F y) : H.IsPassed hf c F E := fun η hη => by
  obtain ⟨r, τ, hr, hrη, hτ, hτc, h⟩ := H.exists_holeTube hM hK hf
    (hJ.isCollar (fun q => hF q.1 q.2) one_pos (by linarith [Real.pi_gt_three]))
    (by linarith [Real.pi_gt_three]) hg (lt_min hη one_pos)
  refine ⟨r, hr, hrη.trans_le (min_le_left _ _), .inr ⟨τ, hτ, fun x =>
    (hτc x).trans_le (min_le_left _ _), fun x hx hx' => h x hx fun s t _ hst hg1 => ?_⟩⟩
  have h1 := (hE _ (by rw [← hst, hu, hg1])).symm.trans hx'
  rw [h1] at hx
  have h2 : Complex.normSq (-1 - 1) = 4 := by norm_num [Complex.normSq_apply]
  nlinarith [sq_nonneg (((H.cylinder hf).base x).1 - c), hrη.trans_le (min_le_right _ _)]

/-- **Sheets pass holes** along the sheets `z` and `u * z` of a product. -/
theorem IsCircleProduct.isPassed (hJ : IsCircleProduct J) (H : IsStack a b M)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hM : M.Pairwise fun h h' => h.1 ≠ h'.1)
    (hz : ∀ s t, z (J (s, t)) = Complex.exp (t * Complex.I)) (hu : ∀ s t, u (J (s, t)) = g s)
    (hg : IsCrossing g fun s => b (J (s, 0))) (hc : (c, F) ∈ M) (hF : F = z ∨ F = u * z)
    (hE : E = z ∨ E = u * z) : H.IsPassed hf c F E := by
  have hFc : Continuous F := (H.hole _ hc).2.contMDiff.continuous
  have h1 : H.IsPassed hf c F F := H.isPassed_of_ne hf hFc hFc fun y hy => by norm_num [hy]
  obtain ⟨K, hMK, hK⟩ : ∃ K, M.Perm ((c, F) :: K) ∧ ∀ q ∈ K, q.1 ≠ c := by
    obtain ⟨l, l', rfl⟩ := List.append_of_mem hc
    exact ⟨_, List.perm_middle, fun q hq =>
      (List.rel_of_pairwise_cons (List.perm_middle.pairwise hM Ne.symm) hq).symm⟩
  rcases hF with rfl | rfl <;> rcases hE with rfl | rfl
  · exact h1
  · exact hJ.isPassed_of_eq H hf hMK hK hz hu hg fun y hy => by simp [hy]
  · exact (hJ.turn hg.contMDiff hg.norm_eq_one).isPassed_of_eq H hf hMK hK
      (mul_apply_turn hz hu hg.norm_eq_one) (fun s t => hu _ _) (hJ.isCrossing_turn H.right hg)
      fun y hy => by simp [hy]
  · exact h1

end FurtherProofs.PropertyP
