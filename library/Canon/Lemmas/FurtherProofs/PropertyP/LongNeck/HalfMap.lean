/-
The half of a twisted space with an infinite end is mapped to a union.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Replacement

/-!
# Maps of halves to unions

The union of two halves contains each half only up to a finite time on its neck.  But there is a
smooth map of the whole half, which is constant in the time far out on the neck.  So functions on
the union give functions on the half.  In the same way functions on a twisted space give functions
on the complement of a part.

## Main definition

* `FurtherProofs.PropertyP.TwistedHalf.IsHalfMap`: maps of a complement to the space.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_halfMap`
* `FurtherProofs.PropertyP.TwistedHalf.IsComplement.exists_isHalfMap`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- The times of a half line, moved into an interval. -/
private def shrink (T t : ℝ) : ℝ :=
  2 * T - (1 / 4 + (2 * T - t - 1 / 4) * Real.smoothTransition (8 * (2 * T - t) - 2))

private theorem contDiff_shrink (T : ℝ) : ContDiff ℝ ∞ (shrink T) := by
  unfold shrink
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  fun_prop

private theorem shrink_eq {T t : ℝ} (h : t ≤ 2 * T - 3 / 8) : shrink T t = t := by
  rw [shrink, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

private theorem shrink_eq_sub {T t : ℝ} (h : 2 * T - 1 / 4 ≤ t) : shrink T t = 2 * T - 1 / 4 := by
  rw [shrink, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

private theorem shrink_mem_Icc {T t : ℝ} (h : 2 * T - 3 / 8 ≤ t) :
    2 * T - shrink T t ∈ Icc (1 / 4) (3 / 8) := by
  rcases le_or_gt (2 * T - 1 / 4) t with h1 | h1
  · rw [shrink_eq_sub h1]
    constructor <;> linarith
  · have h2 := Real.smoothTransition.nonneg (8 * (2 * T - t) - 2)
    have h3 := Real.smoothTransition.le_one (8 * (2 * T - t) - 2)
    rw [shrink, sub_sub_cancel]
    constructor <;> nlinarith

private theorem shrink_mem {T t : ℝ} (hT : 1 ≤ T) (ht : 0 < t) : shrink T t ∈ Ioo 0 (2 * T) := by
  rcases le_total t (2 * T - 3 / 8) with h | h
  · rw [shrink_eq h]
    exact ⟨ht, by linarith⟩
  · obtain ⟨h1, h2⟩ := shrink_mem_Icc h
    constructor <;> linarith

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {L : TwistedHalf f A c} {R : TwistedHalf f' A' c} {X : TwistedSpace}
  {i : OpenPartialHomeomorph L.toPiece X} {k : OpenPartialHomeomorph R.toPiece X} {T : ℝ}

/-- The infinite end of a half is moved into the neck of a union. -/
theorem TwistedHalf.IsUnion.exists_halfMap (h : L.IsUnion R X i k T) :
    ∃ F : L.toPiece → X, ContMDiff (𝓡 4) (𝓡 4) ∞ F ∧ (∀ (g : Fin 2 → ℤˣ) x, F (g • x) = g • F x) ∧
      (∀ x, L.neckTime x ≤ 2 * T - 3 / 8 → F x = i x) ∧
      ∀ t y, 2 * T - 3 / 8 ≤ t → ∃ s ∈ Icc (1 / 4 : ℝ) (3 / 8), (2 * T - 1 / 4 ≤ t → s = 1 / 4) ∧
        F (L.neck (t, y)) = k (R.neck (s, y)) := by
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  have hT := h.one_le
  have hL := L.isProductEnd
  let ρ : L.toPiece → L.toPiece := fun x =>
    if 0 < L.neckTime x then L.neck (shrink T (L.neckTime x), (L.neck.symm x).2) else x
  have hc := L.isNeckTimeFunction.contMDiff
  have hρ {x} (hx : L.neckTime x ≤ 2 * T - 3 / 8) : ρ x = x := by
    by_cases h0 : 0 < L.neckTime x
    · refine (if_pos h0).trans ?_
      rw [shrink_eq hx, ← hL.isProductPart.symm_fst h0]
      exact L.neck.right_inv (hL.target_eq.superset h0)
    · exact if_neg h0
  have hρ' {t} {y} (ht : 0 < t) : ρ (L.neck (t, y)) = L.neck (shrink T t, y) := by
    have h1 := hL.height (t, y) ht
    refine (if_pos (h1.symm ▸ ht)).trans ?_
    rw [h1, L.neck.left_inv (hL.isProductPart.mem_source (p := (t, y)) ht)]
  have hn (x) : L.neckTime (ρ x) < 2 * T := by
    by_cases h0 : 0 < L.neckTime x
    · obtain ⟨y, hy⟩ := hL.isNeckEnd.exists_eq x h0
      rw [← hy, hρ' h0, hL.height _ (shrink_mem hT h0).1]
      exact (shrink_mem hT h0).2
    · rw [hρ (by linarith)]
      linarith
  have hs : ContMDiff (𝓡 4) (𝓡 4) ∞ ρ := fun x => by
    rcases lt_or_ge (L.neckTime x) (2 * T - 3 / 8) with h0 | h0
    · refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt hc.continuous continuous_const).mem_nhds h0] with y hy
      exact hρ (le_of_lt hy)
    · have h1 : 0 < L.neckTime x := by linarith
      have h2 : x ∈ L.neck.target := hL.target_eq.superset h1
      refine ContMDiffAt.congr_of_eventuallyEq (f := fun x =>
        L.neck (shrink T (L.neckTime x), (L.neck.symm x).2)) ?_ ?_
      · refine ContMDiffAt.comp x (hL.contMDiffOn.contMDiffAt (L.neck.open_source.mem_nhds
          (hL.isProductPart.mem_source (shrink_mem hT h1).1))) ?_
        exact ((contDiff_shrink T).contMDiff.comp hc).contMDiffAt.prodMk
          ((contMDiff_snd _).comp x (hL.contMDiffOn_symm.contMDiffAt
            (L.neck.open_target.mem_nhds h2)))
      · filter_upwards [(isOpen_lt continuous_const hc.continuous).mem_nhds h1] with y hy
        exact if_pos hy
  have hg (g : Fin 2 → ℤˣ) (x) : ρ (g • x) = g • ρ x := by
    by_cases h0 : 0 < L.neckTime x
    · obtain ⟨y, hy⟩ := hL.isNeckEnd.exists_eq x h0
      rw [← hy, ← hL.smul _ _ _ h0, hρ' h0, hρ' h0, hL.smul _ _ _ (shrink_mem hT h0).1]
    · rw [hρ (x := x) (by linarith), hρ]
      rw [L.isNeckTimeFunction.smul]
      linarith
  have hi (x) : ρ x ∈ i.source := hσ.left.source_eq.superset (hn x)
  refine ⟨fun x => i (ρ x), fun x => ?_, fun g x => ?_, fun x hx => congrArg i (hρ hx),
    fun t y ht => ⟨_, shrink_mem_Icc ht, fun ht' => by rw [shrink_eq_sub ht', sub_sub_cancel], ?_⟩⟩
  · exact (hσ.left.identification.contMDiffOn.contMDiffAt (i.open_source.mem_nhds (hi x))).comp x
      (hs x)
  · exact (congrArg i (hg g x)).trans (hσ.left.map_smul g _ (hn x))
  · have h1 : 0 < t := by linarith
    exact (congrArg i (hρ' h1)).trans
      (h.apply_neck _ _ (shrink_mem hT h1).1 (shrink_mem hT h1).2)

/-- The map `ρ` takes the complement `L` of the part `φ` to the whole space.  It moves the end of
the neck into the neck of this part. -/
structure TwistedHalf.IsHalfMap (L : TwistedHalf f A c) {R : TwistedHalf f' A' c} {X : TwistedSpace}
    (l : L.toPiece → X.toPiece) (φ : R.toPiece → X.toPiece) (ρ : L.toPiece → X.toPiece) :
    Prop where
  contMDiff : ContMDiff (𝓡 4) (𝓡 4) ∞ ρ
  map_smul (g : Fin 2 → ℤˣ) (x : L.toPiece) : ρ (g • x) = g • ρ x
  apply_eq (x : L.toPiece) : l x ∉ range φ → ρ x = l x
  exists_apply_neck (t : ℝ) (y : N) : 3 / 2 < t → ∃ s ∈ Ico (1 / 4 : ℝ) (1 / 2),
    (2 ≤ t → s = 1 / 4) ∧ ρ (L.neck (t, y)) = φ (R.neck (s, y))
  isPartOn : Piece.IsPartOn ρ {x | L.neckTime x < 13 / 8}
  image_eq : ρ '' {x | L.neckTime x < 13 / 8} = (φ '' {y | R.neckTime y ≤ 3 / 8})ᶜ
  exists_notMem {K : Set X.toPiece} : IsCompact K → ∃ r, ∀ x, r < L.time x → ρ x ∉ K

/-- The complement of a part is mapped to the whole space. -/
theorem TwistedHalf.IsComplement.exists_isHalfMap {l : L.toPiece → X.toPiece}
    {φ : R.toPiece → X.toPiece} (hL : L.IsComplement l φ) :
    ∃ ρ : L.toPiece → X.toPiece, L.IsHalfMap l φ ρ := by
  obtain ⟨X', F, i, k, hU, ⟨hF, hFs, -⟩, hFi, hFk⟩ := hL.exists_isUnion 1 le_rfl
  obtain ⟨ρ, hρ, hρg, hρi, hρk⟩ := hU.exists_halfMap
  obtain ⟨σ, hσ⟩ := hU.exists_isLongNeck
  have h0 : (2 * 1 - 3 / 8 : ℝ) = 13 / 8 := by norm_num
  rw [h0] at hρi hρk
  have h1 : EqOn (F ∘ ρ) (F ∘ i) {x | L.neckTime x < 13 / 8} := fun x hx =>
    congrArg F (hρi x (le_of_lt hx))
  have h2 (s : ℝ) (y) (hs : 0 < s) (hs' : s < 1 / 2) : F (k (R.neck (s, y))) = φ (R.neck (s, y)) :=
    hFk _ ((R.isProductEnd.height (s, y) hs).trans_lt hs')
  refine ⟨F ∘ ρ, ⟨hF.contMDiff.comp hρ, fun g x => (congrArg F (hρg g x)).trans (hF.map_smul g _),
    fun x hx => ?_, fun t y ht => ?_, ?_, ?_, fun {K} hK => ?_⟩⟩
  · exact (congrArg F (hρi x (by rw [hL.neckTime_eq x hx]; norm_num))).trans (hFi x hx)
  · rcases le_total t (13 / 8) with ht' | ht'
    · refine ⟨2 - t, ⟨by linarith, by linarith⟩, fun h => by linarith, ?_⟩
      have h3 := hρi (L.neck (t, y)) ((L.isProductEnd.height (t, y)
        (show (0 : ℝ) < t by linarith)).trans_le ht')
      rw [hU.apply_neck t y (by linarith) (by linarith), mul_one] at h3
      exact (congrArg F h3).trans (h2 _ _ (by linarith) (by linarith))
    · obtain ⟨s, hs, hs1, hs2⟩ := hρk t y ht'
      exact ⟨s, ⟨hs.1, hs.2.trans_lt (by norm_num)⟩, fun h => hs1 (by linarith),
        (congrArg F hs2).trans (h2 _ _ (by linarith [hs.1]) (by linarith [hs.2]))⟩
  · have h3 := IsLongNeck.isPartOn (X := X'.toPiece) hσ (b := 3 / 8) (by norm_num)
    rw [h0] at h3
    exact ((Piece.isPartOn_univ.2 hF).comp h3 fun _ _ => trivial).congr h1
  · have h3 := IsLongNeck.image_left (X := X'.toPiece) hσ (b := 3 / 8) (by norm_num) (by norm_num)
    rw [h0] at h3
    refine h1.image_eq.trans ((image_comp F i _).trans ((congrArg (F '' ·) h3).trans
      ((image_compl_eq ⟨hF.injective, hFs⟩).trans (congrArg _ ((image_image F k _).trans
        (image_congr fun x hx => hFk x (lt_of_le_of_lt hx (by norm_num))))))))
  · have h3 : IsCompact (F ⁻¹' K ∩ {y | σ y ≤ 0}) :=
      (hF.isOpenEmbedding.isInducing.isCompact_preimage' hK fun y _ => hFs y).inter_right
        (isClosed_le hσ.time.contMDiff.continuous continuous_const)
    obtain ⟨r, hr⟩ := ((h3.image_of_continuousOn (i.continuousOn_symm.mono fun y hy =>
      hσ.left.target_eq.superset (show σ y < 1 from lt_of_le_of_lt hy.2 one_pos))).image
        L.contMDiff_time.continuous).bddAbove
    refine ⟨max r 0, fun x hx hxK => ?_⟩
    have h4 : L.neckTime x = -1 := L.neckTime_eq_of_time x ((le_max_right _ _).trans_lt hx)
    have h5 : x ∈ i.source := hσ.left.source_eq.superset (by
      show L.neckTime x < 2 * 1
      rw [h4]
      norm_num)
    refine ((le_max_left r 0).trans_lt hx).not_ge (hr ⟨x, ⟨i x, ⟨?_, ?_⟩, i.left_inv h5⟩, rfl⟩)
    · exact (congrArg (F · ∈ K) (hρi x (by rw [h4]; norm_num))).mp hxK
    · show σ (i x) ≤ 0
      rw [hσ.left.apply_eq x (by rw [h4]; norm_num), h4]
      norm_num

namespace TwistedHalf.IsHalfMap

variable {l : L.toPiece → X.toPiece} {φ : R.toPiece → X.toPiece} {ρ : L.toPiece → X.toPiece}

/-- The start of the part is not reached. -/
theorem apply_ne (h : L.IsHalfMap l φ ρ) (hφ : Piece.IsPart φ) (x : L.toPiece) {y : R.toPiece}
    (hy : R.neckTime y ≤ 0) : ρ x ≠ φ y := fun hxy => by
  rcases lt_or_ge (L.neckTime x) (13 / 8) with h1 | h1
  · exact h.image_eq.subset ⟨x, h1, hxy⟩ ⟨y, hy.trans (by norm_num), rfl⟩
  · obtain ⟨z, hz⟩ := L.isProductEnd.isNeckEnd.exists_eq x (by linarith)
    obtain ⟨s, hs, -, h2⟩ := h.exists_apply_neck (L.neckTime x) z (by linarith)
    rw [hz, hxy] at h2
    have h3 := R.isProductEnd.height (s, z) (show 0 < s by linarith [hs.1])
    rw [← hφ.injective h2] at h3
    linarith [hs.1, show R.neckTime y = s from h3]

end TwistedHalf.IsHalfMap

end FurtherProofs.PropertyP
