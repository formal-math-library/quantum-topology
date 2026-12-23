/-
Halves whose ends are joined in pairs by tubes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.JoinedNecks
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.JoinedTrade
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CutOut
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.EndTubes
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SheetsField
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionPart
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CylinderField

/-!
# Necks which are joined in another way, and tubes

A part of a twisted space is bounded by the middles of necks, and another space is made from it by
joining its ends in pairs.  If the part is a half, then the new space is the union of this half and
of tubes, up to the frames.

## Main definitions

* `FurtherProofs.PropertyP.tubeEnd`: the two ends of a tube.

## Main results

* `FurtherProofs.PropertyP.Piece.IsJoin.exists_isUnion`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function TopologicalSpace
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The two ends of a tube: its time is negative at the end `1`, which is `false`, and positive at
the end `-1`, which is `true`. -/
def tubeEnd : ℤˣ ≃ Bool where
  toFun s := decide (s = -1)
  invFun b := bif b then -1 else 1
  left_inv := by decide
  right_inv := by decide

theorem Piece.mem_half_iff {G : Type} [Group G] {q : G → ℍ[ℝ]} {P : Piece G q} {τ : P → ℝ} {x : P}
    {b : Bool} : x ∈ half τ b ↔ ∃ t > 0, τ x = -((tubeEnd.symm b : ℤ) : ℝ) * t := by
  cases b
  · have h1 (t : ℝ) : -((tubeEnd.symm false : ℤ) : ℝ) * t = -t := by simp [tubeEnd]
    simp only [h1]
    exact ⟨fun h => ⟨-τ x, neg_pos.2 h, (neg_neg _).symm⟩,
      fun ⟨t, ht, h⟩ => h.trans_lt (neg_lt_zero.2 ht)⟩
  · have h1 (t : ℝ) : -((tubeEnd.symm true : ℤ) : ℝ) * t = t := by simp [tubeEnd]
    simp only [h1]
    exact ⟨fun h => ⟨τ x, h, rfl⟩, fun ⟨t, ht, h⟩ => ht.trans_eq h.symm⟩

variable {N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {f : Fin 3 → (y : N) → TangentSpace J y} [IsManifold J ∞ N] [FiniteDimensional ℝ E']
  [J.Boundaryless] [CompactSpace N] [T2Space N] [Nonempty N] [MulAction (Fin 2 → ℤˣ) N]

/-- **The ends of a half are joined in pairs.**  The half `M` is the common part of `X` and `Y`, and
the necks `e` of `X` are joined to the necks `c` of `Y`.  Then `Y` is the union of the half and of
tubes, up to its frame. -/
theorem Piece.IsJoin.exists_isUnion {P : Piece (Fin 2 → ℤˣ) pairTwist} {Φ : ℝ × N → P}
    (hΦ : IsCylinderMap (𝓡 4) J (Fin 2 → ℤˣ) univ Φ) (hΦs : Surjective Φ)
    (hpos : ∀ p, ∃ A : Matrix (Fin 4) (Fin 4) ℝ, 0 < A.det ∧ ∀ i,
      mfderiv (𝓘(ℝ, ℝ).prod J) (𝓡 4) Φ p (cylinderFrame f i p) = ∑ j, A i j • P.frame j (Φ p))
    {τ : P → ℝ} (hτ : ∀ p, τ (Φ p) = p.1) {X Y : TwistedSpace} {I K : Type} [Finite I] [Nonempty I]
    [Finite K] {e : K → P → X.toPiece} {π : I × Bool → K} {c : I → P → Y.toPiece}
    {V : Opens X.toPiece} {hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V}
    {ι : X.toPiece.restrict V hV → Y.toPiece} (h : IsJoin τ e π c ι)
    (hι : ∃ C, IsCompact C ∧ ∀ x : V, ι x ∉ C → IsRotationAt ι x) (hE : Module.finrank ℝ E' = 3)
    (hf : IsLocalFrameOn J E' ∞ f univ) (ht : IsTwist f pairTwist)
    {A : I → N → Matrix (Fin 4) (Fin 4) ℝ} (hA : ∀ a i k, ContMDiff J 𝓘(ℝ) ∞ fun y => A a y i k)
    (hA' : ∀ a y, A a y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hAg : ∀ a (g : Fin 2 → ℤˣ) y, A a (g • y) = A a y) {b : I → N → ℍ[ℝ]}
    (hb : ∀ a, ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ (b a)) (hb' : ∀ a y, b a y * b a y = -1)
    (hbg : ∀ a (g : Fin 2 → ℤˣ) y, b a (g • y) = b a y)
    {B : I × Bool → N → Matrix (Fin 4) (Fin 4) ℝ} (hB : ∀ l, B l = A l.1) {b' : I × Bool → N → ℍ[ℝ]}
    (hbb : ∀ l, b' l = b l.1)
    {M : TwistedHalf (sheetsFrame (fun l : I × Bool => tubeEnd.symm l.2) f)
      (turnAtEnd (fun l => tubeEnd.symm l.2) B) fun y => b' (Sheets.index y) (Sheets.proj y)}
    {p : M.toPiece → X.toPiece} (hM : M.IsCutOut (V : Set X.toPiece)
      (fun l p => e (π l) (Φ (-((tubeEnd.symm l.2 : ℤ) : ℝ) * p.1, p.2))) p) :
    ∃ (R : TwistedHalf (fun i y => -sheetsFrame (fun l : I × Bool => tubeEnd.symm l.2) f i y)
        (fun y => -turnAtEnd (fun l => tubeEnd.symm l.2) B y)
        fun y => b' (Sheets.index y) (Sheets.proj y))
      (σ : R.toPiece → ℝ) (j : OpenPartialHomeomorph (ℝ × Sheets I N) R.toPiece)
      (Y' : TwistedSpace) (F : Y'.toPiece → Y.toPiece) (i : OpenPartialHomeomorph M.toPiece Y')
      (k : OpenPartialHomeomorph R.toPiece Y'),
      R.IsTube (sheetsFrame (fun _ => 1) f) (fun y => A (Sheets.index y) (Sheets.proj y))
        (fun y => b (Sheets.index y) (Sheets.proj y))
        (fun s => Sheets.map (fun a => (a, tubeEnd s)) id) σ j ∧ M.IsUnion R Y' i k 1 ∧
      (Piece.IsPart F ∧ Surjective F ∧ ∃ K, IsCompact K ∧ ∀ x ∉ K, Piece.IsRotationAt F x) ∧
      (∀ t y, |t| < 5 / 2 → F (k (j (t, y))) = c (Sheets.index y) (Φ (t, Sheets.proj y))) ∧
      ∀ x (hx : M.neckTime x < 7 / 4), F (i x) = ι ⟨p x, hM.mem x hx⟩ := by
  classical
  obtain ⟨R, σ, j, hR⟩ := TwistedHalf.exists_isTube_ends hE hf ht hA hA' hAg hb hb' hbg
    ((Equiv.refl I).prodCongr tubeEnd) (ε := fun l => tubeEnd.symm l.2)
    (fun k => tubeEnd.symm_apply_apply k.2) (B := B) (fun k => hB _) (c := b') fun k => hbb _
  obtain ⟨Y', i, k, hY⟩ := M.exists_isUnion R le_rfl
  have : Nonempty Y.toPiece := ⟨c (Classical.arbitrary I) (Φ (0, Classical.arbitrary N))⟩
  let ι' (x : X.toPiece) : Y.toPiece := if hx : x ∈ V then ι ⟨x, hx⟩ else Classical.arbitrary _
  have hιι (x : X.toPiece) (hx : x ∈ V) : ι' x = ι ⟨x, hx⟩ := dif_pos hx
  have hι' : Piece.IsPartOn ι' V := (Piece.isPartOn_iff_isPart_restrict (hU := hV)).2
    ((show (fun x : V => ι' x) = ι from funext fun x => hιι x.1 x.2) ▸ h.isPart)
  let ψ (z : R.toPiece) : Y.toPiece :=
    c (Sheets.index (j.symm z).2) (Φ ((j.symm z).1, Sheets.proj (j.symm z).2))
  have hψ : Piece.IsPart ψ := isPart_sheets hE hf ht hA hA' hAg hR.isProductPart
    (Φ := fun a p => c a (Φ p)) (fun a a' p p' h1 => by
      by_contra h2
      exact disjoint_left.1 (h.disjoint_new h2) ⟨_, rfl⟩ ⟨_, h1.symm⟩)
    fun a _ _ _ hk => (h.isPart_new a).comp (hΦ.isPart_comp_symm hk hpos)
  have hψj (t y) : ψ (j (t, y)) = c (Sheets.index y) (Φ (t, Sheets.proj y)) :=
    congrArg (fun p : ℝ × Sheets I N => c (Sheets.index p.2) (Φ (p.1, Sheets.proj p.2)))
      (hR.symm_coord (t, y))
  have hRn (t : ℝ) (l : I × Bool) (y) (ht : 0 < t) : R.neck (t, Sheets.mk l y) =
      j (-((tubeEnd.symm l.2 : ℤ) : ℝ) * (t + 2), Sheets.mk l.1 y) := by
    rw [← hR.neck_eq (tubeEnd.symm l.2) t (Sheets.mk l.1 y) ht]
    show _ = R.neck (t, Sheets.mk (l.1, tubeEnd (tubeEnd.symm l.2)) y)
    rw [tubeEnd.apply_symm_apply]
  obtain ⟨F, hF, hFi, hFk⟩ := hY.exists_isPart_glue (a := 1 / 4) (b := 1 / 2) (p := ι' ∘ p) (ψ := ψ)
    (by norm_num) (by norm_num) (by norm_num) (by
      rw [show (2 * 1 - 1 / 4 : ℝ) = 7 / 4 by norm_num]
      exact hι'.comp hM.isPartOn hM.mem) ((Piece.isPartOn_univ.2 hψ).mono
        (isOpen_lt R.isNeckTimeFunction.contMDiff.continuous continuous_const)
        (fun g x hx => (R.isNeckTimeFunction.smul g x).trans_lt hx) (subset_univ _))
    fun x z hx hz => by
      replace hx : M.neckTime x < 7 / 4 := hx.trans_eq (by norm_num)
      obtain ⟨t, y, rfl⟩ := hR.coord_surjective z
      have ht5 : |t| < 5 / 2 := ((lineEndTime_lt_iff (by norm_num)).1
        ((hR.neckTime_coord t y).symm.trans_lt hz)).trans_eq (by norm_num)
      rw [comp_apply, hιι _ (hM.mem x hx), hψj]
      constructor
      · intro h1
        obtain ⟨t', ⟨ht1, ht2⟩, w, rfl, h3⟩ := hY.exists_neck_eq (by linarith) (by linarith) h1
        rw [← h3, R.isProductEnd.height (_, _) (show (0 : ℝ) < 2 * 1 - t' by linarith)] at hz
        have h4 := (hRn (2 * 1 - t') (Sheets.index w) (Sheets.proj w) (by linarith)).symm.trans h3
        obtain ⟨h5, h6⟩ := Prod.ext_iff.1 (j.injOn (hR.isProductPart.mem_source (mem_univ _))
          (hR.isProductPart.mem_source (mem_univ _)) h4)
        have h7 := hM.apply_neck t' (Sheets.index w) (Sheets.proj w) (by linarith)
          ((M.isProductEnd.height (t', w) ht1).symm.trans_lt hx)
        have h8 : t = -((tubeEnd.symm (Sheets.index w).2 : ℤ) : ℝ) * (4 - t') :=
          h5.symm.trans (by ring)
        refine (h.apply_eq_iff _ _ _).2 ⟨(Sheets.index w).2, Piece.mem_half_iff.2
          ⟨4 - t', by linarith, (hτ _).trans h8⟩, Eq.trans ?_ h7.symm⟩
        rw [h8, ← show _ = Sheets.index y from congrArg Sheets.index h6,
          ← show _ = Sheets.proj y from congrArg Sheets.proj h6]
        rfl
      · intro h1
        obtain ⟨b, hb, h2⟩ := (h.apply_eq_iff _ _ _).1 h1
        obtain ⟨t₀, ht₀, h3⟩ := Piece.mem_half_iff.1 hb
        rw [hτ] at h3
        have h4 : |t| = t₀ := by
          rw [show t = _ from h3]
          cases b <;> simp [tubeEnd, abs_of_pos ht₀]
        have h5 := hM.eq_neck x t₀ (Sheets.index y, b) (Sheets.proj y) hx ht₀ (h4 ▸ ht5)
          (h2.symm.trans (congrArg (fun t => e _ (Φ (t, Sheets.proj y))) h3))
        have h6 : 4 - t₀ < 7 / 4 := (M.isProductEnd.height (4 - t₀, Sheets.mk (Sheets.index y, b)
          (Sheets.proj y)) (show (0 : ℝ) < 4 - t₀ by linarith)).symm.trans_lt (h5 ▸ hx)
        rw [h5, hY.apply_neck _ _ (by linarith) (by linarith), hRn _ _ _ (by linarith)]
        refine congrArg (fun t => k (j (t, y))) (Eq.trans ?_ h3.symm)
        ring
  have hFj (t y) (ht : |t| < 5 / 2) :
      F (k (j (t, y))) = c (Sheets.index y) (Φ (t, Sheets.proj y)) :=
    (hFk _ ((hR.neckTime_coord t y).trans_lt ((lineEndTime_lt_iff (by norm_num)).2
      (ht.trans_eq (by norm_num))))).trans (hψj t y)
  have hFx (x) (hx : M.neckTime x < 7 / 4) : F (i x) = ι ⟨p x, hM.mem x hx⟩ :=
    (hFi x (hx.trans_eq (by norm_num))).trans (hιι _ _)
  have hFs : Surjective F := fun y => by
    by_cases hy : y ∈ range ι
    · obtain ⟨x, rfl⟩ := hy
      rcases hM.exists_eq x.1 x.2 with ⟨z, hz, hzx⟩ | ⟨l, t, y, ht, ht', hx⟩
      · exact ⟨i z, (hFx z hz).trans (congrArg ι (Subtype.ext hzx))⟩
      · refine ⟨k (j (-((tubeEnd.symm l.2 : ℤ) : ℝ) * t, Sheets.mk l.1 y)), (hFj _ _ ?_).trans
          ((h.apply_eq_iff _ _ _).2 ⟨l.2, Piece.mem_half_iff.2 ⟨t, ht, hτ _⟩, hx⟩).symm⟩
        rcases l with ⟨l, _ | _⟩ <;> simpa [tubeEnd, abs_of_pos ht] using ht'
    · obtain ⟨a, x, hx, rfl⟩ : ∃ a x, τ x = 0 ∧ c a x = y := by
        by_contra! h1
        exact hy ((h.mem_range_iff y).2 h1)
      obtain ⟨⟨t, y⟩, rfl⟩ := hΦs x
      obtain rfl : t = 0 := (hτ _).symm.trans hx
      exact ⟨k (j (0, Sheets.mk a y)), hFj 0 (Sheets.mk a y) (by norm_num)⟩
  refine ⟨R, σ, j, Y', F, i, k, hR, hY, ⟨hF, hFs, ?_⟩, hFj, hFx⟩
  obtain ⟨σ', hσ⟩ := hY.exists_isLongNeck
  have hcov (z : Y') : (∃ x, M.neckTime x < 7 / 4 ∧ i x = z) ∨
      ∃ t y, |t| < 5 / 2 ∧ k (j (t, y)) = z := by
    by_cases hz : z ∈ k '' {x | R.neckTime x ≤ 1 / 4}
    · obtain ⟨w, hw, rfl⟩ := hz
      obtain ⟨t, y, rfl⟩ := hR.coord_surjective w
      exact .inr ⟨t, y, ((lineEndTime_le_iff (by norm_num)).1
        ((hR.neckTime_coord t y).symm.trans_le hw)).trans_lt (by norm_num), rfl⟩
    · obtain ⟨x, hx, hxz⟩ := (IsLongNeck.image_left (L := M.toPiece) (R := R.toPiece)
        (X := Y'.toPiece) hσ (b := 1 / 4) (by norm_num) (by norm_num)).superset hz
      exact .inl ⟨x, lt_of_lt_of_eq hx (by norm_num), hxz⟩
  obtain ⟨C, hC, hCι⟩ := hι
  obtain ⟨C₁, hC₁, hCp⟩ := hM.exists_isCompact
  have hΦc : Continuous Φ := (contMDiffOn_univ.1 (by simpa using hΦ.contMDiffOn)).continuous
  have hτc : Continuous τ := (IsOpenMap.isQuotientMap (IsLocalDiffeomorph.isOpenMap fun p =>
    hΦ.isLocalDiffeomorphAt isOpen_univ p (mem_univ p.1)) hΦc hΦs).continuous_iff.2
      (continuous_fst.congr fun p => (hτ p).symm)
  have hτC (r : ℝ) : IsCompact {x | |τ x| ≤ r} := by
    convert (isCompact_Icc (a := -r) (b := r)).prod (isCompact_univ (X := N)) |>.image hΦc using 1
    ext x
    constructor
    · intro hx
      obtain ⟨p, rfl⟩ := hΦs x
      exact ⟨p, ⟨abs_le.1 ((congrArg abs (hτ p)).symm.trans_le hx), trivial⟩, rfl⟩
    · rintro ⟨p, ⟨hp, -⟩, rfl⟩
      exact (congrArg abs (hτ p)).trans_le (abs_le.2 hp)
  obtain ⟨C₂, hC₂, h12⟩ := h.exists_isCompact_image hτc (hτC 1) hC₁
  have h13 : IsCompact (C ∪ C₂ ∪ ⋃ a, c a '' {x | |τ x| ≤ 5 / 2}) := (hC.union hC₂).union
    (isCompact_iUnion fun a => (hτC _).image (h.isPart_new a).contMDiff.continuous)
  refine ⟨F ⁻¹' (C ∪ C₂ ∪ ⋃ a, c a '' {x | |τ x| ≤ 5 / 2}),
    (hF.isOpenEmbedding.isInducing.isCompact_preimage_iff (by simp [hFs.range_eq])).2 h13,
    fun z hz => ?_⟩
  rcases hcov z with ⟨x, hx, rfl⟩ | ⟨t, y, ht, rfl⟩
  · have h14 := hM.isPartOn.contMDiffAt hx
    have h15 := hι'.contMDiffAt (hM.mem x hx)
    have h16 : F ∘ i =ᶠ[𝓝 x] ι' ∘ p := by
      filter_upwards [hM.isPartOn.isOpen.mem_nhds hx] with w hw
      exact hFi w (lt_of_lt_of_eq hw (by norm_num))
    have h17 : x ∈ i.source := hσ.left.source_eq.superset (hx.trans (by norm_num))
    refine (Piece.isRotationAt_comp_iff (X := M.toPiece) (Y := Y'.toPiece) (f := i)
      (hF.contMDiff.mdifferentiable (by simp) _) (hσ.left.identification.mdifferentiableAt h17)
      (hσ.left.identification.mfderiv_eq x h17)).1 ?_
    have h18 (h : ι ⟨p x, hM.mem x hx⟩ ∈ C ∪ C₂) : False :=
      hz (.inl ((hFx x hx).symm ▸ h :))
    have h19 : IsRotationAt (X := X.toPiece.restrict V hV) (fun x : V => ι' x)
        ⟨p x, hM.mem x hx⟩ := by
      rw [show (fun x : V => ι' x) = ι from funext fun x => hιι x.1 x.2]
      exact hCι ⟨p x, hM.mem x hx⟩ fun h => h18 (.inl h)
    obtain ⟨A, hA, hA'⟩ := h19
    obtain ⟨B, hB, hB'⟩ := Piece.IsRotationAt.comp_of_mdifferentiableAt (g := ι')
      (h15.mdifferentiableAt (by simp)) (h14.mdifferentiableAt (by simp)) ⟨A, hA, fun i =>
        (congrArg (fun B => B (X.toPiece.frame i (p x))) (Piece.mfderiv_restrict
          (x := ⟨p x, hM.mem x hx⟩) (h15.mdifferentiableAt (by simp)))).symm.trans (hA' i)⟩
      (hCp x hx fun h => h18 (.inr (h12 ⟨p x, hM.mem x hx⟩ h)))
    exact ⟨B, hB, fun i => by
      rw [h16.mfderiv_eq, h16.self_of_nhds]
      exact hB' i⟩
  · refine (hz (.inr (mem_iUnion_of_mem (Sheets.index y) ⟨_, ?_, (hFj t y ht).symm⟩))).elim
    exact (congrArg abs (hτ (t, Sheets.proj y))).trans_le ht.le

end FurtherProofs.PropertyP
