/-
The layers of a stage and those of its filling.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.ChildClass
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.CopyTurns
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FillingRank
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.LayerGerms
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.NeckGerms
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.ShiftedCap
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.VerticalCopies

/-!
# The layers in a filling

Copies of `R₊` cut a piece with one filled suture into layers.  In a filling with onto germs the
copies are capped, and the layers between them carry the fundamental group of the filling.  So they
have onto germs too and no more classes than the filling, and they fill the layers of the piece.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_filledLayers`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured Canon.Sutured.Piece
open FarFloer.FibredDetection
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

section Signs

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {ι : N → M} {γ : ℝ → M} {P : Piece N} {Q : Piece M}

/-- Both parts of the edge of a filling of a piece with sutures have points off the sutures. -/
theorem exists_sign_of_isFilling_of_sutures (hQ : IsFilling ι γ P Q) (hs : P.sutures.Nonempty) :
    (∃ y ∈ Q.edge, Q.sign y < 0) ∧ ∃ y ∈ Q.edge, 0 < Q.sign y := by
  rcases P.filled.eq_empty_or_nonempty with hf | hf
  swap
  · exact exists_sign_of_isFilling hQ hf
  obtain ⟨_, _, _, _, _, _, -, -, -, -, hedge, -⟩ := hQ.exists_handles
  obtain ⟨x, hx⟩ := hs
  obtain ⟨e, he, -⟩ := P.exists_band
  have key : ∀ t : Icc (-1 : ℝ) 1, (t : ℝ) ≠ 0 → ∃ y ∈ Q.edge, Q.sign y ≠ 0 ∧
      (0 < Q.sign y ↔ 0 < (t : ℝ)) := fun t ht => by
    have h1 : (e (⟨x, hx⟩, t) : N) ∈ P.edge := (e (⟨x, hx⟩, t)).2.1
    have h2 := (hedge _ h1 (by simp [hf])).1
    obtain ⟨h3, h4⟩ := hQ.sign _ h1 h2
    rw [he] at h3 h4
    exact ⟨_, h2, fun h => ht (h4.2 h), h3.symm⟩
  obtain ⟨y, hy, hy0, hys⟩ := key ⟨-1, by norm_num⟩ (by norm_num)
  obtain ⟨z, hz, hz0, hzs⟩ := key ⟨1, by norm_num⟩ (by norm_num)
  exact ⟨⟨y, hy, lt_of_le_of_ne (not_lt.1 fun h => absurd (hys.1 h) (by norm_num)) hy0⟩,
    z, hz, hzs.2 (by norm_num)⟩

end Signs

variable {N M : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {ι : N → M} {γ : ℝ → M} {P P₁ P' : Piece N} {Q Q₁ Q₂ : Piece M} {φ ψ ψ₁ : N → ℂ} {χ : M → ℂ}

/-- If the fillings of the children of a sheet are taut, the children of its cap are taut with both
parts of the edge. -/
private theorem isTaut_child_of_cap {ε : ℝ} (hcap : IsStraightCap ι γ P₁ ψ₁ Q₁ χ)
    (hf : IsConnected P₁.filled) (hmv : P.IsMovedSheet ψ P₁ ψ₁) (hmv' : P₁.IsMovedSheet ψ₁ P ψ)
    (hε : P.IsAdmissibleWidth ψ ε) (hm : P.MeetsEdge ψ) (hI : Q₁.HasClassOutside)
    (hclaim : ∀ P', P.IsChildOfWidth ψ ε P' → Claim γ P')
    (hne : ∀ P', P.IsChildOfWidth ψ ε P' → P'.sutures.Nonempty) {Q' : Piece M}
    (hQ' : Q₁.IsChild χ Q') :
    Q'.IsTaut ∧ (∃ y ∈ Q'.edge, Q'.sign y < 0) ∧ ∃ y ∈ Q'.edge, 0 < Q'.sign y := by
  obtain ⟨ε₁, hε₁, hch⟩ := exists_isFilling_children_of_isMovedSheet hcap hf hmv hmv' hε
  obtain ⟨ε', h⟩ := hQ'
  obtain ⟨d, R, hR, hd⟩ := h.exists_width hcap.isSheet h.1 ⟨h.1.1, le_rfl⟩
    ⟨lt_min hε₁.1 h.1.1, min_le_right ε₁ ε'⟩
  obtain ⟨P', ι', hP', hfR⟩ := (hch _ ⟨lt_min hε₁.1 h.1.1, min_le_left ε₁ ε'⟩).1 R hR
  have ht := (hd.symm.isTaut (hclaim P' hP' ι' R hfR
    (hcap.isCappedSheet.hasClassOutside_child (hmv.meetsEdge hm) hI ⟨_, hR⟩))).comap d.symm
  rw [Piece.comap_comap_symm] at ht
  obtain ⟨⟨y, hy, hys⟩, z, hz, hzs⟩ := exists_sign_of_isFilling_of_sutures hfR (hne P' hP')
  have hy' := hd.edge_eq.le hy
  have hz' := hd.edge_eq.le hz
  exact ⟨ht, ⟨d y, hy', (hd.sign_neg_iff hy').1 hys⟩, d z, hz', (hd.sign_pos_iff hz').1 hzs⟩

omit [ConnectedSpace M] in
/-- **The layers of a cap.**  If the boundary of the cap is made of copies of `R₊`, its children
carry the fundamental group of the filling, have onto germs and no more classes. -/
private theorem child_of_shiftedCap {δ : ℝ} {o : M → ℝ} {n : ℕ} {e : M × ℝ → M}
    (hM : IsOrientableManifold 3 M) (hQ : Q₁.IsTaut) (hG : IsGermOnto Q₁.height Q₁.sign)
    (hχ : Q₁.IsSheet χ) (hs : Q₁.HasSameSets Q₂) (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (he : Q₂.IsBandChart δ e) (ho : Q₂.IsSideChoice δ o)
    (hsh : Q₂.IsShifted (fun _ => -1) δ o n χ) (htr : ¬ Q₁.HasTrivialCircle (Q₁.rim χ))
    (hc : ∀ Q', Q₁.IsChild χ Q' →
      Q'.IsTaut ∧ (∃ y ∈ Q'.edge, Q'.sign y < 0) ∧ ∃ y ∈ Q'.edge, 0 < Q'.sign y) {Q' : Piece M}
    (hQ' : Q₁.IsChild χ Q') :
    IsGroupoidEquiv {x | 0 < Q'.height x} {x | 0 < Q₁.height x} ∧ IsGermOnto Q'.height Q'.sign ∧
      Q'.classRank ∅ ≤ Q₁.classRank ∅ ∧ Q'.classRank Q'.sutures ≤ Q₁.classRank Q₁.sutures := by
  obtain ⟨a, b, u, ha, hb, hu, hχu, hue⟩ := hsh
  rw [hs.side_eq] at hu hχu
  rw [hs.edge_eq] at hue
  have hχu' : ∀ x ∈ Q₁.side, χ x = -(Circle.exp (2 * π * u x) : ℂ) := fun x hx => by
    rw [hχu x hx, neg_one_mul]
  obtain ⟨t, htc, htu, hr₀, hr₁, hd, hup⟩ := exists_turns_of_copies hs hδ.1 he ho ha hb hu hue
  have ht : ∀ x, 0 ≤ Q₁.height x → Circle.exp (2 * π * t x) = χ x := fun x hx => by
    rw [hχu' x hx, htu x hx, mul_add, Circle.exp_add, show 2 * π * (1 / 2) = π by ring,
      Circle.coe_mul, Circle.coe_exp π, Complex.exp_pi_mul_I, mul_neg_one]
  -- the parts of the edge
  obtain ⟨hm, hp⟩ := isGroupoidOnto_parts_of_isGermOnto Q₁ hG
  have hK : IsGroupoidOnto (outerPart Q₂ δ false) Q₁.side := by
    have h := (isGroupoidEquiv_outerPart he hδ.1.le le_rfl false).toIsGroupoidOnto
    have h0 : outerPart Q₂ 0 false = Q₁.rMinus := by
      rw [← hs.rMinus_eq]
      ext x
      simp [outerPart, rMinus, edge, sideSign]
    exact h.trans (h0 ▸ hm)
  have hK' : IsGroupoidOnto (outerPart Q₂ δ true) Q₁.side := by
    have h := (isGroupoidEquiv_outerPart he hδ.1.le le_rfl true).toIsGroupoidOnto
    have h0 : outerPart Q₂ 0 true = Q₁.rPlus := by
      rw [← hs.rPlus_eq]
      ext x
      simp [outerPart, rPlus, edge, sideSign]
    exact h.trans (h0 ▸ hp)
  obtain ⟨⟨a₀, ha₀, hlay⟩, hbd⟩ :=
    exists_isGroupoidOnto_layers hχ htc ht hK hK' hr₀ hr₁ (fun y hy hys => by
      obtain ⟨w, hw, h⟩ := hd y hy hys
      exact ⟨w, hw, h.mono fun z hz => ⟨hz.1.ge, hz.2.2⟩⟩) (fun y hy hys => by
      obtain ⟨w, hw, h⟩ := hup y hy hys
      exact ⟨w, hw, h.mono fun z hz => ⟨hz.1.ge, hz.2.2⟩⟩) fun Q' h => (hc Q' h).2
  have hlow : ∀ x ∈ Q₁.side, ∀ k : ℤ, t x < k + 1 → (0 : ℝ) ≤ k := fun x hx k hk => by
    by_contra! h
    have h1 : ((k + 1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast Int.add_one_le_iff.2 (by exact_mod_cast h)
    have h2 := (hbd x hx (k + 1)).1 (by linarith)
    push_cast at h2
    linarith
  have hhigh : ∀ x ∈ Q₁.side, ∀ k : ℤ, (k : ℝ) ≤ t x → (k : ℝ) ≤ n := fun x hx k hk => by
    by_contra! h
    have h0 : (n : ℤ) < k := by exact_mod_cast h
    have h1 : (n + 1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_iff.2 h0
    linarith [(hbd x hx k).2 (by linarith)]
  have hlayer : ∀ x ∈ Q₁.side, ∀ k : ℤ, t x ∈ Ioo (k : ℝ) (k + 1) → IsGroupoidOnto
      {y | 0 < Q₁.height y ∧ t y ∈ Ioo (k : ℝ) (k + 1)} {y | 0 < Q₁.height y} :=
    fun x hx k hk => by
      have h := hlay 0 ⟨le_rfl, ha₀⟩ k (k + 1) (by linarith [hhigh x hx k hk.1.le])
        (by push_cast; linarith [hlow x hx k hk.2]) (by push_cast; linarith)
      simpa using h
  have hretreat : Chartwise.DiscsRetreat {x | 0 < Q₁.height x} (cutInterior Q₁ χ) :=
    discsRetreat_cutInterior hM hχ (fun g hg hgm hgi hgr =>
      not_mapsTo_rim_sdiff_sutures hM hQ (hp.isPathConnected (isPathConnected_side Q₁)).nonempty
        (hm.isPathConnected (isPathConnected_side Q₁)).nonempty htr hg hgm hgi fun z hz =>
          ⟨(hgr (mem_image_of_mem g hz)).1, fun h => (hgr (mem_image_of_mem g hz)).2 h.2⟩)
      (fun Q' h => (hc Q' h).1) fun Q' h => (hc Q' h).2
  have hequiv := isGroupoidEquiv_child_of_layers hχ htc ht hretreat
    (fun x hx => hlayer x hx.1.le) hQ'
  obtain ⟨ε, hw⟩ := hQ'
  have hsub : Q'.side ⊆ Q₁.side := fun x hx =>
    (show 0 < Q₁.height x from (hw.side_subset hx).1).le
  refine ⟨hequiv, ?_, classRank_le_of_isGroupoidEquiv hsub hequiv (empty_subset _) fun _ _ h => h,
    classRank_le_of_isGroupoidEquiv hsub hequiv (fun x hx => hx.1.ge) fun G hG hl =>
      hasLiftOn_sutures_of_layer hχ hs he hδ ho ha hb hu hχu' hue (fun k => ?_) (fun x hx => ?_)
        hw hG hl⟩
  · refine isGermOnto_of_isChild_of_layers (r := 1 / 2) (s := n + 1 / 2) hχ htc ht hK hK'
      (fun w hw => ?_) (fun w hw => ?_) hd hup (fun k h => ?_) (fun k h => ?_)
      (fun Q' h => (hc Q' h).2) hretreat ⟨ε, hw⟩
    · have hw1 : w ∈ Q₁.edge := hs.edge_eq.le hw.1
      have h1 : δ ≤ -Q₂.sign w := by simpa [sideSign] using hw.2
      exact ⟨hw1, (hs.sign_neg_iff hw1).1 (by linarith [hδ.1]), hr₀ w hw⟩
    · have hw1 : w ∈ Q₁.edge := hs.edge_eq.le hw.1
      have h1 : δ ≤ Q₂.sign w := by simpa [sideSign] using hw.2
      exact ⟨hw1, (hs.sign_pos_iff hw1).1 (by linarith [hδ.1]), hr₁ w hw⟩
    · have h1 : (2 * k : ℝ) = 1 := by linarith
      have h2 : 2 * k = 1 := by exact_mod_cast h1
      omega
    · have h1 : (2 * k : ℝ) = 2 * n + 1 := by linarith
      have h2 : 2 * k = 2 * n + 1 := by exact_mod_cast h1
      omega
  · have heq : {x | 0 < Q₁.height x ∧ u x ∈ Ioo (k - 1 / 2 : ℝ) (k + 1 / 2)} =
        {x | 0 < Q₁.height x ∧ t x ∈ Ioo (k : ℝ) (k + 1)} := Set.ext fun x =>
      and_congr_right fun hx => by
        rw [htu x hx.le]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [heq]
    rcases {x | 0 < Q₁.height x ∧ t x ∈ Ioo (k : ℝ) (k + 1)}.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact h ▸ isPreconnected_empty
    · exact ((hlayer x hx.1.le k hx.2).isPathConnected
        (isPathConnected_openSide Q₁)).isConnected.isPreconnected
  · have h1 := (hbd x hx 0).1 (by norm_num)
    have h2 := (hbd x hx (n + 1)).2 (by push_cast; linarith)
    push_cast at h1 h2
    rw [htu x hx] at h1 h2
    constructor <;> linarith

/-- **The layers of a filling.**  Narrow copies of `R₊` cut a piece with one filled suture into
layers that have fillings with onto germs and no more classes than the given one.  A class of the
piece that vanishes on the filled suture and on a layer vanishes. -/
theorem exists_filledLayers (oN : Canon.ManifoldOrientation (𝓡 3) N)
    (oM : Canon.ManifoldOrientation (𝓡 3) M) (hf : IsConnected P.filled)
    (hoff : HasClassOffFilled P) (hQ : IsFilling ι γ P Q) (hI : Q.HasClassOutside)
    (hG : IsGermOnto Q.height Q.sign) (hclaim : Claim γ P) :
    ∃ r₀ ∈ Ioc (0 : ℝ) 1, ∀ δ ∈ Ioc 0 r₀, ∀ φ ψ ε, IsLayering P δ φ ψ ε →
      (∀ P', P.IsChild ψ P' → Claim γ P') → ∀ P', P.IsChildOfWidth ψ ε P' →
        ∃ (ι' : N → M) (Q' : Piece M), IsFilling ι' γ P' Q' ∧ Q'.HasClassOutside ∧
          IsGermOnto Q'.height Q'.sign ∧ Q'.classRank ∅ ≤ Q.classRank ∅ ∧
          Q'.classRank Q'.sutures ≤ Q.classRank Q.sutures ∧
          ∀ g : N → Circle, ContinuousOn g P.side → HasLiftOn g P.filled → HasLiftOn g P'.side →
            HasLiftOn g P.side := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  have hM := isOrientableManifold_of_manifoldOrientation oM
  obtain ⟨r₀, hr₀, hcap⟩ := exists_shiftedCap oN oM hQ hf hG hoff
  refine ⟨r₀, hr₀, fun δ hδ φ ψ ε hL hch P' hP' => ?_⟩
  obtain ⟨P₁, ψ₁, Q₁, Q₂, χ, δ', o, n, e, hmv, hmv', hcap, hs₁, hs₂, -, hδ', he, ho, hsh,
    htr⟩ := hcap δ hδ φ ψ ε hL
  have hf₁ : IsConnected P₁.filled := hmv.hasSameSets.filled_eq ▸ hf
  have hI₁ : Q₁.HasClassOutside := by
    have : {x | Q₁.height x ≤ 0} = {x | Q.height x ≤ 0} := Set.ext fun x => by
      simp only [mem_ofPred_eq, ← not_lt, hs₁.height_pos_iff]
    intro y hy
    rw [this]
    exact hI y (this.le hy)
  have hc := fun Q' (h : Q₁.IsChild χ Q') => isTaut_child_of_cap hcap hf₁ hmv hmv'
    hL.isAdmissibleWidth hL.meetsEdge hI₁ (fun P' h => hch P' ⟨ε, h⟩)
    (fun P' h => hL.nonempty_sutures_child P' ⟨ε, h⟩) h
  have key := fun Q' (h : Q₁.IsChild χ Q') => child_of_shiftedCap hM
    (hs₁.isTaut (hclaim ι Q hQ hI)) (isGermOnto_of_hasSameSets hs₁ hG) hcap.isSheet hs₂ hδ' he ho
    hsh htr hc h
  obtain ⟨ε₁, hε₁, hfill⟩ :=
    exists_isFilling_children_of_isMovedSheet hcap hf₁ hmv hmv' hL.isAdmissibleWidth
  obtain ⟨Q', ι', hQ', hfQ⟩ := (hfill ε₁ ⟨hε₁.1, le_rfl⟩).2 P' hP'
  have hrank : ∀ S, Q₁.classRank S = Q.classRank S := fun S => by
    simp only [Piece.classRank, hs₁.side_eq]
  obtain ⟨-, hG', h1, h2⟩ := key Q' ⟨ε₁, hQ'⟩
  rw [hrank] at h1 h2
  exact ⟨ι', Q', hfQ, hcap.isCappedSheet.hasClassOutside_child (hmv.meetsEdge hL.meetsEdge) hI₁
    ⟨ε₁, hQ'⟩, hG', h1, hs₁.sutures_eq ▸ h2, fun g hg hgf hg' => hasLiftOn_side_of_child hL.isSheet
      hmv hcap hf (fun Q' h => (key Q' h).1.toIsGroupoidOnto) hP' hg hgf hg'⟩

end FurtherTheorems.ZeroSurgery

end
