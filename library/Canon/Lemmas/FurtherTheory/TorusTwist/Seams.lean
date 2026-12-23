/-
Seams of a piece beside a lift of a curve, from one translation keeping the piece.
-/
import Canon.Lemmas.Teichmuller.Penner.WPAuxiliaryLoops

/-!
# The seam of a piece with a puncture

A piece beside the axis of a deck element `a` is kept only by the group of `a` and of a second
element `σ a⁻¹ σ⁻¹`, which turns another boundary lift, and their product fixes a cusp in the
piece.  On whichever side of the axis the fixed points of the second element are, the foot of
this element is the foot of a seam.

## Main statements

* `FurtherTheory.TorusTwist.isSeamFoot_of_stabiliser`: the seam.
-/

open UpperHalfPlane Topology Filter Set Matrix FareySet FareySet.IdealTriangulation Teichmuller
  Teichmuller.Penner
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.TorusTwist

variable {G C : Type*} [Group G] [MulAction G C] {u : C → ℝ × ℝ}

/-- The matrix `M` moves the horocycle vectors as `a` moves the cusps, up to sign. -/
def IsMatrixOf (u : C → ℝ × ℝ) (a : G) (M : SL(2, ℝ)) : Prop :=
  ∀ d, mobVec M (u d) = u (a • d) ∨ mobVec M (u d) = -u (a • d)

variable {a b : G} {M N : SL(2, ℝ)}

/-- The other sign moves them in the same way. -/
theorem IsMatrixOf.neg (h : IsMatrixOf u a M) : IsMatrixOf u a (-M) := fun d => by
  have e : mobVec (-M) (u d) = -mobVec M (u d) := by simp [mobVec, add_comm]
  rcases h d with h' | h' <;> simp [e, h']

/-- Products. -/
theorem IsMatrixOf.mul (hM : IsMatrixOf u a M) (hN : IsMatrixOf u b N) :
    IsMatrixOf u (a * b) (M * N) := fun d => by
  rw [mobVec_mul, mul_smul]
  rcases hN d with h | h <;> rcases hM (b • d) with h' | h' <;> simp [h, h', mobVec_neg]

/-- Inverses. -/
theorem IsMatrixOf.inv (hM : IsMatrixOf u a M) : IsMatrixOf u a⁻¹ M⁻¹ := fun d => by
  have e : mobVec M⁻¹ (mobVec M (u (a⁻¹ • d))) = u (a⁻¹ • d) := by
    rw [← mobVec_mul, inv_mul_cancel, mobVec_one]
  rcases hM (a⁻¹ • d) with h | h <;> rw [h, smul_inv_smul] at e
  · exact Or.inl e
  · rw [mobVec_neg] at e
    exact Or.inr (neg_eq_iff_eq_neg.1 e)

variable {S E Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] [TopologicalSpace E]
  [CircularOrder C] [MulAction G E] [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}
  {ι : Type*} {T : FareySet.IdealTriangulation G p cusp ι} {j : S → Sbar} {Φ : E ≃ₜ ℍ}
  {x : DecoratedSpace j} {Δ : Subgroup SL(2, ℝ)} {c : Unit → C(Circle, S)} {gg nn : ℕ}

/-- The powers of a matrix move a model as the powers of the element move the cover. -/
theorem IsMatrixOf.map_zpow (hx : IsVectorModel T j u Φ x) {a : G} {M : SL(2, ℝ)}
    (h : IsMatrixOf u a M) (n : ℤ) (e : E) : Φ (a ^ n • e) = M ^ n • Φ e := by
  induction n using Int.induction_on generalizing e with
  | zero => simp
  | succ n ih =>
    rw [_root_.zpow_add_one, _root_.zpow_add_one, mul_smul, mul_smul, ih, hx.map_smul a M h]
  | pred n ih =>
    rw [_root_.zpow_sub_one, _root_.zpow_sub_one, mul_smul, mul_smul, ih,
      hx.map_smul a⁻¹ M⁻¹ h.inv]

/-- A matrix fixing a vector up to sign is a translation in a coordinate at the vector. -/
theorem exists_trans_of_fix {Z q : SL(2, ℝ)} {t : ℝ} (ht : t ≠ 0) {v : ℝ × ℝ}
    (hv : mobVec q (t, 0) = v ∨ mobVec q (t, 0) = -v)
    (hfix : mobVec Z v = v ∨ mobVec Z v = -v) :
    ∃ s : ℝ, ∀ z : ℍ, Z • q • z = q • Teichmuller.trans s • z := by
  set Y := q⁻¹ * Z * q with hY
  have hYfix : mobVec Y (t, 0) = (t, 0) ∨ mobVec Y (t, 0) = -(t, 0) := by
    have e : mobVec q⁻¹ (mobVec q (t, 0)) = (t, 0) := by
      rw [← mobVec_mul, inv_mul_cancel, mobVec_one]
    have hZ : mobVec Z (mobVec q (t, 0)) = mobVec q (t, 0) ∨
        mobVec Z (mobVec q (t, 0)) = -mobVec q (t, 0) := by
      rcases hv with h | h <;> rw [h]
      · exact hfix
      · rcases hfix with e | e <;> simp [mobVec_neg, e]
    rw [hY, mobVec_mul, mobVec_mul]
    rcases hZ with h | h <;> rw [h]
    · exact Or.inl e
    · exact Or.inr (by rw [mobVec_neg, e])
  have h10 : Y 1 0 = 0 := by
    rcases hYfix with h | h <;> simpa [mobVec, ht] using congrArg Prod.snd h
  have h00 : Y 0 0 = 1 ∨ Y 0 0 = -1 := by
    rcases hYfix with h | h
    · exact Or.inl (by simpa [mobVec, ht] using congrArg Prod.fst h)
    · refine Or.inr (mul_right_cancel₀ ht ?_)
      simpa [mobVec] using congrArg Prod.fst h
  have hdet : Y 0 0 * Y 1 1 = 1 := by
    have := Y.2
    rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at this
    exact this
  refine ⟨Y 0 0 * Y 0 1, fun z => ?_⟩
  have hact : Y • z = Teichmuller.trans (Y 0 0 * Y 0 1) • z := by
    rcases h00 with h | h
    · have e : Y = Teichmuller.trans (Y 0 0 * Y 0 1) := by
        rw [h, one_mul] at hdet ⊢
        ext i k; fin_cases i <;> fin_cases k <;> simp [trans_apply, h, h10, hdet]
      exact congrArg (· • z) e
    · have e : Y = -Teichmuller.trans (Y 0 0 * Y 0 1) := by
        rw [h] at hdet ⊢
        ext i k; fin_cases i <;> fin_cases k <;> simp [trans_apply, h, h10]
        linarith
      exact (congrArg (· • z) e).trans (neg_smul_eq _ z)
  rw [← hact, hY, mul_smul, mul_smul, smul_inv_smul]

/-- **The seam of a piece with a puncture.** -/
theorem isSeamFoot_of_stabiliser (hS : Surface.IsPuncturedSurface j gg nn) (hc : IsPantsSystem c)
    (hx : IsVectorModel T j u Φ x) (hΔ : IsUniformization Δ (p ∘ Φ.symm))
    (hmem : ∀ N, N ∈ Δ ↔ ∃ a : G, IsMatrixOf u a N) {A σ : G} {MA Mσ : SL(2, ℝ)}
    (hMA : IsMatrixOf u A MA) (hMσ : IsMatrixOf u σ Mσ) {l : C(ℝ, E)}
    (hl : ∀ s : ℝ, p (l s) = c () (Circle.exp (2 * Real.pi * s))) (hl1 : A • l 0 = l 1)
    {R : Set E} (hR : IsPiece p c R) (hAR : (fun e => A • e) '' R = R)
    (hKR : (fun e => (σ * A⁻¹ * σ⁻¹) • e) '' R = R)
    (hstab : ∀ a : G, ∀ e ∈ R, a • e ∈ R → a ∈ Subgroup.closure {A, σ * A⁻¹ * σ⁻¹})
    (hlR : range l ⊆ frontier R) (hσR : (fun e => σ • e) '' range l ⊆ frontier R)
    {d : C} (hd : (A * (σ * A⁻¹ * σ⁻¹)) • d = d) (hdR : R ∈ cusp d)
    {g : SL(2, ℝ)} {t k : ℝ} (ht : 0 < t) (hg : ∀ w : ℍ, MA • g • w = g • dil t • w)
    (hk : ∀ s, |(g⁻¹ • Φ (l s)).re| ≤ k * (g⁻¹ • Φ (l s)).im)
    {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hun : 0 < (g⁻¹ * (Mσ * MA⁻¹ * Mσ⁻¹) * g) 0 0 * (g⁻¹ * (Mσ * MA⁻¹ * Mσ⁻¹) * g) 0 1 *
      (g⁻¹ * (Mσ * MA⁻¹ * Mσ⁻¹) * g) 1 0 * (g⁻¹ * (Mσ * MA⁻¹ * Mσ⁻¹) * g) 1 1)
    (hfoot : IsFootOf (g⁻¹ * (Mσ * MA⁻¹ * Mσ⁻¹) * g) ε
      (footHeight (g⁻¹ * (Mσ * MA⁻¹ * Mσ⁻¹) * g))) :
    IsSeamFoot j (fun z => p (Φ.symm (g • z))) (geodesicUnion (p ∘ Φ.symm) fun _ : Unit => g) ε
      (footHeight (g⁻¹ * (Mσ * MA⁻¹ * Mσ⁻¹) * g)) := by
  have : T2Space S := hS.isOfType.t2Space
  have : T2Space Sbar := hS.1.t2Space
  have := T.isQuotientCoveringMap.toContinuousConstSMul
  set K := σ * A⁻¹ * σ⁻¹ with hKdef
  set MK := Mσ * MA⁻¹ * Mσ⁻¹ with hMKdef
  have hMK : IsMatrixOf u K MK := (hMσ.mul hMA.inv).mul hMσ.inv
  have hact : ∀ {a : G} {M : SL(2, ℝ)}, IsMatrixOf u a M → ∀ e, Φ (a • e) = M • Φ e :=
    fun {a M} h => hx.map_smul a M h
  have hin : ∀ {a : G} {M : SL(2, ℝ)}, IsMatrixOf u a M → M ∈ Δ := fun {a M} h =>
    (hmem M).2 ⟨a, h⟩
  have hpΦ : ∀ e, (p ∘ Φ.symm) (Φ e) = p e := fun e => congrArg p (Φ.symm_apply_apply e)
  have hR' := hR.image Φ (p' := p ∘ Φ.symm) hpΦ
  -- the boundary lift and its translate
  let m : C(ℝ, ℍ) := ⟨fun s => Φ (l s), Φ.continuous.comp l.continuous⟩
  have hm : ∀ s, (p ∘ Φ.symm) (m s) = turns (c ()) s := fun s => by simp [m, turns, hl]
  have hmn : ∀ (n : ℤ) (s : ℝ), m (s + n) = MA ^ n • m s := fun n s => by
    show Φ (l (s + n)) = MA ^ n • Φ (l s)
    rw [lift_add_intCast T hl hl1, hMA.map_zpow hx]
  have hfrontier : ∀ {X : Set E}, X ⊆ frontier R → Φ '' X ⊆ frontier (Φ '' R) := fun {X} h => by
    rw [← Φ.image_frontier]
    exact image_mono h
  have hLR : range m ⊆ frontier (Φ '' R) := by
    rintro _ ⟨s, rfl⟩
    exact hfrontier hlR ⟨l s, mem_range_self s, rfl⟩
  have hframe : IsAxisFrame (p ∘ Φ.symm) c (range m) g :=
    ⟨(), m, hm, rfl, k, fun z ⟨s, hs⟩ => hs ▸ hk s⟩
  have hG : IsFrameSystem (p ∘ Φ.symm) c (fun _ : Unit => g) := fun _ => ⟨m, hm, hframe⟩
  -- the two turns
  have hT : IsBoundaryTurn Δ (p ∘ Φ.symm) c (Φ '' R) MK := by
    refine ⟨hin hMK, Or.inr ⟨(), ⟨fun s => Φ (σ • l s),
      Φ.continuous.comp ((continuous_const_smul σ).comp l.continuous)⟩, Mσ * MA * Mσ⁻¹,
      fun s => ?_, ?_, hin ((hMσ.mul hMA).mul hMσ.inv), fun n s => ?_, Or.inr fun z => ?_⟩⟩
    · show p (Φ.symm (Φ (σ • l s))) = _
      rw [Φ.symm_apply_apply, T.isQuotientCoveringMap.map_smul]
      simp [turns, hl]
    · rintro _ ⟨s, rfl⟩
      exact hfrontier hσR ⟨σ • l s, ⟨l s, mem_range_self s, rfl⟩, rfl⟩
    · show Φ (σ • l (s + n)) = _
      rw [hact hMσ, show Φ (l (s + n)) = MA ^ n • Φ (l s) from hmn n s, conj_zpow]
      show _ = (Mσ * MA ^ n * Mσ⁻¹) • Φ (σ • l s)
      rw [hact hMσ, mul_smul, mul_smul, inv_smul_smul]
    · simp only [hMKdef, _root_.mul_inv_rev, inv_inv, mul_assoc]
  have hZ : IsMatrixOf u (A * K) (MA * MK) := hMA.mul hMK
  have hT' : IsBoundaryTurn Δ (p ∘ Φ.symm) c (Φ '' R) (MA * MK) := by
    obtain ⟨q, g', t', -, ht', hu, -, -⟩ := hx.exists_coordinate d
    obtain ⟨s, hs⟩ := exists_trans_of_fix ht'.ne' hu
      (by simpa only [hd] using hZ d)
    refine ⟨hin hZ, Or.inl ⟨g', s, fun h0 => ?_, hs, ?_⟩⟩
    · subst h0
      have htriv : ∀ z : ℍ, MK • z = MA⁻¹ • z := fun z => by
        have h := hs (g'⁻¹ • z)
        rw [Teichmuller.trans_zero, one_smul, smul_inv_smul, mul_smul] at h
        exact eq_inv_smul_iff.2 h
      have hdil : ∀ w : ℍ, (g⁻¹ * MK * g) • w = dil (-t) • w := fun w => by
        rw [mul_smul, mul_smul, htriv, inv_smul_eq_iff, inv_smul_eq_iff, hg,
          ← mul_smul (dil t), ← dil_add, add_neg_cancel, dil_zero, one_smul]
      rcases eq_or_eq_neg_of_forall_smul hdil with e | e <;> simp [e, dil_apply] at hun
    · have h : Φ '' R ∈ map Φ (cusp d) := image_mem_map hdR
      have hh : (fun z => horoHeight z (u d)) = fun z => horoHeight z (mobVec g' (t', 0)) :=
        funext fun z => by rcases hu with e | e <;> simp [e, horoHeight_neg]
      rw [hx.map_cusp d, hh, comap_horoHeight_mobVec g' ht'.ne', mem_map, atImInfty_mem] at h
      obtain ⟨Y, hY⟩ := h
      exact ⟨Y, fun w hw => hY w hw.le⟩
  -- only the group of the two keeps the piece
  have hgen : ∀ γ ∈ Δ, ∀ z ∈ Φ '' R, γ • z ∈ Φ '' R →
      ∃ w ∈ Subgroup.closure {MA, MK}, ∀ z : ℍ, γ • z = w • z := by
    rintro γ hγ _ ⟨e, he, rfl⟩ hγe
    obtain ⟨a, ha⟩ := (hmem γ).1 hγ
    rw [← hact ha] at hγe
    have haR := hstab a e he (Φ.injective.mem_set_image.1 hγe)
    suffices h : ∀ a ∈ Subgroup.closure ({A, K} : Set G),
        ∃ w ∈ Subgroup.closure ({MA, MK} : Set SL(2, ℝ)), IsMatrixOf u a w by
      obtain ⟨w, hw, hw'⟩ := h a haR
      refine ⟨w, hw, fun z => ?_⟩
      obtain ⟨e', rfl⟩ := Φ.surjective z
      rw [← hact ha, hact hw']
    intro a ha
    induction ha using Subgroup.closure_induction with
    | mem a ha =>
      rcases ha with rfl | rfl
      exacts [⟨MA, Subgroup.subset_closure (by simp), hMA⟩,
        ⟨MK, Subgroup.subset_closure (by simp), hMK⟩]
    | one => exact ⟨1, one_mem _, fun d => Or.inl (by rw [mobVec_one, one_smul])⟩
    | mul a b _ _ ha hb =>
      obtain ⟨v, hv, hv'⟩ := ha
      obtain ⟨w, hw, hw'⟩ := hb
      exact ⟨v * w, mul_mem hv hw, hv'.mul hw'⟩
    | inv a _ ha =>
      obtain ⟨v, hv, hv'⟩ := ha
      exact ⟨v⁻¹, inv_mem hv, hv'.inv⟩
  have hkeep : ∀ z ∈ Φ '' R, MK • z ∈ Φ '' R := by
    rintro _ ⟨e, he, rfl⟩
    rw [← hact hMK]
    exact mem_image_of_mem _ (hKR.subset (mem_image_of_mem _ he))
  have hP := IsSeamPartner.of_unlinked hΔ hc hframe (hin hMK) hkeep hgen hT hT' hun
  -- the side
  obtain ⟨-, hpos⟩ := hfoot
  have hne : (g⁻¹ * MK * g) 1 0 ≠ 0 ∧ (g⁻¹ * MK * g) 0 1 ≠ 0 := by
    obtain ⟨⟨⟨-, hB⟩, hC⟩, -⟩ : ((_ ∧ _) ∧ _) ∧ _ := by simpa [mul_eq_zero, not_or] using hun.ne'
    exact ⟨hC, hB⟩
  have hdisj : Disjoint (Φ '' R) (range m) := disjoint_left.2 fun z hz ⟨s, hs⟩ =>
    hR'.free z hz (mem_iUnion.2 ⟨(), Circle.exp (2 * Real.pi * s), by rw [← hs, hm]; rfl⟩)
  rcases hframe.isRightOf_or hΔ hc hR'.isPreconnected hdisj with hside | hside <;>
    rcases hε with rfl | rfl
  · exact (hP.isSeamFoot_right_iff hΔ hc hS hG hR'.isOpen hR'.isPreconnected hR'.free
      hR'.frontier_over hR'.nonempty hLR ht (hin hMA) hg hside _).2
      ⟨0, by simp [footHeight]⟩
  · obtain ⟨-, h⟩ := isFootOf_right_of_turn hΔ hc hG hR'.isPreconnected hR'.free hLR hS hT hne.1
      hne.2 hside
    linarith
  · obtain ⟨-, h⟩ := isFootOf_left_of_turn hΔ hc hG hR'.isPreconnected hR'.free hLR hS hT hne.1
      hne.2 hside
    linarith
  · exact (hP.isSeamFoot_left_iff hΔ hc hS hG hR'.isOpen hR'.isPreconnected hR'.free
      hR'.frontier_over hR'.nonempty hLR ht (hin hMA) hg hside _).2
      ⟨0, by simp [footHeight]⟩

end FurtherTheory.TorusTwist

end
