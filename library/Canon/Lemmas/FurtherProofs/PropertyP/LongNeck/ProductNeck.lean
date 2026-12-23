/-
Framed manifolds with opposite product ends are joined along necks.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ProductEnd
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Family
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Union

/-!
# The union along product ends

If two framed four-manifolds have product ends over the same three-manifold with opposite frames,
the ends fit together when the time of one is reversed.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.exists_identification`: opposite ends fit together.
* `FurtherProofs.PropertyP.Piece.exists_isNeckFamily`: families of left and right halves.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold Filter TopologicalSpace
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ}

/-- The time on a neck of length `c` is reversed. -/
def reverseNeck (N : Type*) (c : ℝ) (p : ℝ × N) : ℝ × N := (c - p.1, p.2)

theorem contMDiff_reverseNeck (c : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞ (reverseNeck N c) :=
  (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd

/-- The reversed time carries the frame of a cylinder to the opposite one. -/
theorem mfderiv_reverseNeck_cylinderFrame (c : ℝ) (p : ℝ × N) (k : Fin 4) :
    mfderiv (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) (reverseNeck N c) p (cylinderFrame f k p) =
      -cylinderFrame (fun i y => -f i y) k (reverseNeck N c p) := by
  have h0 : HasFDerivAt (fun t : ℝ => c - t) (-ContinuousLinearMap.id ℝ ℝ) p.1 :=
    (hasFDerivAt_id p.1).const_sub c
  have h1 : HasMFDerivAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) (fun p : ℝ × N => c - p.1) p
      ((-ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.fst ℝ ℝ E')) :=
    h0.hasMFDerivAt.comp p (hasMFDerivAt_fst p)
  refine (congrArg (fun L => L (cylinderFrame f k p))
    (h1.prodMk (hasMFDerivAt_snd p)).mfderiv).trans ?_
  refine Fin.cases ?_ (fun i => ?_) k
  · exact Prod.ext rfl (neg_zero (G := E')).symm
  · exact Prod.ext rfl (neg_neg (f i p.2 : E')).symm

/-- The reversed time carries a turned frame to the opposite one. -/
theorem mfderiv_reverseNeck (c : ℝ) (p : ℝ × N) (k : Fin 4) :
    mfderiv (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) (reverseNeck N c) p (turnedFrame f A k p) =
      turnedFrame (fun i y => -f i y) (fun y => -A y) k (reverseNeck N c p) := by
  rw [turnedFrame, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, mfderiv_reverseNeck_cylinderFrame, smul_neg, ← neg_smul]
  rfl

/-- The time on a neck is reversed. -/
def reverseHomeomorph (N : Type*) [TopologicalSpace N] (c : ℝ) : ℝ × N ≃ₜ ℝ × N where
  toFun := reverseNeck N c
  invFun := reverseNeck N c
  left_inv p := Prod.ext (sub_sub_cancel c p.1) rfl
  right_inv p := Prod.ext (sub_sub_cancel c p.1) rfl
  continuous_toFun := (continuous_const.sub continuous_fst).prodMk continuous_snd
  continuous_invFun := (continuous_const.sub continuous_fst).prodMk continuous_snd

variable {G : Type} [Group G] [MulAction G N] {q : G → ℍ[ℝ]} {L R : Piece G q} {s : L → ℝ}
  {s' : R → ℝ} {j : OpenPartialHomeomorph (ℝ × N) L} {j' : OpenPartialHomeomorph (ℝ × N) R}

/-- Going from one end to the other is smooth. -/
theorem IsProductEnd.contMDiffAt_reverse {f' : Fin 3 → (y : N) → TangentSpace J y}
    {A' : N → Matrix (Fin 4) (Fin 4) ℝ} (h : IsProductEnd G f L.frame s A j)
    (h' : IsProductEnd G f' R.frame s' A' j') {c t : ℝ} (ht : 0 < t) (htc : t < c) (y : N) :
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ (fun x => j' (reverseNeck N c (j.symm x))) (j (t, y)) := by
  have h1 : ContMDiffAt (𝓡 4) (𝓘(ℝ, ℝ).prod J) ∞ (fun x => reverseNeck N c (j.symm x))
      (j (t, y)) := (contMDiff_reverseNeck c).contMDiffAt.comp (j (t, y))
    (h.contMDiffOn_symm.contMDiffAt (j.open_target.mem_nhds (j.map_source (h.mem_source ht))))
  refine ContMDiffAt.comp (g := j') (I' := 𝓘(ℝ, ℝ).prod J) (j (t, y)) (h'.contMDiffAt ?_) h1
  show 0 < c - (j.symm (j (t, y))).1
  rw [j.left_inv (h.mem_source ht)]
  exact sub_pos.2 htc

/-- **Opposite ends fit together** when the time is reversed. -/
theorem IsProductEnd.exists_identification (h : IsProductEnd G f L.frame s A j)
    (h' : IsProductEnd G (fun i y => -f i y) R.frame s' (fun y => -A y) j') (c : ℝ) :
    ∃ σ : OpenPartialHomeomorph L R, IsFrameIdentification L.frame R.frame σ ∧
      σ.source = {x | 0 < s x ∧ s x < c} ∧ σ.target = {x | 0 < s' x ∧ s' x < c} ∧
      (∀ x ∈ σ.source, s' (σ x) = c - s x) ∧ (∀ (g : G), ∀ x ∈ σ.source, σ (g • x) = g • σ x) ∧
      ∀ t y, 0 < t → t < c → σ (j (t, y)) = j' (c - t, y) := by
  let σ : OpenPartialHomeomorph L R :=
    j.symm.trans ((reverseHomeomorph N c).toOpenPartialHomeomorph.trans j')
  have hj : ∀ x : L, 0 < s x → ∃ t y, 0 < t ∧ j (t, y) = x ∧ j.symm x = (t, y) ∧ s x = t :=
    fun x hx => by
      have h1 : x ∈ j.target := by
        rw [h.target_eq]
        exact hx
      have h2 := j.map_target h1
      rw [h.source_eq] at h2
      refine ⟨(j.symm x).1, (j.symm x).2, h2.1, j.right_inv h1, rfl, ?_⟩
      rw [← h.height _ h2.1, j.right_inv h1]
  have hσ : ∀ t y, 0 < t → σ (j (t, y)) = j' (c - t, y) := fun t y ht => by
    show j' (reverseNeck N c (j.symm (j (t, y)))) = _
    rw [j.left_inv (h.mem_source ht)]
    rfl
  have hs : σ.source = {x | 0 < s x ∧ s x < c} := by
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have h1 : x ∈ j.target := hx.1
      rw [h.target_eq] at h1
      obtain ⟨t, y, -, -, h3, h4⟩ := hj x h1
      have h5 : reverseNeck N c (j.symm x) ∈ j'.source := hx.2.2
      rw [h'.source_eq, h3] at h5
      have h6 : 0 < c - t := h5.1
      exact ⟨h1, by linarith⟩
    · obtain ⟨t, y, -, -, h3, h4⟩ := hj x hx.1
      have h1 : x ∈ j.target := by
        rw [h.target_eq]
        exact hx.1
      refine ⟨h1, mem_univ _, ?_⟩
      show reverseNeck N c (j.symm x) ∈ j'.source
      rw [h3]
      exact h'.mem_source (show 0 < c - t by linarith [hx.2])
  have hx : ∀ x ∈ σ.source, ∃ t y, 0 < t ∧ t < c ∧ j (t, y) = x ∧ s x = t := fun x hx => by
    rw [hs] at hx
    obtain ⟨t, y, h1, h2, -, h3⟩ := hj x hx.1
    exact ⟨t, y, h1, h3 ▸ hx.2, h2, h3⟩
  have ht : σ.target = {x | 0 < s' x ∧ s' x < c} := by
    rw [← σ.image_source_eq_target, hs]
    ext z
    refine ⟨?_, fun hz => ?_⟩
    · rintro ⟨x, h0, rfl⟩
      obtain ⟨t, y, h1, h2, rfl, -⟩ := hx x (hs ▸ h0)
      rw [hσ t y h1]
      have h3 := h'.height (c - t, y) (sub_pos.2 h2)
      refine ⟨?_, ?_⟩ <;> rw [h3] <;> linarith
    · have h1 : z ∈ j'.target := by
        rw [h'.target_eq]
        exact hz.1
      have h2 := j'.map_target h1
      rw [h'.source_eq] at h2
      have h3 : s' z = (j'.symm z).1 := by rw [← h'.height _ h2.1, j'.right_inv h1]
      have h4 : 0 < c - (j'.symm z).1 := by linarith [hz.2]
      refine ⟨j (c - (j'.symm z).1, (j'.symm z).2), ?_, ?_⟩
      · have h5 := h.height (c - (j'.symm z).1, (j'.symm z).2) h4
        refine ⟨?_, ?_⟩ <;> rw [h5]
        · exact h4
        · have h6 : 0 < (j'.symm z).1 := h2.1
          linarith
      · rw [hσ _ _ h4, sub_sub_cancel]
        exact j'.right_inv h1
  have hd : ∀ t y, 0 < t → t < c → ContMDiffAt (𝓡 4) (𝓡 4) ∞ σ (j (t, y)) := fun t y h1 h2 =>
    h.contMDiffAt_reverse h' h1 h2 y
  refine ⟨σ, ⟨?_, ?_, ?_⟩, hs, ht, ?_, ?_, fun t y ht _ => hσ t y ht⟩
  · intro x hx'
    obtain ⟨t, y, h1, h2, rfl, -⟩ := hx x hx'
    exact (hd t y h1 h2).contMDiffWithinAt
  · intro z hz
    obtain ⟨t, y, h1, h2, h3, -⟩ := hx _ (σ.map_target hz)
    have h4 : z = j' (c - t, y) := by rw [← hσ t y h1, h3, σ.right_inv hz]
    rw [h4]
    exact (h'.contMDiffAt_reverse h (c := c) (sub_pos.2 h2) (by linarith) y).contMDiffWithinAt
  · intro x hx' k
    obtain ⟨t, y, h1, h2, rfl, -⟩ := hx x hx'
    have h3 : σ ∘ j =ᶠ[𝓝 (t, y)] j' ∘ reverseNeck N c := by
      filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds
        (show ((t, y) : ℝ × N) ∈ Prod.fst ⁻¹' Ioi (0 : ℝ) from h1)] with p hp using hσ p.1 p.2 hp
    have h4 := mfderiv_comp_apply (t, y) ((hd t y h1 h2).mdifferentiableAt (by simp))
      ((h.contMDiffAt (p := (t, y)) h1).mdifferentiableAt (by simp)) (turnedFrame f A k (t, y))
    have h5 := mfderiv_comp_apply (t, y) ((h'.contMDiffAt (p := reverseNeck N c (t, y))
      (sub_pos.2 h2)).mdifferentiableAt (by simp))
      ((contMDiff_reverseNeck (J := J) c (t, y)).mdifferentiableAt (by simp))
      (turnedFrame f A k (t, y))
    rw [h.mfderiv_turnedFrame (p := (t, y)) h1, h3.mfderiv_eq] at h4
    rw [mfderiv_reverseNeck, h'.mfderiv_turnedFrame (p := reverseNeck N c (t, y)) (sub_pos.2 h2)]
      at h5
    exact h4.symm.trans (h5.trans (congrArg (R.frame k) (hσ t y h1).symm))
  · intro x hx'
    obtain ⟨t, y, h1, h2, rfl, h3⟩ := hx x hx'
    rw [hσ t y h1, h3]
    exact h'.height (c - t, y) (sub_pos.2 h2)
  · intro g x hx'
    obtain ⟨t, y, h1, h2, rfl, -⟩ := hx x hx'
    rw [← h.smul g t y h1, hσ _ _ h1, hσ _ _ h1, h'.smul g _ y (sub_pos.2 h2)]

/-- A product end as the end of a half. -/
theorem IsProductEnd.isNeckEnd (h : IsProductEnd G f L.frame s A j) : IsNeckEnd s j where
  time_eq t y ht := h.height (t, y) ht
  exists_eq x hx := by
    have h1 : x ∈ j.target := by
      rw [h.target_eq]
      exact hx
    have h2 := j.map_target h1
    rw [h.source_eq] at h2
    have h3 : s x = (j.symm x).1 := by rw [← h.height _ h2.1, j.right_inv h1]
    exact ⟨(j.symm x).2, by rw [h3]; exact j.right_inv h1⟩

variable {κ κ' : Type*}

/-- **The unions along a neck.**  The left halves `L a` and the right halves `R b` have opposite
product ends.  Then each `L a` and each `R b` are the halves of a piece with a neck of length `2 T`,
and these form a family with a common neck. -/
theorem Piece.exists_isNeckFamily [Nonempty N] {L : κ → Piece G q} {R : κ' → Piece G q}
    {s : ∀ a, L a → ℝ} {s' : ∀ b, R b → ℝ} {j : ∀ a, OpenPartialHomeomorph (ℝ × N) (L a)}
    {j' : ∀ b, OpenPartialHomeomorph (ℝ × N) (R b)}
    (h : ∀ a, IsProductEnd G f (L a).frame (s a) A (j a))
    (h' : ∀ b, IsProductEnd G (fun i y => -f i y) (R b).frame (s' b) (fun y => -A y) (j' b))
    (hs : ∀ a, IsNeckTimeFunction G (L a).frame (s a))
    (hs' : ∀ b, IsNeckTimeFunction G (R b).frame (s' b)) {T : ℝ} (hT : 0 < T) :
    ∃ (X : κ → κ' → Piece G q) (i : ∀ a b, OpenPartialHomeomorph (L a) (X a b))
      (k : ∀ a b, OpenPartialHomeomorph (R b) (X a b)) (σ : ∀ a b, X a b → ℝ),
      IsNeckFamily G (fun a => (L a).frame) (fun b => (R b).frame) (fun a b => (X a b).frame)
        i k s s' σ (fun a => j a) (fun b => j' b) T := by
  have key : ∀ a b, ∃ (X : Piece G q) (i : OpenPartialHomeomorph (L a) X)
      (k : OpenPartialHomeomorph (R b) X) (σ : X → ℝ),
      IsLongNeck G (L a).frame (R b).frame X.frame i k (s a) (s' b) σ T ∧
        ∀ t y, 0 < t → t < 2 * T → i (j a (t, y)) = k (j' b (2 * T - t, y)) := fun a b => by
    obtain ⟨σ₀, h1, h2, h3, h4, h5, h6⟩ := (h a).exists_identification (h' b) (2 * T)
    have hmem : ∀ t y, 0 < t → t < 2 * T → j a (t, y) ∈ σ₀.source := fun t y ht ht' => by
      rw [h2]
      have h7 := (h a).height (t, y) ht
      exact ⟨ht.trans_eq h7.symm, h7.trans_lt ht'⟩
    obtain ⟨y₀⟩ := ‹Nonempty N›
    obtain ⟨X, i, k, σ, h7, h8⟩ := Piece.exists_isLongNeck (hs a) (hs' b) hT h1
      ⟨_, hmem T y₀ hT (by linarith)⟩ h2 h3 h4 h5
    exact ⟨X, i, k, σ, h7, fun t y ht ht' => by rw [h8 _ (hmem t y ht ht'), h6 t y ht ht']⟩
  choose X i k σ h1 h2 using key
  exact ⟨X, i, k, σ, h1, fun a => (h a).isNeckEnd, fun b => (h' b).isNeckEnd, h2⟩

end FurtherProofs.PropertyP
