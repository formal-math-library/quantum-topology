/-
Problems that are near a framed problem are framed, and have its sign.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CapPieces
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CutUnknowns
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FilledNear
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FramedByFilled
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NearCaps
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NearEquations
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.OneLevel
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.CentredEnd

/-!
# The sign of near problems

The punctures, the coefficients and the images of the added unknowns of a framed problem are changed
by little.  If the problem remains regular, then the same equations frame it, and it has the same
sign.

## Main results

* `KnotContact.DiscProblem.exists_hasSign_filled`: near problems with inserted operators.
* `KnotContact.DiscProblem.exists_hasSign_of_isNearOn`: near problems.

Role: lemma.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact.DiscProblem

open ScaledHalfPlane (scale scale_le)

variable {P : DiscProblem} {k : ℤ} {top : EndOperator} {C : Fin P.arity → EndOperator}
  {r : Fin P.arity → Vec} {n : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ} {σ : ℤˣ} {X : Finset ℂ}

/-- **Near problems with inserted operators** are framed, with bounds that do not depend on the
scale, and have the sign of the problem. -/
theorem exists_hasSign_filled (hP : P.HasIndex k) (htop : top.IsCap P.radial)
    (hC : ∀ i, (C i).IsCap (r i)) (hends : P.HasEnds top C) (hQ : P.IsFramedBy Q)
    (h : P.HasSign top C Q σ) (hX : P.IsMarkedBy X) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∃ (N : ℕ) (A M t₁ : ℝ), 0 < t₁ ∧ ∀ t ∈ Ioo 0 t₁, ∃ η > 0,
      ∀ (a : Fin P.arity → ℝ) (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (B : ℂ → Vec →L[ℝ] Vec)
        (φ : Fin P.unknowns → ℂ → Vec), P.IsNearOn X univ t η a F B →
        (∀ j z, ‖φ j z - P.image j z‖ ≤ η ∧ (P.image j =ᶠ[𝓝 z] 0 → φ j z = 0)) →
        let R : DiscProblem := { P with puncture := a, frame := F, potential := B, image := φ }
        (∃ k', R.HasIndex k') → R.HasEnds top C →
          ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, let D := R.filled top Q (fun i => (C i).toProblem) ε
            D.IsComparable top P.radial ∧
              (∀ j, D.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) ∧
                D.HasSign top P.radial σ ∧ D.IsPiece N A M δ := by
  choose δc hδc hcap using fun i => (hC i).exists_hasSign_cut
  obtain ⟨⟨δ₀, hδ₀⟩, hδ₀'⟩ := Finite.exists_ge fun i => (⟨δc i, hδc i⟩ : Ioi (0 : ℝ))
  obtain ⟨δ₁, hδ₁, hlevel⟩ := exists_hasSign_assembled hP htop hC hends hQ h hX
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun δ hδ => ?_⟩
  choose Nc Ac Mc ηc hηc hcap using fun i =>
    hcap i δ ⟨hδ.1, (hδ.2.trans_le (min_le_left _ _)).trans_le (hδ₀' i)⟩
  obtain ⟨N₀, hN₀⟩ := Finite.exists_le Nc
  obtain ⟨A₀, hA₀⟩ := Finite.exists_le Ac
  obtain ⟨M₀, hM₀⟩ := Finite.exists_le Mc
  obtain ⟨⟨η₀, hη₀⟩, hη₀'⟩ := Finite.exists_ge fun i => (⟨ηc i, hηc i⟩ : Ioi (0 : ℝ))
  obtain ⟨N, A, M, η₁, hη₁, hlevel⟩ := hlevel δ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩ N₀ A₀ M₀
  have hη₀ : 0 < η₀ := hη₀
  have he : 0 < min η₀ η₁ / 8 := div_pos (lt_min hη₀ hη₁) (by norm_num)
  have he0 : 4 * (min η₀ η₁ / 8) ≤ η₀ := by linarith [min_le_left η₀ η₁, lt_min hη₀ hη₁]
  have he1 : 8 * (min η₀ η₁ / 8) ≤ η₁ := by linarith [min_le_right η₀ η₁, lt_min hη₀ hη₁]
  generalize min η₀ η₁ / 8 = e at he he0 he1
  obtain ⟨κ₁, hκ₁, hsep, R₀, hR₀, hnear⟩ :=
    hends.exists_isNearBy_cap (fun i => (hC i).isFramed.2.2.1.continuousOn) hX he
  obtain ⟨x₀, hx₀⟩ := hX.1.1
  have hκ0 : 0 < min κ₁ 1 := lt_min hκ₁ one_pos
  have hκ1 : min κ₁ 1 ≤ κ₁ := min_le_left _ _
  have hκ2 : min κ₁ 1 ≤ 1 := min_le_right _ _
  generalize min κ₁ 1 = κ at hκ0 hκ1 hκ2
  obtain ⟨t₁, ht₁, hlevel⟩ := hlevel κ ⟨hκ0, hκ2⟩
  refine ⟨N, A, M, t₁, ht₁, fun t ht => ?_⟩
  obtain ⟨η', hη', hnear⟩ := hnear t ht.1
  have hη : 0 < min η' (min e (min κ (t₁ / 2))) := by positivity
  refine ⟨_, hη, fun a F B φ hN hφ => ?_⟩
  have hη1 : min η' (min e (min κ (t₁ / 2))) ≤ η' := min_le_left _ _
  have hη2 : min η' (min e (min κ (t₁ / 2))) ≤ e := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : min η' (min e (min κ (t₁ / 2))) ≤ min κ (t₁ / 2) :=
    (min_le_right _ _).trans (min_le_right _ _)
  generalize min η' (min e (min κ (t₁ / 2))) = η at hη hη1 hη2 hη3 hN hφ
  rw [le_min_iff] at hη3
  intro R hR hRends
  obtain ⟨k', hR⟩ := hR
  have hinj : Function.Injective P.puncture := by
    obtain ⟨-, -, Φ, T, m, hΦ, -⟩ := hP
    exact hΦ.injective_puncture
  have hb : 0 < min κ (t₁ / 2) := by positivity
  obtain ⟨ε₀, hε₀, hfill⟩ := exists_isNearBy_filled hR hRends htop.isFramed
    (fun i => (hC i).isFramed) Q hb he ‖x₀‖ R₀
  refine ⟨min ε₀ (min 1 (min κ (t₁ / 2))), by positivity, fun ε hε => ?_⟩
  obtain ⟨hε0, hε⟩ := hε
  rw [lt_min_iff, lt_min_iff, lt_min_iff] at hε
  have hμ : 0 < ε ^ 2 := pow_pos hε0 2
  have hμ1 : ε ^ 2 ≤ ε := by nlinarith
  obtain ⟨hover, himage, hfar, hcaps⟩ := hfill ε ⟨hε0, hε.1⟩
  intro D
  have ha {i j} (hij : i ≠ j) : 6 * κ ≤ |a i - a j| := by
    have h1 := hsep j (P.puncture i) ((hX.2 _).2 ⟨i, rfl⟩) fun h2 =>
      hij (hinj (Complex.ofReal_injective h2))
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 := abs_sub_le (P.puncture i) (a i) (P.puncture j)
    have h3 := abs_sub_le (a i) (a j) (P.puncture j)
    rw [abs_sub_comm _ (a i)] at h2
    linarith [hN.abs_sub_le i, hN.abs_sub_le j]
  have hN' : P.IsNearOn X univ t η' a F B := ⟨fun i => (hN.abs_sub_le i).trans hη1,
    hN.away.mono subset_rfl hη1, fun i => (hN.near i).mono subset_rfl hη1⟩
  -- the operators at the punctures
  have hend i : IsNearBy (scale {-Complex.I}) {z | ε ^ 2 * ‖z‖ ≤ 2 * κ} (4 * e)
      ((C i).frame, (C i).potential) (Coefficients.zoom (D.frame, D.potential) (a i) (ε ^ 2)) := by
    refine hcaps i κ (fun j hj => ?_) ((hnear univ a F B hN' i (ε ^ 2) hμ).mono (fun z hz =>
      ⟨hz.1, hz.2.trans (by linarith), mem_univ _⟩) le_rfl he.le (one_mul _).le
        fun z _ => (one_mul _).ge)
    change 2 * κ + min κ (t₁ / 2) ≤ |a i - a j|
    linarith [ha hj.symm, min_le_left κ (t₁ / 2)]
  have hpiece i := hcap i (Coefficients.zoom (D.frame, D.potential) (a i) (ε ^ 2)) (κ / ε ^ 2)
    ((one_le_div hμ).2 (hμ1.trans hε.2.2.1.le))
    (Coefficients.contDiff_zoom hover.contDiff_frame _ _)
    (Coefficients.contDiffOn_zoom hover.contDiffOn_potential _ hμ.le)
    ((hend i).mono (fun z hz => by
      have h1 : ‖z‖ ≤ 2 * (κ / ε ^ 2) := hz
      rwa [← mul_div_assoc, le_div_iff₀' hμ] at h1) le_rfl (by positivity)
      ((one_mul _).trans_le (he0.trans (hη₀' i))) fun z _ => (one_mul _).ge)
  let Z (i : Fin P.arity) : EndProblem :=
    let T := Coefficients.cut (κ / ε ^ 2) (Coefficients.zoom (D.frame, D.potential) (a i) (ε ^ 2))
      ((C i).frame, (C i).potential)
    { (C i).toProblem with frame := T.1, potential := T.2 }
  have hunf : P.IsUnfolded X C Z a (fun _ => ε ^ 2) κ t₁ η₁ (D.frame, D.potential) := by
    refine ⟨fun _ => hμ, fun _ => by linarith [hε.2.2.2],
      fun i => (hN.abs_sub_le i).trans (by linarith), ?_, fun i => ?_, fun i => rfl⟩
    · refine (((isClose_iff.1 hN.away).mono (fun z hz => ⟨⟨mem_univ _, fun j =>
        ht.2.le.trans (hz.2 j)⟩, hz.1⟩) le_rfl hη.le (one_mul _).le fun z _ => (one_mul _).ge).trans
          ((hfar x₀ le_rfl).mono (fun z hz l => ?_) le_rfl he.le (one_mul _).le
            fun z hz => ?_) fun z _ => ?_).mono subset_rfl le_rfl (by positivity) (by linarith)
        fun z _ => (one_mul _).ge
      · have h1 := norm_sub_le_norm_sub_add_norm_sub z (a l : ℂ) (P.puncture l)
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
        show min κ (t₁ / 2) ≤ ‖z - a l‖
        linarith [hz.2 l, hN.abs_sub_le l, min_le_right κ (t₁ / 2)]
      · rw [one_mul]
        exact scale_le hx₀ (ne_of_mem_of_not_mem hx₀ hz.1).symm
      · exact inv_nonneg.2 (Real.sqrt_nonneg _)
    · refine (hend i).mono_inter (fun z hz => hz.1.2) one_le_two (by positivity) (by linarith)
        fun z hz => ?_
      have h1 : t₁ ≤ ε ^ 2 * ‖z‖ := hz.1.1
      have h2 : 2 ≤ ‖z‖ := le_of_mul_le_mul_left (by linarith [hε.2.2.2]) hμ
      have h3 := norm_sub_norm_le z (-Complex.I)
      rw [ScaledHalfPlane.scale_singleton]
      rw [norm_neg, Complex.norm_I] at h3
      linarith
  have hD : EndProblem.assembled φ Q Z a (fun _ => ε ^ 2) (D.frame, D.potential) = D := by
    have h1 (x : ℝ) (z : ℂ) : insertedCoord x ε z = (z - x) / (ε ^ 2 : ℝ) := by
      rw [insertedCoord, Complex.real_smul, Complex.ofReal_inv, mul_comm, div_eq_mul_inv]
    have h2 (x : ℝ) (z : ℂ) : insertedPoint x ε z = x + (ε ^ 2 : ℝ) * z := by
      rw [insertedPoint, Complex.real_smul]
    simp only [EndProblem.assembled, D, filled, h1, h2]
    rfl
  have key := hlevel Z (fun _ => 1) a (fun _ => ε ^ 2) φ (D.frame, D.potential)
    (fun i => ⟨(hpiece i).1, Even.zero, (hpiece i).2.1,
      (hpiece i).2.2.mono (hN₀ i) (hA₀ i) (hM₀ i)⟩) hunf
    fun j z => ⟨(hφ j z).1.trans (by linarith), (hφ j z).2⟩
  rw [hD, Finset.prod_const_one, mul_one] at key
  obtain ⟨h1, h2, h3⟩ := key hover himage
  exact ⟨h1, himage, h2, h3⟩

private theorem append_smul_append {m n : ℕ} {b : Fin m → ℝ} (hb : ∀ j, 0 < b j)
    (φ : Fin m → ℂ → Vec) (ψ : Fin n → ℂ → Vec) (j : Fin (m + n)) :
    Fin.append (fun j => (b j)⁻¹) (fun _ => (1 : ℝ)) j • Fin.append (fun j => b j • φ j) ψ j =
      Fin.append φ ψ j := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [Fin.append_left, Fin.append_left, Fin.append_left, inv_smul_smul₀ (hb j).ne']
  · rw [Fin.append_right, Fin.append_right, Fin.append_right, one_smul]

/-- **Near problems** that are regular are framed by the same equations, and have the same sign. -/
theorem exists_hasSign_of_isNearOn (hP : P.HasIndex k) (htop : top.IsCap P.radial)
    (hC : ∀ i, (C i).IsCap (r i)) (hends : P.HasEnds top C) {f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ)}
    (hQ : P.IsFramedBy fun i ξ => (f i).sum fun z ℓ => ℓ (ξ z))
    (h : P.HasSign top C (fun i ξ => (f i).sum fun z ℓ => ℓ (ξ z)) σ) (hX : P.IsMarkedBy X) :
    ∃ t₁ > 0, ∀ t ∈ Ioo (0 : ℝ) t₁, ∃ η > 0, ∀ (a : Fin P.arity → ℝ)
      (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (B : ℂ → Vec →L[ℝ] Vec) (φ : Fin P.unknowns → ℂ → Vec),
      P.IsNearOn X univ t η a F B → (∀ j, IsNearImage η (P.image j) (φ j)) →
        let R : DiscProblem := { P with puncture := a, frame := F, potential := B, image := φ }
        R.IsRegular → (∃ k', R.HasIndex k') → R.HasEnds top C →
          (∀ i, ∀ z ∈ (f i).support, z ∈ puncturedHalf a) →
            R.IsFramedBy (fun i ξ => (f i).sum fun z ℓ => ℓ (ξ z)) ∧
              R.HasSign top C (fun i ξ => (f i).sum fun z ℓ => ℓ (ξ z)) σ := by
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_hasSign_filled hP htop hC hends hQ h hX
  obtain ⟨δ₂, hδ₂, h2⟩ := htop.exists_hasSign_of_near
  obtain ⟨δ, hδ⟩ : ∃ δ, δ ∈ Ioo (0 : ℝ) (min (1 / 2) (min δ₁ δ₂)) :=
    exists_between (by positivity)
  obtain ⟨hδ0, hδ⟩ := hδ
  rw [lt_min_iff, lt_min_iff] at hδ
  obtain ⟨N, A, M, t₁, ht₁, h1⟩ := h1 δ ⟨hδ0, hδ.2.1⟩
  obtain ⟨η₂, A', M', hη₂, h2⟩ := h2 δ ⟨hδ0, hδ.2.2⟩ N A M
  refine ⟨t₁, ht₁, fun t ht => ?_⟩
  obtain ⟨η, hη, h1⟩ := h1 t ht
  refine ⟨η, hη, fun a F B φ hN hφ => ?_⟩
  intro R hreg hR hRends hf
  choose b hb hφ using hφ
  have hT (j) : b j • φ j ∈ discTargets a :=
    (discTargetSpace a).smul_mem (b j) (hR.choose_spec.2.1 j)
  obtain ⟨ε₀, hε₀, h1⟩ := h1 a F B (fun j => b j • φ j) hN
    (fun j z => ⟨(hφ j z).1, fun h3 => smul_eq_zero_of_right (b j) ((hφ j z).2 h3)⟩)
    (hR.imp fun k' h3 => HasIndex.of_image (P := R) h3 hT) (by
      obtain ⟨ρ, hρ, h3⟩ := hRends.image_eq_zero
      exact ⟨hRends.contDiffOn_frame, hRends.totallyReal, hRends.top, hRends.hasEnd, ρ, hρ,
        fun j z hz => smul_eq_zero_of_right (b j) (h3 j z hz)⟩)
  have key : ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      let D := R.filled top (fun i ξ => (f i).sum fun z ℓ => ℓ (ξ z)) (fun i => (C i).toProblem) ε
      D.IsComparable top P.radial ∧ D.HasSign top P.radial σ ∧ D.IsPiece N A' M' δ := by
    intro ε hε D
    obtain ⟨h3, h4, h5, h6⟩ := h1 ε hε
    obtain ⟨-, -, -, g, -, -, -, -, -, -, -, -, hg, -⟩ := id h6
    have h7 := h2 _ σ g g (Fin.append (fun j => (b j)⁻¹) fun _ => 1) h3 h4 h6 h5
      (fun j => Fin.addCases (fun j => by simpa using hb j) (fun j => by simp) j) hg fun i z => by
        rw [sub_self, norm_zero]
        positivity
    have h8 := congrArg₂ (fun φ q => (⟨D.frame, D.potential, D.unknowns, φ, D.equations, q⟩ :
      EndProblem)) (funext (append_smul_append hb φ fun j z => let x := finSigmaFinEquiv.symm j
        (ε ^ 2)⁻¹ • (C x.1).toProblem.image x.2 (insertedCoord (a x.1) ε z)))
          (funext₂ fun i ξ => (hg i ξ).symm)
    have h9 : D.IsPiece N A' M' δ ∧ D.IsComparable top P.radial ∧ D.HasSign top P.radial σ :=
      (show _ = D from h8) ▸ h7
    exact ⟨h9.2.1, h9.2.2, h9.1⟩
  obtain ⟨k', hR⟩ := hR
  exact ⟨IsFramedBy.of_filled hR htop hC hRends hreg hf ⟨hδ0, hδ.1⟩
    ⟨ε₀, hε₀, fun ε hε => ⟨(key ε hε).1.isFramed, (key ε hε).2.2⟩⟩,
      (hasSign_iff_filled _ _).2 ⟨ε₀, hε₀, fun ε hε => (key ε hε).2.1⟩⟩

end KnotContact.DiscProblem

end
