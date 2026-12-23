/-
Regular paths between data on orbifolds with ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.RegularPaths
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.RegularDatum

/-!
# Regular paths between regular data

Two regular data on a four-dimensional orbifold with ends, which commute with automorphisms of the
bundle, are joined by a regular path of such data.

## Main results

* `FurtherProofs.Orbifold.ModTwoSlice.exists_late`: late perturbations.
* `FurtherProofs.Orbifold.ModTwoSlice.exists_regularPath`: regular paths.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.ModTwoSlice

variable {κ : Type} {N : κ → ModTwoSlice}
  {G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {ε : κ → ℝ} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {W : F.Ends (fun k => (N k).datum) ε} {C : Set M}

/-- **Late perturbations** with the terms of the slices on the ends.  They lie in all sets which
contain the ends far out, and they are given slice by slice. -/
theorem exists_late [Finite κ] [SigmaCompactSpace M]
    (hG : ∀ k, (N k).datum.IsUniformGroup (G k)) {R : ℝ} (hR : 1 < R) : ∃ Q : Perturbation F,
      (∀ x ∈ Q.support, R ≤ W.time x) ∧ Q.IsLocalOver W.time ∧ W.IsLate Q.toFun R ∧
        (∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun (R + 1)) ∧
          (∀ S, {x | R ≤ W.time x} ⊆ S → Q.IsWithin S) ∧ W.IsSlicewise G Q.toFun := by
  obtain ⟨Q, hQR, hQl, hQ, hQ', hQw, -⟩ := W.exists_isLate_isSmoothTerm (one_pos.trans hR)
  have h1 : Q.IsWithin {x | R ≤ W.time x} := ⟨hQR, fun {f g} hfg x hx => hQl f g x fun y hy =>
    hfg (hx.trans_eq hy.symm)⟩
  obtain ⟨Q', h2, h3, h4, h5⟩ := h1.exists_forall_isWithin
    (isClosed_le continuous_const W.isEndSystem.contMDiff.continuous)
  refine ⟨Q', h2 ▸ hQR, fun f g x hfg => ?_, ⟨fun hA hx => ?_, fun k A B x hA hB hx hAB => ?_⟩,
    fun k A hA t y ht => ?_, h5, QuaternionBundle.Ends.isSlicewise_of_isWeightedTerm
      (fun _ hx => Q'.eq_zero fun h => ?_) (fun k => (hQw k).imp fun φ hφ A hA t ht y => ?_)
      fun k u hu c h => (hG k).keeps h hu⟩
  · rw [h3, h3]
    exact indicator_eq_indicator .rfl (hQl _ _ x fun y hy => indicator_eq_indicator .rfl (hfg y hy))
  · exact (congrFun (h4 _ hA) _).trans (hQ.eq_zero hA hx)
  · exact (congrFun (h4 _ hA) _).trans ((hQ.eq_of_slice k hA hB hx hAB).trans
      (congrFun (h4 _ hB) _).symm)
  · exact (congrFun (h4 _ hA) _).trans (hQ' k A hA t y ht)
  · exact ((one_pos.trans hR).trans_le (hQR _ (h2 ▸ h))).not_ge hx
  · exact (congrFun (h4 _ hA) _).trans (hφ A hA t ht y)

/-- **Regular data are joined by regular paths.**  They stay in each set `𝒮` which contains the
straight paths and does not change under terms which are given slice by slice. -/
theorem exists_regularPath [Finite κ] [SigmaCompactSpace M]
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ k, (N k).datum.IsSymmetryGroup (G k) ∧
      (N k).datum.IsDetected (G k) ∧ ∃ p, 0 < ε k * p.1 ∧ (W.endAt k).map p ∈ U)
    (hG : ∀ k, (N k).datum.IsUniformGroup (G k)) {P : ℤˣ → Family F Unit}
    (hP : ∀ i, IsRegularDatum (P i) W G C)
    {𝒮 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}
    (h𝒮 : ∀ Q : Perturbation F, W.IsSlicewise G Q.toFun → Q.IsPathClosed 𝒮)
    (h𝒮' : ∀ {g τ σ}, (g, τ) ∈ 𝒮 → W.IsSlicewise G σ → (g, σ + τ) ∈ 𝒮)
    (h𝒮₀ : ∀ {g τ τ'}, (g, τ) ∈ 𝒮 → (∀ A, F.IsConnection A → τ' A = τ A) → (g, τ') ∈ 𝒮)
    (hP𝒮 : ∀ i, ((P i).metric (), (P i).term ()) ∈ 𝒮) :
    ∃ (S : Family F (Unit × ℝ)) (P' : ℤˣ → Family F Unit), S.IsCylindrical W ∧
      S.IsRegularBelow W C univ 1 ∧
      (∀ l, (S.metric l, S.term l) ∈ F.commutingData (W.symmetries G) ∩ 𝒮) ∧
      (∀ i l, ∀ᶠ m in 𝓝 (l, ((i : ℤ) : ℝ)), S.AgreesAt m (P' i) m.1) ∧
      ∀ i, IsRegularDatum (P' i) W G C ∧ (P' i).metric () = (P i).metric () ∧
        ∀ A, F.IsConnection A → (P' i).term () A = (P i).term () A := by
  choose R₁ h1 using fun i => (hP i).exists_isIn
  obtain ⟨R, hR, hR₁⟩ : ∃ R, 1 < R ∧ ∀ i, R₁ i ≤ R :=
    ⟨max 2 (max (R₁ 1) (R₁ (-1))), one_lt_two.trans_le (le_max_left _ _), fun i => by
      rcases Int.units_eq_one_or i with rfl | rfl <;> simp⟩
  obtain ⟨Q, hQR, hQl, hQ, hQ', hQC, hQG⟩ := exists_late (W := W) hG hR
  have hQC := hQC C fun x hx => (hP 1).isRegularBelow.mem x ((one_pos.trans hR).trans_le hx)
  choose P' hP' hr hm ht using fun i => h1 i R (hR₁ i) hQR hQl hQ' hQC
  have h2 (i) : ((P' i).metric (), (P' i).term ()) ∈ 𝒮 := hm i ▸ h𝒮₀ (hP𝒮 i) (ht i)
  obtain ⟨S, hS1, hS2, hS3, hS4⟩ := Family.IsRegularBelow.exists_isPathTo hG
    (fun k => (N k).isMorse) hW hQ (hQG.mem_commutingData (fun k => (hG k).le_automorphisms)
      (fun k => (hG k).innerAutomorphisms_le) 1) (hP' (-1)) (hP' 1) (hr _) (hr _) (h𝒮 Q hQG) h𝒮'
      (h2 _) (h2 _)
  refine ⟨S, P', hS1.toIsCylindrical, hS2, fun l => ⟨(hS1.mem l).2, hS4 l⟩, ?_, fun i =>
    ⟨⟨(hP' i).toIsCylindrical, ⟨R, ((hP' i).mem ()).1⟩, ((hP' i).mem ()).2, hr i⟩, hm i, ht i⟩⟩
  exact hS3.eventually_agreesAt

end FurtherProofs.Orbifold.ModTwoSlice
