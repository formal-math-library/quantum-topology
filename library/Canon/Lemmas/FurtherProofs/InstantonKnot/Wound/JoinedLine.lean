/-
The bundle of a line on a closed manifold which is made up of two bent cylinders.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.CircleTurn
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wound.Joined
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wound.Line

/-!
# Closed manifolds made up of two bent cylinders

A closed manifold `M` is a cylinder over the slice `N` which is wound round a circle.  The bundle of
a complex line over `M` is then that of two bent cylinders which are joined at both ends, up to a
phase `c` of the line.  The metric is the same, too, if it is that of the cylinder.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsLineBy.exists_joinsEnds`: the joined manifold.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {N : FloerSlice} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [Nonempty M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}
  {n : ℕ} {P : M → Matrix (Fin n) (Fin n) ℂ} {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {U₀ : N.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {φ : ℝ × N.Space → M}

/-- **The bundle of a line over a wound cylinder** is that of two bent cylinders. -/
theorem QuaternionBundle.IsLineBy.exists_joinsEnds (hF : F.IsLineBy P V) (hφ : IsWinding φ 1)
    (hφ' : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) I ∞ φ)
    (hN : N.bundle.IsLineBy (fun y => P (φ (0, y))) U₀) :
    ∃ (c : N.Space → Circle) (hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y => (c y : ℂ)),
      ∀ {K : FloerSlice} {e : SliceIso K N} (he : e.HasSign false) (_ : e.IsIsometric)
        (he' : (e.trans (SliceIso.phase hN hc)).HasSign false),
        ∃ (m : (e.coevaluation he).toBordism.Model)
          (m' : ((e.trans (SliceIso.phase hN hc)).evaluation he').toBordism.Model)
          (W : m.bundle.Ends
            (Sum.elim (fun k => (Sum.elim (fun _ : Unit => N) (fun _ : Unit => K) k).datum)
              fun i => (Sum.elim noSlice noSlice i).datum) (Sum.elim (fun _ => 1) fun _ => -1))
          (W' : m'.bundle.Ends
            (Sum.elim (fun k => (Sum.elim (fun _ : Unit => N) (fun _ : Unit => K) k).datum)
              fun i => (Sum.elim noSlice noSlice i).datum) (Sum.elim (fun _ => -1) fun _ => 1)),
          W.IsReindexed m.ends (Equiv.sumComm _ _) ∧ W'.IsReindexed m'.ends (Equiv.refl _) ∧
            ∀ r s s', 0 < r → IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) s →
              IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s' →
                ∃ (T₁ : MetricFrame I M 4) (F₁ : QuaternionBundle T₁)
                  (X : LongNeck m.frame s m'.frame s' T₁ r), X.JoinsEnds F₁ W W' ∧
                  (∀ t (y : N.Space), 0 < t → X.left ((W.endAt (.inl (.inl ()))).map (t, y)) =
                    φ ((4 * r + 16)⁻¹ * (t + 1), y)) ∧
                  (∀ t (y : K.Space), 0 < t → X.left ((W.endAt (.inl (.inr ()))).map (t, y)) =
                    φ (-((4 * r + 16)⁻¹ * (t + 1)), e.map y)) ∧
                  ∀ ⦃T' : MetricFrame I M 4⦄ ⦃F' : QuaternionBundle T'⦄,
                    F.IsCovered F'.toMetricBundle (.refl M) (fun _ => .refl ℝ ℍ[ℝ]) →
                    (∀ p, ∃ i : OpenPartialHomeomorph (ℝ × N.Space) M, p ∈ i.source ∧
                      EqOn (fun p => φ ((4 * r + 16)⁻¹ * p.1, p.2)) i i.source ∧
                        N.frame.cylinder.IsIsometry T' i) →
                    T'.IsIsometry T₁ (.refl M) ∧
                      ∃ V', F'.IsEquivalence F₁ (.refl M) V' univ := by
  obtain ⟨c, hc, h1⟩ := hF.exists_isWound hφ hφ'.contMDiff hN
  refine ⟨c, hc, fun he he₁ he' => ?_⟩
  obtain ⟨m, m', W, W', hW, hW', h2⟩ := SliceIso.exists_joinsEnds he he₁
    (α := SliceIso.phase hN hc) (fun _ => rfl) he' hφ hφ'
  refine ⟨m, m', W, W', hW, hW', fun r s s' hr hs hs' => ?_⟩
  obtain ⟨T₁, F₁, X, U, hX, hX', hX'', h3⟩ := h2 r s s' hr hs hs'
  refine ⟨T₁, F₁, X, hX, hX', hX'', fun T' F' hF' hi => ?_⟩
  obtain ⟨U', h4⟩ := h1 (by linarith : 0 < 4 * r + 16) hF' hi
  obtain ⟨j, V', hj, -, h5, h6⟩ := h4.exists_isEquivalence h3
  have h7 (x : M) : j x = x := by
    obtain ⟨p, rfl⟩ := h4.surjective x
    exact hj p
  obtain rfl : j = .refl M := OpenPartialHomeomorph.ext _ _ h7
    (fun x => (congrArg j.symm (h7 x)).symm.trans (h6.symm_apply_apply x)) h6.source_eq
  exact ⟨h5, V', h6⟩

end FurtherProofs.InstantonKnot
