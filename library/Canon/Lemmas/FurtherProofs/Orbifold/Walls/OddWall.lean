/-
The parity of the inside of a wall in an isomorphic bundle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.NestedParts
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.LevelNeck
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.OddInside

/-!
# Odd insides of walls in isomorphic bundles

A wall is a neck in each isomorphic bundle.  So the parity of the indices inside of the wall may be
found there.

## Main result

* `FurtherProofs.Orbifold.Wall.exists_isLevelNeck_of_isCovered`
-/

open scoped Manifold Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot.Join (lateEnd)
open OrbifoldSpace Bordism SliceType

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r δ : ℝ} {J : FloerSlice}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M' : Type} [TopologicalSpace M']
  [OrbifoldSpace I M'] {T' : MetricFrame I M' 4} {F' : QuaternionBundle T'}
  {i : OpenPartialHomeomorph M' M} {U : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **The inside of a wall in an isomorphic bundle.**  The wall and its inside lie in another
four-orbifold as well, where the wall is a neck.  If the part inside of the neck is odd, then all
indices inside of the wall are odd. -/
theorem Wall.exists_isLevelNeck_of_isCovered (w : Wall F J.datum r) (hr : 0 ≤ r) (hJ : J.IsEven)
    (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (hi : T'.IsPositive T i)
    (hU : ∀ x p q, U x (p * q) = U x p * U x q) (hF : F'.IsCovered F.toMetricBundle i U)
    (hδ : 0 < δ) (hδr : δ ≤ r + 4) {φ : M' → ℝ} (hφ : Continuous φ)
    (hφi : ∀ x, φ x < 1 → x ∈ i.source ∧ w.place (i x) = δ * φ x)
    (hw : ∀ y, w.place y < δ → y ∈ i.target ∧ w.place y = δ * φ (i.symm y)) :
    ∃ (c : OpenPartialHomeomorph (ℝ × J.Space) M') (n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      IsLevelNeck F' J c n φ ∧
        ∀ {A : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => J)} {a S},
          A.IsPart F' {x | φ x < 0} (Sum.rec (fun k => k.elim) fun k => k.elim)
            (Sum.rec (fun k => k.elim) fun _ => lateEnd c)
            (Sum.rec (fun k => k.elim) fun k => k.elim)
            (Sum.rec (fun k => k.elim) fun _ p => n (-(1 + p.1)⁻¹, p.2)) a S → A.HasParity 1 →
          ∀ {X : WallPart (fun _ : Unit => w) fun _ => 1} {V : Family X.bundle Unit} {b : ℝ},
            X.IsComplete V b → V.HasDimensionsAlong X.ends ⊤ 1 := by
  obtain ⟨c, hc, hcv⟩ := w.exists_isLevelNeck hδ hδr
  have h0 {y : M} (hy : y ∈ c.target) : y ∈ i.target ∧ φ (i.symm y) = w.place y / δ := by
    obtain ⟨h1, h2⟩ := hw y ((div_lt_one hδ).1 (hc.mem_Ioo hy).2)
    exact ⟨h1, by rw [h2, mul_div_cancel_left₀ _ hδ.ne']⟩
  have h1 := hc.trans (F' := F') (ψ := φ) hi.symm
    (fun x p q => (U (i.symm x)).injective (by simp [hU])) hF.symm (fun y hy => (h0 hy).1) hφ
    (fun y hy => (h0 hy).2) fun x hx => by
      obtain ⟨h1, h2⟩ := hφi x hx.2
      refine ⟨i x, hc.mem_target _ ?_, i.left_inv h1⟩
      show w.place (i x) / δ ∈ Ioo (-1) 1
      rwa [h2, mul_div_cancel_left₀ _ hδ.ne']
  refine ⟨_, _, h1, fun {A a S} hA hA1 {X V b} hV => ?_⟩
  have h2 := hA.trans hi hU hF fun x hx => (hφi x (lt_trans hx one_pos)).1
  have h3 : i '' {x | φ x < 0} = {x | w.place x < 0} := by
    ext y
    refine ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, hx, rfl⟩
      show w.place (i x) < 0
      rw [(hφi x (lt_trans hx one_pos)).2]
      exact mul_neg_of_pos_of_neg hδ hx
    · obtain ⟨h3, h4⟩ := hw y (lt_trans hy hδ)
      refine ⟨i.symm y, ?_, i.right_inv h3⟩
      exact (pos_iff_neg_of_mul_neg (h4 ▸ hy)).1 hδ
  rw [h3] at h2
  refine hV.hasDimensionsAlong_one hr hM h2 hδ (fun q hq => ?_) (fun q => ?_) hJ
    (by rwa [zero_add])
  · have h4 : (1 + q.1)⁻¹ ∈ Ioo 0 1 :=
      ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩
    refine (i.right_inv (h0 (c.map_source (hc.source_eq.ge ⟨⟨?_, ?_⟩, trivial⟩))).1).trans
      ((hcv _).trans (congrArg (fun t => w.map (t, q.2)) (mul_neg _ _)))
    exacts [neg_lt_neg h4.2, (neg_neg_of_pos h4.1).trans one_pos]
  · exact LinearIsometryEquiv.symm_trans_self _

end FurtherProofs.Orbifold
