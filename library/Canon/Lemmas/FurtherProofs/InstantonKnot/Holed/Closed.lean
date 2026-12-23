/-
The product of a closed surface and a torus, with a neck of any length.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Halves

/-!
# Closed products with a neck

Two surfaces with a hole make up a closed surface.  Bundles over their products with the torus which
consist of the same line make up a bundle over the closed product, which consists of the line, too.
The metric has a neck of any length.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.consistsOf_of_isIdentification`: a bundle consists
  of a line if its two halves do so.
* `FurtherProofs.InstantonKnot.IsJoined.exists_joinsEnds_of_consistsOf`: the closed product.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Metric TopologicalSpace
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Halves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] {m n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I₁ L n}
  {T'' : MetricFrame I₂ R n} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {P : M → Matrix (Fin m) (Fin m) ℂ}
  {P' : L → Matrix (Fin m) (Fin m) ℂ} {P'' : R → Matrix (Fin m) (Fin m) ℂ}
  {j : OpenPartialHomeomorph L M} {j' : OpenPartialHomeomorph R M}

/-- **A bundle consists of a line** if its two halves do so. -/
theorem QuaternionBundle.consistsOf_of_isIdentification (hP : IsLineField I P)
    (hj : F'.toMetricBundle.IsIdentification F.toMetricBundle j) (hF' : F'.ConsistsOf P')
    (h : ∀ x ∈ j.source, P (j x) = P' x)
    (hj' : F''.toMetricBundle.IsIdentification F.toMetricBundle j') (hF'' : F''.ConsistsOf P'')
    (h' : ∀ x ∈ j'.source, P (j' x) = P'' x) (hM : j.target ∪ j'.target = univ) :
    F.ConsistsOf P := by
  have key {u : M → ℍ[ℝ]} {u' : L → ℍ[ℝ]} {u'' : R → ℍ[ℝ]} (h1 : F'.IsSmooth u')
      (h2 : ∀ x ∈ j.source, u (j x) = u' x) (h3 : F''.IsSmooth u'')
      (h4 : ∀ x ∈ j'.source, u (j' x) = u'' x) : F.IsSmooth u := by
    refine MetricBundle.isSmooth_iff.2 fun y => ?_
    rcases hM.ge (mem_univ y) with hy | hy
    · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨_, j.map_target hy, j.right_inv hy⟩
      exact (hj.isSmoothAt_comp_iff hx).1 ((h1.isSmoothAt x).congr_of_eventuallyEq
        (Filter.mem_of_superset (j.open_source.mem_nhds hx) h2))
    · obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j'.source, j' x = y := ⟨_, j'.map_target hy, j'.right_inv hy⟩
      exact (hj'.isSmoothAt_comp_iff hx).1 ((h3.isSmoothAt x).congr_of_eventuallyEq
        (Filter.mem_of_superset (j'.open_source.mem_nhds hx) h4))
  exact ⟨hP.exists_projectsOnto, fun _ _ _ => rfl,
    key hF'.isSmooth_I (fun _ _ => rfl) hF''.isSmooth_I fun _ _ => rfl, fun a =>
      key (hF'.isSmooth_vector a) (fun x hx => by rw [h x hx]) (hF''.isSmooth_vector a)
        fun x hx => by rw [h' x hx]⟩

end Halves

variable {g : FlatTorus 2 → Matrix (Fin 2) (Fin 2) ℂ} {X Y : Type} [TopologicalSpace X]
  [ChartedSpace ℂ X] [RiemannSurface X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  {m n : ℕ} {c : BoundaryCoordinates X m} {i : Fin m} {d : BoundaryCoordinates Y n} {j : Fin n}
  {r : ℝ} {κ κ' : Type*} {N : κ → SliceDatum ((𝓡 1).prod (𝓡 2))}
  {N' : κ' → SliceDatum ((𝓡 1).prod (𝓡 2))} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B]
  [ChartedSpace H B] [IsManifold I ∞ B] {S : HoledMetric c i r 1} {S' : HoledMetric d j r (-1)}
  {a : holedSurface c i → B} {a' : holedSurface d j → B} {γ : ℝ × FlatTorus 1 → B}
  {hg : IsLineField (𝓡 2) g} {P : B × FlatTorus 2 → Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ}
  {T' : MetricFrame (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface c i × FlatTorus 2) 4}
  {F' : QuaternionBundle T'}
  {W' : F'.Ends (Sum.elim (fun _ : Unit => lineSlice hg) N) (Sum.elim (fun _ => 1) ε)}
  {T'' : MetricFrame (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface d j × FlatTorus 2) 4}
  {F'' : QuaternionBundle T''}
  {W'' : F''.Ends (Sum.elim (fun _ : Unit => lineSlice hg) N') (Sum.elim (fun _ => -1) ε')}
  {s : holedSurface c i × FlatTorus 2 → ℝ} {s' : holedSurface d j × FlatTorus 2 → ℝ} {ℓ : ℝ}

/-- **The closed product** with a neck of any length: its bundle consists of the line `P` if the
bundles of the halves do so. -/
theorem IsJoined.exists_joinsEnds_of_consistsOf [CompleteSpace E]
    (h : IsJoined I (fun _ : Unit => S.toEnd (one_mul 1)) (fun _ => S'.toEnd (by norm_num))
      (fun _ => .refl (FlatTorus 1)) a a' fun _ => γ)
    (hP : IsLineField (I.prod (𝓡 2)) P)
    (hneck : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ y q,
      P (γ (t, y), q) = tensorLine (.single (0 : Fin 2) 0 1) (g q))
    (hT' : T'.frame = (S.frame.prod squareTorus).frame)
    (hF' : F'.ConsistsOf fun p => P (a p.1, p.2))
    (hW' : ∀ t y q, 0 < t → (W'.endAt (.inl ())).map (t, y, q) = (S.map (t, y), q))
    (hT'' : T''.frame = (S'.frame.prod squareTorus).frame)
    (hF'' : F''.ConsistsOf fun p => P (a' p.1, p.2))
    (hW'' : ∀ t y q, t < 0 → (W''.endAt (.inl ())).map (t, y, q) = (S'.map (t, y), q))
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s)
    (hs' : IsEndTime (fun k => (W''.toEnd (.inl k)).toEnd) s') (hℓ : 0 < ℓ) :
    ∃ (T₃ : MetricFrame I B 2) (T : MetricFrame (I.prod (𝓡 2)) (B × FlatTorus 2) 4)
      (F : QuaternionBundle T) (X : LongNeck T' s T'' s' T ℓ), X.JoinsEnds F W' W'' ∧
        F.ConsistsOf P ∧ T.frame = (T₃.prod squareTorus).frame ∧
        T₃.HasNeck (unitTorus 1) γ (2 * ℓ + 6) ∧
        (∀ p, p.1 ∉ S.map '' {p | 0 < p.1} → p ∈ X.left.source ∧ X.left p = (a p.1, p.2)) ∧
        (∀ p, p.1 ∉ S'.map '' {p | p.1 < 0} → p ∈ X.right.source ∧ X.right p = (a' p.1, p.2)) ∧
        ∀ κ₁ κ₂, T'.HasPlaneFactor κ₁ → T''.HasPlaneFactor κ₂ → ∃ κ, T.HasPlaneFactor κ := by
  have : Nonempty (holedSurface c i) := ⟨S.map (0, 0)⟩
  have : Nonempty (holedSurface d j) := ⟨S'.map (0, 0)⟩
  obtain ⟨T₃, T, F, X, hX, hT, hn, hl, hr, hl', hr', hκ⟩ := h.exists_joinsEnds_prod
    (K := fun _ => lineSlice hg) (W' := W') (W'' := W'') (fun _ => rfl) hT' hT''
    (fun _ => .refl (FlatTorus 1 × FlatTorus 2)) (fun _ t y ht => hW' t y.1 y.2 ht)
    (fun _ t y ht => hW'' t y.1 y.2 ht) hs hs' hℓ
  have hS : (S.toEnd (one_mul 1)).map.target = S.map '' {p | 0 < p.1} := by
    rw [← OpenPartialHomeomorph.image_source_eq_target]
    refine congrArg (S.map '' ·) (ext fun p => ?_)
    rw [(S.toEnd (one_mul 1)).mem_source_map]
    exact iff_of_eq (congrArg (0 < ·) (one_mul p.1))
  have hS' : (S'.toEnd (by norm_num)).map.target = S'.map '' {p | p.1 < 0} := by
    rw [← OpenPartialHomeomorph.image_source_eq_target]
    refine congrArg (S'.map '' ·) (ext fun p => ?_)
    rw [(S'.toEnd (by norm_num)).mem_source_map]
    show 0 < (-1 : ℝ) * p.1 ↔ p.1 < 0
    simp
  simp only [iUnion_const, hS, hS'] at hl hr
  refine ⟨T₃, T, F, X, hX, ?_, hT, hn (), hl, hr, hκ⟩
  refine QuaternionBundle.consistsOf_of_isIdentification hP hX.isIdentification_left hF' ?_
    hX.isIdentification_right hF'' ?_ ?_
  · rintro ⟨x, q⟩ hp
    by_cases hx : x ∈ S.map '' {p | 0 < p.1}
    · obtain ⟨⟨t, y⟩, ht : 0 < t, rfl⟩ := hx
      have h1 := hs.apply_map_sign_mul () ht (y, q)
      have h2 : (W'.toEnd (.inl ())).toEnd.sign = 1 := rfl
      rw [h2, one_mul] at h1
      rw [X.isNeckHalf_left.source_eq, mem_ofPred_eq, ← hW' t y q ht] at hp
      obtain ⟨u, hu, h3⟩ := hl' () t ⟨ht, by
        linarith [(PropertyP.lateTime_lt_iff (by positivity)).1 (h1.symm.trans_lt hp)]⟩ (y, q)
      obtain ⟨h4, h5⟩ := h.left_map () ht y
      have h6 : (S.toEnd (one_mul 1)).sign = 1 := rfl
      rw [h6, one_mul, one_mul] at h5
      exact (congrArg P ((congrArg X.left (hW' t y q ht)).symm.trans h3)).trans
        ((hneck u hu y q).trans ((congrArg (fun b => P (b, q)) h5).trans
          (hneck _ (abs_lt.1 h4) y q)).symm)
    · exact congrArg P (hl _ hx).2
  · rintro ⟨x, q⟩ hp
    by_cases hx : x ∈ S'.map '' {p | p.1 < 0}
    · obtain ⟨⟨t, y⟩, ht : t < 0, rfl⟩ := hx
      obtain ⟨t, rfl⟩ : ∃ u, t = -u := ⟨-t, (neg_neg t).symm⟩
      have ht' : 0 < t := neg_lt_zero.1 ht
      have h1 := hs'.apply_map_sign_mul () ht' (y, q)
      have h2 : (W''.toEnd (.inl ())).toEnd.sign = -1 := rfl
      rw [h2, neg_one_mul] at h1
      rw [X.isNeckHalf_right.source_eq, mem_ofPred_eq, ← hW'' (-t) y q ht] at hp
      obtain ⟨u, hu, h3⟩ := hr' () t ⟨ht', by
        linarith [(PropertyP.lateTime_lt_iff (by positivity)).1 (h1.symm.trans_lt hp)]⟩ (y, q)
      obtain ⟨h4, h5⟩ := h.symm.left_map () ht' y
      have h6 : a' (S'.map (-t, y)) = γ (1 / (1 + t), y) :=
        (congrArg (fun v => a' (S'.map (v, y))) (neg_one_mul t).symm).trans
          (h5.trans (congrArg (fun v => γ (v, y)) (neg_mul_neg 1 _ |>.trans (one_mul _))))
      rw [abs_neg] at h4
      exact (congrArg P ((congrArg X.right (hW'' (-t) y q ht)).symm.trans h3)).trans
        ((hneck u hu y q).trans ((congrArg (fun b => P (b, q)) h6).trans
          (hneck _ (abs_lt.1 h4) y q)).symm)
    · exact congrArg P (hr _ hx).2
  · rw [X.isNeckHalf_left.target_eq, X.isNeckHalf_right.target_eq]
    refine eq_univ_of_forall fun x => ?_
    rcases lt_or_ge (X.time x) ℓ with hx | hx
    · exact Or.inl hx
    · exact Or.inr (show -X.time x < ℓ by linarith)

end FurtherProofs.InstantonKnot
