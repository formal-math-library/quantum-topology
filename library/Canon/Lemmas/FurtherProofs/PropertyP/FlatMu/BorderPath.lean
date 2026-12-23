/-
Problems with conditions which are joined by a segment have the same sign.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Held.RelativeSign

/-!
# Segments of conditions

## Main result

* `FurtherProofs.PropertyP.relSign_border_eq_one`: two problems with conditions have the same
  sign.
-/

open Function Set Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E F V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {D : E →L[ℝ] F} {l l' : E →L[ℝ] V} {m m' : W →L[ℝ] V} {B : V →L[ℝ] V}
  {C : W →L[ℝ] W}

theorem isInvertible_of_det_ne_zero [FiniteDimensional ℝ V] (h : LinearMap.det B.toLinearMap ≠ 0) :
    B.IsInvertible :=
  ⟨(LinearEquiv.ofIsUnitDet (f := B.toLinearMap) (v := Module.finBasis ℝ V)
    (v' := Module.finBasis ℝ V)
    (by simpa [LinearMap.det_toMatrix] using h)).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun x => rfl⟩

/-- Changes of a further part of finite dimension which preserve the orientation. -/
theorem relSign_id_prodMap (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ V] (hB : 0 < LinearMap.det B.toLinearMap) :
    ((ContinuousLinearMap.id ℝ X).prodMap B).IsInvertible ∧
      (ContinuousLinearMap.id ℝ X).prodMap B - .id ℝ (X × V) ∈ approximable (X × V) (X × V) ∧
      relSign (.id ℝ (X × V)) ((ContinuousLinearMap.id ℝ X).prodMap B) = 1 := by
  have hX : (.id ℝ X : X →L[ℝ] X).IsInvertible := ⟨.refl ℝ X, rfl⟩
  have hV : (.id ℝ V : V →L[ℝ] V).IsInvertible := ⟨.refl ℝ V, rfl⟩
  have hBi := isInvertible_of_det_ne_zero hB.ne'
  have h0 : B - .id ℝ V ∈ approximable V V :=
    mem_approximable_of_finiteDimensional _ (.inl inferInstance)
  have h1 := relSign_prodMap hX hX (by rw [sub_self]; exact zero_mem _) hV hBi h0
  have h2 : (ContinuousLinearMap.id ℝ X).prodMap (.id ℝ V) = .id ℝ (X × V) := by ext <;> simp
  rw [relSign_self, one_mul, relSign_id_eq hBi, h2, sign_pos hB] at h1
  refine ⟨hX.prodMap hBi, ?_, h1⟩
  have h3 := prodMap_mem_approximable (zero_mem (approximable X X)) h0
  convert h3 using 1
  ext <;> simp

section Change

variable [CompleteSpace E] [CompleteSpace F] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- Conditions which are injective on the kernel are an isomorphism for reasons of dimension. -/
theorem isInvertible_border_of_injective (hD : Surjective D)
    (hdim : finrank ℝ V ≤ finrank ℝ D.ker + finrank ℝ W)
    (hinj : ∀ x w, D x = 0 → l x + m w = 0 → x = 0 ∧ w = 0) : (border D l m).IsInvertible := by
  have := FiniteDimensional.complete ℝ V
  have := FiniteDimensional.complete ℝ W
  let L : D.ker × W →ₗ[ℝ] V := (l.toLinearMap ∘ₗ D.ker.subtype).coprod m.toLinearMap
  have hL : Injective L := (injective_iff_map_eq_zero L).2 fun y hy => by
    obtain ⟨h1, h2⟩ := hinj y.1 y.2 y.1.2 hy
    exact Prod.ext (Subtype.ext h1) h2
  have h1 : FiniteDimensional ℝ (D.ker × W) := Module.Finite.of_injective L hL
  have h2 : FiniteDimensional ℝ D.ker :=
    Module.Finite.of_surjective (LinearMap.fst ℝ D.ker W) LinearMap.fst_surjective
  have h3 : finrank ℝ (D.ker × W) = finrank ℝ V :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hL)
      (hdim.trans_eq Module.finrank_prod.symm)
  refine isInvertible_border_iff.2 ⟨hD, hinj, fun v => ?_⟩
  obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h3).1 hL v
  exact ⟨y.1, y.2, y.1.2, hy⟩

/-- **Two problems with conditions have the same sign** if their conditions are joined by a segment
of injective ones, up to changes of the values and of the unknowns which preserve orientations. -/
theorem relSign_border_eq_one (hD : Surjective D)
    (hdim : finrank ℝ V ≤ finrank ℝ D.ker + finrank ℝ W) (hB : 0 < LinearMap.det B.toLinearMap)
    (hC : 0 < LinearMap.det C.toLinearMap) (hinj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x w, D x = 0 →
      (1 - t) • B (l x + m w) + t • (l' x + m' (C w)) = 0 → x = 0 ∧ w = 0) :
    (border D l m).IsInvertible ∧ (border D l' m').IsInvertible ∧
      relSign (border D l m) (border D l' m') = 1 := by
  have hBi := isInvertible_of_det_ne_zero hB.ne'
  have hCi := isInvertible_of_det_ne_zero hC.ne'
  let T : ℝ → E × W →L[ℝ] F × V := fun t => border D (B ∘L l + t • (l' - B ∘L l))
    (B ∘L m + t • (m' ∘L C - B ∘L m))
  have h0 : (border D l m).IsInvertible := isInvertible_border_of_injective hD hdim fun x w hx hw =>
    hinj 0 (by simp) x w hx (by simp [hw])
  have h1 : (border D l' m').IsInvertible :=
    isInvertible_border_of_injective hD hdim fun x w hx hw => by
    obtain ⟨w', rfl⟩ := hCi.bijective.2 w
    obtain ⟨h2, h3⟩ := hinj 1 (by simp) x w' hx (by simp [hw])
    exact ⟨h2, by rw [h3, map_zero]⟩
  have hT : ∀ t ∈ Icc (0 : ℝ) 1, (T t).IsInvertible := fun t ht =>
    isInvertible_border_of_injective hD hdim fun x w hx hw => hinj t ht x w hx (by
      rw [← hw]
      simp
      module)
  have happ : ∀ (k k' : E →L[ℝ] V) (n n' : W →L[ℝ] V),
      border D k' n' - border D k n ∈ approximable (E × W) (F × V) := fun k k' n n' =>
    border_sub_mem_approximable (by rw [sub_self]; exact zero_mem _) k k' n n'
  have hc : Continuous T := by
    simpa using continuous_border_segment D 0 (B ∘L l) (l' - B ∘L l) (B ∘L m) (m' ∘L C - B ∘L m)
  have h2 : T 0 = ContinuousLinearMap.prodMap (.id ℝ F) B ∘L border D l m := by
    ext <;> simp [T]
  have h3 : T 1 = border D l' m' ∘L ContinuousLinearMap.prodMap (.id ℝ E) C := by
    ext <;> simp [T]
  have h4 : relSign (border D l m) (T 0) = 1 := by
    obtain ⟨e1, e2, e3⟩ := relSign_id_prodMap F hB
    have e4 := relSign_comp_right (S := .id ℝ (F × V)) ⟨.refl ℝ (F × V), rfl⟩ e1 e2 h0
    rwa [ContinuousLinearMap.id_comp, ← h2, e3] at e4
  have h5 : relSign (border D l' m') (T 1) = 1 := by
    obtain ⟨-, -, e3⟩ := relSign_id_prodMap E hC
    have e4 := relSign_comp_left h1 (.id ℝ _) (ContinuousLinearMap.prodMap (.id ℝ E) C)
    rwa [ContinuousLinearMap.comp_id, ← h3, e3] at e4
  have h6 := relSign_eq_one_of_path hc.continuousOn hT fun t _ => happ _ _ _ _
  have h7 := hT 0 (left_mem_Icc.2 zero_le_one)
  have h8 := hT 1 (right_mem_Icc.2 zero_le_one)
  refine ⟨h0, h1, ?_⟩
  rw [← relSign_mul_relSign h0 h8 h1 (happ _ _ _ _) (happ _ _ _ _),
    ← relSign_mul_relSign h0 h7 h8 (happ _ _ _ _) (happ _ _ _ _), h4, h6,
    ← relSign_comm h1 h8 (happ _ _ _ _), h5]
  rfl

end Change

end FurtherProofs.PropertyP
