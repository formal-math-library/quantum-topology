/-
Orientations of families of operators over simply connected spaces.
-/
import Canon.Lemmas.Covering.Continuation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Padded

/-!
# Orientations exist

Near a point an invertible operator with further unknowns and equations stays invertible when its
corner moves in the family, and so orients the family.  Over a simply connected space these local
orientations are continued to one of the whole family.

## Main results

* `FurtherProofs.InstantonKnot.Orientation.nonempty`: orientations exist.
* `FurtherProofs.InstantonKnot.Orientation.eq_or_eq_neg`: they agree up to one sign.
-/

open Filter Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

section

variable {E F U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The operator `S` with another corner. -/
def withCorner (S : E × U →L[ℝ] F × W) (T : E →L[ℝ] F) : E × U →L[ℝ] F × W :=
  S + .inl ℝ F W ∘L (T - corner S) ∘L .fst ℝ E U

@[simp]
theorem corner_withCorner (S : E × U →L[ℝ] F × W) (T : E →L[ℝ] F) :
    corner (withCorner S T) = T := by
  ext x
  simp [withCorner]

@[simp]
theorem withCorner_corner (S : E × U →L[ℝ] F × W) : withCorner S (corner S) = S := by
  simp [withCorner]

theorem continuous_withCorner (S : E × U →L[ℝ] F × W) : Continuous (withCorner S) := by
  unfold withCorner
  fun_prop

end

namespace Orientation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {Z : Type*} [TopologicalSpace Z] {D : Z → E →L[ℝ] F}

/-- **Orientations exist** over a simply connected space. -/
theorem nonempty [SimplyConnectedSpace Z] [LocallyPathConnectedSpace Z] (hD : Continuous D)
    (h : ∀ z, ∃ (p q : ℕ) (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)),
      corner S = D z ∧ S.IsInvertible) : Nonempty (Orientation D) := by
  classical
  choose p q S hS hSi using h
  let R : ∀ i, Z → E × (Fin (p i) → ℝ) →L[ℝ] F × (Fin (q i) → ℝ) := fun i z =>
    withCorner (S i) (D z)
  have hR : ∀ i, Continuous (R i) := fun i => (continuous_withCorner _).comp hD
  have hRc : ∀ i z, corner (R i z) = D z := fun i z => corner_withCorner _ _
  have hRi : ∀ i, R i i = S i := fun i => by rw [← withCorner_corner (S i), hS]
  let U : Z → Set Z := fun i => {z | (R i z).IsInvertible}
  have hU : ∀ i, IsOpen (U i) := fun i => isOpen_iff_mem_nhds.2 fun z hz =>
    (hR i).continuousAt.eventually (ContinuousLinearMap.IsInvertible.eventually_nhds hz)
  let f : Z → Z → (m n : ℕ) → (E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)) → ℤ := fun i z m n T =>
    if corner T = D z ∧ T.IsInvertible then relSign (padded (R i z)) (padded T) else 0
  have hcompat : ∀ i j, ∀ x ∈ U i ∩ U j, ∃ g : ℤˣ, ∀ᶠ y in 𝓝 x, f j y = g • f i y := by
    rintro i j x ⟨hi, hj⟩
    have hi' : (R i x).IsInvertible := hi
    have hj' : (R j x).IsInvertible := hj
    obtain ⟨g, hg⟩ : ∃ g : ℤˣ, (g : ℤ) = relSign (padded (R j x)) (padded (R i x)) := by
      rcases relSign_eq_one_or (isInvertible_padded hj') (isInvertible_padded hi')
        (padded_sub_mem hj' hi' ((hRc j x).trans (hRc i x).symm)) with h1 | h1
      · exact ⟨1, h1.symm⟩
      · exact ⟨-1, h1.symm⟩
    refine ⟨g, ?_⟩
    filter_upwards [((hR j).prodMk (hR i)).continuousAt.eventually (eventually_relSign_padded_eq
      hj' hi' ((hRc j x).trans (hRc i x).symm)), (hU i).mem_nhds hi, (hU j).mem_nhds hj] with
      y hy hyi hyj
    have hyi' : (R i y).IsInvertible := hyi
    have hyj' : (R j y).IsInvertible := hyj
    ext m n T
    simp only [f, Pi.smul_apply, Units.smul_def, smul_eq_mul]
    split_ifs with hT
    · rw [hg, ← hy ((hRc j y).trans (hRc i y).symm), relSign_mul_relSign (isInvertible_padded hyj')
        (isInvertible_padded hyi') (isInvertible_padded hT.2)
        (padded_sub_mem hyj' hyi' ((hRc j y).trans (hRc i y).symm))
        (padded_sub_mem hyi' hT.2 ((hRc i y).trans hT.1.symm))]
    · rw [mul_zero]
  have hrigid : ∀ i, ∀ x ∈ U i, ∀ g : ℤˣ, (∀ᶠ y in 𝓝 x, g • f i y = f i y) → g = 1 := by
    intro i x hx g hg
    have h1 := congrFun (congrFun (congrFun hg.self_of_nhds (p i)) (q i)) (R i x)
    simpa [f, hRc, show (R i x).IsInvertible from hx, Units.smul_def] using h1
  have hz : ∀ z, (R z z).IsInvertible := fun z => by
    rw [hRi]
    exact hSi z
  obtain ⟨dev, hdev⟩ := exists_forall_eventually_eq_smul hU (fun z => ⟨z, hz z⟩) hcompat hrigid
  choose g hg using fun z => hdev z z (hz z)
  have hdev : ∀ {z y} (_ : dev y = g z • f z y) {m n} {T : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)},
      corner T = D y → T.IsInvertible → dev y m n T = g z * relSign (padded (R z y)) (padded T) :=
    fun {z y} h1 {m n T} hT hTi => by
      rw [h1]
      exact congrArg ((g z : ℤ) * ·) (if_pos ⟨hT, hTi⟩)
  refine ⟨⟨fun z {m n} T => dev z m n T, fun {z m n T} hT hTi => ?_,
    fun {z m n m' n' T T'} hT hT' hTi hTi' => ?_, fun {z m n T} hT hTi => ?_⟩⟩
  · rw [hdev (hg z).self_of_nhds hT hTi]
    rcases relSign_eq_one_or (isInvertible_padded (hz z)) (isInvertible_padded hTi)
      (padded_sub_mem (hz z) hTi ((hRc z z).trans hT.symm)) with h1 | h1 <;>
    rcases Int.units_eq_one_or (g z) with h2 | h2 <;> simp [h1, h2]
  · rw [hdev (hg z).self_of_nhds hT hTi, hdev (hg z).self_of_nhds hT' hTi', mul_assoc,
      relSign_mul_relSign (isInvertible_padded (hz z)) (isInvertible_padded hTi)
        (isInvertible_padded hTi') (padded_sub_mem (hz z) hTi ((hRc z z).trans hT.symm))
        (padded_sub_mem hTi hTi' (hT.trans hT'.symm))]
  · have h1 : Continuous fun x : Z × (E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)) => (R z x.1, x.2) :=
      ((hR z).comp continuous_fst).prodMk continuous_snd
    filter_upwards [(hg z).prod_inl_nhds T, hTi.eventually_nhds.prod_inr_nhds z,
      h1.continuousAt.eventually (eventually_relSign_padded_eq (hz z) hTi
        ((hRc z z).trans hT.symm))] with x h2 h3 h4 h5
    rw [hdev h2 h5 h3, hdev (hg z).self_of_nhds hT hTi, h4 ((hRc z x.1).trans h5.symm)]

/-- **Two orientations** over a connected space agree up to one sign. -/
theorem eq_or_eq_neg [PreconnectedSpace Z] (hD : Continuous D) (o o' : Orientation D)
    (h : ∀ z, ∃ (p q : ℕ) (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)),
      corner S = D z ∧ S.IsInvertible) : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
    ∀ (z : Z) (p q : ℕ) (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)), corner S = D z →
      S.IsInvertible → o'.sign z S = s * o.sign z S := by
  choose p q S hS hSi using h
  let s : Z → ℤ := fun z => o'.sign z (S z) * o.sign z (S z)
  have hsq : ∀ {z m n} {T : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)}, corner T = D z →
      T.IsInvertible → o.sign z T * o.sign z T = 1 := fun {z m n T} hT hTi => by
    rcases o.sign_eq_one_or hT hTi with h1 | h1 <;> simp [h1]
  have hs : ∀ z {m n} {T : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)}, corner T = D z →
      T.IsInvertible → o'.sign z T = s z * o.sign z T := fun z {m n T} hT hTi => by
    rw [o'.sign_eq_mul_relSign (hS z) hT (hSi z) hTi, o.sign_eq_mul_relSign (hS z) hT (hSi z) hTi]
    linear_combination (-o'.sign z (S z) * relSign (padded (S z)) (padded T)) * hsq (hS z) (hSi z)
  have hloc : IsLocallyConstant s := (IsLocallyConstant.iff_eventually_eq s).2 fun z => by
    let T : Z → E × (Fin (p z) → ℝ) →L[ℝ] F × (Fin (q z) → ℝ) := fun y => withCorner (S z) (D y)
    have hT : Continuous T := (continuous_withCorner _).comp hD
    have hTc : ∀ y, corner (T y) = D y := fun y => corner_withCorner _ _
    have hTz : T z = S z := by rw [← withCorner_corner (S z), hS]
    have h1 : Tendsto (fun y => (y, T y)) (𝓝 z) (𝓝 (z, S z)) := by
      rw [← hTz]
      exact (continuous_id.prodMk hT).continuousAt
    filter_upwards [h1.eventually (o.eventually_sign_eq (hS z) (hSi z)),
      h1.eventually (o'.eventually_sign_eq (hS z) (hSi z)),
      h1.eventually ((hSi z).eventually_nhds.prod_inr_nhds z)] with y h2 h3 h4
    have h5 := hs y (hTc y) h4
    show s y = o'.sign z (S z) * o.sign z (S z)
    rw [← h2 (hTc y), ← h3 (hTc y), h5, mul_assoc, hsq (hTc y) h4, mul_one]
  rcases isEmpty_or_nonempty Z with hZ | ⟨⟨z₀⟩⟩
  · exact ⟨1, .inl rfl, fun z => hZ.elim z⟩
  · refine ⟨s z₀, ?_, fun z m n T hT hTi => ?_⟩
    · rcases o.sign_eq_one_or (hS z₀) (hSi z₀) with h1 | h1 <;>
      rcases o'.sign_eq_one_or (hS z₀) (hSi z₀) with h2 | h2 <;> simp [s, h1, h2]
    · rw [hs z hT hTi, hloc.apply_eq_of_preconnectedSpace z z₀]

end Orientation

end FurtherProofs.InstantonKnot
