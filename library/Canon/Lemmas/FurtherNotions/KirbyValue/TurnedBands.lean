/-
Band germs in the front boundary in another order and with other directions.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.LinkValue
import Canon.Lemmas.FurtherNotions.KirbyValue.ValueMoves

/-!
# Band germs with other directions

A framed link determines the bands that sweep it out up to isotopy, their order and the directions
of their cores.  Band germs in another order and with other directions are isotopic or straight when
the given ones are, and they have the same legs.

## Main definitions

* `FurtherNotions.RelativeHandlebody.Position.turn`: the position with such band germs.

## Main results

* `FurtherNotions.RelativeHandlebody.Position.IsStraightAt.turn`: such band germs are straight.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.legs_turn`: their legs.
-/

open Set Function Filter Metric Topology Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {s t m n : ℕ} {κ : Fin n → ℝ}

namespace KirbyIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {g g' : Fin m → ℝ × ℝ → M}

/-- Band germs in another order and with other directions. -/
theorem isBandGerm_turn (hg : IsBandGerm I g) (e : Fin n ≃ Fin m)
    (hκ : ∀ i, κ i = 1 ∨ κ i = -1) : IsBandGerm I fun i q => g (e i) (κ i * q.1, q.2) := by
  have h0 : ∀ i, κ i * κ i = 1 := fun i => by obtain h | h := hκ i <;> simp [h]
  let A : Fin n → (ℝ × ℝ) →L[ℝ] ℝ × ℝ := fun i => (κ i • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hA : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (A i) := fun i => (A i).contDiff.contMDiff
  refine ⟨fun i => (hg.1 (e i)).comp (hA i), fun i s t => ?_, fun i s => ?_,
    fun i j s s' h => ?_, fun i s => hg.2.2.2.2 _ _⟩
  · obtain h | h := hκ i
    · simp only [h, one_mul]
      exact hg.2.1 _ _ _
    · simp only [h, neg_mul, one_mul, neg_add]
      rw [← hg.2.1 (e i) (-s + -1), neg_add_cancel_right]
  · have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (g (e i) ∘ A i) (s, 0) =
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g (e i)) (κ i * s, 0)).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (A i) (s, 0)) :=
      mfderiv_comp _ ((hg.1 (e i)).mdifferentiable (by simp) _)
        ((hA i).mdifferentiable (by simp) _)
    have h2 : Injective (A i) := fun v w h => by
      have h3 : κ i * v.1 = κ i * w.1 := congrArg Prod.fst h
      exact Prod.ext (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (h0 i)) h3)
        (congrArg Prod.snd h :)
    change Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g (e i) ∘ A i) (s, 0))
    rw [h1, mfderiv_eq_fderiv, (A i).fderiv]
    exact (hg.2.2.1 _ _).comp h2
  · obtain ⟨h1, k, hk⟩ := hg.2.2.2.1 _ _ _ _ h
    obtain rfl := e.injective h1
    refine ⟨rfl, ?_⟩
    obtain h | h := hκ i
    · exact ⟨k, by simpa [h] using hk⟩
    · refine ⟨-k, ?_⟩
      rw [h] at hk
      push_cast
      linarith

/-- Isotopic band germs stay isotopic in another order and with other directions. -/
theorem GermIsotopic.turn (h : GermIsotopic I g g') (e : Fin n ≃ Fin m)
    (hκ : ∀ i, κ i = 1 ∨ κ i = -1) : GermIsotopic I (fun i q => g (e i) (κ i * q.1, q.2))
      fun i q => g' (e i) (κ i * q.1, q.2) := by
  obtain ⟨G, hG, rfl, rfl⟩ := h
  refine ⟨fun u i q => G u (e i) (κ i * q.1, q.2), ⟨fun i => ?_, fun u hu =>
    isBandGerm_turn (hG.2 u hu) e hκ⟩, rfl, rfl⟩
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, κ i * q.2.1, q.2.2) := by fun_prop
  exact (hG.1 (e i)).comp h1.contMDiff

end KirbyIsotopy

namespace RelativeHandlebody

open KirbyIsotopy

variable {V : OneHandlebody s t} {g : Fin m → ℝ × ℝ → V.region.Front}

/-- A frame of the bands in another order and with other directions, and the core to which it
belongs. -/
theorem Region.IsFrame.exists_core {R : Region} {f : Space → Space} {g : Fin m → ℝ × ℝ → R.Front}
    {v τ ν : Space} (e : Fin n ≃ Fin m) (hκ : ∀ i, κ i = 1 ∨ κ i = -1)
    (h : R.IsFrame f (fun i q => g (e i) (κ i * q.1, q.2)) v τ ν) :
    ∃ i x, f v ∈ R.trace {g (e i) (x, 0)} ∧ R.IsFrame f g v (κ i • τ) ν := by
  obtain ⟨i, s, k, hk, hkg, rfl, rfl, rfl⟩ := h
  let A : (ℝ × ℝ) →L[ℝ] ℝ × ℝ := (κ i • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have h0 : κ i * κ i = 1 := by obtain h | h := hκ i <;> simp [h]
  have hA : A (κ i * s, 0) = (s, 0) := by simp [A, ← mul_assoc, h0]
  refine ⟨i, κ i * s, hkg.self_of_nhds, e i, κ i * s, k ∘ A,
    ContDiffAt.comp _ (by rwa [hA]) A.contDiff.contDiffAt, ?_, congrArg k hA, ?_, ?_⟩
  · have h1 := (A.continuous.tendsto (κ i * s, 0)).eventually (hA.symm ▸ hkg)
    filter_upwards [h1] with q hq
    simpa [A, ← mul_assoc, h0] using hq
  all_goals
    rw [fderiv_comp _ (by rw [hA]; exact hk.differentiableAt (by simp)) A.differentiableAt, hA,
      A.fderiv, ContinuousLinearMap.comp_apply]
  · rw [← map_smul]
    congr 1
    simp [A]
  · congr 1
    simp [A]

/-- Frames of the bands in another order and with other directions. -/
theorem Region.IsFrame.of_turn {R : Region} {f : Space → Space} {g : Fin m → ℝ × ℝ → R.Front}
    {v τ ν : Space} (e : Fin n ≃ Fin m) (hκ : ∀ i, κ i = 1 ∨ κ i = -1)
    (h : R.IsFrame f (fun i q => g (e i) (κ i * q.1, q.2)) v τ ν) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ R.IsFrame f g v (ε • τ) ν := by
  obtain ⟨i, -, -, h⟩ := h.exists_core e hκ
  exact ⟨κ i, hκ i, h⟩

/-- Bands in another order and with other directions are straight. -/
theorem OneHandlebody.IsStraight.turn {ρ : AttachingMap → Bool → ℝ} (h : V.IsStraight ρ g)
    (e : Fin n ≃ Fin m) (hκ : ∀ i, κ i = 1 ∨ κ i = -1) :
    V.IsStraight ρ fun i q => g (e i) (κ i * q.1, q.2) := by
  obtain ⟨hg, hρ, δ, hδ, h⟩ := h
  refine ⟨isBandGerm_turn hg e hκ, hρ, δ, hδ, fun φ hφ b v τ ν hv hf => ?_⟩
  obtain ⟨ε, hε, hf'⟩ := hf.of_turn e hκ
  obtain ⟨h1, h2, ⟨a, ha⟩, b, hb, c, hc⟩ := h φ hφ _ v _ _ hv hf'
  have h0 : ε * ε = 1 := by obtain h | h := hε <;> simp [h]
  exact ⟨h1, h2, ⟨ε * a, by rw [mul_smul, ← ha, smul_smul, h0, one_smul]⟩, b, hb, c, hc⟩

/-- Bands in another order and with other directions have the same legs. -/
theorem OneHandlebody.legs_turn (ρ : AttachingMap → Bool → ℝ) (e : Fin n ≃ Fin m)
    (hκ : ∀ i, κ i = 1 ∨ κ i = -1) (φ : AttachingMap) (b top : Bool) :
    V.legs ρ (fun i q => g (e i) (κ i * q.1, q.2)) φ b top = V.legs ρ g φ b top := by
  have key : ∀ {m n : ℕ} {κ : Fin n → ℝ} (g : Fin m → ℝ × ℝ → V.region.Front) (e : Fin n ≃ Fin m),
      (∀ i, κ i = 1 ∨ κ i = -1) →
      V.legs ρ (fun i q => g (e i) (κ i * q.1, q.2)) φ b top ⊆ V.legs ρ g φ b top := by
    rintro m n κ g e hκ v ⟨hv, hv', τ, ν, hf⟩
    obtain ⟨ε, -, hf'⟩ := hf.of_turn e hκ
    exact ⟨hv, hv', _, _, hf'⟩
  refine (key g e hκ).antisymm ?_
  have h0 : ∀ i, κ i * κ i = 1 := fun i => by obtain h | h := hκ i <;> simp [h]
  have h1 := key (fun i q => g (e i) (κ i * q.1, q.2)) e.symm fun i => hκ (e.symm i)
  simpa [← mul_assoc, h0] using h1

/-- The value does not depend on the order of the bands. -/
theorem OneHandlebody.HasValue.reorder {ρ : AttachingMap → Bool → ℝ} {a : Combination s t}
    (ha : V.HasValue ρ g a) (e : Fin n ≃ Fin m) : V.HasValue ρ (fun i => g (e i)) a := by
  refine ha.congr_frame fun f v τ ν => ⟨fun ⟨i, s, k, h⟩ => ⟨e.symm i, s, k, ?_⟩,
    fun ⟨i, s, k, h⟩ => ⟨e i, s, k, h⟩⟩
  simpa only [e.apply_symm_apply] using h

namespace Position

/-- The band germs in another order and with other directions. -/
def turn (x : Position s t m) (e : Fin n ≃ Fin m) (hκ : ∀ i, κ i = 1 ∨ κ i = -1) :
    Position s t n :=
  ⟨x.base, fun i q => x.germ (e i) (κ i * q.1, q.2), isBandGerm_turn x.isBandGerm e hκ⟩

/-- Isotopies of band germs in another order and with other directions. -/
theorem eqvGen_turn {x y : Position s t m} (h : Relation.EqvGen Move x y) (e : Fin n ≃ Fin m)
    (hκ : ∀ i, κ i = 1 ∨ κ i = -1) : Relation.EqvGen Move (x.turn e hκ) (y.turn e hκ) := by
  induction h with
  | rel x y h =>
    refine .rel _ _ ?_
    obtain ⟨⟨h1, h2, h3⟩⟩ | ⟨hg, hg', h⟩ := h
    · exact .face ⟨h1, h2, fun i q => h3 _ _⟩
    · exact .germ _ _ (h.turn e hκ)
  | refl x => exact .refl _
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- Straight band germs stay straight in another order and with other directions. -/
theorem IsStraightAt.turn {x : Position s t m} {c : ℝ} (h : x.IsStraightAt c) (e : Fin n ≃ Fin m)
    (hκ : ∀ i, κ i = 1 ∨ κ i = -1) : (x.turn e hκ).IsStraightAt c :=
  ⟨h.mem_Ioo, h.isUpright, h.isStraightUp.1.turn e hκ, fun φ hφ b =>
    (OneHandlebody.legs_turn _ e hκ φ b false).trans (h.isStraightUp.2 φ hφ b)⟩

end Position

end RelativeHandlebody

end FurtherNotions

end
