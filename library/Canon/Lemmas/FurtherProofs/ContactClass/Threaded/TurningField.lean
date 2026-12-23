/-
Fields that turn the pages of an open book.
-/
import Canon.Lemmas.FloerApplications.Contact.PageTurn

/-!
# Turning fields

A turning field of an open book vanishes on the binding and moves the angle at unit speed off the
binding.  Turning fields of two books that agree off a closed set can be glued.

## Main definitions

* `ContactClass.IsTurningField B π v`: the field `v` turns the angle `π`, which is defined off the
  closed set `B`.

## Main results

* `ContactClass.exists_isTurningField`: open books have turning fields.
* `ContactClass.IsTurningField.exists_flow`: the flow fixes `B` and turns the angle.
* `ContactClass.IsTurningField.exists_glue`: turning fields are glued.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {B B' : Set M} {π π' : M → ℂ} {v v' : (x : M) → TangentSpace (𝓡 3) x}

/-- The smooth field `v` vanishes on `B`, and off `B` it moves the angle `π` at unit speed. -/
structure IsTurningField (B : Set M) (π : M → ℂ) (v : (x : M) → TangentSpace (𝓡 3) x) : Prop where
  /-- The field is smooth. -/
  contMDiff : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M)
  /-- The field vanishes on the set. -/
  eq_zero : ∀ x ∈ B, v x = 0
  /-- The angle is smooth off the set. -/
  contMDiffAt : ∀ x ∉ B, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x
  /-- The angle moves at unit speed. -/
  mfderiv_eq : ∀ x ∉ B, (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x (v x)) = Complex.I * π x

omit [IsManifold (𝓡 3) ∞ M] in
/-- A flow keeps its field. -/
theorem mfderiv_flow_apply {Θ : ℝ → M → M}
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (hΘ0 : ∀ x, Θ 0 x = x) (hΘc : ∀ x, IsMIntegralCurve (fun t => Θ t x) v)
    (hΘadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)) (t : ℝ) (x : M) :
    mfderiv (𝓡 3) (𝓡 3) (Θ t) x (v x) = v (Θ t x) := by
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) (Θ t) (Θ 0 x) :=
    (hΘ.comp (contMDiff_const.prodMk contMDiff_id) : ContMDiff (𝓡 3) (𝓡 3) ∞ (Θ t)
      ).mdifferentiableAt (by simp)
  have h1 := hd.hasMFDerivAt.comp (0 : ℝ) (hΘc x 0)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => Θ (s + t) x) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v (Θ (0 + t) x))) := (hΘc x).comp_add t 0
  have h3 : (Θ t ∘ fun s => Θ s x) = fun s => Θ (s + t) x := funext fun s => by
    rw [add_comm, hΘadd]; rfl
  rw [h3] at h1
  have h4 := DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) (1 : ℝ)
  have h5 : mfderiv (𝓡 3) (𝓡 3) (Θ t) (Θ 0 x) ((1 : ℝ) • v (Θ 0 x)) =
    (1 : ℝ) • v (Θ (0 + t) x) := h4
  rw [one_smul, one_smul, hΘ0, zero_add] at h5
  exact h5

/-- An open book has a turning field. -/
theorem exists_isTurningField [T2Space M] [CompactSpace M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
    {T : Knot.Tube L} (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) :
    ∃ v, IsTurningField L.carrier π v := by
  obtain ⟨v, hv, hvT, hvπ⟩ := FarFloer.Contact.exists_turningField hsm hπ
  refine ⟨v, hv, fun x hx => ?_, fun x hx => (hsm x hx).1, hvπ⟩
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
  have h1 := hvT i (t, 0) (by simp)
  rw [FarFloer.Contact.turningVelocity_eq, mul_zero, show ((0 : ℝ), (0 : ℂ)) = 0 from rfl] at h1
  rw [← T.core]
  exact h1.trans (map_zero _)

namespace IsTurningField

/-- **The flow of a turning field** fixes the binding and turns the angle. -/
theorem exists_flow [T2Space M] [CompactSpace M] (h : IsTurningField B π v) :
    ∃ Θ : ℝ → M → M, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M => Θ p.1 p.2) ∧
      (∀ x, Θ 0 x = x) ∧ (∀ x, IsMIntegralCurve (fun t => Θ t x) v) ∧
      (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧
      (∀ (γ : ℝ → M) (a b : ℝ), 0 ∈ Ioo a b → IsMIntegralCurveOn γ v (Ioo a b) →
        ∀ t ∈ Ioo a b, γ t = Θ t (γ 0)) ∧
      (∀ t, ∀ x ∈ B, Θ t x = x) ∧
      ∀ t, ∀ x ∉ B, Θ t x ∉ B ∧ π (Θ t x) = Complex.exp (t * Complex.I) * π x := by
  obtain ⟨Θ, hΘ, hΘ0, hΘc, hΘadd, -, -, hΘu⟩ := Manifold.exists_contMDiff_flow h.contMDiff
    isCompact_univ (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx =>
      absurd (mem_univ x) hx
  have hfix : ∀ t, ∀ x ∈ B, Θ t x = x := fun t x hx => by
    refine (hΘu (fun _ => x) (-(|t| + 1)) (|t| + 1) ⟨by linarith [abs_nonneg t],
      by linarith [abs_nonneg t]⟩ (fun s _ => ?_) t
      ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩).symm
    refine (hasMFDerivAt_const x s).hasMFDerivWithinAt.congr_mfderiv ?_
    rw [h.eq_zero x hx, ContinuousLinearMap.smulRight_zero]
    rfl
  have hoff : ∀ t, ∀ x ∉ B, Θ t x ∉ B := fun t x hx hB => hx (by
    have := hfix (-t) _ hB
    rw [← hΘadd, neg_add_cancel, hΘ0] at this
    rwa [this])
  refine ⟨Θ, hΘ, hΘ0, hΘc, hΘadd, hΘu, hfix, fun t x hx => ⟨hoff t x hx, ?_⟩⟩
  have hd : ∀ u, HasDerivAt (fun u : ℝ => Complex.exp (-(u * Complex.I)) * π (Θ u x)) 0 u := by
    intro u
    have hπ : HasDerivAt (fun u => π (Θ u x)) (Complex.I * π (Θ u x)) u := by
      have h1 := ((h.contMDiffAt _ (hoff u x hx)).mdifferentiableAt (by simp)).hasMFDerivAt.comp u
        (hΘc x u)
      have h2 := HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := ℂ) (hasMFDerivAt_iff_hasFDerivAt.1 h1)
      refine h2.congr_deriv ?_
      show mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (Θ u x) ((1 : ℝ) • v (Θ u x)) = _
      rw [one_smul]
      exact h.mfderiv_eq _ (hoff u x hx)
    refine (((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const Complex.I).fun_neg.cexp.fun_mul
      hπ).congr_deriv ?_
    simp
    ring
  have hconst := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt)
    (fun u => (hd u).deriv) t 0
  simp only [hΘ0, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul] at hconst
  rw [← hconst, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- **Turning fields are glued.**  If two books agree off a closed part of the open set `W`, there
is a turning field of the second one that agrees off `W` with a given one of the first. -/
theorem exists_glue [T2Space M] [CompactSpace M] (h : IsTurningField B π v)
    (h' : IsTurningField B' π' v') {K W : Set M} (hK : IsClosed K) (hW : IsOpen W) (hKW : K ⊆ W)
    (hB : ∀ x ∉ K, x ∈ B' ↔ x ∈ B) (hπ : ∀ x ∉ K, π' x = π x) :
    ∃ u, IsTurningField B' π' u ∧ ∀ x ∉ W, u x = v x := by
  obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := ⊤) hK
    hW.isClosed_compl (disjoint_compl_right_iff_subset.2 hKW)
  refine ⟨fun x => f x • v x + (1 - f x) • v' x, ⟨?_, fun x hx => ?_, h'.contMDiffAt,
    fun x hx => ?_⟩, fun x hx => ?_⟩
  · exact (f.contMDiff.smul_section h.contMDiff).add_section
      ((contMDiff_const.sub f.contMDiff).smul_section h'.contMDiff)
  · by_cases hxK : x ∈ K
    · rw [h'.eq_zero x hx, hf0 hxK]
      simp
    · rw [h'.eq_zero x hx, h.eq_zero x ((hB x hxK).1 hx)]
      simp
  · by_cases hxK : x ∈ K
    · rw [hf0 hxK]
      simpa using h'.mfderiv_eq x hx
    · let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π' x
      let a : EuclideanSpace ℝ (Fin 3) := v x
      let b : EuclideanSpace ℝ (Fin 3) := v' x
      have ha : D a = Complex.I * π' x := by
        have h1 : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π' x = mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x :=
          EventuallyEq.mfderiv_eq (eventually_of_mem (hK.isOpen_compl.mem_nhds hxK) hπ)
        rw [hπ x hxK]
        exact (DFunLike.congr_fun h1 _).trans (h.mfderiv_eq x fun hx' => hx ((hB x hxK).2 hx'))
      have hb : D b = Complex.I * π' x := h'.mfderiv_eq x hx
      show D (f x • a + (1 - f x) • b) = _
      rw [map_add, map_smul, map_smul, ha, hb, ← add_smul, add_sub_cancel, one_smul]
  · show f x • v x + (1 - f x) • v' x = v x
    rw [hf1 hx]
    simp

end IsTurningField

end FurtherProofs.ContactClass
