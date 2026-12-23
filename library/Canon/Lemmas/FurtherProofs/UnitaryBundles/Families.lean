/-
Smooth families of flat bundles.
-/
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Basic

/-!
# Smooth families of flat bundles

The families of functions on the upper half-plane that depend on a representation, are holomorphic off a
set `D` with poles of bounded order in `D`, and are smooth at a given representation form a ring.  A
family of torsors is a smooth family of flat bundles if the coordinates of the frames are such functions.

## Main definitions

* `UnitaryBundles.smoothFamilies`: the ring.
* `UnitaryBundles.Cover.IsFlatNear`: smooth families of flat bundles.
-/

noncomputable section

open UpperHalfPlane
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)
open scoped MatrixGroups

namespace UnitaryBundles

section

variable {D : Set ℍ} {n m : ℕ} {u v : {z // z ∉ D} → ℂ}

/-- A larger bound for the poles. -/
theorem HasPoles.mono (hu : HasPoles n u) (h : n ≤ m) : HasPoles m u := by
  obtain ⟨f, hf, ha, hm⟩ := hu
  exact ⟨f, hf, ha, fun z hz => ⟨(hm z hz).1, le_trans
    (WithTop.coe_le_coe.2 (neg_le_neg (Nat.cast_le.2 h))) (hm z hz).2⟩⟩

/-- Constants have no poles. -/
theorem hasPoles_const (c : ℂ) : HasPoles (D := D) 0 fun _ => c :=
  ⟨fun _ => c, fun _ => rfl, fun _ _ => analyticAt_const, fun _ _ =>
    ⟨MeromorphicAt.const c _, by simpa using analyticAt_const.meromorphicOrderAt_nonneg⟩⟩

/-- Poles of a sum. -/
theorem HasPoles.add (hu : HasPoles n u) (hv : HasPoles n v) : HasPoles n (u + v) := by
  obtain ⟨f, hf, ha, hm⟩ := hu
  obtain ⟨f', hf', ha', hm'⟩ := hv
  exact ⟨f + f', fun z => congrArg₂ (· + ·) (hf z) (hf' z), fun z hz => (ha z hz).add (ha' z hz),
    fun z hz => ⟨(hm z hz).1.add (hm' z hz).1, (le_min (hm z hz).2 (hm' z hz).2).trans
      (meromorphicOrderAt_add (hm z hz).1 (hm' z hz).1)⟩⟩

/-- Poles of a product. -/
theorem HasPoles.mul (hu : HasPoles n u) (hv : HasPoles m v) : HasPoles (n + m) (u * v) := by
  obtain ⟨f, hf, ha, hm⟩ := hu
  obtain ⟨f', hf', ha', hm'⟩ := hv
  refine ⟨f * f', fun z => congrArg₂ (· * ·) (hf z) (hf' z), fun z hz => (ha z hz).mul (ha' z hz),
    fun z hz => ⟨(hm z hz).1.mul (hm' z hz).1, ?_⟩⟩
  rw [meromorphicOrderAt_mul (hm z hz).1 (hm' z hz).1]
  refine le_trans (le_of_eq ?_) (add_le_add (hm z hz).2 (hm' z hz).2)
  rw [← WithTop.coe_add, Nat.cast_add, neg_add]

end

variable {Γ : Type} [Group Γ] {A : Type} [CommRing A] [HopfAlgebra ℂ A] {K : Type} [Group K]
  (ι : K →* WithConv (A →ₐ[ℂ] ℂ)) (ρ₀ : Γ →* K) (D : Set ℍ)

/-- A point and coefficients of a representation. -/
def pointCoefficients (s : Finset (Γ × A)) (p : (Γ →* K) × {z // z ∉ D}) : (s → ℂ) × ℂ :=
  (coefficients ι s p.1, p.2.1)

/-- The families of functions off `D` with poles of bounded order in `D` that, near `ρ₀` and any point,
are smooth functions of the point and finitely many coefficients of the representation. -/
def smoothFamilies : Subalgebra ℂ ((Γ →* K) × {z // z ∉ D} → ℂ) where
  carrier := {F | (∀ z, ∃ s, IsSmoothIn (pointCoefficients ι D s) (ρ₀, z) F) ∧
    ∃ n, ∀ ρ, HasPoles n fun z => F (ρ, z)}
  algebraMap_mem' c := ⟨fun _ => ⟨∅, isSmoothIn_const c⟩, 0, fun _ => hasPoles_const c⟩
  mul_mem' := by
    classical
    rintro F F' ⟨h, n, hn⟩ ⟨h', m, hm⟩
    refine ⟨fun z => ?_, n + m, fun ρ => (hn ρ).mul (hm ρ)⟩
    obtain ⟨⟨s, hs⟩, s', hs'⟩ := h z, h' z
    exact ⟨s ∪ s', .mul
      (.of_comp ((contDiff_restrict Finset.subset_union_left).prodMap contDiff_id) hs)
      (.of_comp ((contDiff_restrict Finset.subset_union_right).prodMap contDiff_id) hs')⟩
  add_mem' := by
    classical
    rintro F F' ⟨h, n, hn⟩ ⟨h', m, hm⟩
    refine ⟨fun z => ?_, max n m, fun ρ =>
      ((hn ρ).mono (le_max_left n m)).add ((hm ρ).mono (le_max_right n m))⟩
    obtain ⟨⟨s, hs⟩, s', hs'⟩ := h z, h' z
    exact ⟨s ∪ s', .add
      (.of_comp ((contDiff_restrict Finset.subset_union_left).prodMap contDiff_id) hs)
      (.of_comp ((contDiff_restrict Finset.subset_union_right).prodMap contDiff_id) hs')⟩

/-- The values of the families at a representation and a point. -/
def familyEval (ρ : Γ →* K) (z : {z // z ∉ D}) : smoothFamilies ι ρ₀ D →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ => ℂ) (ρ, z)).comp (smoothFamilies ι ρ₀ D).val

/-- The members at `χ ρ` of the family `T` of torsors are the flat bundles of the representations `ρ`
near `ρ₀`, with frames that are smooth at `ρ₀`. -/
def Cover.IsFlatNear {j : Γ →* SL(2, ℝ)} {C : TwoChartCurve ℂ} (U : Cover j C) {R : Type} [CommRing R]
    [Algebra ℂ R] (T : TwoChartTorsor A C R) (χ : (Γ →* K) → R →ₐ[ℂ] ℂ) : Prop :=
  ∃ (σ₀ : T.P₀ →ₐ[ℂ] smoothFamilies ι ρ₀ U.D₀) (σ₁ : T.P₁ →ₐ[ℂ] smoothFamilies ι ρ₀ U.D₁)
    (σ : T.P →ₐ[ℂ] smoothFamilies ι ρ₀ (U.D₀ ∪ U.D₁)) (s : smoothAt ι ρ₀), s.1 ρ₀ ≠ 0 ∧
    ∀ ρ, s.1 ρ ≠ 0 →
      IsFlatFrame j ι ρ (fun z => Algebra.TensorProduct.lift (χ ρ) (U.v₀ z) fun _ _ => .all _ _) T.P₀
        (fun z => (familyEval ι ρ₀ _ ρ z).comp σ₀) ∧
      IsFlatFrame j ι ρ (fun z => Algebra.TensorProduct.lift (χ ρ) (U.v₁ z) fun _ _ => .all _ _) T.P₁
        (fun z => (familyEval ι ρ₀ _ ρ z).comp σ₁) ∧
      IsFlatFrame j ι ρ (fun z => Algebra.TensorProduct.lift (χ ρ) (U.v z) fun _ _ => .all _ _) T.P
        (fun z => (familyEval ι ρ₀ _ ρ z).comp σ) ∧
      (∀ z x, (σ (T.ι₀.toAlgHom x)).1 (ρ, z) = (σ₀ x).1 (ρ, ⟨z, fun h => z.2 (.inl h)⟩)) ∧
      ∀ z x, (σ (T.ι₁.toAlgHom x)).1 (ρ, z) = (σ₁ x).1 (ρ, ⟨z, fun h => z.2 (.inr h)⟩)

variable {ι ρ₀}

/-- The members of a smooth family are flat bundles. -/
theorem Cover.IsFlatNear.exists_isFlatAt {j : Γ →* SL(2, ℝ)} {C : TwoChartCurve ℂ} {U : Cover j C}
    {R : Type} [CommRing R] [Algebra ℂ R] {T : TwoChartTorsor A C R} {χ : (Γ →* K) → R →ₐ[ℂ] ℂ}
    (h : U.IsFlatNear ι ρ₀ T χ) :
    ∃ s : smoothAt ι ρ₀, s.1 ρ₀ ≠ 0 ∧ ∀ ρ, s.1 ρ ≠ 0 → U.IsFlatAt ι ρ T (χ ρ) := by
  obtain ⟨σ₀, σ₁, σ, s, hs, h⟩ := h
  exact ⟨s, hs, fun ρ hρ => ⟨_, _, _, h ρ hρ⟩⟩

end UnitaryBundles
