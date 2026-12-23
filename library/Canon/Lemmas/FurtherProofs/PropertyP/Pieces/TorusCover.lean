/-
Sets in coverings which are covered by simply connected spaces with two translations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.ProductFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CarriedField
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.LiftPath
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PairTwist

/-!
# Torus covers of coverings

Let a space with two translations cover a part of a framed four-manifold.  If the functions which
define a piece over the manifold have square roots on the space, and the translations change their
signs in two independent ways, then the space covers the part of the piece over its image.

## Main results

* `FurtherProofs.PropertyP.IsLabelling.exists_isTorusCover`: torus covers by square roots.
* `FurtherProofs.PropertyP.IsLabelling.exists_isTorusCover_of_add`: the same for translations of a
  vector space.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### Parts -/

section Part

variable {Y : Type*} [TopologicalSpace Y] {X Z : Piece (Fin 2 → ℤˣ) pairTwist} {F : Y → X}
  {O : Set X} {T : Fin 2 → Y ≃ₜ Y} {g : Fin 2 → Fin 2 → ℤˣ}

theorem HasTorusCover.isOpen {O : Set X} (h : HasTorusCover pairTwist O) : IsOpen O := by
  obtain ⟨Y, _, _, F, T, g, h1, -⟩ := h
  exact h1.range_eq ▸ h1.isLocalHomeomorph.isOpenMap.isOpen_range

end Part

/-! ### Translations -/

section Translation

variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] {S : Set V}

/-- A translation of a set. -/
def translationOn (v : V) (h : ∀ x, x ∈ S ↔ x + v ∈ S) : S ≃ₜ S := (Homeomorph.addRight v).subtype h

variable {v w : V} {h : ∀ x, x ∈ S ↔ x + v ∈ S}

theorem coe_translationOn (x : S) : (translationOn v h x : V) = x + v := rfl

theorem coe_translationOn_zpow (n : ℤ) (x : S) : ((translationOn v h ^ n) x : V) = x + n • v := by
  induction n generalizing x with
  | zero => simp
  | succ n hn =>
    rw [zpow_add_one, Homeomorph.mul_apply, hn, coe_translationOn, add_smul, one_smul]
    abel
  | pred n hn =>
    have h1 : (((translationOn v h)⁻¹ x : S) : V) = x - v :=
      eq_sub_of_add_eq (congrArg Subtype.val ((translationOn v h).apply_symm_apply x))
    rw [zpow_sub_one, Homeomorph.mul_apply, hn, h1, sub_smul, one_smul]
    abel

end Translation

/-! ### Square roots -/

/-- Two changes of signs with anticommuting quaternions generate all of them. -/
theorem closure_range_eq_top {g : Fin 2 → Fin 2 → ℤˣ}
    (hq : pairTwist (g 0) * pairTwist (g 1) = -(pairTwist (g 1) * pairTwist (g 0))) :
    Subgroup.closure (range g) = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun x => ?_
  have h (k) : g k ∈ Subgroup.closure (range g) := Subgroup.subset_closure (mem_range_self k)
  rcases eq_of_pairTwist_mul hq x with rfl | rfl | rfl | rfl
  exacts [one_mem _, h 0, h 1, mul_mem (h 0) (h 1)]

namespace IsLabelling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {W : Type} [TopologicalSpace W] [T2Space W] [SigmaCompactSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] {e : Fin 4 → (w : W) → TangentSpace I w}
  {A : Fin 2 → W → ℂ} {U : Opens W} {hA : IsLabelling I A U} {hE : finrank ℝ E = 4}
  {he : IsLocalFrameOn I E ∞ e univ} {g : Fin 2 → Fin 2 → ℤˣ}

/-- **Torus covers by square roots.** -/
theorem exists_isTorusCover {Y : Type*} [TopologicalSpace Y] {b : Y → W} {T : Fin 2 → Y ≃ₜ Y}
    {r : Fin 2 → Y → ℂ} (hb : IsLocalHomeomorph b) (hbU : ∀ y, b y ∈ U)
    (hT : Commute (T 0) (T 1)) (hbT : ∀ k y, b (T k y) = b y)
    (hb' : ∀ x y, b x = b y → ∃ σ ∈ Subgroup.closure (range T), σ x = y)
    (hr : ∀ i, Continuous (r i)) (hrb : ∀ i y, r i y ^ 2 = A i (b y))
    (hrT : ∀ k i y, r i (T k y) = (g k i : ℤ) * r i y) (hg : Subgroup.closure (range g) = ⊤) :
    ∃ f : Y → hA.piece hE he, (∀ y, hA.base hE he (f y) = b y) ∧
      IsTorusCover f (hA.base hE he ⁻¹' range b) T g := by
  choose f hf hfr using fun y => exists_root_eq hA hE he (hbU y) (hrb · y)
  have hfT (k y) : f (T k y) = g k • f y := IsLabelling.ext (by rw [hf, hbT, base_smul, hf])
    fun i => by rw [hfr, hrT, root_smul, hfr]
  refine ⟨f, hf, ?_, Subset.antisymm (range_subset_iff.2 fun y => ⟨y, (hf y).symm⟩) ?_, hT, hfT,
    fun x y hxy => hb' x y (by rw [← hf, ← hf, hxy])⟩
  · refine IsLocalHomeomorph.of_comp (g := hA.base hE he) ?_
      (isLocalDiffeomorph_base (hA := hA)).isLocalHomeomorph (continuous_of_root ?_ fun i => ?_)
    · rwa [show hA.base hE he ∘ f = b from funext hf]
    · simpa only [hf] using hb.continuous
    · simpa only [hfr] using hr i
  · -- every element of the group is given by a translation
    let S : Subgroup (Fin 2 → ℤˣ) :=
      { carrier := {a | ∃ σ : Y ≃ₜ Y, ∀ y, f (σ y) = a • f y}
        one_mem' := ⟨1, fun y => (one_smul _ _).symm⟩
        mul_mem' := fun ⟨σ, hσ⟩ ⟨τ, hτ⟩ => ⟨σ * τ, fun y => by
          rw [Homeomorph.mul_apply, hσ, hτ, mul_smul]⟩
        inv_mem' := fun {a} ⟨σ, hσ⟩ => ⟨σ⁻¹, fun y => by
          rw [eq_inv_smul_iff, ← hσ, Homeomorph.inv_apply, σ.apply_symm_apply]⟩ }
    rintro x ⟨y, hy⟩
    obtain ⟨a, ha⟩ := base_eq_iff.1 ((hf y).trans hy)
    obtain ⟨σ, hσ⟩ := (Subgroup.closure_le S).2 (range_subset_iff.2 fun k => ⟨T k, hfT k⟩)
      (hg ▸ Subgroup.mem_top a)
    exact ⟨σ y, (hσ y).trans ha⟩

/-- **Torus covers by square roots**, for two translations of a vector space. -/
theorem exists_isTorusCover_of_add {V : Type*} [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] {S : Set V} {b : V → W} {v : Fin 2 → V} {r : Fin 2 → V → ℂ}
    (hb : IsLocalHomeomorph fun x : S => b x) (hbU : MapsTo b S U)
    (hS : ∀ k x, x ∈ S ↔ x + v k ∈ S) (hbv : ∀ k, ∀ x ∈ S, b (x + v k) = b x)
    (hb' : ∀ x ∈ S, ∀ y ∈ S, b x = b y → ∃ m n : ℤ, y = x + m • v 0 + n • v 1)
    (hr : ∀ i, ContinuousOn (r i) S) (hrb : ∀ i, ∀ x ∈ S, r i x ^ 2 = A i (b x))
    (hrv : ∀ k i, ∀ x ∈ S, r i (x + v k) = (g k i : ℤ) * r i x)
    (hg : Subgroup.closure (range g) = ⊤) : ∃ f : S → hA.piece hE he,
      (∀ x, hA.base hE he (f x) = b x) ∧
        IsTorusCover f (hA.base hE he ⁻¹' (b '' S)) (fun k => translationOn (v k) (hS k)) g := by
  rw [image_eq_range]
  refine exists_isTorusCover (r := fun i x => r i x) hb (fun x => hbU x.2) ?_
    (fun k x => hbv k x x.2) (fun x y hxy => ?_) (fun i => (hr i).domRestrict)
    (fun i x => hrb i x x.2) (fun k i x => hrv k i x x.2) hg
  · ext x
    exact add_right_comm _ _ _
  · obtain ⟨m, n, h⟩ := hb' x x.2 y y.2 hxy
    refine ⟨translationOn (v 1) (hS 1) ^ n * translationOn (v 0) (hS 0) ^ m, mul_mem
      (zpow_mem (Subgroup.subset_closure (mem_range_self 1)) _)
      (zpow_mem (Subgroup.subset_closure (mem_range_self 0)) _), Subtype.ext ?_⟩
    rw [Homeomorph.mul_apply, coe_translationOn_zpow, coe_translationOn_zpow, h]

end IsLabelling

end FurtherProofs.PropertyP
