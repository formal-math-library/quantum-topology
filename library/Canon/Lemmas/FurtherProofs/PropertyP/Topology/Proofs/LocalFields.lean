/-
Smooth fields along which functions have given rates.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Data
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.EdgeFlow
import Canon.Lemmas.Manifold.LevelBicollar.Fields
import Canon.Lemmas.Manifold.RegularLevelTube.Fields
import Canon.Lemmas.Manifold.VectorFieldThrough
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Fields with given rates

A convex condition on tangent vectors that smooth local fields satisfy is satisfied by a smooth
field.  So there is a field along which finitely many functions have given rates, each on a closed
set, as soon as at every point some vector gives the functions whose sets contain it any rates.

## Main results

* `FurtherProofs.PropertyP.exists_field_of_local`
* `FurtherProofs.PropertyP.exists_field_of_rates`
* `FurtherProofs.PropertyP.exists_field_of_vectors`: a field that turns a map on a closed set and
  moves a function next to its zeros at a given rate.
* `FurtherProofs.PropertyP.exists_subset_of_le`
-/

noncomputable section

open Set Filter Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

/-- On a compact space a function that is positive off an open set is bounded from below there. -/
theorem exists_subset_of_le {N : Type} [TopologicalSpace N] [CompactSpace N] {f : N → ℝ}
    (hf : Continuous f) {R : Set N} (hR : IsOpen R) (h : ∀ x, f x ≤ 0 → x ∈ R) :
    ∃ d > 0, ∀ x, f x ≤ d → x ∈ R := by
  obtain ⟨d, hd, h1⟩ := hR.isClosed_compl.isCompact.exists_forall_le' (f := f) (a := 0)
    hf.continuousOn fun x hx => not_le.1 fun h0 => hx (h x h0)
  exact ⟨d / 2, half_pos hd, fun x hx => not_not.1 fun h2 => (h1 x h2).not_gt
      (hx.trans_lt (half_lt_self hd))⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

section Convex

variable {u : N → ℝ} {φ : N → ℂ} {y : N}

/-- The rate of a function is linear in the vector. -/
theorem rateAlong_add_smul_const (u : N → ℝ) (y : N) (a b : ℝ) (v w : EuclideanSpace ℝ (Fin 3)) :
    rateAlong (fun _ => a • v + b • w) u y =
      a * rateAlong (fun _ => v) u y + b * rateAlong (fun _ => w) u y := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u y
  show L (a • v + b • w) = a * L v + b * L w
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- An equation for the rate of a function is a convex condition on the vector. -/
theorem convex_rateAlong_eq (u : N → ℝ) (y : N) (c : ℝ) :
    Convex ℝ {v : EuclideanSpace ℝ (Fin 3) | rateAlong (fun _ => v) u y = c} :=
  fun v hv w hw a b _ _ hab => by
    change rateAlong (fun _ => v) u y = c at hv
    change rateAlong (fun _ => w) u y = c at hw
    change rateAlong (fun _ => a • v + b • w) u y = c
    rw [rateAlong_add_smul_const, hv, hw, ← add_mul, hab, one_mul]

/-- A positive turn rate is a convex condition on the vector. -/
theorem convex_turnRate_pos (φ : N → ℂ) (y : N) :
    Convex ℝ {v : EuclideanSpace ℝ (Fin 3) | 0 < turnRate (fun _ => v) φ y} :=
  fun v (hv : 0 < turnRate (fun _ => v) φ y) w (hw : 0 < turnRate (fun _ => w) φ y) a b ha hb
    hab => by
    have h : turnRate (fun _ => a • v + b • w) φ y =
        a * turnRate (fun _ => v) φ y + b * turnRate (fun _ => w) φ y := by
      simp only [turnRate, rateAlong_add_smul_const]
      ring
    change 0 < turnRate (fun _ => a • v + b • w) φ y
    rw [h]
    exact (lt_min hv hw).trans_le (Convex.min_le_combo _ _ ha hb hab)

/-- A condition asked for in some case only stays convex. -/
theorem convex_imp (p : Prop) {C : EuclideanSpace ℝ (Fin 3) → Prop} (h : Convex ℝ {v | C v}) :
    Convex ℝ {v | p → C v} := fun _ hv _ hw _ _ ha hb hab hp => h (hv hp) (hw hp) ha hb hab

end Convex

variable [IsManifold (𝓡 3) ∞ N]

/-- **Fields from local fields.** A convex condition on the vectors that is satisfied by local
fields is satisfied by a field. -/
theorem exists_field_of_local [T2Space N] [SigmaCompactSpace N]
    {C : N → EuclideanSpace ℝ (Fin 3) → Prop} (hC : ∀ y, Convex ℝ {v | C y v})
    (h : ∀ x, ∃ U ∈ 𝓝 x, ∃ Z : N → EuclideanSpace ℝ (Fin 3),
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 3) N)) U ∧
      ∀ y ∈ U, C y (Z y)) :
    ∃ Z : N → EuclideanSpace ℝ (Fin 3),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 3) N)) ∧
      ∀ y, C y (Z y) := by
  obtain ⟨Z, hZ⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 3)
    (TangentSpace (𝓡 3)) (n := ⊤) (fun y => {v : EuclideanSpace ℝ (Fin 3) | C y v}) hC h
  exact ⟨fun y => Z y, Z.contMDiff, hZ⟩

/-- **Fields with given rates.** If at every point some vector gives any rates to the functions
whose closed sets contain it, there is a field along which each function has given rates on its
set. -/
theorem exists_field_of_rates [T2Space N] [SigmaCompactSpace N] {ι : Type} [Finite ι]
    {f c : ι → N → ℝ} {A : ι → Set N} (hf : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f i))
    (hc : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (c i)) (hA : ∀ i, IsClosed (A i))
    (h : ∀ x, ∀ w : ι → ℝ, ∃ v : EuclideanSpace ℝ (Fin 3), ∀ i, x ∈ A i →
      rateAlong (fun _ => v) (f i) x = w i) :
    ∃ Z : N → EuclideanSpace ℝ (Fin 3),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 3) N)) ∧
      ∀ i, ∀ x ∈ A i, rateAlong Z (f i) x = c i x := by
  obtain ⟨Z, hZ, h1⟩ := exists_field_of_local
    (C := fun y v => ∀ i, y ∈ A i → rateAlong (fun _ => v) (f i) y = c i y)
    (fun y v hv w hw a b ha hb hab i hi =>
      convex_rateAlong_eq (f i) y (c i y) (hv i hi) (hw i hi) ha hb hab) fun x => by
    classical
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin {i // x ∈ A i}
    obtain ⟨U, hU, h1⟩ := Manifold.exists_local_fields_mfderiv_eq_single
      (f := fun l => f (e.symm l)) (fun l => hf _) (x₀ := x) fun w => by
        obtain ⟨v, hv⟩ := h x fun i => if hi : x ∈ A i then w (e ⟨i, hi⟩) else 0
        exact ⟨v, fun l => (hv _ (e.symm l).2).trans (by simp [(e.symm l).2])⟩
    choose Z hZ h1 using h1
    refine ⟨U ∩ ⋂ i : {i // x ∉ A i}, (A i)ᶜ, inter_mem hU (iInter_mem.2 fun i =>
      (hA i).isOpen_compl.mem_nhds i.2), fun y => ∑ l, c (e.symm l) y • Z l y,
      (ContMDiffOn.sum_section fun l _ => (hc _).contMDiffOn.smul_section (hZ l)).mono
        inter_subset_left, fun y hy i hi => ?_⟩
    by_cases hx : x ∈ A i
    · obtain ⟨k, hk⟩ : ∃ k, (e.symm k : ι) = i := ⟨e ⟨i, hx⟩, by rw [e.symm_apply_apply]⟩
      subst hk
      let L : TangentSpace (𝓡 3) y →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (f (e.symm k)) y
      have h2 : ∀ l, L (Z l y) = (Pi.single l 1 : Fin n → ℝ) k := fun l => h1 l y hy.1 k
      change L (∑ l, c (e.symm l) y • Z l y) = c (e.symm k) y
      simp [map_sum, h2, Pi.single_apply]
    · exact absurd hi (mem_iInter.1 hy.2 ⟨i, hx⟩)
  exact ⟨Z, hZ, fun i x hx => h1 x i hx⟩

/-- The turn rate along a smooth field is continuous. -/
theorem continuous_turnRate {F : N → ℂ} {X : N → EuclideanSpace ℝ (Fin 3)}
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N)) :
    Continuous (turnRate X F) := by
  have hre : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F y).re :=
    Complex.reCLM.contDiff.contMDiff.comp hF
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hF
  exact (hre.continuous.mul (contMDiff_rateAlong him hX).continuous).sub
    (him.continuous.mul (contMDiff_rateAlong hre hX).continuous)

/-- **Fields from vectors.** If at each point of a closed set some vector turns a map, and at the
zeros of a function moves it at a given rate, there is a field that turns the map on the closed set
and moves the function at the given rate next to all its zeros. -/
theorem exists_field_of_vectors [T2Space N] [CompactSpace N] {h g : N → ℝ} {F : N → ℂ} {A : Set N}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F) (hA : IsClosed A)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hv : ∀ x ∈ A, ∃ v : EuclideanSpace ℝ (Fin 3),
      0 < turnRate (fun _ => v) F x ∧ (h x = 0 → rateAlong (fun _ => v) h x = g x)) :
    ∃ V : N → EuclideanSpace ℝ (Fin 3), ∃ d > 0,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 3) N)) ∧
      (∀ y ∈ A, 0 < turnRate V F y) ∧ ∀ y, |h y| ≤ d → rateAlong V h y = g y := by
  -- a field that increases the function next to its zeros
  obtain ⟨d₀, hd₀, h0⟩ := exists_subset_of_le (f := fun x => |h x|) hh.continuous.abs
    (Manifold.isOpen_setOf_mfderiv_ne_zero hh) fun x hx => hreg x (abs_nonpos_iff.1 hx)
  obtain ⟨Z₁, hZ₁, hr₁⟩ := exists_field_of_rates (ι := Unit) (f := fun _ => h) (c := fun _ _ => 1)
    (A := fun _ => {x | |h x| ≤ d₀}) (fun _ => hh) (fun _ => contMDiff_const)
    (fun _ => isClosed_le hh.continuous.abs continuous_const) fun x w => by
      by_cases hx : |h x| ≤ d₀
      · let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x
        obtain ⟨v, hv⟩ := LinearMap.surjective (f := D.toLinearMap) (fun e =>
          h0 x hx (ContinuousLinearMap.ext fun u => LinearMap.congr_fun e u)) (w ())
        exact ⟨v, fun _ _ => hv⟩
      · exact ⟨0, fun _ h => absurd h hx⟩
  -- the points with a field that turns the map, and with one that moves the function as well
  set S₁ := {x | ∃ Z : N → EuclideanSpace ℝ (Fin 3),
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 3) N)) ∧
    0 < turnRate Z F x ∧ ∀ y, |h y| ≤ d₀ → rateAlong Z h y = g y}
  have hop : ∀ {Z : N → EuclideanSpace ℝ (Fin 3)},
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 3) N)) →
        IsOpen {x | 0 < turnRate Z F x} := fun hZ =>
    isOpen_lt continuous_const (continuous_turnRate hF hZ)
  have hS₁ : IsOpen S₁ := isOpen_iff_mem_nhds.2 fun x ⟨Z, hZ, hx, hr⟩ =>
    mem_of_superset ((hop hZ).mem_nhds hx) fun y hy => ⟨Z, hZ, hy, hr⟩
  have hthrough : ∀ x ∈ A, ∃ Z : N → EuclideanSpace ℝ (Fin 3),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 3) N)) ∧
      0 < turnRate Z F x ∧ (h x = 0 → rateAlong Z h x = g x) := fun x hx => by
    obtain ⟨v, hv, hv1⟩ := hv x hx
    obtain ⟨Z, hZ, hZx⟩ := Manifold.exists_contMDiff_vectorField_apply_eq (I := 𝓡 3) x v
    refine ⟨fun y => Z y, hZ, ?_, fun h0 => ?_⟩
    · simpa only [turnRate, rateAlong, hZx] using hv
    · simpa only [rateAlong, hZx] using hv1 h0
  obtain ⟨d₁, hd₁, h1⟩ : ∃ d > 0, ∀ x ∈ A, |h x| ≤ d → x ∈ S₁ := by
    obtain ⟨d, hd, h1⟩ := (hA.inter hS₁.isClosed_compl).isCompact.exists_forall_le'
      (f := fun x => |h x|) (a := 0) hh.continuous.abs.continuousOn fun x hx => by
        refine (abs_nonneg _).lt_of_ne fun h2 => hx.2 ?_
        have hx0 := abs_eq_zero.1 h2.symm
        obtain ⟨Z, hZ, hZF, hZh⟩ := hthrough x hx.1
        refine ⟨fun y => Z y + (g y - rateAlong Z h y) • Z₁ y, hZ.add_section
          ((hg.sub (contMDiff_rateAlong hh hZ)).smul_section hZ₁), ?_, fun y hy => ?_⟩
        · rw [turnRate_add_smul, hZh hx0, sub_self, zero_mul, add_zero]
          exact hZF
        · rw [rateAlong_add_smul_right, hr₁ () y hy, mul_one, add_sub_cancel]
    exact ⟨d / 2, half_pos hd, fun x hx h2 => not_not.1 fun h3 => (h1 x ⟨hx, h3⟩).not_gt
        (h2.trans_lt (half_lt_self hd))⟩
  set d := min d₀ d₁
  have hd : 0 < d := by positivity
  obtain ⟨V, hV, hr⟩ := exists_field_of_local
    (C := fun y v => (y ∈ A → 0 < turnRate (fun _ => v) F y) ∧
      (|h y| ≤ d → rateAlong (fun _ => v) h y = g y))
    (fun y => (convex_imp _ (convex_turnRate_pos F y)).inter
      (convex_imp _ (convex_rateAlong_eq h y _))) fun x => by
    by_cases hxA : x ∈ A
    · rcases le_or_gt |h x| d with hx | hx
      · obtain ⟨Z, hZ, hZF, hZh⟩ := h1 x hxA (hx.trans (min_le_right _ _))
        exact ⟨_, (hop hZ).mem_nhds hZF, Z, hZ.contMDiffOn, fun y hy => ⟨fun _ => hy, fun h3 =>
          hZh y (h3.trans (min_le_left _ _))⟩⟩
      · obtain ⟨Z, hZ, hZF, -⟩ := hthrough x hxA
        exact ⟨_, inter_mem ((hop hZ).mem_nhds hZF)
          ((isOpen_lt continuous_const hh.continuous.abs).mem_nhds hx), Z, hZ.contMDiffOn,
          fun y hy => ⟨fun _ => hy.1, fun h3 => absurd hy.2 h3.not_gt⟩⟩
    · refine ⟨_, hA.isOpen_compl.mem_nhds hxA, fun y => g y • Z₁ y,
        (hg.smul_section hZ₁).contMDiffOn, fun y hy => ⟨fun h3 => absurd h3 hy, fun h3 => ?_⟩⟩
      have h4 := hr₁ () y (h3.trans (min_le_left _ _))
      let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y
      change D (g y • Z₁ y) = g y
      change D (Z₁ y) = 1 at h4
      rw [map_smul, h4, smul_eq_mul, mul_one]
  exact ⟨V, d, hd, hV, fun y hy => (hr y).1 hy, fun y => (hr y).2⟩

end FurtherProofs.PropertyP

end
