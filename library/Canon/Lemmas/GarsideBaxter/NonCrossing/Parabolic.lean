import Canon.Lemmas.Coxeter.ArtinKPiOne.TitsInterior
import Canon.Lemmas.GarsideBaxter.Artin.Euler

/-!
# Roots and reflections of a standard parabolic subgroup

An element of the Coxeter group lies in `W_T` exactly when it moves every vector inside the span
of the basis vectors of `T`. Hence a root supported in `T` is a root of the subsystem on `T`, and
a reflection in `W_T` is a reflection of the subsystem.

* `GarsideBaxter.mem_parabolicSubgroup_iff`: the criterion.
* `GarsideBaxter.extendRoot`: vectors of the subsystem as vectors of `V`.
* `GarsideBaxter.isRoot_extendRoot_iff`, `GarsideBaxter.IsRoot.reflectionOf_mem_parabolic`.
* `GarsideBaxter.isReflection_restrictHom_iff`: reflections of the subsystem.
-/

namespace GarsideBaxter

open CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B) (T : Set B)

/-- A vector in the coordinates of `T`, extended by zero. -/
noncomputable def extendRoot : (T → ℝ) →ₗ[ℝ] (B → ℝ) :=
  Function.ExtendByZero.linearMap ℝ (Subtype.val : T → B)

/-- The extension keeps the coordinates in `T`. -/
@[simp] theorem extendRoot_coe (v : T → ℝ) (t : T) : extendRoot T v t = v t :=
  Subtype.val_injective.extend_apply v (0 : B → ℝ) t

/-- The extension vanishes outside `T`. -/
theorem extendRoot_of_notMem (v : T → ℝ) {b : B} (hb : b ∉ T) : extendRoot T v b = 0 :=
  Function.extend_apply' v (0 : B → ℝ) b fun ⟨t, ht⟩ => hb (ht ▸ t.2)

/-- The extension is injective. -/
theorem extendRoot_injective : Function.Injective (extendRoot T) := fun v w h =>
  funext fun t => by simpa using congrFun h t

/-- A vector that vanishes outside `T` is the extension of its coordinates in `T`. -/
theorem extendRoot_restrict {v : B → ℝ} (hv : ∀ b ∉ T, v b = 0) :
    extendRoot T (fun t : T => v t) = v :=
  funext fun b => by
    by_cases hb : b ∈ T
    · exact extendRoot_coe T _ ⟨b, hb⟩
    · rw [extendRoot_of_notMem T _ hb, hv b hb]

/-- The extension of a basis vector. -/
theorem extendRoot_single [DecidableEq B] [DecidableEq T] (t : T) (c : ℝ) :
    extendRoot T (Pi.single t c) = Pi.single (t : B) c :=
  funext fun b => by
    by_cases hb : b ∈ T
    · rw [show b = ((⟨b, hb⟩ : T) : B) from rfl, extendRoot_coe]
      simp [Pi.single_apply, Subtype.ext_iff]
    · have hne : b ≠ (t : B) := fun h => hb (by rw [h]; exact t.2)
      rw [extendRoot_of_notMem T _ hb, Pi.single_eq_of_ne hne]

variable [Fintype B] [DecidableEq B]

/-- An element lies in `W_T` exactly when it changes no coordinate outside `T`. -/
theorem mem_parabolicSubgroup_iff {w : M.Group} :
    w ∈ M.toCoxeterSystem.parabolicSubgroup T ↔
      ∀ v : B → ℝ, ∀ b ∉ T, M.titsRepresentation w v b = v b := by
  constructor
  · intro hw
    induction hw using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨s, hs, rfl⟩ := hg
      intro v b hb
      simp [M.toCoxeterSystem_simple, titsRepresentation_simple, rootReflection_apply,
        show b ≠ s from fun h => hb (h ▸ hs)]
    | one => simp
    | mul g h _ _ ihg ihh => intro v b hb; simp [ihg _ b hb, ihh _ b hb]
    | inv g _ ih =>
      intro v b hb
      simpa using (ih (M.titsRepresentation g⁻¹ v) b hb).symm
  · intro h
    classical
    set x : B → ℝ := fun b => if b ∈ T then 0 else 1 with hx
    have hT : zeroSet x = T := by ext b; by_cases hb : b ∈ T <;> simp [zeroSet, x, hb]
    have hfix : M.dualTitsRepresentation w⁻¹ x = x := by
      funext s
      rw [M.dualTitsRepresentation_apply]
      simp only [CoxeterMatrix.root, inv_inv]
      have : ∀ r, M.titsRepresentation w (Pi.single s 1) r * x r =
          (Pi.single s 1 : B → ℝ) r * x r := fun r => by
        by_cases hr : r ∈ T
        · simp [x, hr]
        · rw [h _ r hr]
      simp [this, Pi.single_apply]
    have hx0 : 0 ≤ x := fun b => by by_cases hb : b ∈ T <;> simp [x, hb]
    have := (M.eq_self_of_nonneg hx0 (w := w⁻¹) (by rw [hfix]; exact hx0)).2
    rw [hT] at this
    simpa using inv_mem this

variable {M T}

/-- The reflection in a root supported in `T` lies in `W_T`. -/
theorem IsRoot.reflectionOf_mem_parabolic {α : B → ℝ} (h : IsRoot M α)
    (hs : ∀ b ∉ T, α b = 0) : reflectionOf M α ∈ M.toCoxeterSystem.parabolicSubgroup T := by
  rw [mem_parabolicSubgroup_iff]
  intro v b hb
  simp [titsRepresentation_reflectionOf h, rootReflection_apply, hs b hb]

/-- A root whose reflection lies in `W_T` is supported in `T`. -/
theorem IsRoot.apply_eq_zero_of_mem_parabolic {α : B → ℝ} (h : IsRoot M α)
    (hm : reflectionOf M α ∈ M.toCoxeterSystem.parabolicSubgroup T) {b : B} (hb : b ∉ T) :
    α b = 0 := by
  have := (mem_parabolicSubgroup_iff M T).1 hm α b hb
  rw [titsRepresentation_reflectionOf h, rootReflection_self h, Pi.neg_apply] at this
  linarith

variable (M T) [Fintype T] [DecidableEq T]

/-- The subsystem acts on the extended vectors as it does on its own space. -/
theorem titsRepresentation_restrictHom (w : (M.restrict T).Group) (v : T → ℝ) :
    M.titsRepresentation (M.toCoxeterSystem.restrictHom T w) (extendRoot T v) =
      extendRoot T ((M.restrict T).titsRepresentation w v) := by
  induction w using (M.restrict T).toCoxeterSystem.simple_induction_left with
  | one => simp
  | mul_simple_left g i ih =>
    simp only [toCoxeterSystem_simple, map_mul, Module.End.mul_apply, restrictHom_simple, ih]
    set u := (M.restrict T).titsRepresentation g v
    have hform : cartanForm M (Pi.single (i : B) 1) (extendRoot T u) =
        cartanForm (M.restrict T) (Pi.single i 1) u := by
      rw [pi_eq_sum_univ' u, map_sum, map_sum, map_sum]
      exact Finset.sum_congr rfl fun t _ => by
        simp [extendRoot_single, cartanForm_single, geometricCartanMatrix_restrict]
    rw [titsRepresentation_simple, titsRepresentation_simple, rootReflection_apply,
      rootReflection_apply, hform, map_sub, map_smul, extendRoot_single]

/-- The roots of the subsystem are the roots supported in `T`. -/
theorem isRoot_extendRoot_iff {α : T → ℝ} :
    IsRoot M (extendRoot T α) ↔ IsRoot (M.restrict T) α := by
  refine ⟨fun h => ?_, fun ⟨w, s, hα⟩ => ⟨M.toCoxeterSystem.restrictHom T w, s, by
    rw [← hα, ← extendRoot_single, titsRepresentation_restrictHom]⟩⟩
  suffices key : ∀ β : B → ℝ, IsRoot M β → 0 ≤ β → (∀ b ∉ T, β b = 0) →
      IsRoot (M.restrict T) fun t : T => β t by
    rcases h.nonneg_or_nonpos with hp | hp
    · simpa using key _ h hp fun b hb => extendRoot_of_notMem T α hb
    · have := (key _ h.neg (neg_nonneg.2 hp) fun b hb => by
        simp [extendRoot_of_notMem T α hb]).neg
      simpa [Pi.neg_def] using this
  intro β hβ hp hs
  obtain ⟨ω, hω, -, hprod⟩ :=
    M.exists_isReduced_of_mem_parabolicSubgroup (hβ.reflectionOf_mem_parabolic hs)
  have hinv : M.titsRepresentation (M.toCoxeterSystem.wordProd ω)⁻¹ β ≤ 0 := by
    rw [hprod, inv_eq_of_mul_eq_one_right (reflectionOf_mul_self hβ),
      titsRepresentation_reflectionOf hβ, rootReflection_self hβ]
    exact neg_nonpos.2 hp
  obtain ⟨⟨j, hj⟩, hβj⟩ := exists_prefix_of_wordProd_inv_nonpos M ω hβ hp hinv
  have hjT : ω[j] ∈ T := hω _ (List.getElem_mem hj)
  obtain ⟨u, hu⟩ : M.toCoxeterSystem.wordProd (ω.take j) ∈
      (M.toCoxeterSystem.restrictHom T).range := by
    rw [range_restrictHom]
    refine Subgroup.list_prod_mem _ fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact Subgroup.subset_closure ⟨a, hω a (List.mem_of_mem_take ha), rfl⟩
  refine ⟨u, ⟨ω[j], hjT⟩, extendRoot_injective T ?_⟩
  rw [← titsRepresentation_restrictHom, extendRoot_single, extendRoot_restrict T hs, hu]
  exact hβj.symm

/-- The embedding of a subsystem sends the reflection of a root to that of its extension. -/
theorem restrictHom_reflectionOf {α : T → ℝ} (h : IsRoot (M.restrict T) α) :
    M.toCoxeterSystem.restrictHom T (reflectionOf (M.restrict T) α) =
      reflectionOf M (extendRoot T α) := by
  obtain ⟨w, s, rfl⟩ := h
  rw [reflectionOf_titsRepresentation (isRoot_single _ s), reflectionOf_single,
    ← titsRepresentation_restrictHom, extendRoot_single,
    reflectionOf_titsRepresentation (isRoot_single M _), reflectionOf_single]
  simp [restrictHom_simple]

/-- The reflections of the subsystem are the reflections in `W_T`. -/
theorem isReflection_restrictHom_iff {w : (M.restrict T).Group} :
    M.toCoxeterSystem.IsReflection (M.toCoxeterSystem.restrictHom T w) ↔
      (M.restrict T).toCoxeterSystem.IsReflection w := by
  constructor
  · intro h
    obtain ⟨β, hβ, -, hw⟩ := isReflection_iff.1 h
    have hs : ∀ b ∉ T, β b = 0 := fun b hb => hβ.apply_eq_zero_of_mem_parabolic
      (by rw [hw, ← range_restrictHom]; exact ⟨w, rfl⟩) hb
    rw [← extendRoot_restrict T hs, ← restrictHom_reflectionOf M T
      ((isRoot_extendRoot_iff M T).1 (by rwa [extendRoot_restrict T hs]))] at hw
    rw [← M.restrictHom_injective T hw]
    exact isReflection_reflectionOf
      ((isRoot_extendRoot_iff M T).1 (by rwa [extendRoot_restrict T hs]))
  · intro h
    obtain ⟨α, hα, -, rfl⟩ := isReflection_iff.1 h
    rw [restrictHom_reflectionOf M T hα]
    exact isReflection_reflectionOf ((isRoot_extendRoot_iff M T).2 hα)

end GarsideBaxter
