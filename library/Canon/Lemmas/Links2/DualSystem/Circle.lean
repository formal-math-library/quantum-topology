/-
The universal coverings of the circle and of the line, and actions on trees.
-/
import Canon.Hyperbolic.UniversalCovering
import Canon.Lemmas.Covering.OrbitSpace
import Canon.Published2.LocallyFlat.Bicollared
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Covering.AddCircle

/-!
# The universal covering of the circle

The real line is the universal covering of the circle `ℝ/ℤ`, with the translations by integers as
covering transformations, and the universal covering of itself.  The integers act on the line graph
by the multiples of a translation.
-/

open Filter Set Topology

noncomputable section

namespace Published2.DualSystem

/-- The integers act on the line by translations. -/
@[reducible] def lineAction : MulAction (Multiplicative ℤ) ℝ where
  smul m t := m.toAdd + t
  one_smul t := by
    change ((0 : ℤ) : ℝ) + t = t
    rw [Int.cast_zero, zero_add]
  mul_smul m n t := by
    change ((m.toAdd + n.toAdd : ℤ) : ℝ) + t = m.toAdd + (n.toAdd + t)
    rw [Int.cast_add, add_assoc]

attribute [local instance] lineAction

/-- The projection of the line onto the circle is a covering map whose covering transformations are
the translations by integers. -/
theorem isQuotientCoveringMap_line :
    IsQuotientCoveringMap (fun t : ℝ => (t : AddCircle (1 : ℝ))) (Multiplicative ℤ) := by
  have h := AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)
  refine { h.toIsQuotientMap with
    continuous_const_smul := fun m => continuous_const.add continuous_id
    apply_eq_iff_mem_orbit := ?_
    disjoint := ?_ }
  · intro s t
    rw [h.apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨⟨_, m, rfl⟩, rfl⟩
      exact ⟨Multiplicative.ofAdd m, by
        change (m : ℝ) + t = m • (1 : ℝ) + t
        simp⟩
    · rintro ⟨m, rfl⟩
      exact ⟨⟨_, m.toAdd, rfl⟩, by
        change m.toAdd • (1 : ℝ) + t = m.toAdd + t
        simp⟩
  · intro t
    obtain ⟨U, hU, h1⟩ := h.disjoint t
    refine ⟨U, hU, fun m hm => ?_⟩
    have h2 := h1 ⟨m.toAdd • (1 : ℝ), m.toAdd, rfl⟩ (by
      convert hm using 3
      rename_i s _
      change m.toAdd • (1 : ℝ) + s = m.toAdd + s
      simp)
    have h3 : m.toAdd • (1 : ℝ) = 0 := congrArg Subtype.val h2
    simpa using h3

/-- The line as the universal covering of the circle `ℝ/ℤ`. -/
def line : Hyperbolic.UniversalCovering.{0, 0} (AddCircle (1 : ℝ)) :=
  ⟨ℝ, Multiplicative ℤ, isQuotientCoveringMap_line.homeomorphQuotient,
    isQuotientCoveringMap_line.quotientMk,
    inferInstance, ((0 : ℝ) : AddCircle (1 : ℝ)), (0 : ℝ),
    isQuotientCoveringMap_line.homeomorphQuotient_apply 0⟩

/-- The covering projection of the line. -/
theorem line_proj (t : ℝ) : line.proj t = (t : AddCircle (1 : ℝ)) := rfl

/-- The covering transformations of the line. -/
theorem line_smul (m : ℤ) (t : ℝ) :
    (show line.Γ from Multiplicative.ofAdd m) • (show line.E from t) = (m + t : ℝ) := rfl

/-- An integer lies over the point `0` of the circle, and no other number does. -/
theorem coe_eq_zero_iff (t : ℝ) : (t : AddCircle (1 : ℝ)) = 0 ↔ ∃ n : ℤ, (n : ℝ) = t := by
  rw [AddCircle.coe_eq_zero_iff]
  simp

/-- Numbers between two integers that follow each other do not lie over `0`. -/
theorem coe_ne_zero {n : ℤ} {t : ℝ} (h : t ∈ Ioo (n : ℝ) (n + 1)) :
    (t : AddCircle (1 : ℝ)) ≠ 0 := by
  rw [Ne, coe_eq_zero_iff]
  rintro ⟨m, rfl⟩
  have h1 : n < m := by exact_mod_cast h.1
  have h2 : m < n + 1 := by exact_mod_cast h.2
  omega

/-- The values near an integer of a function that is constant on both sides. -/
theorem map_nhdsWithin_eq {V : Type*} {f : ℝ → V} {n : ℤ} {a b : V}
    (ha : ∀ t ∈ Ioo (n - 1 : ℝ) n, f t = a) (hb : ∀ t ∈ Ioo (n : ℝ) (n + 1), f t = b) :
    map f (𝓝[{t : ℝ | (t : AddCircle (1 : ℝ)) ∉ ({0} : Set (AddCircle (1 : ℝ)))}] (n : ℝ)) =
      𝓟 {a, b} := by
  have h1 : 𝓝[{t : ℝ | (t : AddCircle (1 : ℝ)) ∉ ({0} : Set (AddCircle (1 : ℝ)))}] (n : ℝ) =
      𝓝[<] (n : ℝ) ⊔ 𝓝[>] (n : ℝ) := by
    rw [nhdsLT_sup_nhdsGT]
    refine nhdsWithin_eq_nhdsWithin (s := Ioo (n - 1 : ℝ) (n + 1)) (by simp) isOpen_Ioo ?_
    ext t
    refine and_congr_left fun ht => not_congr ?_
    rw [mem_singleton_iff, mem_singleton_iff, coe_eq_zero_iff]
    constructor
    · rintro ⟨m, rfl⟩
      have h1 : n - 1 < m := by exact_mod_cast ht.1
      have h2 : m < n + 1 := by exact_mod_cast ht.2
      rw [show m = n by omega]
    · rintro rfl
      exact ⟨n, rfl⟩
  have h2 : map f (𝓝[<] (n : ℝ)) = pure a := by
    have h : f =ᶠ[𝓝[<] (n : ℝ)] fun _ => a :=
      mem_of_superset (Ioo_mem_nhdsLT (by linarith : (n - 1 : ℝ) < n)) ha
    rw [map_congr h, Filter.map_const]
  have h3 : map f (𝓝[>] (n : ℝ)) = pure b := by
    have h : f =ᶠ[𝓝[>] (n : ℝ)] fun _ => b :=
      mem_of_superset (Ioo_mem_nhdsGT (by linarith : (n : ℝ) < n + 1)) hb
    rw [map_congr h, Filter.map_const]
  rw [h1, Filter.map_sup, h2, h3, ← principal_singleton, ← principal_singleton, sup_principal]
  rfl

/-- A point of the circle `ℝ/ℤ` is locally bicollared. -/
theorem isLocallyBicollared_singleton :
    LocallyFlat.IsLocallyBicollared ({0} : Set (AddCircle (1 : ℝ))) := by
  have hpi := Real.pi_pos
  have h1 : IsOpenEmbedding fun t : ℝ => ((Real.arctan t / Real.pi : ℝ) : AddCircle (1 : ℝ)) := by
    refine .of_continuous_injective_isOpenMap
      ((AddCircle.continuous_mk' 1).comp (Real.continuous_arctan.div_const _)) ?_ ?_
    · have h2 : ∀ t : ℝ, Real.arctan t / Real.pi ∈ Ico (-(1 / 2) : ℝ) (-(1 / 2) + 1) := fun t => by
        have h3 := Real.neg_pi_div_two_lt_arctan t
        have h4 := Real.arctan_lt_pi_div_two t
        constructor
        · rw [le_div_iff₀ hpi]
          linarith
        · rw [div_lt_iff₀ hpi]
          linarith
      intro s t hst
      have h3 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (h2 s) (h2 t)).1 hst
      exact Real.arctan_injective ((div_left_inj' hpi.ne').1 h3)
    · simp only [div_eq_mul_inv]
      exact QuotientAddGroup.isOpenMap_coe.comp
        ((Homeomorph.mulRight₀ _ (inv_ne_zero hpi.ne')).isOpenMap.comp
          (Real.tanPartialHomeomorph.symm.isOpenEmbedding rfl).isOpenMap)
  rintro x rfl
  let _ : Unique ({0} ∩ univ : Set (AddCircle (1 : ℝ))) :=
    ⟨⟨⟨0, rfl, trivial⟩⟩, fun x => Subtype.ext x.2.1⟩
  refine ⟨univ, isOpen_univ, mem_univ _, ⟨⟨fun q => ((Real.arctan q.2 / Real.pi : ℝ) :
    AddCircle (1 : ℝ)), h1.continuous.comp continuous_snd⟩, h1.comp
      (Homeomorph.uniqueProd _ ℝ).isOpenEmbedding, ?_⟩⟩
  rintro ⟨x, rfl, -⟩
  simp

/-- The action of the covering transformations of the line on the integers in which the translation
by `m` adds `k m`. -/
@[reducible] def translation (k : ℤ) : MulAction line.Γ ℤ where
  smul m n := k * Multiplicative.toAdd (show Multiplicative ℤ from m) + n
  one_smul n := by
    change k * 0 + n = n
    rw [mul_zero, zero_add]
  mul_smul m n l := by
    change k * (_ + _) + l = k * _ + (k * _ + l)
    rw [mul_add, add_assoc]

/-- The trivial action of a group. -/
@[reducible] def trivialAction (Γ V : Type*) [Group Γ] : MulAction Γ V where
  smul _ v := v
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] trivialAction in
/-- The identity is a covering map whose only covering transformation is the identity. -/
theorem isQuotientCoveringMap_id (X : Type*) [TopologicalSpace X] :
    IsQuotientCoveringMap (id : X → X) Unit where
  toIsQuotientMap := .id
  continuous_const_smul _ := continuous_id
  apply_eq_iff_mem_orbit := by
    intro x y
    constructor
    · rintro rfl
      exact ⟨1, rfl⟩
    · rintro ⟨-, rfl⟩
      rfl
  disjoint _ := ⟨univ, univ_mem, fun _ _ => rfl⟩

attribute [local instance] trivialAction in
/-- The line as its own universal covering. -/
def ownCovering : Hyperbolic.UniversalCovering.{0, 0} ℝ :=
  ⟨ℝ, Unit, (isQuotientCoveringMap_id ℝ).homeomorphQuotient,
    (isQuotientCoveringMap_id ℝ).quotientMk, inferInstance, 0, 0,
    (isQuotientCoveringMap_id ℝ).homeomorphQuotient_apply 0⟩

/-- The covering projection of the line onto itself. -/
theorem ownCovering_proj (t : ℝ) : ownCovering.proj t = t := rfl

/-- The numbers `1`, `1/2`, `1/3`, … together with their limit. -/
def harmonicSet : Set ℝ :=
  {t | t = 0 ∨ ∃ n : ℕ, t = ((n : ℝ) + 1)⁻¹}

end Published2.DualSystem

end
