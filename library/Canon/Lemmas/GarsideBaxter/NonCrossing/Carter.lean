import Canon.Lemmas.GarsideBaxter.Artin.IncreasingFactorization
import Canon.Lemmas.GarsideBaxter.Artin.Interval
import Canon.Lemmas.GarsideBaxter.NonCrossing.FiniteType
import Canon.Lemmas.GarsideBaxter.NonCrossing.Parabolic
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Carter's lemma

In a finite Coxeter group the reflection length of `w` is the dimension of the image of `w - 1`.
In any Coxeter group the same formula holds for the elements that fix a point in the interior of
the Tits cone.

* `GarsideBaxter.range_sub_one_rootProd_le`, `GarsideBaxter.finrank_range_le_reflectionLength`:
  the half that holds in every Coxeter group.
* `GarsideBaxter.reflectionLength_eq_finrank`: Carter's lemma.
* `GarsideBaxter.reflectionLength_eq_finrank_of_mem_interior`: the elliptic elements.
-/

namespace GarsideBaxter

open Module Submodule LinearMap CoxeterMatrix

variable {B : Type*} {M : CoxeterMatrix B} [Fintype B] [DecidableEq B]

/-- A product of reflections moves vectors only in the span of their roots. -/
theorem range_sub_one_rootProd_le {as : List (B → ℝ)} (has : ∀ a ∈ as, IsRoot M a) :
    range (M.titsRepresentation (rootProd M as) - 1) ≤ span ℝ {x | x ∈ as} := by
  rintro _ ⟨y, rfl⟩
  rw [titsRepresentation_rootProd has, LinearMap.sub_apply, Module.End.one_apply, ← neg_sub]
  exact neg_mem (Triangular.sub_prod_mem_span as y)

omit [DecidableEq B] in
/-- The span of a list has dimension at most its length. -/
theorem finrank_span_setOf_mem_le (as : List (B → ℝ)) :
    finrank ℝ (span ℝ {x | x ∈ as}) ≤ as.length := by
  rw [show {x | x ∈ as} = (as.toFinset : Set (B → ℝ)) by ext; simp]
  exact (finrank_span_finset_le_card _).trans as.toFinset_card_le

variable (M) in
/-- The image of `w - 1` has dimension at most the reflection length of `w`. -/
theorem finrank_range_le_reflectionLength (w : M.Group) :
    finrank ℝ (range (M.titsRepresentation w - 1)) ≤ reflectionLength M.toCoxeterSystem w := by
  obtain ⟨as, has, hlen, rfl⟩ := exists_minimal_rootList w
  exact hlen ▸ (Submodule.finrank_mono (range_sub_one_rootProd_le fun a ha => (has a ha).1)).trans
    (finrank_span_setOf_mem_le as)

variable (M) in
omit [DecidableEq B] in
/-- Conjugate elements have images of the same dimension. -/
theorem finrank_range_sub_one_conj (g w : M.Group) :
    finrank ℝ (range (M.titsRepresentation (g * w * g⁻¹) - 1)) =
      finrank ℝ (range (M.titsRepresentation w - 1)) := by
  have key : ∀ g w : M.Group, finrank ℝ (range (M.titsRepresentation (g * w * g⁻¹) - 1)) ≤
      finrank ℝ (range (M.titsRepresentation w - 1)) := fun g w => by
    refine (Submodule.finrank_mono ?_).trans (finrank_map_le (M.titsRepresentation g) _)
    rintro _ ⟨y, rfl⟩
    exact ⟨_, ⟨M.titsRepresentation g⁻¹ y, rfl⟩, by simp⟩
  refine le_antisymm (key g w) ?_
  have := key g⁻¹ (g * w * g⁻¹)
  rwa [show g⁻¹ * (g * w * g⁻¹) * g⁻¹⁻¹ = w by group] at this

section Finite

variable [Finite M.Group]

variable (M) in
/-- The image of `w - 1` is the orthogonal of the fixed space. -/
theorem range_sub_one_eq_orthogonal (w : M.Group) :
    range (M.titsRepresentation w - 1) =
      LinearMap.BilinForm.orthogonal (cartanForm M) (ker (M.titsRepresentation w - 1)) := by
  refine eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨y, rfl⟩ x hx
    have h : M.titsRepresentation w x = x := sub_eq_zero.1 (mem_ker.1 hx)
    have := cartanForm_titsRepresentation M w x y
    rw [h] at this
    simp [this]
  · have hnd : (cartanForm M).Nondegenerate :=
      ⟨fun x hx => eq_zero_of_cartanForm_eq_zero M fun y => cartanForm_comm M x y ▸ hx y,
        fun x hx => eq_zero_of_cartanForm_eq_zero M hx⟩
    rw [LinearMap.BilinForm.finrank_orthogonal hnd]
    exact Nat.eq_sub_of_add_eq
      (LinearMap.finrank_range_add_finrank_ker (M.titsRepresentation w - 1 : Module.End ℝ (B → ℝ)))

/-- An element other than the identity moves some root. -/
theorem exists_isRoot_mem_range {w : M.Group} (hw : w ≠ 1) :
    ∃ α, IsRoot M α ∧ α ∈ range (M.titsRepresentation w - 1) := by
  let F := ker (M.titsRepresentation w - 1)
  let ι := {α : B → ℝ // IsRoot M α ∧ ∃ y ∈ F, cartanForm M α y ≠ 0}
  have : Finite ι := ((finite_setOf_isRoot M).subset fun _ h => h.1).to_subtype
  obtain ⟨x, hxF, hx⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists F
    (fun i : ι => cartanForm M i.1) fun i => i.2.2
  suffices h : ∃ α, IsRoot M α ∧ cartanForm M α x = 0 by
    obtain ⟨α, hα, h0⟩ := h
    refine ⟨α, hα, ?_⟩
    rw [range_sub_one_eq_orthogonal, LinearMap.BilinForm.mem_orthogonal_iff]
    intro y hy
    by_contra hne
    exact hx ⟨α, hα, y, hy, by simpa [cartanForm_comm M α y] using hne⟩ h0
  let φ : (B → ℝ) → (B → ℝ) := fun v s => cartanForm M v (Pi.single s 1)
  have hφ : ∀ g v, M.dualTitsRepresentation g (φ v) = φ (M.titsRepresentation g v) := fun g v => by
    funext s
    rw [M.dualTitsRepresentation_apply]
    calc _ = cartanForm M v (M.root g s) := by
          conv_rhs => rw [pi_eq_sum_univ' (M.root g s)]
          simp [φ]
      _ = φ (M.titsRepresentation g v) s := by
          simp only [φ, CoxeterMatrix.root]
          rw [← cartanForm_titsRepresentation M g v, Representation.self_inv_apply]
  obtain ⟨u, hu⟩ := M.exists_nonneg_of_finite (φ x)
  rw [hφ] at hu
  have hfix : M.dualTitsRepresentation (u * w * u⁻¹) (φ (M.titsRepresentation u x)) =
      φ (M.titsRepresentation u x) := by
    simp [hφ, show M.titsRepresentation w x = x from sub_eq_zero.1 (mem_ker.1 hxF)]
  have hmem := (M.eq_self_of_nonneg hu (w := u * w * u⁻¹) (hfix.symm ▸ hu)).2
  obtain ⟨s, hs⟩ : (zeroSet (φ (M.titsRepresentation u x))).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty.1 hne] at hmem
    simp [CoxeterSystem.parabolicSubgroup, hw] at hmem
  refine ⟨_, (isRoot_single M s).apply u⁻¹, ?_⟩
  rw [← cartanForm_titsRepresentation M u, Representation.self_inv_apply, cartanForm_comm]
  exact hs

/-- The reflection in a root of the image of `w - 1` lowers the dimension of the image by one. -/
theorem finrank_range_reflection_mul {w : M.Group} {α : B → ℝ} (hα : IsRoot M α)
    (hmem : α ∈ range (M.titsRepresentation w - 1)) :
    finrank ℝ (range (M.titsRepresentation (reflectionOf M α * w) - 1)) + 1 =
      finrank ℝ (range (M.titsRepresentation w - 1)) := by
  set t := reflectionOf M α with ht
  obtain ⟨u, hu⟩ := hmem
  rw [LinearMap.sub_apply, Module.End.one_apply, sub_eq_iff_eq_add'] at hu
  have hsq := cartanForm_titsRepresentation M w u u
  rw [hu] at hsq
  simp only [map_add, LinearMap.add_apply, hα.cartanForm_self, cartanForm_comm M u α] at hsq
  have horth : ∀ y ∈ ker (M.titsRepresentation w - 1), cartanForm M α y = 0 := fun y hy => by
    have : α ∈ range (M.titsRepresentation w - 1) := ⟨u, by simp [hu]⟩
    rw [range_sub_one_eq_orthogonal, LinearMap.BilinForm.mem_orthogonal_iff] at this
    exact cartanForm_comm M α y ▸ this y hy
  have hle : ker (M.titsRepresentation w - 1) ⊔ span ℝ {u} ≤
      ker (M.titsRepresentation (t * w) - 1) := by
    refine sup_le (fun y hy => ?_) ((span_singleton_le_iff_mem _ _).2 ?_)
    · have h : M.titsRepresentation w y = y := sub_eq_zero.1 (mem_ker.1 hy)
      simp [ht, titsRepresentation_reflectionOf hα, rootReflection_apply, h, horth y hy]
    · have h1 : cartanForm M α (u + α) = 1 := by
        rw [map_add, hα.cartanForm_self]
        linarith
      simp [ht, titsRepresentation_reflectionOf hα, rootReflection_apply, hu, h1]
  have hlt : ker (M.titsRepresentation w - 1) < ker (M.titsRepresentation (t * w) - 1) := by
    refine lt_of_le_of_ne (le_sup_left.trans hle) fun h => hα.ne_zero ?_
    have := h ▸ hle (mem_sup_right (mem_span_singleton_self u))
    simpa [hu] using this
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := finrank_range_add_finrank_ker (M.titsRepresentation w - 1 : Module.End ℝ (B → ℝ))
  have h3 := finrank_range_add_finrank_ker
    (M.titsRepresentation (t * w) - 1 : Module.End ℝ (B → ℝ))
  have h4 : finrank ℝ (range (M.titsRepresentation w - 1)) ≤
      finrank ℝ (range (M.titsRepresentation (t * w) - 1)) + 1 := by
    have hle' : range (M.titsRepresentation w - 1) ≤
        range (M.titsRepresentation (t * w) - 1) ⊔ span ℝ {α} := by
      rintro _ ⟨y, rfl⟩
      refine mem_sup.2 ⟨_, ⟨y, rfl⟩, cartanForm M α (M.titsRepresentation w y) • α,
        smul_mem _ _ (mem_span_singleton_self α), ?_⟩
      simp [ht, titsRepresentation_reflectionOf hα, rootReflection_apply]
      abel
    refine (Submodule.finrank_mono hle').trans ((finrank_add_le_finrank_add_finrank _ _).trans ?_)
    rw [finrank_span_singleton hα.ne_zero]
  omega

variable (M) in
/-- **Carter's lemma**: the reflection length is the dimension of the image of `w - 1`. -/
theorem reflectionLength_eq_finrank (w : M.Group) :
    reflectionLength M.toCoxeterSystem w = finrank ℝ (range (M.titsRepresentation w - 1)) := by
  refine le_antisymm ?_ (finrank_range_le_reflectionLength M w)
  induction hn : finrank ℝ (range (M.titsRepresentation w - 1)) using Nat.strong_induction_on
    generalizing w with
  | _ n ih =>
    by_cases hw : w = 1
    · simp [hw]
    obtain ⟨α, hα, hmem⟩ := exists_isRoot_mem_range hw
    have h := finrank_range_reflection_mul hα hmem
    have h2 := ih _ (by omega) (reflectionOf M α * w) rfl
    have h3 := reflectionLength_le_reflection_mul (isReflection_reflectionOf hα) w
    omega

end Finite

/-- **Carter's lemma for elliptic elements**: in any Coxeter group an element that fixes a point
in the interior of the Tits cone has as reflection length the dimension of its moved space. -/
theorem reflectionLength_eq_finrank_of_mem_interior {w : M.Group} {x : B → ℝ}
    (hx : x ∈ interior M.titsCone) (hw : M.dualTitsRepresentation w x = x) :
    reflectionLength M.toCoxeterSystem w = finrank ℝ (range (M.titsRepresentation w - 1)) := by
  classical
  refine le_antisymm ?_ (finrank_range_le_reflectionLength M w)
  obtain ⟨u, hu, hfin⟩ := M.mem_interior_titsCone_iff.1 hx
  set z := M.dualTitsRepresentation u x
  have hz : M.dualTitsRepresentation (u * w * u⁻¹) z = z := by
    conv_rhs => rw [show z = M.dualTitsRepresentation u x from rfl, ← hw]
    simp [z, ← Module.End.mul_apply, ← map_mul]
  have hmem := (M.eq_self_of_nonneg hu (w := u * w * u⁻¹) (hz.symm ▸ hu)).2
  rw [← range_restrictHom] at hmem
  obtain ⟨v, hv⟩ := hmem
  have := (M.finite_parabolicSubgroup_iff _).1 hfin
  rw [← reflectionLength_conj M.toCoxeterSystem u w, ← finrank_range_sub_one_conj M u w, ← hv]
  calc reflectionLength M.toCoxeterSystem (M.toCoxeterSystem.restrictHom (zeroSet z) v)
      ≤ reflectionLength (M.restrict (zeroSet z)).toCoxeterSystem v := by
        obtain ⟨ts, hlen, hts, rfl⟩ := exists_minimal_reflection_word _ v
        rw [map_list_prod, ← hlen, ← List.length_map (f := M.toCoxeterSystem.restrictHom _)]
        refine reflectionLength_prod_le _ fun t ht => ?_
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ht
        exact (isReflection_restrictHom_iff M _).2 (hts r hr)
    _ = finrank ℝ (range ((M.restrict (zeroSet z)).titsRepresentation v - 1)) :=
        reflectionLength_eq_finrank _ v
    _ ≤ _ := by
        rw [(equivMapOfInjective _ (extendRoot_injective (zeroSet z)) _).finrank_eq]
        refine Submodule.finrank_mono ?_
        rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
        exact ⟨extendRoot _ y, by simp [titsRepresentation_restrictHom, map_sub]⟩

end GarsideBaxter
