import Canon.Lemmas.LinearAlgebra.AdjacentOperatorBraid
import Canon.Lemmas.Links2.Proofs.LieSuper.FormData
import Canon.Published2.SuperForm.Brauer
import Canon.Published2.SuperForm.Orthosymplectic

/-!
# Orthosymplectic forms and Brauer generators in coordinates

A `LieSuper.FormData` records a form on a super vector space by its values on a homogeneous basis
in which each vector pairs with exactly one vector, with value `1` or `-1`.  These are the official
orthosymplectic forms with such a basis, and the contractions `LieSuper.FormData.e₁` and
`LieSuper.FormData.e₂` are the official Brauer generators on tensors with four factors.

## Main results

* `Published2.Links.SuperForm.exists_formData_iff`
* `Published2.Links.SuperForm.coordinates_brauerGenerator_zero`,
  `Published2.Links.SuperForm.coordinates_brauerGenerator_one`
-/

open scoped TensorProduct

namespace Published2.Links.SuperForm

open Published2.SuperForm

variable {K : Type*} [Field K] {I : Type*} {V : Type*} [AddCommGroup V] [Module K V]

/-- A bilinear form that vanishes on the basis vectors of degrees `i` and `j` vanishes on all
vectors of these degrees. -/
theorem apply_eq_zero_of_basis (S : SuperVectorSpace K V) {b : Module.Basis I K V} {ε : I → ZMod 2}
    (hb : ∀ a, b a ∈ S.part (ε a)) {i j : ZMod 2} {D : LinearMap.BilinForm K V}
    (h : ∀ a c, ε a = i → ε c = j → D (b a) (b c) = 0) {x y : V} (hx : x ∈ S.part i)
    (hy : y ∈ S.part j) : D x y = 0 := by
  refine LinearMap.eqOn_span (f := D.flip y) (g := 0) ?_ (mem_span_of_mem_part S.isCompl hb hx)
  rintro _ ⟨a, ha, rfl⟩
  refine LinearMap.eqOn_span (f := D (b a)) (g := 0) ?_ (mem_span_of_mem_part S.isCompl hb hy)
  rintro _ ⟨c, hc, rfl⟩
  exact h a c ha hc

variable [DecidableEq I]

/-- The form of a `LieSuper.FormData` is orthosymplectic. -/
theorem isOrthosymplectic_of_formData [Finite I] (S : SuperVectorSpace K V) (b : Module.Basis I K V)
    (F : LieSuper.FormData K I) (hb : ∀ a, b a ∈ S.part (F.ε a)) (B : LinearMap.BilinForm K V)
    (hB : ∀ a c, B (b a) (b c) = F.G a c) : IsOrthosymplectic S B := by
  have hG : ∀ a c, F.ε a ≠ F.ε c → F.G a c = 0 := fun a c h => by
    rw [LieSuper.FormData.G, if_neg]
    rintro rfl
    exact h (F.ε_bar a).symm
  have hs : ∀ a c, F.G c a = F.sg a * F.G a c := fun a c => by
    rw [LieSuper.FormData.G, LieSuper.FormData.G]
    by_cases h : c = F.bar a
    · rw [if_pos h, if_pos (F.eq_bar_iff.1 h), h, F.γ_bar']
    · rw [if_neg h, if_neg fun h' => h (F.eq_bar_iff.1 h'), mul_zero]
  have hγ : ∀ a, F.γ a ≠ 0 := fun a h => by simpa [h] using F.γ_mul_self a
  have := Fintype.ofFinite I
  refine ⟨⟨fun x hx => b.ext_elem fun a => ?_, fun y hy => b.ext_elem fun a => ?_⟩,
    fun x hx y hy => ⟨?_, ?_⟩, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
  · have := hx (b (F.bar a))
    rw [← b.sum_repr x, map_sum, LinearMap.sum_apply] at this
    simpa [hB, LieSuper.FormData.G, F.bar_inj, hγ] using this
  · have := hy (b (F.bar a))
    rw [← b.sum_repr y, map_sum] at this
    simpa [hB, LieSuper.FormData.G, hγ] using this
  · exact apply_eq_zero_of_basis S hb (fun a c ha hc => by rw [hB, hG]; simp [ha, hc]) hx hy
  · exact apply_eq_zero_of_basis S hb (fun a c ha hc => by rw [hB, hG]; simp [ha, hc]) hy hx
  · refine sub_eq_zero.1 (apply_eq_zero_of_basis (D := B - B.flip) S hb (fun a c ha _ => ?_) hx hy)
    simp [hB, hs a c, LieSuper.FormData.sg, ha]
  · refine eq_neg_of_add_eq_zero_left
      (apply_eq_zero_of_basis (D := B + B.flip) S hb (fun a c ha _ => ?_) hx hy)
    simp [hB, hs a c, LieSuper.FormData.sg, ha]

/-- **Orthosymplectic forms agree.**  In a homogeneous basis of a super vector space the forms that
`LieSuper.FormData` records are the official orthosymplectic forms for which each basis vector
pairs with exactly one basis vector, and this with the value `1` or `-1`. -/
theorem exists_formData_iff [Finite I] (S : SuperVectorSpace K V) (b : Module.Basis I K V)
    {ε : I → ZMod 2} (hb : ∀ a, b a ∈ S.part (ε a)) (B : LinearMap.BilinForm K V) :
    (∃ F : LieSuper.FormData K I, F.ε = ε ∧ ∀ a c, B (b a) (b c) = F.G a c) ↔
      IsOrthosymplectic S B ∧ ∀ a, ∃ c, (B (b a) (b c) = 1 ∨ B (b a) (b c) = -1) ∧
        ∀ d, d ≠ c → B (b a) (b d) = 0 := by
  constructor
  · rintro ⟨F, rfl, hB⟩
    refine ⟨isOrthosymplectic_of_formData S b F hb B hB, fun a => ⟨F.bar a, ?_, fun d hd => ?_⟩⟩
    · simpa [hB, LieSuper.FormData.G] using F.γ_cases a
    · simp [hB, LieSuper.FormData.G, hd]
  · rintro ⟨h, hc⟩
    choose bar hbar hbar₀ using hc
    have two : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
    have hne : ∀ a, B (b a) (b (bar a)) ≠ 0 := fun a h' => by
      rcases hbar a with h'' | h'' <;> simp [h'] at h''
    have hε : ∀ a, ε (bar a) = ε a := fun a => by
      by_contra h'
      have h1 := hb a
      have h2 := hb (bar a)
      rcases two (ε a) with h3 | h3 <;> rcases two (ε (bar a)) with h4 | h4
      · exact h' (h4.trans h3.symm)
      · rw [h3] at h1
        rw [h4] at h2
        exact hne a (h.orthogonal _ h1 _ h2).1
      · rw [h3] at h1
        rw [h4] at h2
        exact hne a (h.orthogonal _ h2 _ h1).2
      · exact h' (h4.trans h3.symm)
    have hsymm : ∀ a, B (b (bar a)) (b a) = (if ε a = 1 then -1 else 1) * B (b a) (b (bar a)) :=
      fun a => by
        have h1 := hb a
        have h2 := hb (bar a)
        rw [hε] at h2
        rcases two (ε a) with h3 | h3
        · rw [h3] at h1 h2
          simp [h3, h.symm _ h2 _ h1]
        · rw [h3] at h1 h2
          simp [h3, h.skew _ h2 _ h1]
    have hbb : ∀ a, bar (bar a) = a := fun a => by
      by_contra h'
      have h1 := hbar₀ (bar a) a (Ne.symm h')
      rw [hsymm] at h1
      split_ifs at h1 <;> simp [hne] at h1
    refine ⟨⟨ε, bar, fun a => B (b a) (b (bar a)), hbb, hε, fun a => ?_, fun a => ?_⟩, rfl,
      fun a c => ?_⟩
    · rcases hbar a with h' | h' <;> simp [h']
    · rw [hbb, hsymm]
    · rw [LieSuper.FormData.G]
      split_ifs with h'
      · rw [h']
      · exact hbar₀ a c h'

variable [Fintype I] [FiniteDimensional K V]

/-- The inverse of the form of a `LieSuper.FormData`. -/
theorem casimirTensor_formData (b : Module.Basis I K V) (F : LieSuper.FormData K I)
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate) (hF : ∀ a c, B (b a) (b c) = F.G a c) :
    B.casimirTensor hB = ∑ a, b a ⊗ₜ (F.γ (F.bar a) • b (F.bar a)) := by
  let f := Module.finBasis K V
  have hb : ∀ a v, B (b (F.bar a)) v = F.γ (F.bar a) * b.repr v a := fun a v => by
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp [hF, LieSuper.FormData.G, mul_comm]
  have hd : ∀ a, F.γ (F.bar a) • b (F.bar a) = ∑ j, b.repr (f j) a • B.dualBasis hB f j :=
    fun a => by
      rw [← (B.dualBasis hB f).sum_repr (F.γ (F.bar a) • b (F.bar a))]
      refine Finset.sum_congr rfl fun j _ => congrArg (· • _) ?_
      rw [LinearMap.BilinForm.dualBasis_repr_apply, map_smul, LinearMap.smul_apply, hb, smul_eq_mul,
        F.γ_mul_self_mul]
  simp only [hd, TensorProduct.tmul_sum, ← TensorProduct.smul_tmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← TensorProduct.sum_tmul, b.sum_repr]

/-- The operator of the official Brauer generator on the product of two basis vectors. -/
theorem contraction_tmul_formData (b : Module.Basis I K V) (F : LieSuper.FormData K I)
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate) (hF : ∀ a c, B (b a) (b c) = F.G a c)
    (a c : I) : contraction B hB (b a ⊗ₜ b c) =
      F.G a c • ∑ q, b q ⊗ₜ (F.γ (F.bar q) • b (F.bar q)) := by
  rw [← casimirTensor_formData b F B hB hF, ← hF]
  rfl

/-- The value of the form at the places `p` and `q` times the entry of the inverse form at `a` and
`c`, written with the coordinates of basis vectors. -/
theorem sum_single_formData (F : LieSuper.FormData K I) (p q a c : I) (r : K) :
    F.G p q * ∑ x, F.γ (F.bar x) *
        (Finsupp.single x (1 : K) a * Finsupp.single (F.bar x) (1 : K) c * r) =
      F.Gi a c * ∑ x, F.γ x *
        (Finsupp.single p (1 : K) x * Finsupp.single q (1 : K) (F.bar x) * r) := by
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [Finsupp.single_eq_of_ne hx.symm]) (by simp),
    Finset.sum_eq_single p (fun x _ hx => by simp [Finsupp.single_eq_of_ne hx]) (by simp)]
  simp only [Finsupp.single_apply, LieSuper.FormData.G, LieSuper.FormData.Gi, @eq_comm _ c,
    @eq_comm _ q]
  split_ifs <;> simp [mul_left_comm]

/-- **Contractions of the first two places agree**: in coordinates the official Brauer generator on
the first two of four factors is `LieSuper.FormData.e₁`. -/
theorem coordinates_brauerGenerator_zero (b : Module.Basis I K V) (F : LieSuper.FormData K I)
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate) (hF : ∀ a c, B (b a) (b c) = F.G a c)
    (t : ⨂[K]^4 V) :
    coordinates b (brauerGenerator B hB 4 0 t) = F.e₁ (coordinates b t) := by
  refine LinearMap.congr_fun (f := coordinates b ∘ₗ brauerGenerator B hB 4 0)
    (g := F.e₁ ∘ₗ coordinates b) ((Basis.piTensorProduct fun _ : Fin 4 => b).ext fun p => ?_) t
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Basis.piTensorProduct_apply, brauerGenerator,
    TensorPower.adjacentOperator_tprod (a := 0) (b := 1) 0 (by decide) rfl rfl,
    contraction_tmul_formData b F B hB hF, map_smul, map_smul, map_sum, map_sum]
  funext a c d e
  have := sum_single_formData F (p 0) (p 1) a c
    (Finsupp.single (p 2) (1 : K) d * Finsupp.single (p 3) (1 : K) e)
  simpa [TensorPower.insertTwo_tmul, coordinates_tprod, mul_assoc] using this

/-- **Contractions of the two places in the middle agree**: in coordinates the official Brauer
generator on the second and the third of four factors is `LieSuper.FormData.e₂`. -/
theorem coordinates_brauerGenerator_one (b : Module.Basis I K V) (F : LieSuper.FormData K I)
    (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate) (hF : ∀ a c, B (b a) (b c) = F.G a c)
    (t : ⨂[K]^4 V) :
    coordinates b (brauerGenerator B hB 4 1 t) = F.e₂ (coordinates b t) := by
  refine LinearMap.congr_fun (f := coordinates b ∘ₗ brauerGenerator B hB 4 1)
    (g := F.e₂ ∘ₗ coordinates b) ((Basis.piTensorProduct fun _ : Fin 4 => b).ext fun p => ?_) t
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Basis.piTensorProduct_apply, brauerGenerator,
    TensorPower.adjacentOperator_tprod (a := 1) (b := 2) 1 (by decide) rfl rfl,
    contraction_tmul_formData b F B hB hF, map_smul, map_smul, map_sum, map_sum]
  funext a c d e
  have := sum_single_formData F (p 1) (p 2) c d
    (Finsupp.single (p 0) (1 : K) a * Finsupp.single (p 3) (1 : K) e)
  simpa [TensorPower.insertTwo_tmul, coordinates_tprod, mul_assoc, mul_left_comm] using this

end Published2.Links.SuperForm
