/-
The trilinear candidates for the displacement of a Torelli automorphism of a free group.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.GroupTheory.ExponentVector
import Canon.Lemmas.GroupTheory.JohnsonTransition
import Canon.Lemmas.GroupTheory.LowerCentralCommutator
import Canon.Lemmas.GroupTheory.MagnusLie
import Canon.Lemmas.LaurentPolynomial.Units
import Mathlib

/-!
# Displacements of automorphisms and the trilinear map of Johnson

Let `F` be free on `a i`, `b i`, let `Q` be its quotient by the term `2` of the lower central
series and `H` the free abelian group on the generators.  An automorphism of `F` is displaced by
a linear map `T : H → Z(Q)` when it is trivial on `H` and multiplies the class of each `f` by `T`
of the exponents of `f`.  Three vectors `u v w` of `H` give the map
`y ↦ ω(u, y) [v, w] + ω(v, y) [w, u] + ω(w, y) [u, v]`, with `ω` the standard symplectic form.

## Main results

* `Surface.Johnson.isDisplacement_of_generators`: it is enough to look at the generators.
* `Surface.Johnson.IsDisplacement.conj`: conjugation transports `trilinear u v w`.
* `Surface.Johnson.displacementGroup`: the maps that displace some element of a subgroup.
-/

open scoped commutatorElement IsMulCommutative

noncomputable section

namespace Surface.Johnson

variable {g : ℕ}

variable (g) in
/-- The free abelian group on the generators of the surface group. -/
abbrev Homology : Type := (Fin g ⊕ Fin g) →₀ ℤ

variable (g) in
/-- The quotient of the free group by the term `2` of its lower central series. -/
abbrev SecondQuotient : Type :=
  FreeGroup (Fin g ⊕ Fin g) ⧸ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2

variable (g) in
/-- The centre of the quotient, written additively. -/
abbrev Values : Type := Additive (Subgroup.center (SecondQuotient g))

/-- The exponents of an element. -/
abbrev expo (f : FreeGroup (Fin g ⊕ Fin g)) : Homology g :=
  (FreeGroup.exponentVector (Fin g ⊕ Fin g) f).toAdd

/-- The class of an element. -/
abbrev cls : FreeGroup (Fin g ⊕ Fin g) →* SecondQuotient g := QuotientGroup.mk' _

/-- The group element of a value. -/
def val (n : Values g) : SecondQuotient g := (Additive.toMul n : Subgroup.center (SecondQuotient g))

@[simp] theorem val_zero : val (0 : Values g) = 1 := rfl

@[simp] theorem val_add (m n : Values g) : val (m + n) = val m * val n := rfl

@[simp] theorem val_neg (n : Values g) : val (-n) = (val n)⁻¹ := rfl

@[simp] theorem val_zsmul (k : ℤ) (n : Values g) : val (k • n) = val n ^ k := rfl

theorem val_comm (n : Values g) (q : SecondQuotient g) : val n * q = q * val n :=
  (Subgroup.mem_center_iff.1 (Additive.toMul n).2 q).symm

@[simp] theorem expo_of (x : Fin g ⊕ Fin g) : expo (FreeGroup.of x) = Finsupp.single x 1 := by
  simp [expo, FreeGroup.exponentVector]

@[simp] theorem expo_one : expo (1 : FreeGroup (Fin g ⊕ Fin g)) = 0 := by simp [expo]

@[simp] theorem expo_mul (a b : FreeGroup (Fin g ⊕ Fin g)) : expo (a * b) = expo a + expo b := by
  simp [expo]

@[simp] theorem expo_inv (a : FreeGroup (Fin g ⊕ Fin g)) : expo a⁻¹ = -expo a := by simp [expo]

/-- The exponents of an image are the linear image of the exponents. -/
theorem expo_map (φ : FreeGroup (Fin g ⊕ Fin g) →* FreeGroup (Fin g ⊕ Fin g))
    (f : FreeGroup (Fin g ⊕ Fin g)) : expo (φ f) = FreeGroup.linMap φ (expo f) := by
  induction f using FreeGroup.induction_on with
  | C1 => simp
  | of x => simp [FreeGroup.linMap]
  | inv_of x ih => simp [ih]
  | mul a b ha hb => simp [ha, hb]

/-- A commutator is central in the quotient. -/
theorem commutator_mem_center (a b : FreeGroup (Fin g ⊕ Fin g)) :
    cls ⁅a, b⁆ ∈ Subgroup.center (SecondQuotient g) :=
  Subgroup.mem_center_iff.2 fun q => by
    obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective _ q
    exact (Group.LowerCentralGraded.commute_mk (i := 1) (j := 0)
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))
      (Subgroup.mem_top f) le_rfl).eq.symm

/-- The bracket of the free abelian group with values in the centre of the quotient. -/
def bracket : Homology g →ₗ[ℤ] Homology g →ₗ[ℤ] Values g :=
  Finsupp.linearCombination ℤ fun p => Finsupp.linearCombination ℤ fun q =>
    Additive.ofMul ⟨cls ⁅FreeGroup.of p, FreeGroup.of q⁆, commutator_mem_center _ _⟩

theorem val_bracket_single (p q : Fin g ⊕ Fin g) :
    val (bracket (Finsupp.single p 1) (Finsupp.single q 1)) =
      cls ⁅FreeGroup.of p, FreeGroup.of q⁆ := by
  simp [bracket, val]

/-- The class of a commutator is the bracket of the exponents. -/
theorem cls_commutator (a b : FreeGroup (Fin g ⊕ Fin g)) :
    cls ⁅a, b⁆ = val (bracket (expo a) (expo b)) := by
  have hl : ∀ a a' b : FreeGroup (Fin g ⊕ Fin g), cls ⁅a * a', b⁆ = cls ⁅a, b⁆ * cls ⁅a', b⁆ :=
    fun a a' b => Group.LowerCentralGraded.mk_commutator_mul_left (i := 0) (j := 0)
      (Subgroup.mem_top a) (Subgroup.mem_top a') (Subgroup.mem_top b)
  have hr : ∀ a b b' : FreeGroup (Fin g ⊕ Fin g), cls ⁅a, b * b'⁆ = cls ⁅a, b⁆ * cls ⁅a, b'⁆ :=
    fun a b b' => Group.LowerCentralGraded.mk_commutator_mul_right (i := 0) (j := 0)
      (Subgroup.mem_top a) (Subgroup.mem_top b) (Subgroup.mem_top b')
  have hl1 : ∀ a b : FreeGroup (Fin g ⊕ Fin g), cls ⁅a⁻¹, b⁆ = (cls ⁅a, b⁆)⁻¹ := fun a b =>
    (inv_eq_of_mul_eq_one_right (by rw [← hl, mul_inv_cancel, commutatorElement_one_left,
      map_one])).symm
  have hr1 : ∀ a b : FreeGroup (Fin g ⊕ Fin g), cls ⁅a, b⁻¹⁆ = (cls ⁅a, b⁆)⁻¹ := fun a b =>
    (inv_eq_of_mul_eq_one_right (by rw [← hr, mul_inv_cancel, commutatorElement_one_right,
      map_one])).symm
  have hof : ∀ (x : Fin g ⊕ Fin g) (b : FreeGroup (Fin g ⊕ Fin g)),
      cls ⁅FreeGroup.of x, b⁆ = val (bracket (expo (FreeGroup.of x)) (expo b)) := fun x b => by
    induction b using FreeGroup.induction_on with
    | C1 => rw [commutatorElement_one_right, map_one, expo_one, map_zero, val_zero]
    | of y => rw [expo_of, expo_of, val_bracket_single]
    | inv_of y ih => rw [hr1, ih, expo_inv, map_neg, val_neg]
    | mul b b' hb hb' => rw [hr, hb, hb', expo_mul, map_add, val_add]
  induction a using FreeGroup.induction_on with
  | C1 => rw [commutatorElement_one_left, map_one, expo_one, map_zero]; rfl
  | of x => exact hof x b
  | inv_of x ih => rw [hl1, ih, expo_inv, map_neg, LinearMap.neg_apply, val_neg]
  | mul a a' ha ha' => rw [hl, ha, ha', expo_mul, map_add, LinearMap.add_apply, val_add]

/-- The standard symplectic form. -/
def form : Homology g →ₗ[ℤ] Homology g →ₗ[ℤ] ℤ :=
  Finsupp.linearCombination ℤ fun p => Finsupp.linearCombination ℤ fun q => Matrix.J (Fin g) ℤ p q

theorem form_single (p q : Fin g ⊕ Fin g) :
    form (Finsupp.single p 1) (Finsupp.single q 1) = Matrix.J (Fin g) ℤ p q := by
  simp [form]

/-- The map `y ↦ ω(u, y) [v, w] + ω(v, y) [w, u] + ω(w, y) [u, v]`. -/
def trilinear (u v w : Homology g) : Homology g →ₗ[ℤ] Values g :=
  (form u).smulRight (bracket v w) + (form v).smulRight (bracket w u) +
    (form w).smulRight (bracket u v)

theorem trilinear_rotate (u v w : Homology g) : trilinear u v w = trilinear v w u := by
  simp only [trilinear]; abel

theorem trilinear_add (u v w w' : Homology g) :
    trilinear u v (w + w') = trilinear u v w + trilinear u v w' := by
  refine LinearMap.ext fun y => ?_
  simp only [trilinear, map_add, LinearMap.add_apply, LinearMap.smulRight_apply, smul_add,
    add_smul]
  abel

/-- The bracket of generators is alternating. -/
theorem bracket_single_comm (p q : Fin g ⊕ Fin g) :
    bracket (Finsupp.single q 1) (Finsupp.single p 1) =
      -bracket (g := g) (Finsupp.single p 1) (Finsupp.single q 1) := by
  refine Additive.toMul.injective (Subtype.ext ?_)
  change val _ = val _
  rw [val_neg, val_bracket_single, val_bracket_single, ← map_inv, commutatorElement_inv]

/-- The trilinear map is alternating on the generators. -/
theorem trilinear_single_swap (p q r : Fin g ⊕ Fin g) :
    trilinear (Finsupp.single q 1) (Finsupp.single p 1) (Finsupp.single r 1) =
      -trilinear (g := g) (Finsupp.single p 1) (Finsupp.single q 1) (Finsupp.single r 1) := by
  refine LinearMap.ext fun y => ?_
  simp only [trilinear, LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.neg_apply]
  rw [bracket_single_comm r p, bracket_single_comm q r, bracket_single_comm p q, smul_neg,
    smul_neg, smul_neg]
  abel

/-- The trilinear map of two equal generators is zero. -/
theorem trilinear_single_self (p r : Fin g ⊕ Fin g) :
    trilinear (Finsupp.single p 1) (Finsupp.single p 1) (Finsupp.single r 1) =
      (0 : Homology g →ₗ[ℤ] Values g) := by
  have h : bracket (g := g) (Finsupp.single p 1) (Finsupp.single p 1) = 0 :=
    Additive.toMul.injective (Subtype.ext ((val_bracket_single p p).trans
      (by rw [commutatorElement_self, map_one]; rfl)))
  simp only [trilinear, h, bracket_single_comm p r]
  ext y
  simp

/-- `α` is trivial on `H` and multiplies the class of `f` by the value of `T` at its exponents. -/
def IsDisplacement (α : MulAut (FreeGroup (Fin g ⊕ Fin g)))
    (T : Homology g →ₗ[ℤ] Values g) : Prop :=
  ∀ f, expo (α f) = expo f ∧ cls (α f) = val (T (expo f)) * cls f

/-- It is enough to check a displacement on the generators. -/
theorem isDisplacement_of_generators {α : MulAut (FreeGroup (Fin g ⊕ Fin g))}
    {T : Homology g →ₗ[ℤ] Values g}
    (h : ∀ x, expo (α (FreeGroup.of x)) = Finsupp.single x 1 ∧
      cls (α (FreeGroup.of x)) = val (T (Finsupp.single x 1)) * cls (FreeGroup.of x)) :
    IsDisplacement α T := fun f => by
  induction f using FreeGroup.induction_on with
  | C1 => exact ⟨by rw [map_one],
      by rw [map_one, map_one, expo_one, map_zero]; exact (one_mul _).symm⟩
  | of x => rw [expo_of]; exact h x
  | inv_of x ih =>
    refine ⟨by rw [map_inv, expo_inv, ih.1, expo_inv], ?_⟩
    rw [map_inv, map_inv, ih.2, mul_inv_rev, expo_inv, map_neg, val_neg, map_inv, ← val_neg,
      val_comm]
  | mul a b ha hb =>
    refine ⟨by rw [map_mul, expo_mul, ha.1, hb.1, expo_mul], ?_⟩
    rw [map_mul, map_mul, ha.2, hb.2, expo_mul, map_add, val_add, map_mul, ← mul_assoc,
      mul_assoc (val (T (expo a))), ← val_comm (T (expo b))]
    simp only [mul_assoc]

namespace IsDisplacement

variable {α β : MulAut (FreeGroup (Fin g ⊕ Fin g))} {T T' : Homology g →ₗ[ℤ] Values g}

theorem one : IsDisplacement (1 : MulAut (FreeGroup (Fin g ⊕ Fin g))) 0 :=
  fun _ => ⟨rfl, (one_mul _).symm⟩

theorem mul (hα : IsDisplacement α T) (hβ : IsDisplacement β T') :
    IsDisplacement (α * β) (T + T') := fun f => by
  obtain ⟨h₁, h₂⟩ := hα (β f)
  obtain ⟨h₁', h₂'⟩ := hβ f
  refine ⟨h₁.trans h₁', ?_⟩
  rw [MulAut.mul_apply, h₂, h₂', h₁', LinearMap.add_apply, val_add, mul_assoc]

theorem inv (hα : IsDisplacement α T) : IsDisplacement α⁻¹ (-T) := fun f => by
  obtain ⟨h₁, h₂⟩ := hα (α⁻¹ f)
  rw [MulAut.apply_inv_self] at h₁ h₂
  refine ⟨h₁.symm, ?_⟩
  rw [LinearMap.neg_apply, val_neg, h₁, h₂, inv_mul_cancel_left]

/-- Conjugation by an automorphism that preserves the form moves `trilinear u v w` to the
trilinear map of the images. -/
theorem conj {u v w : Homology g} (hα : IsDisplacement α (trilinear u v w))
    (β : MulAut (FreeGroup (Fin g ⊕ Fin g)))
    (hβ : ∀ p q, form (FreeGroup.linMap β.toMonoidHom (Finsupp.single p 1))
      (FreeGroup.linMap β.toMonoidHom (Finsupp.single q 1)) = Matrix.J (Fin g) ℤ p q) :
    IsDisplacement (β * α * β⁻¹) (trilinear (FreeGroup.linMap β.toMonoidHom u)
      (FreeGroup.linMap β.toMonoidHom v) (FreeGroup.linMap β.toMonoidHom w)) := by
  set M := FreeGroup.linMap β.toMonoidHom
  have hform : ∀ p q, form (M p) (M q) = form p q := fun p q => by
    have hM : (form (g := g)).compl₁₂ M M = form :=
      Finsupp.lhom_ext' fun a => LinearMap.ext_ring <| Finsupp.lhom_ext' fun b =>
        LinearMap.ext_ring <| (hβ a b).trans (form_single a b).symm
    exact LinearMap.congr_fun₂ hM p q
  set φ : SecondQuotient g →* SecondQuotient g :=
    Subgroup.quotientMap β.toMonoidHom 2
  have hφ : ∀ f, φ (cls f) = cls (β f) := fun f => rfl
  have hφB : ∀ p q, φ (val (bracket p q)) = val (bracket (M p) (M q)) := by
    intro p
    induction p using Finsupp.induction_linear with
    | zero => intro q; simp
    | add p p' hp hp' => intro q; simp [map_mul, hp, hp']
    | single a k =>
      intro q
      induction q using Finsupp.induction_linear with
      | zero => simp
      | add q q' hq hq' =>
        simp only [map_add, val_add, map_mul, hq, hq']
      | single b l =>
        have e : φ (val (bracket (Finsupp.single a 1) (Finsupp.single b 1))) =
            val (bracket (M (Finsupp.single a 1)) (M (Finsupp.single b 1))) := by
          rw [val_bracket_single, hφ, map_commutatorElement, cls_commutator, ← expo_of a,
            ← expo_of b, ← expo_map, ← expo_map]
          rfl
        rw [← Finsupp.smul_single_one a k, ← Finsupp.smul_single_one b l]
        simp only [map_smul, LinearMap.smul_apply, val_zsmul, map_zpow, e]
  intro f
  obtain ⟨h₁, h₂⟩ := hα (β⁻¹ f)
  have hf : expo f = M (expo (β⁻¹ f)) :=
    (congrArg expo (MulAut.apply_inv_self _ β f).symm).trans (expo_map β.toMonoidHom _)
  refine ⟨?_, ?_⟩
  · rw [MulAut.mul_apply, MulAut.mul_apply, hf]
    exact (expo_map β.toMonoidHom _).trans (congrArg M h₁)
  · rw [MulAut.mul_apply, MulAut.mul_apply, ← hφ, h₂, map_mul, hφ, MulAut.apply_inv_self, hf]
    congr 1
    simp only [trilinear, LinearMap.add_apply, LinearMap.smulRight_apply, val_add, val_zsmul,
      map_mul, map_zpow, hφB, hform]

end IsDisplacement

/-- The linear maps that displace some automorphism of a subgroup. -/
def displacementGroup (K : Subgroup (MulAut (FreeGroup (Fin g ⊕ Fin g)))) :
    AddSubgroup (Homology g →ₗ[ℤ] Values g) where
  carrier := {T | ∃ α ∈ K, IsDisplacement α T}
  zero_mem' := ⟨1, one_mem K, IsDisplacement.one⟩
  add_mem' := fun ⟨α, hα, h⟩ ⟨β, hβ, h'⟩ => ⟨α * β, mul_mem hα hβ, h.mul h'⟩
  neg_mem' := fun ⟨α, hα, h⟩ => ⟨α⁻¹, inv_mem hα, h.inv⟩

/-- A symplectic element `β` of a group carries the displacements of its commutator subgroup to
themselves, and the change of a displacement of the group under `β` lies there. -/
theorem trilinear_map_mem {K : Subgroup (MulAut (FreeGroup (Fin g ⊕ Fin g)))}
    {β : MulAut (FreeGroup (Fin g ⊕ Fin g))} (hβK : β ∈ K)
    (hβ : ∀ p q, form (FreeGroup.linMap β.toMonoidHom (Finsupp.single p 1))
      (FreeGroup.linMap β.toMonoidHom (Finsupp.single q 1)) = Matrix.J (Fin g) ℤ p q)
    {u v w : Homology g} :
    (trilinear u v w ∈ displacementGroup ⁅K, K⁆ →
      trilinear (FreeGroup.linMap β.toMonoidHom u) (FreeGroup.linMap β.toMonoidHom v)
        (FreeGroup.linMap β.toMonoidHom w) ∈ displacementGroup ⁅K, K⁆) ∧
    (trilinear u v w ∈ displacementGroup K →
      trilinear (FreeGroup.linMap β.toMonoidHom u) (FreeGroup.linMap β.toMonoidHom v)
        (FreeGroup.linMap β.toMonoidHom w) - trilinear u v w ∈ displacementGroup ⁅K, K⁆) := by
  refine ⟨fun ⟨α, hα, h⟩ => ⟨β * α * β⁻¹, ?_, h.conj β hβ⟩, fun ⟨α, hα, h⟩ => ?_⟩
  · have hc : ⁅β, α⁆ ∈ ⁅K, K⁆ :=
      Subgroup.commutator_mem_commutator hβK (Subgroup.commutator_le_self K hα)
    have := mul_mem hc hα
    rwa [commutatorElement_def, inv_mul_cancel_right] at this
  · refine ⟨β * α * β⁻¹ * α⁻¹, Subgroup.commutator_mem_commutator hβK hα, ?_⟩
    rw [sub_eq_add_neg]
    exact (h.conj β hβ).mul h.inv

end Surface.Johnson
