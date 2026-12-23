/-
Steps of a chain of ideals by induction along a map of rings.
-/
import Canon.Lemmas.FloerLinks.Webster.TorBelow

/-!
# Steps of a chain of ideals by induction

For a multiplicative additive map `φ : B → A` that need not keep the unit, `A φ(1)` is a bimodule
that induces left modules from `B` to `A`. If it is projective on the right and a right module `M`
is killed by `φ(1)`, the induced module of a quotient of `B` has no `Tor` with `M` at all, and maps
to quotients of `A`.

## Main definitions

* `FloerLinks.Webster.inducedBimodule`: the bimodule `A φ(1)`.

## Main results

* `FloerLinks.Webster.exists_induced_step`: the induced module of a quotient.
* `FloerLinks.Webster.torVanishesBelow_of_induced`: the vanishing along a chain of ideals that
  a family of inductions covers.
-/

noncomputable section

universe u

open MulOpposite BalancedTensorProduct

namespace FloerLinks.Webster

variable {A B : Type u} [Ring A] [Ring B] (φ : B →ₙ+* A)

/-- The elements `y` with `y φ(1) = y`. -/
def inducedBimodule : Submodule A A where
  carrier := {y | y * φ 1 = y}
  add_mem' {x y} hx hy := by
    show (x + y) * φ 1 = x + y
    rw [add_mul, show x * φ 1 = x from hx, show y * φ 1 = y from hy]
  zero_mem' := zero_mul _
  smul_mem' a x hx := by
    show a * x * φ 1 = a * x
    rw [mul_assoc, show x * φ 1 = x from hx]

variable {φ}

theorem mul_map_mem_inducedBimodule (x : A) (b : B) : x * φ b ∈ inducedBimodule φ := by
  show x * φ b * φ 1 = x * φ b
  rw [mul_assoc, ← map_mul, mul_one]

instance : Module Bᵐᵒᵖ (inducedBimodule φ) where
  smul b y := ⟨y.1 * φ b.unop, mul_map_mem_inducedBimodule _ _⟩
  one_smul y := Subtype.ext y.2
  mul_smul a b y := Subtype.ext (show y.1 * φ (a * b).unop = y.1 * φ b.unop * φ a.unop by
    rw [unop_mul, map_mul, mul_assoc])
  smul_zero b := Subtype.ext (zero_mul _)
  smul_add b x y := Subtype.ext (add_mul _ _ _)
  add_smul a b y := Subtype.ext (show y.1 * φ (a + b).unop = y.1 * φ a.unop + y.1 * φ b.unop by
    rw [unop_add, map_add, mul_add])
  zero_smul y := Subtype.ext (show y.1 * φ (0 : Bᵐᵒᵖ).unop = 0 by rw [unop_zero, map_zero, mul_zero])

@[simp]
theorem val_op_smul_inducedBimodule (b : Bᵐᵒᵖ) (y : inducedBimodule φ) :
    (b • y).1 = y.1 * φ b.unop := rfl

instance : SMulCommClass A Bᵐᵒᵖ (inducedBimodule φ) :=
  ⟨fun a b y => Subtype.ext (mul_assoc a y.1 (φ b.unop)).symm⟩

instance : Module.Projective A (inducedBimodule φ) :=
  Module.Projective.of_split (inducedBimodule φ).subtype
    (LinearMap.codRestrict _ (LinearMap.toSpanSingleton A A (φ 1)) fun a =>
      mul_map_mem_inducedBimodule a 1)
    (LinearMap.ext fun y => Subtype.ext y.2)

/-- A right module killed by `φ(1)` tensors to zero with the bimodule. -/
theorem subsingleton_tensor_inducedBimodule {M : Type u} [AddCommGroup M] [Module Aᵐᵒᵖ M]
    (hM : ∀ m : M, op (φ 1) • m = 0) :
    Subsingleton (BalancedTensorProduct A M (inducedBimodule φ)) := by
  refine subsingleton_of_forall_eq 0 fun z => ?_
  induction z using tmul_induction with
  | zero => rfl
  | add a b ha hb => rw [ha, hb, add_zero]
  | tmul m y =>
    let e : inducedBimodule φ := ⟨φ 1, by show φ 1 * φ 1 = φ 1; rw [← map_mul, mul_one]⟩
    have hye : y = y.1 • e := Subtype.ext y.2.symm
    have hee : e = φ 1 • e := Subtype.ext e.2.symm
    rw [hye, ← tmulHom_balanced, hee, ← tmulHom_balanced, hM, map_zero,
      AddMonoidHom.zero_apply]

attribute [local instance] tensorLeftModule

/-- If `JA` carries `A φ(1)` into `A φ(JB)` and `φ` carries `JB` into `JA'`, then the module
induced from `B / JB` is killed by `JA`, has no `Tor` with a right module killed by `φ(1)`, and
maps to `A / JA'` with `φ(1)` in the image. -/
theorem exists_induced_step [Module.Projective Bᵐᵒᵖ (inducedBimodule φ)] {M : Type u}
    [AddCommGroup M] [Module Aᵐᵒᵖ M] (hM : ∀ m : M, op (φ 1) • m = 0) (JA JA' : Ideal A)
    (JB : Ideal B) [JB.IsTwoSided] (hmap : ∀ b ∈ JB, φ b ∈ JA')
    (hkill : ∀ a ∈ JA, ∀ y : A, a * (y * φ 1) ∈
      AddSubgroup.closure {z | ∃ x, ∃ b ∈ JB, x * φ b = z}) :
    ∃ (X : Type u) (_ : AddCommGroup X) (_ : Module A X) (f : X →ₗ[A] A ⧸ JA'),
      Submodule.Quotient.mk (φ 1) ∈ LinearMap.range f ∧
        (∀ a ∈ JA, ∀ x : X, a • x = 0) ∧ ∀ r, TorVanishesBelow A M r X := by
  let X := BalancedTensorProduct B (inducedBimodule φ) (B ⧸ JB)
  let pair : inducedBimodule φ →+ B ⧸ JB →+ A ⧸ JA' :=
    AddMonoidHom.mk' (fun y => QuotientAddGroup.lift JB.toAddSubgroup
        (AddMonoidHom.mk' (fun b => Submodule.Quotient.mk (y.1 * φ b)) fun b b' => by
          rw [map_add, mul_add, Submodule.Quotient.mk_add])
        fun b hb => by
          show (Submodule.Quotient.mk (y.1 * φ b) : A ⧸ JA') = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact JA'.mul_mem_left _ (hmap b hb))
      fun y y' => AddMonoidHom.ext fun c => by
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective JB c
        show (Submodule.Quotient.mk ((y.1 + y'.1) * φ b) : A ⧸ JA') =
          Submodule.Quotient.mk (y.1 * φ b) + Submodule.Quotient.mk (y'.1 * φ b)
        rw [add_mul, Submodule.Quotient.mk_add]
  let f₀ : X →+ A ⧸ JA' := lift pair fun y r c => by
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective JB c
    show (Submodule.Quotient.mk (y.1 * φ r * φ b) : A ⧸ JA') = Submodule.Quotient.mk (y.1 * φ (r * b))
    rw [map_mul, mul_assoc]
  have hf₀ : ∀ y c, f₀ (tmulHom B (inducedBimodule φ) (B ⧸ JB) y c) = pair y c := fun y c => rfl
  let f : X →ₗ[A] A ⧸ JA' :=
    { toFun := f₀
      map_add' := map_add f₀
      map_smul' := fun a x => by
        induction x using tmul_induction with
        | zero => simp
        | add p q hp hq => simp only [smul_add, map_add, RingHom.id_apply] at hp hq ⊢; rw [hp, hq]
        | tmul y c =>
          obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective JB c
          rw [smul_tmul_left, hf₀, hf₀]
          show (Submodule.Quotient.mk (a * y.1 * φ b) : A ⧸ JA') = a • Submodule.Quotient.mk (y.1 * φ b)
          rw [mul_assoc]
          rfl }
  refine ⟨X, inferInstance, inferInstance, f, ⟨tmulHom B (inducedBimodule φ) (B ⧸ JB)
    ⟨φ 1, by show φ 1 * φ 1 = φ 1; rw [← map_mul, mul_one]⟩ (Submodule.Quotient.mk 1), ?_⟩,
    fun a ha x => ?_, fun r => torVanishesBelow_tensor (subsingleton_tensor_inducedBimodule hM)
      r _⟩
  · show (Submodule.Quotient.mk (φ 1 * φ 1) : A ⧸ JA') = Submodule.Quotient.mk (φ 1)
    rw [← map_mul, mul_one]
  · induction x using tmul_induction with
    | zero => rw [smul_zero]
    | add p q hp hq => rw [smul_add, hp, hq, add_zero]
    | tmul y c =>
      rw [smul_tmul_left]
      have hmem : ∀ z ∈ AddSubgroup.closure {z | ∃ x, ∃ b ∈ JB, x * φ b = z},
          ∃ hz : z ∈ inducedBimodule φ,
            tmulHom B (inducedBimodule φ) (B ⧸ JB) ⟨z, hz⟩ c = 0 := by
        intro z hz
        induction hz using AddSubgroup.closure_induction with
        | mem z hz =>
          obtain ⟨w, b, hb, rfl⟩ := hz
          refine ⟨mul_map_mem_inducedBimodule w b, ?_⟩
          have e : (⟨w * φ b, mul_map_mem_inducedBimodule w b⟩ : inducedBimodule φ) =
              op b • ⟨w * φ 1, mul_map_mem_inducedBimodule w 1⟩ := Subtype.ext (by
            show w * φ b = w * φ 1 * φ b
            rw [mul_assoc, ← map_mul, one_mul])
          obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective JB c
          rw [e, tmulHom_balanced, ← Submodule.Quotient.mk_smul, smul_eq_mul,
            (Submodule.Quotient.mk_eq_zero JB).2 (Ideal.mul_mem_right d _ hb), map_zero]
        | zero =>
          refine ⟨Submodule.zero_mem _, ?_⟩
          show tmulHom B (inducedBimodule φ) (B ⧸ JB) 0 c = 0
          rw [map_zero, AddMonoidHom.zero_apply]
        | add p q _ _ hp hq =>
          obtain ⟨⟨hp₁, hp₂⟩, hq₁, hq₂⟩ := And.intro hp hq
          refine ⟨Submodule.add_mem _ hp₁ hq₁, ?_⟩
          show tmulHom B (inducedBimodule φ) (B ⧸ JB) (⟨p, hp₁⟩ + ⟨q, hq₁⟩) c = 0
          rw [map_add, AddMonoidHom.add_apply, hp₂, hq₂, add_zero]
        | neg p _ hp =>
          obtain ⟨hp₁, hp₂⟩ := hp
          refine ⟨Submodule.neg_mem _ hp₁, ?_⟩
          show tmulHom B (inducedBimodule φ) (B ⧸ JB) (-⟨p, hp₁⟩) c = 0
          rw [map_neg, AddMonoidHom.neg_apply, hp₂, neg_zero]
      obtain ⟨_, h⟩ := hmem _ (hkill a ha y.1)
      refine Eq.trans ?_ h
      refine congrArg (fun v => tmulHom B (inducedBimodule φ) (B ⧸ JB) v c) (Subtype.ext ?_)
      show a * y.1 = a * (y.1 * φ 1)
      rw [y.2]

/-- If finitely many inductions along maps with `φ(1)` killing `M` carry a chain of ideals to the
chain of `A` one step later, and the `φ(1)` generate `A` modulo each ideal after the first, then
`Tor_p(M, N)` vanishes for `p < r` and every `N` killed by `JA r`. -/
theorem torVanishesBelow_of_induced {ι : Type*} [Fintype ι] {B : ι → Type u} [∀ i, Ring (B i)]
    (φ : ∀ i, B i →ₙ+* A) [∀ i, Module.Projective (B i)ᵐᵒᵖ (inducedBimodule (φ i))]
    {M : Type u} [AddCommGroup M] [Module Aᵐᵒᵖ M] (hM : ∀ i, ∀ m : M, op (φ i 1) • m = 0)
    (JA : ℕ → Ideal A) (JB : ∀ i, ℕ → Ideal (B i)) [∀ i r, (JB i r).IsTwoSided]
    (hmap : ∀ i r, ∀ b ∈ JB i r, φ i b ∈ JA (r + 1))
    (hkill : ∀ i r, ∀ a ∈ JA r, ∀ y : A, a * (y * φ i 1) ∈
      AddSubgroup.closure {z | ∃ x, ∃ b ∈ JB i r, x * φ i b = z})
    (hcover : ∀ r, (1 : A) ∈ JA (r + 1) ⊔ ⨆ i, Ideal.span {φ i 1})
    (r : ℕ) (N : Type u) [AddCommGroup N] [Module A N] (hN : ∀ a ∈ JA r, ∀ x : N, a • x = 0) :
    TorVanishesBelow A M r N := by
  classical
  refine torVanishesBelow_of_chain JA r (fun q _ => ?_) r le_rfl N hN
  choose X g m f hf hX hX' using fun i =>
    exists_induced_step (φ := φ i) (hM i) (JA q) (JA (q + 1)) (JB i q) (hmap i q) (hkill i q)
  let e := (Fintype.equivFin ι).symm
  let F : (∀ j, X (e j)) →ₗ[A] A ⧸ JA (q + 1) := ∑ j, f (e j) ∘ₗ LinearMap.proj j
  refine ⟨∀ j, X (e j), inferInstance, inferInstance, F, ?_,
    fun a ha x => funext fun j => hX (e j) a ha _,
    TorVanishesBelow.of_fintype (fun j => LinearMap.proj j)
      (fun j => LinearMap.single A (fun j => X (e j)) j)
      (fun x => Finset.univ_sum_single x) fun j => hX' (e j) _⟩
  have hle : JA (q + 1) ⊔ ⨆ i, Ideal.span {φ i 1} ≤
      (LinearMap.range F).comap (Submodule.mkQ (JA (q + 1))) := by
    refine sup_le (fun a ha => ?_) (iSup_le fun i => ?_)
    · show Submodule.mkQ (JA (q + 1)) a ∈ LinearMap.range F
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 ha]
      exact zero_mem _
    · refine Ideal.span_le.2 (Set.singleton_subset_iff.2 ?_)
      obtain ⟨j, rfl⟩ := e.surjective i
      obtain ⟨x, hx⟩ := hf (e j)
      refine ⟨Pi.single j x, ?_⟩
      rw [LinearMap.sum_apply, Finset.sum_eq_single j]
      · simpa using hx
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · simp
  intro z
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨x, hx⟩ := hle (hcover q)
  refine ⟨a • x, ?_⟩
  rw [map_smul, hx, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

end FloerLinks.Webster

end
