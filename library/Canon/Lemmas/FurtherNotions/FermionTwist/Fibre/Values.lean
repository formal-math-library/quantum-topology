import Canon.Lemmas.FurtherNotions.FermionTwist.Fibre.Units
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.RingTheory.IsTensorProduct

/-!
# Spinors and their values at the ends of a bordism

## Main definitions

* `FurtherNotions.EndValues b₁ b₀ H`: the values of the spinors `H` at both ends.
* `FurtherNotions.EndValues.filling`: the spinors with these boundary values.
* `FurtherNotions.EndValues.Hom E E'`: maps of spinors and of values.
* `FurtherNotions.EndValues.Hom.move f`: the map of Fock spaces, if `f` is an isomorphism.
-/

noncomputable section

namespace FurtherNotions

open LinearMap (BilinForm)
open Module (Dual)
open TensorProduct

variable {K : Type*} [Field K] {A₀ A₁ A₀' A₁' A₀'' A₁'' H H' H'' : Type*}
  [AddCommGroup A₀] [Module K A₀] [AddCommGroup A₁] [Module K A₁] [AddCommGroup A₀'] [Module K A₀']
  [AddCommGroup A₁'] [Module K A₁'] [AddCommGroup A₀''] [Module K A₀''] [AddCommGroup A₁'']
  [Module K A₁''] [AddCommGroup H] [Module K H] [AddCommGroup H'] [Module K H'] [AddCommGroup H'']
  [Module K H''] {b₀ : BilinForm K A₀} {b₁ : BilinForm K A₁} {b₀' : BilinForm K A₀'}
  {b₁' : BilinForm K A₁'} {b₀'' : BilinForm K A₀''} {b₁'' : BilinForm K A₁''}

/-- The difference of the forms at the outgoing and at the incoming end. -/
def endsForm (b₁ : BilinForm K A₁) (b₀ : BilinForm K A₀) : QuadraticForm K (A₁ × A₀) :=
  QuadraticMap.prod b₁.toQuadraticMap (-b₀.toQuadraticMap)

/-- The values of the spinors `H` on a bordism at the outgoing and at the incoming end.  They are a
Lagrangian subspace. -/
structure EndValues (b₁ : BilinForm K A₁) (b₀ : BilinForm K A₀) (H : Type*) [AddCommGroup H]
    [Module K H] where
  /-- The values at the outgoing end. -/
  outgoing : H →ₗ[K] A₁
  /-- The values at the incoming end. -/
  incoming : H →ₗ[K] A₀
  [finite_outgoing : FiniteDimensional K A₁]
  [finite_incoming : FiniteDimensional K A₀]
  isSymm_outgoing : b₁.IsSymm
  isSymm_incoming : b₀.IsSymm
  nondegenerate_outgoing : b₁.Nondegenerate
  nondegenerate_incoming : b₀.Nondegenerate
  exists_iff : ∀ a₁ a₀, (∃ x, outgoing x = a₁ ∧ incoming x = a₀) ↔
    ∀ x, b₁ a₁ (outgoing x) = b₀ a₀ (incoming x)

namespace EndValues

theorem polar_endsForm (h₁ : b₁.IsSymm) (h₀ : b₀.IsSymm) (a b : A₁ × A₀) :
    QuadraticMap.polar (endsForm b₁ b₀) a b = 2 * (b₁ a.1 b.1 - b₀ a.2 b.2) := by
  have e : QuadraticMap.polar (endsForm b₁ b₀) a b = _ :=
    QuadraticMap.polar_prod b₁.toQuadraticMap (-b₀.toQuadraticMap) a b
  rw [e, FunLike.coe_neg, QuadraticMap.polar_neg, LinearMap.BilinMap.polar_toQuadraticMap,
    LinearMap.BilinMap.polar_toQuadraticMap, h₁.eq b.1, h₀.eq b.2]
  ring

variable [NeZero (2 : K)]

/-- The spinors with their boundary values. -/
def filling (E : EndValues b₁ b₀ H) : Filling (endsForm b₁ b₀) (Dual K H) :=
  .ofSpinors _ (E.outgoing.prod E.incoming) fun a => by
    refine (exists_congr fun _ => Prod.ext_iff).trans ((E.exists_iff a.1 a.2).trans
      (forall_congr' fun x => ?_))
    refine Iff.trans ?_ (Eq.congr_left
      (polar_endsForm E.isSymm_outgoing E.isSymm_incoming a _).symm)
    rw [mul_eq_zero_iff_left two_ne_zero]
    exact sub_eq_zero.symm

theorem pair_filling (E : EndValues b₁ b₀ H) (a : A₁ × A₀) (x : H) :
    E.filling.pair a x = 2 * (b₁ a.1 (E.outgoing x) - b₀ a.2 (E.incoming x)) :=
  polar_endsForm E.isSymm_outgoing E.isSymm_incoming a _

theorem pair_diagonal (E : EndValues b₁ b₁ H) (h : E.outgoing = E.incoming) (a : A₁) :
    E.filling.pair (a, a) = 0 :=
  LinearMap.ext fun x => by rw [pair_filling, h, sub_self, mul_zero, LinearMap.zero_apply]

theorem exists_polar_eq (E : EndValues b₁ b₀ H) (d : Dual K (A₁ × A₀)) :
    ∃ a, ∀ v, QuadraticMap.polar (endsForm b₁ b₀) a v = d v := by
  have := E.finite_outgoing
  have := E.finite_incoming
  refine ⟨((b₁.toDual E.nondegenerate_outgoing).symm ((2 : K)⁻¹ • d ∘ₗ .inl K A₁ A₀),
    (b₀.toDual E.nondegenerate_incoming).symm (-((2 : K)⁻¹ • d ∘ₗ .inr K A₁ A₀))), fun v => ?_⟩
  rw [polar_endsForm E.isSymm_outgoing E.isSymm_incoming,
    LinearMap.BilinForm.apply_toDual_symm_apply, LinearMap.BilinForm.apply_toDual_symm_apply,
    LinearMap.neg_apply, sub_neg_eq_add,
    LinearMap.smul_apply, LinearMap.smul_apply, ← smul_add, smul_eq_mul,
    mul_inv_cancel_left₀ two_ne_zero]
  refine (map_add d (v.1, 0) (0, v.2)).symm.trans (congrArg d ?_)
  exact Prod.ext (add_zero _) (zero_add _)

theorem eq_zero_of_polar (E : EndValues b₁ b₀ H) {a : A₁ × A₀}
    (h : ∀ v, QuadraticMap.polar (endsForm b₁ b₀) a v = 0) : a = 0 := by
  have e (v) := (polar_endsForm E.isSymm_outgoing E.isSymm_incoming a v).symm.trans (h v)
  refine Prod.ext (E.nondegenerate_outgoing.1 _ fun v => ?_)
    (E.nondegenerate_incoming.1 _ fun v => ?_)
  · have := e (v, 0)
    rwa [map_zero, sub_zero, mul_eq_zero_iff_left two_ne_zero] at this
  · have := e (0, v)
    rwa [map_zero, zero_sub, mul_eq_zero_iff_left two_ne_zero, neg_eq_zero] at this

variable {E : EndValues b₁ b₀ H} {E' : EndValues b₁' b₀' H'} {E'' : EndValues b₁'' b₀'' H''}

/-- A map of spinors and maps of the values at the two ends, three linear maps without a condition:
that they commute with taking the values is asked in `Hom.IsIso` and `Hom.IsUnion`. -/
@[ext]
structure Hom (E : EndValues b₁ b₀ H) (E' : EndValues b₁' b₀' H') where
  /-- The map of spinors. -/
  spinor : H →ₗ[K] H'
  /-- The map of values at the outgoing end. -/
  outgoing : A₁ →ₗ[K] A₁'
  /-- The map of values at the incoming end. -/
  incoming : A₀ →ₗ[K] A₀'

namespace Hom

/-- The composite of two maps. -/
def comp (g : Hom E' E'') (f : Hom E E') : Hom E E'' where
  spinor := g.spinor ∘ₗ f.spinor
  outgoing := g.outgoing ∘ₗ f.outgoing
  incoming := g.incoming ∘ₗ f.incoming

/-- Isomorphisms preserve the forms and are compatible with the values at the ends. -/
structure IsIso (f : Hom E E') : Prop where
  bijective : Function.Bijective f.spinor
  bijective_outgoing : Function.Bijective f.outgoing
  bijective_incoming : Function.Bijective f.incoming
  form_outgoing : ∀ a b, b₁' (f.outgoing a) (f.outgoing b) = b₁ a b
  form_incoming : ∀ a b, b₀' (f.incoming a) (f.incoming b) = b₀ a b
  outgoing : ∀ x, E'.outgoing (f.spinor x) = f.outgoing (E.outgoing x)
  incoming : ∀ x, E'.incoming (f.spinor x) = f.incoming (E.incoming x)

/-- The map of Fock spaces, if `f` is an isomorphism. -/
def move (f : Hom E E') : Fock E.filling →ₗ[K] Fock E'.filling :=
  Fock.move E.filling E'.filling f.spinor (f.outgoing.prodMap f.incoming)

variable {f : Hom E E'} {g : Hom E' E''} {k : Hom E E''}

theorem IsIso.isIso (h : f.IsIso) :
    E.filling.IsIso E'.filling f.spinor (f.outgoing.prodMap f.incoming) where
  bijective := h.bijective
  bijective_value := h.bijective_outgoing.prodMap h.bijective_incoming
  quadratic a := congrArg₂ (fun a b => a + -b) (h.form_outgoing _ _) (h.form_incoming _ _)
  pair a x := by
    rw [pair_filling, pair_filling, h.outgoing, h.incoming]
    exact congrArg₂ (fun a b => 2 * (a - b)) (h.form_outgoing _ _) (h.form_incoming _ _)

variable [FiniteDimensional K H]

variable (f) in
theorem move_parity (x : Fock E.filling) :
    f.move (Fock.parity _ x) = Fock.parity _ (f.move x) :=
  Fock.move_parity _ _ _ _ x

theorem IsIso.move_one (h : f.IsIso) : f.move (Fock.one _) = Fock.one _ :=
  (LinearMap.congr_fun (Fock.move_eq h.isIso) _).trans h.isIso.reduction.map_one

theorem IsIso.bijective_move [FiniteDimensional K H'] (h : f.IsIso) : Function.Bijective f.move :=
  Fock.bijective_move h.isIso

theorem IsIso.move_move [FiniteDimensional K H'] (hf : f.IsIso) (hg : g.IsIso) (h : g.comp f = k)
    (x : Fock E.filling) : g.move (f.move x) = k.move x := by
  subst h
  exact Fock.move_move hf.isIso hg.isIso (fun _ => rfl) (fun _ => rfl) x

theorem move_neg {f : Hom E E} (h : ∀ x, f.spinor x = -x) (h₁ : ∀ a, f.outgoing a = -a)
    (h₀ : ∀ a, f.incoming a = -a) (x : Fock E.filling) : f.move x = Fock.parity _ x :=
  Fock.move_neg h (fun a => Prod.ext (h₁ a.1) (h₀ a.2)) x

end Hom

/-- The boundary values of two parts that agree at the middle end, with the values at the other
ends. -/
def glueRel (K A₂ A₁ A₀ : Type*) [Field K] [AddCommGroup A₂] [Module K A₂] [AddCommGroup A₁]
    [Module K A₁] [AddCommGroup A₀] [Module K A₀] :
    Submodule K (((A₂ × A₁) × (A₁ × A₀)) × (A₂ × A₀)) where
  carrier := {x | x.1.1.1 = x.2.1 ∧ x.1.1.2 = x.1.2.1 ∧ x.1.2.2 = x.2.2}
  add_mem' h h' := ⟨congrArg₂ (· + ·) h.1 h'.1, congrArg₂ (· + ·) h.2.1 h'.2.1,
    congrArg₂ (· + ·) h.2.2 h'.2.2⟩
  zero_mem' := ⟨rfl, rfl, rfl⟩
  smul_mem' r _ h := ⟨congrArg (r • ·) h.1, congrArg (r • ·) h.2.1, congrArg (r • ·) h.2.2⟩

omit [NeZero (2 : K)] in
theorem mem_glueRel {A₂ : Type*} [AddCommGroup A₂] [Module K A₂] {a a' : A₂} {b b' : A₁}
    {c c' : A₀} : (((a, b), b', c), a', c') ∈ glueRel K A₂ A₁ A₀ ↔ a = a' ∧ b = b' ∧ c = c' :=
  Iff.rfl

section Gluing

variable {A₂ A₃ A₂' H₁ H₂ H₃ H₂₁ H₃₂ H₁' H₂' : Type*} [AddCommGroup A₂] [Module K A₂]
  [AddCommGroup A₃] [Module K A₃] [AddCommGroup A₂'] [Module K A₂'] [AddCommGroup H₁] [Module K H₁]
  [AddCommGroup H₂] [Module K H₂] [AddCommGroup H₃] [Module K H₃] [AddCommGroup H₂₁] [Module K H₂₁]
  [AddCommGroup H₃₂] [Module K H₃₂] [AddCommGroup H₁'] [Module K H₁'] [AddCommGroup H₂']
  [Module K H₂'] {b₂ : BilinForm K A₂} {b₃ : BilinForm K A₃} {b₂' : BilinForm K A₂'}
  {E₁ : EndValues b₁ b₀ H₁} {E₂ : EndValues b₂ b₁ H₂} {E₃ : EndValues b₃ b₂ H₃}
  {E : EndValues b₂ b₀ H}

/-- The spinors on a bordism that is glued from two parts: pairs of spinors on the parts with the
same values at the middle end. -/
structure IsGlued (E₂ : EndValues b₂ b₁ H₂) (E₁ : EndValues b₁ b₀ H₁) (E : EndValues b₂ b₀ H)
    (r₂ : H →ₗ[K] H₂) (r₁ : H →ₗ[K] H₁) : Prop where
  outgoing : ∀ x, E₂.outgoing (r₂ x) = E.outgoing x
  middle : ∀ x, E₂.incoming (r₂ x) = E₁.outgoing (r₁ x)
  incoming : ∀ x, E₁.incoming (r₁ x) = E.incoming x
  existsUnique : ∀ x₂ x₁, E₂.incoming x₂ = E₁.outgoing x₁ → ∃! x, r₂ x = x₂ ∧ r₁ x = x₁

namespace IsGlued

variable {r₂ : H →ₗ[K] H₂} {r₁ : H →ₗ[K] H₁}

theorem isComposite (h : IsGlued E₂ E₁ E r₂ r₁) :
    E₂.filling.IsComposite E₁.filling E.filling r₂ r₁ (glueRel K A₂ A₁ A₀) where
  injective x h₂ h₁ := (h.existsUnique 0 0 ((map_zero _).trans (map_zero _).symm)).unique
    ⟨h₂, h₁⟩ ⟨map_zero _, map_zero _⟩
  quadratic := by
    rintro ⟨⟨⟨a, b⟩, b', c⟩, a', c'⟩ hx
    obtain ⟨rfl, rfl, rfl⟩ := mem_glueRel.1 hx
    change b₂ a a + -b₁ b b + (b₁ b b + -b₀ c c) = b₂ a a + -b₀ c c
    ring
  pair := by
    rintro ⟨⟨⟨a, b⟩, b', c⟩, a', c'⟩ hx x
    obtain ⟨rfl, rfl, rfl⟩ := mem_glueRel.1 hx
    rw [pair_filling, pair_filling, pair_filling, h.outgoing, h.middle, h.incoming]
    ring
  exists_mem v := ⟨((v.1, 0), 0, v.2), rfl, rfl, rfl⟩
  exists_pair p₂ p₁ hp := by
    have := E₁.finite_outgoing
    let φ : H₂ × H₁ →ₗ[K] A₁ := (-E₂.incoming).coprod E₁.outgoing
    have hq : p₂.coprod p₁ ∈ LinearMap.range φ.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      rintro ⟨x₂, x₁⟩ hx
      obtain ⟨x, ⟨rfl, rfl⟩, -⟩ := h.existsUnique x₂ x₁ (neg_add_eq_zero.1 hx)
      exact hp x
    obtain ⟨l, hl⟩ := hq
    have hb (a : A₁) : b₁ ((b₁.toDual E₁.nondegenerate_outgoing).symm ((2 : K)⁻¹ • l)) a =
        (2 : K)⁻¹ * l a := LinearMap.BilinForm.apply_toDual_symm_apply _ _
    refine ⟨((0, (b₁.toDual E₁.nondegenerate_outgoing).symm ((2 : K)⁻¹ • l)),
      (b₁.toDual E₁.nondegenerate_outgoing).symm ((2 : K)⁻¹ • l), 0), ⟨rfl, rfl, rfl⟩,
      LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_⟩
    · rw [pair_filling, hb, map_zero, LinearMap.zero_apply, zero_sub, mul_neg,
        mul_inv_cancel_left₀ two_ne_zero]
      simpa [φ] using LinearMap.congr_fun hl (x, 0)
    · rw [pair_filling, hb, map_zero, LinearMap.zero_apply, sub_zero,
        mul_inv_cancel_left₀ two_ne_zero]
      simpa [φ] using LinearMap.congr_fun hl (0, x)

/-- The product of elements of the Fock spaces of the parts. -/
def mul (h : IsGlued E₂ E₁ E r₂ r₁) :
    Fock E₂.filling →ₗ[K] Fock E₁.filling →ₗ[K] Fock E.filling :=
  h.isComposite.mul

variable [FiniteDimensional K H₁] [FiniteDimensional K H₂] [FiniteDimensional K H₃]
  [FiniteDimensional K H₁'] [FiniteDimensional K H₂'] [FiniteDimensional K H₂₁]
  [FiniteDimensional K H₃₂]

theorem parity_mul (h : IsGlued E₂ E₁ E r₂ r₁) (x y) :
    Fock.parity _ (h.mul x y) = h.mul (Fock.parity _ x) (Fock.parity _ y) :=
  h.isComposite.parity_mul x y

/-- The boundary values act on a product. -/
theorem act_mul (h : IsGlued E₂ E₁ E r₂ r₁) (a₂ : A₂) (a₁ : A₁) (a₀ : A₀) (x y) :
    Fock.act _ (a₂, a₀) (h.mul x y) =
      h.mul (Fock.act _ (a₂, a₁) x) y + h.mul (Fock.parity _ x) (Fock.act _ (a₁, a₀) y) :=
  h.isComposite.act_mul (mem_glueRel.2 ⟨rfl, rfl, rfl⟩) x y

theorem surjective_mul (h : IsGlued E₂ E₁ E r₂ r₁) :
    Function.Surjective (TensorProduct.lift h.mul) :=
  h.isComposite.surjective_mul

theorem one_mul [FiniteDimensional K H'] {I : EndValues b₁ b₁ H'} {k₂ : H₁ →ₗ[K] H'}
    {k₁ : H₁ →ₗ[K] H₁} (k : IsGlued I E₁ E₁ k₂ k₁) (hI : I.outgoing = I.incoming)
    (hk : k₁ = .id) (x) : k.mul (Fock.one _) x = x := by
  subst hk
  exact (Fock.move_id (fun _ => rfl) (fun _ => rfl) _).symm.trans (k.isComposite.move_one_mul
    (.refl _) (fun c => ⟨(c.1, c.1), I.pair_diagonal hI c.1, mem_glueRel.2 ⟨rfl, rfl, rfl⟩⟩) x)

theorem mul_one [FiniteDimensional K H'] {I : EndValues b₁ b₁ H'} {l₂ : H₂ →ₗ[K] H₂}
    {l₁ : H₂ →ₗ[K] H'} (l : IsGlued E₂ I E₂ l₂ l₁) (hI : I.outgoing = I.incoming)
    (hl : l₂ = .id) (x) : l.mul x (Fock.one _) = x := by
  subst hl
  exact (Fock.move_id (fun _ => rfl) (fun _ => rfl) _).symm.trans (l.isComposite.move_mul_one
    (.refl _) (fun c => ⟨(c.2, c.2), I.pair_diagonal hI c.2, mem_glueRel.2 ⟨rfl, rfl, rfl⟩⟩) x)

/-- The product over the algebra of the middle end.  Here `I` are the spinors on this end itself. -/
theorem ker_mul [FiniteDimensional K H'] (h : IsGlued E₂ E₁ E r₂ r₁) {I : EndValues b₁ b₁ H'}
    {l₂ : H₂ →ₗ[K] H₂} {l₁ : H₂ →ₗ[K] H'} {k₂ : H₁ →ₗ[K] H'} {k₁ : H₁ →ₗ[K] H₁}
    (l : IsGlued E₂ I E₂ l₂ l₁)
    (k : IsGlued I E₁ E₁ k₂ k₁) (hI : I.outgoing = I.incoming) (hl : l₂ = .id) (hk : k₁ = .id) :
    LinearMap.ker (TensorProduct.lift h.mul) ≤ Submodule.span K
      {z | ∃ x a y, z = l.mul x a ⊗ₜ[K] y - x ⊗ₜ[K] k.mul a y} := by
  refine (h.isComposite.ker_mul E₂.exists_polar_eq E₁.exists_polar_eq fun a ha => ?_).trans
    (Submodule.span_le.2 ?_)
  · obtain ⟨⟨a₂, a₁⟩, a₁', a₀⟩ := a
    have key (α : A₂) (β : A₁) (γ : A₀) :
        2 * (b₂ a₂ α - b₁ a₁ β) + 2 * (b₁ a₁' β - b₀ a₀ γ) = 0 := by
      have := ha (((α, β), β, γ), α, γ) (mem_glueRel.2 ⟨rfl, rfl, rfl⟩)
      rwa [polar_endsForm E₂.isSymm_outgoing E₂.isSymm_incoming,
        polar_endsForm E₁.isSymm_outgoing E₁.isSymm_incoming] at this
    refine mem_glueRel.2 ⟨E₂.nondegenerate_outgoing.1 _ fun α => ?_,
      sub_eq_zero.1 (E₁.nondegenerate_outgoing.1 _ fun β => ?_),
      E₁.nondegenerate_incoming.1 _ fun γ => ?_⟩
    · simpa [(two_ne_zero : (2 : K) ≠ 0)] using key α 0 0
    · have := key 0 β 0
      rw [map_zero, map_zero, zero_sub, sub_zero, ← mul_add,
        mul_eq_zero_iff_left two_ne_zero] at this
      rw [map_sub, LinearMap.sub_apply]
      linear_combination -this
    · simpa [(two_ne_zero : (2 : K) ≠ 0)] using key 0 0 γ
  · rintro z ⟨⟨⟨a₂, b⟩, b', a₀⟩, x, y, hc, rfl⟩
    obtain ⟨rfl, rfl, rfl⟩ := mem_glueRel.1 hc
    have e₁ := k.act_mul b 0 0 (Fock.one _) y
    have e₂ := l.act_mul 0 0 b (Fock.parity _ (Fock.parity _ x)) (Fock.one _)
    have e₃ : Fock.act I.filling (0, b) (Fock.one _) = -Fock.act I.filling (b, 0) (Fock.one _) := by
      rw [eq_neg_iff_add_eq_zero, ← LinearMap.add_apply, ← map_add]
      refine Fock.act_one ?_
      rw [Prod.mk_add_mk, zero_add, add_zero]
      exact I.pair_diagonal hI b
    rw [k.one_mul hI hk, ← Prod.zero_eq_mk, map_zero, LinearMap.zero_apply, map_zero,
      add_zero] at e₁
    rw [l.mul_one hI hl, ← Prod.zero_eq_mk, map_zero, LinearMap.zero_apply, map_zero,
      LinearMap.zero_apply, zero_add, Fock.parity_parity, e₃, map_neg] at e₂
    have e : Fock.act E₂.filling (0, b) x ⊗ₜ[K] y +
        Fock.parity _ x ⊗ₜ[K] Fock.act E₁.filling (b, 0) y =
          -(l.mul (Fock.parity _ x) (Fock.act I.filling (b, 0) (Fock.one _)) ⊗ₜ[K] y -
            Fock.parity _ x ⊗ₜ[K] k.mul (Fock.act I.filling (b, 0) (Fock.one _)) y) := by
      rw [e₁, e₂, TensorProduct.neg_tmul]
      abel
    exact e ▸ neg_mem (Submodule.subset_span ⟨_, _, _, rfl⟩)

theorem mul_assoc {E₂₁ : EndValues b₂ b₀ H₂₁} {E₃₂ : EndValues b₃ b₁ H₃₂} {E : EndValues b₃ b₀ H}
    {p₂ : H₂₁ →ₗ[K] H₂} {p₁ : H₂₁ →ₗ[K] H₁} {q₂ : H →ₗ[K] H₃} {q₁ : H →ₗ[K] H₂₁}
    {p₂' : H₃₂ →ₗ[K] H₃} {p₁' : H₃₂ →ₗ[K] H₂} {q₂' : H →ₗ[K] H₃₂} {q₁' : H →ₗ[K] H₁}
    (p : IsGlued E₂ E₁ E₂₁ p₂ p₁) (q : IsGlued E₃ E₂₁ E q₂ q₁) (p' : IsGlued E₃ E₂ E₃₂ p₂' p₁')
    (q' : IsGlued E₃₂ E₁ E q₂' q₁') (h₁ : p₁ ∘ₗ q₁ = q₁') (h₂ : p₂ ∘ₗ q₁ = p₁' ∘ₗ q₂')
    (h₃ : q₂ = p₂' ∘ₗ q₂') (z y x) : q.mul z (p.mul y x) = q'.mul (p'.mul z y) x := by
  refine (Filling.IsComposite.mul_assoc p'.isComposite q'.isComposite p.isComposite q.isComposite
    h₃.symm h₂.symm h₁.symm ?_ z y x).symm
  rintro ⟨a, b⟩ ⟨b', c⟩ ⟨c', d⟩ ⟨a', d'⟩ ⟨b'', d''⟩ h h'
  obtain ⟨rfl, rfl, rfl⟩ := mem_glueRel.1 h
  obtain ⟨rfl, rfl, rfl⟩ := mem_glueRel.1 h'
  exact ⟨(a, c), mem_glueRel.2 ⟨rfl, rfl, rfl⟩, mem_glueRel.2 ⟨rfl, rfl, rfl⟩⟩

theorem move_mul [FiniteDimensional K H] {E₁' : EndValues b₁' b₀' H₁'} {E₂' : EndValues b₂' b₁' H₂'}
    {E' : EndValues b₂' b₀' H'} {r₂' : H' →ₗ[K] H₂'} {r₁' : H' →ₗ[K] H₁'}
    (h : IsGlued E₂ E₁ E r₂ r₁) (h' : IsGlued E₂' E₁' E' r₂' r₁') {f₂ : Hom E₂ E₂'}
    {f₁ : Hom E₁ E₁'} {f : Hom E E'} (i₂ : f₂.IsIso) (i₁ : f₁.IsIso) (i : f.IsIso)
    (h₂ : f₂.outgoing = f.outgoing) (h₁ : f₂.incoming = f₁.outgoing)
    (h₀ : f₁.incoming = f.incoming) (hr₂ : r₂' ∘ₗ f.spinor = f₂.spinor ∘ₗ r₂)
    (hr₁ : r₁' ∘ₗ f.spinor = f₁.spinor ∘ₗ r₁) (x y) :
    f.move (h.mul x y) = h'.mul (f₂.move x) (f₁.move y) := by
  refine h.isComposite.move_mul h'.isComposite i₂.isIso i₁.isIso i.isIso
    (LinearMap.congr_fun hr₂) (LinearMap.congr_fun hr₁) ?_ x y
  rintro ⟨a, b⟩ ⟨b', c⟩ ⟨a', c'⟩ h
  obtain ⟨rfl, rfl, rfl⟩ := mem_glueRel.1 h
  exact mem_glueRel.2 ⟨LinearMap.congr_fun h₂ a, LinearMap.congr_fun h₁ b, LinearMap.congr_fun h₀ c⟩

end IsGlued

end Gluing

section Union

variable {C₀ C₁ G : Type*} [AddCommGroup C₀] [Module K C₀] [AddCommGroup C₁] [Module K C₁]
  [AddCommGroup G] [Module K G] {c₀ : BilinForm K C₀} {c₁ : BilinForm K C₁} {F : EndValues c₁ c₀ G}

/-- The values at the ends of a disjoint union, with their restrictions to the parts. -/
def unionRel (p : Hom F E) (p' : Hom F E') :
    Submodule K (((A₁ × A₀) × (A₁' × A₀')) × (C₁ × C₀)) where
  carrier := {x | x.1.1 = p.outgoing.prodMap p.incoming x.2 ∧
    x.1.2 = p'.outgoing.prodMap p'.incoming x.2}
  add_mem' h h' := ⟨(congrArg₂ (· + ·) h.1 h'.1).trans (map_add _ _ _).symm,
    (congrArg₂ (· + ·) h.2 h'.2).trans (map_add _ _ _).symm⟩
  zero_mem' := ⟨(map_zero _).symm, (map_zero _).symm⟩
  smul_mem' r _ h := ⟨(congrArg (r • ·) h.1).trans (map_smul _ r _).symm,
    (congrArg (r • ·) h.2).trans (map_smul _ r _).symm⟩

omit [NeZero (2 : K)] in
theorem mem_unionRel {p : Hom F E} {p' : Hom F E'} {a : A₁ × A₀} {b : A₁' × A₀'} {c : C₁ × C₀} :
    ((a, b), c) ∈ unionRel p p' ↔ a = (p.outgoing c.1, p.incoming c.2) ∧
      b = (p'.outgoing c.1, p'.incoming c.2) :=
  Iff.rfl

/-- The spinors on a disjoint union, with their restrictions to the parts. -/
structure Hom.IsUnion (p : Hom F E) (p' : Hom F E') : Prop where
  existsUnique : ∀ x x', ∃! y, p.spinor y = x ∧ p'.spinor y = x'
  existsUnique_outgoing : ∀ a a', ∃! c, p.outgoing c = a ∧ p'.outgoing c = a'
  existsUnique_incoming : ∀ a a', ∃! c, p.incoming c = a ∧ p'.incoming c = a'
  form_outgoing : ∀ a b, c₁ a b =
    b₁ (p.outgoing a) (p.outgoing b) + b₁' (p'.outgoing a) (p'.outgoing b)
  form_incoming : ∀ a b, c₀ a b =
    b₀ (p.incoming a) (p.incoming b) + b₀' (p'.incoming a) (p'.incoming b)
  outgoing_left : ∀ y, E.outgoing (p.spinor y) = p.outgoing (F.outgoing y)
  outgoing_right : ∀ y, E'.outgoing (p'.spinor y) = p'.outgoing (F.outgoing y)
  incoming_left : ∀ y, E.incoming (p.spinor y) = p.incoming (F.incoming y)
  incoming_right : ∀ y, E'.incoming (p'.spinor y) = p'.incoming (F.incoming y)

namespace Hom.IsUnion

variable {p : Hom F E} {p' : Hom F E'}

theorem isComposite (h : p.IsUnion p') :
    E.filling.IsComposite E'.filling F.filling p.spinor p'.spinor (unionRel p p') where
  injective x h₁ h₂ := (h.existsUnique 0 0).unique ⟨h₁, h₂⟩ ⟨map_zero _, map_zero _⟩
  quadratic := by
    rintro ⟨⟨a, b⟩, c⟩ hc
    obtain ⟨rfl, rfl⟩ := mem_unionRel.1 hc
    change b₁ _ _ + -b₀ _ _ + (b₁' _ _ + -b₀' _ _) = c₁ c.1 c.1 + -c₀ c.2 c.2
    rw [h.form_outgoing, h.form_incoming, neg_add]
    exact add_add_add_comm _ _ _ _
  pair := by
    rintro ⟨⟨a, b⟩, c⟩ hc x
    obtain ⟨rfl, rfl⟩ := mem_unionRel.1 hc
    rw [pair_filling, pair_filling, pair_filling, h.form_outgoing, h.form_incoming,
      h.outgoing_left, h.outgoing_right, h.incoming_left, h.incoming_right]
    ring
  exists_mem _ := ⟨(_, _), mem_unionRel.2 ⟨rfl, rfl⟩⟩
  exists_pair q q' hq := by
    refine ⟨0, ⟨(map_zero _).symm, (map_zero _).symm⟩, LinearMap.ext fun x => ?_,
      LinearMap.ext fun x => ?_⟩
    · obtain ⟨y, ⟨rfl, h₀⟩, -⟩ := h.existsUnique x 0
      have := hq y
      rw [h₀, map_zero, add_zero] at this
      rw [this]
      exact LinearMap.congr_fun (map_zero _) _
    · obtain ⟨y, ⟨h₀, rfl⟩, -⟩ := h.existsUnique 0 x
      have := hq y
      rw [h₀, map_zero, zero_add] at this
      rw [this]
      exact LinearMap.congr_fun (map_zero _) _

/-- The product of elements of the Fock spaces of the parts of a disjoint union. -/
def mul (h : p.IsUnion p') : Fock E.filling →ₗ[K] Fock E'.filling →ₗ[K] Fock F.filling :=
  h.isComposite.mul

variable [FiniteDimensional K H] [FiniteDimensional K H'] [FiniteDimensional K H'']

theorem parity_mul (h : p.IsUnion p') (x y) :
    Fock.parity _ (h.mul x y) = h.mul (Fock.parity _ x) (Fock.parity _ y) :=
  h.isComposite.parity_mul x y

/-- The boundary values act on a product. -/
theorem act_mul (h : p.IsUnion p') (c₁ : C₁) (c₀ : C₀) (x y) :
    Fock.act _ (c₁, c₀) (h.mul x y) = h.mul (Fock.act _ (p.outgoing c₁, p.incoming c₀) x) y +
      h.mul (Fock.parity _ x) (Fock.act _ (p'.outgoing c₁, p'.incoming c₀) y) :=
  h.isComposite.act_mul (c := (c₁, c₀)) ⟨rfl, rfl⟩ x y

theorem isTensorProduct_mul (h : p.IsUnion p') : IsTensorProduct h.mul := by
  refine ⟨(LinearMap.ker_eq_bot.1 (eq_bot_iff.2 ((h.isComposite.ker_mul E.exists_polar_eq
    E'.exists_polar_eq fun a ha => ?_).trans (Submodule.span_le.2 ?_)))),
      h.isComposite.surjective_mul⟩
  · have key (v : A₁ × A₀) (w : A₁' × A₀') : QuadraticMap.polar (endsForm b₁ b₀) a.1 v +
        QuadraticMap.polar (endsForm b₁' b₀') a.2 w = 0 := by
      obtain ⟨c₁, ⟨h₁, h₁'⟩, -⟩ := h.existsUnique_outgoing v.1 w.1
      obtain ⟨c₀, ⟨h₀, h₀'⟩, -⟩ := h.existsUnique_incoming v.2 w.2
      exact ha ((v, w), c₁, c₀) (mem_unionRel.2
        ⟨Prod.ext h₁.symm h₀.symm, Prod.ext h₁'.symm h₀'.symm⟩)
    have h1 : a.1 = 0 := E.eq_zero_of_polar fun v => by
      have := key v 0
      rwa [QuadraticMap.polar_zero_right, add_zero] at this
    have h2 : a.2 = 0 := E'.eq_zero_of_polar fun v => by
      have := key 0 v
      rwa [QuadraticMap.polar_zero_right, zero_add] at this
    rw [show a = 0 from Prod.ext h1 h2]
    exact zero_mem _
  · rintro z ⟨⟨a, b⟩, x, y, hc, rfl⟩
    obtain ⟨rfl, rfl⟩ := mem_unionRel.1 hc
    have h1 : (p.outgoing (0 : C₁ × C₀).1, p.incoming (0 : C₁ × C₀).2) = 0 :=
      Prod.ext (map_zero _) (map_zero _)
    have h2 : (p'.outgoing (0 : C₁ × C₀).1, p'.incoming (0 : C₁ × C₀).2) = 0 :=
      Prod.ext (map_zero _) (map_zero _)
    simp only [h1, h2, map_zero, LinearMap.zero_apply, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, add_zero]
    exact rfl

theorem mul_comm (h : p.IsUnion p') (h' : p'.IsUnion p) {m n : ℕ} {x : Fock E.filling}
    {y : Fock E'.filling} (hx : Fock.parity _ x = (-1 : ℤ) ^ m • x)
    (hy : Fock.parity _ y = (-1 : ℤ) ^ n • y) : h.mul x y = (-1 : ℤ) ^ (m * n) • h'.mul y x :=
  h.isComposite.mul_comm h'.isComposite (fun _ _ _ hc => ⟨hc.2, hc.1⟩) hx hy

/-- The empty bordism is a unit for disjoint unions. -/
theorem move_one_mul [FiniteDimensional K G] [Subsingleton A₁] [Subsingleton A₀]
    (h : p.IsUnion p') (i : p'.IsIso) (x) : p'.move (h.mul (Fock.one _) x) = x :=
  h.isComposite.move_one_mul i.isIso (fun c => ⟨(p.outgoing c.1, p.incoming c.2), by
    rw [Subsingleton.elim (p.outgoing c.1, p.incoming c.2) 0, map_zero],
    mem_unionRel.2 ⟨rfl, rfl⟩⟩) x

theorem mul_assoc {C₀' C₁' G' C₀'' C₁'' G'' : Type*} [AddCommGroup C₀'] [Module K C₀']
    [AddCommGroup C₁'] [Module K C₁'] [AddCommGroup G'] [Module K G'] [AddCommGroup C₀'']
    [Module K C₀''] [AddCommGroup C₁''] [Module K C₁''] [AddCommGroup G''] [Module K G'']
    [FiniteDimensional K G'] [FiniteDimensional K G''] {c₀' : BilinForm K C₀'}
    {c₁' : BilinForm K C₁'} {c₀'' : BilinForm K C₀''} {c₁'' : BilinForm K C₁''}
    {F' : EndValues c₁' c₀' G'} {F'' : EndValues c₁'' c₀'' G''} {a₁ : Hom F' E} {a₂ : Hom F' E'}
    {b₁ : Hom F F'} {b₂ : Hom F E''} {c₁ : Hom F'' E'} {c₂ : Hom F'' E''} {d₁ : Hom F E}
    {d₂ : Hom F F''} (a : a₁.IsUnion a₂) (b : b₁.IsUnion b₂) (c : c₁.IsUnion c₂) (d : d₁.IsUnion d₂)
    (h₁ : a₁.comp b₁ = d₁) (h₂ : a₂.comp b₁ = c₁.comp d₂) (h₃ : b₂ = c₂.comp d₂) (x y z) :
    b.mul (a.mul x y) z = d.mul x (c.mul y z) := by
  refine a.isComposite.mul_assoc b.isComposite c.isComposite d.isComposite
    (congrArg Hom.spinor h₁) (congrArg Hom.spinor h₂) (congrArg Hom.spinor h₃) ?_ x y z
  rintro u v w s t h h'
  obtain ⟨rfl, rfl⟩ := mem_unionRel.1 h
  obtain ⟨rfl, rfl⟩ := mem_unionRel.1 h'
  subst h₁ h₃
  exact ⟨(b₁.outgoing s.1, b₁.incoming s.2), mem_unionRel.2 ⟨rfl, Prod.ext
    (LinearMap.congr_fun (congrArg Hom.outgoing h₂) s.1).symm
    (LinearMap.congr_fun (congrArg Hom.incoming h₂) s.2).symm⟩, mem_unionRel.2 ⟨rfl, rfl⟩⟩

theorem move_mul {B₀ B₁ B₀' B₁' C₀' C₁' J J' G' : Type*} [AddCommGroup B₀] [Module K B₀]
    [AddCommGroup B₁] [Module K B₁] [AddCommGroup B₀'] [Module K B₀'] [AddCommGroup B₁']
    [Module K B₁'] [AddCommGroup C₀'] [Module K C₀'] [AddCommGroup C₁'] [Module K C₁']
    [AddCommGroup J] [Module K J] [AddCommGroup J'] [Module K J'] [AddCommGroup G'] [Module K G']
    [FiniteDimensional K G] [FiniteDimensional K J] [FiniteDimensional K J'] {d₀ : BilinForm K B₀}
    {d₁ : BilinForm K B₁} {d₀' : BilinForm K B₀'} {d₁' : BilinForm K B₁'} {c₀' : BilinForm K C₀'}
    {c₁' : BilinForm K C₁'} {D : EndValues d₁ d₀ J} {D' : EndValues d₁' d₀' J'}
    {F' : EndValues c₁' c₀' G'} {q : Hom F' D} {q' : Hom F' D'} (h : p.IsUnion p')
    (h' : q.IsUnion q') {f : Hom E D} {f' : Hom E' D'} {g : Hom F F'} (i : f.IsIso) (i' : f'.IsIso)
    (j : g.IsIso) (e : q.comp g = f.comp p) (e' : q'.comp g = f'.comp p') (x y) :
    g.move (h.mul x y) = h'.mul (f.move x) (f'.move y) := by
  refine h.isComposite.move_mul h'.isComposite i.isIso i'.isIso j.isIso
    (LinearMap.congr_fun (congrArg Hom.spinor e)) (LinearMap.congr_fun (congrArg Hom.spinor e'))
    ?_ x y
  rintro a b c hc
  obtain ⟨rfl, rfl⟩ := mem_unionRel.1 hc
  exact mem_unionRel.2 ⟨Prod.ext (LinearMap.congr_fun (congrArg Hom.outgoing e) c.1).symm
    (LinearMap.congr_fun (congrArg Hom.incoming e) c.2).symm,
    Prod.ext (LinearMap.congr_fun (congrArg Hom.outgoing e') c.1).symm
    (LinearMap.congr_fun (congrArg Hom.incoming e') c.2).symm⟩

end Hom.IsUnion

end Union

section Exchange

variable {A₂ A₂' C₀ C₁ C₂ H₁ H₂ H₁' H₂' G₁ G₂ G : Type*} [AddCommGroup A₂] [Module K A₂]
  [AddCommGroup A₂'] [Module K A₂'] [AddCommGroup C₀] [Module K C₀] [AddCommGroup C₁] [Module K C₁]
  [AddCommGroup C₂] [Module K C₂] [AddCommGroup H₁] [Module K H₁] [AddCommGroup H₂] [Module K H₂]
  [AddCommGroup H₁'] [Module K H₁'] [AddCommGroup H₂'] [Module K H₂'] [AddCommGroup G₁]
  [Module K G₁] [AddCommGroup G₂] [Module K G₂] [AddCommGroup G] [Module K G]
  {b₂ : BilinForm K A₂} {b₂' : BilinForm K A₂'} {c₀ : BilinForm K C₀} {c₁ : BilinForm K C₁}
  {c₂ : BilinForm K C₂} {E₁ : EndValues b₁ b₀ H₁} {E₂ : EndValues b₂ b₁ H₂} {E : EndValues b₂ b₀ H}
  {E₁' : EndValues b₁' b₀' H₁'} {E₂' : EndValues b₂' b₁' H₂'} {E' : EndValues b₂' b₀' H'}
  {F₁ : EndValues c₁ c₀ G₁} {F₂ : EndValues c₂ c₁ G₂} {F : EndValues c₂ c₀ G} {r₂ : H →ₗ[K] H₂}
  {r₁ : H →ₗ[K] H₁} {r₂' : H' →ₗ[K] H₂'} {r₁' : H' →ₗ[K] H₁'} {s₂ : G →ₗ[K] G₂} {s₁ : G →ₗ[K] G₁}
  {p₁ : Hom F₁ E₁} {p₁' : Hom F₁ E₁'} {p₂ : Hom F₂ E₂} {p₂' : Hom F₂ E₂'} {p : Hom F E}
  {p' : Hom F E'} [FiniteDimensional K H] [FiniteDimensional K H'] [FiniteDimensional K H₁]
  [FiniteDimensional K H₂] [FiniteDimensional K H₁'] [FiniteDimensional K H₂']
  [FiniteDimensional K G₁] [FiniteDimensional K G₂]

/-- Gluing of disjoint unions. -/
theorem IsGlued.mul_union (g : IsGlued E₂ E₁ E r₂ r₁) (g' : IsGlued E₂' E₁' E' r₂' r₁')
    (k : IsGlued F₂ F₁ F s₂ s₁) (u₁ : p₁.IsUnion p₁') (u₂ : p₂.IsUnion p₂') (u : p.IsUnion p')
    (h₂ : p.outgoing = p₂.outgoing) (h₁ : p₂.incoming = p₁.outgoing) (h₀ : p₁.incoming = p.incoming)
    (h₂' : p'.outgoing = p₂'.outgoing) (h₁' : p₂'.incoming = p₁'.outgoing)
    (h₀' : p₁'.incoming = p'.incoming) (e₂ : r₂ ∘ₗ p.spinor = p₂.spinor ∘ₗ s₂)
    (e₁ : r₁ ∘ₗ p.spinor = p₁.spinor ∘ₗ s₁) (e₂' : r₂' ∘ₗ p'.spinor = p₂'.spinor ∘ₗ s₂)
    (e₁' : r₁' ∘ₗ p'.spinor = p₁'.spinor ∘ₗ s₁) (x₂) {y₂ : Fock E₂'.filling}
    {x₁ : Fock E₁.filling} (y₁) {m n : ℕ} (hx : Fock.parity _ x₁ = (-1 : ℤ) ^ m • x₁)
    (hy : Fock.parity _ y₂ = (-1 : ℤ) ^ n • y₂) : k.mul (u₂.mul x₂ y₂) (u₁.mul x₁ y₁) =
      (-1 : ℤ) ^ (m * n) • u.mul (g.mul x₂ x₁) (g'.mul y₂ y₁) := by
  rw [Nat.mul_comm]
  refine u₂.isComposite.mul_mul_mul_comm u₁.isComposite k.isComposite g.isComposite g'.isComposite
    u.isComposite e₂.symm e₂'.symm e₁.symm e₁'.symm ?_ x₂ y₁ hy hx
  rintro x y z w ⟨v₁, v₀⟩ ⟨s₁, s₂⟩ ⟨t₁, t₂⟩ h h' h''
  obtain ⟨rfl, rfl⟩ := mem_unionRel.1 h
  obtain ⟨rfl, rfl⟩ := mem_unionRel.1 h'
  obtain ⟨rfl, rfl, rfl⟩ := mem_glueRel.1 h''
  exact ⟨_, _, mem_glueRel.2 ⟨rfl, LinearMap.congr_fun h₁ _, rfl⟩,
    mem_glueRel.2 ⟨rfl, LinearMap.congr_fun h₁' _, rfl⟩, mem_unionRel.2
      ⟨Prod.ext (LinearMap.congr_fun h₂ _).symm (LinearMap.congr_fun h₀ _),
        Prod.ext (LinearMap.congr_fun h₂' _).symm (LinearMap.congr_fun h₀' _)⟩⟩

end Exchange

/-- If the bordism is empty, the unit is a basis. -/
theorem existsUnique_smul_one [Subsingleton H] (x : Fock E.filling) :
    ∃! c : K, c • Fock.one _ = x :=
  Fock.existsUnique_smul_one _ x

end EndValues

end FurtherNotions

end
