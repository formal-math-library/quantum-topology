/-
The relations of the enveloping algebra of a Lie superalgebra.
-/
import Canon.Algebra.Vertex.Super.Enveloping
import Canon.Other.Proofs.FiniteType.LieWeightSystem.Enveloping
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Two forms of the relations of the enveloping algebra of a Lie superalgebra

The enveloping algebra of a Lie superalgebra is the quotient of the tensor algebra in which the
supercommutator of two homogeneous elements is their bracket. One form of the defining relation,
`Canon.FiniteType.LieSuperalgebra.EnvelopingRel`, relates `x y - (-1)^(|x| |y|) y x` to `[x, y]`;
the other, `LieSuperalgebra.EnvelopingRel`, relates `x y` to `(-1)^(|x| |y|) y x + [x, y]`.

## Main results

* `gradedEquiv`: the Lie superalgebras with given even and odd parts are the same in both settings.
* `envelopingRel`: the two relations have the same differences of related elements.
* `ringConGen_envelopingRel`, `envelopingEquiv`: they generate the same congruence of the tensor
  algebra, so the two enveloping algebras are isomorphic, by the identity on the Lie superalgebra.
-/

universe u v

noncomputable section

namespace Published.Links.LieSuperalgebra

open Canon.FiniteType (koszulSign)

variable {K : Type u} {L : Type v} [Field K] [AddCommGroup L] [Module K L]

/-- The signs of two exchanges with the same element multiply. -/
theorem sign_mul (i j l : ZMod 2) :
    (-1 : K) ^ (i.val * l.val) * (-1) ^ ((i + j).val * l.val) = (-1) ^ (j.val * l.val) := by
  match i, j with
  | 0, _ => simp
  | 1, 0 => simp [← mul_pow]
  | 1, 1 => simp [show (1 + 1 : ZMod 2) = 0 from rfl]

/-- Skew-symmetry moves the inner bracket of a term of the Jacobi identity to the right. -/
theorem jacobi_term (b : L →ₗ[K] L →ₗ[K] L) {i j l : ZMod 2} {w z : L}
    (h : b w z = -((-1 : K) ^ ((i + j).val * l.val) • b z w)) :
    (-1 : K) ^ (i.val * l.val) • b w z = -(koszulSign K j l • b z w) := by
  rw [h, smul_neg, smul_smul, sign_mul, koszulSign]

variable {𝓛 : ZMod 2 → Submodule K L} [DirectSum.Decomposition 𝓛]

/-- A Lie superalgebra with parts `𝓛 0` and `𝓛 1`, with the parts as a field. -/
def ofGraded (g : LieSuperalgebra 𝓛) : Canon.FiniteType.LieSuperalgebra K L where
  part := 𝓛
  isCompl := (DirectSum.Decomposition.isInternal 𝓛).isCompl zero_ne_one <| by
    ext i
    match i with
    | 0 => simp
    | 1 => simp
  bracket := g.bracket
  bracket_mem i j x hx y hy := g.bracket_mem i j x y hx hy
  skew i j x hx y hy := g.skew i j x y hx hy
  jacobi i j k x hx y hy z hz := by
    have h := g.jacobi i j k x y z hx hy hz
    rw [jacobi_term g.bracket (g.skew _ _ _ _ (g.bracket_mem i j x y hx hy) hz),
      jacobi_term g.bracket (g.skew _ _ _ _ (g.bracket_mem j k y z hy hz) hx),
      jacobi_term g.bracket (g.skew _ _ _ _ (g.bracket_mem k i z x hz hx) hy)] at h
    rw [← neg_eq_zero, ← h]
    abel

variable (𝓛) in
/-- The Lie superalgebras `LieSuperalgebra 𝓛` are the Lie superalgebras
`Canon.FiniteType.LieSuperalgebra K L` with parts `𝓛 0` and `𝓛 1`, with the same bracket. -/
def gradedEquiv : LieSuperalgebra 𝓛 ≃ {g : Canon.FiniteType.LieSuperalgebra K L // g.part = 𝓛} where
  toFun g := ⟨ofGraded g, rfl⟩
  invFun g :=
    { bracket := g.1.bracket
      bracket_mem := fun i j x y hx hy => by
        obtain ⟨g, rfl⟩ := g
        exact g.bracket_mem x hx y hy
      skew := fun i j x y hx hy => by
        obtain ⟨g, rfl⟩ := g
        exact g.skew x hx y hy
      jacobi := fun i j l x y z hx hy hz => by
        obtain ⟨g, rfl⟩ := g
        rw [jacobi_term g.bracket (g.skew _ (g.bracket_mem x hx y hy) _ hz),
          jacobi_term g.bracket (g.skew _ (g.bracket_mem y hy z hz) _ hx),
          jacobi_term g.bracket (g.skew _ (g.bracket_mem z hz x hx) _ hy), ← neg_eq_zero,
          ← g.jacobi x hx y hy z hz]
        abel }
  left_inv _ := rfl
  right_inv g := by
    obtain ⟨g, rfl⟩ := g
    rfl

/-- The bracket is kept. -/
theorem ofGraded_bracket (g : LieSuperalgebra 𝓛) : (ofGraded g).bracket = g.bracket := rfl

/-- The even and the odd part are kept. -/
theorem ofGraded_part (g : LieSuperalgebra 𝓛) : (ofGraded g).part = 𝓛 := rfl

/-- **Relations of the enveloping algebra.** The elements `a - b` for `a` and `b` related by
`Canon.FiniteType.LieSuperalgebra.EnvelopingRel` are those for `a` and `b` related by
`LieSuperalgebra.EnvelopingRel`: the relations differ by a term that is moved from one side to the
other. -/
theorem envelopingRel (g : LieSuperalgebra 𝓛) :
    {t | ∃ a b, (ofGraded g).EnvelopingRel a b ∧ t = a - b} =
      {t | ∃ a b, g.EnvelopingRel a b ∧ t = a - b} := by
  ext t
  constructor
  · rintro ⟨_, _, ⟨i, j, x, hx, y, hy, rfl, rfl⟩, rfl⟩
    exact ⟨_, _, .lie_compat i j x y hx hy, sub_sub _ _ _⟩
  · rintro ⟨_, _, ⟨i, j, x, y, hx, hy⟩, rfl⟩
    exact ⟨_, _, ⟨i, j, x, hx, y, hy, rfl, rfl⟩, (sub_sub _ _ _).symm⟩

/-- The relations `Canon.FiniteType.LieSuperalgebra.EnvelopingRel` and
`LieSuperalgebra.EnvelopingRel` generate the same congruence of the tensor algebra. -/
theorem ringConGen_envelopingRel (g : LieSuperalgebra 𝓛) :
    ringConGen (ofGraded g).EnvelopingRel = ringConGen g.EnvelopingRel := by
  have key : ∀ r s : TensorAlgebra K L → TensorAlgebra K L → Prop,
      {t | ∃ a b, r a b ∧ t = a - b} ⊆ {t | ∃ a b, s a b ∧ t = a - b} →
        ringConGen r ≤ ringConGen s := fun r s h => RingCon.ringConGen_le.2 fun a b hab => by
    obtain ⟨a', b', hs, e⟩ := h ⟨a, b, hab, rfl⟩
    have h' := (ringConGen s).add ((ringConGen s).sub (RingConGen.Rel.of a' b' hs)
      ((ringConGen s).refl b')) ((ringConGen s).refl b)
    rwa [← e, sub_add_cancel, sub_self, zero_add] at h'
  exact le_antisymm (key _ _ (envelopingRel g).subset) (key _ _ (envelopingRel g).superset)

/-- Two relations that generate the same congruence have the same quotient algebra. -/
def quotEquiv {A : Type*} [Ring A] [Algebra K A] {r s : A → A → Prop}
    (h : ringConGen r = ringConGen s) : RingQuot r ≃ₐ[K] RingQuot s :=
  have key : ∀ {r s : A → A → Prop}, ringConGen r ≤ ringConGen s → ∀ ⦃a b⦄, r a b →
      RingQuot.mkAlgHom K s a = RingQuot.mkAlgHom K s b := fun {r s} h a b hab =>
    (RingCon.ker_apply _).1 <| RingCon.ringConGen_le.1 (h.trans <| RingCon.ringConGen_le.2
      fun _ _ h => (RingCon.ker_apply _).2 (RingQuot.mkAlgHom_rel K h)) a b hab
  AlgEquiv.ofAlgHom (RingQuot.liftAlgHom K ⟨RingQuot.mkAlgHom K s, key h.le⟩)
    (RingQuot.liftAlgHom K ⟨RingQuot.mkAlgHom K r, key h.ge⟩)
    (RingQuot.ringQuot_ext' K _ _ (AlgHom.ext fun a => by simp))
    (RingQuot.ringQuot_ext' K _ _ (AlgHom.ext fun a => by simp))

/-- The two enveloping algebras of a Lie superalgebra are isomorphic. -/
def envelopingEquiv (g : LieSuperalgebra 𝓛) :
    (ofGraded g).EnvelopingAlgebra ≃ₐ[K] g.UniversalEnvelopingAlgebra :=
  quotEquiv (ringConGen_envelopingRel g)

/-- The isomorphism of the enveloping algebras is the identity on the Lie superalgebra. -/
theorem envelopingEquiv_toEnvelopingAlgebra (g : LieSuperalgebra 𝓛) (x : L) :
    envelopingEquiv g ((ofGraded g).toEnvelopingAlgebra x) =
      LieSuperalgebra.UniversalEnvelopingAlgebra.ι g x :=
  RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _

end Published.Links.LieSuperalgebra
