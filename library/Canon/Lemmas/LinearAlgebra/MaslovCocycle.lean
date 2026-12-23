/-
The cocycle identity of the Maslov index of Lagrangian subspaces.
-/
import Canon.LinearAlgebra.MaslovIndex
import Canon.Lemmas.LinearAlgebra.LagrangianTriple
import Canon.Lemmas.LinearAlgebra.IsotropicReduction

/-!
# The cocycle identity of the Maslov index

Let `ω` be an alternating form on a real vector space `V` of finite dimension, which may be
degenerate, and let `A`, `B`, `C`, `D` be Lagrangian subspaces.  Then
`μ(A, B, C) - μ(A, B, D) + μ(A, C, D) - μ(B, C, D) = 0` for the Maslov index `μ` of three
subspaces.

The proof uses the closed quadrilaterals with sides in the four subspaces: the triples
`(a, b, c)` with `a ∈ A`, `b ∈ B`, `c ∈ C` and `a + b + c ∈ D`, with the quadratic form
`ω b a + ω c (a + b)`.  Cutting a quadrilateral along the diagonal from `A` to `C` writes it as
a sum of a triangle with sides in `A`, `B`, `C` and a triangle with sides in `A`, `C`, `D`; the
quadrilaterals obtained in this way are those orthogonal to the quadrilaterals `(u, 0, -u)` with
`u ∈ A ∩ C`, on which the form vanishes, so the signature of the form on quadrilaterals is
`μ(A, B, C) + μ(A, C, D)`.  Turning the quadrilateral by one side does not change the form, and
cutting along the other diagonal gives `μ(B, C, D) + μ(B, D, A)`.

## Main results

* `LinearMap.BilinForm.sig_maslovQuadForm`: the signature of the form on quadrilaterals is
  `μ(A, B, C) + μ(A, C, D)`.
* `LinearMap.BilinForm.maslovIndexB_add_eq_add`: for four Lagrangian subspaces,
  `μ(A, B, C) + μ(A, C, D) = μ(B, C, D) + μ(B, D, A)`.
* `LinearMap.BilinForm.maslovIndexB_rotate`: for three Lagrangian subspaces,
  `μ(B, D, A) = μ(A, B, D)`.
* `LinearMap.BilinForm.maslovIndexB_cocycle`: the cocycle identity.
-/

open QuadraticMap Module

noncomputable section

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The triples `(a, b, c)` of vectors with `a ∈ A`, `b ∈ B`, `c ∈ C` and `a + b + c ∈ D`: the
closed quadrilaterals with sides `a`, `b`, `c`, `-(a + b + c)` in the four subspaces. -/
def maslovQuadDomain (A B C D : Submodule ℝ V) : Submodule ℝ (V × V × V) :=
  A.prod (B.prod C) ⊓
    D.comap (LinearMap.fst ℝ V (V × V) +
      (LinearMap.fst ℝ V V + LinearMap.snd ℝ V V).comp (LinearMap.snd ℝ V (V × V)))

/-- Membership in the space of quadrilaterals. -/
theorem mem_maslovQuadDomain {A B C D : Submodule ℝ V} {x : V × V × V} :
    x ∈ maslovQuadDomain A B C D ↔
      x.1 ∈ A ∧ x.2.1 ∈ B ∧ x.2.2 ∈ C ∧ x.1 + (x.2.1 + x.2.2) ∈ D := by
  simp [maslovQuadDomain, Submodule.mem_prod, and_assoc]

/-- The quadratic form `(a, b, c) ↦ ω b a + ω c (a + b)` on the quadrilaterals with sides in
`A`, `B`, `C`, `D`. -/
def maslovQuadForm (ω : LinearMap.BilinForm ℝ V) (A B C D : Submodule ℝ V) :
    QuadraticForm ℝ (maslovQuadDomain A B C D) :=
  (LinearMap.BilinMap.toQuadraticMap
    (ω.compl₁₂ ((LinearMap.fst ℝ V V).comp (LinearMap.snd ℝ V (V × V)))
        (LinearMap.fst ℝ V (V × V)) +
      ω.compl₁₂ ((LinearMap.snd ℝ V V).comp (LinearMap.snd ℝ V (V × V)))
        (LinearMap.fst ℝ V (V × V) +
          (LinearMap.fst ℝ V V).comp (LinearMap.snd ℝ V (V × V))))).restrict _

/-- The value of the form on a quadrilateral. -/
theorem maslovQuadForm_apply (ω : LinearMap.BilinForm ℝ V) (A B C D : Submodule ℝ V)
    (x : maslovQuadDomain A B C D) :
    maslovQuadForm ω A B C D x =
      ω (x : V × V × V).2.1 (x : V × V × V).1 +
        ω (x : V × V × V).2.2 ((x : V × V × V).1 + (x : V × V × V).2.1) := by
  simp [maslovQuadForm]

section Glue

variable (A B C D : Submodule ℝ V)

/-- Gluing a triangle with sides in `A`, `B`, `C` to a triangle with sides in `A`, `C`, `D`: the
pairs `(a₁, b)` and `(a₂, c₂)` go to the quadrilateral `(a₁ + a₂, b, c₂ - (a₁ + b))`. -/
def maslovQuadGlue : maslovDomain A B C × maslovDomain A C D →ₗ[ℝ] maslovQuadDomain A B C D :=
  LinearMap.codRestrict _
    ((((LinearMap.fst ℝ V V).comp (LinearMap.fst ℝ (V × V) (V × V)) +
          (LinearMap.fst ℝ V V).comp (LinearMap.snd ℝ (V × V) (V × V))).prod
        (((LinearMap.snd ℝ V V).comp (LinearMap.fst ℝ (V × V) (V × V))).prod
          ((LinearMap.snd ℝ V V).comp (LinearMap.snd ℝ (V × V) (V × V)) -
            (LinearMap.fst ℝ V V + LinearMap.snd ℝ V V).comp
              (LinearMap.fst ℝ (V × V) (V × V))))).comp
      ((maslovDomain A B C).subtype.prodMap (maslovDomain A C D).subtype))
    (by
      rintro ⟨⟨⟨a₁, b⟩, h₁⟩, ⟨⟨a₂, c₂⟩, h₂⟩⟩
      simp only [maslovDomain, Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_comap,
        LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply] at h₁ h₂
      rw [mem_maslovQuadDomain]
      refine ⟨A.add_mem h₁.1.1 h₂.1.1, h₁.1.2, C.sub_mem h₂.1.2 h₁.2, ?_⟩
      have e : a₁ + a₂ + (b + (c₂ - (a₁ + b))) = a₂ + c₂ := by abel
      change a₁ + a₂ + (b + (c₂ - (a₁ + b))) ∈ D
      rw [e]
      exact h₂.2)

/-- The quadrilateral obtained by gluing two triangles, in coordinates. -/
theorem maslovQuadGlue_apply (p : maslovDomain A B C × maslovDomain A C D) :
    (maslovQuadGlue A B C D p : V × V × V) =
      ((p.1 : V × V).1 + (p.2 : V × V).1, (p.1 : V × V).2,
        (p.2 : V × V).2 - ((p.1 : V × V).1 + (p.1 : V × V).2)) := rfl

/-- The quadrilaterals `(u, 0, -u)`, with `u` in `A` and in `C`. -/
def maslovQuadDiagonal : Submodule ℝ (maslovQuadDomain A B C D) :=
  LinearMap.ker
    ((((LinearMap.fst ℝ V V).comp (LinearMap.snd ℝ V (V × V))).prod
        (LinearMap.fst ℝ V (V × V) +
          (LinearMap.snd ℝ V V).comp (LinearMap.snd ℝ V (V × V)))).comp
      (maslovQuadDomain A B C D).subtype)

variable {A B C D}

/-- Membership in the space of quadrilaterals `(u, 0, -u)`. -/
theorem mem_maslovQuadDiagonal {x : maslovQuadDomain A B C D} :
    x ∈ maslovQuadDiagonal A B C D ↔
      (x : V × V × V).2.1 = 0 ∧ (x : V × V × V).2.2 = -(x : V × V × V).1 := by
  simp [maslovQuadDiagonal, eq_neg_iff_add_eq_zero, add_comm]

variable {ω : LinearMap.BilinForm ℝ V}

/-- The form on a quadrilateral glued from two triangles is the sum of the forms of the Maslov
index on the two triangles, if `ω` is alternating and vanishes on `A` and on `C`. -/
theorem maslovQuadForm_glue (hω : ω.IsAlt) (hA : ∀ a ∈ A, ∀ a' ∈ A, ω a a' = 0)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, ω c c' = 0) (p : maslovDomain A B C × maslovDomain A C D) :
    maslovQuadForm ω A B C D (maslovQuadGlue A B C D p) =
      maslovForm ω A B C p.1 + maslovForm ω A C D p.2 := by
  obtain ⟨⟨⟨a₁, b⟩, h₁⟩, ⟨⟨a₂, c₂⟩, h₂⟩⟩ := p
  have f₁ : maslovForm ω A B C ⟨(a₁, b), h₁⟩ = ω b (a₁ + b) := by simp [maslovForm]
  have f₂ : maslovForm ω A C D ⟨(a₂, c₂), h₂⟩ = ω c₂ (a₂ + c₂) := by simp [maslovForm]
  simp only [maslovDomain, Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_comap,
    LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply] at h₁ h₂
  have e₁ : ω a₁ a₂ = 0 := hA a₁ h₁.1.1 a₂ h₂.1.1
  have e₂ : ω c₂ (a₁ + b) = 0 := hC c₂ h₂.1.2 _ h₁.2
  have e₃ : -ω b a₁ = ω a₁ b := LinearMap.IsAlt.neg (B := ω) hω b a₁
  rw [map_add] at e₂
  rw [maslovQuadForm_apply, maslovQuadGlue_apply, f₁, f₂]
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hω.self_eq_zero]
  linarith

/-- The polar form of the form on quadrilaterals, for a quadrilateral `(u, 0, -u)` and a
quadrilateral `(a, b, c)`, is `2 * ω b u`, if `ω` is alternating and vanishes on `A` and
on `C`. -/
theorem polar_maslovQuadForm_of_mem_diagonal (hω : ω.IsAlt) (hA : ∀ a ∈ A, ∀ a' ∈ A, ω a a' = 0)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, ω c c' = 0) {x : maslovQuadDomain A B C D}
    (hx : x ∈ maslovQuadDiagonal A B C D) (y : maslovQuadDomain A B C D) :
    polar (maslovQuadForm ω A B C D) x y = 2 * ω (y : V × V × V).2.1 (x : V × V × V).1 := by
  obtain ⟨⟨u, v, w⟩, hx'⟩ := x
  obtain ⟨⟨a, b, c⟩, hy'⟩ := y
  obtain ⟨hv, hw⟩ := mem_maslovQuadDiagonal.1 hx
  rw [mem_maslovQuadDomain] at hx' hy'
  dsimp only at hv hw hx' hy' ⊢
  subst hv hw
  have e₁ : ω u a = 0 := hA u hx'.1 a hy'.1
  have e₂ : ω c u = 0 := hC c hy'.2.2.1 u (by simpa using hx'.2.2.1)
  have e₃ : -ω b u = ω u b := LinearMap.IsAlt.neg (B := ω) hω b u
  rw [polar, maslovQuadForm_apply, maslovQuadForm_apply, maslovQuadForm_apply]
  simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, map_add, map_neg, map_zero,
    LinearMap.add_apply, LinearMap.neg_apply, LinearMap.zero_apply, hω.self_eq_zero, zero_add,
    add_zero]
  linarith

/-- The polar form of the form on quadrilaterals vanishes on the quadrilaterals `(u, 0, -u)`, if
`ω` is alternating and vanishes on `A` and on `C`. -/
theorem polar_maslovQuadForm_eq_zero_of_mem_diagonal (hω : ω.IsAlt)
    (hA : ∀ a ∈ A, ∀ a' ∈ A, ω a a' = 0) (hC : ∀ c ∈ C, ∀ c' ∈ C, ω c c' = 0)
    {x y : maslovQuadDomain A B C D} (hx : x ∈ maslovQuadDiagonal A B C D)
    (hy : y ∈ maslovQuadDiagonal A B C D) : polar (maslovQuadForm ω A B C D) x y = 0 := by
  rw [polar_maslovQuadForm_of_mem_diagonal hω hA hC hx, (mem_maslovQuadDiagonal.1 hy).1]
  simp

/-- The quadrilaterals glued from two triangles are those orthogonal to the quadrilaterals
`(u, 0, -u)`, if `ω` is alternating and the vectors orthogonal to `A ∩ C` are those of
`A + C`. -/
theorem range_maslovQuadGlue (hω : ω.IsAlt) (hA : ∀ a ∈ A, ∀ a' ∈ A, ω a a' = 0)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, ω c c' = 0) (hAC : ω.orthogonal (A ⊓ C) = A ⊔ C) :
    LinearMap.range (maslovQuadGlue A B C D) =
      LinearMap.BilinForm.orthogonal (maslovQuadForm ω A B C D).polarBilin
        (maslovQuadDiagonal A B C D) := by
  ext y
  rw [LinearMap.mem_range, mem_orthogonal_iff]
  constructor
  · rintro ⟨p, rfl⟩ x hx
    rw [polarBilin_apply_apply, polar_maslovQuadForm_of_mem_diagonal hω hA hC hx,
      maslovQuadGlue_apply]
    obtain ⟨⟨⟨a₁, b⟩, h₁⟩, q⟩ := p
    simp only [maslovDomain, Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_comap,
      LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply] at h₁
    have hx' := mem_maslovQuadDomain.1 x.2
    have hu : (x : V × V × V).1 ∈ C := by
      have h := hx'.2.2.1
      rw [(mem_maslovQuadDiagonal.1 hx).2] at h
      exact neg_mem_iff.1 h
    have e₁ : ω (a₁ + b) (x : V × V × V).1 = 0 := hC _ h₁.2 _ hu
    have e₂ : ω a₁ (x : V × V × V).1 = 0 := hA _ h₁.1.1 _ hx'.1
    rw [map_add, LinearMap.add_apply, e₂, zero_add] at e₁
    change 2 * ω b (x : V × V × V).1 = 0
    rw [e₁, mul_zero]
  · intro hy
    obtain ⟨⟨a, b, c⟩, hy'⟩ := y
    have hy'' := mem_maslovQuadDomain.1 hy'
    dsimp only at hy''
    have hb : b ∈ A ⊔ C := by
      rw [← hAC, mem_orthogonal_iff]
      intro u hu
      have hu' : (u, (0 : V), -u) ∈ maslovQuadDomain A B C D :=
        mem_maslovQuadDomain.2 ⟨hu.1, B.zero_mem, C.neg_mem hu.2, by simp⟩
      have h := hy ⟨(u, 0, -u), hu'⟩ (mem_maslovQuadDiagonal.2 ⟨rfl, rfl⟩)
      rw [polarBilin_apply_apply,
        polar_maslovQuadForm_of_mem_diagonal hω hA hC (mem_maslovQuadDiagonal.2 ⟨rfl, rfl⟩)] at h
      have h' : ω b u = 0 := by
        change 2 * ω b u = 0 at h
        linarith
      rw [← LinearMap.IsAlt.neg (B := ω) hω b u, h', neg_zero]
    obtain ⟨a₀, ha₀, c₀, hc₀, rfl⟩ := Submodule.mem_sup.1 hb
    have h₁ : (-a₀, a₀ + c₀) ∈ maslovDomain A B C := by
      simp only [maslovDomain, Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_comap,
        LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply]
      exact ⟨⟨A.neg_mem ha₀, hy''.2.1⟩, by simpa using hc₀⟩
    have h₂ : (a + a₀, c + c₀) ∈ maslovDomain A C D := by
      simp only [maslovDomain, Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_comap,
        LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply]
      refine ⟨⟨A.add_mem hy''.1 ha₀, C.add_mem hy''.2.2.1 hc₀⟩, ?_⟩
      have e : a + a₀ + (c + c₀) = a + (a₀ + c₀ + c) := by abel
      rw [e]
      exact hy''.2.2.2
    refine ⟨(⟨(-a₀, a₀ + c₀), h₁⟩, ⟨(a + a₀, c + c₀), h₂⟩), Subtype.ext ?_⟩
    rw [maslovQuadGlue_apply]
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · change -a₀ + (a + a₀) = a
      abel
    · change c + c₀ - (-a₀ + (a₀ + c₀)) = c
      abel

end Glue

section Rotate

variable (A B C D : Submodule ℝ V)

/-- Turning a quadrilateral by one side: the quadrilateral `(a, b, c)` with sides in `A`, `B`,
`C`, `D` goes to the quadrilateral `(b, c, -(a + b + c))` with sides in `B`, `C`, `D`, `A`. -/
def maslovQuadRotate : maslovQuadDomain A B C D →ₗ[ℝ] maslovQuadDomain B C D A :=
  LinearMap.codRestrict _
    ((((LinearMap.fst ℝ V V).comp (LinearMap.snd ℝ V (V × V))).prod
        (((LinearMap.snd ℝ V V).comp (LinearMap.snd ℝ V (V × V))).prod
          (-(LinearMap.fst ℝ V (V × V) +
            (LinearMap.fst ℝ V V + LinearMap.snd ℝ V V).comp
              (LinearMap.snd ℝ V (V × V)))))).comp
      (maslovQuadDomain A B C D).subtype)
    (by
      rintro ⟨⟨a, b, c⟩, h⟩
      rw [mem_maslovQuadDomain] at h ⊢
      refine ⟨h.2.1, h.2.2.1, D.neg_mem h.2.2.2, ?_⟩
      have e : b + (c + -(a + (b + c))) = -a := by abel
      change b + (c + -(a + (b + c))) ∈ A
      rw [e]
      exact A.neg_mem h.1)

/-- The turned quadrilateral, in coordinates. -/
theorem maslovQuadRotate_apply (x : maslovQuadDomain A B C D) :
    (maslovQuadRotate A B C D x : V × V × V) =
      ((x : V × V × V).2.1, (x : V × V × V).2.2,
        -((x : V × V × V).1 + ((x : V × V × V).2.1 + (x : V × V × V).2.2))) := rfl

/-- Every quadrilateral with sides in `B`, `C`, `D`, `A` is a turned quadrilateral with sides in
`A`, `B`, `C`, `D`. -/
theorem maslovQuadRotate_surjective : Function.Surjective (maslovQuadRotate A B C D) := by
  rintro ⟨⟨b, c, d⟩, h⟩
  have h' := mem_maslovQuadDomain.1 h
  dsimp only at h'
  have hx : (-(b + (c + d)), b, c) ∈ maslovQuadDomain A B C D := by
    rw [mem_maslovQuadDomain]
    refine ⟨A.neg_mem h'.2.2.2, h'.1, h'.2.1, ?_⟩
    have e : -(b + (c + d)) + (b + c) = -d := by abel
    change -(b + (c + d)) + (b + c) ∈ D
    rw [e]
    exact D.neg_mem h'.2.2.1
  refine ⟨⟨_, hx⟩, Subtype.ext ?_⟩
  rw [maslovQuadRotate_apply]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change -(-(b + (c + d)) + (b + c)) = d
  abel

variable {A B C D} {ω : LinearMap.BilinForm ℝ V}

/-- Turning a quadrilateral by one side does not change the value of the form, if `ω` is
alternating. -/
theorem maslovQuadForm_rotate (hω : ω.IsAlt) (x : maslovQuadDomain A B C D) :
    maslovQuadForm ω B C D A (maslovQuadRotate A B C D x) = maslovQuadForm ω A B C D x := by
  obtain ⟨⟨a, b, c⟩, h⟩ := x
  have e₁ : -ω b a = ω a b := LinearMap.IsAlt.neg (B := ω) hω b a
  have e₂ : -ω c a = ω a c := LinearMap.IsAlt.neg (B := ω) hω c a
  have e₃ : -ω c b = ω b c := LinearMap.IsAlt.neg (B := ω) hω c b
  rw [maslovQuadForm_apply, maslovQuadForm_apply, maslovQuadRotate_apply]
  simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, hω.self_eq_zero]
  linarith

/-- The forms on the quadrilaterals with sides in `A`, `B`, `C`, `D` and on those with sides in
`B`, `C`, `D`, `A` have the same signature, if `ω` is alternating. -/
theorem sig_maslovQuadForm_rotate [FiniteDimensional ℝ V] (hω : ω.IsAlt)
    (A B C D : Submodule ℝ V) :
    Goeritz.sig (maslovQuadForm ω B C D A) = Goeritz.sig (maslovQuadForm ω A B C D) := by
  rw [← Goeritz.sig_comp_of_surjective (maslovQuadForm ω B C D A) (maslovQuadRotate A B C D)
    (maslovQuadRotate_surjective A B C D)]
  congr 1
  ext x
  exact maslovQuadForm_rotate hω x

end Rotate

section Cocycle

variable [FiniteDimensional ℝ V] {ω : LinearMap.BilinForm ℝ V} {A B C D : Submodule ℝ V}

/-- **The signature of the form on quadrilaterals.**  For an alternating form `ω` on a space of
finite dimension and Lagrangian subspaces `A` and `C`, the signature of the form
`ω b a + ω c (a + b)` on the quadrilaterals with sides in `A`, `B`, `C`, `D` is
`μ(A, B, C) + μ(A, C, D)`. -/
theorem sig_maslovQuadForm (hω : ω.IsAlt) (hA : ω.IsLagrangianB A) (hC : ω.IsLagrangianB C)
    (B D : Submodule ℝ V) :
    Goeritz.sig (maslovQuadForm ω A B C D) = maslovIndexB ω A B C + maslovIndexB ω A C D := by
  have hAC : ω.orthogonal (A ⊓ C) = A ⊔ C := by
    have h := IsLagrangianB.orthogonal_inf_sup hω hA hC hA
    rwa [sup_idem, inf_idem, inf_comm, sup_comm] at h
  have h := Goeritz.sig_comp_of_range_eq_orthogonal (maslovQuadForm ω A B C D)
    (maslovQuadDiagonal A B C D)
    (fun x hx y hy => polar_maslovQuadForm_eq_zero_of_mem_diagonal hω hA.1 hC.1 hx hy)
    (maslovQuadGlue A B C D) (range_maslovQuadGlue hω hA.1 hC.1 hAC)
  have e : (maslovQuadForm ω A B C D).comp (maslovQuadGlue A B C D) =
      (maslovForm ω A B C).prod (maslovForm ω A C D) := by
    ext p
    rw [QuadraticMap.comp_apply, QuadraticMap.prod_apply, maslovQuadForm_glue hω hA.1 hC.1]
  rw [e, Goeritz.sig_prod] at h
  exact h.symm

/-- **Two ways to cut a quadrilateral.**  For an alternating form on a space of finite dimension
and Lagrangian subspaces `A`, `B`, `C`, `D`, the Maslov indices satisfy
`μ(A, B, C) + μ(A, C, D) = μ(B, C, D) + μ(B, D, A)`. -/
theorem maslovIndexB_add_eq_add (hω : ω.IsAlt) (hA : ω.IsLagrangianB A) (hB : ω.IsLagrangianB B)
    (hC : ω.IsLagrangianB C) (hD : ω.IsLagrangianB D) :
    maslovIndexB ω A B C + maslovIndexB ω A C D = maslovIndexB ω B C D + maslovIndexB ω B D A := by
  rw [← sig_maslovQuadForm hω hA hC B D, ← sig_maslovQuadForm hω hB hD C A,
    sig_maslovQuadForm_rotate hω A B C D]

/-- The Maslov index vanishes when the form vanishes on the third subspace and the last two
subspaces coincide. -/
theorem maslovIndexB_self_right_of_isotropic (ω : LinearMap.BilinForm ℝ V) (A : Submodule ℝ V)
    (hB : ∀ b ∈ B, ∀ b' ∈ B, ω b b' = 0) : maslovIndexB ω A B B = 0 := by
  have h : maslovForm ω A B B = 0 := by
    ext ⟨⟨a, b⟩, hab⟩
    have hab' := hab
    simp only [maslovDomain, Submodule.mem_inf, Submodule.mem_prod, Submodule.mem_comap,
      LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply] at hab'
    simpa [maslovForm] using hB b hab'.1.2 _ hab'.2
  change Goeritz.sig (maslovForm ω A B B) = 0
  rw [h, Goeritz.sig_zero]

/-- For an alternating form on a space of finite dimension and Lagrangian subspaces `A`, `B`,
`D`, the Maslov index is invariant under the cyclic permutation: `μ(B, D, A) = μ(A, B, D)`. -/
theorem maslovIndexB_rotate (hω : ω.IsAlt) (hA : ω.IsLagrangianB A) (hB : ω.IsLagrangianB B)
    (hD : ω.IsLagrangianB D) : maslovIndexB ω B D A = maslovIndexB ω A B D := by
  have h := maslovIndexB_add_eq_add hω hA hB hD hD
  rw [maslovIndexB_self_right_of_isotropic ω A hD.1,
    maslovIndexB_self_right_of_isotropic ω B hD.1] at h
  omega

/-- **The cocycle identity of the Maslov index.**  For an alternating form on a real vector space
of finite dimension and Lagrangian subspaces `A`, `B`, `C`, `D`,
`μ(A, B, C) - μ(A, B, D) + μ(A, C, D) - μ(B, C, D) = 0`. -/
theorem maslovIndexB_cocycle (hω : ω.IsAlt) (hA : ω.IsLagrangianB A) (hB : ω.IsLagrangianB B)
    (hC : ω.IsLagrangianB C) (hD : ω.IsLagrangianB D) :
    maslovIndexB ω A B C - maslovIndexB ω A B D + maslovIndexB ω A C D - maslovIndexB ω B C D =
      0 := by
  have h := maslovIndexB_add_eq_add hω hA hB hC hD
  rw [maslovIndexB_rotate hω hA hB hD] at h
  omega

end Cocycle

end LinearMap.BilinForm
