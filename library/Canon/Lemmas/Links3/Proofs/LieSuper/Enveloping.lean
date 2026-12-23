import Canon.Algebra.Vertex.Super.Enveloping
import Canon.LieSuper.EnvelopingSuperalgebra
import Canon.Lemmas.LieSuper.Enveloping
import Canon.Lemmas.Links3.Proofs.LieSuper.Basic
import Canon.Other.Proofs.FiniteType.LieWeightSystem.Enveloping

/-!
# The universal enveloping superalgebra of a Lie superalgebra

The enveloping superalgebra `Canon.FiniteType.LieSuperalgebra.EnvelopingAlgebra` is the one of
`LieSuper.UniversalEnveloping`, of `LieSuper.EnvelopingSuperalgebra` and of
`LieSuperalgebra.UniversalEnvelopingAlgebra`, with the same map from the Lie superalgebra and the
same even and odd part.

## Main results

* `envelopingEquiv`: the isomorphism of algebras onto `LieSuper.UniversalEnveloping`.
* `exists_algEquiv_envelopingSuperalgebra`: the isomorphism onto the superalgebra
  `LieSuper.EnvelopingSuperalgebra`, which carries the even and the odd part to each other.
* `existsUnique_algEquiv_ι`: exactly one isomorphism of algebras onto
  `LieSuperalgebra.UniversalEnvelopingAlgebra` carries the canonical map to the canonical map.
* `exists_part_bracket_eq`: every Lie superalgebra is one to which the preceding result applies.
-/

namespace Published3.Links.LieSuper

open Canon.FiniteType Canon.FiniteType.LieSuperalgebra

section General

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L] (g : LieSuperalgebra K L)

/-- The supercommutator of the images of two homogeneous elements is the image of their bracket. -/
theorem toEnvelopingAlgebra_mul {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i) (hy : y ∈ g.part j) :
    g.toEnvelopingAlgebra x * g.toEnvelopingAlgebra y =
      (-1 : K) ^ (i.val * j.val) • (g.toEnvelopingAlgebra y * g.toEnvelopingAlgebra x) +
        g.toEnvelopingAlgebra (g.bracket x y) := by
  have h := RingQuot.mkAlgHom_rel K (s := g.EnvelopingRel) ⟨i, j, x, hx, y, hy, rfl, rfl⟩
  simp only [map_sub, map_mul, map_smul] at h
  exact sub_eq_iff_eq_add'.1 h

/-- Two algebra maps on the enveloping superalgebra that agree on the Lie superalgebra are
equal. -/
theorem envelopingAlgebra_hom_ext {A : Type*} [Semiring A] [Algebra K A]
    {F G : g.EnvelopingAlgebra →ₐ[K] A}
    (h : ∀ x, F (g.toEnvelopingAlgebra x) = G (g.toEnvelopingAlgebra x)) : F = G :=
  RingQuot.ringQuot_ext' K _ _ (TensorAlgebra.hom_ext (LinearMap.ext h))

/-- A linear map into an algebra which carries the bracket of homogeneous elements to their
supercommutator extends to the enveloping superalgebra. -/
theorem exists_algHom_toEnvelopingAlgebra {A : Type*} [Ring A] [Algebra K A] (f : L →ₗ[K] A)
    (hf : ∀ (i j : ZMod 2) (x y : L), x ∈ g.part i → y ∈ g.part j →
      f x * f y = (-1 : K) ^ (i.val * j.val) • (f y * f x) + f (g.bracket x y)) :
    ∃ F : g.EnvelopingAlgebra →ₐ[K] A, ∀ x, F (g.toEnvelopingAlgebra x) = f x := by
  refine ⟨RingQuot.liftAlgHom K ⟨TensorAlgebra.lift K f, ?_⟩, fun x => ?_⟩
  · rintro _ _ ⟨i, j, x, hx, y, hy, rfl, rfl⟩
    simp only [map_mul, map_sub, map_smul, TensorAlgebra.lift_ι_apply]
    rw [hf i j x y hx hy]
    exact add_sub_cancel_left _ _
  · exact (RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _).trans (TensorAlgebra.lift_ι_apply f x)

/-- There is an isomorphism of the two enveloping superalgebras that carries the canonical map to
the canonical map. -/
theorem exists_envelopingEquiv :
    ∃ e : g.EnvelopingAlgebra ≃ₐ[K] LieSuper.UniversalEnveloping (official g),
      ∀ x, e (g.toEnvelopingAlgebra x) = LieSuper.UniversalEnveloping.ι (official g) x := by
  obtain ⟨F, hF⟩ := exists_algHom_toEnvelopingAlgebra g
    (LieSuper.UniversalEnveloping.ι (official g)) fun i j x y hx hy =>
      LieSuper.UniversalEnveloping.ι_mul_ι (g := official g) hx hy
  let G : LieSuper.UniversalEnveloping (official g) →ₐ[K] g.EnvelopingAlgebra :=
    LieSuper.UniversalEnveloping.lift g.toEnvelopingAlgebra fun i j x y hx hy =>
      toEnvelopingAlgebra_mul g hx hy
  have hG : ∀ x, G (LieSuper.UniversalEnveloping.ι (official g) x) = g.toEnvelopingAlgebra x :=
    LieSuper.UniversalEnveloping.lift_ι _ _
  exact ⟨AlgEquiv.ofAlgHom F G
    (LieSuper.UniversalEnveloping.hom_ext (LinearMap.ext fun x => by simp [hF, hG]))
    (envelopingAlgebra_hom_ext g fun x => by simp [hF, hG]), hF⟩

/-- The enveloping superalgebra of a Lie superalgebra is `LieSuper.UniversalEnveloping`. -/
noncomputable def envelopingEquiv :
    g.EnvelopingAlgebra ≃ₐ[K] LieSuper.UniversalEnveloping (official g) :=
  (exists_envelopingEquiv g).choose

@[simp]
theorem envelopingEquiv_toEnvelopingAlgebra (x : L) :
    envelopingEquiv g (g.toEnvelopingAlgebra x) = LieSuper.UniversalEnveloping.ι (official g) x :=
  (exists_envelopingEquiv g).choose_spec x

/-- The isomorphism carries the even part onto the even part and the odd part onto the odd part. -/
theorem map_envelopingPart (i : ZMod 2) :
    (g.envelopingPart i).map (envelopingEquiv g).toLinearMap =
      LieSuper.UniversalEnveloping.part (official g) i := by
  rw [envelopingPart, LieSuper.UniversalEnveloping.part, Submodule.map_span]
  congr 1
  ext u
  constructor
  · rintro ⟨_, ⟨w, hw, hi, rfl⟩, rfl⟩
    refine ⟨w, hw, hi, ?_⟩
    simp [map_list_prod, Function.comp_def]
  · rintro ⟨w, hw, hi, rfl⟩
    refine ⟨_, ⟨w, hw, hi, rfl⟩, ?_⟩
    simp [map_list_prod, Function.comp_def]

/-- Exactly one isomorphism of algebras between the two enveloping algebras of a Lie superalgebra
carries the canonical map to `LieSuperalgebra.UniversalEnvelopingAlgebra.ι`. The two Lie
superalgebras are given by two structures with the same parts and the same bracket. -/
theorem existsUnique_algEquiv_ι {𝓛 : ZMod 2 → Submodule K L} [DirectSum.Decomposition 𝓛]
    (h : _root_.LieSuperalgebra 𝓛) (hp : g.part = 𝓛) (hb : g.bracket = h.bracket) :
    ∃! e : g.EnvelopingAlgebra ≃ₐ[K] h.UniversalEnvelopingAlgebra,
      ∀ x, e (g.toEnvelopingAlgebra x) = LieSuperalgebra.UniversalEnvelopingAlgebra.ι h x := by
  subst hp
  obtain ⟨F, hF⟩ := exists_algHom_toEnvelopingAlgebra g
    (LieSuperalgebra.UniversalEnvelopingAlgebra.ι h) fun i j x y hx hy => by
      have hrel := RingQuot.mkAlgHom_rel K
        (_root_.LieSuperalgebra.EnvelopingRel.lie_compat (g := h) i j x y hx hy)
      simp only [map_mul, map_add, map_smul] at hrel
      rw [hb]
      exact hrel
  obtain ⟨G, hG⟩ : ∃ G : h.UniversalEnvelopingAlgebra →ₐ[K] g.EnvelopingAlgebra,
      ∀ x, G (LieSuperalgebra.UniversalEnvelopingAlgebra.ι h x) = g.toEnvelopingAlgebra x := by
    refine ⟨RingQuot.liftAlgHom K ⟨TensorAlgebra.lift K g.toEnvelopingAlgebra, ?_⟩, fun x =>
      (RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _).trans (TensorAlgebra.lift_ι_apply _ x)⟩
    rintro _ _ ⟨i, j, x, y, hx, hy⟩
    simp only [map_mul, map_add, map_smul, TensorAlgebra.lift_ι_apply]
    rw [toEnvelopingAlgebra_mul g hx hy, hb]
  have ext_h {A : Type _} [Ring A] [Algebra K A] {F G : h.UniversalEnvelopingAlgebra →ₐ[K] A}
      (hFG : ∀ x, F (LieSuperalgebra.UniversalEnvelopingAlgebra.ι h x) =
        G (LieSuperalgebra.UniversalEnvelopingAlgebra.ι h x)) : F = G :=
    RingQuot.ringQuot_ext' K _ _ (TensorAlgebra.hom_ext (LinearMap.ext hFG))
  refine ⟨AlgEquiv.ofAlgHom F G (ext_h fun x => by simp [hF, hG])
    (envelopingAlgebra_hom_ext g fun x => by simp [hF, hG]), hF, fun e he => ?_⟩
  have h2 : (e : g.EnvelopingAlgebra →ₐ[K] h.UniversalEnvelopingAlgebra) = F :=
    envelopingAlgebra_hom_ext g fun x => (he x).trans (hF x).symm
  exact AlgEquiv.ext fun v => DFunLike.congr_fun h2 v

/-- Every Lie superalgebra has the parts and the bracket of a `LieSuperalgebra`, so that
`existsUnique_algEquiv_ι` applies to it. -/
theorem exists_part_bracket_eq :
    ∃ (_ : DirectSum.Decomposition g.part) (h : _root_.LieSuperalgebra g.part),
      g.bracket = h.bracket := by
  have h01 : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  have hint : DirectSum.IsInternal g.part := by
    refine (DirectSum.isInternal_submodule_iff_isCompl g.part (i := 0) (j := 1) (by decide) ?_).2
      g.isCompl
    ext i
    rcases h01 i with rfl | rfl <;> simp
  let G := official g
  refine ⟨hint.chooseDecomposition, @_root_.LieSuperalgebra.mk K _ L _ _ g.part
    hint.chooseDecomposition g.bracket G.bracket_mem G.bracket_skew
      fun i j l x y z hx hy hz => ?_, rfl⟩
  have hJ := G.jacobi i j l x y z hx hy hz
  have h1 := G.bracket_skew (i + j) l (G.bracket x y) z (G.bracket_mem i j x y hx hy) hz
  have h2 := G.bracket_skew (j + l) i (G.bracket y z) x (G.bracket_mem j l y z hy hz) hx
  have h3 := G.bracket_skew (l + i) j (G.bracket z x) y (G.bracket_mem l i z x hz hx) hy
  change _ • G.bracket (G.bracket x y) z + _ • G.bracket (G.bracket y z) x +
    _ • G.bracket (G.bracket z x) y = 0
  rw [h1, h2, h3]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases h01 i with rfl | rfl <;> rcases h01 j with rfl | rfl <;> rcases h01 l with rfl | rfl <;>
    simp [ZMod.val_one, h11] at hJ ⊢ <;>
    first
    | linear_combination (norm := module) hJ
    | linear_combination (norm := module) -hJ

end General

/-- The enveloping superalgebra with its grading `envelopingGrading` is the superalgebra
`LieSuper.EnvelopingSuperalgebra`: an isomorphism of algebras carries the canonical map to the
canonical map, the even part onto the even part and the odd part onto the odd part. Scalars and
Lie superalgebra are types of the lowest universe, as there. -/
theorem exists_algEquiv_envelopingSuperalgebra {K L : Type} [Field K] [AddCommGroup L] [Module K L]
    (g : LieSuperalgebra K L) :
    ∃ e : g.EnvelopingAlgebra ≃ₐ[K] (LieSuper.EnvelopingSuperalgebra (official g)).carrier,
      (∀ x, e (g.toEnvelopingAlgebra x) =
        LieSuper.EnvelopingSuperalgebra.ι (official g) x) ∧
      ∀ i, (g.envelopingGrading.part i).map e.toLinearMap =
        (LieSuper.EnvelopingSuperalgebra (official g)).grading i :=
  ⟨envelopingEquiv g, envelopingEquiv_toEnvelopingAlgebra g, map_envelopingPart g⟩

end Published3.Links.LieSuper
