/-
A twist by a cocycle that becomes a coboundary on a finer grading.
-/
import Canon.Lemmas.TensorCat.CoboundaryTwist
import Canon.Lemmas.TensorCat.GradedExtension.CocycleTwist

/-!
# Twists that a finer grading undoes

Let `δ` be a grading by `G` and `γ` a finer grading by `Γ` along a map `φ : Γ → G`.

* `FurtherTheory.scale₂_associativity_of_finer`: if `ω ∘ φ` is the coboundary of `ψ`, then
  multiplying the tensor product by `ψ` undoes the twist of `δ` by `ω`.
* `FurtherTheory.GradedExtension.isEquivalent_twist`: the twist of an extension by `ω` is then
  equivalent to it if `ψ` is one over the neutral element of `G`.
-/

noncomputable section

namespace FurtherTheory

open CategoryTheory MonoidalCategory TensorCat

universe w t s v u

section Finer

variable {k : Type w} [CommRing k] {G : Type t} [Group G] [DecidableEq G] {Γ : Type s} [Group Γ]
  [DecidableEq Γ] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] (δ : Grading G D) (γ : Grading Γ D) {φ : Γ → G}
  (hγ : ∀ (a : Γ) (x : D), γ.component a x → δ.component (φ a) x)

/-- Scalars that are one on the degrees of two objects do not change their tensor product. -/
theorem scale₂_eq_id {ψ : Γ → Γ → k} {x y : D}
    (hψ : ∀ a b, γ.proj a x ≠ 0 → γ.proj b y ≠ 0 → ψ a b = 1) :
    Twist.scale₂ γ.proj γ.degrees ψ x y = 𝟙 (x ⊗ y) := by
  rw [← Twist.sum_proj₂ γ.proj γ.degrees γ.sum_degrees_proj x y, Twist.scale₂]
  exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by
    rw [hψ a b (γ.mem_degrees.1 ha) (γ.mem_degrees.1 hb), one_smul]

omit [MonoidalPreadditive D] in
/-- The unit has degree one. -/
theorem eq_one_of_proj_unit_ne_zero {a : Γ} (h : γ.proj a (𝟙_ D) ≠ 0) : a = 1 := by
  by_contra ha
  exact h (by rw [γ.proj_of_mem γ.unit_mem, if_neg ha])

include hγ

omit [MonoidalPreadditive D] in
/-- The part of degree `a` of the finer grading lies in that of degree `φ a`. -/
theorem proj_comp_proj_of_finer (a : Γ) (x : D) :
    γ.proj a x ≫ δ.proj (φ a) x = γ.proj a x := by
  obtain ⟨n, g, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition x
  rw [Grading.proj_eq_decompositionProj γ hY hb e a, Grading.decompositionProj,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Category.assoc, Category.assoc,
    δ.comp_proj_of_mem (hγ _ _ (hY i)) (b.ι i ≫ e.inv), if_pos (by rw [(Finset.mem_filter.1 hi).2])]

omit [MonoidalPreadditive D] in
/-- The degrees of an object in the finer grading lie over its degree. -/
theorem map_eq_of_proj_ne_zero {g : G} {x : D} (hx : δ.component g x) {a : Γ}
    (h : γ.proj a x ≠ 0) : φ a = g := by
  by_contra ha
  exact h (by rw [← proj_comp_proj_of_finer δ γ hγ a x, δ.proj_of_mem hx, if_neg ha,
    Limits.comp_zero])

variable [MonoidalLinear k D]

/-- Multiplying the tensor product by `ψ` undoes the twist by `ω`. -/
theorem scale₂_associativity_of_finer {ω : G → G → G → kˣ} {ψ : Γ → Γ → kˣ}
    (hψ : ∀ a b c : Γ, ψ b c * ψ a (b * c) = ω (φ a) (φ b) (φ c) * ψ a b * ψ (a * b) c)
    (x y z : D) :
    Twist.scale₂ γ.proj γ.degrees (fun a b => (ψ a b : k)) x y ▷ z ≫
        Twist.scale₂ γ.proj γ.degrees (fun a b => (ψ a b : k)) (x ⊗ y) z ≫
          (δ.twistAssociator ω x y z).hom =
      (α_ x y z).hom ≫ x ◁ Twist.scale₂ γ.proj γ.degrees (fun a b => (ψ a b : k)) y z ≫
        Twist.scale₂ γ.proj γ.degrees (fun a b => (ψ a b : k)) x (y ⊗ z) := by
  have h₀ : (δ.twistAssociator ω x y z).hom =
      (Twist.associator γ.proj γ.degrees γ.proj_comp_proj γ.sum_degrees_proj
        (fun a b c => ω (φ a) (φ b) (φ c)) x y z).hom := by
    refine Twist.hom_ext₃ γ.proj γ.degrees γ.sum_degrees_proj fun a b c => ?_
    refine (Twist.tensorHom_comp_associator δ.proj δ.degrees δ.proj_comp_proj δ.sum_degrees_proj ω
      (proj_comp_proj_of_finer δ γ hγ a x) (proj_comp_proj_of_finer δ γ hγ b y)
      (proj_comp_proj_of_finer δ γ hγ c z)).trans ?_
    exact (Twist.tensorHom_comp_associator γ.proj γ.degrees γ.proj_comp_proj γ.sum_degrees_proj
      (fun a b c => ω (φ a) (φ b) (φ c)) (Twist.proj_comp_proj_self _ γ.proj_comp_proj a x)
      (Twist.proj_comp_proj_self _ γ.proj_comp_proj b y)
      (Twist.proj_comp_proj_self _ γ.proj_comp_proj c z)).symm
  have h₁ : (α_ x y z).hom = (Twist.associator γ.proj γ.degrees γ.proj_comp_proj
      γ.sum_degrees_proj (fun _ _ _ => (1 : kˣ)) x y z).hom := by
    refine ((congrArg (· ≫ (α_ x y z).hom) ?_).trans (Category.id_comp _)).symm
    exact Twist.endo_one γ.proj γ.degrees γ.sum_degrees_proj x y z
  rw [h₀, h₁]
  exact Twist.scale₂_associativity γ.proj γ.degrees γ.proj_comp_proj γ.sum_degrees_proj
    γ.tensorHom_proj_comp_proj _ _ _ (fun a b c => by
      rw [Units.val_one, one_mul, ← Units.val_mul, hψ, Units.val_mul, Units.val_mul,
        mul_comm (ω (φ a) (φ b) (φ c) : k), mul_assoc, mul_comm (ω (φ a) (φ b) (φ c) : k)]) x y z

end Finer

namespace GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  [DecidableEq G] (E : GradedExtension C G) {Γ : Type s} [Group Γ] [DecidableEq Γ]
  (γ : Grading Γ E.total.carrier) (φ : Γ →* G)
  (hγ : ∀ (a : Γ) (x : E.total.carrier), γ.component a x → E.grading.component (φ a) x)
  {ω : G → G → G → kˣ} (hω : IsUnitalCocycle ω) (ψ : Γ → Γ → kˣ)
  (hψ : ∀ a b c : Γ, ψ b c * ψ a (b * c) = ω (φ a) (φ b) (φ c) * ψ a b * ψ (a * b) c)
  (hψ' : ∀ a b : Γ, φ a = 1 → φ b = 1 → ψ a b = 1)

omit [DecidableEq G] [DecidableEq Γ] in
include hω hψ hψ' in
/-- The function is one as soon as an argument is one. -/
theorem refinement_one (a : Γ) : ψ 1 a = 1 ∧ ψ a 1 = 1 := by
  have h₁ := hψ 1 1 a
  have h₂ := hψ a 1 1
  simp only [map_one, one_mul, mul_one, hω.map_one_left, hω.map_one_right,
    hψ' 1 1 (map_one φ) (map_one φ)] at h₁ h₂
  exact ⟨by simpa using h₁, by simpa using h₂.symm⟩

/-- The identity functor, from the twisted extension to the extension. -/
def untwist : (E.twist hω).total.carrier ⥤ E.total.carrier :=
  𝟭 E.total.carrier

/-- Its monoidal structure: on the parts of degrees `a` and `b` of the finer grading the tensor
product is multiplied by `ψ a b`. -/
@[instance_reducible]
def untwistMonoidal : (untwist E hω).Monoidal :=
  Functor.CoreMonoidal.toMonoidal (F := untwist E hω)
    { εIso := Iso.refl (𝟙_ E.total.carrier)
      μIso := fun x y => Twist.scale₂Iso γ.proj γ.degrees γ.proj_comp_proj γ.sum_degrees_proj ψ
        (show E.total.carrier from x) y
      μIso_hom_natural_left := fun f x =>
        Twist.whiskerRight_comp_scale₂ γ.proj γ.degrees γ.proj_naturality γ.proj_comp_proj
          γ.sum_degrees_proj (fun a b => (ψ a b : k)) f x
      μIso_hom_natural_right := fun x f =>
        Twist.whiskerLeft_comp_scale₂ γ.proj γ.degrees γ.proj_naturality γ.proj_comp_proj
          γ.sum_degrees_proj (fun a b => (ψ a b : k)) x f
      associativity := scale₂_associativity_of_finer E.grading γ hγ hψ
      left_unitality := fun (x : E.total.carrier) => by
        have h : Twist.scale₂ γ.proj γ.degrees (fun a b => (ψ a b : k)) (𝟙_ _) x = 𝟙 _ :=
          scale₂_eq_id γ fun a b ha _ => by
            rw [eq_one_of_proj_unit_ne_zero γ ha, (refinement_one φ hω ψ hψ hψ' b).1, Units.val_one]
        have e : (λ_ x).hom = 𝟙 (𝟙_ E.total.carrier) ▷ x ≫
            Twist.scale₂ γ.proj γ.degrees (fun a b => (ψ a b : k)) (𝟙_ _) x ≫ (λ_ x).hom := by
          rw [h, id_whiskerRight, Category.id_comp, Category.id_comp]
        exact e.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (E.twist_leftUnitor_hom hω x).symm))
      right_unitality := fun (x : E.total.carrier) => by
        have h : Twist.scale₂ γ.proj γ.degrees (fun a b => (ψ a b : k)) x (𝟙_ _) = 𝟙 _ :=
          scale₂_eq_id γ fun a b _ hb => by
            rw [eq_one_of_proj_unit_ne_zero γ hb, (refinement_one φ hω ψ hψ hψ' a).2, Units.val_one]
        have e : (ρ_ x).hom = x ◁ 𝟙 (𝟙_ E.total.carrier) ≫
            Twist.scale₂ γ.proj γ.degrees (fun a b => (ψ a b : k)) x (𝟙_ _) ≫ (ρ_ x).hom := by
          rw [h, whiskerLeft_id, Category.id_comp, Category.id_comp]
        exact e.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (E.twist_rightUnitor_hom hω x).symm)) }

include γ hγ hψ hψ' in
/-- **A twist that does not change the extension**: when the cocycle becomes a coboundary on a
finer grading, of a function that is one over the neutral element. -/
theorem isEquivalent_twist : (E.twist hω).IsEquivalent E := by
  let _ := untwistMonoidal E γ φ hγ hω ψ hψ hψ'
  have : (untwist E hω).Additive := inferInstanceAs (𝟭 E.total.carrier).Additive
  have : (untwist E hω).Linear k := inferInstanceAs ((𝟭 E.total.carrier).Linear k)
  have : (untwist E hω).IsEquivalence := inferInstanceAs (𝟭 E.total.carrier).IsEquivalence
  let α : (E.twist hω).incl ⋙ untwist E hω ≅ E.incl := E.incl.rightUnitor
  refine ⟨untwist E hω, inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance,
    fun _ _ h => h, α, ⟨?_, fun c c' => ?_⟩⟩
  · change (𝟙 (𝟙_ E.total.carrier) ≫ Functor.LaxMonoidal.ε E.incl) ≫ 𝟙 _ =
      Functor.LaxMonoidal.ε E.incl
    rw [Category.id_comp, Category.comp_id]
  · have h : Twist.scale₂ γ.proj γ.degrees (fun a b => (ψ a b : k)) (E.incl.obj c)
        (E.incl.obj c') = 𝟙 _ := scale₂_eq_id γ fun a b ha hb => by
      rw [hψ' a b (map_eq_of_proj_ne_zero E.grading γ hγ (E.ι.obj c).property ha)
        (map_eq_of_proj_ne_zero E.grading γ hγ (E.ι.obj c').property hb), Units.val_one]
    change (Twist.scale₂ γ.proj γ.degrees (fun a b => (ψ a b : k)) (E.incl.obj c)
        (E.incl.obj c') ≫ Functor.LaxMonoidal.μ E.incl c c') ≫ 𝟙 _ =
      (𝟙 (E.incl.obj c) ⊗ₘ 𝟙 (E.incl.obj c')) ≫ Functor.LaxMonoidal.μ E.incl c c'
    rw [h, Category.id_comp, Category.comp_id, id_tensorHom_id, Category.id_comp]

end GradedExtension

end FurtherTheory
