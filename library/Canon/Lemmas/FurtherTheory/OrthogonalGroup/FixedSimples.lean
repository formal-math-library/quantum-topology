/-
Braided functors that fix the simple objects of a pointed braided fusion category.
-/
import Canon.Lemmas.FurtherTheory.OrthogonalGroup.SymmetricCocycle
import Canon.Lemmas.Semisimple.AdditiveExtension
import Canon.Lemmas.Semisimple.BiadditiveExtension
import Canon.Lemmas.TensorCat.CoboundaryTwist
import Canon.Lemmas.TensorCat.PointedBraided.Transport
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.TensorCat.SimpleGroup

/-!
# Braided functors that fix the simple objects

* `FurtherTheory.exists_monoidal_natIso_id`: a linear braided endofunctor of a pointed braided
  fusion category over an algebraically closed field that fixes each simple object up to
  isomorphism is isomorphic to the identity by a monoidal natural isomorphism.
-/

namespace FurtherTheory

open CategoryTheory MonoidalCategory TensorCat CategoryTheory.Semisimple
open Functor.LaxMonoidal (μ ε)

universe w v u t

/-- A natural isomorphism from a monoidal functor to the identity that respects the tensor square
of the unit respects the unit. -/
theorem ε_comp_app_eq_id {C : Type u} [Category.{v} C] [MonoidalCategory C] {F : C ⥤ C}
    [F.Monoidal] (e : F ≅ 𝟭 C)
    (he : μ F (𝟙_ C) (𝟙_ C) ≫ e.hom.app (𝟙_ C ⊗ 𝟙_ C) =
      (e.hom.app (𝟙_ C) ⊗ₘ e.hom.app (𝟙_ C))) :
    ε F ≫ e.hom.app (𝟙_ C) = 𝟙 (𝟙_ C) := by
  let e₁ : F.obj (𝟙_ C) ≅ 𝟙_ C := e.app (𝟙_ C)
  let u : 𝟙_ C ⟶ 𝟙_ C := ε F ≫ e₁.hom
  have h : u ▷ F.obj (𝟙_ C) ≫ (λ_ (F.obj (𝟙_ C)) ≪≫ e₁).hom =
      𝟙 _ ≫ (λ_ (F.obj (𝟙_ C)) ≪≫ e₁).hom := by
    have hn : F.map (λ_ (𝟙_ C)).hom ≫ e₁.hom = e.hom.app (𝟙_ C ⊗ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom :=
      e.hom.naturality (λ_ (𝟙_ C)).hom
    rw [Category.id_comp, Iso.trans_hom]
    conv_rhs => rw [Functor.LaxMonoidal.left_unitality F (𝟙_ C)]
    rw [Category.assoc, Category.assoc, hn, reassoc_of% he, MonoidalCategory.tensorHom_def,
      comp_whiskerRight, Category.assoc, Category.assoc]
    congr 2
    exact (leftUnitor_naturality _).symm
  have h' : u ▷ F.obj (𝟙_ C) = 𝟙 _ := (cancel_mono _).1 h
  have h'' : 𝟙_ C ◁ e₁.hom ≫ u ▷ 𝟙_ C = 𝟙_ C ◁ e₁.hom := by
    rw [whisker_exchange, h', Category.id_comp]
  have h₃ : u ▷ 𝟙_ C = 𝟙 _ := (cancel_epi (𝟙_ C ◁ e₁.hom)).1 (h''.trans (Category.comp_id _).symm)
  rw [whiskerRight_id, ← Category.assoc, Iso.comp_inv_eq, Category.id_comp] at h₃
  exact (cancel_epi (ρ_ (𝟙_ C)).hom).1 (h₃.trans (Category.comp_id _).symm)

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C] {G : Type t}

include k in
/-- Every object is a finite direct sum of members of a group of simple objects. -/
theorem nonempty_decomposition [Group G] {x : G → C} (hx : IsGroupOfSimples x) (Z : C) :
    Nonempty (Decomposition x Z) := by
  obtain ⟨D⟩ := nonempty_decomposition_out k Z
  choose σ hσ using fun a : SimpleClass C => hx.exists_iso a.out inferInstance
  exact ⟨D.mapIso σ fun a => (hσ a).some⟩

variable [IsAlgClosed k]

/-- Every endomorphism of a simple object is a scalar. -/
theorem exists_eq_smul_id (X : C) [Simple X] (f : X ⟶ X) : ∃ c : k, f = c • 𝟙 X :=
  exists_eq_smul_id_of_surjective_algebraMap (IsLocallyFinite.bijective_algebraMap_end k X).2 f

/-- Isomorphisms of the values of a linear functor at the simple objects with these objects are
the components of a natural isomorphism with the identity. -/
theorem exists_natIso_id [Group G] {x : G → C} (hx : IsGroupOfSimples x) (F : C ⥤ C) [F.Additive]
    [F.Linear k] (i : ∀ g, F.obj (x g) ≅ x g) :
    ∃ e : F ≅ 𝟭 C, ∀ g, e.hom.app (x g) = (i g).hom := by
  have := IsLocallyFinite.hasKernels k C
  refine exists_natIso_of_additive (nonempty_decomposition k hx) F (𝟭 C) i fun {g h} u => ?_
  have := hx.simple g
  have := hx.simple h
  by_cases hu : u = 0
  · subst hu
    simp
  · have := isIso_of_hom_simple hu
    obtain rfl := hx.eq_of_iso (asIso u)
    obtain ⟨c, rfl⟩ := exists_eq_smul_id k (x g) u
    simp

/-- Two isomorphisms with a simple target differ by a scalar. -/
theorem exists_hom_eq_smul {X Y : C} [Simple Y] (f g : X ≅ Y) :
    ∃ c : kˣ, f.hom = (c : k) • g.hom := by
  obtain ⟨c, hc⟩ := exists_eq_smul_id k Y (g.inv ≫ f.hom)
  have hf : f.hom = c • g.hom := by
    rw [← Category.comp_id g.hom, ← Linear.comp_smul, ← hc, Iso.hom_inv_id_assoc]
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h := f.inv_hom_id
    rw [hf, zero_smul, Limits.comp_zero] at h
    exact id_nonzero _ h.symm
  exact ⟨Units.mk0 c hc0, hf⟩

omit [IsAlgClosed k] [MonoidalCategory C] [IsFusion k C] in
/-- The scalar by which an isomorphism with a simple target is multiplied is unique. -/
theorem units_eq_of_smul_eq {X Y : C} [Simple Y] (f : X ≅ Y) {c d : kˣ}
    (h : (c : k) • f.hom = (d : k) • f.hom) : c = d := by
  refine Units.ext (smul_id_injective k (id_nonzero Y) ?_)
  simpa using congrArg (fun u => f.inv ≫ u) h

/-- A linear braided endofunctor of a pointed braided fusion category over an algebraically closed
field that fixes each simple object up to isomorphism is isomorphic to the identity by a monoidal
natural isomorphism. -/
theorem exists_monoidal_natIso_id [BraidedCategory C] [CommGroup G] {x : G → C}
    (hx : IsGroupOfSimples x) (F : C ⥤ C) [F.Braided] [F.Additive] [F.Linear k]
    (hF : ∀ g, Nonempty (F.obj (x g) ≅ x g)) : ∃ e : F ≅ 𝟭 C, NatTrans.IsMonoidal e.hom := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨e, -⟩ := exists_natIso_id k hx F fun g => (hF g).some
  let e' (X : C) : F.obj X ≅ X := e.app X
  have hn {X Y : C} (f : X ⟶ Y) : F.map f ≫ (e' Y).hom = (e' X).hom ≫ f := e.hom.naturality f
  have hsimple (a b : G) : Simple (x a ⊗ x b) := hx.simple_tensor (hx.simple a) (hx.simple b)
  -- the scalars by which the tensor structure of `F` differs from that of the identity
  have hs (a b : G) : ∃ c : kˣ, ∀ X Y : C, Nonempty (X ≅ x a) → Nonempty (Y ≅ x b) →
      μ F X Y ≫ (e' (X ⊗ Y)).hom = (c : k) • ((e' X).hom ⊗ₘ (e' Y).hom) := by
    have := hsimple a b
    obtain ⟨c, hc⟩ : ∃ c : kˣ, μ F (x a) (x b) ≫ (e' (x a ⊗ x b)).hom =
        (c : k) • ((e' (x a)).hom ⊗ₘ (e' (x b)).hom) :=
      exists_hom_eq_smul k (Functor.Monoidal.μIso F (x a) (x b) ≪≫
        e' (x a ⊗ x b)) (e' (x a) ⊗ᵢ e' (x b))
    refine ⟨c, fun X Y ⟨f⟩ ⟨g⟩ => ?_⟩
    rw [← cancel_mono (f.hom ⊗ₘ g.hom), Category.assoc, ← hn,
      ← Functor.LaxMonoidal.μ_natural_assoc, hc, Linear.comp_smul, Linear.smul_comp,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hn, hn]
  choose s hs using hs
  have self (g : G) : Nonempty (x g ≅ x g) := ⟨Iso.refl _⟩
  -- the braiding of `F` makes them symmetric
  have hsymm (a b : G) : s a b = s b a := by
    have := hsimple b a
    refine units_eq_of_smul_eq k (X := F.obj (x a) ⊗ F.obj (x b)) (Y := x b ⊗ x a)
      ((e' (x a) ⊗ᵢ e' (x b)) ≪≫ β_ (x a) (x b)) ?_
    have h := Functor.LaxBraided.braided (F := F) (x a) (x b) =≫ (e' (x b ⊗ x a)).hom
    rw [Category.assoc, hn, Category.assoc, hs b a _ _ (self b) (self a), ← Category.assoc,
      hs a b _ _ (self a) (self b), Linear.smul_comp, Linear.comp_smul,
      ← BraidedCategory.braiding_naturality] at h
    exact h
  -- the associativity makes them a 2-cocycle
  have hcocycle (a b c : G) : s a b * s (a * b) c = s b c * s a (b * c) := by
    have : Simple (x a ⊗ x b ⊗ x c) := hx.simple_tensor (hx.simple a) (hsimple b c)
    refine units_eq_of_smul_eq k (X := (F.obj (x a) ⊗ F.obj (x b)) ⊗ F.obj (x c))
      (Y := x a ⊗ x b ⊗ x c)
      (((e' (x a) ⊗ᵢ e' (x b)) ⊗ᵢ e' (x c)) ≪≫ α_ (x a) (x b) (x c)) ?_
    have h := Functor.LaxMonoidal.associativity F (x a) (x b) (x c) =≫ (e' _).hom
    simp only [Category.assoc] at h
    rw [hn, reassoc_of% (hs (a * b) c _ _ (hx.tensor_iso a b) (self c)),
      hs a (b * c) _ _ (self a) (hx.tensor_iso b c), Linear.smul_comp, Linear.comp_smul,
      Linear.comp_smul, Linear.comp_smul, whiskerRight_comp_tensorHom_assoc,
      whiskerLeft_comp_tensorHom, hs a b _ _ (self a) (self b), hs b c _ _ (self b) (self c),
      Twist.smul_tensorHom, Twist.tensorHom_smul, Linear.smul_comp, Linear.comp_smul,
      ← associator_naturality, smul_smul, smul_smul] at h
    rw [mul_comm, mul_comm (s b c)]
    exact h
  obtain ⟨t, ht⟩ := exists_cochain_of_symmetric Units.exists_pow_eq_of_isAlgClosed hcocycle hsymm
  -- rescaling by the cochain removes them
  obtain ⟨j, hj⟩ := exists_natIso_id k hx F fun g => e' (x g) ≪≫ Twist.scalarIso (t g) (x g)
  let j' (X : C) : F.obj X ≅ X := j.app X
  have hm {X Y : C} (f : X ⟶ Y) : F.map f ≫ (j' Y).hom = (j' X).hom ≫ f := j.hom.naturality f
  have hj' (g : G) (X : C) (hX : Nonempty (X ≅ x g)) : (j' X).hom = (t g : k) • (e' X).hom := by
    obtain ⟨f⟩ := hX
    have h : (j' (x g)).hom = (t g : k) • (e' (x g)).hom :=
      (hj g).trans (by simp [Twist.scalarIso])
    rw [← cancel_mono f.hom, ← hm, h, Linear.comp_smul, hn, Linear.smul_comp]
  have key (X Y : C) : μ F X Y ≫ (j' (X ⊗ Y)).hom = (j' X).hom ⊗ₘ (j' Y).hom := by
    let P : C × C ⥤ C := F.prod F ⋙ tensor C
    let Q : C × C ⥤ C := tensor C
    have hP : IsBiadditive P :=
      ⟨fun f f' g => by simp [P, MonoidalPreadditive.add_tensor],
        fun f g g' => by simp [P, MonoidalPreadditive.tensor_add]⟩
    let τL : P ⟶ Q := (Functor.Monoidal.μNatIso F).hom ≫ Functor.whiskerLeft (tensor C) j.hom
    let τR : P ⟶ Q := Functor.whiskerRight (NatTrans.prod j.hom j.hom) (tensor C)
    have h : τL = τR := by
      refine natTrans_ext_of_decomposition (nonempty_decomposition k hx)
        (nonempty_decomposition k hx) hP fun a b => ?_
      change μ F (x a) (x b) ≫ (j' (x a ⊗ x b)).hom = (j' (x a)).hom ⊗ₘ (j' (x b)).hom
      rw [hj' _ _ (hx.tensor_iso a b), hj' a _ (self a), hj' b _ (self b), Linear.comp_smul,
        hs a b _ _ (self a) (self b), Twist.smul_tensorHom, Twist.tensorHom_smul, smul_smul,
        smul_smul, ← Units.val_mul, ← Units.val_mul, ht, mul_comm]
    exact congrArg (fun τ => τ.app (X, Y)) h
  exact ⟨j, ⟨ε_comp_app_eq_id j (key _ _), fun X Y => (key X Y).trans (Category.comp_id _).symm⟩⟩

end FurtherTheory
