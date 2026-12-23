/-
Braided functors out of a pointed braided fusion category that agree on the simple objects.
-/
import Canon.Lemmas.DrinfeldCenter.PointedBoson
import Canon.Lemmas.FurtherTheory.OrthogonalGroup.FixedSimples
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.RadfordFourth.Extend

/-!
# Braided functors that agree on the simple objects

Let `C` be a pointed braided fusion category over an algebraically closed field with group of
simple objects `x : G → C`.

* `FurtherTheorems.PointedBraided.exists_monoidal_natIso`: two linear braided functors from `C` to a
  braided fusion category whose values at each `x g` are isomorphic are isomorphic by a monoidal
  natural isomorphism.

Isomorphisms `F (x g) ≅ F' (x g)` extend to a natural isomorphism of the additive functors `F` and
`F'`. The scalars by which it fails to respect the tensor products of the simple objects are a
symmetric 2-cocycle of `G`, hence a coboundary, and rescaling by the cochain makes it monoidal.
-/

namespace FurtherTheorems.PointedBraided

open CategoryTheory MonoidalCategory TensorCat CategoryTheory.Semisimple FurtherTheory
open Functor.LaxMonoidal (μ)

universe w v v' u u' t

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C] {D : Type u'} [Category.{v'} D] [Preadditive D]
  [Linear k D] [MonoidalCategory D] [IsFusion k D] {G : Type t}

omit [IsFusion k D] [MonoidalCategory D] in
/-- Isomorphisms of the values of two linear functors at the simple objects are the components of
a natural isomorphism. -/
theorem exists_natIso_of_simples [Group G] {x : G → C} (hx : IsGroupOfSimples x) (F F' : C ⥤ D)
    [F.Additive] [F.Linear k] [F'.Additive] [F'.Linear k] (i : ∀ g, F.obj (x g) ≅ F'.obj (x g)) :
    ∃ e : F ≅ F', ∀ g, e.hom.app (x g) = (i g).hom := by
  have := IsLocallyFinite.hasKernels k C
  refine exists_natIso_of_additive (nonempty_decomposition k hx) F F' i fun {g h} u => ?_
  have := hx.simple g
  have := hx.simple h
  by_cases hu : u = 0
  · subst hu
    simp
  · have := isIso_of_hom_simple hu
    obtain rfl := hx.eq_of_iso (asIso u)
    obtain ⟨c, rfl⟩ := exists_eq_smul_id k (x g) u
    simp

/-- Two linear braided functors from a pointed braided fusion category over an algebraically closed
field to a braided fusion category that have isomorphic values at each simple object are isomorphic
by a monoidal natural isomorphism. -/
theorem exists_monoidal_natIso [BraidedCategory C] [BraidedCategory D] [CommGroup G] {x : G → C}
    (hx : IsGroupOfSimples x) (F F' : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] [F'.Braided]
    [F'.Additive] [F'.Linear k] (hF : ∀ g, Nonempty (F.obj (x g) ≅ F'.obj (x g))) :
    ∃ e : F ≅ F', NatTrans.IsMonoidal e.hom := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  obtain ⟨e, -⟩ := exists_natIso_of_simples k hx F F' fun g => (hF g).some
  let e' (X : C) : F.obj X ≅ F'.obj X := e.app X
  have hn {X Y : C} (f : X ⟶ Y) : F.map f ≫ (e' Y).hom = (e' X).hom ≫ F'.map f :=
    e.hom.naturality f
  have hinv (X : C) (g : G) (i : X ≅ x g) : Simple (F'.obj X) :=
    have := ((hx.isPointed _ (hx.simple g)).map F').simple k
    Simple.of_iso (F'.mapIso i)
  -- the scalars by which the tensor structures of `F` and `F'` differ
  have hs (a b : G) : ∃ c : kˣ, ∀ X Y : C, Nonempty (X ≅ x a) → Nonempty (Y ≅ x b) →
      μ F X Y ≫ (e' (X ⊗ Y)).hom = (c : k) • ((e' X).hom ⊗ₘ (e' Y).hom) ≫ μ F' X Y := by
    have := hinv _ _ (hx.tensor_iso a b).some
    obtain ⟨c, hc⟩ : ∃ c : kˣ, μ F (x a) (x b) ≫ (e' (x a ⊗ x b)).hom =
        (c : k) • ((e' (x a)).hom ⊗ₘ (e' (x b)).hom) ≫ μ F' (x a) (x b) :=
      exists_hom_eq_smul k (Functor.Monoidal.μIso F (x a) (x b) ≪≫
        e' (x a ⊗ x b)) ((e' (x a) ⊗ᵢ e' (x b)) ≪≫ Functor.Monoidal.μIso F' (x a) (x b))
    refine ⟨c, fun X Y ⟨f⟩ ⟨g⟩ => ?_⟩
    rw [← cancel_mono (F'.map (f.hom ⊗ₘ g.hom)), Category.assoc, ← hn,
      ← Functor.LaxMonoidal.μ_natural_assoc, hc, Linear.comp_smul, Linear.smul_comp,
      Category.assoc, ← Functor.LaxMonoidal.μ_natural, tensorHom_comp_tensorHom_assoc,
      tensorHom_comp_tensorHom_assoc, hn, hn]
  choose s hs using hs
  have self (g : G) : Nonempty (x g ≅ x g) := ⟨Iso.refl _⟩
  -- the braidings make them symmetric
  have hsymm (a b : G) : s a b = s b a := by
    have := hinv _ _ (hx.tensor_iso b a).some
    refine units_eq_of_smul_eq k (X := F.obj (x a) ⊗ F.obj (x b)) (Y := F'.obj (x b ⊗ x a))
      ((e' (x a) ⊗ᵢ e' (x b)) ≪≫ β_ _ _ ≪≫ Functor.Monoidal.μIso F' (x b) (x a)) ?_
    have h := Functor.LaxBraided.braided (F := F) (x a) (x b) =≫ (e' (x b ⊗ x a)).hom
    rw [Category.assoc, hn, Category.assoc, hs b a _ _ (self b) (self a), ← Category.assoc,
      hs a b _ _ (self a) (self b), Linear.smul_comp, Linear.comp_smul, Category.assoc,
      Functor.LaxBraided.braided, ← BraidedCategory.braiding_naturality_assoc] at h
    exact h
  -- the associativity makes them a 2-cocycle
  have hcocycle (a b c : G) : s a b * s (a * b) c = s b c * s a (b * c) := by
    have := hinv _ _ (whiskerLeftIso (x a) (hx.tensor_iso b c).some ≪≫
      (hx.tensor_iso a (b * c)).some)
    refine units_eq_of_smul_eq k (X := (F.obj (x a) ⊗ F.obj (x b)) ⊗ F.obj (x c))
      (Y := F'.obj (x a ⊗ x b ⊗ x c))
      (((e' (x a) ⊗ᵢ e' (x b)) ⊗ᵢ e' (x c)) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso _ (Functor.Monoidal.μIso F' (x b) (x c)) ≪≫
          Functor.Monoidal.μIso F' (x a) (x b ⊗ x c)) ?_
    have h := Functor.LaxMonoidal.associativity F (x a) (x b) (x c) =≫ (e' _).hom
    simp only [Category.assoc] at h
    rw [hn, reassoc_of% (hs (a * b) c _ _ (hx.tensor_iso a b) (self c)),
      hs a (b * c) _ _ (self a) (hx.tensor_iso b c), Linear.smul_comp, Linear.comp_smul,
      Linear.comp_smul, Linear.comp_smul, Category.assoc, whiskerRight_comp_tensorHom_assoc,
      whiskerLeft_comp_tensorHom_assoc, hs a b _ _ (self a) (self b),
      hs b c _ _ (self b) (self c), Twist.smul_tensorHom, Twist.tensorHom_smul,
      Linear.smul_comp, Linear.smul_comp, Linear.comp_smul, smul_smul, smul_smul] at h
    rw [← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc,
      Functor.LaxMonoidal.associativity, ← associator_naturality_assoc] at h
    rw [mul_comm, mul_comm (s b c)]
    exact h
  obtain ⟨t, ht⟩ := exists_cochain_of_symmetric Units.exists_pow_eq_of_isAlgClosed hcocycle hsymm
  -- rescaling by the cochain removes them
  obtain ⟨j, hj⟩ := exists_natIso_of_simples k hx F F' fun g =>
    e' (x g) ≪≫ Twist.scalarIso (t g) (F'.obj (x g))
  let j' (X : C) : F.obj X ≅ F'.obj X := j.app X
  have hm {X Y : C} (f : X ⟶ Y) : F.map f ≫ (j' Y).hom = (j' X).hom ≫ F'.map f :=
    j.hom.naturality f
  have hj' (g : G) (X : C) (hX : Nonempty (X ≅ x g)) : (j' X).hom = (t g : k) • (e' X).hom := by
    obtain ⟨f⟩ := hX
    have h : (j' (x g)).hom = (t g : k) • (e' (x g)).hom :=
      (hj g).trans (by simp [Twist.scalarIso])
    rw [← cancel_mono (F'.map f.hom), ← hm, h, Linear.comp_smul, hn, Linear.smul_comp]
  have key (X Y : C) : μ F X Y ≫ (j' (X ⊗ Y)).hom = ((j' X).hom ⊗ₘ (j' Y).hom) ≫ μ F' X Y := by
    let P : C × C ⥤ D := F.prod F ⋙ tensor D
    let Q : C × C ⥤ D := tensor C ⋙ F'
    have hP : IsBiadditive P :=
      ⟨fun f f' g => by simp [P, MonoidalPreadditive.add_tensor],
        fun f g g' => by simp [P, MonoidalPreadditive.tensor_add]⟩
    let τL : P ⟶ Q := (Functor.Monoidal.μNatIso F).hom ≫ Functor.whiskerLeft (tensor C) j.hom
    let τR : P ⟶ Q := Functor.whiskerRight (NatTrans.prod j.hom j.hom) (tensor D) ≫
      (Functor.Monoidal.μNatIso F').hom
    have h : τL = τR := by
      refine natTrans_ext_of_decomposition (nonempty_decomposition k hx)
        (nonempty_decomposition k hx) hP fun a b => ?_
      change μ F (x a) (x b) ≫ (j' (x a ⊗ x b)).hom =
        ((j' (x a)).hom ⊗ₘ (j' (x b)).hom) ≫ μ F' (x a) (x b)
      rw [hj' _ _ (hx.tensor_iso a b), hj' a _ (self a), hj' b _ (self b), Linear.comp_smul,
        hs a b _ _ (self a) (self b), Twist.smul_tensorHom, Twist.tensorHom_smul,
        Linear.smul_comp, Linear.smul_comp, smul_smul, smul_smul, ← Units.val_mul,
        ← Units.val_mul, ht, mul_comm]
    exact congrArg (fun τ => τ.app (X, Y)) h
  exact ⟨j, ⟨unit_comp_app_eq_of_tensor j (key _ _), key⟩⟩

end FurtherTheorems.PointedBraided
