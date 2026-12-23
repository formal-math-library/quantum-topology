/-
The semilinear functors of the spider with one colour bound.
-/
import Canon.Lemmas.WebCategory.CKM.ModelGamma

/-!
# Semilinear functors from the spider of `SL_1`

The spider of `SL_1` has no colours: its only object is the empty word, whose endomorphisms are
the scalars.  So every endomorphism `σ` of the field gives a monoidal functor to representations
which acts by `σ` on the scalars.

* `FurtherTheory.CKMSemilinear.twist`: this functor; it is faithful, it is full when `σ` is
  surjective, and it is linear only when `σ` is the identity.
-/

open CategoryTheory MonoidalCategory PresentedBicategory QuantumGroup

namespace FurtherTheory.CKMSemilinear

open Skein Skein.CKM Skein.PlanarWebSignature

noncomputable section

variable {K : Type} [Field K] {q : Kˣ}

/-- There is no label below one. -/
theorem label_isEmpty : IsEmpty (Label 1) := ⟨fun k => by have := k.2; omega⟩

/-- Every object of the spider is the empty word. -/
theorem obj_eq (X Y : Spider 1 q) : X = Y := by
  obtain ⟨_ | ⟨c, s⟩⟩ := X
  · obtain ⟨_ | ⟨c, s⟩⟩ := Y
    · rfl
    · exact label_isEmpty.elim c.1
  · exact label_isEmpty.elim c.1

/-- There is no layer of a web without colours. -/
theorem layer_isEmpty : IsEmpty (signature 1).Layer := ⟨fun ⟨_, p, _⟩ => by
  cases p with
  | cup c => exact label_isEmpty.elim c.1
  | cap c => exact label_isEmpty.elim c.1
  | vertex v =>
    obtain ⟨x, -⟩ := v
    cases x with
    | merge k l h => exact label_isEmpty.elim k
    | split k l h => exact label_isEmpty.elim k
    | tagIn k => exact label_isEmpty.elim k
    | tagOut k => exact label_isEmpty.elim k⟩

/-- Every morphism is a scalar. -/
theorem exists_scalar (X Y : Spider 1 q) (f : X ⟶ Y) :
    ∃ c : K, f = c • eqToHom (obj_eq X Y) := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
  obtain ⟨c, rfl⟩ : ∃ c : K, m = c • 1 := by
    clear hm
    induction m using FreeAlgebra.induction with
    | grade0 r => exact ⟨r, (Algebra.algebraMap_eq_smul_one r)⟩
    | grade1 x => exact layer_isEmpty.elim x
    | mul a b ha hb =>
      obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      exact ⟨a' * b', by rw [smul_mul_smul_comm, mul_one]⟩
    | add a b ha hb =>
      obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      exact ⟨a' + b', (add_smul _ _ _).symm⟩
  refine ⟨c, ?_⟩
  rw [PlanarWebCategory.eqToHom_eq_homMk]
  exact Hom₂.mk_smul c _

variable [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The scalar of a morphism is unique. -/
theorem scalar_unique {X Y : Spider 1 q} {a b : K}
    (h : a • eqToHom (obj_eq X Y) = b • eqToHom (obj_eq X Y)) : a = b := by
  obtain rfl := obj_eq X (𝟙_ (Spider 1 q))
  obtain rfl := obj_eq Y (𝟙_ (Spider 1 q))
  have h' := congrArg (fun f => Functor.LaxMonoidal.ε (modelGamma (n := 1) q).functor ≫
    (modelGamma (n := 1) q).functor.map f ≫
      Functor.OplaxMonoidal.η (modelGamma (n := 1) q).functor) h
  simp only [eqToHom_refl, Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Functor.Monoidal.ε_η] at h'
  have h'' := LinearMap.congr_fun (congrArg Subtype.val h') (1 : K)
  simpa [Hopf.FDRep.id_val, Hopf.FDRep.smul_val] using h''

/-- The scalar of a morphism. -/
def scalar {X Y : Spider 1 q} (f : X ⟶ Y) : K :=
  (exists_scalar X Y f).choose

omit [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)] in
/-- A morphism is its scalar. -/
theorem scalar_spec {X Y : Spider 1 q} (f : X ⟶ Y) : f = scalar f • eqToHom (obj_eq X Y) :=
  (exists_scalar X Y f).choose_spec

/-- The scalar is determined by the morphism. -/
theorem scalar_eq {X Y : Spider 1 q} {f : X ⟶ Y} {c : K}
    (h : f = c • eqToHom (obj_eq X Y)) : scalar f = c :=
  scalar_unique ((scalar_spec f).symm.trans h)

/-- An identification of objects has scalar one. -/
theorem scalar_eqToHom {X Y : Spider 1 q} (h : X = Y) : scalar (eqToHom h) = 1 :=
  scalar_eq (one_smul K _).symm

/-- The scalar of the identity is one. -/
theorem scalar_id (X : Spider 1 q) : scalar (𝟙 X) = 1 :=
  scalar_eq (by rw [eqToHom_refl, one_smul])

/-- The scalar of a composite is the product. -/
theorem scalar_comp {X Y Z : Spider 1 q} (f : X ⟶ Y) (g : Y ⟶ Z) :
    scalar (f ≫ g) = scalar f * scalar g := by
  refine scalar_eq ?_
  conv_lhs => rw [scalar_spec f, scalar_spec g]
  rw [Linear.smul_comp, Linear.comp_smul, eqToHom_trans, smul_smul]

/-- Strands beside a morphism do not change its scalar. -/
theorem scalar_whiskerLeft (X : Spider 1 q) {Y Z : Spider 1 q} (f : Y ⟶ Z) :
    scalar (X ◁ f) = scalar f := by
  refine scalar_eq ?_
  conv_lhs => rw [scalar_spec f]
  rw [MonoidalLinear.whiskerLeft_smul, whiskerLeft_eqToHom]

/-- Strands beside a morphism do not change its scalar. -/
theorem scalar_whiskerRight {Y Z : Spider 1 q} (f : Y ⟶ Z) (X : Spider 1 q) :
    scalar (f ▷ X) = scalar f := by
  refine scalar_eq ?_
  conv_lhs => rw [scalar_spec f]
  rw [MonoidalLinear.smul_whiskerRight, eqToHom_whiskerRight]

/-- Representations of `U_q(sl_1)`. -/
abbrev Rep (q : Kˣ) [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)] :=
  Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan 1)))

variable (q) in
/-- The functor to the trivial representation that acts on scalars by `σ`. -/
def twist (σ : K →+* K) : Spider 1 q ⥤ Rep q where
  obj _ := 𝟙_ (Rep q)
  map f := σ (scalar f) • 𝟙 _
  map_id X := by rw [scalar_id, map_one, one_smul]
  map_comp f g := by
    rw [scalar_comp, map_mul, Linear.smul_comp, Category.id_comp, smul_smul]

/-- The value of the twist on a morphism. -/
theorem twist_map (σ : K →+* K) {X Y : Spider 1 q} (f : X ⟶ Y) :
    (twist q σ).map f = σ (scalar f) • 𝟙 (𝟙_ (Rep q)) := rfl

/-- The twist is monoidal. -/
instance (σ : K →+* K) : (twist q σ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ (𝟙_ (Rep q))
      μIso_hom_natural_left := fun f X => by
        simp only [twist_map, scalar_whiskerRight]
        refine Subtype.ext (TensorProduct.ext' fun a b => ?_)
        change (σ (scalar f) • (show K from a)) • (show K from b) =
          σ (scalar f) • ((show K from a) • (show K from b))
        exact smul_assoc _ _ _
      μIso_hom_natural_right := fun X f => by
        simp only [twist_map, scalar_whiskerLeft]
        refine Subtype.ext (TensorProduct.ext' fun a b => ?_)
        change (show K from a) • (σ (scalar f) • (show K from b)) =
          σ (scalar f) • ((show K from a) • (show K from b))
        exact smul_comm _ _ _
      associativity := fun X Y Z => by
        have h : scalar (α_ X Y Z).hom = 1 := scalar_eqToHom (obj_eq _ _)
        simp [h, twist, unitors_equal]
      left_unitality := fun X => by
        have h : scalar (λ_ X).hom = 1 := scalar_eqToHom (obj_eq _ _)
        simp [h, twist]
      right_unitality := fun X => by
        have h : scalar (ρ_ X).hom = 1 := scalar_eqToHom (obj_eq _ _)
        simp [h, twist, unitors_equal] }

/-- The values lie in `Rep(SL_1)`. -/
theorem twist_mem (σ : K →+* K) (X : Spider 1 q) : repSLn 1 q ((twist q σ).obj X) :=
  ⟨[], ⟨Iso.refl _⟩⟩

/-- Into `Rep(SL_1)` the twist by an automorphism is an equivalence. -/
theorem isEquivalence_twist (σ : K ≃+* K) :
    ((repSLn 1 q).lift (twist q σ.toRingHom) (twist_mem _)).IsEquivalence where
  faithful := ⟨fun {X Y} {f g} h => by
    have h' := LinearMap.congr_fun (congrArg (fun m => m.hom.1) h) (1 : K)
    change σ (scalar f) • (1 : K) = σ (scalar g) • (1 : K) at h'
    rw [smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h'
    rw [scalar_spec f, scalar_spec g, σ.injective h']⟩
  full := ⟨fun {X Y} r => ⟨σ.symm (r.hom.1 (1 : K)) • eqToHom (obj_eq X Y), by
    refine ObjectProperty.hom_ext _ (Subtype.ext (LinearMap.ext_ring ?_))
    change σ (scalar _) * (1 : K) = (show K from r.hom.1 (1 : K))
    rw [scalar_eq rfl, mul_one]
    exact σ.apply_symm_apply (show K from r.hom.1 (1 : K))⟩⟩
  essSurj := ⟨fun Y => by
    obtain ⟨s, ⟨e⟩⟩ := Y.property
    cases s with
    | nil => exact ⟨𝟙_ (Spider 1 q), ⟨(repSLn 1 q).isoMk e.symm⟩⟩
    | cons c s => exact label_isEmpty.elim c.1⟩

/-- The twist is linear only for the identity. -/
theorem not_linear_twist (σ : K →+* K) {c : K} (hc : σ c ≠ c) :
    ¬ (twist q σ).Linear K := fun h => hc (by
  have h' := LinearMap.congr_fun (congrArg Subtype.val
    (h.map_smul (f := 𝟙 (𝟙_ (Spider 1 q))) (r := c))) (1 : K)
  change σ (scalar _) • (1 : K) = c • (σ (scalar _) • (1 : K)) at h'
  rw [scalar_eq (c := c) (by rw [eqToHom_refl]), scalar_id, map_one, smul_eq_mul, smul_eq_mul,
    mul_one, smul_eq_mul, mul_one, mul_one] at h'
  exact h')

end

end FurtherTheory.CKMSemilinear
