/-
The number of simple objects of an invertible module category over a pointed category.
-/
import Canon.Lemmas.FurtherTheory.FluxSectors.Transitive
import Canon.Lemmas.TensorCat.Equivalence.Simples
import Canon.Lemmas.TensorCat.PointedBraided.MugerCentre
import Canon.Lemmas.TensorCat.StrongFrobenius.Core
import Canon.Lemmas.TensorCat.Picard.AlphaTwist
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# The rank of an invertible module category is the number of fixed simple objects

Over a pointed category with group of simple objects `G` the simple objects of an invertible module
category are a homogeneous space of `G`. If the module category belongs to a braided
autoequivalence `F`, its stabilizer is the orthogonal complement of the simple objects that `F`
fixes.

* `FurtherTheory.card_fixed_eq_card_quotient`: the count in the group.
* `TensorCat.InducedAut.rank_eq`: an invertible module category has as many simple objects as
  its autoequivalence fixes.
-/

noncomputable section

namespace FurtherTheory

open TensorCat CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction

universe w t t'

/-- If an isometry `u` of a non-degenerate pairing moves every element within its coset of `S`, and
its fixed elements are orthogonal to `S`, then it fixes as many elements as `S` has cosets. -/
theorem card_fixed_eq_card_quotient {G : Type*} [CommGroup G] [Finite G] {k : Type*} [Field k]
    [HasEnoughRootsOfUnity k (Monoid.exponent G)] {b : G →* G →* kˣ} (hb : Function.Injective b)
    {u : G → G} (hu : ∀ g h, b (u g) (u h) = b g h) {S : Subgroup G} (h₁ : ∀ g, u g / g ∈ S)
    (h₂ : ∀ f, u f = f → ∀ g ∈ S, b f g = 1) : Nat.card {g // u g = g} = Nat.card (G ⧸ S) := by
  have hsurj : Function.Surjective u := Finite.surjective_of_injective fun g g' e =>
    hb (MonoidHom.ext fun h => by rw [← hu g h, e, hu])
  have hbij : Function.Bijective b := (Nat.bijective_iff_injective_and_card b).2
    ⟨hb, (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G k).symm⟩
  rw [← CommGroup.card_domRestrictHom_ker k S]
  refine Nat.card_congr ((Equiv.ofBijective b hbij).subtypeEquiv fun f => ?_)
  rw [MonoidHom.mem_ker, MonoidHom.domRestrictHom_apply, MonoidHom.domRestrict_eq_one_iff]
  refine ⟨fun hf g hg => h₂ f hf g hg, fun hf => hb (MonoidHom.ext fun h => ?_)⟩
  obtain ⟨g, rfl⟩ := hsurj h
  have := hf _ (h₁ g)
  rw [Equiv.ofBijective_apply, map_div, div_eq_one] at this
  rw [hu, this]

section Invertible

variable {A M : Type*} [Category A] [MonoidalCategory A] [Category M] [MonoidalLeftAction A M]

/-- Acting by an invertible object is an equivalence. -/
theorem isEquivalence_curriedAction_obj {a a' : A} (i : a ⊗ a' ≅ 𝟙_ A) (j : a' ⊗ a ≅ 𝟙_ A) :
    ((MonoidalLeftAction.curriedAction A M).obj a).IsEquivalence := by
  let act {y z : A} (e : y ≅ z) (m : M) : y ⊙ₗ m ≅ z ⊙ₗ m :=
    ⟨e.hom ⊵ₗ m, e.inv ⊵ₗ m, by simp, by simp⟩
  let η (m : M) : m ≅ a' ⊙ₗ a ⊙ₗ m := (λₗ m).symm ≪≫ act j.symm m ≪≫ αₗ a' a m
  let ε (m : M) : a ⊙ₗ a' ⊙ₗ m ≅ m := (αₗ a a' m).symm ≪≫ act i m ≪≫ λₗ m
  have hη {m m' : M} (f : m ⟶ m') : f ≫ (η m').hom = (η m).hom ≫ a' ⊴ₗ a ⊴ₗ f := by
    change f ≫ (λₗ m').inv ≫ j.inv ⊵ₗ m' ≫ (αₗ a' a m').hom =
      ((λₗ m).inv ≫ j.inv ⊵ₗ m ≫ (αₗ a' a m).hom) ≫ a' ⊴ₗ a ⊴ₗ f
    rw [← MonoidalLeftAction.actionUnitIso_inv_naturality_assoc,
      MonoidalLeftAction.action_exchange_assoc, MonoidalLeftAction.tensor_actionHomRight]
    simp
  have hε {m m' : M} (f : m ⟶ m') : a ⊴ₗ a' ⊴ₗ f ≫ (ε m').hom = (ε m).hom ≫ f := by
    change a ⊴ₗ a' ⊴ₗ f ≫ (αₗ a a' m').inv ≫ i.hom ⊵ₗ m' ≫ (λₗ m').hom =
      ((αₗ a a' m).inv ≫ i.hom ⊵ₗ m ≫ (λₗ m).hom) ≫ f
    rw [Category.assoc, Category.assoc, MonoidalLeftAction.actionUnitIso_hom_naturality,
      ← MonoidalLeftAction.action_exchange_assoc, MonoidalLeftAction.tensor_actionHomRight]
    simp
  exact (CategoryTheory.Equivalence.mk ((MonoidalLeftAction.curriedAction A M).obj a)
    ((MonoidalLeftAction.curriedAction A M).obj a') (NatIso.ofComponents η fun f => hη f)
      (NatIso.ofComponents ε fun f => hε f)).isEquivalence_functor

/-- Isomorphic objects act by isomorphic objects. -/
def actionObjIso {a a' : A} {m m' : M} (i : a ≅ a') (j : m ≅ m') : a ⊙ₗ m ≅ a' ⊙ₗ m' :=
  ⟨i.hom ⊙ₗₘ j.hom, i.inv ⊙ₗₘ j.inv, by simp [← MonoidalLeftAction.actionHom_comp],
    by simp [← MonoidalLeftAction.actionHom_comp]⟩

end Invertible

section Orbit

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t'} [Group G]
  {x : G → C.carrier} {M : SemisimpleModuleCat k C}

/-- A simple object of a pointed category sends simple objects to simple ones. -/
theorem simple_actionObj (hx : IsGroupOfSimples x) (g : G) (m : M.carrier) [Simple m] :
    Simple (x g ⊙ₗ m) := by
  obtain ⟨i⟩ := hx.tensor_inv_iso hx.simple_unit g
  obtain ⟨j⟩ := hx.inv_tensor_iso hx.simple_unit g
  have := isEquivalence_curriedAction_obj (M := M.carrier) i j
  exact simple_obj ((MonoidalLeftAction.curriedAction C.carrier M.carrier).obj (x g)) m

/-- The simple objects that fix a simple object of a module category. -/
def objStabilizer (hx : IsGroupOfSimples x) (m : M.carrier) : Subgroup G where
  carrier := {g | Nonempty (x g ⊙ₗ m ≅ m)}
  one_mem' := by
    obtain ⟨i⟩ := hx.unit_iso hx.simple_unit
    exact ⟨actionObjIso i (Iso.refl m) ≪≫ λₗ m⟩
  mul_mem' := by
    rintro g h ⟨i⟩ ⟨j⟩
    obtain ⟨e⟩ := hx.tensor_iso g h
    exact ⟨actionObjIso e.symm (Iso.refl m) ≪≫ αₗ _ _ m ≪≫ actionObjIso (Iso.refl _) j ≪≫ i⟩
  inv_mem' := by
    rintro g ⟨i⟩
    obtain ⟨e⟩ := hx.inv_tensor_iso hx.simple_unit g
    exact ⟨actionObjIso (Iso.refl _) i.symm ≪≫ (αₗ _ _ m).symm ≪≫ actionObjIso e (Iso.refl m) ≪≫
      λₗ m⟩

/-- Two simple objects of `C` send `m` to the same class exactly when their quotient fixes it. -/
theorem nonempty_actionObj_iso_iff (hx : IsGroupOfSimples x) (m : M.carrier) (g h : G) :
    Nonempty (x g ⊙ₗ m ≅ x h ⊙ₗ m) ↔ g⁻¹ * h ∈ objStabilizer hx m := by
  obtain ⟨a⟩ := hx.tensor_iso g⁻¹ h
  obtain ⟨b⟩ := hx.inv_tensor_iso hx.simple_unit g
  obtain ⟨c⟩ := hx.tensor_inv_iso hx.simple_unit g
  let act {y z : C.carrier} (e : y ≅ z) : y ⊙ₗ m ≅ z ⊙ₗ m := actionObjIso e (Iso.refl m)
  constructor
  · rintro ⟨i⟩
    exact ⟨act a.symm ≪≫ αₗ _ _ m ≪≫ actionObjIso (Iso.refl _) i.symm ≪≫ (αₗ _ _ m).symm ≪≫
      act b ≪≫ λₗ m⟩
  · rintro ⟨i⟩
    exact ⟨actionObjIso (Iso.refl _) (i.symm ≪≫ act a.symm) ≪≫ (αₗ _ _ m).symm ≪≫
      act ((α_ _ _ _).symm ≪≫ whiskerRightIso c _ ≪≫ λ_ _)⟩

/-- If the simple objects of `C` act transitively on those of a module category, these are counted
by the cosets of a stabilizer. -/
theorem rank_eq_card_quotient (hx : IsGroupOfSimples x) (m : M.carrier) [Simple m]
    (h : ∀ m' : M.carrier, Simple m' → ∃ g, Nonempty (x g ⊙ₗ m ≅ m')) :
    rank M.carrier = Nat.card (G ⧸ objStabilizer hx m) := by
  have hs (g : G) : Simple (x g ⊙ₗ m) := simple_actionObj hx g m
  let f : G ⧸ objStabilizer hx m → TensorCat.SimpleClass M.carrier :=
    Quotient.lift (fun g => @TensorCat.SimpleClass.mk _ _ _ (x g ⊙ₗ m) (hs g)) fun g g' e =>
      (TensorCat.SimpleClass.mk_eq_mk_iff _ _).2 ((nonempty_actionObj_iso_iff hx m g g').2
        (QuotientGroup.leftRel_apply.1 e))
  refine (Nat.card_congr (Equiv.ofBijective f ⟨fun a a' => ?_, fun a => ?_⟩)).symm
  · induction a using QuotientGroup.induction_on with | H g => ?_
    induction a' using QuotientGroup.induction_on with | H g' => ?_
    exact fun e => QuotientGroup.eq.2 ((nonempty_actionObj_iso_iff hx m g g').1
      ((TensorCat.SimpleClass.mk_eq_mk_iff _ _).1 e))
  · obtain ⟨m', hm', rfl⟩ := a.exists_rep
    obtain ⟨g, e⟩ := h m' hm'
    exact ⟨QuotientGroup.mk g, (TensorCat.SimpleClass.mk_eq_mk_iff _ _).2 e⟩

end Orbit

section Twist

variable {k : Type w} [Field k] [IsAlgClosed k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] {G : Type t'} [Group G] {x : G → C.carrier}
  {M : SemisimpleModuleCat k C}

/-- If automorphisms of `x_f ⊙ m` commute with the action through the two braidings, then `x_f`
centralizes the simple objects that fix a simple object of the module category. -/
theorem centralize_of_mem_objStabilizer (hx : IsGroupOfSimples x) {m : M.carrier} [Simple m]
    {f g : G} (t : ∀ m : M.carrier, x f ⊙ₗ m ≅ x f ⊙ₗ m)
    (hn : ∀ {m m' : M.carrier} (φ : m ⟶ m'),
      x f ⊴ₗ φ ≫ (t m').hom = (t m).hom ≫ x f ⊴ₗ φ)
    (ha : ∀ (a : C.carrier) (m : M.carrier), (t (a ⊙ₗ m)).hom =
      (αₗ (x f) a m).inv ≫ (β_ (x f) a).hom ⊵ₗ m ≫ (αₗ a (x f) m).hom ≫ a ⊴ₗ (t m).hom ≫
        (αₗ a (x f) m).inv ≫ (β_ a (x f)).hom ⊵ₗ m ≫ (αₗ (x f) a m).hom)
    (hg : g ∈ objStabilizer hx m) : Centralize (x f) (x g) := by
  obtain ⟨φ⟩ := hg
  have : IsFiniteAbelian k M.carrier := M.isFiniteAbelian
  have := IsLocallyFinite.hasKernels k M.carrier
  have := fun X Y : M.carrier => IsLocallyFinite.finite_hom (k := k) X Y
  have hs := simple_actionObj hx f m
  have : ActionLinear k C.carrier M.carrier :=
    actionLinear_of_isRightExactBilinear M.leftAction_bilinear
  have hs' : Simple (x f ⊙ₗ x g ⊙ₗ m) :=
    Simple.of_iso (actionObjIso (Iso.refl (x f)) φ)
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (t m).hom
  obtain ⟨p, hp⟩ := hx.exists_units_smul_eq (k := k) f g (β_ (x f) (x g) ≪≫ β_ (x g) (x f))
  have h₁ : (t (x g ⊙ₗ m)).hom = c • 𝟙 (x f ⊙ₗ x g ⊙ₗ m) := by
    have := hn φ.hom
    rw [← hc, Linear.comp_smul, Category.comp_id] at this
    rw [← cancel_mono (x f ⊴ₗ φ.hom), ← this, Linear.smul_comp, Category.id_comp]
  have h₂ : (t (x g ⊙ₗ m)).hom = (c * p) • 𝟙 (x f ⊙ₗ x g ⊙ₗ m) := by
    have e : (β_ (x f) (x g)).hom ⊵ₗ m ≫ (β_ (x g) (x f)).hom ⊵ₗ m =
        (p : k) • 𝟙 ((x f ⊗ x g) ⊙ₗ m) := by
      rw [← MonoidalLeftAction.comp_actionHomLeft]
      refine (congrArg (· ⊵ₗ m) hp).trans ?_
      rw [ActionLinear.smul_actionHomLeft, MonoidalLeftAction.id_actionHomLeft]
    rw [ha, ← hc, ActionLinear.actionHomRight_smul, MonoidalLeftAction.actionHomRight_id]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.hom_inv_id_assoc]
    rw [reassoc_of% e]
    simp [smul_smul]
  have hc₀ : c ≠ 0 := fun h => id_nonzero (x f ⊙ₗ m) (by
    rw [← (t m).hom_inv_id, ← hc, h, zero_smul, zero_comp])
  have hp₁ : (p : k) = 1 := mul_left_cancel₀ hc₀ ((smul_left_injective k
    (id_nonzero (x f ⊙ₗ x g ⊙ₗ m)) (h₂.symm.trans h₁)).trans (mul_one c).symm)
  rw [centralize_iff]
  exact hp.trans (by rw [hp₁, one_smul])

omit [IsAlgClosed k] [IsFusion k C.carrier] in
/-- A braided autoequivalence permutes the simple objects of a pointed category by an automorphism
of their group that preserves the braidings of simple objects with themselves. -/
theorem exists_mulEquiv_of_aut (hx : IsGroupOfSimples x) {q : G → kˣ}
    (hq : ∀ (g : G) (X : C.carrier), Nonempty (X ≅ x g) →
      (β_ X X).hom = (q g : k) • 𝟙 (X ⊗ X)) (F : BraidedAutGroupoid k C.carrier) :
    ∃ u : G ≃* G, (∀ g, Nonempty (F.of.obj.toFunctor.obj (x g) ≅ x (u g))) ∧
      ∀ g, q (u g) = q g := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, hβ⟩ := F.of.property
  let Φ : C.carrier ⥤ C.carrier := F.of.obj.toFunctor
  let : Φ.Monoidal := Functor.Monoidal.ofLaxMonoidal _
  have hy := hx.map_of_isEquivalence Φ
  obtain ⟨u, hu⟩ := hy.exists_mulEquiv hx
  refine ⟨u, hu, fun g => Units.ext (hy.smul_id_tensor_injective g g ?_)⟩
  rw [← hq (u g) _ (hu g), ← cancel_mono (Functor.LaxMonoidal.μ Φ (x g) (x g)), ← hβ,
    hq g _ ⟨Iso.refl _⟩, Functor.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul,
    Linear.smul_comp, Category.comp_id, Category.id_comp]

end Twist

section Transitive

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  [IsFusion k C.carrier] {M : SemisimpleModuleCat k C}

/-- An invertible module category has a simple object. -/
theorem exists_simple (hM : M.IsInvertible) : ∃ m : M.carrier, Simple m := by
  obtain ⟨N, ⟨c⟩⟩ := hM
  have : IsFiniteAbelian k M.carrier := M.isFiniteAbelian
  obtain ⟨⟨m, hm⟩, -⟩ := SemisimpleModuleCat.exists_not_isZero_of_product_self c
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k (C := M.carrier) m
  cases n with
  | zero =>
    refine absurd (IsZero.of_iso ((IsZero.iff_id_eq_zero b.pt).2 ?_) e) hm
    rw [← IsBilimit.total hb, Finset.univ_eq_empty, Finset.sum_empty]
  | succ n => exact ⟨S 0, hS 0⟩

/-- The simple objects of a pointed braided fusion category act transitively on those of an
invertible module category. -/
theorem exists_actionObj_iso {G : Type t'} [Group G] {x : G → C.carrier} (hx : IsGroupOfSimples x)
    (hM : M.IsInvertible) (m m' : M.carrier) [Simple m] [Simple m'] :
    ∃ g, Nonempty (x g ⊙ₗ m ≅ m') := by
  obtain ⟨N, ⟨c⟩⟩ := hM
  have : IsFiniteAbelian k M.carrier := M.isFiniteAbelian
  have := IsLocallyFinite.hasKernels k M.carrier
  have : ActionLinear k C.carrier M.carrier :=
    actionLinear_of_isRightExactBilinear M.leftAction_bilinear
  obtain ⟨b, f, hf⟩ : ∃ (b : C.carrier) (f : m' ⟶ b ⊙ₗ m), f ≠ 0 :=
    exists_actionHom_ne_zero c (Simple.not_isZero m') (Simple.not_isZero m)
  obtain ⟨y, hy, f', hf'⟩ := exists_simple_hom_ne_zero k f hf
  obtain ⟨g, ⟨i⟩⟩ := hx.exists_iso y hy
  have := simple_actionObj hx g m
  have : Simple (y ⊙ₗ m) := Simple.of_iso (actionObjIso i (Iso.refl m))
  have := isIso_of_hom_simple hf'
  exact ⟨g, ⟨actionObjIso i.symm (Iso.refl m) ≪≫ (asIso f').symm⟩⟩

end Transitive

/-- **The rank of an invertible module category** over a pointed category is the number of simple
objects that its braided autoequivalence fixes. -/
theorem _root_.TensorCat.InducedAut.rank_eq {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : FinTensorCat.{w, w, w + 1} k} [inst : BraidedCategory C.carrier] [IsFusion k C.carrier]
    {M : SemisimpleModuleCat k C} {F : BraidedAutGroupoid k C.carrier} (s : InducedAut M F)
    {G : Type t} [Group G] {x : G → C.carrier} (hx : IsGroupOfSimples x) :
    rank M.carrier = Nat.card {g // Nonempty (F.of.obj.toFunctor.obj (x g) ≅ x g)} := by
  obtain ⟨q, hq'⟩ := hx.exists_units_braiding_self (k := k)
  have hq := fun g => hq' g _ ⟨Iso.refl _⟩
  obtain ⟨u, hu, hqu⟩ := exists_mulEquiv_of_aut hx hq' F
  have := hx.finite
  have hM := s.isInvertible
  obtain ⟨m, hm⟩ := @exists_simple k _ C (reverseBraiding C.carrier) _ _ hM
  rw [rank_eq_card_quotient hx m fun m' hm' =>
    @exists_actionObj_iso k _ C (reverseBraiding C.carrier) _ _ _ _ _ hx hM m m' hm hm']
  let _ : CommGroup G := { ‹Group G› with mul_comm := hx.mul_comm }
  let b : G →* G →* kˣ := MonoidHom.mk'
    (fun g => MonoidHom.mk' (fun h => q (g * h) / (q g * q h)) (hx.polar_mul_right hq g))
    fun g g' => MonoidHom.ext (hx.polar_mul_left hq g g')
  have hb : Function.Injective b := (injective_iff_map_eq_one b).2 fun g hg =>
    (hx.hasTrivialMugerCenter_iff_radical hq).1 s.isNondegenerate.2 g fun h =>
      div_eq_one.1 (DFunLike.congr_fun hg h)
  refine Eq.trans (card_fixed_eq_card_quotient (S := objStabilizer hx m) hb (u := u) (fun g h => ?_)
    (fun g => ?_) fun f hf g hg => ?_).symm (Nat.card_congr (Equiv.subtypeEquivRight fun g => ?_))
  · change q (u g * u h) / (q (u g) * q (u h)) = q (g * h) / (q g * q h)
    rw [← map_mul, hqu, hqu, hqu]
  · obtain ⟨κ⟩ := hu g
    rw [div_eq_inv_mul]
    exact (nonempty_actionObj_iso_iff hx m g (u g)).1
      ⟨s.twist (x g) m ≪≫ actionObjIso κ (Iso.refl m)⟩
  · obtain ⟨κ'⟩ := hu f
    let κ : F.of.obj.toFunctor.obj (x f) ≅ x f := κ' ≪≫ eqToIso (congrArg x hf)
    refine div_eq_one.2 ((hx.centralize_iff_polar_eq_one hq f g).1
      (centralize_of_mem_objStabilizer hx
        (fun m => s.twist (x f) m ≪≫ actionObjIso κ (Iso.refl m)) (fun φ => ?_) (fun a m => ?_)
        hg))
    · have h := s.twist_naturality (𝟙 (x f)) φ
      rw [CategoryTheory.Functor.map_id, MonoidalLeftAction.id_actionHom,
        MonoidalLeftAction.id_actionHom] at h
      change x f ⊴ₗ φ ≫ (s.twist (x f) _).hom ≫ (κ.hom ⊙ₗₘ 𝟙 _) =
        ((s.twist (x f) _).hom ≫ (κ.hom ⊙ₗₘ 𝟙 _)) ≫ x f ⊴ₗ φ
      rw [reassoc_of% h]
      simp [MonoidalLeftAction.action_exchange]
    · change (s.twist (x f) (a ⊙ₗ m)).hom ≫ (κ.hom ⊙ₗₘ 𝟙 _) = _ ≫ _ ≫ _ ≫
        a ⊴ₗ ((s.twist (x f) m).hom ≫ (κ.hom ⊙ₗₘ 𝟙 _)) ≫ _
      rw [s.twist_action]
      have h := BraidedCategory.braiding_naturality_right a κ.hom
      simp only [MonoidalLeftAction.actionHom_id, MonoidalLeftAction.actionHomRight_comp,
        MonoidalLeftAction.actionHomLeft_action, Category.assoc, Iso.hom_inv_id_assoc]
      rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, ← h]
      simp only [MonoidalLeftAction.comp_actionHomLeft,
        MonoidalLeftAction.whiskerLeft_actionHomLeft, Category.assoc, Iso.inv_hom_id_assoc]
  · exact ⟨fun h => ⟨(hu g).some ≪≫ eqToIso (congrArg x h)⟩,
      fun ⟨e⟩ => hx.eq_of_iso ((hu g).some.symm ≪≫ e)⟩

end FurtherTheory

end
