/-
The representations of a product of two monoids as the Deligne–Kelly product of the
representations of the factors.
-/
import Canon.Lemmas.FurtherNotions.KellyProduct.Absolute
import Canon.Lemmas.PrTensor.TwistedRep

/-!
# Representations of a product of monoids

* `FurtherNotions.RepProduct.isDeligneKellyProduct_of_nerve`: a criterion for a functor of two
  variables to be a Deligne–Kelly product, by its values at generators.
* `FurtherNotions.RepProduct.RegularGenerator.isEquivalence_nerve`: the representations of a monoid
  are the presheaves on a category whose morphisms are the elements of the monoid.
* `FurtherNotions.RepProduct.externalTensor k G H`: the external tensor product of a representation of
  `G` and a representation of `H`, as a monoidal functor.
* `FurtherNotions.RepProduct.isDeligneKellyProduct_externalTensor`: it presents the representations of
  `G × H` as the Deligne–Kelly product of the representations of `G` and of `H`.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite PrTensor MonoidalCategory TensorProduct

namespace FurtherNotions.RepProduct

open FurtherNotions.KellyProduct BraidedDualizability.TensDual

section Criterion

variable {k : Type u} [Field k] {Y Y' : Type u} [SmallCategory Y] [SmallCategory Y']
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [IsLocallyPresentable.{u} M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [IsLocallyPresentable.{u} N]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P] [IsLocallyPresentable.{u} P]

/-- The values of a functor of two variables at the values of a functor in each variable. -/
abbrev pairs (V : Y ⥤ M) (V' : Y' ⥤ N) (T : M ⥤ N ⥤ P) : Y × Y' ⥤ P :=
  Functor.uncurry.obj (V ⋙ T ⋙ (Functor.whiskeringLeft Y' N P).obj V')

/-- A cocontinuous bilinear functor `T : M × N → P` is a Deligne–Kelly product when, for generators
`V` of `M` and `V'` of `N`, the objects of `P` are the presheaves on the pairs: the nerve of
`(y, y') ↦ T (V y, V' y')` is an equivalence. -/
theorem isDeligneKellyProduct_of_nerve (V : Y ⥤ M) [(nerve k V).Full] [(nerve k V).Faithful]
    (V' : Y' ⥤ N) [(nerve k V').Full] [(nerve k V').Faithful] {T : M ⥤ N ⥤ P}
    (hT : IsCocontinuousBilinear k T) [(nerve k (pairs V V' T)).IsEquivalence] :
    IsDeligneKellyProduct k T where
  isLocallyPresentable := inferInstance
  isCocontinuousBilinear := hT
  isEquivalence L _ _ _ _ := by
    obtain ⟨_, _⟩ := full_faithful_restrictPairs (L := L) (isCocontDense (k := k) V)
      (isCocontDense (k := k) V')
    exact isEquivalence_of_comp (ρ := restrictPairs V V' L)
      (H := restrictAlong k (pairs V V' T) L)
      (NatIso.ofComponents (fun G => NatIso.ofComponents (fun y => Iso.refl _) fun f =>
        (Category.comp_id _).trans ((G.obj.map_comp _ _).symm.trans (Category.id_comp _).symm))
        fun γ => NatTrans.ext (funext fun y =>
          (Category.comp_id _).trans (Category.id_comp _).symm))
      fun F => essImage_restrictAlong _ fun l =>
        Functor.EssSurj.mem_essImage (F := nerve k (pairs V V' T)) _

end Criterion

section Regular

variable {k : Type u} [Field k] {K : Type} [Monoid K]

/-- A product acts as the composite. -/
theorem ρ_mul_apply (X : Action (ModuleCat.{u} k) K) (g h : K) (v : X.V) :
    (X.ρ (g * h)).hom v = (X.ρ g).hom ((X.ρ h).hom v) := by
  rw [map_mul]
  rfl

/-- The neutral element acts as the identity. -/
theorem ρ_one_apply (X : Action (ModuleCat.{u} k) K) (v : X.V) : (X.ρ 1).hom v = v := by
  rw [map_one]
  rfl

/-- An equivariant map commutes with the action. -/
theorem hom_ρ_apply {X X' : Action (ModuleCat.{u} k) K} (f : X ⟶ X') (g : K) (v : X.V) :
    f.hom.hom ((X.ρ g).hom v) = (X'.ρ g).hom (f.hom.hom v) :=
  congrArg (fun t => t v) (congrArg ModuleCat.Hom.hom (f.comm g))

/-- A basis of a representation, indexed by the monoid, on which the monoid acts by left
multiplication. -/
def IsRegularBasis {x : Action (ModuleCat.{u} k) K} (b : Module.Basis K k x.V) : Prop :=
  ∀ g h, (x.ρ g).hom (b h) = b (g * h)

/-- The equivariant maps out of a regular representation are given by the vectors. -/
noncomputable def evalEquiv {x : Action (ModuleCat.{u} k) K} {b : Module.Basis K k x.V}
    (hb : IsRegularBasis b) (X : Action (ModuleCat.{u} k) K) : (x ⟶ X) ≃ₗ[k] X.V where
  toFun f := f.hom.hom (b 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v :=
    { hom := ModuleCat.ofHom (b.constr k fun g => (X.ρ g).hom v)
      comm := fun g => ModuleCat.hom_ext (b.ext fun h => by
        change b.constr k (fun g => (X.ρ g).hom v) ((x.ρ g).hom (b h)) =
          (X.ρ g).hom (b.constr k (fun g => (X.ρ g).hom v) (b h))
        rw [hb, b.constr_basis, b.constr_basis, ρ_mul_apply]) }
  left_inv f := by
    ext : 1
    refine ModuleCat.hom_ext (b.ext fun g => ?_)
    change b.constr k (fun g => (X.ρ g).hom (f.hom.hom (b 1))) (b g) = f.hom.hom (b g)
    rw [b.constr_basis, ← hom_ρ_apply, hb, mul_one]
  right_inv v := by
    change b.constr k (fun g => (X.ρ g).hom v) (b 1) = v
    rw [b.constr_basis, ρ_one_apply]

/-- A functor to the representations of `K` whose values are regular representations, with the
elements of `K` as morphisms between any two objects, acting by right multiplication. -/
structure RegularGenerator {D : Type u} [SmallCategory D] (t : D ⥤ Action (ModuleCat.{u} k) K) where
  /-- The basis of the value. -/
  basis (d : D) : Module.Basis K k (t.obj d).V
  /-- The monoid acts on it by left multiplication. -/
  isRegular (d : D) : IsRegularBasis (basis d)
  /-- The element of the monoid that belongs to a morphism. -/
  elem {d d' : D} : (d ⟶ d') ≃ K
  /-- A morphism acts by right multiplication. -/
  map_basis {d d' : D} (f : d ⟶ d') (g : K) :
    (t.map f).hom.hom (basis d g) = basis d' (g * elem f)

namespace RegularGenerator

variable {D : Type u} [SmallCategory D] {t : D ⥤ Action (ModuleCat.{u} k) K}
  (S : RegularGenerator t)

/-- A composite belongs to the product. -/
theorem elem_comp {d d' d'' : D} (f : d ⟶ d') (g : d' ⟶ d'') :
    S.elem (f ≫ g) = S.elem f * S.elem g := by
  have h := S.map_basis (f ≫ g) 1
  rw [t.map_comp] at h
  change (t.map g).hom.hom ((t.map f).hom.hom (S.basis d 1)) = _ at h
  rw [S.map_basis, S.map_basis, one_mul, one_mul] at h
  exact ((S.basis d'').injective h).symm

/-- An identity belongs to the neutral element. -/
theorem elem_id (d : D) : S.elem (𝟙 d) = 1 := by
  have h := S.map_basis (𝟙 d) 1
  rw [t.map_id] at h
  change S.basis d 1 = _ at h
  rw [one_mul] at h
  exact ((S.basis d).injective h).symm

/-- The morphism of a product is the composite. -/
theorem elem_symm_mul {d d' d'' : D} (g h : K) :
    (S.elem.symm (g * h) : d ⟶ d'') = (S.elem.symm g : d ⟶ d') ≫ S.elem.symm h := by
  rw [Equiv.symm_apply_eq, elem_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The morphism of the neutral element is the identity. -/
theorem elem_symm_one (d : D) : S.elem.symm 1 = 𝟙 d := by
  rw [Equiv.symm_apply_eq, elem_id]

/-- The equivariant maps out of a value of the generator are given by the vectors. -/
noncomputable def eval (d : D) (X : Action (ModuleCat.{u} k) K) : (t.obj d ⟶ X) ≃ₗ[k] X.V :=
  evalEquiv (S.isRegular d) X

/-- The vector of an equivariant map after a morphism of generators. -/
theorem eval_map_comp {d d' : D} (f : d ⟶ d') {X : Action (ModuleCat.{u} k) K}
    (a : t.obj d' ⟶ X) : S.eval d X (t.map f ≫ a) = (X.ρ (S.elem f)).hom (S.eval d' X a) := by
  change a.hom.hom ((t.map f).hom.hom (S.basis d 1)) = (X.ρ (S.elem f)).hom (a.hom.hom _)
  rw [S.map_basis, one_mul, ← hom_ρ_apply, S.isRegular, mul_one]

include S in
/-- The nerve of a regular generator is faithful. -/
theorem faithful_nerve [Nonempty D] : (nerve k t).Faithful where
  map_injective {X X'} f f' h := by
    obtain ⟨d⟩ := ‹Nonempty D›
    ext : 1
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    obtain ⟨a, rfl⟩ := (S.eval d X).surjective v
    exact congrArg (fun η => S.eval d X' (η.app (op d) a)) h

include S in
/-- The nerve of a regular generator is full. -/
theorem full_nerve [Nonempty D] : (nerve k t).Full where
  map_surjective {X X'} η := by
    obtain ⟨d₀⟩ := ‹Nonempty D›
    let η' (d : D) : (t.obj d ⟶ X) →ₗ[k] (t.obj d ⟶ X') := (η.app (op d)).hom
    have hη {d d' : D} (f : d ⟶ d') (a : t.obj d' ⟶ X) :
        η' d (t.map f ≫ a) = t.map f ≫ η' d' a :=
      congrArg (fun m => m a) (η.naturality f.op)
    let φ : X.V →ₗ[k] X'.V := (S.eval d₀ X').toLinearMap ∘ₗ η' d₀ ∘ₗ (S.eval d₀ X).symm.toLinearMap
    have hφ (d : D) (a : t.obj d ⟶ X) : φ (S.eval d X a) = S.eval d X' (η' d a) := by
      have h := S.eval_map_comp (S.elem.symm 1 : d₀ ⟶ d) a
      rw [Equiv.apply_symm_apply, ρ_one_apply] at h
      change S.eval d₀ X' (η' d₀ ((S.eval d₀ X).symm (S.eval d X a))) = _
      rw [← h, LinearEquiv.symm_apply_apply, hη, eval_map_comp, Equiv.apply_symm_apply,
        ρ_one_apply]
    refine ⟨⟨ModuleCat.ofHom φ, fun g => ModuleCat.hom_ext (LinearMap.ext fun v => ?_)⟩, ?_⟩
    · obtain ⟨a, rfl⟩ := (S.eval d₀ X).surjective v
      have h := S.eval_map_comp (S.elem.symm g : d₀ ⟶ d₀) a
      rw [Equiv.apply_symm_apply] at h
      change φ ((X.ρ g).hom (S.eval d₀ X a)) = (X'.ρ g).hom (φ (S.eval d₀ X a))
      rw [← h, hφ, hη, eval_map_comp, Equiv.apply_symm_apply, hφ]
    · ext d a
      exact (S.eval d.unop X').injective (hφ d.unop a)

include S in
/-- Every presheaf is the nerve of a representation. -/
theorem essSurj_nerve [Nonempty D] : (nerve k t).EssSurj where
  mem_essImage F := by
    obtain ⟨d₀⟩ := ‹Nonempty D›
    let X : Action (ModuleCat.{u} k) K :=
      { V := F.obj (op d₀)
        ρ :=
          { toFun g := F.map (S.elem.symm g : d₀ ⟶ d₀).op
            map_one' := by rw [elem_symm_one]; exact F.map_id _
            map_mul' g h := by
              rw [S.elem_symm_mul g h (d' := d₀)]
              exact F.map_comp _ _ } }
    let u (d : D) : d ≅ d₀ :=
      { hom := S.elem.symm 1
        inv := S.elem.symm 1
        hom_inv_id := by rw [← elem_symm_mul, one_mul, elem_symm_one]
        inv_hom_id := by rw [← elem_symm_mul, one_mul, elem_symm_one] }
    refine ⟨X, ⟨NatIso.ofComponents
      (fun d => (S.eval d.unop X).toModuleIso ≪≫ F.mapIso (u d.unop).op) fun {d d'} f => ?_⟩⟩
    ext a
    have h : (u d'.unop).hom ≫ S.elem.symm (S.elem f.unop) = f.unop ≫ (u d.unop).hom := by
      apply S.elem.injective
      rw [elem_comp, elem_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, one_mul, mul_one]
    have h' := congrArg (fun g => F.map g.op (S.eval d.unop X a)) h
    simp only [op_comp, F.map_comp] at h'
    exact (congrArg (fun v : X.V => F.map (u d'.unop).hom.op v) (S.eval_map_comp f.unop a)).trans h'

include S in
/-- The nerve of a regular generator is an equivalence. -/
theorem isEquivalence_nerve [Nonempty D] : (nerve k t).IsEquivalence where
  faithful := S.faithful_nerve
  full := S.full_nerve
  essSurj := S.essSurj_nerve

end RegularGenerator

variable (k) in
/-- The representation of a monoid `G` on its monoid algebra, by left multiplication. -/
noncomputable def regularRep (G : Type) [Monoid G] : Action (ModuleCat.{u} k) G where
  V := ModuleCat.of k (G →₀ k)
  ρ :=
    { toFun g := ModuleCat.ofHom (Finsupp.lmapDomain k k (g * ·))
      map_one' := ModuleCat.hom_ext (by ext; simp)
      map_mul' g h := ModuleCat.hom_ext (by ext; simp [mul_assoc]) }

variable (k) in
/-- The regular representation of `G`, with the right multiplications as morphisms. -/
noncomputable def generator (G : Type) [Monoid G] :
    (AsSmall.{u} (SingleObj G))ᵒᵖ ⥤ Action (ModuleCat.{u} k) G where
  obj _ := regularRep k G
  map f :=
    { hom := ModuleCat.ofHom (Finsupp.lmapDomain k k (· * f.unop.down))
      comm := fun g => ModuleCat.hom_ext (Finsupp.lhom_ext fun h a => by
        change Finsupp.mapDomain _ (Finsupp.mapDomain _ _) =
          Finsupp.mapDomain _ (Finsupp.mapDomain _ _)
        simp [mul_assoc]) }
  map_id d := by
    ext : 1
    refine ModuleCat.hom_ext (Finsupp.lhom_ext fun h a => ?_)
    change Finsupp.mapDomain (· * (1 : G)) (Finsupp.single h a) = Finsupp.single h a
    simp
  map_comp f g := by
    ext : 1
    refine ModuleCat.hom_ext (Finsupp.lhom_ext fun h a => ?_)
    change Finsupp.mapDomain (· * (f.unop.down * g.unop.down : G)) _ =
      Finsupp.mapDomain _ (Finsupp.mapDomain _ _)
    simp [mul_assoc]

/-- The regular representation is a regular generator. -/
noncomputable def regularGenerator (G : Type) [Monoid G] : RegularGenerator (generator k G) where
  basis _ := Finsupp.basisSingleOne
  isRegular _ g h := by
    change Finsupp.mapDomain _ (Finsupp.basisSingleOne h) = Finsupp.basisSingleOne (g * h)
    simp
  elem :=
    { toFun f := f.unop.down
      invFun g := ⟨⟨g⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  map_basis f g := by
    change Finsupp.mapDomain _ (Finsupp.basisSingleOne g) =
      Finsupp.basisSingleOne (g * (f.unop.down : G))
    simp

end Regular

section Res

variable (k : Type u) [Field k] {G H : Type} [Monoid G] [Monoid H] (f : G →* H)

/-- Restriction of representations along a homomorphism is monoidal, with identities as structure
morphisms. -/
@[reducible]
def resMonoidal : (Action.res (ModuleCat.{u} k) f).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Action.mkIso (Iso.refl _) (fun _ => rfl)
      μIso := fun X Y => Action.mkIso (Iso.refl _) (fun _ => rfl)
      μIso_hom_natural_left := fun {X Y} f X' => by
        ext : 1
        rfl
      μIso_hom_natural_right := fun {X Y} X' f => by
        ext : 1
        rfl
      associativity := fun X Y Z => by
        ext : 1
        exact ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
      left_unitality := fun X => by
        ext : 1
        exact ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
      right_unitality := fun X => by
        ext : 1
        exact ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl) }

attribute [local instance] resMonoidal

/-- Restriction of representations along a homomorphism is braided for the flips. -/
@[reducible]
def resBraided : (Action.res (ModuleCat.{u} k) f).Braided where
  braided _ _ := by
    ext : 1
    exact ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)

attribute [local instance] resBraided

/-- Restriction of representations along a homomorphism is cocontinuous linear. -/
theorem isCocontinuousLinear_res : IsCocontinuousLinear k (Action.res (ModuleCat.{u} k) f) :=
  ⟨inferInstance, inferInstance, Action.preservesColimitsOfSize_of_preserves _
    (inferInstanceAs (PreservesColimitsOfSize.{u, u} (Action.forget (ModuleCat.{u} k) H)))⟩

variable (G H)

/-- The external tensor product of a representation of `G` and a representation of `H`, as a
representation of `G × H`. -/
noncomputable def externalTensor :
    Action (ModuleCat.{u} k) G × Action (ModuleCat.{u} k) H ⥤ Action (ModuleCat.{u} k) (G × H) :=
  (Action.res _ (MonoidHom.fst G H)).prod (Action.res _ (MonoidHom.snd G H)) ⋙ tensor _

noncomputable instance : (externalTensor k G H).Monoidal :=
  inferInstanceAs (((Action.res _ (MonoidHom.fst G H)).prod (Action.res _ (MonoidHom.snd G H)) ⋙
    tensor (Action (ModuleCat.{u} k) (G × H))).Monoidal)

/-- The external tensor product is cocontinuous and linear in each variable. -/
theorem isCocontinuousBilinear_externalTensor :
    IsCocontinuousBilinear k (Functor.curry.obj (externalTensor k G H)) := by
  have hC := (PrTensorLemmas.isPrTensor_action k (G × H)).isCocontinuousBilinear_curriedTensor
  refine ⟨fun X => ?_, fun Y => ?_⟩
  · refine ((isCocontinuousLinear_res k (MonoidHom.snd G H)).comp k
      (hC.1 ((Action.res _ (MonoidHom.fst G H)).obj X))).of_iso (NatIso.ofComponents
        (fun _ => Iso.refl _) (fun f => by simp [externalTensor]))
  · refine ((isCocontinuousLinear_res k (MonoidHom.fst G H)).comp k
      (hC.2 ((Action.res _ (MonoidHom.snd G H)).obj Y))).of_iso (NatIso.ofComponents
        (fun _ => Iso.refl _) (fun f => by simp [externalTensor]))

/-- The basis of the tensor product of two monoid algebras. -/
noncomputable def tensorBasis : Module.Basis (G × H) k ((G →₀ k) ⊗[k] (H →₀ k)) :=
  Finsupp.basisSingleOne.tensorProduct Finsupp.basisSingleOne

/-- The external tensor products of the regular representations of `G` and `H` are regular
representations of `G × H`. -/
noncomputable def pairGenerator :
    RegularGenerator (pairs (generator k G) (generator k H)
      (Functor.curry.obj (externalTensor k G H))) where
  basis _ := tensorBasis k G H
  isRegular _ g h := by
    change TensorProduct.map (Finsupp.lmapDomain k k (g.1 * ·)) (Finsupp.lmapDomain k k (g.2 * ·))
      (tensorBasis k G H h) = tensorBasis k G H (g * h)
    simp [tensorBasis, Module.Basis.tensorProduct_apply']
  elem :=
    { toFun f := (f.1.unop.down, f.2.unop.down)
      invFun g := (⟨⟨g.1⟩⟩, ⟨⟨g.2⟩⟩)
      left_inv _ := rfl
      right_inv _ := rfl }
  map_basis f g := by
    change TensorProduct.map LinearMap.id (Finsupp.lmapDomain k k (· * (f.2.unop.down : H)))
      (TensorProduct.map (Finsupp.lmapDomain k k (· * (f.1.unop.down : G))) LinearMap.id
        (tensorBasis k G H g)) = tensorBasis k G H (g * (f.1.unop.down, f.2.unop.down))
    simp [tensorBasis, Module.Basis.tensorProduct_apply']

/-- The external tensor product carries the pairs of flips to the flip. -/
theorem isProdBraided_externalTensor : TensorCat.IsProdBraided (externalTensor k G H) :=
  (TensorCat.prod_comp_tensor_braiding_iff (Action.res (ModuleCat.{u} k) (MonoidHom.fst G H))
    (Action.res (ModuleCat.{u} k) (MonoidHom.snd G H))).2 fun _ _ => SymmetricCategory.symmetry _ _

/-- **The representations of a product of two monoids are the Deligne–Kelly product of the
representations of the factors**, by the external tensor product. -/
theorem isDeligneKellyProduct_externalTensor :
    IsDeligneKellyProduct k (Functor.curry.obj (externalTensor k G H)) := by
  have := PrTensorLemmas.isLocallyPresentable_action k G
  have := PrTensorLemmas.isLocallyPresentable_action k H
  have := PrTensorLemmas.isLocallyPresentable_action k (G × H)
  have := (regularGenerator (k := k) G).isEquivalence_nerve
  have := (regularGenerator (k := k) H).isEquivalence_nerve
  have := (pairGenerator k G H).isEquivalence_nerve
  exact isDeligneKellyProduct_of_nerve (generator k G) (generator k H)
    (isCocontinuousBilinear_externalTensor k G H)

end Res

end FurtherNotions.RepProduct
