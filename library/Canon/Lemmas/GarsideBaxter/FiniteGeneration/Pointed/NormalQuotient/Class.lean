/-
The class of degree two of a quotient by a normal regular element.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.NormalQuotient.Reduce

/-!
# The degree two class of a quotient by a normal regular element

Let `π : A → B` have kernel `zA` for a normal regular `z` and let `g : B → X`, `g' : B → X'` be
onto, the annihilator of `g' 1` being that of `g 1` moved by `a z = z b`.  Then `X'` is the kernel
of `m/zm → L`, where `m` and `L` are the kernels of `A → X` and `B → X`, so there is a class in
`Ext²_B(X, X')`, and a class of `Ext^n_B(X, V)` restricts to zero on `A` exactly when it is a
multiple of it.  For central `z` and `X' = X` this is `IsCentralQuotient.classTwo`.

## Main definitions

* `IsNormalQuotient.IsShift`: the hypothesis on the two cyclic modules.
* `IsNormalQuotient.shiftClass`: the class.

## Main statements

* `IsNormalQuotient.exists_eq_shiftClass_comp`: the kernel of restriction.
* `IsNormalQuotient.map_shiftClass`: naturality in the quotient.
-/

noncomputable section

universe u

open CategoryTheory Abelian Limits

namespace GarsideBaxter.FiniteGeneration.Pointed.IsNormalQuotient

variable {A B : Type u} [Ring A] [Ring B] {π : A →+* B} {z : A} (h : IsNormalQuotient π z)
variable {X X' : ModuleCat.{u} B} (g : ModuleCat.of B B ⟶ X) (g' : ModuleCat.of B B ⟶ X')

/-- Moving by `a z = z b` turns the kernel of `g` on `A` into that of `g'`. -/
structure IsShift (_ : IsNormalQuotient π z) : Prop where
  /-- Every left multiple of the element is a right multiple. -/
  exists_eq_mul : ∀ b, ∃ a, a * z = z * b
  /-- The kernels correspond. -/
  eq_zero_iff : ∀ a b, a * z = z * b → (g' (π a) = 0 ↔ g (π b) = 0)

/-- The map `A → X`. -/
abbrev cover (_ : IsNormalQuotient π z) :
    ModuleCat.of A A ⟶ (ModuleCat.restrictScalars π).obj X :=
  ModuleCat.ringMap π ≫ (ModuleCat.restrictScalars π).map g

/-- The kernel `m` of `A → X`. -/
abbrev coverKer : ModuleCat.{u} A :=
  ModuleCat.of A (LinearMap.ker (h.cover g).hom)

/-- The kernel `L` of `B → X`. -/
abbrev baseKer (_ : IsNormalQuotient π z) : ModuleCat.{u} B :=
  ModuleCat.of B (LinearMap.ker g.hom)

/-- The element lies in `m`. -/
theorem mem_coverKer : z ∈ LinearMap.ker (h.cover g).hom := by
  change g (π z) = 0
  rw [h.map_eq_zero, map_zero]

/-- The element is injective on `m`. -/
theorem coverKer_torsionFree (x : h.coverKer g) (hx : z • x = 0) : x = 0 :=
  Subtype.ext (h.regular _ (congrArg Subtype.val hx))

/-- The map `B → m/zm` sending `1` to the class of `z`. -/
def elementClass : B →ₗ[B] h.reduced (h.coverKer g) :=
  LinearMap.toSpanSingleton B _ (h.toReduced (h.coverKer g) ⟨z, h.mem_coverKer g⟩)

/-- The value on an image. -/
theorem elementClass_map (a : A) :
    h.elementClass g (π a) = h.toReduced (h.coverKer g) (a • ⟨z, h.mem_coverKer g⟩) :=
  h.map_smul_reducedMk a _

variable {g g'} (hs : IsShift g g' h)

section Shift

include hs

/-- The class of the element vanishes on the kernel of `g'`. -/
theorem ker_le_ker_elementClass : LinearMap.ker g'.hom ≤ LinearMap.ker (h.elementClass g) :=
  fun b hb => by
    obtain ⟨a, rfl⟩ := h.surjective b
    obtain ⟨c, hc⟩ := h.exists_mul_eq a
    refine LinearMap.mem_ker.2 ((h.elementClass_map g a).trans (h.toReduced_eq_zero_iff.2 ?_))
    exact ⟨⟨c, (hs.eq_zero_iff a c hc).1 hb⟩, Subtype.ext hc.symm⟩

variable [Epi g']

/-- The isomorphism of `X'` with the quotient of `B`. -/
def shiftEquiv (_ : IsShift g g' h) : (B ⧸ LinearMap.ker g'.hom) ≃ₗ[B] X' :=
  LinearMap.quotKerEquivOfSurjective g'.hom ((ModuleCat.epi_iff_surjective g').1 inferInstance)

/-- The map `X' → m/zm`, `g' (π a) ↦ a z`. -/
def inflate : X' ⟶ h.reduced (h.coverKer g) :=
  ModuleCat.ofHom (((LinearMap.ker g'.hom).liftQ (h.elementClass g)
    (h.ker_le_ker_elementClass hs)) ∘ₗ (h.shiftEquiv hs).symm.toLinearMap)

/-- The value of the map `X' → m/zm`. -/
theorem inflate_apply (b : B) : h.inflate hs (g' b) = h.elementClass g b := by
  change (LinearMap.ker g'.hom).liftQ (h.elementClass g) (h.ker_le_ker_elementClass hs)
    ((h.shiftEquiv hs).symm (g' b)) = h.elementClass g b
  rw [show (h.shiftEquiv hs).symm (g' b) = Submodule.Quotient.mk b from
    (h.shiftEquiv hs).symm_apply_apply (Submodule.Quotient.mk b)]
  rfl

end Shift

variable (g)

/-- The map `m → L`. -/
def toBaseKer : h.coverKer g ⟶ (ModuleCat.restrictScalars π).obj (h.baseKer g) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars π).obj (h.baseKer g))
    { toFun := fun x => (⟨π x.1, x.2⟩ : LinearMap.ker g.hom)
      map_add' := fun _ _ => Subtype.ext (map_add π _ _)
      map_smul' := fun a x => Subtype.ext (map_mul π a x.1) }

/-- The map `m/zm → L`. -/
def project : h.reduced (h.coverKer g) ⟶ h.baseKer g :=
  h.desc (h.toBaseKer g)

/-- The value of the projection. -/
theorem project_apply (x : h.coverKer g) :
    h.project g (h.toReduced (h.coverKer g) x) = (⟨π x.1, x.2⟩ : LinearMap.ker g.hom) :=
  rfl

variable {g} [Epi g']

section Sequence

include hs

/-- The sequence `0 → X' → m/zm → L → 0`. -/
def kerSequence : ShortComplex (ModuleCat.{u} B) :=
  ShortComplex.mk (h.inflate hs) (h.project g) (by
    ext y
    obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective g').1 inferInstance y
    obtain ⟨a, rfl⟩ := h.surjective b
    change (h.project g (h.inflate hs (g' (π a)))).1 = 0
    rw [inflate_apply, elementClass_map, project_apply]
    change π (a * z) = 0
    rw [map_mul, h.map_eq_zero, mul_zero])

/-- The sequence is exact. -/
theorem shortExact_kerSequence : (h.kerSequence hs).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · refine (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 fun y => ?_
    obtain ⟨x, rfl⟩ := h.toReduced_surjective _ y
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨b, hb⟩ := (h.ker_iff x.1).1 (congrArg Subtype.val hx)
      obtain ⟨a, ha⟩ := hs.exists_eq_mul b
      refine ⟨g' (π a), ?_⟩
      change h.inflate hs (g' (π a)) = _
      rw [inflate_apply, elementClass_map]
      exact congrArg (h.toReduced _) (Subtype.ext (ha.trans hb.symm))
    · rintro ⟨w, hw⟩
      rw [← hw]
      exact ConcreteCategory.congr_hom (h.kerSequence hs).zero w
  · refine (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun y hy => ?_)
    obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective g').1 inferInstance y
    obtain ⟨a, rfl⟩ := h.surjective b
    change h.inflate hs (g' (π a)) = 0 at hy
    rw [inflate_apply, elementClass_map] at hy
    obtain ⟨w, hw⟩ := h.toReduced_eq_zero_iff.1 hy
    exact (hs.eq_zero_iff a w.1 (congrArg Subtype.val hw).symm).2 w.2
  · refine (ModuleCat.epi_iff_surjective _).2 fun l => ?_
    obtain ⟨a, ha⟩ := h.surjective l.1
    refine ⟨h.toReduced (h.coverKer g) ⟨a, ?_⟩, Subtype.ext ha⟩
    change g (π a) = 0
    rw [ha]
    exact l.2

end Sequence

variable [Epi g]

omit [Epi g'] in
/-- The sequence `0 → L → B → X → 0`. -/
theorem shortExact_base (_ : IsNormalQuotient π z) : g.hom.shortComplexKer.ShortExact :=
  LinearMap.shortExact_shortComplexKer ((ModuleCat.epi_iff_surjective g).1 inferInstance)

/-- **The class in `Ext²_B(X, X')` of the quotient `B = A/zA`.** -/
def shiftClass (hs : IsShift g g' h) : Ext.{u} X X' 2 :=
  Ext.comp (Y := h.baseKer g) (h.shortExact_base (g := g)).extClass
    (h.shortExact_kerSequence hs).extClass (by omega)

omit [Epi g'] in
/-- The sequence `0 → m → A → X → 0`. -/
theorem shortExact_cover : (h.cover g).hom.shortComplexKer.ShortExact :=
  LinearMap.shortExact_shortComplexKer fun y => by
    obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective g).1 inferInstance y
    obtain ⟨a, rfl⟩ := h.surjective b
    exact ⟨a, rfl⟩

variable {V : ModuleCat.{u} B}

omit [Epi g'] in
/-- Restriction of a class through `L`, computed on `A`. -/
theorem map_extClass_comp {n m : ℕ} (hm : 1 + n = m) (y : Ext.{u} (h.baseKer g) V n) :
    (Ext.comp (Y := h.baseKer g) (h.shortExact_base (g := g)).extClass y hm).mapExactFunctor
        (ModuleCat.restrictScalars π) =
      Ext.comp (Y := h.coverKer g) (h.shortExact_cover (g := g)).extClass
        (h.reducedExt (h.coverKer g) V n ((Ext.mk₀ (h.project g)).comp y (zero_add n))) hm := by
  let φ : (h.cover g).hom.shortComplexKer ⟶
      g.hom.shortComplexKer.map (ModuleCat.restrictScalars π) :=
    { τ₁ := h.toBaseKer g
      τ₂ := ModuleCat.ringMap π
      τ₃ := 𝟙 _
      comm₁₂ := rfl
      comm₂₃ := rfl }
  have e := ShortComplex.ShortExact.extClass_naturality (h.shortExact_cover (g := g))
    ((h.shortExact_base (g := g)).map_of_exact (ModuleCat.restrictScalars π)) φ
  have e' : (h.shortExact_cover (g := g)).extClass.comp (Ext.mk₀ (h.toBaseKer g)) (add_zero 1) =
      (h.shortExact_base (g := g)).extClass.mapExactFunctor (ModuleCat.restrictScalars π) :=
    e.trans ((Ext.mk₀_id_comp _).trans (Ext.mapExactFunctor_extClass _ _).symm)
  have e'' : h.reducedExt (h.coverKer g) V n ((Ext.mk₀ (h.project g)).comp y (zero_add n)) =
      (Ext.mk₀ (h.toBaseKer g)).comp (y.mapExactFunctor (ModuleCat.restrictScalars π))
        (zero_add n) := by
    rw [reducedExt_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
      Ext.mk₀_comp_mk₀_assoc]
    rfl
  rw [e'']
  refine (Ext.mapExactFunctor_comp _ _ _ _).trans ?_
  exact (congrArg (fun t => Ext.comp t (y.mapExactFunctor (ModuleCat.restrictScalars π)) hm)
    e'.symm).trans (Ext.comp_assoc _ _ _ (add_zero 1) (zero_add n) (by omega))

omit [Epi g'] in
/-- Every class of positive degree comes from `L`. -/
theorem exists_eq_extClass_comp {n m : ℕ} (hm : 1 + n = m) (x : Ext.{u} X V m) :
    ∃ y : Ext.{u} (h.baseKer g) V n,
      x = Ext.comp (Y := h.baseKer g) (h.shortExact_base (g := g)).extClass y hm := by
  subst hm
  have : Projective (ModuleCat.of B B) :=
    ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of B B)
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ (h.shortExact_base (g := g)) V x
    (by
      revert x
      rw [show (1 + n : ℕ) = n + 1 from add_comm 1 n]
      exact fun x => Ext.eq_zero_of_projective _) rfl
  exact ⟨y, hy.symm⟩

include h g in
omit [Epi g'] in
/-- Restriction to `A` is injective in degree one. -/
theorem eq_zero_of_map_eq_zero₁ (x : Ext.{u} X V 1)
    (hx : x.mapExactFunctor (ModuleCat.restrictScalars π) = 0) : x = 0 := by
  obtain ⟨y, rfl⟩ := h.exists_eq_extClass_comp (g := g) (add_zero 1) x
  rw [h.map_extClass_comp (g := g)] at hx
  obtain ⟨t, ht⟩ := Ext.contravariant_sequence_exact₁ (h.shortExact_cover (g := g)) _ _ _ hx
  obtain ⟨q, rfl⟩ := (Ext.mk₀_bijective _ _).2 t
  have : Epi (h.project g) := (ModuleCat.epi_iff_surjective _).2 fun l => by
    obtain ⟨a, ha⟩ := h.surjective l.1
    exact ⟨h.toReduced (h.coverKer g) ⟨a, show g (π a) = 0 from ha.symm ▸ l.2⟩, Subtype.ext ha⟩
  let q₀ : h.baseKer g ⟶ V := ModuleCat.ofHom
    ((LinearMap.toSpanSingleton B V (show V from q (1 : A))) ∘ₗ (LinearMap.ker g.hom).subtype)
  have hy : y = Ext.mk₀ q₀ := by
    apply Ext.precomp_mk₀_injective_of_epi V (h.project g)
    apply (h.reducedExt_bijective _ (h.coverKer_torsionFree g) V 0).1
    refine ht.symm.trans ?_
    change (Ext.mk₀ (h.cover g).hom.shortComplexKer.f).comp (Ext.mk₀ q) _ =
      h.reducedExt _ V 0 ((Ext.mk₀ (h.project g)).comp (Ext.mk₀ q₀) (zero_add 0))
    rw [Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, reducedExt_mk₀]
    congr 1
    ext a
    change q a.1 = (π a.1) • (show V from q (1 : A))
    rw [show q a.1 = q (a.1 • (1 : A)) by rw [smul_eq_mul, mul_one], map_smul]
    rfl
  rw [hy, show q₀ = g.hom.shortComplexKer.f ≫
      ModuleCat.ofHom (LinearMap.toSpanSingleton B V (show V from q (1 : A))) from rfl,
    ← Ext.mk₀_comp_mk₀]
  exact (h.shortExact_base (g := g)).extClass_comp_assoc _

/-- **The kernel of restriction:** a class of degree at least two killed on `A` is a multiple of
the class of the quotient. -/
theorem exists_eq_shiftClass_comp (hs : IsShift g g' h) {n m : ℕ} (hm : 2 + n = m)
    (x : Ext.{u} X V m) (hx : x.mapExactFunctor (ModuleCat.restrictScalars π) = 0) :
    ∃ w : Ext.{u} X' V n, x = (h.shiftClass hs).comp w hm := by
  obtain ⟨y, rfl⟩ := h.exists_eq_extClass_comp (g := g) (show 1 + (n + 1) = m by omega) x
  rw [h.map_extClass_comp (g := g)] at hx
  obtain ⟨t, ht⟩ := Ext.contravariant_sequence_exact₁ (h.shortExact_cover (g := g)) _ _ _ hx
  have : Projective (ModuleCat.of A A) :=
    ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of A A)
  rw [Ext.eq_zero_of_projective t, Ext.comp_zero] at ht
  have hy : (Ext.mk₀ (h.project g)).comp y (zero_add _) = 0 :=
    (h.reducedExt_bijective _ (h.coverKer_torsionFree g) V _).1 (ht.symm.trans (map_zero _).symm)
  obtain ⟨w, hw⟩ := Ext.contravariant_sequence_exact₃ (h.shortExact_kerSequence hs) V y hy
    (add_comm 1 n)
  refine ⟨w, ?_⟩
  rw [← hw]
  exact (Ext.comp_assoc _ _ _ rfl (add_comm 1 n) (by omega)).symm

omit [Epi g] [Epi g']

section Naturality

variable {A₁ B₁ : Type u} [Ring A₁] [Ring B₁] {π₁ : A₁ →+* B₁} {z₁ : A₁}
  (h₁ : IsNormalQuotient π₁ z₁) (φ : A₁ →+* A) (ψ : B₁ →+* B)
  (hsq : ∀ a, π (φ a) = ψ (π₁ a)) (hz : φ z₁ = z)
  [Epi g] [Epi g']
  [Epi (ModuleCat.ringMap ψ ≫ (ModuleCat.restrictScalars ψ).map g)]
  [Epi (ModuleCat.ringMap ψ ≫ (ModuleCat.restrictScalars ψ).map g')]

include hsq hz in
/-- **Naturality of the class** in the quotient. -/
theorem map_shiftClass (hs : IsShift g g' h)
    (hs₁ : IsShift (ModuleCat.ringMap ψ ≫ (ModuleCat.restrictScalars ψ).map g)
      (ModuleCat.ringMap ψ ≫ (ModuleCat.restrictScalars ψ).map g') h₁) :
    h₁.shiftClass hs₁ = (h.shiftClass hs).mapExactFunctor (ModuleCat.restrictScalars ψ) := by
  let G : ModuleCat.of B₁ B₁ ⟶ (ModuleCat.restrictScalars ψ).obj X :=
    ModuleCat.ringMap ψ ≫ (ModuleCat.restrictScalars ψ).map g
  have : Epi G := inferInstanceAs
    (Epi (ModuleCat.ringMap ψ ≫ (ModuleCat.restrictScalars ψ).map g))
  let G' : ModuleCat.of B₁ B₁ ⟶ (ModuleCat.restrictScalars ψ).obj X' :=
    ModuleCat.ringMap ψ ≫ (ModuleCat.restrictScalars ψ).map g'
  let kerMap : h₁.baseKer G ⟶ (ModuleCat.restrictScalars ψ).obj (h.baseKer g) :=
    ModuleCat.ofHom (Y := (ModuleCat.restrictScalars ψ).obj (h.baseKer g))
      { toFun := fun x => (⟨ψ x.1, x.2⟩ : LinearMap.ker g.hom)
        map_add' := fun x y => Subtype.ext (map_add ψ _ _)
        map_smul' := fun b x => Subtype.ext (map_mul ψ b x.1) }
  have hmem : ∀ x : h₁.coverKer G, φ x.1 ∈ LinearMap.ker (h.cover g).hom := fun x => by
    change g (π (φ x.1)) = 0
    rw [hsq]
    exact x.2
  let coverMap : h₁.coverKer G ⟶ (ModuleCat.restrictScalars π₁).obj
      ((ModuleCat.restrictScalars ψ).obj (h.reduced (h.coverKer g))) :=
    ModuleCat.ofHom
      (Y := (ModuleCat.restrictScalars π₁).obj
        ((ModuleCat.restrictScalars ψ).obj (h.reduced (h.coverKer g))))
      { toFun := fun x => h.toReduced (h.coverKer g) ⟨φ x.1, hmem x⟩
        map_add' := fun x y => (congrArg (h.toReduced (h.coverKer g))
            (Subtype.ext (map_add φ _ _))).trans (map_add (h.multiples _).mkQ _ _)
        map_smul' := fun a x => by
          change h.reducedMk (h.coverKer g) _ =
            ψ (π₁ a) • h.reducedMk (h.coverKer g) ⟨φ x.1, hmem x⟩
          rw [← hsq, h.map_smul_reducedMk]
          exact congrArg (h.reducedMk _) (Subtype.ext (map_mul φ a x.1)) }
  let φ₂ : LinearMap.shortComplexKer (ModuleCat.Hom.hom G) ⟶
      g.hom.shortComplexKer.map (ModuleCat.restrictScalars ψ) :=
    { τ₁ := kerMap
      τ₂ := ModuleCat.ringMap ψ
      τ₃ := 𝟙 _
      comm₁₂ := rfl
      comm₂₃ := rfl }
  let φ₁ : h₁.kerSequence (g := G) (g' := G') hs₁ ⟶
      (h.kerSequence hs).map (ModuleCat.restrictScalars ψ) :=
    { τ₁ := 𝟙 _
      τ₂ := h₁.desc coverMap
      τ₃ := kerMap
      comm₁₂ := by
        ext y
        obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective G').1 inferInstance y
        obtain ⟨a, rfl⟩ := h₁.surjective b
        change h.inflate hs (g' (ψ (π₁ a))) = h₁.desc coverMap (h₁.inflate hs₁ (G' (π₁ a)))
        rw [h₁.inflate_apply hs₁, elementClass_map, desc_toReduced, ← hsq,
          inflate_apply, elementClass_map]
        exact congrArg (h.toReduced (h.coverKer g)) (Subtype.ext
          ((congrArg (φ a * ·) hz.symm).trans (map_mul φ a z₁).symm))
      comm₂₃ := h₁.reduced_hom_ext fun x => Subtype.ext (hsq x.1) }
  have e₂ := ShortComplex.ShortExact.extClass_naturality (h₁.shortExact_base (g := G))
    ((h.shortExact_base (g := g)).map_of_exact (ModuleCat.restrictScalars ψ)) φ₂
  have e₁ := ShortComplex.ShortExact.extClass_naturality (h₁.shortExact_kerSequence hs₁)
    ((h.shortExact_kerSequence hs).map_of_exact (ModuleCat.restrictScalars ψ)) φ₁
  have e₂' : (h₁.shortExact_base (g := G)).extClass.comp (Ext.mk₀ kerMap) (add_zero 1) =
      (h.shortExact_base (g := g)).extClass.mapExactFunctor (ModuleCat.restrictScalars ψ) :=
    e₂.trans ((Ext.mk₀_id_comp _).trans (Ext.mapExactFunctor_extClass _ _).symm)
  have e₁' : (h₁.shortExact_kerSequence (g := G) (g' := G') hs₁).extClass =
      (Ext.mk₀ kerMap).comp ((h.shortExact_kerSequence hs).extClass.mapExactFunctor
        (ModuleCat.restrictScalars ψ)) (zero_add 1) := by
    rw [Ext.mapExactFunctor_extClass]
    exact ((Ext.comp_mk₀_id _).symm.trans e₁)
  refine (?_ : h₁.shiftClass (g := G) (g' := G') hs₁ = _)
  unfold shiftClass
  rw [e₁']
  refine Eq.trans ?_ (Ext.mapExactFunctor_comp _ _ _ _).symm
  exact (Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 1) (by omega)).symm.trans
    (congrArg (fun t => Ext.comp t _ (by omega)) e₂')

end Naturality

end GarsideBaxter.FiniteGeneration.Pointed.IsNormalQuotient
