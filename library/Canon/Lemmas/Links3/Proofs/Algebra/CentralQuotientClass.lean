import Canon.Lemmas.Links3.Algebra.NormalQuotientClass
import Canon.Lemmas.RingTheory.CentralQuotientExt.Class

/-!
# The class of degree two of a quotient by a central regular element

For a cyclic module `X` over the quotient `B = A / f A` by a central regular element, the proofs
have a class in `Ext²_B(X, X)`, built from the kernels of the maps from `A` and `B` onto `X`.  It is
the official obstruction class of `X`.

## Main result

* `Published3.Links.CentralQuotientClass.classTwo_eq`
-/

noncomputable section

universe u

open CategoryTheory Abelian

namespace Published3.Links.CentralQuotientClass

variable {A B : Type u} [Ring A] [Ring B] {π : A →+* B} {f : A} (h : IsCentralQuotient π f)

include h in
/-- A quotient by a central regular element is one by a normal regular element. -/
theorem isNormalQuotient : IsNormalQuotient π f where
  surjective := h.surjective
  isNormalElement := congrArg Set.range (funext h.commute)
  regular := (isLeftRegular_iff_right_eq_zero_of_mul).2 h.regular
  mem_ker_iff a := (h.ker_iff a).trans (exists_congr fun _ => eq_comm)

variable {X : ModuleCat.{u} B} (g : ModuleCat.of B B ⟶ X)

include h in
/-- The twist by a central element is trivial. -/
theorem refl_twist (a b : A) (hab : a * f = f * b) (x : X) :
    AddEquiv.refl X (π b • x) = π a • AddEquiv.refl X x := by
  rw [(isNormalQuotient h).regular (hab.symm.trans (h.commute a).symm)]
  rfl

/-- The map from `A` onto a cyclic module. -/
def cover : A →ₛₗ[π] X :=
  g.hom.comp π.toSemilinearMap

/-- The extension of scalars of `A` maps to `B`. -/
def toBase (π : A →+* B) : ExtendScalars π A →ₗ[B] B :=
  ExtendScalars.lift π π.toAddMonoidHom (map_mul π)

/-- The map `B ⊗ A → X` is the map `B → X`. -/
theorem apply_toBase (x : ExtendScalars π A) :
    g.hom (toBase π x) = IsNormalQuotient.base (cover (π := π) g) x := by
  have h0 : g.hom ∘ₗ toBase π = IsNormalQuotient.base (cover (π := π) g) :=
    ExtendScalars.hom_ext π fun a => (congrArg g.hom (ExtendScalars.lift_mk π _ _ a)).trans
      (IsNormalQuotient.base_mk (cover (π := π) g) a).symm
  exact LinearMap.congr_fun h0 x

/-- The map of the sequences `0 → L → B ⊗ A → X → 0` and `0 → L → B → X → 0`. -/
def mapBase :
    (IsNormalQuotient.base (cover (π := π) g)).shortComplexKer ⟶ g.hom.shortComplexKer where
  τ₁ := ModuleCat.ofHom ((toBase π).restrict fun x hx => (apply_toBase g x).trans hx)
  τ₂ := ModuleCat.ofHom (toBase π)
  τ₃ := 𝟙 X
  comm₁₂ := rfl
  comm₂₃ := ModuleCat.hom_ext (LinearMap.ext (apply_toBase g))

/-- The extension of scalars of the kernel `m` of `A → X` maps to `m / f m`. -/
def toReduce : ExtendScalars π (LinearMap.ker (cover (π := π) g)) →ₗ[B] h.Carrier (h.coverKer g) :=
  ExtendScalars.lift π
    { toFun := fun k => h.mkClass (h.coverKer g) ⟨k.1, k.2⟩
      map_zero' := map_zero (h.multiples (h.coverKer g)).mkQ
      map_add' := fun k l => map_add (h.multiples (h.coverKer g)).mkQ ⟨k.1, k.2⟩ ⟨l.1, l.2⟩ }
    fun a k => (h.smul_mkClass (K := h.coverKer g) a ⟨k.1, k.2⟩).symm

/-- The value at `1 ⊗ k`. -/
theorem toReduce_mk (k : LinearMap.ker (cover (π := π) g)) :
    toReduce h g (ExtendScalars.mk π k) = h.mkClass (h.coverKer g) ⟨k.1, k.2⟩ :=
  ExtendScalars.lift_mk π _ _ k

/-- The map of the sequences with the kernel of `A → X` in the middle. -/
def mapKerSequence [Epi g] (hp : Function.Surjective (cover (π := π) g)) :
    (isNormalQuotient h).kerSequence hp (AddEquiv.refl X) (refl_twist h) ⟶ h.kerSequence g where
  τ₁ := 𝟙 X
  τ₂ := ModuleCat.ofHom (toReduce h g)
  τ₃ := (mapBase (π := π) g).τ₁
  comm₁₂ := ModuleCat.hom_ext <| LinearMap.ext fun x => by
    have e := (h.inflate_apply g (π (Function.surjInv hp x))).trans (h.mulClass_map g _)
    rw [show g (π (Function.surjInv hp x)) = x from Function.surjInv_eq hp x] at e
    refine Eq.trans e (Eq.trans ?_ (toReduce_mk h g _).symm)
    exact congrArg (h.mkClass (h.coverKer g)) (Subtype.ext (h.commute _).symm)
  comm₂₃ := ModuleCat.hom_ext <| ExtendScalars.hom_ext π fun k => by
    refine (congrArg (h.project g) (toReduce_mk h g k)).trans (Subtype.ext ?_)
    exact (ExtendScalars.lift_mk π π.toAddMonoidHom (map_mul π) k.1).symm

/-- **The class of degree two** is the obstruction class. -/
theorem classTwo_eq [Epi g] :
    h.classTwo g = (isNormalQuotient h).obstructionClass (AddEquiv.refl X) (refl_twist h) := by
  have hp : Function.Surjective (cover (π := π) g) :=
    ((ModuleCat.epi_iff_surjective g).1 inferInstance).comp h.surjective
  refine Eq.trans (Eq.symm ?_) ((isNormalQuotient h).presentationClass_eq hp (AddEquiv.refl X)
    (refl_twist h) h.regular)
  have h1 := (IsNormalQuotient.shortExact_base hp).extClass_naturality (h.shortExact_base g)
    (mapBase g)
  have h2 := ((isNormalQuotient h).shortExact_kerSequence hp (AddEquiv.refl X) (refl_twist h)
    h.regular).extClass_naturality (h.shortExact_kerSequence g) (mapKerSequence h g hp)
  have h3 := (Ext.comp_mk₀_id _).symm.trans h2
  have h4 := h1.trans (Ext.mk₀_id_comp (h.shortExact_base g).extClass)
  refine (congrArg (Ext.comp _ · rfl) h3).trans ?_
  refine (Ext.comp_assoc_of_second_deg_zero _ _ _ _).symm.trans ?_
  exact congrArg (Ext.comp · _ rfl) h4

end Published3.Links.CentralQuotientClass
