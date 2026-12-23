import Canon.Lemmas.AffineGroup.Torsor.HomFamilyLift
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.ConnectionTorsorsSections
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.FamilyTransport

/-!
# Local systems pushed along families of homomorphisms

A family of homomorphisms from `Spec H'` to `Spec H` over the parameters of a local system for
`Spec H'` pushes it to one for `Spec H`: its torsors at the classical points are pushed, and natural
families of torsors are local systems.

## Main definitions and results

* `LanglandsStatement.PushMap`: natural families of maps along a family of homomorphisms.
* `LanglandsStatement.exists_pushMap`: the pushed local system.
* `LanglandsStatement.PushMap.exists_hom`: maps into it.
-/

noncomputable section

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands DerivedGeometry DeRhamCrystal TensorProduct WithConv

namespace HopfAlgebra.AffineTorsor.HomOver

variable {k H' H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {D D' D₀ D₁ : Type u} [CommRing D] [Algebra k D] [CommRing D'] [Algebra k D']
  [CommRing D₀] [Algebra k D₀] [CommRing D₁] [Algebra k D₁] {χ : HomFamily k H' H D}
  {ψ : D₀ →ₐ[k] D} {U : AffineTorsor k H D₀} {Q : AffineTorsor k H' D}

/-- A map along a family of homomorphisms after a map of torsors. -/
def compHom (r : HomOver χ ψ U Q) {φ : D₁ →ₐ[k] D₀} {U₁ : AffineTorsor k H D₁} (h : Hom φ U₁ U)
    {ψ' : D₁ →ₐ[k] D} (hψ : ∀ b, ψ' b = ψ (φ b)) : HomOver χ ψ' U₁ Q where
  toAlgHom := r.toAlgHom.comp h.toAlgHom
  act_comp x g := by
    rw [← AlgHom.comp_assoc, r.act_comp, U₁.isAlgebraCoaction.act_comp_of_isEquivariant
      U.isAlgebraCoaction h.isEquivariant, AlgHom.comp_assoc]
  map_algebraMap b := by
    rw [AlgHom.comp_apply, h.map_algebraMap, r.map_algebraMap, hψ]

/-- A map of torsors after a map along a family of homomorphisms. -/
def homComp (r : HomOver χ ψ U Q) {φ : D →ₐ[k] D'} {Q' : AffineTorsor k H' D'} (h : Hom φ Q Q')
    {χ' : HomFamily k H' H D'} (hχ : ∀ {T : Type u} [CommRing T] [Algebra k T] (δ : D' →ₐ[k] T) g,
      χ'.hom δ g = χ.hom (δ.comp φ) g) {ψ' : D₀ →ₐ[k] D'} (hψ : ∀ b, ψ' b = φ (ψ b)) :
    HomOver χ' ψ' U Q' where
  toAlgHom := h.toAlgHom.comp r.toAlgHom
  act_comp x g := by
    have e : (x.comp Q'.baseMap).comp φ = (x.comp h.toAlgHom).comp Q.baseMap :=
      AlgHom.ext fun b => congrArg x (h.map_algebraMap b).symm
    rw [← AlgHom.comp_assoc, Q.isAlgebraCoaction.act_comp_of_isEquivariant
      Q'.isAlgebraCoaction h.isEquivariant, r.act_comp, hχ, e, AlgHom.comp_assoc]
  map_algebraMap b := by
    rw [AlgHom.comp_apply, r.map_algebraMap, h.map_algebraMap, hψ]

end HopfAlgebra.AffineTorsor.HomOver

namespace LanglandsStatement

open HopfAlgebra (HomFamily AffineTorsor)
open HopfAlgebra.AffineTorsor (HomOver exists_homOver)

section Functor

variable {k H H' : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] {J : Type v} [Category* J]

/-- The torsor pushed along a family of homomorphisms. -/
def pushedTorsor (x : LocallyTrivialTorsor k H') (χ : HomFamily k H' H x.base) :
    LocallyTrivialTorsor k H :=
  have : Algebra.Smooth k H := HopfAlgebra.smooth_of_charZero
  ⟨x.base, (exists_homOver χ x.torsor).choose, AffineTorsor.isLocallyTrivial_of_smooth _⟩

/-- The map to the pushed torsor. -/
def toPushedTorsor (x : LocallyTrivialTorsor k H') (χ : HomFamily k H' H x.base) :
    HomOver χ (AlgHom.id k x.base) (pushedTorsor x χ).torsor x.torsor :=
  (exists_homOver χ x.torsor).choose_spec.some

/-- Maps into a pushed torsor are determined by the maps along the family. -/
theorem hom_pushedTorsor_ext {x : LocallyTrivialTorsor k H'} {χ : HomFamily k H' H x.base}
    {a : LocallyTrivialTorsor k H} {f g : a ⟶ pushedTorsor x χ} (hb : f.base = g.base)
    (h : (toPushedTorsor x χ).toAlgHom.comp f.map.toAlgHom =
      (toPushedTorsor x χ).toAlgHom.comp g.map.toAlgHom) : f = g := by
  obtain ⟨fb, fm⟩ := f
  obtain ⟨gb, gm⟩ := g
  obtain rfl : fb = gb := hb
  have hu := ((toPushedTorsor x χ).existsUnique_lift (fun _ => rfl)
    ((toPushedTorsor x χ).compHom fm (ψ' := fb.hom) fun _ => rfl)).unique rfl h.symm
  exact LocallyTrivialTorsor.Hom.ext rfl (congrArg AffineTorsor.Hom.toAlgHom hu)

variable (S' : J ⥤ LocallyTrivialTorsor k H') (χ : ∀ j, HomFamily k H' H (S'.obj j).base)
  (hχ : ∀ {i j : J} (f : i ⟶ j) {T : Type u} [CommRing T] [Algebra k T]
    (δ : (S'.obj j).base →ₐ[k] T) g, (χ j).hom δ g = (χ i).hom (δ.comp (S'.map f).base.hom) g)

include hχ in
/-- Maps of torsors give maps of the pushed torsors. -/
theorem exists_pushedHom {i j : J} (f : i ⟶ j) :
    ∃ h : pushedTorsor (S'.obj i) (χ i) ⟶ pushedTorsor (S'.obj j) (χ j),
      h.base = (S'.map f).base ∧ (toPushedTorsor _ (χ j)).toAlgHom.comp h.map.toAlgHom =
        (S'.map f).map.toAlgHom.comp (toPushedTorsor _ (χ i)).toAlgHom := by
  obtain ⟨h, hh, -⟩ := (toPushedTorsor _ (χ j)).existsUnique_lift (fun _ => rfl)
    ((toPushedTorsor _ (χ i)).homComp (S'.map f).map (χ' := χ j) (ψ' := (S'.map f).base.hom)
      (hχ f) fun _ => rfl)
  exact ⟨⟨(S'.map f).base, h⟩, rfl, hh⟩

/-- **A functor of torsors is pushed along a compatible family of homomorphisms.** -/
def pushedFunctor : J ⥤ LocallyTrivialTorsor k H where
  obj j := pushedTorsor (S'.obj j) (χ j)
  map f := (exists_pushedHom S' χ hχ f).choose
  map_id j := by
    obtain ⟨hb, h⟩ := (exists_pushedHom S' χ hχ (𝟙 j)).choose_spec
    refine hom_pushedTorsor_ext (hb.trans ?_) (h.trans ?_)
    · rw [S'.map_id]
      rfl
    · rw [S'.map_id]
      rfl
  map_comp {i j l} f g := by
    obtain ⟨hb, h⟩ := (exists_pushedHom S' χ hχ (f ≫ g)).choose_spec
    obtain ⟨hb₁, h₁⟩ := (exists_pushedHom S' χ hχ f).choose_spec
    obtain ⟨hb₂, h₂⟩ := (exists_pushedHom S' χ hχ g).choose_spec
    refine hom_pushedTorsor_ext (hb.trans ?_) (h.trans ?_)
    · rw [S'.map_comp]
      exact (congrArg₂ (· ≫ ·) hb₁ hb₂).symm
    · rw [S'.map_comp]
      change ((S'.map g).map.toAlgHom.comp (S'.map f).map.toAlgHom).comp _ =
        (toPushedTorsor _ (χ l)).toAlgHom.comp (AlgHom.comp _ _)
      rw [← AlgHom.comp_assoc, h₂, AlgHom.comp_assoc, AlgHom.comp_assoc, h₁]

/-- The maps to the pushed torsors are natural. -/
theorem toPushedTorsor_comp {i j : J} (f : i ⟶ j) :
    (toPushedTorsor _ (χ j)).toAlgHom.comp ((pushedFunctor S' χ hχ).map f).map.toAlgHom =
      (S'.map f).map.toAlgHom.comp (toPushedTorsor _ (χ i)).toAlgHom :=
  (exists_pushedHom S' χ hχ f).choose_spec.2

/-- The pushed torsors lie over the same algebras. -/
theorem pushedFunctor_comp_forget :
    pushedFunctor S' χ hχ ⋙ LocallyTrivialTorsor.forget k H =
      S' ⋙ LocallyTrivialTorsor.forget k H' :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
    (exists_pushedHom S' χ hχ f).choose_spec.1.trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm

end Functor

variable {k H H' : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]

/-- A natural family of maps, along a family of homomorphisms, from the torsors of a local system
for `Spec H'` at the classical points to those of a local system for `Spec H`. -/
structure PushMap (E : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))
    (Q : LocalSystemPoint X ((Spec (.of H')).asOver (Spec (.of k))))
    (χ : HomFamily k H' H Q.toBunPoint.algebra)
    (g : E.toBunPoint.algebra ⟶ Q.toBunPoint.algebra) where
  /-- The maps. -/
  app : ∀ x : ReductionPoint X, HomOver (χ.restrict Algebra.TensorProduct.includeLeft)
    (Algebra.TensorProduct.map g.hom (AlgHom.id k x.1.obj)) (pointRestriction E x).torsor
    (pointRestriction Q x).torsor
  natural : ∀ {x y : ReductionPoint X} (f : x ⟶ y),
    (app y).toAlgHom.comp (transportedMap (𝟙 E) f).toAlgHom =
      (transportedMap (𝟙 Q) f).toAlgHom.comp (app x).toAlgHom

/-- **Local systems are pushed along families of homomorphisms.** -/
theorem exists_pushMap [IsAlgClosed k] (R : CommAlgCat.{u} k) (χ : HomFamily k H' H R)
    (Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ parameters R))
    (c : Q.ConnectionAlongFst) :
    ∃ (P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ parameters R))
      (d : P.ConnectionAlongFst), Nonempty (PushMap ⟨⟨R, P⟩, d⟩ ⟨⟨R, Q⟩, c⟩ χ (𝟙 R)) := by
  let S' := Functor.prod' ((Functor.const (ReductionPoint X)).obj
    (⟨⟨R, Q⟩, c⟩ : LocalSystemPoint X ((Spec (.of H')).asOver (Spec (.of k)))))
      (𝟭 (ReductionPoint X)) ⋙ connectionTorsors k H' X
  let χ' : ∀ x, HomFamily k H' H (S'.obj x).base := fun x =>
    χ.restrict (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] x.1.obj)
  have hχ : ∀ {x y : ReductionPoint X} (f : x ⟶ y) {T : Type u} [CommRing T] [Algebra k T]
      (δ : (S'.obj y).base →ₐ[k] T) g,
      (χ' y).hom δ g = (χ' x).hom (δ.comp (S'.map f).base.hom) g := fun f T _ _ δ g =>
    congrArg (fun z : R →ₐ[k] T => χ.hom z g) (AlgHom.ext fun b => congrArg δ (by
      change b ⊗ₜ[k] 1 = Algebra.TensorProduct.map (AlgHom.id k R) f.1.hom.hom (b ⊗ₜ[k] 1)
      simp))
  obtain ⟨⟨⟨R', P⟩, d⟩, hA, η, hη⟩ := exists_connectionTorsors_iso R (pushedFunctor S' χ' hχ)
    (pushedFunctor_comp_forget S' χ' hχ)
  obtain rfl : R' = R := hA
  refine ⟨P, d, ⟨⟨fun x => (toPushedTorsor _ (χ' x)).compHom (η.hom.app x).map fun b => ?_,
    fun {x y} f => ?_⟩⟩⟩
  · have h : (η.hom.app x).base = 𝟙 _ := hη x
    change Algebra.TensorProduct.map (AlgHom.id k R') (AlgHom.id k x.1.obj) b =
      (η.hom.app x).base.hom b
    rw [h, Algebra.TensorProduct.map_id]
    rfl
  · have h := congrArg (fun m : (connectionTorsors k H X).obj (⟨⟨R', P⟩, d⟩, x) ⟶
      (pushedFunctor S' χ' hχ).obj y => m.map.toAlgHom) (η.hom.naturality f)
    exact AlgHom.ext fun a =>
      (congrArg (toPushedTorsor _ (χ' y)).toAlgHom (DFunLike.congr_fun h a)).trans
        (DFunLike.congr_fun (toPushedTorsor_comp S' χ' hχ f) ((η.hom.app x).map.toAlgHom a))

omit [Algebra.FiniteType k H] [Algebra.FiniteType k H'] in
/-- **Maps into a pushed local system** are maps along the family of homomorphisms. -/
theorem PushMap.exists_hom {R : CommAlgCat.{u} k} {χ : HomFamily k H' H R}
    {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) (X ⊗ parameters R)}
    {d : P.ConnectionAlongFst}
    {Q : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) (X ⊗ parameters R)}
    {c : Q.ConnectionAlongFst} (r : PushMap ⟨⟨R, P⟩, d⟩ ⟨⟨R, Q⟩, c⟩ χ (𝟙 R))
    {E₀ : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    {g : E₀.toBunPoint.algebra ⟶ R} (v : PushMap E₀ ⟨⟨R, Q⟩, c⟩ χ g) :
    ∃ m : E₀ ⟶ ⟨⟨R, P⟩, d⟩, m.toBunHom.map = g ∧ ∀ x : ReductionPoint X,
      (r.app x).toAlgHom.comp (transportedMap m (𝟙 x)).toAlgHom = (v.app x).toAlgHom := by
  have hid : ∀ (x : ReductionPoint X) (b : R ⊗[k] x.1.obj),
      Algebra.TensorProduct.map (𝟙 R : R ⟶ R).hom (AlgHom.id k x.1.obj) b = b := fun x b =>
    DFunLike.congr_fun (Algebra.TensorProduct.map_id (R := k) (S := k) (A := R) (B := x.1.obj)) b
  choose θ hθ hu using fun x => (r.app x).existsUnique_lift (hid x) (v.app x)
  have hθ' : IsNaturalFamily (A := E₀) (A' := ⟨⟨R, P⟩, d⟩) g θ := fun x y f => by
    let ψ := Algebra.TensorProduct.map g.hom f.1.hom.hom
    have hψ₁ : ∀ b, ψ b = Algebra.TensorProduct.map g.hom (AlgHom.id k y.1.obj)
        (Algebra.TensorProduct.map (𝟙 E₀ : E₀ ⟶ E₀).toBunHom.map.hom f.1.hom.hom b) :=
      DFunLike.congr_fun (Algebra.TensorProduct.ext' (g := ψ) (h := (Algebra.TensorProduct.map g.hom
        (AlgHom.id k y.1.obj)).comp (Algebra.TensorProduct.map
          (𝟙 E₀ : E₀ ⟶ E₀).toBunHom.map.hom f.1.hom.hom)) fun _ _ => rfl)
    have hψ₂ : ∀ b, ψ b = Algebra.TensorProduct.map
        (𝟙 (⟨⟨R, P⟩, d⟩ : LocalSystemPoint X _) : _ ⟶ _).toBunHom.map.hom f.1.hom.hom
          (Algebra.TensorProduct.map g.hom (AlgHom.id k x.1.obj) b) :=
      DFunLike.congr_fun (Algebra.TensorProduct.ext' (g := ψ) (h := (Algebra.TensorProduct.map
        (𝟙 (⟨⟨R, P⟩, d⟩ : LocalSystemPoint X _) : _ ⟶ _).toBunHom.map.hom f.1.hom.hom).comp
          (Algebra.TensorProduct.map g.hom (AlgHom.id k x.1.obj))) fun _ _ => rfl)
    let h₁ := (θ y).comp (transportedMap (𝟙 E₀) f) hψ₁
    let h₂ := (transportedMap (𝟙 (⟨⟨R, P⟩, d⟩ : LocalSystemPoint X _)) f).comp (θ x) hψ₂
    have e : (r.app y).toAlgHom.comp h₁.toAlgHom = (r.app y).toAlgHom.comp h₂.toAlgHom :=
      AlgHom.ext fun a => by
        have e₁ := DFunLike.congr_fun (hθ y) ((transportedMap (𝟙 E₀) f).toAlgHom a)
        have e₂ := DFunLike.congr_fun (v.natural f) a
        have e₃ := DFunLike.congr_fun (r.natural f) ((θ x).toAlgHom a)
        have e₄ := congrArg (transportedMap (𝟙 (⟨⟨R, Q⟩, c⟩ : LocalSystemPoint X _)) f).toAlgHom
          (DFunLike.congr_fun (hθ x) a)
        exact e₁.trans (e₂.trans (e₄.symm.trans e₃.symm))
    exact congrArg AffineTorsor.Hom.toAlgHom (((r.app y).existsUnique_lift (hid y)
      ((r.app y).compHom h₂ (ψ' := ψ) fun b => (hid y _).symm)).unique e rfl)
  obtain ⟨m, hm, hmx⟩ := hθ'.exists_hom
  exact ⟨m, hm, fun x => by rw [hmx x]; exact hθ x⟩

end LanglandsStatement

end
