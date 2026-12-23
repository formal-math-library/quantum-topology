import Canon.Lemmas.FoundationalLemmas.Isocrystal.Groups
import Canon.Lemmas.FoundationalLemmas.Isocrystal.KottwitzSet
import Canon.Lemmas.FoundationalLemmas.Isocrystal.TrivialStructure

/-!
# Representations as maps to `GL_V`, and `G`-isocrystals for `G = GL_V`

A representation is the same as a morphism of group functors to `GL_V`.  For `G = GL_V` every
semilinear bijection of `L ⊗ V` is the Frobenius on the standard representation of exactly one
`b σ`, and two of them are isomorphic exactly when the elements are `σ`-conjugate.
-/

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory TensorProduct
open scoped Isocrystal

namespace FoundationalLemmas.Isocrystal

section Representation

variable {F : Type} [Field F] {G : CommAlgCat.{0} F ⥤ GrpCat.{0}} {V : Type} [AddCommGroup V]
  [Module F V]

/-- Base change of an endomorphism along `f` takes `1 ⊗ v` to the image of its value there. -/
theorem baseChangeAlgHom_one_tmul {R S : CommAlgCat.{0} F} (f : R ⟶ S)
    (e : Module.End R (R ⊗[F] V)) (v : V) :
    Module.End.baseChangeAlgHom f.hom e (1 ⊗ₜ v) =
      f.hom.toLinearMap.rTensor V (e (1 ⊗ₜ v)) := by
  simp only [Module.End.baseChangeAlgHom, MonoidHom.coe_mk, OneHom.coe_mk,
    LinearMap.liftBaseChange_tmul, one_smul]
  rfl

/-- Two linear maps out of `R ⊗ V` that agree on every `1 ⊗ v` are equal. -/
theorem end_ext {R : CommAlgCat.{0} F} {e e' : Module.End R (R ⊗[F] V)}
    (h : ∀ v : V, e (1 ⊗ₜ v) = e' (1 ⊗ₜ v)) : e = e' := by
  ext v
  exact h v

/-- The morphism of group functors `G ⟶ GL_V` of a representation. -/
def toGeneralLinear (ρ : AlgebraicGroup.Representation G V) :
    G ⟶ Module.generalLinearGroupFunctor F V where
  app R := GrpCat.ofHom (ρ.act R)
  naturality R S f := GrpCat.hom_ext <| MonoidHom.ext fun g => Units.ext <| end_ext fun v => by
    change (ρ.act S ((G.map f).hom g)).1 (1 ⊗ₜ v) =
      Module.End.baseChangeAlgHom f.hom (ρ.act R g).1 (1 ⊗ₜ v)
    rw [baseChangeAlgHom_one_tmul, ← ρ.natural f g (1 ⊗ₜ v), LinearMap.rTensor_tmul,
      AlgHom.toLinearMap_apply, map_one]

/-- The representation of a morphism of group functors `G ⟶ GL_V`. -/
def ofGeneralLinear (η : G ⟶ Module.generalLinearGroupFunctor F V) :
    AlgebraicGroup.Representation G V where
  act R := (η.app R).hom
  natural {R S} f g x := by
    have h := congrArg (fun φ : G.obj R ⟶ (Module.generalLinearGroupFunctor F V).obj S => φ.hom g)
      (η.naturality f)
    exact (congrArg (fun e : LinearMap.GeneralLinearGroup S (S ⊗[F] V) =>
      e.1 (f.hom.toLinearMap.rTensor V x)) h).trans
        ((standard F V).natural f ((η.app R).hom g) x)

/-- A representation of `G` on `V` is the same as a morphism of group functors `G ⟶ GL_V`. -/
def representationEquiv :
    AlgebraicGroup.Representation G V ≃ (G ⟶ Module.generalLinearGroupFunctor F V) where
  toFun := toGeneralLinear
  invFun := ofGeneralLinear
  left_inv _ := rfl
  right_inv _ := rfl

end Representation

section GeneralLinear

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]

variable {V : Type} [AddCommGroup V] [Module (FixedField p k) V] [FiniteDimensional (FixedField p k)
    V]

/-- On the standard representation `b σ` takes `1 ⊗ v` to `b (1 ⊗ v)`. -/
theorem frob_ofElement_standard (b : (Module.generalLinearGroupFunctor (FixedField p k) V).obj
    (fieldL p k)) (v : V) :
    (WittVector.GIsocrystal.ofElement b).frob (standard (FixedField p k) V) (1 ⊗ₜ v) =
      (show LinearMap.GeneralLinearGroup K(p, k) (K(p, k) ⊗[(FixedField p k)] V) from b).1 (1 ⊗ₜ v)
        := by
  change (show LinearMap.GeneralLinearGroup K(p, k) (K(p, k) ⊗[(FixedField p k)] V) from b).1
    (φ(p, k) 1 ⊗ₜ v) = _
  rw [map_one]

/-- Every semilinear bijection of `L ⊗ V` is the Frobenius on the standard representation of
`b σ` for exactly one `b ∈ GL_V(L)`. -/
theorem existsUnique_frob_standard (Φ' : (K(p, k) ⊗[(FixedField p k)] V) ≃ᶠˡ[p, k]
    (K(p, k) ⊗[(FixedField p k)] V)) :
    ∃! b : (Module.generalLinearGroupFunctor (FixedField p k) V).obj (fieldL p k),
      (WittVector.GIsocrystal.ofElement b).frob (standard (FixedField p k) V) = Φ' := by
  let b : LinearMap.GeneralLinearGroup K(p, k) (K(p, k) ⊗[(FixedField p k)] V) :=
    LinearMap.GeneralLinearGroup.ofLinearEquiv
      ((WittVector.FractionRing.frobeniusBaseChange p k V).symm.trans Φ')
  refine ⟨b, frob_ext fun v => ?_, fun b' hb' => ?_⟩
  · rw [frob_ofElement_standard]
    change Φ' ((WittVector.FractionRing.frobeniusBaseChange p k V).symm (1 ⊗ₜ v)) = _
    congr 1
    rw [LinearEquiv.symm_apply_eq]
    change _ = φ(p, k) 1 ⊗ₜ v
    rw [map_one]
  · refine Units.ext (end_ext (R := (fieldL p k)) fun v => ?_)
    have hb : (WittVector.FractionRing.frobeniusBaseChange p k V).symm (1 ⊗ₜ v) = 1 ⊗ₜ v := by
      rw [LinearEquiv.symm_apply_eq]
      change _ = φ(p, k) 1 ⊗ₜ v
      rw [map_one]
    rw [← frob_ofElement_standard b' v, hb']
    change _ = Φ' ((WittVector.FractionRing.frobeniusBaseChange p k V).symm (1 ⊗ₜ v))
    rw [hb]

/-- Two elements of `GL_V(L)` are `σ`-conjugate exactly when a linear bijection of `L ⊗ V`
carries one Frobenius on the standard representation to the other. -/
theorem kottwitzSet_mk_eq_iff_standard (b d :
    (Module.generalLinearGroupFunctor (FixedField p k) V).obj (fieldL p k)) :
    (Quot.mk _ b : WittVector.KottwitzSet p k (Module.generalLinearGroupFunctor (FixedField p k) V))
      = Quot.mk _ d ↔
      ∃ θ : (K(p, k) ⊗[(FixedField p k)] V) ≃ₗ[K(p, k)] (K(p, k) ⊗[(FixedField p k)] V), ∀ x,
        (WittVector.GIsocrystal.ofElement d).frob (standard (FixedField p k) V) (θ x) =
          θ ((WittVector.GIsocrystal.ofElement b).frob (standard (FixedField p k) V) x) := by
  constructor
  · intro h
    obtain ⟨g, rfl⟩ := kottwitzSet_mk_eq_iff.1 h
    exact ⟨LinearMap.GeneralLinearGroup.toLinearEquiv g, fun x =>
      frobeniusOfElement_conj b g (standard (FixedField p k) V) x⟩
  · rintro ⟨θ, hθ⟩
    let g : (Module.generalLinearGroupFunctor (FixedField p k) V).obj (fieldL p k) :=
        LinearMap.GeneralLinearGroup.ofLinearEquiv θ
    refine kottwitzSet_mk_eq_iff.2 ⟨g, (existsUnique_frob_standard _).unique rfl ?_⟩
    refine LinearEquiv.ext fun x => ?_
    obtain ⟨y, rfl⟩ := θ.surjective x
    exact (frobeniusOfElement_conj b g (standard (FixedField p k) V) y).trans (hθ y).symm

end GeneralLinear

end FoundationalLemmas.Isocrystal
