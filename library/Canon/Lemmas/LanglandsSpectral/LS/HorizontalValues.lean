import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Functions
import Canon.Lemmas.LanglandsSpectral.LS.ConstantScalarsSections
import Canon.Lemmas.LanglandsSpectral.LS.OrbitEquations
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.Derivative
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.IsoTransport
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpReduction

/-!
# Values of a coadjoint section at points of the torsor

A section of the coadjoint bundle of a torsor has at each point of the torsor with values in an
algebra `B` a linear form on the Lie algebra with values in `B`.  Translating the point translates
the form, and for a torsor with connection a horizontal section takes the same value at a point
and at the point carried along the connection.

## Main definitions

* `LanglandsSpectral.evalPoint`: the functions on the torsor evaluated at a point.
* `LanglandsSpectral.pointValue`: the value at a point.

## Main results

* `LanglandsSpectral.pointValue_act`: equivariance.
* `LanglandsSpectral.pointValue_pointAlong`: horizontality.
* `LanglandsSpectral.lift_pointValue_eq_zero`: nilpotency at points.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  TopologicalSpace HopfAlgebra ClassicalLanglands WithConv
  AlgebraicGeometry.Scheme.diagonalNeighbourhood
open scoped TensorProduct

namespace LanglandsSpectral

section Along

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {Y N T : Over S} {P : SchemeTorsor G Y}
  {q₂ q₁ : N ⟶ Y}

/-- Carrying a point back along an identification gives the point. -/
theorem lift_comp_inv_pullbackFst (e : P.pullback q₂ ≅ P.pullback q₁) (c : T ⟶ N) (p : T ⟶ P.tot)
    (hp : p ≫ P.proj = c ≫ q₂) :
    (P.isPullback_pullbackFst q₁).lift (SchemeTorsor.pointAlong e c p hp) c
        (SchemeTorsor.pointAlong_proj e c p hp) ≫ e.inv.hom ≫ P.pullbackFst q₂ = p := by
  have hl : (P.isPullback_pullbackFst q₁).lift (SchemeTorsor.pointAlong e c p hp) c
      (SchemeTorsor.pointAlong_proj e c p hp) =
        (P.isPullback_pullbackFst q₂).lift p c hp ≫ e.hom.hom := by
    apply (P.isPullback_pullbackFst q₁).hom_ext
    · rw [IsPullback.lift_fst, SchemeTorsor.pointAlong, Category.assoc]
    · rw [IsPullback.lift_snd, Category.assoc, SchemeTorsor.Hom.hom_proj, IsPullback.lift_snd]
  rw [hl, Category.assoc, ← Category.assoc e.hom.hom, ← SchemeTorsor.comp_hom, e.hom_inv_id,
    SchemeTorsor.id_hom, Category.id_comp, IsPullback.lift_fst]

/-- A point and the point carried along a connection come from one point of the inverse image. -/
theorem exists_point_transport {X Z : Over S} [IsSeparated X.hom] {P : SchemeTorsor G (X ⊗ Z)}
    (C : P.ConnectionAlongFst) (c : T ⟶ firstOver X ⊗ Z) (p : T ⟶ P.tot)
    (hp : p ≫ P.proj = c ≫ firstSnd X ▷ Z) :
    ∃ q : T ⟶ (P.pullback (firstFst X ▷ Z)).tot, q ≫ C.transport.hom = p ∧
      q ≫ (SchemeTorsor.MapOver.ofPullback P (firstFst X ▷ Z)).hom =
        SchemeTorsor.pointAlong C.iso c p hp := by
  refine ⟨_, ?_, IsPullback.lift_fst (P.isPullback_pullbackFst (firstFst X ▷ Z))
    (SchemeTorsor.pointAlong C.iso c p hp) c (SchemeTorsor.pointAlong_proj C.iso c p hp)⟩
  have h : C.transport.hom = C.iso.inv.hom ≫ P.pullbackFst (firstSnd X ▷ Z) := rfl
  rw [h]
  exact lift_comp_inv_pullbackFst C.iso c p hp

end Along

variable {k : Type u} [Field k]

section Translate

variable {H : Type u} [CommRing H] [Bialgebra k H] {V : Type u} [AddCommGroup V] [Module k V]
  (ρ : RightComodule k H V) {B : Type u} [CommRing B] [Algebra k B] (χ : V →ₗ[k] B)

/-- Translating a linear map twice is translating it by the product. -/
theorem lift_coact_mul (g₁ g₂ : WithConv (H →ₐ[k] B)) (v : V) :
    TensorProduct.lift ((LinearMap.mul k B).compl₁₂ χ (g₁ * g₂).ofConv.toLinearMap) (ρ.coact v) =
      TensorProduct.lift ((LinearMap.mul k B).compl₁₂
        (TensorProduct.lift ((LinearMap.mul k B).compl₁₂ χ g₁.ofConv.toLinearMap) ∘ₗ ρ.coact)
        g₂.ofConv.toLinearMap) (ρ.coact v) := by
  let Λ : V ⊗[k] (H ⊗[k] H) →ₗ[k] B := TensorProduct.lift
    ((LinearMap.mul k B).compl₁₂ χ (TensorProduct.lift
      ((LinearMap.mul k B).compl₁₂ g₁.ofConv.toLinearMap g₂.ofConv.toLinearMap)))
  have h1 : ∀ z : V ⊗[k] H,
      TensorProduct.lift ((LinearMap.mul k B).compl₁₂ χ (g₁ * g₂).ofConv.toLinearMap) z =
        Λ ((Coalgebra.comul (R := k) (A := H)).lTensor _ z) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      simp only [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply,
        LinearMap.mul_apply', LinearMap.lTensor_tmul, Λ, AlgHom.convMul_apply]
      congr 1
  have h2 : ∀ z : V ⊗[k] H, Λ (TensorProduct.assoc k _ H H (ρ.coact.rTensor H z)) =
      TensorProduct.lift ((LinearMap.mul k B).compl₁₂
        (TensorProduct.lift ((LinearMap.mul k B).compl₁₂ χ g₁.ofConv.toLinearMap) ∘ₗ ρ.coact)
          g₂.ofConv.toLinearMap) z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      simp only [LinearMap.rTensor_tmul, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
        AlgHom.toLinearMap_apply, LinearMap.mul_apply', LinearMap.comp_apply]
      induction ρ.coact a using TensorProduct.induction_on with
      | zero => simp
      | add a a' ha hb => simp only [TensorProduct.add_tmul, map_add, add_mul, ha, hb]
      | tmul a a' => simp [Λ, mul_assoc]
  rw [h1, ← h2]
  exact congrArg Λ (ρ.assoc_rTensor_coact v).symm

/-- Translating a linear map by the unit does nothing. -/
theorem lift_coact_one (v : V) :
    TensorProduct.lift ((LinearMap.mul k B).compl₁₂ χ
      (1 : WithConv (H →ₐ[k] B)).ofConv.toLinearMap) (ρ.coact v) = χ v := by
  have h : ∀ z : V ⊗[k] H, TensorProduct.lift ((LinearMap.mul k B).compl₁₂ χ
      (1 : WithConv (H →ₐ[k] B)).ofConv.toLinearMap) z =
        χ (TensorProduct.rid k _ ((Coalgebra.counit (R := k) (A := H)).lTensor _ z)) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => simp [AlgHom.convOne_apply, Algebra.smul_def, mul_comm]
  rw [h]
  exact congrArg χ (ρ.rid_lTensor_counit_coact v)

end Translate

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Y : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
  {B : Type u} [CommRing B] [Algebra k B]

omit [Algebra.FiniteType k H] in
/-- The structure map of a point of the torsor. -/
theorem left_comp_proj_hom (p : (Spec (.of B)).asOver (Spec (.of k)) ⟶ P.tot) :
    p.left ≫ P.proj.left ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap k B)) :=
  (congrArg (p.left ≫ ·) (Over.w P.proj)).trans (Over.w p)

/-- The functions on the torsor evaluated at a point with values in an algebra. -/
def evalPoint (p : (Spec (.of B)).asOver (Spec (.of k)) ⟶ P.tot) :
    totalSections Y.hom P.proj.left ⊤ →ₐ[k] B :=
  BunG.specPullback p.left (left_comp_proj_hom p) le_top

omit [Algebra.FiniteType k H] in
/-- Evaluation is natural in the algebra. -/
theorem evalPoint_comp {B' : Type u} [CommRing B'] [Algebra k B'] (φ : B →ₐ[k] B')
    (p : (Spec (.of B)).asOver (Spec (.of k)) ⟶ P.tot)
    (a : totalSections Y.hom P.proj.left ⊤) :
    evalPoint (algHomEquivSpec φ ≫ p) a = φ (evalPoint p a) :=
  BunG.specPullback_comp φ (h := rfl) a

omit [Algebra.FiniteType k H] in
/-- Evaluation along a map out of the spectrum that factors through a point. -/
theorem specPullback_eq_evalPoint {Z : Scheme.{u}} {z : Z ⟶ Spec (.of k)} {W : Z.Opens}
    (g : Spec (.of B) ⟶ Z) {hg : g ≫ z = Spec.map (CommRingCat.ofHom (algebraMap k B))}
    {e : ⊤ ≤ g ⁻¹ᵁ W} {f : Z ⟶ P.tot.left} {hf : f ≫ P.proj.left ≫ Y.hom = z}
    {e' : W ≤ f ⁻¹ᵁ (P.proj.left ⁻¹ᵁ ⊤)} {p : (Spec (.of B)).asOver (Spec (.of k)) ⟶ P.tot}
    (hp : g ≫ f = p.left) (a : totalSections Y.hom P.proj.left ⊤) :
    BunG.specPullback g hg e (overMap f hf e' a) = evalPoint p a := by
  rw [BunG.specPullback_overMap]
  have key : ∀ (g₁ g₂ : Spec (.of B) ⟶ P.tot.left) (_ : g₁ = g₂) {h₁ h₂ e₁ e₂},
      BunG.specPullback (z := P.proj.left ≫ Y.hom) (W := P.proj.left ⁻¹ᵁ ⊤) g₁ h₁ e₁ a =
        BunG.specPullback g₂ h₂ e₂ a := by
    intro g₁ g₂ h h₁ h₂ e₁ e₂
    subst h
    rfl
  exact key _ _ hp

variable (s : totalSections Y.hom P.proj.left ⊤ ⊗[k] coadjointComodule k H)

/-- The value of a coadjoint vector with coefficients in the functions on the torsor at a point of
the torsor with values in an algebra. -/
def pointValue (p : (Spec (.of B)).asOver (Spec (.of k)) ⟶ P.tot) :
    PointDerivation k H →ₗ[k] B :=
  (evalPoint p).toLinearMap ∘ₗ coadjointValue s

variable {s}

/-- The value at a point, evaluated. -/
theorem pointValue_apply (p : (Spec (.of B)).asOver (Spec (.of k)) ⟶ P.tot)
    (η : PointDerivation k H) : pointValue s p η = evalPoint p (coadjointValue s η) :=
  rfl

/-- The value is natural in the algebra. -/
theorem pointValue_comp {B' : Type u} [CommRing B'] [Algebra k B'] (φ : B →ₐ[k] B')
    (p : (Spec (.of B)).asOver (Spec (.of k)) ⟶ P.tot) (η : PointDerivation k H) :
    pointValue s (algHomEquivSpec φ ≫ p) η = φ (pointValue s p η) :=
  evalPoint_comp φ p _

omit [Algebra.FiniteType k H] in
/-- A point of the torsor and a point of the group make a point of their product over the
base. -/
theorem exists_pair (p : (Spec (.of B)).asOver (Spec (.of k)) ⟶ P.tot) (g : H →ₐ[k] B) :
    ∃ w : Spec (CommRingCat.of B) ⟶ Limits.pullback (P.proj.left ≫ Y.hom)
        (Spec.map (CommRingCat.ofHom (algebraMap k H))),
      w ≫ Limits.pullback.fst _ _ = p.left ∧
      w ≫ Limits.pullback.snd _ _ = Spec.map (CommRingCat.ofHom g.toRingHom) ∧
      w ≫ P.schemeAct = (lift p (algHomEquivSpec g) ≫ P.act).left := by
  refine ⟨Limits.pullback.lift p.left (algHomEquivSpec g).left
    ((left_comp_proj_hom p).trans (Over.w (algHomEquivSpec g)).symm),
    Limits.pullback.lift_fst _ _ _, Limits.pullback.lift_snd _ _ _, ?_⟩
  rw [Over.comp_left, SchemeTorsor.schemeAct]
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ P.act.left) ?_)
  refine Limits.pullback.hom_ext ?_ ?_
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Limits.pullback.lift_fst _ _ _)).trans
      ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (Limits.pullback.lift_fst _ _ _)))).trans
        (congrArg CommaMorphism.left (lift_fst p (algHomEquivSpec g))).symm
  · exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Limits.pullback.lift_snd _ _ _)).trans
      ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (Limits.pullback.lift_snd _ _ _)))).trans
        (congrArg CommaMorphism.left (lift_snd p (algHomEquivSpec g))).symm

omit [HopfAlgebra k H] [Algebra.FiniteType k H] in
/-- Functions on a spectrum pulled back to another one through a scheme. -/
theorem specPullback_overMap_toSpecSections [Algebra k H] {Z : Scheme.{u}}
    {z : Z ⟶ Spec (.of k)} {W : Z.Opens} {f : Z ⟶ Spec (.of H)}
    {hf : f ≫ Spec.map (CommRingCat.ofHom (algebraMap k H)) = z} {e : W ≤ f ⁻¹ᵁ ⊤}
    {w : Spec (.of B) ⟶ Z} {hw : w ≫ z = Spec.map (CommRingCat.ofHom (algebraMap k B))}
    {e' : ⊤ ≤ w ⁻¹ᵁ W} (g : H →ₐ[k] B)
    (hg : w ≫ f = Spec.map (CommRingCat.ofHom g.toRingHom)) (b : H) :
    BunG.specPullback w hw e' (overMap f hf e (toSpecSections H b)) = g b :=
  (BunG.specPullback_overMap _).trans (BunG.specPullback_toSpecSections g hg b)

/-- The value at a point is the translate by the inverse of the value at the translated point. -/
theorem pointValue_eq_lift_act
    (hs : s ∈ equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj
      (coadjointComodule k H) ⊤)
    (p q : (Spec (.of B)).asOver (Spec (.of k)) ⟶ P.tot) (g : H →ₐ[k] B)
    {w : Spec (CommRingCat.of B) ⟶ Limits.pullback (P.proj.left ≫ Y.hom)
      (Spec.map (CommRingCat.ofHom (algebraMap k H)))}
    (hfst : w ≫ Limits.pullback.fst _ _ = p.left)
    (hsnd : w ≫ Limits.pullback.snd _ _ = Spec.map (CommRingCat.ofHom g.toRingHom))
    (hact : w ≫ P.schemeAct = q.left) (η : PointDerivation k H) :
    pointValue s p η = TensorProduct.lift ((LinearMap.mul k B).compl₁₂
      (pointValue s q) (g.comp (antipodeAlgHom k H)).toLinearMap)
      (show PointDerivation k H ⊗[k] H from
        (adjointComodule k H).toRightComodule.coact η) := by
  let ev : productSections (H := H) Y.hom P.proj.left ⊤ →ₐ[k] B :=
    BunG.specPullback w ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ P.proj.left ≫ Y.hom) hfst).trans (left_comp_proj_hom p))) le_top
  have hproj : ∀ a, ev (projMap (H := H) Y.hom P.proj.left ⊤ a) = evalPoint p a :=
    fun a => specPullback_eq_evalPoint w hfst a
  have hq : ∀ a, ev (actMap Y.hom P.proj.left P.schemeAct P.schemeAct_proj ⊤ a) =
      evalPoint q a := fun a => specPullback_eq_evalPoint w hact a
  have hgrp : ∀ b, ev (groupMap Y.hom P.proj.left ⊤ b) = g b := fun b =>
    specPullback_overMap_toSpecSections (hf := Limits.pullback.condition.symm) g hsnd b
  refine (((congrArg ev (coadjointValue_rTensor _ s η)).trans (hproj _)).symm.trans
    ((congrArg (fun z => ev (coadjointValue z η)) hs).trans ?_))
  rw [coadjointValue_actTwist]
  have key : ∀ z : PointDerivation k H ⊗[k] H, ev (LinearMap.mul' k _ (TensorProduct.map
      ((actMap Y.hom P.proj.left P.schemeAct P.schemeAct_proj ⊤).toLinearMap ∘ₗ coadjointValue s)
      ((groupMap Y.hom P.proj.left ⊤).toLinearMap ∘ₗ HopfAlgebra.antipode k) z)) =
      TensorProduct.lift ((LinearMap.mul k B).compl₁₂ (pointValue s q)
        (g.comp (antipodeAlgHom k H)).toLinearMap) z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      simp only [TensorProduct.map_tmul, LinearMap.mul'_apply, map_mul, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, hq, hgrp, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
        LinearMap.mul_apply']
      rfl
  exact key _

/-- **The value at a translate of a point is the translate of the value.** -/
theorem pointValue_act
    (hs : s ∈ equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj
      (coadjointComodule k H) ⊤)
    (p : (Spec (.of B)).asOver (Spec (.of k)) ⟶ P.tot) (g : WithConv (H →ₐ[k] B))
    (η : PointDerivation k H) :
    pointValue s (lift p (algHomEquivSpec g.ofConv) ≫ P.act) η =
      TensorProduct.lift ((LinearMap.mul k B).compl₁₂ (pointValue s p) g.ofConv.toLinearMap)
        (show PointDerivation k H ⊗[k] H from
          (adjointComodule k H).toRightComodule.coact η) := by
  have hγ : toConv (g.ofConv.comp (antipodeAlgHom k H)) * g = 1 := g.comp_antipode_mul
  have h : pointValue s p = TensorProduct.lift ((LinearMap.mul k B).compl₁₂
      (pointValue s (lift p (algHomEquivSpec g.ofConv) ≫ P.act))
      (toConv (g.ofConv.comp (antipodeAlgHom k H))).ofConv.toLinearMap) ∘ₗ
        (adjointComodule k H).toRightComodule.coact :=
    LinearMap.ext fun ξ => by
      obtain ⟨w, h₁, h₂, h₃⟩ := exists_pair p g.ofConv
      exact pointValue_eq_lift_act hs p _ g.ofConv h₁ h₂ h₃ ξ
  rw [h]
  exact ((lift_coact_mul _ _ _ g η).symm.trans
    (by rw [hγ]; exact lift_coact_one _ _ η)).symm

/-- The invariants vanish at the values of a nilpotent section. -/
theorem lift_pointValue_eq_zero [IsAlgClosed k] [CharZero k] (hs : IsNilpotentCoadjoint s)
    (p : (Spec (.of B)).asOver (Spec (.of k)) ⟶ P.tot) {n : ℕ} (hn : 0 < n)
    {f : SymmetricAlgebra k (PointDerivation k H)}
    (hf : f ∈ LinearMap.range (SymmetricAlgebra.ι k (PointDerivation k H)) ^ n)
    (hinv : ∀ g : WithConv (H →ₐ[k] k), adjointOnPolynomials g f = f) :
    SymmetricAlgebra.lift (pointValue s p) f = 0 := by
  have h : SymmetricAlgebra.lift (pointValue s p) =
      (evalPoint p).comp (SymmetricAlgebra.lift (coadjointValue s)) :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ => by simp [pointValue])
  rw [h, AlgHom.comp_apply, isNilpotentCoadjoint_iff_points.1 hs n hn f hf hinv, map_zero]

omit [Algebra.FiniteType k H] in
/-- A point of the torsor of an inverse image lies over the structure map. -/
theorem preimage_le {N : Over (Spec (CommRingCat.of k))}
    {Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) N}
    {g : N ⟶ Y} (m : SchemeTorsor.MapOver g Q P)
    (p : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Q.tot) {U : Y.left.Opens}
    (e : ⊤ ≤ (p ≫ m.hom).left ⁻¹ᵁ (P.proj.left ⁻¹ᵁ U)) :
    ⊤ ≤ p.left ⁻¹ᵁ (Q.proj.left ⁻¹ᵁ (g.left ⁻¹ᵁ U)) := by
  rw [← Scheme.Hom.comp_preimage Q.proj.left g.left,
    ← show m.hom.left ≫ P.proj.left = Q.proj.left ≫ g.left from
      congrArg CommaMorphism.left m.isPullback.w, Scheme.Hom.comp_preimage]
  exact e

/-- The value of the inverse image of a section at a point is the value at the image. -/
theorem value_pullSection {N : Over (Spec (CommRingCat.of k))}
    {Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) N}
    {g : N ⟶ Y} (m : SchemeTorsor.MapOver g Q P) {U : Y.left.Opens}
    (σ : Γ(P.associatedBundle (coadjointComodule k H), U))
    (p : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Q.tot)
    (e : ⊤ ≤ (p ≫ m.hom).left ⁻¹ᵁ (P.proj.left ⁻¹ᵁ U)) (η : PointDerivation k H) :
    BunG.specPullback p.left (left_comp_proj_hom p) (preimage_le m p e)
        (coadjointValue (show equivariantSections _ Q.proj.left Q.schemeAct Q.schemeAct_proj
          (coadjointComodule k H) (g.left ⁻¹ᵁ U) from
            SchemeTorsor.pullSection m (coadjointComodule k H) σ).1 η) =
      BunG.specPullback (p ≫ m.hom).left (left_comp_proj_hom (p ≫ m.hom)) e
        (coadjointValue (show equivariantSections _ P.proj.left P.schemeAct P.schemeAct_proj
          (coadjointComodule k H) U from σ).1 η) :=
  (congrArg (BunG.specPullback p.left _ _) (coadjointValue_rTensor _ _ η)).trans
    (BunG.specPullback_overMap _)

/-- The value of a restricted section at a point. -/
theorem value_map {U U' : Y.left.Opens} (h : U' ≤ U)
    (σ : Γ(P.associatedBundle (coadjointComodule k H), U))
    (p : (Spec (.of B)).asOver (Spec (.of k)) ⟶ P.tot)
    (e : ⊤ ≤ p.left ⁻¹ᵁ (P.proj.left ⁻¹ᵁ U')) (η : PointDerivation k H) :
    BunG.specPullback p.left (left_comp_proj_hom p) e
        (coadjointValue (show equivariantSections _ P.proj.left P.schemeAct P.schemeAct_proj
          (coadjointComodule k H) U' from
            (P.associatedBundle (coadjointComodule k H)).presheaf.map (homOfLE h).op σ).1 η) =
      BunG.specPullback p.left (left_comp_proj_hom p)
        (e.trans ((Opens.map p.left.base).map ((Opens.map P.proj.left.base).map (homOfLE h))).le)
        (coadjointValue (show equivariantSections _ P.proj.left P.schemeAct P.schemeAct_proj
          (coadjointComodule k H) U from σ).1 η) := by
  refine (congrArg (BunG.specPullback p.left _ _) (coadjointValue_rTensor _ _ η)).trans ?_
  refine (BunG.specPullback_overMap _).trans ?_
  congr 1

end LanglandsSpectral

namespace LanglandsSpectral

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom]
  (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
  (s : A.horizontalSections (coadjointComodule k H))

/-- The coadjoint vector on the torsor of a horizontal section. -/
abbrev horizontalVector : totalSections
      (X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)).hom
      A.toBunPoint.torsor.proj.left ⊤ ⊗[k] coadjointComodule k H :=
  (show equivariantSections _ A.toBunPoint.torsor.proj.left A.toBunPoint.torsor.schemeAct
    A.toBunPoint.torsor.schemeAct_proj (coadjointComodule k H) _ from s.1).1

open AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst in
omit A s [SmoothOfRelativeDimension 1 X.hom] in
/-- A section with vanishing covariant derivative has the same value at a point and at the point
carried along the connection. -/
theorem pointValue_pointAlong_of_eq_zero {S : Over (Spec (CommRingCat.of k))}
    {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
    (C : P.ConnectionAlongFst) {R : CommRingCat.{u}} (sR : S.left ⟶ Spec R)
    (σ : ((ConnectionAlongFst.scalars sR).obj
      (P.associatedBundle (coadjointComodule k H))).obj.obj (op ⊤))
    (hσ : ((C.covariantDerivative sR (coadjointComodule k H)).hom.app (op ⊤)).hom σ = 0)
    {B : Type u} [CommRing B] [Algebra k B]
    (c : (Spec (.of B)).asOver (Spec (.of k)) ⟶ firstOver X ⊗ S)
    (p : (Spec (.of B)).asOver (Spec (.of k)) ⟶ P.tot)
    (hp : p ≫ P.proj = c ≫ firstSnd X ▷ S) :
    pointValue (show equivariantSections _ P.proj.left P.schemeAct P.schemeAct_proj
        (coadjointComodule k H) _ from ofConstantScalars σ).1 (pointAlong C.iso c p hp) =
      pointValue (show equivariantSections _ P.proj.left P.schemeAct P.schemeAct_proj
        (coadjointComodule k H) _ from ofConstantScalars σ).1 p := by
  let V := coadjointComodule k H
  let τ : Γ(P.associatedBundle V, ⊤) := ofConstantScalars σ
  have h0 : C.derivativeApp sR V ⊤ τ = 0 :=
    (congrArg ((ConnectionAlongFst.formsIso P sR V).inv.hom.app (op ⊤)).hom hσ).trans
      (map_zero _)
  have h1 := C.formValue_derivativeApp sR V (U := ⊤) τ
  rw [h0, map_zero] at h1
  have h2 := sub_eq_zero.1 h1.symm
  obtain ⟨p₀, hp₀, hp₁⟩ := exists_point_transport C c p hp
  refine LinearMap.ext fun η => ?_
  have h3 := congrArg (fun z : Γ((P.pullback (firstFst X ▷ S)).associatedBundle V,
      (firstFst X ▷ S).left ⁻¹ᵁ ⊤) => BunG.specPullback p₀.left (left_comp_proj_hom p₀)
        (preimage_le (MapOver.ofPullback P (firstFst X ▷ S)) p₀ le_top)
        (coadjointValue (show equivariantSections _ (P.pullback (firstFst X ▷ S)).proj.left
          (P.pullback (firstFst X ▷ S)).schemeAct (P.pullback (firstFst X ▷ S)).schemeAct_proj V
          ((firstFst X ▷ S).left ⁻¹ᵁ ⊤) from z).1 η)) h2
  refine Eq.trans ?_ (h3.symm.trans ?_)
  · rw [← hp₁]
    exact (value_pullSection _ τ p₀ le_top η).symm
  · conv_rhs => rw [← hp₀]
    exact (value_map (preimage_firstSnd_whisker ⊤) (SchemeTorsor.pullSection C.transport V τ) p₀
      _ η).trans (value_pullSection C.transport τ p₀ le_top η)

/-- **A horizontal section has the same value at a point and at the point carried along the
connection.** -/
theorem pointValue_pointAlong {B : Type u} [CommRing B] [Algebra k B]
    (c : (Spec (.of B)).asOver (Spec (.of k)) ⟶
      firstOver X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra))
    (p : (Spec (.of B)).asOver (Spec (.of k)) ⟶ A.toBunPoint.torsor.tot)
    (hp : p ≫ A.toBunPoint.torsor.proj = c ≫ firstSnd X ▷ _) :
    pointValue (horizontalVector A s)
        (SchemeTorsor.pointAlong A.connection.iso c p hp) =
      pointValue (horizontalVector A s) p :=
  pointValue_pointAlong_of_eq_zero A.connection (R := CommRingCat.of A.toBunPoint.algebra) (𝟙 _)
    s.1 s.2 c p hp

end LanglandsSpectral
