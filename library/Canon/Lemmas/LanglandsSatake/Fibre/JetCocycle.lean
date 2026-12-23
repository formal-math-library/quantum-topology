import Canon.Lemmas.LanglandsSatake.Fibre.JetActionClasses
import Canon.Lemmas.LanglandsSatake.Fibre.JetInvarianceClasses

/-!
# An invariance with the cocycle of an action is the identity on classes

For natural comparisons `lam : p^* B ≅ O ⊠ B` and `π^* C → C ⊠ O` along the projections of `J × A`,
coherent with products of maps and with associativity, an isomorphism `i : a^* B ≅ p^* B` with the
cocycle of an action gives a map `i ≫ lam : a^* B → O ⊠ B` with the law of an action.  The shear
`(g, x) ↦ (g, g • x)` of `J × A` carries the products `c ⊠ y` to `c · a^* y`, so every class of
`B` is in degree zero along `J` some `a^* y · i`.  Hence `a^* y · i = p^* y` for the classes of a
module of one parity.

## Main results

* `LanglandsSatake.AssociatorSystem.actionLaw_of_cocycle`: the law of an action.
* `LanglandsSatake.ExternalSystem.exists_degreeZero_preimage`: generation in degree zero.
* `LanglandsSatake.AssociatorSystem.actClasses_eq_of_cocycle`: invariance on classes.
-/

noncomputable section

universe w v v' u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LanglandsSatake

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M}
  [hc : ∀ {Q P W : V} (g : Q ⟶ P) (f : P ⟶ W) (h : Q ⟶ W) (e : g ≫ f = h) (X : M W),
    IsIso ((Φ.compMap g f h e).app X)]

namespace ExternalSystem

open PullbackSystem

variable (E : ExternalSystem Φ) {pt J A : V} {O : M pt} {pJ : J ⟶ pt} {pA : A ⟶ pt}
  {prA : (E.tensor.obj J).obj A ⟶ A} {prJ : (E.tensor.obj J).obj A ⟶ J}
  {pJA : (E.tensor.obj J).obj A ⟶ pt}
  (lam : Φ.pull prA ≅ (E.ext J A).obj ((Φ.pull pJ).obj O))
  [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {ι : (Φ.pull pJA).obj O ⟶ ((E.ext J A).obj ((Φ.pull pJ).obj O)).obj ((Φ.pull pA).obj O)}

omit hc in
/-- A product with one is a class moved along the projection. -/
theorem pointBox_one_eq_actClasses (hA : prA ≫ pA = pJA)
    (hlam : (Φ.compMap prA pA pJA hA).app O ≫ lam.hom.app ((Φ.pull pA).obj O) = ι) {B : M A}
    (y : ∀ n, Ext.{w} ((Φ.pull pA).obj O) B n) :
    E.pointBox ι (gradedOf (𝟙 ((Φ.pull pJ).obj O))) y =
      Φ.actClasses O prA pA pJA hA (gradedOf (lam.hom.app B)) y := by
  change gradedPre ι (gradedComp _ _) = gradedComp (gradedPre _ _) (gradedOf _)
  rw [gradedComp_gradedOf, gradedPre_gradedPost, gradedMap_naturality lam.hom y,
    gradedPre_gradedPre, gradedMap_gradedOf, gradedOf_gradedComp]
  refine congrArg₂ (fun a b => gradedPre a b) hlam.symm ?_
  exact (congrArg (fun g => gradedPre g _) (CategoryTheory.Functor.map_id _ _)).trans
    (gradedPre_id _)

variable (hJ : prJ ≫ pJ = pJA)
  (kap : Φ.pull prJ ⟶ (E.ext J A).flip.obj ((Φ.pull pA).obj O))
  (hkap : (Φ.compMap prJ pJ pJA hJ).app O ≫ kap.app ((Φ.pull pJ).obj O) = ι)

include hkap in
/-- A product is the product with one times the first class moved along the projection. -/
theorem pointBox_eq_gradedComp {B : M A}
    (a : ∀ n, Ext.{w} ((Φ.pull pJ).obj O) ((Φ.pull pJ).obj O) n)
    (v : ∀ n, Ext.{w} ((Φ.pull pA).obj O) B n) :
    E.pointBox ι a v = gradedComp
      (Φ.actClasses O prJ pJ pJA hJ (gradedOf (inv ((Φ.compMap prJ pJ pJA hJ).app O))) a)
      (E.pointBox ι (gradedOf (𝟙 _)) v) := by
  change gradedPre ι (gradedComp _ _) =
    gradedComp (gradedComp _ _) (gradedPre ι (gradedComp _ _))
  rw [gradedMap_gradedOf, CategoryTheory.Functor.map_id, gradedOf_gradedComp, gradedComp_gradedOf,
    gradedPost_gradedComp, gradedPre_gradedPre, gradedPre_gradedComp]
  simp only [← hkap, IsIso.inv_hom_id_assoc]
  rw [← gradedPre_gradedPre]
  refine congrArg (gradedPre _) ?_
  have hone : ∀ {X : M ((E.tensor.obj J).obj A)} (z : ∀ n, Ext.{w}
      (((E.ext J A).obj ((Φ.pull pJ).obj O)).obj ((Φ.pull pA).obj O)) X n),
      gradedPre (𝟙 (((E.ext J A).flip.obj ((Φ.pull pA).obj O)).obj ((Φ.pull pJ).obj O))) z = z :=
    fun z => gradedPre_id z
  rw [hone]
  refine Eq.trans ?_ (gradedPost_gradedComp (gradedMap (Φ.pull prJ) a)
    (kap.app ((Φ.pull pJ).obj O)) (gradedMap ((E.ext J A).obj ((Φ.pull pJ).obj O)) v))
  rw [gradedMap_naturality kap a, gradedPre_gradedComp]

include hkap in
/-- First classes moved along the projection multiply products. -/
theorem gradedComp_pointBox {B : M A}
    (a b : ∀ n, Ext.{w} ((Φ.pull pJ).obj O) ((Φ.pull pJ).obj O) n)
    (v : ∀ n, Ext.{w} ((Φ.pull pA).obj O) B n) :
    gradedComp
        (Φ.actClasses O prJ pJ pJA hJ (gradedOf (inv ((Φ.compMap prJ pJ pJA hJ).app O))) a)
        (E.pointBox ι b v) =
      E.pointBox ι (gradedComp a b) v := by
  rw [E.pointBox_eq_gradedComp hJ kap hkap b, E.pointBox_eq_gradedComp hJ kap hkap
    (gradedComp a b), ← gradedComp_assoc]
  refine congrArg (fun z => gradedComp z _) ?_
  change gradedComp (gradedComp _ _) (gradedComp _ _) = gradedComp _ _
  simp only [gradedComp_gradedOf, gradedMap_gradedComp,
    gradedPost_gradedComp, gradedPre_gradedPost, gradedPre_gradedComp, gradedPre_gradedPre,
    IsIso.inv_hom_id, gradedPre_id, gradedComp_gradedPost]

variable {K : Type*} [Field K] [∀ P, Linear K (M P)]
  [∀ {P W : V} (f : P ⟶ W), Functor.Linear K (Φ.pull f)]
  [∀ {P Q : V} (A : M P), Functor.Linear K ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear K ((E.ext P Q).flip.obj B)]

include hkap in
/-- **Generation in degree zero along `J`.** For an isomorphism `t : a^* B → O ⊠ B` and the shear
`sh` over `J` carrying the projection to the action, every class of `B` is, up to positive degree
along `J`, some `a^* y · t`. -/
theorem exists_degreeZero_preimage {act : (E.tensor.obj J).obj A ⟶ A} (hact : act ≫ pA = pJA)
    (hA : prA ≫ pA = pJA)
    (hlam : (Φ.compMap prA pA pJA hA).app O ≫ lam.hom.app ((Φ.pull pA).obj O) = ι)
    {sh r : (E.tensor.obj J).obj A ⟶ (E.tensor.obj J).obj A}
    (hsr : sh ≫ r = 𝟙 _) (hshJ : sh ≫ prJ = prJ) (hshA : sh ≫ prA = act) (hr : r ≫ act = prA)
    {B : M A} (t : (Φ.pull act).obj B ⟶ ((E.ext J A).obj ((Φ.pull pJ).obj O)).obj B) [IsIso t]
    (h0 : ∀ a : ∀ n, Ext.{w} ((Φ.pull pJ).obj O) ((Φ.pull pJ).obj O) n,
      ∃ c : K, classPart K _ _ (· = 0) a = c • gradedOf (𝟙 _))
    (hJA : Function.Bijective
      (TensorProduct.lift (E.pointBoxLinear K ι ((Φ.pull pJ).obj O) B)))
    (v : ∀ n, Ext.{w} ((Φ.pull pA).obj O) B n) :
    ∃ w u, (classPart K ((Φ.pull pJ).obj O) ((Φ.pull pJ).obj O) (· = 0)).rTensor _ u = 0 ∧
      Φ.actClasses O act pA pJA hact (gradedOf t) w = TensorProduct.lift
        (E.pointBoxLinear K ι ((Φ.pull pJ).obj O) B) (gradedOf (𝟙 _) ⊗ₜ v + u) := by
  have hshp : sh ≫ pJA = pJA := by rw [← hJ, ← Category.assoc, hshJ]
  have hrp : r ≫ pJA = pJA := by rw [← hact, ← Category.assoc, hr, hA, hact]
  let L := LinearEquiv.ofBijective _ hJA
  let P := classPart K ((Φ.pull pJ).obj O) ((Φ.pull pJ).obj O) (· = 0)
  -- the classes moved along the shear, and the preimage of the product with one
  let g := (Φ.pull sh).map (lam.inv.app B) ≫ inv ((Φ.compMap sh prA act hshA).app B) ≫ t
  let Ψ := Φ.actClassesLinear K O sh pJA pJA hshp (gradedOf g)
  obtain ⟨u₀, hu₀⟩ : ∃ u, Ψ (TensorProduct.lift (E.pointBoxLinear K ι _ B) u) =
      E.pointBox ι (gradedOf (𝟙 _)) v := by
    let x := Φ.actClasses O r pJA pJA hrp (gradedOf (inv ((Φ.compMap r act prA hr).app B)))
      (gradedPost (E.pointBox ι (gradedOf (𝟙 _)) v) (inv t))
    refine ⟨L.symm (gradedPost x (lam.hom.app B)),
      (congrArg Ψ (L.apply_symm_apply _)).trans ?_⟩
    simp only [Ψ, x, Φ.actClassesLinear_apply, Φ.gradedPost_actClasses, Φ.actClasses_gradedPost,
      gradedPre_gradedOf]
    rw [← gradedComp_gradedOf (gradedOf _), gradedOf_gradedComp, gradedPre_gradedOf,
      Φ.actClasses_actClasses O hrp hsr (Category.id_comp _)]
    simp only [gradedMap_gradedOf, gradedPre_gradedOf, gradedOf_gradedComp, g, Category.assoc,
      ← Functor.map_comp_assoc, Iso.hom_inv_id_app, Category.comp_id]
    have hass := Φ.compMap_assoc sh r act hsr hr (Category.id_comp act) hshA B
    have hid' := Φ.idMap_left act (Category.id_comp act) B
    rw [eqToHom_refl] at hid'
    have hmid : (Φ.compMap sh r (𝟙 _) hsr).app ((Φ.pull act).obj B) ≫
        (Φ.pull sh).map (inv ((Φ.compMap r act prA hr).app B)) ≫
          inv ((Φ.compMap sh prA act hshA).app B) =
        (Φ.idMap ((E.tensor.obj J).obj A)).app ((Φ.pull act).obj B) := by
      rw [← cancel_epi ((Φ.compMap (𝟙 _) act act (Category.id_comp act)).app B),
        reassoc_of% hass, ← Functor.map_comp_assoc, IsIso.hom_inv_id]
      simp [hid']
    have hnat := (Φ.idMap ((E.tensor.obj J).obj A)).naturality t
    simp only [Functor.id_map] at hnat
    rw [Functor.map_comp_assoc, ← reassoc_of% ((Φ.compMap sh r (𝟙 _) hsr).naturality (inv t))]
    erw [reassoc_of% hmid]
    rw [← hnat, ← Functor.map_comp_assoc, IsIso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Φ.actClasses_id]
  -- a product is carried to a multiple of a class moved along the action
  have hΨ : ∀ a y, Ψ (E.pointBox ι a y) = gradedComp
      (Φ.actClasses O prJ pJ pJA hJ (gradedOf (inv ((Φ.compMap prJ pJ pJA hJ).app O))) a)
      (Φ.actClasses O act pA pJA hact (gradedOf t) y) := by
    intro a y
    set c := (Φ.compMap sh pJA pJA hshp).app O
    set ha := Φ.actClasses O prJ pJ pJA hJ (gradedOf (inv ((Φ.compMap prJ pJ pJA hJ).app O)))
    rw [E.pointBox_eq_gradedComp hJ kap hkap]
    have hmove : ∀ z, Ψ (gradedComp (ha a) z) =
        gradedComp (Φ.actClasses O sh pJA pJA hshp (gradedOf (inv c)) (ha a)) (Ψ z) := fun z => by
      simp only [Ψ, Φ.actClassesLinear_apply]
      change gradedComp (gradedPre c _) _ =
        gradedComp (gradedComp (gradedPre c _) _) (gradedComp (gradedPre c _) _)
      simp only [gradedComp_gradedOf,
        gradedMap_gradedComp, gradedPost_gradedComp, gradedPre_gradedPost, gradedPre_gradedComp,
        gradedPre_gradedPre, gradedComp_gradedPost, c, IsIso.inv_hom_id, gradedPre_id]
    rw [hmove]
    refine congrArg₂ gradedComp ?_ ?_
    · rw [Φ.actClasses_actClasses O hJ hshJ hJ]
      refine congrArg (fun f => Φ.actClasses O prJ pJ pJA hJ f a) ?_
      simp only [gradedMap_gradedOf, gradedPre_gradedOf, gradedOf_gradedComp, Category.assoc, c]
      refine congrArg gradedOf ?_
      rw [← cancel_epi ((Φ.compMap prJ pJ pJA hJ).app O),
        reassoc_of% Φ.compMap_assoc sh prJ pJ hshJ hJ hJ hshp O, ← Functor.map_comp_assoc,
        IsIso.hom_inv_id]
      simp
    · rw [E.pointBox_one_eq_actClasses lam hA hlam]
      simp only [Ψ, Φ.actClassesLinear_apply, Φ.actClasses_actClasses O hA hshA hact,
        gradedMap_gradedOf, gradedPre_gradedOf, gradedOf_gradedComp, g]
      simp
  -- in degree zero along `J` the first classes are scalars
  let T := L.symm.toLinearMap ∘ₗ Φ.actClassesLinear K O act pA pJA hact (gradedOf t)
  have hkey : ∀ z, ∃ w, P.rTensor _ (L.symm (Ψ
      (TensorProduct.lift (E.pointBoxLinear K ι _ B) z))) = P.rTensor _ (T w) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | add x x' hx hx' =>
      obtain ⟨w, hw⟩ := hx
      obtain ⟨w', hw'⟩ := hx'
      exact ⟨w + w', by simp only [map_add, hw, hw']⟩
    | tmul a y =>
      obtain ⟨c, hca⟩ := h0 a
      refine ⟨c • y, ?_⟩
      rw [E.lift_pointBoxLinear_tmul, hΨ, map_smul T, map_smul]
      rw [show Φ.actClasses O act pA pJA hact (gradedOf t) y =
        TensorProduct.lift (E.pointBoxLinear K ι _ B) (T y) from (L.apply_symm_apply _).symm]
      induction T y using TensorProduct.induction_on with
      | zero =>
        simp only [map_zero, smul_zero]
        have hz : ∀ x : ∀ n, Ext.{w} ((Φ.pull pJA).obj O) ((Φ.pull pJA).obj O) n,
            gradedComp x (0 : ∀ n, Ext.{w} ((Φ.pull pJA).obj O)
              (((E.ext J A).obj ((Φ.pull pJ).obj O)).obj B) n) = 0 := fun x =>
          funext fun n => by simp [gradedComp_eq, compIn]
        simp [hz]
      | add x x' hx hx' => simp only [map_add, gradedComp_add, hx, hx', smul_add]
      | tmul b y' =>
        rw [E.lift_pointBoxLinear_tmul, E.gradedComp_pointBox hJ kap hkap,
          ← E.lift_pointBoxLinear_tmul (R := K), show L.symm (TensorProduct.lift _ _) = _ from
            L.symm_apply_apply (gradedComp a b ⊗ₜ y'), LinearMap.rTensor_tmul,
          LinearMap.rTensor_tmul, TensorProduct.smul_tmul']
        refine congrArg (· ⊗ₜ y') ((classPart_gradedComp a b 0).trans ?_)
        rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hca, smul_gradedComp,
          gradedOf_gradedComp, gradedPre_id]
  obtain ⟨w, hw⟩ := hkey u₀
  have hone : L.symm (E.pointBox ι (gradedOf (𝟙 _)) v) = gradedOf (𝟙 _) ⊗ₜ v :=
    L.symm_apply_apply (gradedOf (𝟙 _) ⊗ₜ v)
  rw [hu₀, hone] at hw
  refine ⟨w, T w - gradedOf (𝟙 _) ⊗ₜ v, by rw [map_sub, hw, sub_self], ?_⟩
  rw [add_sub_cancel]
  exact (L.apply_symm_apply _).symm

end ExternalSystem

namespace AssociatorSystem

open PullbackSystem ExternalSystem

variable {E : ExternalSystem Φ} (N : AssociatorSystem E) {pt J A : V} {O : M pt} {pJ : J ⟶ pt}
  {μ : (E.tensor.obj J).obj J ⟶ J} {act prA : (E.tensor.obj J).obj A ⟶ A}
  {pr₃ : (E.tensor.obj J).obj ((E.tensor.obj J).obj A) ⟶ (E.tensor.obj J).obj A}
  {P : (E.tensor.obj ((E.tensor.obj J).obj J)).obj A ⟶ A}
  (hm : E.tmap μ (𝟙 A) ≫ prA = P) (hq : (N.assocV J J A ≫ pr₃) ≫ prA = P)
  (hp : E.tmap (𝟙 J) act ≫ prA = pr₃ ≫ act)
  {γ : (Φ.pull μ).obj ((Φ.pull pJ).obj O) ⟶
    ((E.ext J J).obj ((Φ.pull pJ).obj O)).obj ((Φ.pull pJ).obj O)}
  (lam : Φ.pull prA ≅ (E.ext J A).obj ((Φ.pull pJ).obj O))
  (lam₃ : Φ.pull pr₃ ⟶ (E.ext J ((E.tensor.obj J).obj A)).obj ((Φ.pull pJ).obj O))
  {B : M A}
  {lam₂ : (Φ.pull P).obj B ⟶ ((E.ext _ A).obj
    (((E.ext J J).obj ((Φ.pull pJ).obj O)).obj ((Φ.pull pJ).obj O))).obj B}
  (h₁ : (Φ.compMap (E.tmap μ (𝟙 A)) prA P hm).app B ≫
      (Φ.pull (E.tmap μ (𝟙 A))).map (lam.hom.app B) ≫ E.theta μ (𝟙 A) _ B ≫
        E.emap γ ((Φ.idMap A).app B) = lam₂)
  (h₂ : (Φ.compMap (E.tmap (𝟙 J) act) prA (pr₃ ≫ act) hp).app B ≫
      (Φ.pull (E.tmap (𝟙 J) act)).map (lam.hom.app B) ≫ E.theta (𝟙 J) act _ B ≫
        E.emap ((Φ.idMap J).app _) (𝟙 _) =
    (Φ.compMap pr₃ act (pr₃ ≫ act) rfl).app B ≫ lam₃.app ((Φ.pull act).obj B))
  (h₃ : (Φ.compMap (N.assocV J J A) (pr₃ ≫ prA) P (by rw [← hq, Category.assoc])).app B ≫
      (Φ.pull (N.assocV J J A)).map ((Φ.compMap pr₃ prA (pr₃ ≫ prA) rfl).app B ≫
        lam₃.app ((Φ.pull prA).obj B) ≫
          ((E.ext J ((E.tensor.obj J).obj A)).obj ((Φ.pull pJ).obj O)).map (lam.hom.app B)) ≫
        N.assocM _ _ _ = lam₂)
  (e : N.assocV J J A ≫ E.tmap (𝟙 J) act ≫ act = E.tmap μ (𝟙 A) ≫ act)
  (i : (Φ.pull act).obj B ⟶ (Φ.pull prA).obj B)
  (hcocycle : Φ.pulledHom (E.tmap μ (𝟙 A)) rfl hm i =
    Φ.pulledHom (N.assocV J J A ≫ E.tmap (𝟙 J) act) (by rw [Category.assoc, e])
        (by rw [Category.assoc, hp]) i ≫
      Φ.pulledHom (N.assocV J J A ≫ pr₃) (Category.assoc _ _ act) hq i)

include hm hq hp h₁ h₂ h₃ hcocycle in
/-- **The law of an action** of a map with the cocycle followed by the comparison. -/
theorem actionLaw_of_cocycle :
    (Φ.compMap (E.tmap μ (𝟙 A)) act _ rfl).app B ≫
        (Φ.pull (E.tmap μ (𝟙 A))).map (i ≫ lam.hom.app B) ≫
          E.theta μ (𝟙 A) _ B ≫ E.emap γ ((Φ.idMap A).app B) =
      (Φ.compMap (N.assocV J J A) (E.tmap (𝟙 J) act ≫ act) _ e).app B ≫
        (Φ.pull (N.assocV J J A)).map ((Φ.compMap (E.tmap (𝟙 J) act) act _ rfl).app B ≫
          (Φ.pull (E.tmap (𝟙 J) act)).map (i ≫ lam.hom.app B) ≫ E.theta (𝟙 J) act _ B ≫
            E.emap ((Φ.idMap J).app _) (i ≫ lam.hom.app B)) ≫ N.assocM _ _ _ := by
  have hL : (Φ.compMap (E.tmap μ (𝟙 A)) act _ rfl).app B ≫
      (Φ.pull (E.tmap μ (𝟙 A))).map (i ≫ lam.hom.app B) ≫
        E.theta μ (𝟙 A) _ B ≫ E.emap γ ((Φ.idMap A).app B) =
      Φ.pulledHom (E.tmap μ (𝟙 A)) rfl hm i ≫ lam₂ := by
    rw [← h₁]
    simp [pulledHom]
  rw [hL, hcocycle, ← Φ.pulledHom_pulledHom (g := E.tmap (𝟙 J) act) (hA := rfl) (hB := hp)
      (N.assocV J J A) _ rfl e rfl,
    ← Φ.pulledHom_pulledHom (g := pr₃) (hA := rfl) (hB := rfl) (N.assocV J J A) _ rfl rfl
      (by rw [← hq, Category.assoc]) i, ← h₃]
  have hsplit : E.emap ((Φ.idMap J).app ((Φ.pull pJ).obj O)) (i ≫ lam.hom.app B) =
      E.emap ((Φ.idMap J).app _) (𝟙 _) ≫ ((E.ext J _).obj _).map (i ≫ lam.hom.app B) := by
    simp [emap]
  have hin : (Φ.compMap (E.tmap (𝟙 J) act) act _ rfl).app B ≫
      (Φ.pull (E.tmap (𝟙 J) act)).map (i ≫ lam.hom.app B) ≫ E.theta (𝟙 J) act _ B ≫
        E.emap ((Φ.idMap J).app _) (i ≫ lam.hom.app B) =
      Φ.pulledHom (E.tmap (𝟙 J) act) rfl hp i ≫
        Φ.pulledHom pr₃ rfl rfl i ≫ (Φ.compMap pr₃ prA (pr₃ ≫ prA) rfl).app B ≫
          lam₃.app ((Φ.pull prA).obj B) ≫
            ((E.ext J ((E.tensor.obj J).obj A)).obj ((Φ.pull pJ).obj O)).map (lam.hom.app B) := by
    rw [hsplit]
    simp only [pulledHom, Functor.map_comp, Category.assoc, IsIso.inv_hom_id_assoc]
    refine congrArg (_ ≫ _ ≫ ·) ?_
    rw [← cancel_epi ((Φ.compMap (E.tmap (𝟙 J) act) prA (pr₃ ≫ act) hp).app B),
      IsIso.hom_inv_id_assoc]
    erw [reassoc_of% h₂]
    refine congrArg (_ ≫ ·) ?_
    rw [lam₃.naturality_assoc i]
    rfl
  rw [hin]
  simp [pulledHom]
  refine congrArg (_ ≫ _ ≫ _ ≫ _ ≫ _ ≫ ·) ?_
  rw [← Functor.map_comp_assoc, lam₃.naturality i, Functor.map_comp_assoc]

variable [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)] {K : Type*} [Field K]
  [∀ P, Linear K (M P)] [∀ {P W : V} (f : P ⟶ W), Functor.Linear K (Φ.pull f)]
  [∀ {P Q : V} (A : M P), Functor.Linear K ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear K ((E.ext P Q).flip.obj B)]
  {pA : A ⟶ pt} {pJJ : (E.tensor.obj J).obj J ⟶ pt} {pJA : (E.tensor.obj J).obj A ⟶ pt}
  {pl : (E.tensor.obj ((E.tensor.obj J).obj J)).obj A ⟶ pt}
  {pr : (E.tensor.obj J).obj ((E.tensor.obj J).obj A) ⟶ pt}
  {hμ : μ ≫ pJ = pJJ} {hact : act ≫ pA = pJA} {hl : E.tmap μ (𝟙 A) ≫ pJA = pl}
  {hr : E.tmap (𝟙 J) act ≫ pJA = pr} {hN : N.assocV J J A ≫ pr = pl}
  {ι₂ : (Φ.pull pJJ).obj O ⟶ ((E.ext J J).obj ((Φ.pull pJ).obj O)).obj ((Φ.pull pJ).obj O)}
  {ι : (Φ.pull pJA).obj O ⟶ ((E.ext J A).obj ((Φ.pull pJ).obj O)).obj ((Φ.pull pA).obj O)}
  {ιl : (Φ.pull pl).obj O ⟶ ((E.ext _ A).obj ((Φ.pull pJJ).obj O)).obj ((Φ.pull pA).obj O)}
  {ιr : (Φ.pull pr).obj O ⟶ ((E.ext J _).obj ((Φ.pull pJ).obj O)).obj ((Φ.pull pJA).obj O)}
  (hιl : (Φ.compMap (E.tmap μ (𝟙 A)) pJA pl hl).app O ≫ (Φ.pull (E.tmap μ (𝟙 A))).map ι ≫
      E.theta μ (𝟙 A) _ _ =
    ιl ≫ E.emap ((Φ.compMap μ pJ pJJ hμ).app O)
      ((Φ.compMap (𝟙 A) pA pA (Category.id_comp pA)).app O))
  (hιr : (Φ.compMap (E.tmap (𝟙 J) act) pJA pr hr).app O ≫
      (Φ.pull (E.tmap (𝟙 J) act)).map ι ≫ E.theta (𝟙 J) act _ _ =
    ιr ≫ E.emap ((Φ.compMap (𝟙 J) pJ pJ (Category.id_comp pJ)).app O)
      ((Φ.compMap act pA pJA hact).app O))
  (hιa : (Φ.compMap (N.assocV J J A) pr pl hN).app O ≫
      (Φ.pull (N.assocV J J A)).map (ιr ≫ E.emap (𝟙 _) ι) ≫ N.assocM _ _ _ =
    ιl ≫ E.emap ι₂ (𝟙 _))
  (hγ : (Φ.compMap μ pJ pJJ hμ).app O ≫ γ = ι₂)
  {prJ : (E.tensor.obj J).obj A ⟶ J} {hA : prA ≫ pA = pJA} {hJ : prJ ≫ pJ = pJA}
  (hlam : (Φ.compMap prA pA pJA hA).app O ≫ lam.hom.app ((Φ.pull pA).obj O) = ι)
  (kap : Φ.pull prJ ⟶ (E.ext J A).flip.obj ((Φ.pull pA).obj O))
  (hkap : (Φ.compMap prJ pJ pJA hJ).app O ≫ kap.app ((Φ.pull pJ).obj O) = ι)
  {sh r : (E.tensor.obj J).obj A ⟶ (E.tensor.obj J).obj A}
  (hsr : sh ≫ r = 𝟙 _) (hshJ : sh ≫ prJ = prJ) (hshA : sh ≫ prA = act) (hr' : r ≫ act = prA)

include hm hq hp h₁ h₂ h₃ e hcocycle hιl hιr hιa hγ hlam hkap hsr hshJ hshA hr' in
/-- **Invariance on classes**: an isomorphism with the cocycle carries the classes moved along the
action to those moved along the projection. -/
theorem actClasses_eq_of_cocycle [CharZero K] [IsIso i]
    (h0 : ∀ a : ∀ n, Ext.{w} ((Φ.pull pJ).obj O) ((Φ.pull pJ).obj O) n,
      ∃ c : K, classPart K _ _ (· = 0) a = c • gradedOf (𝟙 _))
    {bound : ℕ}
    (hb : ∀ n, bound ≤ n → ∀ x : Ext.{w} ((Φ.pull pJ).obj O) ((Φ.pull pJ).obj O) n, x = 0)
    (hJA : Function.Bijective
      (TensorProduct.lift (E.pointBoxLinear K ι ((Φ.pull pJ).obj O) B)))
    (hJJ : Function.Injective
      (TensorProduct.lift (E.pointBoxLinear K ι₂ ((Φ.pull pJ).obj O) ((Φ.pull pJ).obj O))))
    (hJJA : Function.Injective (TensorProduct.lift (E.pointBoxLinear K ιl
      (((E.ext J J).obj ((Φ.pull pJ).obj O)).obj ((Φ.pull pJ).obj O)) B)))
    (par : ℕ)
    (hpar : ∀ (v : ∀ n, Ext.{w} ((Φ.pull pA).obj O) B n) j, ¬ Even (j + par) → v j = 0)
    (y : ∀ n, Ext.{w} ((Φ.pull pA).obj O) B n) :
    Φ.actClasses O act pA pJA hact (gradedOf i) y =
      Φ.actClasses O prA pA pJA hA (gradedOf (𝟙 ((Φ.pull prA).obj B))) y := by
  have hmain := N.actClasses_eq_pointBox_one (act := act) (hact := hact) hιl hιr hιa hγ
    (t := i ≫ lam.hom.app B) (e := e)
    (N.actionLaw_of_cocycle hm hq hp lam lam₃ h₁ h₂ h₃ e i hcocycle)
    (E.exists_degreeZero_preimage lam hJ kap hkap hact hA hlam hsr hshJ hshA hr'
      (i ≫ lam.hom.app B) h0 hJA) hb hJA hJJ hJJA par hpar y
  rw [E.pointBox_one_eq_actClasses lam hA hlam] at hmain
  have hpost : ∀ {Y : V} {u : (E.tensor.obj J).obj A ⟶ Y} {q : Y ⟶ pt} (h : u ≫ q = pJA)
      {X : M Y} (f : (Φ.pull u).obj X ⟶ (Φ.pull prA).obj B)
      (z : ∀ n, Ext.{w} ((Φ.pull q).obj O) X n),
      gradedPost (Φ.actClasses O u q pJA h (gradedOf f) z) (lam.hom.app B) =
        Φ.actClasses O u q pJA h (gradedOf (f ≫ lam.hom.app B)) z := by
    intro Y u q h X f z
    rw [Φ.gradedPost_actClasses, ← gradedComp_gradedOf, gradedOf_gradedComp, gradedPre_gradedOf]
  have hcancel := congrArg (fun z => gradedPost z (lam.inv.app B))
    ((hpost hact i y).trans
      (hmain.trans ((hpost hA (𝟙 _) y).trans (by rw [Category.id_comp])).symm))
  simpa [gradedPost_gradedPost, gradedPost_id] using hcancel

end AssociatorSystem

end LanglandsSatake

end
