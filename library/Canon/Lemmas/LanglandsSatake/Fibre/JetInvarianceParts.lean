/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.BoxKunneth
import Canon.Lemmas.LanglandsSatake.Fibre.JetCocycle
import Canon.Lemmas.LanglandsSatake.Fibre.JetRetracts
import Canon.Lemmas.LanglandsSatake.Fibre.PairingWindows

/-!
# Invariance on classes of a sum of parts of one parity

In a system with products of units of a point, let `i : act^* K ≅ pr^* K` on `J × A` have the
cocycle of the action and commute with the projectors of a decomposition of `K` into retracts,
each with classes out of the point of one parity. If on a class of modules containing these
retracts and the unit of `J` the products of extensions are bijective and the classes bounded,
`i` carries the classes moved along the action to those moved along the projection.

## Main results

* `LanglandsSatake.PointProducts.actClasses_eq_of_parity_parts`
-/

noncomputable section

universe t w v v' u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open scoped TensorProduct

namespace LanglandsSatake.PointProducts

open PullbackSystem ExternalSystem

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M}
  [hc : ∀ {Q P W : V} (g : Q ⟶ P) (f : P ⟶ W) (h : Q ⟶ W) (e : g ≫ f = h) (K : M W),
    IsIso ((Φ.compMap g f h e).app K)]
  [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {E : ExternalSystem Φ} {N : AssociatorSystem E} (U : PointProducts N)
  {K : Type t} [Field K] [∀ P, Linear K (M P)]
  [∀ {P W : V} (f : P ⟶ W), Functor.Linear K (Φ.pull f)]
  [∀ {P Q : V} (A : M P), Functor.Linear K ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear K ((E.ext P Q).flip.obj B)]
  [∀ P Q, IsIso (U.iota P Q)] {J A : V}

variable {μ : (E.tensor.obj J).obj J ⟶ J} {act prA : (E.tensor.obj J).obj A ⟶ A}
  {prJ : (E.tensor.obj J).obj A ⟶ J}
  {pr₃ : (E.tensor.obj J).obj ((E.tensor.obj J).obj A) ⟶ (E.tensor.obj J).obj A}
  {P : (E.tensor.obj ((E.tensor.obj J).obj J)).obj A ⟶ A}
  (hm : E.tmap μ (𝟙 A) ≫ prA = P) (hq : (N.assocV J J A ≫ pr₃) ≫ prA = P)
  (hp : E.tmap (𝟙 J) act ≫ prA = pr₃ ≫ act)
  (e : N.assocV J J A ≫ E.tmap (𝟙 J) act ≫ act = E.tmap μ (𝟙 A) ≫ act)
  {sh r : (E.tensor.obj J).obj A ⟶ (E.tensor.obj J).obj A}
  (hsr : sh ≫ r = 𝟙 _) (hshJ : sh ≫ prJ = prJ) (hshA : sh ≫ prA = act) (hr : r ≫ act = prA)
  (lam : Φ.pull prA ≅ (E.ext J A).obj ((Φ.pull (U.terminal.from J)).obj U.O))
  (hlam : (Φ.compMap prA (U.terminal.from A) (U.terminal.from ((E.tensor.obj J).obj A))
    (U.terminal.hom_ext _ _)).app U.O ≫ lam.hom.app _ = U.iota J A)
  (kap : Φ.pull prJ ⟶ (E.ext J A).flip.obj ((Φ.pull (U.terminal.from A)).obj U.O))
  (hkap : (Φ.compMap prJ (U.terminal.from J) (U.terminal.from ((E.tensor.obj J).obj A))
    (U.terminal.hom_ext _ _)).app U.O ≫ kap.app _ = U.iota J A)
  (lam₃ : Φ.pull pr₃ ⟶ (E.ext J ((E.tensor.obj J).obj A)).obj
    ((Φ.pull (U.terminal.from J)).obj U.O))
  (h₂ : ∀ B : M A, (Φ.compMap (E.tmap (𝟙 J) act) prA (pr₃ ≫ act) hp).app B ≫
      (Φ.pull (E.tmap (𝟙 J) act)).map (lam.hom.app B) ≫ E.theta (𝟙 J) act _ B ≫
        E.emap ((Φ.idMap J).app _) (𝟙 _) =
    (Φ.compMap pr₃ act (pr₃ ≫ act) rfl).app B ≫ lam₃.app ((Φ.pull act).obj B))
  (h₃ : ∀ B : M A,
    (Φ.compMap (N.assocV J J A) (pr₃ ≫ prA) P (by rw [← hq, Category.assoc])).app B ≫
      (Φ.pull (N.assocV J J A)).map ((Φ.compMap pr₃ prA (pr₃ ≫ prA) rfl).app B ≫
        lam₃.app ((Φ.pull prA).obj B) ≫
          ((E.ext J ((E.tensor.obj J).obj A)).obj ((Φ.pull (U.terminal.from J)).obj U.O)).map
            (lam.hom.app B)) ≫
        N.assocM _ _ _ =
    (Φ.compMap (E.tmap μ (𝟙 A)) prA P hm).app B ≫
      (Φ.pull (E.tmap μ (𝟙 A))).map (lam.hom.app B) ≫ E.theta μ (𝟙 A) _ B ≫
        E.emap (inv ((Φ.compMap μ (U.terminal.from J) (U.terminal.from ((E.tensor.obj J).obj J))
          (U.terminal.hom_ext _ _)).app U.O) ≫ U.iota J J) ((Φ.idMap A).app B))
  (h0 : ∀ a : ∀ n, Ext.{w} ((Φ.pull (U.terminal.from J)).obj U.O)
      ((Φ.pull (U.terminal.from J)).obj U.O) n,
    ∃ c : K, classPart K _ _ (· = 0) a = c • gradedOf (𝟙 _))
  (good : ∀ P : V, ObjectProperty (M P))
  (hext : ∀ {P Q : V} {C : M P} {B : M Q}, good P C → good Q B →
    good ((E.tensor.obj P).obj Q) (((E.ext P Q).obj C).obj B))
  (hK : ∀ {P Q : V} {C : M P} {B : M Q}, good P C → good Q B → ∀ n,
    Function.Bijective (ExtExternal.product (k := K) (E.ext P Q) C
      ((Φ.pull (U.terminal.from Q)).obj U.O) B ((Φ.pull (U.terminal.from P)).obj U.O) n))
  (hbound : ∀ {P : V} {C : M P}, good P C →
    ∃ d, ∀ n, d ≤ n → Subsingleton (Ext.{w} ((Φ.pull (U.terminal.from P)).obj U.O) C n))
  (hJ : good J ((Φ.pull (U.terminal.from J)).obj U.O))

include hm hq hp e hsr hshJ hshA hr hlam hkap h₂ h₃ h0 hext hK hbound hJ in
/-- **Invariance on the classes of a module with classes of one parity.** -/
theorem actClasses_eq_of_parity [CharZero K] {B : M A} (hB : good A B)
    (i : (Φ.pull act).obj B ⟶ (Φ.pull prA).obj B) [IsIso i]
    (hcocycle : Φ.pulledHom (E.tmap μ (𝟙 A)) rfl hm i =
      Φ.pulledHom (N.assocV J J A ≫ E.tmap (𝟙 J) act) (by rw [Category.assoc, e])
          (by rw [Category.assoc, hp]) i ≫
        Φ.pulledHom (N.assocV J J A ≫ pr₃) (Category.assoc _ _ act) hq i)
    (par : ℕ)
    (hpar : ∀ j, ¬ Even (j + par) →
      ∀ x : Ext.{w} ((Φ.pull (U.terminal.from A)).obj U.O) B j, x = 0)
    (y : ∀ n, Ext.{w} ((Φ.pull (U.terminal.from A)).obj U.O) B n) :
    Φ.actClasses U.O act (U.terminal.from A) (U.terminal.from ((E.tensor.obj J).obj A))
        (U.terminal.hom_ext _ _) (gradedOf i) y =
      Φ.actClasses U.O prA (U.terminal.from A) (U.terminal.from ((E.tensor.obj J).obj A))
        (U.terminal.hom_ext _ _) (gradedOf (𝟙 ((Φ.pull prA).obj B))) y := by
  obtain ⟨dJ, hdJ⟩ := hbound hJ
  obtain ⟨dB, hdB⟩ := hbound hB
  obtain ⟨dJB, hdJB⟩ := hbound (hext hJ hB)
  exact N.actClasses_eq_of_cocycle hm hq hp lam lam₃ rfl (h₂ B) (h₃ B) e i hcocycle
    (hl := U.terminal.hom_ext _ _) (hr := U.terminal.hom_ext _ _) (hN := U.terminal.hom_ext _ _)
    (U.iota_theta μ (𝟙 A)) (U.iota_theta (𝟙 J) act) (U.iota_assoc J J A)
    (IsIso.hom_inv_id_assoc _ _) hlam kap hkap hsr hshJ hshA hr h0
    (fun n hn x => (hdJ n hn).elim x 0)
    (E.bijective_lift_pointBoxLinear _ (hK hJ hB) (dJ + dB + dJB)
      (fun n hn => hdJ n (by omega)) (fun n hn => hdB n (by omega))
      fun n hn => hdJB n (by omega))
    (E.injective_lift_pointBoxLinear _ fun n => (hK hJ hJ n).1)
    (E.injective_lift_pointBoxLinear _ fun n => (hK (hext hJ hJ) hB n).1)
    par (fun v j hj => hpar j hj _) y

include hm hq hp e hsr hshJ hshA hr hlam hkap h₂ h₃ h0 hext hK hbound hJ in
/-- **Invariance on the classes of a sum of retracts with classes of one parity each.** -/
theorem actClasses_eq_of_parity_parts [CharZero K] {B : M A}
    (i : (Φ.pull act).obj B ≅ (Φ.pull prA).obj B)
    (hcocycle : Φ.pulledHom (E.tmap μ (𝟙 A)) rfl hm i.hom =
      Φ.pulledHom (N.assocV J J A ≫ E.tmap (𝟙 J) act) (by rw [Category.assoc, e])
          (by rw [Category.assoc, hp]) i.hom ≫
        Φ.pulledHom (N.assocV J J A ≫ pr₃) (Category.assoc _ _ act) hq i.hom)
    (hnat : ∀ f : B ⟶ B, (Φ.pull act).map f ≫ i.hom = i.hom ≫ (Φ.pull prA).map f)
    {ι : Type*} (s : Finset ι) {B' : ι → M A} (R : ∀ a, Retract (B' a) B)
    (hsum : ∑ a ∈ s, (R a).r ≫ (R a).i = 𝟙 B) (hB' : ∀ a, good A (B' a))
    (hpar : ∀ a, ∃ par : ℕ, ∀ j, ¬ Even (j + par) →
      ∀ x : Ext.{w} ((Φ.pull (U.terminal.from A)).obj U.O) (B' a) j, x = 0)
    (y : ∀ n, Ext.{w} ((Φ.pull (U.terminal.from A)).obj U.O) B n) :
    Φ.actClasses U.O act (U.terminal.from A) (U.terminal.from ((E.tensor.obj J).obj A))
        (U.terminal.hom_ext _ _) (gradedOf i.hom) y =
      Φ.actClasses U.O prA (U.terminal.from A) (U.terminal.from ((E.tensor.obj J).obj A))
        (U.terminal.hom_ext _ _) (gradedOf (𝟙 ((Φ.pull prA).obj B))) y := by
  choose i' hcoc' hincl using fun a => Φ.exists_retract_iso rfl
    (show (N.assocV J J A ≫ E.tmap (𝟙 J) act) ≫ act = E.tmap μ (𝟙 A) ≫ act by
      rw [Category.assoc, e])
    (show (N.assocV J J A ≫ E.tmap (𝟙 J) act) ≫ prA = N.assocV J J A ≫ pr₃ ≫ act by
      rw [Category.assoc, hp])
    (Category.assoc _ _ act) hq hm i (R a) (hnat _) hcocycle
  choose par hpar using hpar
  exact Φ.actClasses_eq_of_retracts _ _ i.hom s R hsum (fun a => (i' a).hom) hincl
    (fun a => U.actClasses_eq_of_parity hm hq hp e hsr hshJ hshA hr lam hlam kap hkap lam₃ h₂ h₃
      h0 good hext hK hbound hJ (hB' a) (i' a).hom (hcoc' a) (par a) (hpar a))
    y

end LanglandsSatake.PointProducts

end
