import Canon.Lemmas.LanglandsSatake.Convolution.GradedClassesAssociator
import Canon.Lemmas.LanglandsSatake.Fibre.ClassAction

/-!
# Products of classes and the classes of pairings

In a system of inverse images with external products the classes out of a base space `pt` with
`O` on two spaces have a product on their product, by a map `ι : r^* O → p^* O ⊠ q^* O`.  Moving
classes along a product of maps with classes carries products to products, the associativity of
external products carries the two products of three classes to each other, and two composites of
pairings that are associated move every class alike.  So the classes `act^* x · ψ` of pairings meet
the hypotheses of the formal associativity of transports.

## Main definitions

* `LanglandsSatake.ExternalSystem.pointBox`: the product of classes.

## Main results

* `LanglandsSatake.ExternalSystem.actClasses_pointBox`
* `LanglandsSatake.AssociatorSystem.actClasses_assocM_pointBox`
* `LanglandsSatake.AssociatorSystem.actClasses_eq_of_associated`
-/

noncomputable section

universe w v v' u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LanglandsSatake

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {Φ : PullbackSystem M}

namespace PullbackSystem

variable {pt P : V} (O : M pt) (p : P ⟶ pt) {K : M P}

/-- The identity with its comparison moves no class. -/
theorem actClasses_id (h : 𝟙 P ≫ p = p) (x : ∀ n, Ext.{w} ((Φ.pull p).obj O) K n) :
    Φ.actClasses O (𝟙 P) p p h (gradedOf ((Φ.idMap P).app K)) x = x := by
  funext n
  simp only [actClasses]
  rw [gradedComp_gradedOf, gradedPre_gradedPost, gradedMap_naturality (Φ.idMap P) x, gradedMap_id,
    gradedPre_gradedPre, Φ.idMap_left p h O]
  exact congrFun (gradedPre_id x) n

omit [∀ P, EnoughInjectives (M P)] in
/-- Moving classes along equal maps with equal classes. -/
theorem actClasses_congr {W : V} {μ μ' : P ⟶ W} (e : μ = μ') {q : W ⟶ pt} (h : μ ≫ q = p)
    (h' : μ' ≫ q = p) {Z : M W} (c : ∀ n, Ext.{w} ((Φ.pull μ').obj Z) K n)
    (x : ∀ n, Ext.{w} ((Φ.pull q).obj O) Z n) :
    Φ.actClasses O μ q p h (gradedPre (eqToHom (by rw [e])) c) x =
      Φ.actClasses O μ' q p h' c x := by
  subst e
  simp [gradedPre_id]

end PullbackSystem

namespace ExternalSystem

open PullbackSystem

variable (E : ExternalSystem Φ)

/-- Products of classes interchange when the second class on the left is even. -/
theorem extClasses_gradedComp_of_isEven {P Q : V} {A A' A'' : M P} {B B' B'' : M Q}
    (x : ∀ i, Ext.{w} A A' i) {x' : ∀ i, Ext.{w} A' A'' i} (y : ∀ j, Ext.{w} B B' j)
    (y' : ∀ j, Ext.{w} B' B'' j) (hx' : IsEven x') :
    E.extClasses (gradedComp x x') (gradedComp y y') =
      gradedComp (E.extClasses x y) (E.extClasses x' y') := by
  rw [extClasses, gradedMap_gradedComp, gradedMap_gradedComp, gradedComp_assoc,
    ← gradedComp_assoc (gradedMap _ x'), gradedMap_interchange (E.ext P Q) (Or.inl hx')]
  simp only [extClasses, gradedComp_assoc]

variable {pt : V} {O : M pt}

/-- **The product of classes** out of `pt`, by a comparison `ι` of the classes of `O`. -/
def pointBox {P Q : V} {p : P ⟶ pt} {q : Q ⟶ pt} {r : (E.tensor.obj P).obj Q ⟶ pt}
    (ι : (Φ.pull r).obj O ⟶ ((E.ext P Q).obj ((Φ.pull p).obj O)).obj ((Φ.pull q).obj O))
    {A : M P} {B : M Q} (x : ∀ n, Ext.{w} ((Φ.pull p).obj O) A n)
    (y : ∀ n, Ext.{w} ((Φ.pull q).obj O) B n) (n : ℕ) :
    Ext.{w} ((Φ.pull r).obj O) (((E.ext P Q).obj A).obj B) n :=
  gradedPre ι (E.extClasses x y) n

variable {P U Q W : V} {f : P ⟶ U} {g : Q ⟶ W} {pU : U ⟶ pt} {pW : W ⟶ pt}
  {pUW : (E.tensor.obj U).obj W ⟶ pt} {pP : P ⟶ pt} {pQ : Q ⟶ pt}
  {pPQ : (E.tensor.obj P).obj Q ⟶ pt} (hf : f ≫ pU = pP) (hg : g ≫ pW = pQ)
  (hfg : E.tmap f g ≫ pUW = pPQ)
  (ι : (Φ.pull pUW).obj O ⟶ ((E.ext U W).obj ((Φ.pull pU).obj O)).obj ((Φ.pull pW).obj O))
  (ι' : (Φ.pull pPQ).obj O ⟶ ((E.ext P Q).obj ((Φ.pull pP).obj O)).obj ((Φ.pull pQ).obj O))
  (hι : (Φ.compMap (E.tmap f g) pUW pPQ hfg).app O ≫ (Φ.pull (E.tmap f g)).map ι ≫
      E.theta f g _ _ =
    ι' ≫ E.emap ((Φ.compMap f pU pP hf).app O) ((Φ.compMap g pW pQ hg).app O))

include hι in
/-- **A product of maps with classes carries products to products.** -/
theorem actClasses_pointBox {A : M U} {B : M W} {A' : M P} {B' : M Q}
    {c : ∀ n, Ext.{w} ((Φ.pull f).obj A) A' n} (hc : IsEven c)
    (d : ∀ n, Ext.{w} ((Φ.pull g).obj B) B' n) (x : ∀ n, Ext.{w} ((Φ.pull pU).obj O) A n)
    (y : ∀ n, Ext.{w} ((Φ.pull pW).obj O) B n) :
    Φ.actClasses O (E.tmap f g) pUW pPQ hfg (gradedPre (E.theta f g A B) (E.extClasses c d))
        (E.pointBox ι x y) =
      E.pointBox ι' (Φ.actClasses O f pU pP hf c x) (Φ.actClasses O g pW pQ hg d y) := by
  change gradedComp (gradedPre _ (gradedMap _ (gradedPre ι (E.extClasses x y)))) _ =
    gradedPre ι' (E.extClasses (gradedComp (gradedPre _ (gradedMap (Φ.pull f) x)) c)
      (gradedComp (gradedPre _ (gradedMap (Φ.pull g) y)) d))
  rw [gradedMap_gradedPre, gradedPre_gradedPre, ← gradedPost_gradedComp, gradedPre_gradedPost,
    E.theta_extClasses, gradedPre_gradedPre, gradedPre_gradedComp,
    ← E.extClasses_gradedComp_of_isEven _ _ _ hc, gradedPre_gradedComp, gradedPre_gradedComp,
    E.extClasses_gradedPre, gradedPre_gradedPre, Category.assoc, hι]
  rfl

/-- A map preserves the product with a class when it acts on the left factor alone. -/
theorem actClasses_pointBox_left {g : P ⟶ U} {A : M U} {A' : M P} {B : M W}
    {pPW : (E.tensor.obj P).obj W ⟶ pt} (hg : g ≫ pU = pP) (h : E.tmap g (𝟙 W) ≫ pUW = pPW)
    (ι : (Φ.pull pUW).obj O ⟶ ((E.ext U W).obj ((Φ.pull pU).obj O)).obj ((Φ.pull pW).obj O))
    (ι' : (Φ.pull pPW).obj O ⟶ ((E.ext P W).obj ((Φ.pull pP).obj O)).obj ((Φ.pull pW).obj O))
    (hι : (Φ.compMap (E.tmap g (𝟙 W)) pUW pPW h).app O ≫ (Φ.pull (E.tmap g (𝟙 W))).map ι ≫
        E.theta g (𝟙 W) _ _ =
      ι' ≫ E.emap ((Φ.compMap g pU pP hg).app O)
        ((Φ.compMap (𝟙 W) pW pW (Category.id_comp pW)).app O))
    {c : ∀ n, Ext.{w} ((Φ.pull g).obj A) A' n} (hc : IsEven c)
    (x : ∀ n, Ext.{w} ((Φ.pull pU).obj O) A n) (y : ∀ n, Ext.{w} ((Φ.pull pW).obj O) B n) :
    Φ.actClasses O (E.tmap g (𝟙 W)) pUW pPW h
        (gradedPre (E.theta g (𝟙 W) A B) (E.extClasses c (gradedOf ((Φ.idMap W).app B))))
        (E.pointBox ι x y) =
      E.pointBox ι' (Φ.actClasses O g pU pP hg c x) y := by
  rw [E.actClasses_pointBox hg (Category.id_comp pW) h ι ι' hι hc,
    actClasses_id O pW (Category.id_comp pW)]

/-- A map preserves the product with a class when it acts on the right factor alone. -/
theorem actClasses_pointBox_right {g : Q ⟶ W} {A : M U} {B : M W} {B' : M Q}
    {pUQ : (E.tensor.obj U).obj Q ⟶ pt} (hg : g ≫ pW = pQ) (h : E.tmap (𝟙 U) g ≫ pUW = pUQ)
    (ι : (Φ.pull pUW).obj O ⟶ ((E.ext U W).obj ((Φ.pull pU).obj O)).obj ((Φ.pull pW).obj O))
    (ι' : (Φ.pull pUQ).obj O ⟶ ((E.ext U Q).obj ((Φ.pull pU).obj O)).obj ((Φ.pull pQ).obj O))
    (hι : (Φ.compMap (E.tmap (𝟙 U) g) pUW pUQ h).app O ≫ (Φ.pull (E.tmap (𝟙 U) g)).map ι ≫
        E.theta (𝟙 U) g _ _ =
      ι' ≫ E.emap ((Φ.compMap (𝟙 U) pU pU (Category.id_comp pU)).app O)
        ((Φ.compMap g pW pQ hg).app O))
    (d : ∀ n, Ext.{w} ((Φ.pull g).obj B) B' n) (x : ∀ n, Ext.{w} ((Φ.pull pU).obj O) A n)
    (y : ∀ n, Ext.{w} ((Φ.pull pW).obj O) B n) :
    Φ.actClasses O (E.tmap (𝟙 U) g) pUW pUQ h
        (gradedPre (E.theta (𝟙 U) g A B) (E.extClasses (gradedOf ((Φ.idMap U).app A)) d))
        (E.pointBox ι x y) =
      E.pointBox ι' x (Φ.actClasses O g pW pQ hg d y) := by
  rw [E.actClasses_pointBox (Category.id_comp pU) hg h ι ι' hι (isEven_gradedOf _),
    actClasses_id O pU (Category.id_comp pU)]

end ExternalSystem

namespace AssociatorSystem

open PullbackSystem ExternalSystem

variable {E : ExternalSystem Φ} (N : AssociatorSystem E) {pt : V} {O : M pt} {P Q R : V}
  {pP : P ⟶ pt} {pQ : Q ⟶ pt} {pR : R ⟶ pt} {pPQ : (E.tensor.obj P).obj Q ⟶ pt}
  {pQR : (E.tensor.obj Q).obj R ⟶ pt} {pl : (E.tensor.obj ((E.tensor.obj P).obj Q)).obj R ⟶ pt}
  {pr : (E.tensor.obj P).obj ((E.tensor.obj Q).obj R) ⟶ pt}
  (h : N.assocV P Q R ≫ pr = pl)
  (ιPQ : (Φ.pull pPQ).obj O ⟶ ((E.ext P Q).obj ((Φ.pull pP).obj O)).obj ((Φ.pull pQ).obj O))
  (ιQR : (Φ.pull pQR).obj O ⟶ ((E.ext Q R).obj ((Φ.pull pQ).obj O)).obj ((Φ.pull pR).obj O))
  (ιl : (Φ.pull pl).obj O ⟶ ((E.ext _ R).obj ((Φ.pull pPQ).obj O)).obj ((Φ.pull pR).obj O))
  (ιr : (Φ.pull pr).obj O ⟶ ((E.ext P _).obj ((Φ.pull pP).obj O)).obj ((Φ.pull pQR).obj O))
  (hι : (Φ.compMap (N.assocV P Q R) pr pl h).app O ≫
      (Φ.pull (N.assocV P Q R)).map (ιr ≫ E.emap (𝟙 _) ιQR) ≫ N.assocM _ _ _ =
    ιl ≫ E.emap ιPQ (𝟙 _))

include hι in
/-- **The associativity carries the products of three classes to each other.** -/
theorem actClasses_assocM_pointBox {A : M P} {B : M Q} {C : M R}
    (a : ∀ n, Ext.{w} ((Φ.pull pP).obj O) A n) (b : ∀ n, Ext.{w} ((Φ.pull pQ).obj O) B n)
    (u : ∀ n, Ext.{w} ((Φ.pull pR).obj O) C n) :
    Φ.actClasses O (N.assocV P Q R) pr pl h (gradedOf (N.assocM A B C))
        (E.pointBox ιr a (E.pointBox ιQR b u)) =
      E.pointBox ιl (E.pointBox ιPQ a b) u := by
  change gradedComp (gradedPre _ (gradedMap _ (gradedPre ιr
      (E.extClasses a (gradedPre ιQR (E.extClasses b u)))))) _ =
    gradedPre ιl (E.extClasses (gradedPre ιPQ (E.extClasses a b)) u)
  conv_lhs => rw [← gradedPre_id a, E.extClasses_gradedPre, gradedPre_gradedPre]
  rw [gradedMap_gradedPre, gradedPre_gradedPre, gradedComp_gradedOf, gradedPre_gradedPost,
    N.assocM_extClasses, gradedPre_gradedPre, Category.assoc, hι]
  conv_rhs => rw [← gradedPre_id u, E.extClasses_gradedPre, gradedPre_gradedPre]

variable {U W W₀ : V} {μ : (E.tensor.obj P).obj Q ⟶ U} {μ' : (E.tensor.obj Q).obj R ⟶ W₀}
  {ν : (E.tensor.obj U).obj R ⟶ W} {ν' : (E.tensor.obj P).obj W₀ ⟶ W}
  {pU : (E.tensor.obj U).obj R ⟶ pt} {pW : W ⟶ pt} {pW₀ : (E.tensor.obj P).obj W₀ ⟶ pt}

omit pP pQ pR pPQ pQR in
/-- **Associated pairings move every class alike.** If the two composites of pairings, as families
along the two composite maps, are equal up to `α`, so are the twofold moves. -/
theorem actClasses_eq_of_associated (hν : ν ≫ pW = pU) (hν' : ν' ≫ pW = pW₀)
    (hl : E.tmap μ (𝟙 R) ≫ pU = pl) (hr : E.tmap (𝟙 P) μ' ≫ pW₀ = pr)
    (e : N.assocV P Q R ≫ E.tmap (𝟙 P) μ' ≫ ν' = E.tmap μ (𝟙 R) ≫ ν)
    {Z Z' : M W} (α : Z ⟶ Z') {KU : M ((E.tensor.obj U).obj R)}
    {KW : M ((E.tensor.obj P).obj W₀)} {Kl : M ((E.tensor.obj ((E.tensor.obj P).obj Q)).obj R)}
    {Kr : M ((E.tensor.obj P).obj ((E.tensor.obj Q).obj R))}
    (y : ∀ n, Ext.{w} ((Φ.pull ν).obj Z) KU n)
    (x : ∀ n, Ext.{w} ((Φ.pull (E.tmap μ (𝟙 R))).obj KU) Kl n)
    (y' : ∀ n, Ext.{w} ((Φ.pull ν').obj Z') KW n)
    (x' : ∀ n, Ext.{w} ((Φ.pull (E.tmap (𝟙 P) μ')).obj KW) Kr n)
    (a : (Φ.pull (N.assocV P Q R)).obj Kr ⟶ Kl)
    (hassoc : gradedComp (gradedPre ((Φ.compMap (E.tmap μ (𝟙 R)) ν _ rfl).app Z)
        (gradedMap (Φ.pull (E.tmap μ (𝟙 R))) y)) x =
      gradedPre ((Φ.pull (E.tmap μ (𝟙 R) ≫ ν)).map α ≫
          (Φ.compMap (N.assocV P Q R) (E.tmap (𝟙 P) μ' ≫ ν') _ e).app Z')
        (gradedPost (gradedMap (Φ.pull (N.assocV P Q R))
          (gradedComp (gradedPre ((Φ.compMap (E.tmap (𝟙 P) μ') ν' _ rfl).app Z')
            (gradedMap (Φ.pull (E.tmap (𝟙 P) μ')) y')) x')) a))
    (z : ∀ n, Ext.{w} ((Φ.pull pW).obj O) Z n) :
    Φ.actClasses O (E.tmap μ (𝟙 R)) pU pl hl x (Φ.actClasses O ν pW pU hν y z) =
      Φ.actClasses O (N.assocV P Q R) pr pl h (gradedOf a)
        (Φ.actClasses O (E.tmap (𝟙 P) μ') pW₀ pr hr x'
          (Φ.actClasses O ν' pW pW₀ hν' y' (gradedPost z α))) := by
  have h₁ : (E.tmap μ (𝟙 R) ≫ ν) ≫ pW = pl := by rw [Category.assoc, hν, hl]
  have h₂ : (E.tmap (𝟙 P) μ' ≫ ν') ≫ pW = pr := by rw [Category.assoc, hν', hr]
  rw [Φ.actClasses_actClasses O hν rfl h₁, Φ.actClasses_actClasses O hν' rfl h₂,
    Φ.actClasses_actClasses O h₂ e h₁, hassoc, gradedComp_gradedOf, gradedPre_gradedPost,
    ← gradedPre_gradedPre, Φ.actClasses_gradedPost]

end AssociatorSystem

end LanglandsSatake

end
