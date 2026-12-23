import Canon.Lemmas.LanglandsSatake.Fibre.PairingLinear
import Canon.Lemmas.LanglandsSatake.Fibre.PrimitiveClasses

/-!
# Classes moved along an action equal the classes moved along the projection

Let `t : a^* B → O ⊠ B` on a space `J × A` satisfy the law of an action for `μ : J × J → J` and
`γ : μ^* O → O ⊠ O`, and let every class of `B` be, up to positive degree along `J`, some
`a^* y · t`.  When the classes of `J` are bounded, products of classes compute those of `J × A` and
are injective for `J × J` and `(J × J) × A`, and the classes of `B` have one parity, the classes
`a^* y · t` are the products `1 ⊠ y`: their part of degree zero is idempotent and surjective, and
the first further part would be an even primitive class of positive degree, hence zero.

## Main definitions

* `LanglandsSatake.classPart`: the parts of a family of classes in the degrees with a property.

## Main results

* `LanglandsSatake.ExternalSystem.eq_zero_of_primitive`
* `LanglandsSatake.AssociatorSystem.actClasses_eq_pointBox_one`
* `LanglandsSatake.ExternalSystem.actClasses_eq_pointBox_one_gradedPost`
-/

noncomputable section

universe w v v' u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Finset
open scoped TensorProduct

namespace LanglandsSatake

section Part

variable (R : Type*) [CommRing R] {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]
  [HasExt.{w} C] {A B D : C}

/-- The parts of a family of classes in the degrees with a property. -/
def classPart (A B : C) (p : ℕ → Prop) [DecidablePred p] :
    Module.End R (∀ i, Ext.{w} A B i) where
  toFun x i := if p i then x i else 0
  map_add' x y := funext fun i => by by_cases h : p i <;> simp [h]
  map_smul' c x := funext fun i => by by_cases h : p i <;> simp [h]

variable {R}

theorem classPart_apply (p : ℕ → Prop) [DecidablePred p] (x : ∀ i, Ext.{w} A B i) (i : ℕ) :
    classPart R A B p x i = if p i then x i else 0 :=
  rfl

/-- The parts below a bound of all classes sum to the identity. -/
theorem sum_classPart {N : ℕ} (hN : ∀ n, N ≤ n → ∀ x : Ext.{w} A B n, x = 0) :
    ∑ n ∈ range N, classPart R A B (· = n) = 1 := by
  refine LinearMap.ext fun x => funext fun i => ?_
  rw [LinearMap.sum_apply, Finset.sum_apply, Module.End.one_apply]
  simp only [classPart_apply, Finset.sum_ite_eq, mem_range]
  split_ifs with h
  · rfl
  · exact (hN i (not_lt.1 h) _).symm

/-- The product of two parts. -/
theorem gradedComp_classPart_apply (x : ∀ i, Ext.{w} A B i) (y : ∀ j, Ext.{w} B D j) (i j m : ℕ) :
    gradedComp (classPart R A B (· = i) x) (classPart R B D (· = j) y) m =
      compIn m (x i) (y j) := by
  rw [gradedComp_eq]
  by_cases h : i + j = m
  · rw [Finset.sum_eq_single (i, j)]
    · simp [classPart_apply]
    · rintro ⟨a, b⟩ _ hne
      have : a ≠ i ∨ b ≠ j := by
        by_contra hc
        obtain ⟨rfl, rfl⟩ : a = i ∧ b = j := by tauto
        exact hne rfl
      rcases this with h | h <;> simp [classPart_apply, h, compIn]
    · exact fun hc => (hc (mem_antidiagonal.2 h)).elim
  · rw [compIn, dif_neg h]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hpm : p.1 + p.2 = m := mem_antidiagonal.1 hp
    have : p.1 ≠ i ∨ p.2 ≠ j := by omega
    rcases this with h' | h' <;> simp [classPart_apply, h', compIn]

/-- A part of a product is the sum of the products of parts. -/
theorem classPart_gradedComp (x : ∀ i, Ext.{w} A B i) (y : ∀ j, Ext.{w} B D j) (n : ℕ) :
    classPart R A D (· = n) (gradedComp x y) = ∑ p ∈ antidiagonal n,
      gradedComp (classPart R A B (· = p.1) x) (classPart R B D (· = p.2) y) := by
  funext m
  rw [Finset.sum_apply, classPart_apply]
  simp only [gradedComp_classPart_apply]
  split_ifs with h
  · subst h
    exact gradedComp_eq x y m
  · refine (Finset.sum_eq_zero fun p hp => ?_).symm
    rw [compIn, dif_neg (by rw [mem_antidiagonal.1 hp]; exact fun h' => h h'.symm)]

/-- A part commutes with a map before. -/
theorem classPart_gradedPre (p : ℕ → Prop) [DecidablePred p] (g : A ⟶ B)
    (y : ∀ j, Ext.{w} B D j) :
    classPart R A D p (gradedPre g y) = gradedPre g (classPart R B D p y) := by
  funext i
  by_cases h : p i <;> simp [classPart_apply, gradedPre, h]

/-- A part commutes with a map after. -/
theorem classPart_gradedPost (p : ℕ → Prop) [DecidablePred p] (x : ∀ i, Ext.{w} A B i)
    (g : B ⟶ D) : classPart R A D p (gradedPost x g) = gradedPost (classPart R A B p x) g := by
  funext i
  by_cases h : p i <;> simp [classPart_apply, gradedPost, h]

/-- A part commutes with an exact functor. -/
theorem classPart_gradedMap {C' : Type u'} [Category.{v'} C'] [Abelian C'] [Linear R C']
    [HasExt.{w} C'] (F : C ⥤ C') [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (p : ℕ → Prop) [DecidablePred p] (x : ∀ i, Ext.{w} A B i) :
    classPart R _ _ p (gradedMap F x) = gradedMap F (classPart R A B p x) := by
  funext i
  by_cases h : p i <;> simp [classPart_apply, gradedMap, h, Ext.mapExactFunctor_zero]

/-- Products with a family of one parity shift the parities of the other factor. -/
theorem classPart_gradedComp_of_parity (x : ∀ i, Ext.{w} A B i) (y : ∀ j, Ext.{w} B D j) (e : ℕ)
    (hy : ∀ j, ¬ Even (j + e) → y j = 0) :
    classPart R A D (fun m => ¬ Even (m + e)) (gradedComp x y) =
      gradedComp (classPart R A B (fun i => ¬ Even i) x) y := by
  funext m
  rw [classPart_apply, gradedComp_eq, gradedComp_eq]
  by_cases h : Even (m + e)
  · rw [if_neg (not_not.2 h)]
    refine (Finset.sum_eq_zero fun p hp => ?_).symm
    have hm : p.1 + p.2 = m := mem_antidiagonal.1 hp
    rw [classPart_apply]
    by_cases h1 : Even p.1
    · simp [h1, compIn]
    · rw [if_pos h1, hy p.2 (fun h2 => by
        rw [← hm, add_assoc, Nat.even_add] at h
        exact h1 (h.2 h2))]
      simp [compIn]
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hm : p.1 + p.2 = m := mem_antidiagonal.1 hp
    rw [classPart_apply]
    by_cases h1 : Even p.1
    · rw [if_neg (not_not.2 h1), hy p.2 (fun h2 => h (by
        rw [← hm, add_assoc]; exact h1.add h2))]
      simp [compIn]
    · rw [if_pos h1]

/-- The powers of a class of positive degree vanish beyond a bound of all classes. -/
theorem pow_gradedComp_eq_zero {N n : ℕ} (hN : ∀ i, N ≤ i → ∀ x : Ext.{w} A A i, x = 0)
    (hn : 0 < n) {w : ∀ i, Ext.{w} A A i} (hw : ∀ i, i < n → w i = 0)
    (f : Module.End R (∀ i, Ext.{w} A A i)) (hf : ∀ x, f x = gradedComp x w)
    (x : ∀ i, Ext.{w} A A i) : (f ^ N) x = 0 := by
  have key : ∀ i m, m < i * n → (f ^ i) x m = 0 := by
    intro i
    induction i with
    | zero => intro m hm; simp at hm
    | succ i ih =>
      intro m hm
      rw [pow_succ', Module.End.mul_apply, hf, gradedComp_eq]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hpm : p.1 + p.2 = m := mem_antidiagonal.1 hp
      by_cases h : p.2 < n
      · simp [hw _ h, compIn]
      · have hlt : p.1 < i * n := by rw [Nat.add_one_mul] at hm; omega
        simp [ih _ hlt, compIn]
  funext m
  by_cases h : m < N * n
  · exact key N m h
  · exact hN m ((Nat.le_mul_of_pos_right N hn).trans (not_lt.1 h)) _

end Part

variable {K : Type*} [Field K] {V : Type u'} [Category.{v'} V] {M : V → Type u}
  [∀ P, Category.{v} (M P)] [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)]
  [∀ P, EnoughInjectives (M P)] [∀ P, Linear K (M P)] {Φ : PullbackSystem M}

namespace ExternalSystem

open PullbackSystem

variable (E : ExternalSystem Φ)
  [∀ {P W : V} (f : P ⟶ W), Functor.Linear K (Φ.pull f)]
  [∀ {P Q : V} (A : M P), Functor.Linear K ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear K ((E.ext P Q).flip.obj B)]
  {pt J : V} {O : M pt} {pJ : J ⟶ pt} {pJJ : (E.tensor.obj J).obj J ⟶ pt}
  {μ : (E.tensor.obj J).obj J ⟶ J} {hμ : μ ≫ pJ = pJJ}
  {γ : (Φ.pull μ).obj ((Φ.pull pJ).obj O) ⟶
    ((E.ext J J).obj ((Φ.pull pJ).obj O)).obj ((Φ.pull pJ).obj O)}
  {ι₂ : (Φ.pull pJJ).obj O ⟶ ((E.ext J J).obj ((Φ.pull pJ).obj O)).obj ((Φ.pull pJ).obj O)}
  (hγ : (Φ.compMap μ pJ pJJ hμ).app O ≫ γ = ι₂)

omit [∀ P, EnoughInjectives (M P)] [∀ {P W : V} (f : P ⟶ W), Functor.Linear K (Φ.pull f)]
  [∀ {P Q : V} (A : M P), Functor.Linear K ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear K ((E.ext P Q).flip.obj B)] in
/-- A part commutes with the inverse image along `μ`. -/
theorem classPart_actClasses_gradedOf (p : ℕ → Prop) [DecidablePred p]
    (a : ∀ n, Ext.{w} ((Φ.pull pJ).obj O) ((Φ.pull pJ).obj O) n) :
    classPart K _ _ p (Φ.actClasses O μ pJ pJJ hμ (gradedOf γ) a) =
      Φ.actClasses O μ pJ pJJ hμ (gradedOf γ) (classPart K _ _ p a) := by
  change classPart K _ _ p (gradedComp _ _) = gradedComp _ _
  simp only [gradedComp_gradedOf, classPart_gradedPost, classPart_gradedPre]
  exact congrArg (fun z => gradedPost (gradedPre _ z) γ) (classPart_gradedMap (Φ.pull μ) p a)

omit [∀ P, EnoughInjectives (M P)] [∀ {P W : V} (f : P ⟶ W), Functor.Linear K (Φ.pull f)]
  [∀ {P Q : V} (A : M P), Functor.Linear K ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear K ((E.ext P Q).flip.obj B)] in
/-- A part of a product of two classes. -/
theorem classPart_pointBox {P Q : V} {p : P ⟶ pt} {q : Q ⟶ pt}
    {r : (E.tensor.obj P).obj Q ⟶ pt}
    (ι : (Φ.pull r).obj O ⟶ ((E.ext P Q).obj ((Φ.pull p).obj O)).obj ((Φ.pull q).obj O))
    {A : M P} {B : M Q} (x : ∀ n, Ext.{w} ((Φ.pull p).obj O) A n)
    (y : ∀ n, Ext.{w} ((Φ.pull q).obj O) B n) (n : ℕ) :
    classPart K _ _ (· = n) (E.pointBox ι x y) = ∑ i ∈ antidiagonal n,
      E.pointBox ι (classPart K _ _ (· = i.1) x) (classPart K _ _ (· = i.2) y) := by
  change classPart K _ _ _ (gradedPre ι (gradedComp _ _)) = _
  rw [classPart_gradedPre, classPart_gradedComp]
  refine (map_sum (AddMonoidHom.mk' (gradedPre ι) fun y y' => gradedPre_add ι y y') _ _).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  exact congrArg₂ (fun a b => gradedPre ι (gradedComp a b)) (classPart_gradedMap _ _ _)
    (classPart_gradedMap _ _ _)

include hγ in
/-- **A bounded even primitive class of positive degree vanishes.** -/
theorem eq_zero_of_primitive [CharZero K] [IsIso ((Φ.compMap μ pJ pJJ hμ).app O)]
    (hB : Function.Injective
      (TensorProduct.lift (E.pointBoxLinear K ι₂ ((Φ.pull pJ).obj O) ((Φ.pull pJ).obj O))))
    {N n : ℕ}
    (hN : ∀ i, N ≤ i → ∀ x : Ext.{w} ((Φ.pull pJ).obj O) ((Φ.pull pJ).obj O) i, x = 0)
    (hn : 0 < n) {w : ∀ i, Ext.{w} ((Φ.pull pJ).obj O) ((Φ.pull pJ).obj O) i} (hev : IsEven w)
    (hw : ∀ i, i < n → w i = 0)
    (hprim : Φ.actClasses O μ pJ pJJ hμ (gradedOf γ) w =
      E.pointBox ι₂ (gradedOf (𝟙 _)) w + E.pointBox ι₂ w (gradedOf (𝟙 _))) : w = 0 := by
  set c := (Φ.compMap μ pJ pJJ hμ).app O
  set e₀ : ∀ i, Ext.{w} ((Φ.pull pJ).obj O) ((Φ.pull pJ).obj O) i := gradedOf (𝟙 _)
  have he : ∀ x : ∀ i, Ext.{w} ((Φ.pull pJ).obj O) ((Φ.pull pJ).obj O) i,
      gradedComp x e₀ = x := fun x => by rw [gradedComp_gradedOf, gradedPost_id]
  set W' := E.extClasses w e₀ + E.extClasses e₀ w
  let f : Module.End K (∀ i, Ext.{w} ((Φ.pull pJ).obj O) ((Φ.pull pJ).obj O) i) :=
    { toFun := fun x => gradedComp x w
      map_add' := fun x y => add_gradedComp x y w
      map_smul' := fun a x => smul_gradedComp a x w }
  let Ψ : Module.End K (∀ i, Ext.{w} ((Φ.pull pJJ).obj O)
      (((E.ext J J).obj ((Φ.pull pJ).obj O)).obj ((Φ.pull pJ).obj O)) i) :=
    { toFun := fun z => gradedComp z W'
      map_add' := fun x y => add_gradedComp x y W'
      map_smul' := fun a x => smul_gradedComp a x W' }
  have hone : Φ.actClasses O μ pJ pJJ hμ (gradedOf γ) e₀ = E.pointBox ι₂ e₀ e₀ := by
    change gradedComp (gradedPre c (gradedMap (Φ.pull μ) e₀)) (gradedOf γ) =
      gradedPre ι₂ (E.extClasses e₀ e₀)
    simp [e₀, gradedMap_gradedOf, gradedPre_gradedOf, gradedOf_gradedComp, E.extClasses_gradedOf,
      emap, c, hγ]
  have hsq : Φ.IsCutSquare μ (gradedOf γ) (gradedOf γ) w W' := by
    have h : gradedPre c (gradedPost (gradedMap (Φ.pull μ) w) γ) =
        gradedPre c (gradedPre γ W') := by
      rw [gradedPre_gradedPre, hγ, ← gradedComp_gradedOf (gradedMap (Φ.pull μ) w),
        ← gradedPre_gradedComp]
      refine hprim.trans ?_
      rw [gradedPre_add]
      exact add_comm _ _
    have h' := congrArg (gradedPre (inv c)) h
    rw [gradedPre_gradedPre, gradedPre_gradedPre, IsIso.inv_hom_id, gradedPre_id,
      gradedPre_id] at h'
    rw [IsCutSquare, gradedComp_gradedOf, gradedOf_gradedComp, h']
  have hmul : ∀ x, Φ.actClasses O μ pJ pJJ hμ (gradedOf γ) (f x) =
      Ψ (Φ.actClasses O μ pJ pJJ hμ (gradedOf γ) x) := fun x => hsq.act O pJ pJJ hμ x
  have hpow : (f ^ N) e₀ = 0 := pow_gradedComp_eq_zero hN hn hw f (fun _ => rfl) e₀
  have hΨ : ∀ t, Ψ (TensorProduct.lift (E.pointBoxLinear K ι₂ _ _) t) =
      TensorProduct.lift (E.pointBoxLinear K ι₂ _ _)
        ((f.rTensor _ + f.lTensor _ : Module.End K _) t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add,
        E.lift_pointBoxLinear_tmul, E.lift_pointBoxLinear_tmul, E.lift_pointBoxLinear_tmul]
      change gradedComp (gradedPre ι₂ (E.extClasses x y)) W' =
        gradedPre ι₂ (E.extClasses (gradedComp x w) y) +
          gradedPre ι₂ (E.extClasses x (gradedComp y w))
      rw [gradedComp_add, gradedPre_gradedComp, gradedPre_gradedComp,
        ← E.extClasses_gradedComp_of_isEven x y e₀ hev,
        ← E.extClasses_gradedComp_of_isEven x y w (isEven_gradedOf _), he, he]
  have hfe : f e₀ = w := (gradedOf_gradedComp _ _).trans (gradedPre_id w)
  exact hfe.symm.trans (eq_zero_of_nilpotent_primitive
    (TensorProduct.lift (E.pointBoxLinear K ι₂ _ _))
    (Φ.actClassesLinear K O μ pJ pJJ hμ (gradedOf γ)) hB f Ψ e₀
    (hone.trans (E.lift_pointBoxLinear_tmul ι₂ e₀ e₀).symm) hmul hΨ hpow)

end ExternalSystem

namespace AssociatorSystem

open PullbackSystem ExternalSystem

variable {E : ExternalSystem Φ} (N : AssociatorSystem E)
  [∀ {P W : V} (f : P ⟶ W), Functor.Linear K (Φ.pull f)]
  [∀ {P Q : V} (A : M P), Functor.Linear K ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear K ((E.ext P Q).flip.obj B)]
  {pt J A : V} {O : M pt} {pJ : J ⟶ pt} {pA : A ⟶ pt}
  {pJJ : (E.tensor.obj J).obj J ⟶ pt} {pJA : (E.tensor.obj J).obj A ⟶ pt}
  {pl : (E.tensor.obj ((E.tensor.obj J).obj J)).obj A ⟶ pt}
  {pr : (E.tensor.obj J).obj ((E.tensor.obj J).obj A) ⟶ pt}
  {μ : (E.tensor.obj J).obj J ⟶ J} {act : (E.tensor.obj J).obj A ⟶ A}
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
  {γ : (Φ.pull μ).obj ((Φ.pull pJ).obj O) ⟶
    ((E.ext J J).obj ((Φ.pull pJ).obj O)).obj ((Φ.pull pJ).obj O)}
  (hγ : (Φ.compMap μ pJ pJJ hμ).app O ≫ γ = ι₂)
  {B : M A} {t : (Φ.pull act).obj B ⟶ ((E.ext J A).obj ((Φ.pull pJ).obj O)).obj B}
  {e : N.assocV J J A ≫ E.tmap (𝟙 J) act ≫ act = E.tmap μ (𝟙 A) ≫ act}
  (hcoc : (Φ.compMap (E.tmap μ (𝟙 A)) act _ rfl).app B ≫ (Φ.pull (E.tmap μ (𝟙 A))).map t ≫
      E.theta μ (𝟙 A) _ B ≫ E.emap γ ((Φ.idMap A).app B) =
    (Φ.compMap (N.assocV J J A) (E.tmap (𝟙 J) act ≫ act) _ e).app B ≫
      (Φ.pull (N.assocV J J A)).map ((Φ.compMap (E.tmap (𝟙 J) act) act _ rfl).app B ≫
        (Φ.pull (E.tmap (𝟙 J) act)).map t ≫ E.theta (𝟙 J) act _ B ≫
          E.emap ((Φ.idMap J).app _) t) ≫ N.assocM _ _ _)

include hιl hιr hιa hγ hcoc in
/-- **Invariance on classes**: the classes moved along the action are the products with one. -/
theorem actClasses_eq_pointBox_one [CharZero K] [IsIso ((Φ.compMap μ pJ pJJ hμ).app O)]
    (hgen : ∀ v : ∀ n, Ext.{w} ((Φ.pull pA).obj O) B n, ∃ w u,
      (classPart K ((Φ.pull pJ).obj O) ((Φ.pull pJ).obj O) (· = 0)).rTensor _ u = 0 ∧
        Φ.actClasses O act pA pJA hact (gradedOf t) w = TensorProduct.lift
          (E.pointBoxLinear K ι ((Φ.pull pJ).obj O) B) (gradedOf (𝟙 _) ⊗ₜ v + u))
    {bound : ℕ}
    (hb : ∀ i, bound ≤ i → ∀ x : Ext.{w} ((Φ.pull pJ).obj O) ((Φ.pull pJ).obj O) i, x = 0)
    (hJA : Function.Bijective
      (TensorProduct.lift (E.pointBoxLinear K ι ((Φ.pull pJ).obj O) B)))
    (hJJ : Function.Injective
      (TensorProduct.lift (E.pointBoxLinear K ι₂ ((Φ.pull pJ).obj O) ((Φ.pull pJ).obj O))))
    (hJJA : Function.Injective (TensorProduct.lift (E.pointBoxLinear K ιl
      (((E.ext J J).obj ((Φ.pull pJ).obj O)).obj ((Φ.pull pJ).obj O)) B)))
    (par : ℕ)
    (hpar : ∀ (v : ∀ n, Ext.{w} ((Φ.pull pA).obj O) B n) j, ¬ Even (j + par) → v j = 0)
    (y : ∀ n, Ext.{w} ((Φ.pull pA).obj O) B n) :
    Φ.actClasses O act pA pJA hact (gradedOf t) y =
      E.pointBox ι (gradedOf (𝟙 ((Φ.pull pJ).obj O))) y := by
  let L := LinearEquiv.ofBijective _ hJA
  let T' := L.symm.toLinearMap ∘ₗ Φ.actClassesLinear K O act pA pJA hact (gradedOf t)
  have hT' : ∀ v, TensorProduct.lift (E.pointBoxLinear K ι _ _) (T' v) =
      Φ.actClasses O act pA pJA hact (gradedOf t) v :=
    fun v => L.apply_symm_apply _
  let B₂ := TensorProduct.lift
    (E.pointBoxLinear K ι₂ ((Φ.pull pJ).obj O) ((Φ.pull pJ).obj O))
  let M₂ := Φ.actClassesLinear K O μ pJ pJJ hμ (gradedOf γ)
  -- the two sides of the law of the action on classes
  let x₁ := gradedPre (E.theta μ (𝟙 A) ((Φ.pull pJ).obj O) B)
    (E.extClasses (gradedOf γ) (gradedOf ((Φ.idMap A).app B)))
  let x₂ := gradedPre (E.theta (𝟙 J) act ((Φ.pull pJ).obj O) B)
    (E.extClasses (gradedOf ((Φ.idMap J).app _)) (gradedOf t))
  have hleft : ∀ u, Φ.actClasses O (E.tmap μ (𝟙 A)) pJA pl hl x₁
      (TensorProduct.lift (E.pointBoxLinear K ι _ _) u) =
      TensorProduct.lift (E.pointBoxLinear K ιl _ B) (M₂.rTensor _ u) := by
    intro u
    rw [← Φ.actClassesLinear_apply (R := K)]
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, hx, hx']
    | tmul a v =>
      rw [LinearMap.rTensor_tmul, E.lift_pointBoxLinear_tmul, E.lift_pointBoxLinear_tmul]
      exact E.actClasses_pointBox_left hμ hl ι ιl hιl (isEven_gradedOf γ) a v
  have hright : ∀ u, Φ.actClasses O (N.assocV J J A) pr pl hN (gradedOf (N.assocM _ _ _))
      (Φ.actClasses O (E.tmap (𝟙 J) act) pJA pr hr x₂
        (TensorProduct.lift (E.pointBoxLinear K ι _ _) u)) =
      TensorProduct.lift (E.pointBoxLinear K ιl _ B)
        (B₂.rTensor _ ((TensorProduct.assoc K _ _ _).symm (T'.lTensor _ u))) := by
    intro u
    rw [← Φ.actClassesLinear_apply (R := K), ← Φ.actClassesLinear_apply (R := K)]
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, hx, hx']
    | tmul a v =>
      have h := E.actClasses_pointBox_right hact hr ι ιr hιr (gradedOf t) a v
      rw [Φ.actClassesLinear_apply, Φ.actClassesLinear_apply, E.lift_pointBoxLinear_tmul, h,
        ← hT' v, LinearMap.lTensor_tmul]
      induction T' v using TensorProduct.induction_on with
      | zero => simp [← Φ.actClassesLinear_apply (R := K), ← E.pointBoxLinear_apply (R := K)]
      | add x x' hx hx' =>
        simp only [← Φ.actClassesLinear_apply (R := K), ← E.pointBoxLinear_apply (R := K),
          map_add, TensorProduct.tmul_add] at hx hx' ⊢
        rw [hx, hx']
      | tmul b v' =>
        rw [E.lift_pointBoxLinear_tmul, TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
          E.lift_pointBoxLinear_tmul]
        exact N.actClasses_assocM_pointBox hN ι₂ ι ιl ιr hιa a b v'
  have hlaw : ∀ v, M₂.rTensor _ (T' v) =
      B₂.rTensor _ ((TensorProduct.assoc K _ _ _).symm (T'.lTensor _ (T' v))) := fun v => by
    refine hJJA ?_
    rw [← hleft, ← hright, hT']
    refine (N.actClasses_eq_of_associated hN hact hact hl hr e (𝟙 B) (gradedOf t) x₁ (gradedOf t)
      x₂ (N.assocM _ _ _) ?_ v).trans ?_
    · rw [← gradedComp_gradedOf (gradedMap (Φ.pull (N.assocV J J A)) _)]
      simp only [x₁, x₂, E.extClasses_gradedOf, gradedPre_gradedOf, gradedMap_gradedOf,
        gradedOf_gradedComp, Category.assoc, CategoryTheory.Functor.map_id, Category.id_comp]
      exact congrArg gradedOf hcoc
    · rw [gradedPost_id]
  let P := classPart K ((Φ.pull pJ).obj O) ((Φ.pull pJ).obj O) (· = 0)
  have hP1 : P (gradedOf (𝟙 _)) = gradedOf (𝟙 _) := funext fun n => by
    cases n <;> simp [P, classPart_apply, gradedOf]
  have h0 : ∀ v, P.rTensor _ (T' v) = gradedOf (𝟙 ((Φ.pull pJ).obj O)) ⊗ₜ[K] v := fun v => by
    obtain ⟨w, u, hu, hw⟩ := hgen v
    have hTw : P.rTensor _ (T' w) = gradedOf (𝟙 _) ⊗ₜ v := by
      rw [hJA.1 ((hT' w).trans hw), map_add, LinearMap.rTensor_tmul, hP1, hu, add_zero]
    let P₂ := classPart K ((Φ.pull pJJ).obj O)
      (((E.ext J J).obj ((Φ.pull pJ).obj O)).obj ((Φ.pull pJ).obj O)) (· = 0)
    have hM : ∀ z, P₂.rTensor (∀ n, Ext.{w} ((Φ.pull pA).obj O) B n) (M₂.rTensor _ z) =
        M₂.rTensor _ (P.rTensor _ z) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x x' hx hx' => simp only [map_add, hx, hx']
      | tmul a x =>
        simp only [LinearMap.rTensor_tmul]
        exact congrArg (· ⊗ₜ x) (E.classPart_actClasses_gradedOf (· = 0) a)
    have hB₂ : ∀ a z, P₂.rTensor _ (B₂.rTensor _ ((TensorProduct.assoc K _ _ _).symm
        (a ⊗ₜ z))) = B₂.rTensor _ ((TensorProduct.assoc K _ _ _).symm
          (P a ⊗ₜ P.rTensor (∀ n, Ext.{w} ((Φ.pull pA).obj O) B n) z)) := fun a z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x x' hx hx' => simp only [map_add, TensorProduct.tmul_add, hx, hx']
      | tmul b x =>
        simp only [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, B₂,
          E.lift_pointBoxLinear_tmul]
        refine congrArg (· ⊗ₜ x) ((E.classPart_pointBox ι₂ a b 0).trans ?_)
        simp [P]
    have hkey : ∀ z, P₂.rTensor _
        (B₂.rTensor _ ((TensorProduct.assoc K _ _ _).symm (T'.lTensor _ z))) =
        B₂.rTensor _ ((TensorProduct.assoc K _ _ _).symm
          ((P.rTensor _ ∘ₗ T').lTensor _ (P.rTensor _ z))) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x x' hx hx' => simp only [map_add, hx, hx']
      | tmul a x => exact hB₂ a (T' x)
    have h := congrArg (P₂.rTensor _) (hlaw w)
    have hone : M₂ (gradedOf (𝟙 _)) = B₂ (gradedOf (𝟙 _) ⊗ₜ gradedOf (𝟙 _)) := by
      simp only [M₂, B₂, E.lift_pointBoxLinear_tmul]
      change gradedComp (gradedPre _ (gradedMap _ _)) (gradedOf γ) =
        gradedPre ι₂ (E.extClasses _ _)
      simp [gradedMap_gradedOf, gradedPre_gradedOf, gradedOf_gradedComp, E.extClasses_gradedOf,
        emap, hγ]
    rw [hM, hkey, hTw, LinearMap.rTensor_tmul, hone, LinearMap.lTensor_tmul,
      ← LinearMap.rTensor_tmul _ B₂, ← TensorProduct.assoc_symm_tmul] at h
    have h' := (TensorProduct.assoc K _ _ _).symm.injective
      (Module.Flat.rTensor_preserves_injective_linearMap B₂ hJJ h)
    -- multiply the two factors over `J`
    let mul : (∀ n, Ext.{w} ((Φ.pull pJ).obj O) ((Φ.pull pJ).obj O) n) →ₗ[K]
        Module.End K (∀ n, Ext.{w} ((Φ.pull pJ).obj O) ((Φ.pull pJ).obj O) n) :=
      LinearMap.mk₂ K (fun a b => gradedComp a b) add_gradedComp smul_gradedComp gradedComp_add
        gradedComp_smul
    have hmul := congrArg (TensorProduct.lift ((LinearMap.rTensorHom _).comp mul)) h'
    have hid : mul (gradedOf (𝟙 _)) = LinearMap.id :=
      LinearMap.ext fun b => (gradedOf_gradedComp _ _).trans (gradedPre_id b)
    simp only [TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.coe_rTensorHom, hid,
      LinearMap.rTensor_id, LinearMap.id_apply] at hmul
    exact hmul.symm
  have hodd : ∀ v, (classPart K _ _ (fun i => ¬ Even i)).rTensor _ (T' v) = 0 := fun v => by
    refine hJA.1 ?_
    have hc : ∀ u, TensorProduct.lift (E.pointBoxLinear K ι _ B)
        ((classPart K ((Φ.pull pJ).obj O) ((Φ.pull pJ).obj O) (fun i => ¬ Even i)).rTensor _ u) =
        classPart K _ _ (fun m => ¬ Even (m + par))
          (TensorProduct.lift (E.pointBoxLinear K ι _ B) u) := by
      intro u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add x x' hx hx' => simp only [map_add, hx, hx']
      | tmul a w =>
        rw [LinearMap.rTensor_tmul, E.lift_pointBoxLinear_tmul, E.lift_pointBoxLinear_tmul]
        change gradedPre ι (gradedComp _ _) = classPart K _ _ _ (gradedPre ι (gradedComp _ _))
        rw [classPart_gradedPre, classPart_gradedComp_of_parity _ _ par]
        · exact congrArg (fun z => gradedPre ι (gradedComp z _))
            (classPart_gradedMap _ _ _).symm
        intro j hj
        simp [gradedMap, hpar w j hj, Ext.mapExactFunctor_zero]
    rw [hc, hT', map_zero]
    funext m
    change (if _ then gradedComp (gradedPre _ (gradedMap _ v)) (gradedOf t) m else 0) = 0
    split_ifs with hm
    · simp [gradedComp_gradedOf, gradedPost, gradedPre, gradedMap, hpar v m hm,
        Ext.mapExactFunctor_zero]
    · rfl
  have := coaction_eq_one_tmul B₂ M₂ (fun n => classPart K _ _ (· = n))
    (fun n => classPart K _ _ (· = n)) T' (gradedOf (𝟙 ((Φ.pull pJ).obj O))) (sum_classPart hb)
    (fun n x => E.classPart_actClasses_gradedOf (· = n) x) ?_ hlaw h0 ?_ y
  · rw [← hT' y, this, E.lift_pointBoxLinear_tmul]
  · intro n u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, hx, hx', Finset.sum_add_distrib]
    | tmul a b =>
      simp only [B₂, TensorProduct.map_tmul, E.lift_pointBoxLinear_tmul]
      exact E.classPart_pointBox ι₂ a b n
  · intro n hn
    rcases Nat.even_or_odd n with hev | hod
    · refine Or.inr fun a ha => E.eq_zero_of_primitive hγ hJJ hb hn ?_ (fun i hi => ?_) ?_
      · intro i hi
        rw [classPart_apply, if_neg]
        rintro rfl
        exact (Nat.not_odd_iff_even.2 hev) hi
      · rw [classPart_apply, if_neg (by omega)]
      · simp only [B₂, M₂, E.lift_pointBoxLinear_tmul] at ha
        exact ha
    · refine Or.inl fun v => ?_
      have : classPart K ((Φ.pull pJ).obj O) ((Φ.pull pJ).obj O) (· = n) =
          classPart K _ _ (· = n) ∘ₗ classPart K _ _ (fun i => ¬ Even i) := by
        refine LinearMap.ext fun x => funext fun i => ?_
        by_cases h : i = n
        · subst h
          simp [classPart_apply, hod]
        · simp [classPart_apply, h]
      rw [this, LinearMap.rTensor_comp_apply, hodd, map_zero]

end AssociatorSystem

namespace ExternalSystem

open PullbackSystem

variable (E : ExternalSystem Φ) {pt J A : V} {O : M pt} {pJ : J ⟶ pt} {pA : A ⟶ pt}
  {pJA : (E.tensor.obj J).obj A ⟶ pt} {act : (E.tensor.obj J).obj A ⟶ A}
  {hact : act ≫ pA = pJA}
  {ι : (Φ.pull pJA).obj O ⟶ ((E.ext J A).obj ((Φ.pull pJ).obj O)).obj ((Φ.pull pA).obj O)}

omit [∀ P, EnoughInjectives (M P)] in
/-- The invariance of a class passes along maps of modules compatible with `t`, so it holds for a
module whose classes come from modules of one parity. -/
theorem actClasses_eq_pointBox_one_gradedPost {B B' : M A} (f : B ⟶ B')
    {t : (Φ.pull act).obj B ⟶ ((E.ext J A).obj ((Φ.pull pJ).obj O)).obj B}
    {t' : (Φ.pull act).obj B' ⟶ ((E.ext J A).obj ((Φ.pull pJ).obj O)).obj B'}
    (ht : (Φ.pull act).map f ≫ t' = t ≫ ((E.ext J A).obj ((Φ.pull pJ).obj O)).map f)
    (y : ∀ n, Ext.{w} ((Φ.pull pA).obj O) B n)
    (hy : Φ.actClasses O act pA pJA hact (gradedOf t) y =
      E.pointBox ι (gradedOf (𝟙 ((Φ.pull pJ).obj O))) y) :
    Φ.actClasses O act pA pJA hact (gradedOf t') (gradedPost y f) =
      E.pointBox ι (gradedOf (𝟙 ((Φ.pull pJ).obj O))) (gradedPost y f) := by
  have h₁ : Φ.actClasses O act pA pJA hact (gradedOf t') (gradedPost y f) =
      gradedPost (Φ.actClasses O act pA pJA hact (gradedOf t) y)
        (((E.ext J A).obj ((Φ.pull pJ).obj O)).map f) := by
    rw [Φ.actClasses_gradedPost]
    change gradedComp _ (gradedPre _ (gradedOf t')) = gradedPost (gradedComp _ (gradedOf t)) _
    rw [← gradedComp_gradedPost, gradedPre_gradedOf, ht]
    congr 1
    rw [← gradedPre_gradedOf, ← gradedOf_gradedComp, gradedComp_gradedOf]
  have h₂ : E.pointBox ι (gradedOf (𝟙 ((Φ.pull pJ).obj O))) (gradedPost y f) =
      gradedPost (E.pointBox ι (gradedOf (𝟙 ((Φ.pull pJ).obj O))) y)
        (((E.ext J A).obj ((Φ.pull pJ).obj O)).map f) := by
    change gradedPre ι (gradedComp _ _) = gradedPost (gradedPre ι (gradedComp _ _)) _
    rw [gradedPre_gradedPost, gradedMap_gradedPost, gradedComp_gradedPost]
  rw [h₁, h₂, hy]

end ExternalSystem

end LanglandsSatake

end
