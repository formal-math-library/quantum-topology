import Canon.Lemmas.LanglandsSatake.Fibre.PairingWindows

/-!
# Lifts, cancellation and injectivity on triples from products of classes

Over a field, let the products of classes on two consecutive windows be injective on tensor
products, as the Künneth formula says.  Then the product with a nonzero class cancels, and it is
onto when the class spans the second factor, so that lifts exist; the
products of the lifts of three objects, bracketed to the right and moved along the associativity,
are injective on tensor products as soon as the lifts and the products on pairs are: the remaining
hypotheses of the monoidal structure on cohomology for cancellation and triples.  Classes move
injectively along an isomorphism with an isomorphism of modules, and lifts are injective when the
pairings of bottom classes are.

## Main results

* `LanglandsSatake.PullbackSystem.injective_actClasses`
* `LanglandsSatake.PairingWindows.cancel_box_of_injective`, `.cancel_boxL_of_injective`
* `LanglandsSatake.PairingWindows.exists_lift_of_bijective`
* `LanglandsSatake.PairingWindows.injective_lift_of_pairing`
* `LanglandsSatake.PairingWindows.triple_injective_of_injective`
-/

noncomputable section

universe t w v v' v'' u u' u''

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory
open scoped TensorProduct

namespace LanglandsSatake

/-- A product that is injective on tensors cancels a nonzero second factor, over a field. -/
theorem injective_apply_of_injective_lift {K : Type*} [Field K] {V W P : Type*} [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup P] [Module K P]
    {b : V →ₗ[K] W →ₗ[K] P} (hb : Function.Injective (TensorProduct.lift b)) {e : W}
    (he : e ≠ 0) : Function.Injective fun x => b x e := by
  have h : (fun x => b x e) = TensorProduct.lift b ∘ (LinearMap.lTensor V
      (LinearMap.toSpanSingleton K W e) ∘ₗ (TensorProduct.rid K V).symm.toLinearMap) := by
    funext x
    simp
  rw [h]
  exact hb.comp ((Module.Flat.lTensor_preserves_injective_linearMap _
    (LinearMap.ker_eq_bot.1 (LinearMap.ker_toSpanSingleton (R := K) he))).comp
      (TensorProduct.rid K V).symm.injective)

/-- A product that is onto from tensors is onto with a second factor that spans. -/
theorem surjective_apply_of_surjective_lift {K : Type*} [CommRing K] {V W P : Type*}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup P] [Module K P]
    {b : V →ₗ[K] W →ₗ[K] P} (hb : Function.Surjective (TensorProduct.lift b)) {e : W}
    (he : ∀ w, ∃ r : K, r • e = w) : Function.Surjective fun x => b x e := fun p => by
  obtain ⟨t, rfl⟩ := hb p
  induction t with
  | zero => exact ⟨0, by simp⟩
  | tmul x w =>
    obtain ⟨r, rfl⟩ := he w
    exact ⟨r • x, by simp⟩
  | add s t hs ht =>
    obtain ⟨x, hx⟩ := hs
    obtain ⟨y, hy⟩ := ht
    exact ⟨x + y, by simpa using congrArg₂ (· + ·) hx hy⟩

theorem lift_compr₂_compl₁₂ {K : Type*} [CommRing K] {V W V' W' P Q : Type*} [AddCommGroup V]
    [Module K V] [AddCommGroup W] [Module K W] [AddCommGroup V'] [Module K V'] [AddCommGroup W']
    [Module K W'] [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]
    (b : V →ₗ[K] W →ₗ[K] P) (a : P →ₗ[K] Q) (f : V' →ₗ[K] V) (g : W' →ₗ[K] W) :
    TensorProduct.lift ((b.compr₂ a).compl₁₂ f g) = a ∘ₗ TensorProduct.lift (b.compl₁₂ f g) :=
  TensorProduct.ext' fun _ _ => rfl

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {Φ : PullbackSystem M}

/-- **Classes move injectively along an isomorphism with an isomorphism of modules.** -/
theorem PullbackSystem.injective_actClasses {pt P W : V} (O : M pt) (μ : P ⟶ W) [IsIso μ]
    (p : W ⟶ pt) (q : P ⟶ pt) (h : μ ≫ p = q) {Z : M W} {K : M P} (m : (Φ.pull μ).obj Z ⟶ K)
    [IsIso m] [IsIso ((Φ.compMap (inv μ) μ (𝟙 W) (IsIso.inv_hom_id μ)).app Z)] :
    Function.Injective (Φ.actClasses O μ p q h (gradedOf.{w} m)) := by
  let c := (Φ.compMap (inv μ) μ (𝟙 W) (IsIso.inv_hom_id μ)).app Z
  let d := (Φ.pull (inv μ)).map (inv m) ≫ inv c ≫ (Φ.idMap W).app Z
  refine Function.LeftInverse.injective
    (g := Φ.actClasses O (inv μ) q p (by rw [← h, IsIso.inv_hom_id_assoc]) (gradedOf d))
    fun x => ?_
  rw [Φ.actClasses_actClasses O h (IsIso.inv_hom_id μ) (Category.id_comp p), gradedMap_gradedOf,
    gradedPre_gradedOf, gradedComp_gradedOf]
  have hd : (c ≫ (Φ.pull (inv μ)).map m) ≫ d = (Φ.idMap W).app Z := by
    simp [c, d]
  rw [← gradedComp_gradedOf, gradedOf_gradedComp, gradedPre_gradedOf, hd,
    PullbackSystem.actClasses_id]

namespace PairingWindows

variable {E : ExternalSystem Φ} {N : AssociatorSystem E} {U : PointProducts N} {C : Type u''}
  [Category.{v''} C] [MonoidalCategory C] (W : PairingWindows U C) {k : Type t} [Field k]
  [∀ P, Linear k (M P)] [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)]
  [∀ {P Q : V} (A : M P), Functor.Linear k ((E.ext P Q).obj A)]
  [∀ {P Q : V} (B : M Q), Functor.Linear k ((E.ext P Q).flip.obj B)]
  {F : C ⥤ ModuleCat.{t} k} (bottom : ∀ A b, F.obj A →ₗ[k] W.cl k A 0 b) (unit : F.obj (𝟙_ C))

omit [∀ P, EnoughInjectives (M P)] [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)] in
/-- The product with the bottom class of the unit cancels. -/
theorem cancel_box_of_injective (he : ∃ n, ∀ b, n ≤ b → bottom (𝟙_ C) b unit ≠ 0) (A : C)
    (hK : ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective (TensorProduct.lift (W.box k A (𝟙_ C) 0 b c))) :
    ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective fun x => W.box k A (𝟙_ C) 0 b c x (bottom (𝟙_ C) b unit) := by
  obtain ⟨n₁, h₁⟩ := he
  obtain ⟨n₂, h₂⟩ := hK
  exact ⟨n₁ + n₂, fun b c hb hc =>
    injective_apply_of_injective_lift (h₂ b c (by omega) (by omega)) (h₁ b (by omega))⟩

omit [∀ P, EnoughInjectives (M P)] [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)] in
/-- The product of the classes of a pair with the bottom class of the unit cancels. -/
theorem cancel_boxL_of_injective (he : ∃ n, ∀ b, n ≤ b → bottom (𝟙_ C) b unit ≠ 0) (A B : C)
    (hK : ∃ n, ∀ b c e, n ≤ b → b + n ≤ c → c + n ≤ e →
      Function.Injective (TensorProduct.lift (W.boxL k A B (𝟙_ C) 0 b c e))) :
    ∃ n, ∀ b c e, n ≤ b → b + n ≤ c → c + n ≤ e →
      Function.Injective fun x => W.boxL k A B (𝟙_ C) 0 b c e x (bottom (𝟙_ C) b unit) := by
  obtain ⟨n₁, h₁⟩ := he
  obtain ⟨n₂, h₂⟩ := hK
  exact ⟨n₁ + n₂, fun b c e hb hc hd => injective_apply_of_injective_lift
    (h₂ b c e (by omega) (by omega) (by omega)) (h₁ b (by omega))⟩

omit [∀ P, EnoughInjectives (M P)] in
/-- **Lifts exist** where the products are bijective and the bottom classes of the unit span. -/
theorem exists_lift_of_bijective (he : ∃ n, ∀ b, n ≤ b → bottom (𝟙_ C) b unit ≠ 0 ∧
      ∀ w, ∃ r : k, r • bottom (𝟙_ C) b unit = w)
    (hK : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Bijective (TensorProduct.lift (W.box k A (𝟙_ C) 0 b c))) :
    ∃ lift : ∀ A b c, F.obj A →ₗ[k] W.cl k A b c, ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
      W.pair k A (𝟙_ C) 0 b c (bottom (A ⊗ 𝟙_ C) c ((F.map (ρ_ A).inv).hom x)) =
        W.box k A (𝟙_ C) 0 b c (lift A b c x) (bottom (𝟙_ C) b unit) := by
  obtain ⟨n₁, h₁⟩ := he
  refine W.exists_lift bottom unit (fun A => ?_) fun A => ?_ <;> obtain ⟨n₂, h₂⟩ := hK A
  · exact ⟨n₁ + n₂, fun b c hb hc => injective_apply_of_injective_lift
      (h₂ b c (by omega) (by omega)).1 (h₁ b (by omega)).1⟩
  · exact ⟨n₁ + n₂, fun b c hb hc x => (surjective_apply_of_surjective_lift
      (h₂ b c (by omega) (by omega)).2 (h₁ b (by omega)).2 _).imp fun _ => Eq.symm⟩

omit [∀ P, EnoughInjectives (M P)] in
/-- Lifts are injective where the pairing of the bottom classes is. -/
theorem injective_lift_of_pairing (lift : ∀ A b c, F.obj A →ₗ[k] W.cl k A b c) (A : C)
    (lift_spec : ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
      W.pair k A (𝟙_ C) 0 b c (bottom (A ⊗ 𝟙_ C) c ((F.map (ρ_ A).inv).hom x)) =
        W.box k A (𝟙_ C) 0 b c (lift A b c x) (bottom (𝟙_ C) b unit))
    (hpair : ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective (W.pair k A (𝟙_ C) 0 b c ∘ₗ bottom (A ⊗ 𝟙_ C) c)) :
    ∃ n, ∀ b c, n ≤ b → b + n ≤ c → Function.Injective (lift A b c) := by
  obtain ⟨n₁, h₁⟩ := lift_spec
  obtain ⟨n₂, h₂⟩ := hpair
  refine ⟨n₁ + n₂, fun b c hb hc x y hxy => ?_⟩
  apply (ModuleCat.mono_iff_injective (F.map (ρ_ A).inv)).1 inferInstance
  apply h₂ b c (by omega) (by omega)
  simp only [LinearMap.comp_apply]
  rw [h₁ b c (by omega) (by omega), h₁ b c (by omega) (by omega), hxy]

/-- **Injectivity on triples** from that on pairs, of the products of classes and of the lifts. -/
theorem triple_injective_of_injective (lift : ∀ A b c, F.obj A →ₗ[k] W.cl k A b c) (A B D : C)
    [∀ a b c e, IsIso (N.assocV (W.space c e) (W.space b c) (W.space a b))]
    [∀ a b c e, IsIso (N.assocM (W.obj A c e) (W.obj B b c) (W.obj D a b))]
    [∀ {Q P X : V} (g : Q ⟶ P) (f : P ⟶ X) (h : Q ⟶ X) (e : g ≫ f = h) (K : M X),
      IsIso ((Φ.compMap g f h e).app K)]
    (hlift : ∃ n, ∀ b c, n ≤ b → b + n ≤ c → Function.Injective (lift A b c))
    (hpairs : ∃ n, ∀ b c, n ≤ b → b + n ≤ c → Function.Injective
      (TensorProduct.lift ((W.box k B D 0 b c).compl₁₂ (lift B b c) (bottom D b))))
    (hK : ∃ n, ∀ b c e, n ≤ b → b + n ≤ c → c + n ≤ e →
      Function.Injective (TensorProduct.lift (E.pointBoxLinear k (U.iota _ _) (W.obj A c e)
        (((E.ext _ _).obj (W.obj B b c)).obj (W.obj D 0 b))))) :
    ∃ n, ∀ b c e, n ≤ b → b + n ≤ c → c + n ≤ e →
      Function.Injective (TensorProduct.lift ((W.boxR k A B D 0 b c e).compl₁₂ (lift A c e)
        (TensorProduct.lift ((W.box k B D 0 b c).compl₁₂ (lift B b c) (bottom D b))))) := by
  obtain ⟨n₁, h₁⟩ := hlift
  obtain ⟨n₂, h₂⟩ := hpairs
  obtain ⟨n₃, h₃⟩ := hK
  refine ⟨n₁ + n₂ + n₃, fun b c e hb hc he => ?_⟩
  rw [boxR, lift_compr₂_compl₁₂]
  exact (PullbackSystem.injective_actClasses U.O (N.assocV _ _ _) _ _ _ (N.assocM _ _ _)).comp
    (injective_lift_compl₁₂ (h₃ b c e (by omega) (by omega) (by omega))
      (h₁ c e (by omega) (by omega)) (h₂ b c (by omega) (by omega)))

end PairingWindows

end LanglandsSatake
