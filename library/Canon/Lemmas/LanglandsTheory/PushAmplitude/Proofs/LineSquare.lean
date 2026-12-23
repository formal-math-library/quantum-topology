import Canon.Bridge.Proofs.DerivedGeometry.IndProper.LineScalars
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal
import Canon.Lemmas.DerivedGeometry.IndProper.DiscreteFibreProduct
import Canon.Lemmas.DerivedGeometry.IndProper.LineKoszulRetraction

/-!
# Universal arrows over pairs with the same image, and the difference of the coordinates

Over a prestack with discrete points a universal arrow to pullback along a universally left
adjointable map `q` gives, over any model `S` of `X ×_Y X`, a universal arrow to pullback along
the second projection: base change along `q` itself.  The difference `τ ⊗ 1 - 1 ⊗ τ` of the
coordinates generates `A ⊗ A` over the left factor as `τ` generates `A` over the ground ring.

## Main results

* `LanglandsTheory.isUniversalArrowTo_map_sameImage`: base change of `q` along itself.
* `LanglandsTheory.exists_natTrans_map_comm`: endomorphisms descend along a restriction.
* `LanglandsTheory.bijective_eval₂_difference`: polynomiality in the difference.
-/

universe u

noncomputable section

open CategoryTheory Category

namespace LanglandsTheory

section Functors

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]

/-- Universality passes to the composite with a fully faithful change of targets. -/
theorem isUniversalArrowTo_comp_fullyFaithful {G : B ⥤ A} {K : C ⥤ B} [K.Full] [K.Faithful]
    {G' : C ⥤ A} (hG : K ⋙ G = G') {M : A} {N₁ : B} {η : M ⟶ G.obj N₁}
    (hη : G.IsUniversalArrowTo η) {N : C} (hN : N₁ = K.obj N)
    {η' : M ⟶ G'.obj N}
    (h : η' = η ≫ eqToHom ((congrArg G.obj hN).trans (Functor.congr_obj hG N))) :
    G'.IsUniversalArrowTo η' := by
  subst hG hN h
  intro W
  have e : (fun φ : N ⟶ W => (η ≫ eqToHom rfl) ≫ (K ⋙ G).map φ) =
      (fun ψ => η ≫ G.map ψ) ∘ K.map := funext fun φ => by simp
  rw [e]
  exact (hη _).comp ((Functor.FullyFaithful.ofFullyFaithful K).map_bijective N W)

/-- Universality passes to the image under a fully faithful functor after the pullback. -/
theorem isUniversalArrowTo_map_fullyFaithful {G : B ⥤ A} {J : A ⥤ C} [J.Full] [J.Faithful]
    {G' : B ⥤ C} (hG : G ⋙ J = G') {M : A} {N : B} {η : M ⟶ G.obj N}
    (hη : G.IsUniversalArrowTo η) {M' : C} (hM : M' = J.obj M) {η' : M' ⟶ G'.obj N}
    (h : η' = eqToHom hM ≫ J.map η ≫ eqToHom (Functor.congr_obj hG N)) :
    G'.IsUniversalArrowTo η' := by
  subst hG hM h
  intro W
  have e : (fun φ : N ⟶ W => (eqToHom rfl ≫ J.map η ≫ eqToHom rfl) ≫ (G ⋙ J).map φ) =
      J.map ∘ fun φ => η ≫ G.map φ := funext fun φ => by simp
  rw [e]
  exact ((Functor.FullyFaithful.ofFullyFaithful J).map_bijective _ _).comp (hη W)

/-- A natural family of endomorphisms passes to the morphisms between restricted objects when
every restricted object is one of an object on the morphisms out of which restriction is
bijective. -/
theorem exists_natTrans_map_comm {ι : A ⥤ B} (Θ : ∀ X : A, X ⟶ X)
    (hΘ : ∀ {X Y : A} (g : X ⟶ Y), g ≫ Θ Y = Θ X ≫ g) {T : A}
    (hT : ∃ T' : A, (∀ Y, Function.Bijective fun ψ : T' ⟶ Y => ι.map ψ) ∧
      Nonempty (ι.obj T' ≅ ι.obj T)) {Y : A} (χ : ι.obj T ⟶ ι.obj Y) :
    χ ≫ ι.map (Θ Y) = ι.map (Θ T) ≫ χ := by
  obtain ⟨T', hT', ⟨i⟩⟩ := hT
  obtain ⟨κ, hκ⟩ := (hT' T).2 i.hom
  obtain ⟨χ', hχ'⟩ := (hT' Y).2 (i.hom ≫ χ)
  dsimp only at hκ hχ'
  rw [← cancel_epi i.hom, ← assoc, ← hχ', ← ι.map_comp, hΘ, ι.map_comp, hχ', ← assoc,
    ← hκ, ← ι.map_comp, ← hΘ, ι.map_comp, assoc]

end Functors

open CategoryTheory.Limits Opposite Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k]

/-- **Base change of a universally left adjointable map along itself.** -/
theorem isUniversalArrowTo_map_sameImage {X Y S : Prestack k} {q : X ⟶ Y}
    (hY : IsDiscreteLeftFibration Y.proj) (hq : IsUniversallyLeftAdjointable q)
    {M : qcohHo.obj (op X)} {N : qcohHo.obj (op Y)} {η : M ⟶ (sheafPullback q).obj N}
    (hη : (sheafPullback q).IsUniversalArrowTo η) (a₁ a₂ : S ⟶ X) (w : a₁ ≫ q = a₂ ≫ q)
    [(sheafPullback (fibreProduct.lift a₁ a₂ w)).IsEquivalence] :
    (sheafPullback a₂).IsUniversalArrowTo ((sheafPullback a₁).map η ≫
      eqToHom (CategoryTheory.Functor.congr_obj (sheafPullback_square w) N)) := by
  have := quasicategory_dgAlgebra k
  have := (isCoCartesianFibration_moduleFamilyProj k).1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have hproj : pathReplacement.proj q = fibreProduct.snd (𝟙 Y) q ≫ q :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((Category.comp_id _).symm.trans
      (fibreProduct.isPullback_of_discrete hY (𝟙 Y) q).w))
  have hsq : fibreProduct.fst q q ≫ q = fibreProduct.snd q q ≫ q :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (fibreProduct.isPullback_of_discrete hY q q).w)
  have : (sheafPullback (fibreProduct.snd (𝟙 Y) q)).IsEquivalence :=
    isEquivalence_qcohHo_map_of_rlp _
      (InfinityCat.pathFibreProduct.trivialFibrations_snd_id q.hom Y.property)
  have h₁ : (sheafPullback (fibreProduct.snd q q)).IsUniversalArrowTo
      ((sheafPullback (fibreProduct.fst q q)).map η ≫
        eqToHom (CategoryTheory.Functor.congr_obj (sheafPullback_square hsq) N)) := by
    refine isUniversalArrowTo_comp_fullyFaithful
      (G := sheafPullback (fibreProduct.toPathReplacement q q))
      (K := sheafPullback (fibreProduct.snd (𝟙 Y) q))
      ((sheafPullback_comp _ _).symm.trans
        (congrArg sheafPullback (fibreProduct.toPathReplacement_snd q q)))
      (hq.isKeptUniversal_proj η hη q) (N := (sheafPullback q).obj N)
      ((congrArg (fun m => (sheafPullback m).obj N) hproj).trans
        (CategoryTheory.Functor.congr_obj (sheafPullback_comp _ _) N)) ?_
    simp
  refine isUniversalArrowTo_map_fullyFaithful
    (J := sheafPullback (fibreProduct.lift a₁ a₂ w))
    ((sheafPullback_comp _ _).symm.trans (congrArg sheafPullback (fibreProduct.lift_snd a₁ a₂ w)))
    h₁ (M' := (sheafPullback a₁).obj M)
    ((congrArg (fun m => (sheafPullback m).obj M) (fibreProduct.lift_fst a₁ a₂ w).symm).trans
      (CategoryTheory.Functor.congr_obj (sheafPullback_comp _ _) M)) ?_
  have e := CategoryTheory.Functor.congr_hom ((sheafPullback_comp _ _).symm.trans
    (congrArg sheafPullback (fibreProduct.lift_fst a₁ a₂ w))) η
  simp only [Functor.comp_map] at e
  simp [e, eqToHom_map]

omit [CharZero k] in
/-- The classes of degree zero along the exchange of the factors. -/
theorem exists_swap (A B : CommDGAlgCat.{u} k) :
    ∃ σ : CommDGAlgCat.tensor A B ⟶ CommDGAlgCat.tensor B A, IsIso σ ∧
      CommDGAlgCat.tensorLeft A B ≫ σ = CommDGAlgCat.tensorRight B A ∧
      CommDGAlgCat.tensorRight A B ≫ σ = CommDGAlgCat.tensorLeft B A := by
  refine ⟨CommDGAlgCat.tensorDesc (CommDGAlgCat.tensorRight B A) (CommDGAlgCat.tensorLeft B A),
    ⟨CommDGAlgCat.tensorDesc (CommDGAlgCat.tensorRight A B) (CommDGAlgCat.tensorLeft A B),
      CommDGAlgCat.tensor_hom_ext ?_ ?_, CommDGAlgCat.tensor_hom_ext ?_ ?_⟩,
    CommDGAlgCat.tensorLeft_tensorDesc _ _, CommDGAlgCat.tensorRight_tensorDesc _ _⟩ <;>
  simp [← Category.assoc, CommDGAlgCat.tensorLeft_tensorDesc, CommDGAlgCat.tensorRight_tensorDesc]

omit [CharZero k] in
open CommDGAlgCat in
/-- **The difference of the coordinates is a polynomial generator over the left factor.** -/
theorem bijective_eval₂_difference {A : CommDGAlgCat.{u} k} (hA : IsSemifree A)
    {η : groundAlgebra k ⟶ A} (hη : IsFlatMap η) (a : zeroCycles A)
    (ha : Function.Bijective (Polynomial.eval₂ (zeroHomologyMap η).toRingHom
      (CommDGAlgCat.toZeroHomology A a))) :
    IsFlatMap (tensorLeft A A) ∧
      Function.Bijective (Polynomial.eval₂ (zeroHomologyMap (tensorLeft A A)).toRingHom
        (CommDGAlgCat.toZeroHomology (tensor A A)
          (zeroCyclesMap (tensorRight A A) a - zeroCyclesMap (tensorLeft A A) a))) := by
  obtain ⟨σ, hσ, h₁, h₂⟩ := exists_swap A A
  have hh : IsHomologyBijective σ :=
    isHomologyBijective_of_inverse (g := inv σ) (IsIso.hom_inv_id σ) (IsIso.inv_hom_id σ)
  have hflat : IsFlatMap (tensorLeft A A) := by
    rw [← h₂]
    exact (isFlatMap_tensorRight η hη hA).comp (isFlatMap_of_isHomologyBijective hh)
  refine ⟨hflat, ?_⟩
  let σ₀ : (tensor A A).zeroHomology →+* (tensor A A).zeroHomology := (zeroHomologyMap σ).toRingHom
  have hσ₀ : Function.Bijective σ₀ := by
    refine Function.bijective_iff_has_inverse.2 ⟨zeroHomologyMap (inv σ), fun x => ?_, fun x => ?_⟩
    · obtain ⟨z, rfl⟩ := DG.toZeroHomology_surjective x
      exact congrArg (CommDGAlgCat.toZeroHomology _) (Subtype.ext
        (congrArg (fun f : tensor A A ⟶ tensor A A => f.hom.toAlgHom z.1) (IsIso.hom_inv_id σ)))
    · obtain ⟨z, rfl⟩ := DG.toZeroHomology_surjective x
      exact congrArg (CommDGAlgCat.toZeroHomology _) (Subtype.ext
        (congrArg (fun f : tensor A A ⟶ tensor A A => f.hom.toAlgHom z.1) (IsIso.inv_hom_id σ)))
  have hC : σ₀.comp (zeroHomologyMap (tensorRight A A)).toRingHom =
      (zeroHomologyMap (tensorLeft A A)).toRingHom := RingHom.ext fun x => by
    obtain ⟨z, rfl⟩ := DG.toZeroHomology_surjective x
    exact congrArg (CommDGAlgCat.toZeroHomology _) (Subtype.ext
      (congrArg (fun f : A ⟶ tensor A A => f.hom.toAlgHom z.1) h₂))
  have hX : σ₀ (CommDGAlgCat.toZeroHomology _ (zeroCyclesMap (tensorLeft A A) a)) =
      CommDGAlgCat.toZeroHomology _ (zeroCyclesMap (tensorRight A A) a) :=
    congrArg (CommDGAlgCat.toZeroHomology _) (Subtype.ext
      (congrArg (fun f : A ⟶ tensor A A => f.hom.toAlgHom a.1) h₁))
  let φ := (zeroHomologyMap (tensorLeft A A)).toRingHom
  let c := CommDGAlgCat.toZeroHomology (tensor A A) (zeroCyclesMap (tensorRight A A) a)
  have hc : Function.Bijective (Polynomial.eval₂ φ c) := by
    have e : ⇑σ₀ ∘ Polynomial.eval₂ (zeroHomologyMap (tensorRight A A)).toRingHom
        (CommDGAlgCat.toZeroHomology _ (zeroCyclesMap (tensorLeft A A) a)) = Polynomial.eval₂ φ c :=
      funext fun p => (Polynomial.hom_eval₂ p _ σ₀ _).trans
        (congrArg₂ (fun f x => Polynomial.eval₂ f x p) hC hX)
    exact e ▸ hσ₀.comp (bijective_eval₂_tensorRight η hη hA a ha)
  let t : A.zeroHomology := CommDGAlgCat.toZeroHomology A a
  let e : Polynomial A.zeroHomology → Polynomial A.zeroHomology :=
    fun p => p.comp (Polynomial.X - Polynomial.C t)
  have hbij : Function.Bijective e := Function.bijective_iff_has_inverse.2
    ⟨fun p => p.comp (Polynomial.X + Polynomial.C t),
      fun p => by simp [e, Polynomial.comp_assoc],
      fun p => by simp [e, Polynomial.comp_assoc]⟩
  have e' : Polynomial.eval₂ φ c ∘ e = Polynomial.eval₂ φ (CommDGAlgCat.toZeroHomology (tensor A A)
      (zeroCyclesMap (tensorRight A A) a - zeroCyclesMap (tensorLeft A A) a)) := funext fun p => by
    change Polynomial.eval₂ φ c (p.comp _) = _
    rw [Polynomial.eval₂_comp, Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C,
      map_sub]
    rfl
  exact e' ▸ hc.comp hbij

end LanglandsTheory

end
