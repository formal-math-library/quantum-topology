import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.Semisimple
import Canon.Other.Proofs.Lemmas.Category.DeligneProduct.UniverseLift
import Canon.Other.Proofs.Lemmas.Category.GradedVect.Mat
import Canon.Other.Proofs.Lemmas.Category.GradedVect.SmallModel
import Canon.Other.Proofs.Lemmas.Category.LinearTensor.Splitting
import Canon.Other.Proofs.Lemmas.Category.RightExactLinear
import Canon.Other.Proofs.Lemmas.Category.Split.FamilyTransport
import Canon.Other.Proofs.Lemmas.Category.Split.Rigid
import Canon.TensorCat.Deligne

/-!
# Two notions of Deligne product on split semisimple categories

`TensorCat.IsDeligneProduct` says that a functor of two variables exhibits its target as the
completion under finite direct sums of the tensor product of two linear categories.
`Canon.IsDeligneProduct` says that it is universal among the bilinear bifunctors that are right
exact in each variable. For abelian categories split by finitely many simple objects with scalar
endomorphisms the two agree. The universes of the objects are arbitrary.

## Main results

* `Published2.Links.DeligneProduct.isDeligneProduct_iff`
-/

open CategoryTheory Limits

open scoped TensorProduct

namespace Published2.Links.DeligneProduct

universe w v v₁ v₂ v₃ u₁ u₂ u₃

/-- A composite through an object is the sum of the composites through its summands. -/
theorem comp_eq_sum {A : Type*} [Category A] [Preadditive A] {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z)
    {n : ℕ} {V : Fin n → A} (p : ∀ a, Y ⟶ V a) (q : ∀ a, V a ⟶ Y) (h : ∑ a, p a ≫ q a = 𝟙 Y) :
    ∑ a, (f ≫ p a) ≫ q a ≫ g = f ≫ g := by
  conv_rhs => rw [← Category.id_comp g, ← h, Preadditive.sum_comp, Preadditive.comp_sum]
  simp only [Category.assoc]

section Splitting

variable {k : Type*} [Field k] {A : Type*} [Category A] [Preadditive A] [Linear k A]
  {B : Type*} [Category B] [Preadditive B] [Linear k B] {ι : Type*} {s : ι → A}

/-- A linear functor carrying a splitting family to a splitting family is bijective on
morphisms. -/
theorem map_bijective_of_isSplittingFamily (Φ : A ⥤ B) [Φ.Additive] [Φ.Linear k]
    (hs : Canon.IsSplittingFamily k s) (ht : Canon.IsSplittingFamily k fun i => Φ.obj (s i))
    (X Y : A) : Function.Bijective fun f : X ⟶ Y => Φ.map f := by
  have key : ∀ a b, Function.Bijective fun f : s a ⟶ s b => Φ.map f := fun a b => by
    by_cases h : a = b
    · subst h
      refine ⟨fun f g e => ?_, fun g => ?_⟩
      · obtain ⟨c, rfl⟩ := hs.exists_smul a f
        obtain ⟨d, rfl⟩ := hs.exists_smul a g
        simp only [Functor.map_smul, CategoryTheory.Functor.map_id] at e
        rw [smul_left_injective k (ht.id_ne_zero a) e]
      · obtain ⟨c, rfl⟩ := ht.exists_smul a g
        exact ⟨c • 𝟙 _, by simp⟩
    · exact ⟨fun f g _ => (hs.eq_zero a b h f).trans (hs.eq_zero a b h g).symm,
        fun g => ⟨0, (Φ.map_zero _ _).trans (ht.eq_zero a b h g).symm⟩⟩
  obtain ⟨m, i, p, q, hX⟩ := hs.exists_sum_eq_id X
  obtain ⟨n, j, r, t, hY⟩ := hs.exists_sum_eq_id Y
  refine ⟨fun f g e => ?_, fun g => ?_⟩
  · have dec : ∀ f : X ⟶ Y, f = ∑ a, ∑ b, p a ≫ (q a ≫ f ≫ r b) ≫ t b := fun f => by
      conv_lhs => rw [← Category.id_comp f, ← Category.comp_id f, ← hX, ← hY, Preadditive.sum_comp]
      simp only [Preadditive.comp_sum, Category.assoc]
    rw [dec f, dec g]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [(key _ _).1 (show Φ.map (q a ≫ f ≫ r b) = Φ.map (q a ≫ g ≫ r b) by
      simp only [Functor.map_comp]
      exact congrArg (fun z => Φ.map (q a) ≫ z ≫ Φ.map (r b)) e)]
  · choose h hh using fun (a : Fin m) (b : Fin n) =>
      (key (i a) (j b)).2 (Φ.map (q a) ≫ g ≫ Φ.map (r b))
    refine ⟨∑ a, ∑ b, p a ≫ h a b ≫ t b, ?_⟩
    conv_rhs => rw [← Category.id_comp g, ← Category.comp_id g, ← Φ.map_id, ← Φ.map_id, ← hX, ← hY,
      Functor.map_sum, Preadditive.sum_comp]
    simp only [Functor.map_sum, Functor.map_comp, Preadditive.comp_sum, Category.assoc]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have e := hh a b
    dsimp only at e
    rw [e]
    simp only [Category.assoc]

end Splitting

section Universal

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D]
  {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P]

/-- Right exact linear functors out of a universal category are isomorphic as soon as their
composites with the universal bifunctor are. -/
theorem nonempty_iso {B : C ⥤ D ⥤ P} (hB : Canon.IsDeligneProduct k B)
    {A : Type (max u₁ u₂ u₃ v₁ v₂ v₃ w)} [Category.{max v₁ v₂ v₃ w} A] [Abelian A] [Linear k A]
    {G G' : P ⥤ A} (hG : Canon.IsRightExactLinear k G) (hG' : Canon.IsRightExactLinear k G')
    (e : B ⋙ (Functor.whiskeringRight D P A).obj G ≅
      B ⋙ (Functor.whiskeringRight D P A).obj G') : Nonempty (G ≅ G') := by
  obtain ⟨η, hη⟩ := (hB.map_bijective A G G' hG hG').2 e.hom
  obtain ⟨θ, hθ⟩ := (hB.map_bijective A G' G hG' hG).2 e.inv
  dsimp only at hη hθ
  refine ⟨⟨η, θ, (hB.map_bijective A G G hG hG).1 ?_, (hB.map_bijective A G' G' hG' hG').1 ?_⟩⟩
  · dsimp only
    rw [Functor.map_comp, Functor.whiskerLeft_comp, hη, hθ, e.hom_inv_id,
      CategoryTheory.Functor.map_id, Functor.whiskerLeft_id']
  · dsimp only
    rw [Functor.map_comp, Functor.whiskerLeft_comp, hη, hθ, e.inv_hom_id,
      CategoryTheory.Functor.map_id, Functor.whiskerLeft_id']

/-- Two universal bifunctors have equivalent targets. -/
theorem exists_isEquivalence {Q : Type (max u₁ u₂ u₃ v₁ v₂ v₃ w)} [Category.{max v₁ v₂ v₃ w} Q]
    [Abelian Q] [Linear k Q] {B : C ⥤ D ⥤ P} (hB : Canon.IsDeligneProduct k B)
    {B' : C ⥤ D ⥤ Q} (hB' : Canon.IsDeligneProduct k B') :
    ∃ G : P ⥤ Q, G.IsEquivalence ∧ Canon.IsRightExactLinear k G ∧
      Nonempty (B ⋙ (Functor.whiskeringRight D P Q).obj G ≅ B') := by
  let L := Canon.UniverseLift.{max u₁ u₂ u₃ v₁ v₂ v₃ w, max v₁ v₂ v₃ w} P
  let up : P ⥤ L := Canon.UniverseLift.up P
  let down : L ⥤ P := Canon.UniverseLift.downFunctor P
  have hup : Canon.IsRightExactLinear k up := Canon.UniverseLift.isRightExactLinear_up P k
  have hdown : Canon.IsRightExactLinear k down :=
    have : down.Linear k := { map_smul := fun _ _ => rfl }
    ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨G, hG, ⟨α⟩⟩ := hB.exists_iso Q B' hB'.isRightExactBilinear
  obtain ⟨H, hH, ⟨β⟩⟩ := hB'.exists_iso L (B ⋙ (Functor.whiskeringRight D P L).obj up)
    ⟨fun X => (hB.isRightExactBilinear.rightExactLinear_left X).comp hup,
      fun Y => ((hB.isRightExactBilinear.rightExactLinear_right Y).comp hup).of_iso (Iso.refl _)⟩
  obtain ⟨a⟩ := nonempty_iso hB (hG.comp hH) hup
    ((Functor.isoWhiskerRight α ((Functor.whiskeringRight D Q L).obj H) :) ≪≫ β)
  obtain ⟨b⟩ := nonempty_iso hB' (hH.comp (hdown.comp hG)) (⟨inferInstance, inferInstance,
      inferInstance⟩ : Canon.IsRightExactLinear k (𝟭 Q))
    ((Functor.isoWhiskerRight β ((Functor.whiskeringRight D L Q).obj (down ⋙ G)) :) ≪≫ α)
  refine ⟨G, ?_, hG, ⟨α⟩⟩
  exact (CategoryTheory.Equivalence.mk G (H ⋙ down)
    ((Functor.isoWhiskerRight a down).symm :) b).isEquivalence_functor

end Universal

section Model

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D]
  {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P]
  {m n : ℕ} {s : Fin m → C} {t : Fin n → D}

attribute [local instance] Mat_.linear

/-- The pairing with values in a category of graded spaces with prescribed universes. -/
theorem exists_model (hs : Canon.IsSplittingFamily k s) (ht : Canon.IsSplittingFamily k t) :
    ∃ (Q : Type (max u₁ u₂ u₃ v₁ v₂ v₃ w)) (_ : Category.{max v₁ v₂ v₃ w} Q) (_ : Abelian Q)
      (_ : Linear k Q) (B : C ⥤ D ⥤ Q), Canon.IsDeligneProduct k B ∧
        Canon.IsSplittingFamily k fun p : Fin m × Fin n => (B.obj (s p.1)).obj (t p.2) := by
  have := hs.isSemisimpleCategory
  have := ht.isSemisimpleCategory
  let Φ : Canon.GradedVect k (Fin m × Fin n) ⥤ Mat_ (Canon.LinearTensor k C D) :=
    Canon.gradedLines fun l : Fin m × Fin n => ⟨s l.1, t l.2⟩
  have : Φ.IsEquivalence :=
    Canon.gradedLines_isEquivalence (Canon.LinearTensor.isSplittingFamily hs ht)
  let Q := Canon.GradedVect.SmallModel.{max u₁ u₂ u₃ v₁ v₂ v₃ w} k (Fin m × Fin n)
  let T : Q ⥤ Mat_ (Canon.LinearTensor k C D) :=
    Canon.GradedVect.SmallModel.toGradedVect.{max u₁ u₂ u₃ v₁ v₂ v₃ w, w, max v₁ v₂ v₃} k
      (Fin m × Fin n) ⋙ Φ
  have : T.IsEquivalence := inferInstanceAs (Canon.GradedVect.SmallModel.toGradedVect.{_, w,
    max v₁ v₂ v₃} k (Fin m × Fin n) ⋙ Φ).IsEquivalence
  have : T.Additive := inferInstanceAs (Canon.GradedVect.SmallModel.toGradedVect.{_, w,
    max v₁ v₂ v₃} k (Fin m × Fin n) ⋙ Φ).Additive
  have : T.Linear k := inferInstanceAs ((Canon.GradedVect.SmallModel.toGradedVect.{_, w,
    max v₁ v₂ v₃} k (Fin m × Fin n) ⋙ Φ).Linear k)
  let e := T.asEquivalence
  have : e.functor.Additive := ‹T.Additive›
  have : e.functor.Linear k := ‹T.Linear k›
  have : e.inverse.Linear k := inferInstance
  let H : Canon.LinearTensor k C D ⥤ Q := Mat_.embedding _ ⋙ e.inverse
  have : H.Additive := inferInstanceAs (Mat_.embedding _ ⋙ e.inverse).Additive
  have : H.Linear k := inferInstanceAs ((Mat_.embedding _ ⋙ e.inverse).Linear k)
  have hu : Canon.IsSplittingFamily k fun l : Fin m × Fin n => H.obj ⟨s l.1, t l.2⟩ :=
    (Canon.GradedVect.isSplittingFamily_single.map_of_isEquivalence Φ).map_of_isEquivalence
      e.inverse
  have := hu.isSemisimpleCategory
  let B : C ⥤ D ⥤ Q := Canon.LinearTensor.pair k C D ⋙ (Functor.whiskeringRight D _ Q).obj H
  have hB : Canon.IsRightExactBilinear k B := by
    refine ⟨fun X => ?_, fun Y => ?_⟩
    · have : ((Canon.LinearTensor.pair k C D).obj X).Additive := ⟨TensorProduct.tmul_add _ _ _⟩
      have : ((Canon.LinearTensor.pair k C D).obj X).Linear k :=
        ⟨fun g c => TensorProduct.tmul_smul c (𝟙 X) g⟩
      have : (B.obj X).Additive :=
        inferInstanceAs ((Canon.LinearTensor.pair k C D).obj X ⋙ H).Additive
      exact ⟨this, inferInstanceAs (((Canon.LinearTensor.pair k C D).obj X ⋙ H).Linear k),
        Canon.preservesFiniteColimits_of_isSemisimpleCategory _⟩
    · have : ((Canon.LinearTensor.pair k C D).flip.obj Y).Additive :=
        ⟨TensorProduct.add_tmul _ _ _⟩
      have : ((Canon.LinearTensor.pair k C D).flip.obj Y).Linear k :=
        ⟨fun f c => (TensorProduct.smul_tmul' c f _).symm⟩
      have : (B.flip.obj Y).Additive :=
        inferInstanceAs ((Canon.LinearTensor.pair k C D).flip.obj Y ⋙ H).Additive
      exact ⟨this, inferInstanceAs (((Canon.LinearTensor.pair k C D).flip.obj Y ⋙ H).Linear k),
        Canon.preservesFiniteColimits_of_isSemisimpleCategory _⟩
  exact ⟨Q, inferInstance, inferInstance, inferInstance, B,
    Canon.isDeligneProduct_of_isSplittingFamily B hB hs ht hu, hu⟩

/-- A universal bifunctor on split categories carries the pairs of members of the two families to a
splitting family. -/
theorem isSplittingFamily_of_isDeligneProduct (hs : Canon.IsSplittingFamily k s)
    (ht : Canon.IsSplittingFamily k t) {B : C ⥤ D ⥤ P} (hB : Canon.IsDeligneProduct k B) :
    Canon.IsSplittingFamily k fun p : Fin m × Fin n => (B.obj (s p.1)).obj (t p.2) := by
  obtain ⟨Q, _, _, _, B', hB', hu⟩ := exists_model.{w, v₁, v₂, v₃, u₁, u₂, u₃} hs ht
  obtain ⟨G, hG, hlin, ⟨α⟩⟩ := exists_isEquivalence hB hB'
  have := hlin.additive
  have := hlin.linear
  exact Canon.IsSplittingFamily.of_fullyFaithful G
    (Canon.isSplittingFamily_of_iso hu fun p => ((α.app (s p.1)).app (t p.2)).symm)

end Model

section Main

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Abelian C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Abelian D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Abelian E] [Linear k E]
  {m n : ℕ} {s : Fin m → C} {t : Fin n → D} {T : C × D ⥤ E}

/-- A completion under finite direct sums is bilinear, and its values on the pairs of members of
two splitting families split it. -/
theorem isRightExactBilinear_and_isSplittingFamily (hs : Canon.IsSplittingFamily k s)
    (ht : Canon.IsSplittingFamily k t) (h : TensorCat.IsDeligneProduct k T) :
    Canon.IsRightExactBilinear k (Functor.curry.obj T) ∧
      Canon.IsSplittingFamily k fun p : Fin m × Fin n => T.obj (s p.1, t p.2) := by
  have := hs.isSemisimpleCategory
  have := ht.isSemisimpleCategory
  have hB : Canon.IsRightExactBilinear k (Functor.curry.obj T) := by
    refine ⟨fun X => ?_, fun Y => ?_⟩
    · have : ((Functor.curry.obj T).obj X).Additive := ⟨fun {Y Y' g g'} => by
        obtain ⟨e, he⟩ := h.exists_homEquiv X X Y Y'
        simp only [Functor.curry_obj_obj_map]
        rw [← he, ← he, ← he, TensorProduct.tmul_add, map_add]⟩
      exact ⟨this, ⟨fun {Y Y'} g c => by
        obtain ⟨e, he⟩ := h.exists_homEquiv X X Y Y'
        simp only [Functor.curry_obj_obj_map]
        rw [← he, ← he, TensorProduct.tmul_smul, map_smul]⟩,
        Canon.preservesFiniteColimits_of_isSemisimpleCategory _⟩
    · have : ((Functor.curry.obj T).flip.obj Y).Additive := ⟨fun {X X' f f'} => by
        obtain ⟨e, he⟩ := h.exists_homEquiv X X' Y Y
        simp only [Functor.flip_obj_map, Functor.curry_obj_map_app]
        rw [← he, ← he, ← he, TensorProduct.add_tmul, map_add]⟩
      exact ⟨this, ⟨fun {X X'} f c => by
        obtain ⟨e, he⟩ := h.exists_homEquiv X X' Y Y
        simp only [Functor.flip_obj_map, Functor.curry_obj_map_app]
        rw [← he, ← he, ← TensorProduct.smul_tmul', map_smul]⟩,
        Canon.preservesFiniteColimits_of_isSemisimpleCategory _⟩
  have := fun X => (hB.rightExactLinear_left X).additive
  have := fun X => (hB.rightExactLinear_left X).linear
  have := fun Y => (hB.rightExactLinear_right Y).additive
  have := fun Y => (hB.rightExactLinear_right Y).linear
  let L : Canon.LinearTensor k C D ⥤ E := Canon.LinearTensor.lift (Functor.curry.obj T)
  have hL := Canon.LinearTensor.isSplittingFamily hs ht
  have key (X Y : Canon.LinearTensor k C D) : Function.Bijective fun f : X ⟶ Y => L.map f := by
    obtain ⟨e, he⟩ := h.exists_homEquiv X.1 Y.1 X.2 Y.2
    refine (funext fun f => ?_ : (fun f : X ⟶ Y => L.map f) = e) ▸ e.bijective
    induction f using Canon.LinearTensor.hom_induction with
    | zero => exact (L.map_zero X Y).trans (map_zero e).symm
    | homMk a b =>
      refine Eq.trans ?_ (he a b).symm
      simp [L, ← Functor.map_comp]
    | add a b ha hb => exact L.map_add.trans ((congrArg₂ (· + ·) ha hb).trans (map_add e a b).symm)
  refine ⟨hB, fun p q hpq f => ?_, fun p f => ?_, fun p h0 => hL.id_ne_zero p ((key _ _).1 ?_),
    fun Z => ?_⟩
  · obtain ⟨g, rfl⟩ := (key ⟨s p.1, t p.2⟩ ⟨s q.1, t q.2⟩).2 f
    exact (congrArg L.map (hL.eq_zero p q hpq g)).trans (L.map_zero _ _)
  · obtain ⟨g, rfl⟩ := (key ⟨s p.1, t p.2⟩ ⟨s p.1, t p.2⟩).2 f
    obtain ⟨c, rfl⟩ := hL.exists_smul p g
    exact ⟨c, (L.map_smul _ _).trans (congrArg (c • ·) (L.map_id _))⟩
  · exact (L.map_id _).trans (h0.trans (L.map_zero ⟨s p.1, t p.2⟩ ⟨s p.1, t p.2⟩).symm)
  · obtain ⟨n, X, Y, b, ⟨hb⟩, ⟨e⟩⟩ := h.exists_biproduct Z
    refine Canon.id_mem_span_of_retract e.inv e.hom e.inv_hom_id ?_
    rw [← IsBilimit.total hb]
    refine Submodule.sum_mem _ fun a _ => ?_
    obtain ⟨r, i, p, q, hX⟩ := hL.exists_sum_eq_id ⟨X a, Y a⟩
    have hX' : ∑ c, L.map (p c) ≫ L.map (q c) = 𝟙 (L.obj ⟨X a, Y a⟩) := by
      simp only [← L.map_comp, ← L.map_sum, hX, L.map_id]
    refine (comp_eq_sum (b.π a) (b.ι a) (fun c => L.map (p c)) (fun c => L.map (q c)) hX') ▸ ?_
    exact Submodule.sum_mem _ fun c _ => Submodule.subset_span ⟨i c, _, _, rfl⟩

/-- Let `C` and `D` be abelian linear categories, split by finitely many simple objects with scalar
endomorphisms, and let `T` be a functor from `C × D` to an abelian linear category. It is a
completion under finite direct sums, in the sense of `TensorCat.IsDeligneProduct`, exactly when it
has the universal property of Deligne's tensor product, in the sense of
`Canon.IsDeligneProduct`. -/
theorem isDeligneProduct_iff (hs : Canon.IsSplittingFamily k s) (ht : Canon.IsSplittingFamily k t) :
    TensorCat.IsDeligneProduct k T ↔ Canon.IsDeligneProduct k (Functor.curry.obj T) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hB, hu⟩ := isRightExactBilinear_and_isSplittingFamily hs ht h
    have := hu.isSemisimpleCategory
    exact Canon.isDeligneProduct_of_isSplittingFamily _ hB hs ht hu
  · have hu := isSplittingFamily_of_isDeligneProduct hs ht h
    have hB := h.isRightExactBilinear
    have := fun X => (hB.rightExactLinear_left X).additive
    have := fun X => (hB.rightExactLinear_left X).linear
    have := fun Y => (hB.rightExactLinear_right Y).additive
    have := fun Y => (hB.rightExactLinear_right Y).linear
    have hL := Canon.LinearTensor.isSplittingFamily hs ht
    refine ⟨Abelian.hasFiniteBiproducts, fun X X' Y Y' => ?_, fun Z => ?_⟩
    · refine ⟨LinearEquiv.ofBijective
        (Canon.LinearTensor.liftMap (Functor.curry.obj T) ⟨X, Y⟩ ⟨X', Y'⟩)
        (map_bijective_of_isSplittingFamily (Canon.LinearTensor.lift (Functor.curry.obj T)) hL hu
          ⟨X, Y⟩ ⟨X', Y'⟩), fun f g => ?_⟩
      refine (Canon.LinearTensor.lift_map_homMk (Functor.curry.obj T) (X := ⟨X, Y⟩)
        (Y := ⟨X', Y'⟩) f g).trans ?_
      simp [← Functor.map_comp]
    · obtain ⟨r, i, b, hb, hpt⟩ := hu.exists_fin_bicone Z
      exact ⟨r, fun a => s (i a).1, fun a => t (i a).2, b, hb, ⟨eqToIso hpt⟩⟩

end Main

end Published2.Links.DeligneProduct
