/-
The completion of a premultifusion 2-category with direct sums.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Extended
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Premultifusion
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Completion.Monads

/-!
# Completions of linear Gray monoids with direct sums

Let a premultifusion 2-category `D` be embedded in a linear Gray monoid `D'` with direct sums of
1-morphisms and of the objects of `D`, which it generates additively.  Then the completion of `D'`
is multifusion and weakly equivalent to `D`.

* `FurtherProofs.MultifusionClassification.IsAdditivelyDense.isWeakEquivalence_comp`: additively
  dense functors followed by dense embeddings are weak equivalences.
* `FurtherProofs.MultifusionClassification.IsPremultifusion.isMultifusion_completion`: the
  completion is multifusion.
-/

universe w u v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion TensorCat Limits
open FurtherProofs.GrayCategories ShortProofs.WeakEquivalence

namespace FurtherProofs.MultifusionClassification

/-- An idempotent complete category has direct sums if its objects are retracts of the values of an
additive functor from a category with direct sums. -/
theorem hasFiniteBiproducts_of_retracts {A : Type u₁} [Category.{v₁} A] [Preadditive A]
    [HasFiniteBiproducts A] {C : Type u₂} [Category.{v₂} C] [Preadditive C] [IsIdempotentComplete C]
    (K : A ⥤ C) [K.Additive] (h : ∀ c, ∃ a, Nonempty (Retract c (K.obj a))) :
    HasFiniteBiproducts C := by
  refine hasFiniteBiproducts_of_orthogonal fun n c => ?_
  choose a r using fun j => h (c j)
  refine ⟨K.obj (⨁ a), fun j => (r j).some.i ≫ K.map (biproduct.ι a j),
    fun j => K.map (biproduct.π a j) ≫ (r j).some.r, fun j => ?_, fun j j' hj => ?_⟩
  · rw [Category.assoc, ← K.map_comp_assoc, biproduct.ι_π_self, K.map_id, Category.id_comp,
      (r j).some.retract]
  · rw [Category.assoc, ← K.map_comp_assoc, biproduct.ι_π_ne _ hj, K.map_zero, zero_comp, comp_zero]

/-- A summand of a sum of values of an additive functor is a retract of a value. -/
theorem exists_retract_of_sum {A : Type u₁} [Category.{v₁} A] [Preadditive A]
    [HasFiniteBiproducts A] {C : Type u₂} [Category.{v₂} C] [Preadditive C] (K : A ⥤ C)
    [K.Additive] {c : C} {T : Type*} [Fintype T] {a : T → A} {s : ∀ t, c ⟶ K.obj (a t)}
    {r : ∀ t, K.obj (a t) ⟶ c} (h : ∑ t, s t ≫ r t = 𝟙 c) :
    ∃ b, Nonempty (Retract c (K.obj b)) := by
  classical
  have e (t t' : T) : (s t ≫ K.map (biproduct.ι a t)) ≫ K.map (biproduct.π a t') ≫ r t' =
      if t = t' then s t ≫ r t else 0 := by
    rw [Category.assoc, ← K.map_comp_assoc]
    split_ifs with ht
    · subst ht
      rw [biproduct.ι_π_self, K.map_id, Category.id_comp]
    · rw [biproduct.ι_π_ne _ ht, K.map_zero, zero_comp, comp_zero]
  refine ⟨⨁ a, ⟨⟨∑ t, s t ≫ K.map (biproduct.ι a t), ∑ t, K.map (biproduct.π a t) ≫ r t, ?_⟩⟩⟩
  rw [Preadditive.sum_comp, ← h]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_congr rfl fun t' _ => e t t']
  simp

variable {k : Type w} [Field k] {ι : Type} {D D' : LinearGrayCat.{w, u} k ι}

/-- The target of a dense embedding has direct sums of 1-morphisms if its source has them and its
idempotents split. -/
theorem IsDenseEmbedding.hasFiniteBiproducts {Φ : LinearGrayCat.Functor D D'}
    (hΦ : IsDenseEmbedding Φ) {i j : ι} (h : ∀ x y : D.hom i j, HasFiniteBiproducts (x ⟶ y))
    (y y' : D'.hom i j) [IsIdempotentComplete (y ⟶ y')] : HasFiniteBiproducts (y ⟶ y') := by
  obtain ⟨x, l, r, ⟨s⟩⟩ := hΦ.exists_retract_id y
  obtain ⟨x', l', r', ⟨s'⟩⟩ := hΦ.exists_retract_id y'
  have := h x x'
  have := ((Φ.fn i j).linear x x').1
  have : (precomp y' l).Additive := ⟨LocallyLinear.whiskerLeft_add (k := k) l _ _⟩
  have : (postcomp (Φ.obj i j x) r').Additive :=
    ⟨fun {_ _ η θ} => LocallyLinear.add_whiskerRight (k := k) η θ r'⟩
  refine hasFiniteBiproducts_of_retracts ((Φ.fn i j).map x x' ⋙ postcomp _ r' ⋙ precomp _ l)
    fun c => ?_
  obtain ⟨g, ⟨t⟩⟩ := hΦ.exists_retract (r ≫ c ≫ l')
  refine ⟨g, ⟨?_⟩⟩
  have u₁ : Retract c ((l ≫ r) ≫ c) :=
    (Retract.ofIso (λ_ c).symm).trans (s.map (postcomp _ c))
  have u₂ : Retract ((l ≫ r) ≫ c) (((l ≫ r) ≫ c) ≫ l' ≫ r') :=
    (Retract.ofIso (ρ_ _).symm).trans (s'.map (precomp _ _))
  exact u₁.trans (u₂.trans ((Retract.ofIso (α_ _ _ _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso l
    (whiskerLeftIso r (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm))).trans
      (t.map (postcomp _ r' ⋙ precomp _ l))))

/-- **An additively dense functor followed by a dense embedding is a weak equivalence** if it is
bijective on 2-morphisms and its source has direct sums of 1-morphisms and split idempotents. -/
theorem IsAdditivelyDense.isWeakEquivalence_comp {Φ : LinearGrayCat.Functor D D'}
    (hΦ : IsAdditivelyDense Φ) (hf : ∀ {i j : ι} (x y : D.hom i j), ((Φ.fn i j).map x y).Full)
    (hf' : ∀ {i j : ι} (x y : D.hom i j), ((Φ.fn i j).map x y).Faithful)
    (h : ∀ {i j : ι} (x y : D.hom i j), HasFiniteBiproducts (x ⟶ y))
    (h' : ∀ {i j : ι} (x y : D.hom i j), IsIdempotentComplete (x ⟶ y))
    {D'' : LinearGrayCat.{w, u} k ι} {Ψ : LinearGrayCat.Functor D' D''} (hΨ : IsDenseEmbedding Ψ) :
    (Φ.comp Ψ).IsWeakEquivalence where
  isEquivalence i j x y := by
    have := hf x y
    have := hf' x y
    have := hΨ.full (Φ.obj i j x) (Φ.obj i j y)
    have := hΨ.faithful (Φ.obj i j x) (Φ.obj i j y)
    have := h x y
    have := h' x y
    have := ((Φ.fn i j).linear x y).1
    let F := (Φ.fn i j).map x y ⋙ (Ψ.fn i j).map _ _
    have : F.EssSurj := ⟨fun c => by
      obtain ⟨g, ⟨r⟩⟩ := hΨ.exists_retract c
      obtain ⟨n, f, s, p, hs⟩ := hΦ.exists_sum g
      obtain ⟨a, ⟨r'⟩⟩ := exists_retract_of_sum ((Φ.fn i j).map x y) hs
      exact F.essImage_of_retract (r.trans (r'.map ((Ψ.fn i j).map _ _)))⟩
    exact { : F.IsEquivalence }
  generates i j := (hΨ.generates i j).trans fun z => (hΦ.generates i j z).map (Ψ.fn i j)

/-- **The completion of a linear Gray monoid with direct sums that a premultifusion 2-category
generates additively is multifusion.** -/
theorem IsPremultifusion.isMultifusion_completion {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {D D' : LinearGrayCat.{u, u} k (Fin 1)} (hD : IsPremultifusion D)
    {Φ : LinearGrayCat.Functor D D'} (hΦ : IsAdditivelyDense Φ)
    (hf : ∀ {i j : Fin 1} (x y : D.hom i j), ((Φ.fn i j).map x y).Full)
    (hf' : ∀ {i j : Fin 1} (x y : D.hom i j), ((Φ.fn i j).map x y).Faithful)
    (h₁ : ∀ y y' : D'.hom 0 0, HasFiniteBiproducts (y ⟶ y'))
    (h₂ : ∀ {n : ℕ} (x : Fin n → D.hom 0 0),
      Nonempty (FamilyDirectSum fun s => (Φ.obj 0 0 (x s) : D'.hom 0 0))) :
    (Φ.comp (completionInclusion.app D')).IsWeakEquivalence ∧
      (completion.obj D').IsMultifusion := by
  have hΨ := isDenseEmbedding_completionInclusion D'
  have h₀ {i j : Fin 1} (x y : D.hom i j) : Linear.IsFiniteSemisimple k (x ⟶ y) := by
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    exact hD.isFiniteSemisimple x y
  have hE := hΦ.isWeakEquivalence_comp hf hf' (fun x y => (h₀ x y).1.toHasFiniteBiproducts)
    (fun x y => (h₀ x y).1.toIsIdempotentComplete) hΨ
  refine ⟨hE, hD.isMultifusion hE (fun y y' => ?_) (isIdempotentComplete_completion D')
    fun x => ?_⟩
  · have := isIdempotentComplete_completion D' y y'
    exact hΨ.hasFiniteBiproducts h₁ y y'
  · obtain ⟨S⟩ := h₂ x
    exact ⟨S.map (toPseudofunctor ((completionInclusion.app D').fn 0 0)) fun a b =>
      (((completionInclusion.app D').fn 0 0).linear a b).1,
      fun p M hp => exists_monadSplitting_completion D' S.pt p (M := M) hp⟩

end FurtherProofs.MultifusionClassification
