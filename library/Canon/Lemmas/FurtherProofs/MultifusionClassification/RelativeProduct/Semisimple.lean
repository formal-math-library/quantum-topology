import Canon.Lemmas.Ostrik.ModuleSection
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Multifusion.SemisimpleAlong
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Slide

/-!
# Semisimplicity of relative tensor products

The idempotent completion of the category of 1-morphisms between two objects of a relative tensor
product is finite semisimple if the categories of 1-morphisms of the factors are.

Let `m` generate the 1-morphisms of the second factor over the braided multifusion category `E`,
with its algebra `A` of internal endomorphisms.  The pairs `(f, m)` generate the 1-morphisms of the
product, and the 2-morphisms from `(f, m)` to `(f', m)` are the 2-morphisms from `f` to `f' ≫ A`.

## Main definitions

* `withSecond m`: the functor `f ↦ (f, m)`.

## Main results

* `hasFiniteBiproducts_of_retracts`: finite biproducts from orthogonal retracts.
* `isFiniteSemisimple_of_factors`: the completion is finite semisimple.
-/

universe w u v v' u'

open CategoryTheory Bicategory HigherFusion TensorCat Limits

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MonoidalCategory (tensorObj)
open MultifusionClassification (centralAct isFiniteSemisimple_of_section)

/-- An idempotent complete preadditive category has finite biproducts if any two objects are
orthogonal retracts of a third. -/
theorem hasFiniteBiproducts_of_retracts {B : Type u'} [Category.{v'} B] [Preadditive B]
    [IsIdempotentComplete B] [Nonempty B] (h : ∀ b b' : B, ∃ (c : B) (r : Retract b c)
      (r' : Retract b' c), r.i ≫ r'.r = 0 ∧ r'.i ≫ r.r = 0) : HasFiniteBiproducts B := by
  have hz : HasZeroObject B := by
    obtain ⟨y, i, e, hi, he⟩ := IsIdempotentComplete.idempotents_split (Classical.arbitrary B) 0
      zero_comp
    refine ⟨y, (IsZero.iff_id_eq_zero y).2 ?_⟩
    have h : (i ≫ e) ≫ i ≫ e = i ≫ (e ≫ i) ≫ e := by simp only [Category.assoc]
    rwa [he, zero_comp, comp_zero, hi, Category.comp_id] at h
  have hb : HasBinaryBiproducts B := ⟨fun b b' => by
    obtain ⟨c, r, r', h₁, h₂⟩ := h b b'
    obtain ⟨y, i, e, hi, he⟩ := IsIdempotentComplete.idempotents_split c
      (r.r ≫ r.i + r'.r ≫ r'.i) (by simp [reassoc_of% h₁, reassoc_of% h₂])
    refine hasBinaryBiproduct_of_total
      { pt := y, fst := i ≫ r.r, snd := i ≫ r'.r, inl := r.i ≫ e, inr := r'.i ≫ e
        inl_fst := by simp [reassoc_of% he, reassoc_of% h₁]
        inl_snd := by simp [reassoc_of% he, h₁]
        inr_fst := by simp [reassoc_of% he, h₂]
        inr_snd := by simp [reassoc_of% he, reassoc_of% h₂] } ?_
    have : i ≫ (r.r ≫ r.i + r'.r ≫ r'.i) ≫ e = 𝟙 y := by
      rw [← he, Category.assoc, hi, Category.comp_id, hi]
    simpa using this⟩
  have : HasFiniteProducts B := hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {X D : CentralCat.{w, u} k ι E} {i j : ι} {P Q : (relativeProduct X D).hom i j}

/-- The pairs with a fixed 1-morphism of the second factor. -/
noncomputable def withSecond (m : Pair.snd P ⟶ Pair.snd Q) :
    (Pair.fst P ⟶ Pair.fst Q) ⥤ (P ⟶ Q) where
  obj f := pairHom f m
  map a := pairMap a (𝟙 m)
  map_comp a b := (congrArg (pairMap _) (Category.comp_id _).symm).trans (pairMap_comp a _ b _)

instance (m : Pair.snd P ⟶ Pair.snd Q) : (withSecond (X := X) m).Additive :=
  ⟨fun {_ _ a b} => (congrArg (· ≫ _) (Preadditive.add_comp _ _ _ a b _)).trans
    (Preadditive.add_comp _ _ _ _ _ _)⟩

instance (m : Pair.snd P ⟶ Pair.snd Q) : (withSecond (X := X) m).Linear k :=
  ⟨fun a c => (congrArg (· ≫ _) (Linear.smul_comp _ _ _ c a _)).trans
    (Linear.smul_comp _ _ _ _ _ _)⟩

section

variable {A : E} {m : Pair.snd P ⟶ Pair.snd Q}

/-- An action on the 1-morphism of the second factor gives one on the pairs. -/
noncomputable def pairAction (v : act D (Pair.snd P) A ≫ m ⟶ m) :
    postcomp (Pair.fst P) (act X (Pair.fst Q) A) ⋙ withSecond m ⟶ withSecond m where
  app f := slide A f m ≫ pairMap (𝟙 f) v
  naturality _ _ a := (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (slide_natural_left A a m)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (pairMap_exchange a v)).trans (Category.assoc _ _ _).symm)))

/-- The 2-morphisms between pairs come from 2-morphisms of the first factor if those of the second
factor come from an algebra. -/
theorem exists_pairMap {v : act D (Pair.snd P) A ≫ m ⟶ m}
    (h : ∀ e : E, Function.Surjective fun g : e ⟶ A => (centralAct D (Pair.snd P)).map g ▷ m ≫ v)
    {f f' : Pair.fst P ⟶ Pair.fst Q} (t : pairHom f m ⟶ pairHom f' m) :
    ∃ a : f ⟶ f' ≫ act X (Pair.fst Q) A,
      pairMap a (𝟙 m) ≫ slide A f' m ≫ pairMap (𝟙 f') v = t := by
  obtain ⟨e, x, y, ht⟩ := exists_isTensor t
  obtain ⟨a, b, rfl, rfl, rfl⟩ := id ht
  obtain ⟨g, rfl⟩ := h e b
  refine ⟨a ≫ f' ◁ (centralAct X (Pair.fst Q)).map g, (ht.eq_of_moves
    ((isPair_pairMap _ _).comp_tensor ((isTensor_slide A f' m).comp (isPair_pairMap _ _))) g
      ?_ ?_).symm⟩
  · rw [cell_comp, ← left_cell, cell_id, map_one, mul_one, mul_one]
    rfl
  · rw [cell_comp, ← right_cell, cell_id, map_one, one_mul, one_mul]
    rfl

variable {v : act D (Pair.snd P) A ≫ m ⟶ m} {s : m ⟶ act D (Pair.snd P) A ≫ m}
  {q : tensorObj A A ⟶ A}

theorem pairAction_mul (h : actMul D (Pair.snd P) q ▷ m ≫ v =
    (α_ _ _ _).hom ≫ act D (Pair.snd P) A ◁ v ≫ v) (f : Pair.fst P ⟶ Pair.fst Q) :
    (withSecond m).map ((α_ f _ _).hom ≫ f ◁ actMul X (Pair.fst Q) q) ≫ (pairAction v).app f =
      (pairAction v).app (f ≫ act X (Pair.fst Q) A) ≫ (pairAction v).app f := by
  have h₁ : pairMap (𝟙 f) ((α_ _ _ _).inv ≫ actMul D (Pair.snd P) q ▷ m) ≫ pairMap (𝟙 f) v =
      pairMap (𝟙 f) (act D (Pair.snd P) A ◁ v) ≫ pairMap (𝟙 f) v := by
    rw [pairMap_snd, pairMap_snd, Category.assoc, h, Iso.inv_hom_id_assoc]
  have h₂ : slide A f (act D (Pair.snd P) A ≫ m) ≫ pairMap (𝟙 f) (act D (Pair.snd P) A ◁ v) =
    pairMap (𝟙 _) v ≫ slide A f m := (slide_natural_right A f v).symm
  change pairMap ((α_ f _ _).hom ≫ f ◁ actMul X (Pair.fst Q) q) (𝟙 m) ≫ slide A f m ≫
    pairMap (𝟙 f) v = (slide A (f ≫ act X (Pair.fst Q) A) m ≫ pairMap (𝟙 _) v) ≫ slide A f m ≫
      pairMap (𝟙 f) v
  rw [reassoc_of% slide_mul f m q, h₁, reassoc_of% h₂]
  simp only [Category.assoc]

/-- A section of an action on the 1-morphism of the second factor gives one on the pairs. -/
noncomputable def pairSection (s : m ⟶ act D (Pair.snd P) A ≫ m) :
    withSecond m ⟶ postcomp (Pair.fst P) (act X (Pair.fst Q) A) ⋙ withSecond m where
  app f := pairMap (𝟙 f) s ≫ (slideIso A f m).inv
  naturality f f' a := by
    have h : (slideIso A f m).inv ≫ pairMap (a ▷ act X (Pair.fst Q) A) (𝟙 m) =
        pairMap a (𝟙 _) ≫ (slideIso A f' m).inv :=
      (slideIso A f m).inv_comp_eq.2 (((slideIso A f' m).eq_comp_inv.2
        (slide_natural_left A a m)).trans (Category.assoc _ _ _))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (pairMap_exchange a s)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h.symm).trans (Category.assoc _ _ _).symm)))

theorem pairSection_pairAction (h : s ≫ v = 𝟙 m) : pairSection s ≫ pairAction v = 𝟙 _ := by
  refine NatTrans.ext (funext fun f => ?_)
  change (pairMap (𝟙 f) s ≫ (slideIso A f m).inv) ≫ (slideIso A f m).hom ≫ pairMap (𝟙 f) v = 𝟙 _
  rw [Category.assoc, Iso.inv_hom_id_assoc, pairMap_snd, h]
  rfl

theorem pairAction_pairSection (h : v ≫ s =
    act D (Pair.snd P) A ◁ s ≫ (α_ _ _ _).inv ≫ actMul D (Pair.snd P) q ▷ m)
    (f : Pair.fst P ⟶ Pair.fst Q) :
    (pairAction v).app f ≫ (pairSection s).app f = (pairSection s).app (f ≫ act X (Pair.fst Q) A) ≫
      (withSecond m).map ((α_ f _ _).hom ≫ f ◁ actMul X (Pair.fst Q) q) := by
  have h₁ : (slideIso A (f ≫ act X (Pair.fst Q) A) m).inv ≫
      pairMap ((α_ f _ _).hom ≫ f ◁ actMul X (Pair.fst Q) q) (𝟙 m) =
        slide A f (act D (Pair.snd P) A ≫ m) ≫
          pairMap (𝟙 f) ((α_ _ _ _).inv ≫ actMul D (Pair.snd P) q ▷ m) ≫ (slideIso A f m).inv := by
    refine (Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv (slideIso A f m)).2 (slide_mul f m q)).trans ?_)
    simp only [Category.assoc]
    rfl
  have h₂ : pairMap (𝟙 _) s ≫ slide A f (act D (Pair.snd P) A ≫ m) =
    slide A f m ≫ pairMap (𝟙 f) (act D (Pair.snd P) A ◁ s) := slide_natural_right A f s
  have h₃ : pairMap (𝟙 f) v ≫ pairMap (𝟙 f) s = pairMap (𝟙 f) (act D (Pair.snd P) A ◁ s) ≫
      pairMap (𝟙 f) ((α_ _ _ _).inv ≫ actMul D (Pair.snd P) q ▷ m) := by
    rw [pairMap_snd, pairMap_snd, h]
  change (slide A f m ≫ pairMap (𝟙 f) v) ≫ pairMap (𝟙 f) s ≫ (slideIso A f m).inv =
    (pairMap (𝟙 (f ≫ act X (Pair.fst Q) A)) s ≫ (slideIso A (f ≫ act X (Pair.fst Q) A) m).inv) ≫
      pairMap ((α_ f _ _).hom ≫ f ◁ actMul X (Pair.fst Q) q) (𝟙 m)
  simp only [Category.assoc]
  rw [reassoc_of% h₃, h₁, reassoc_of% h₂]

end

section

variable {B : Type u'} [Category.{v'} B] [Preadditive B] [IsIdempotentComplete B]
  (I : (P ⟶ Q) ⥤ B) [I.Additive]

/-- An idempotent complete category with a dense functor from the 1-morphisms between two pairs has
finite biproducts if those of the factors do. -/
theorem hasFiniteBiproducts_of_factors [HasFiniteBiproducts (Pair.fst P ⟶ Pair.fst Q)]
    [HasFiniteBiproducts (Pair.snd P ⟶ Pair.snd Q)]
    (hI : ∀ b : B, ∃ p : P ⟶ Q, Nonempty (Retract b (I.obj p))) : HasFiniteBiproducts B := by
  have := hasBinaryBiproducts_of_finite_biproducts (Pair.fst P ⟶ Pair.fst Q)
  have := hasBinaryBiproducts_of_finite_biproducts (Pair.snd P ⟶ Pair.snd Q)
  obtain ⟨z, -⟩ := hasZeroObject_of_hasFiniteBiproducts (Pair.fst P ⟶ Pair.fst Q)
  obtain ⟨z', -⟩ := hasZeroObject_of_hasFiniteBiproducts (Pair.snd P ⟶ Pair.snd Q)
  have h₀ {f f' : Pair.fst P ⟶ Pair.fst Q} {g g' : Pair.snd P ⟶ Pair.snd Q} {a : f ⟶ f'}
      (ha : a = 0) (b : g ⟶ g') : pairMap a b = 0 := by
    subst ha
    exact (congrArg (· ≫ _) zero_comp).trans zero_comp
  have : Nonempty B := ⟨I.obj (pairHom z z')⟩
  refine hasFiniteBiproducts_of_retracts fun b b' => ?_
  obtain ⟨p, ⟨r⟩⟩ := hI b
  obtain ⟨p', ⟨r'⟩⟩ := hI b'
  let c : P ⟶ Q := pairHom (PairHom.fst p ⊞ PairHom.fst p') (PairHom.snd p ⊞ PairHom.snd p')
  let ρ : Retract p c := pairRetract (q := c) ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩
    ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩
  let ρ' : Retract p' c := pairRetract (q := c) ⟨biprod.inr, biprod.snd, biprod.inr_snd⟩
    ⟨biprod.inr, biprod.snd, biprod.inr_snd⟩
  have h₁ : ρ.i ≫ ρ'.r = 0 := (pairMap_comp _ _ _ _).symm.trans (h₀ biprod.inl_snd _)
  have h₂ : ρ'.i ≫ ρ.r = 0 := (pairMap_comp _ _ _ _).symm.trans (h₀ biprod.inr_fst _)
  refine ⟨I.obj c, r.trans (ρ.map I), r'.trans (ρ'.map I), ?_, ?_⟩
  · change (r.i ≫ I.map ρ.i) ≫ I.map ρ'.r ≫ r'.r = 0
    rw [Category.assoc, ← I.map_comp_assoc, h₁, I.map_zero, zero_comp, comp_zero]
  · change (r'.i ≫ I.map ρ'.i) ≫ I.map ρ.r ≫ r.r = 0
    rw [Category.assoc, ← I.map_comp_assoc, h₂, I.map_zero, zero_comp, comp_zero]

end

/-- An idempotent complete category with a dense functor from the 1-morphisms between two pairs is
finite semisimple if those of the factors are. -/
theorem isFiniteSemisimple_of_factors [CharZero k]
    (hX : Linear.IsFiniteSemisimple k (Pair.fst P ⟶ Pair.fst Q))
    (hD : Linear.IsFiniteSemisimple k (Pair.snd P ⟶ Pair.snd Q)) {B : Type u'} [Category.{v'} B]
    [Preadditive B] [Linear k B] [IsIdempotentComplete B] (I : (P ⟶ Q) ⥤ B) [I.Additive]
    [I.Linear k] [I.Full] (hI : ∀ b : B, ∃ p : P ⟶ Q, Nonempty (Retract b (I.obj p))) :
    Linear.IsFiniteSemisimple k B := by
  have h₁ := hX.1
  have h₂ := hD.1
  have := hasFiniteBiproducts_of_factors I hI
  obtain ⟨m, A, q, v, s, h₁, h₂, h₃, h₄, h₅⟩ :=
    Ostrik.exists_hom_section k (centralAct D (Pair.snd P)) hD
  refine isFiniteSemisimple_of_section (H := withSecond (P := P) (Q := Q) m ⋙ I)
    (P := postcomp (Pair.fst P) (act X (Pair.fst Q) A)) hX
    (fun f => (α_ f _ _).hom ≫ f ◁ actMul X (Pair.fst Q) q) (Functor.whiskerRight (pairAction v) I)
    (Functor.whiskerRight (pairSection s) I) ?_
    (fun f => (I.map_comp _ _).symm.trans ((congrArg I.map (pairAction_mul h₃ f)).trans
      (I.map_comp _ _)))
    (fun f => (I.map_comp _ _).symm.trans ((congrArg I.map (pairAction_pairSection h₅ f)).trans
      (I.map_comp _ _))) (fun {f f'} t => ?_) fun b => ?_
  · rw [← Functor.whiskerRight_comp, pairSection_pairAction h₄, Functor.whiskerRight_id']
  · obtain ⟨t, rfl⟩ := I.map_surjective t
    obtain ⟨a, rfl⟩ := exists_pairMap (fun e => (h₂ e).surjective) t
    exact ⟨a, (I.map_comp _ _).symm⟩
  · obtain ⟨p, ⟨r⟩⟩ := hI b
    obtain ⟨e, ⟨r'⟩⟩ := h₁ (PairHom.snd p)
    have r₁ : Retract p (pairHom (PairHom.fst p) (act D (Pair.snd P) e ≫ m)) :=
      pairRetract (q := pairHom (PairHom.fst p) (act D (Pair.snd P) e ≫ m)) (Retract.refl _) r'
    exact ⟨PairHom.fst p ≫ act X (Pair.fst Q) e, ⟨r.trans ((r₁.trans
      (Retract.ofIso (slideIso e (PairHom.fst p) m).symm)).map I)⟩⟩

end FurtherProofs.RelativeProduct
