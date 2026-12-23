/-
Products of central algebras and of centred bimodule categories: the structures of the proofs and
the official ones.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Objects.Restriction
import Canon.BraidedDualizability.RigidBrTens.Proofs.ProductFunctor
import Canon.Lemmas.Links2.Proofs.BraidedMorita.HorizontalComposite

/-!
# Products of central algebras and of centred bimodule categories

Let `k` be a field in the universe `u`, and let all categories have objects in `Type (u + 1)` and
morphisms in `Type u`, as in the official definitions. The product of two central algebras is the
Deligne–Kelly product of their tensor categories, with the central functors of pairs. The proofs
record it by comparisons of the central functors on each of the two braided tensor categories,
`Canon.CentralAlgebraProduct`, the official structure `PrTensor.CentralAlg.Product` by one
comparison on pairs. Each product of official central algebras in the sense of the proofs comes from
an official one, and the same holds for products of centred bimodule categories.

Products of central algebras and of centred bimodule categories of the proofs move along
isomorphisms of central structures.

## Main definitions and statements

* `Published2.Links.BraidedMorita.algProduct_algebraProductOf`: products of central algebras.
* `Published2.Links.BraidedMorita.centeredProduct_centeredProductOf`: products of centred bimodule
  categories.
* `Published2.Links.BraidedMorita.bimoduleProductMove`: products between central algebras of the
  proofs, moved to the corresponding official central algebras.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open BraidedDualizability BraidedDualizability.CentralStructureIso Canon.Bridge.PrTensorCells
open scoped CategoryTheory.Prod

universe u

namespace Published2.Links.BraidedMorita

variable {k : Type u} [Field k]

section Algebra

section Squares

variable {Z : Type*} [Category Z] [MonoidalCategory Z]

/-- A comparison that respects tensor products, followed by another one. -/
theorem tensor_square {x y x₁ y₁ x₂ y₂ z z' v₁ v₂ e₁ e₂ : Z} {m : x ⊗ y ⟶ z} {l : z ⟶ z'}
    {t : z' ⟶ e₁} {c : x ⟶ x₁} {d : y ⟶ y₁} {n₁ : x₁ ⊗ y₁ ⟶ v₁} {g₁ : v₁ ⟶ e₁} {a : x₁ ⟶ x₂}
    {b : y₁ ⟶ y₂} {n₂ : x₂ ⊗ y₂ ⟶ v₂} {s : v₁ ⟶ v₂} {r : e₁ ⟶ e₂} {g₂ : v₂ ⟶ e₂}
    (h : m ≫ l ≫ t = (c ⊗ₘ d) ≫ n₁ ≫ g₁) (h₁ : n₁ ≫ s = (a ⊗ₘ b) ≫ n₂) (h₂ : g₁ ≫ r = s ≫ g₂) :
    m ≫ l ≫ t ≫ r = ((c ≫ a) ⊗ₘ (d ≫ b)) ≫ n₂ ≫ g₂ := by
  have h' := congrArg (· ≫ r) h
  simp only [Category.assoc] at h'
  rw [h', h₂, reassoc_of% h₁, tensorHom_comp_tensorHom_assoc]

omit [MonoidalCategory Z] in
/-- A comparison that respects units, followed by another one. -/
theorem unit_square {x z z' v₁ v₂ e₁ e₂ : Z} {m : x ⟶ z} {l : z ⟶ z'} {t : z' ⟶ e₁} {n₁ : x ⟶ v₁}
    {g₁ : v₁ ⟶ e₁} {n₂ : x ⟶ v₂} {s : v₁ ⟶ v₂} {r : e₁ ⟶ e₂} {g₂ : v₂ ⟶ e₂}
    (h : m ≫ l ≫ t = n₁ ≫ g₁) (h₁ : n₁ ≫ s = n₂) (h₂ : g₁ ≫ r = s ≫ g₂) :
    m ≫ l ≫ t ≫ r = n₂ ≫ g₂ := by
  have h' := congrArg (· ≫ r) h
  simp only [Category.assoc] at h'
  rw [h', h₂, reassoc_of% h₁]

/-- A comparison that respects half-braidings, followed by another one. -/
theorem braiding_square {x y z c u v : Z} {i : x ⟶ y} {j : y ⟶ z} {β : y ⊗ c ⟶ c ⊗ y}
    {γ : z ⊗ c ⟶ c ⊗ z} {m : x ⊗ c ⟶ u} {l : u ⟶ v} {n : v ⟶ c ⊗ x}
    (h : i ▷ c ≫ β = m ≫ l ≫ n ≫ c ◁ i) (h' : j ▷ c ≫ γ = β ≫ c ◁ j) :
    (i ≫ j) ▷ c ≫ γ = m ≫ l ≫ n ≫ c ◁ (i ≫ j) := by
  rw [MonoidalCategory.comp_whiskerRight, Category.assoc, h', reassoc_of% h,
    MonoidalCategory.whiskerLeft_comp]

/-- The tensor product of two isomorphisms is determined by its composite with a third one. -/
theorem tensorHom_eq_of_comp {x y x' y' z w v : Z} {a : x ≅ x'} {b : y ≅ y'} {s : x ⊗ y ≅ v}
    {m : x' ⊗ y' ⟶ z} {l : z ⟶ w} {t : w ⟶ x ⊗ y} {f : x ⟶ x'} {g : y ⟶ y'}
    (h : (a.inv ⊗ₘ b.inv) ≫ s.hom = m ≫ l ≫ t ≫ s.hom) (h' : ((f ⊗ₘ g) ≫ m ≫ l) ≫ t = 𝟙 _) :
    a.hom ⊗ₘ b.hom = f ⊗ₘ g := by
  have h₁ : a.inv ⊗ₘ b.inv = m ≫ l ≫ t := by
    rw [← cancel_mono s.hom, h]
    simp only [Category.assoc]
  rw [Category.assoc, Category.assoc, ← h₁] at h'
  simpa using (congrArg (· ≫ (a.hom ⊗ₘ b.hom)) h').symm

variable {S S' : Type*} [Category S] [Category S'] [MonoidalCategory S'] {F G : S ⥤ Z}
  {F' G' : S' ⥤ Z} {_ : F'.LaxMonoidal} {_ : G'.LaxMonoidal} {s t : F ⟶ G} {s' t' : F' ⟶ G'}

/-- Natural transformations agree if they do so after the tensor product with monoidal ones. -/
theorem eq_of_tensor_unit (hs : NatTrans.IsMonoidal s') (ht : NatTrans.IsMonoidal t')
    (hG : IsIso (ε G')) (h : ∀ x, s.app x ⊗ₘ s'.app (𝟙_ S') = t.app x ⊗ₘ t'.app (𝟙_ S')) :
    s = t := by
  ext x
  have h' := congrArg (F.obj x ◁ ε F' ≫ ·) (h x)
  simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, hs.unit, ht.unit] at h'
  simp only [tensorHom_def, cancel_mono] at h'
  simpa using congrArg (· ≫ (ρ_ _).hom) h'

/-- Natural transformations agree if they do so after the tensor product of monoidal ones with
them. -/
theorem eq_of_unit_tensor (hs : NatTrans.IsMonoidal s') (ht : NatTrans.IsMonoidal t')
    (hG : IsIso (ε G')) (h : ∀ x, s'.app (𝟙_ S') ⊗ₘ s.app x = t'.app (𝟙_ S') ⊗ₘ t.app x) :
    s = t := by
  ext x
  have h' := congrArg (ε F' ▷ F.obj x ≫ ·) (h x)
  simp only [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, hs.unit, ht.unit] at h'
  simp only [tensorHom_def', cancel_mono] at h'
  simpa using congrArg (· ≫ (λ_ _).hom) h'

end Squares

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal brBraided
  leftFunctorMonoidal rightFunctorMonoidal algLeftMonoidal algRightMonoidal

variable {A A' AA B B' BB : PrTensor.BrTensCat k} {C : PrTensor.CentralAlg A B}
  {C' : PrTensor.CentralAlg A' B'} {PA : PrTensor.BrTensCat.Product A A' AA}
  {PB : PrTensor.BrTensCat.Product B B' BB} {E : PrTensor.CentralAlg AA BB}
  (π : Canon.CentralAlgebraProduct (brProduct PA) (brProduct PB) (alg C) (alg C') (alg E))

/-- The comparison of the central functors at a pair: the tensor product of the two comparisons of
the proofs. -/
noncomputable def productCentralIso (p : A.carrier × B.bop.carrier)
    (p' : A'.carrier × B'.bop.carrier) :
    (algProductBack π).toProduct.functor.obj ((C.functor.obj p).1, (C'.functor.obj p').1) ≅
      (E.functor.obj (PA.functor.obj (p.1, p'.1), PB.functor.obj (p.2, p'.2))).1 :=
  (algProductBack π).centralIso p p' ≪≫
    (Center.forget E.carrier).mapIso ((PrTensorLemmas.prodSectIso E.functor).app _)

/-- A product of official central algebras in the sense of the proofs, as an official one. -/
noncomputable def algebraProductOf : PrTensor.CentralAlg.Product C C' PA PB E where
  toProduct := (algProductBack π).toProduct
  centralIso := productCentralIso π
  centralIso_naturality {p q p' q'} f f' := by
    have h := (algProductBack π).centralIso_naturality f f'
    have h' := congrArg Center.Hom.f ((PrTensorLemmas.prodSectIso E.functor).hom.naturality
      (Prod.mkHom (PA.functor.map (Prod.mkHom f.1 f'.1)) (PB.functor.map (Prod.mkHom f.2 f'.2))))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans ?_)
    exact (Category.assoc _ _ _).symm
  centralIso_tensor p q p' q' :=
    tensor_square ((algProductBack π).centralIso_tensor p q p' q')
      (congrArg Center.Hom.f ((isMonoidal_prodSectIso_functor E).tensor
        (PA.functor.obj (p.1, p'.1), PB.functor.obj (p.2, p'.2))
        (PA.functor.obj (q.1, q'.1), PB.functor.obj (q.2, q'.2))))
      (congrArg Center.Hom.f ((PrTensorLemmas.prodSectIso E.functor).hom.naturality
        (Prod.mkHom (μ PA.functor (p.1, p'.1) (q.1, q'.1))
          (μ PB.functor (p.2, p'.2) (q.2, q'.2)))))
  centralIso_unit :=
    unit_square (algProductBack π).centralIso_unit
      (congrArg Center.Hom.f (isMonoidal_prodSectIso_functor E).unit)
      (congrArg Center.Hom.f ((PrTensorLemmas.prodSectIso E.functor).hom.naturality
        (Prod.mkHom (ε PA.functor) (ε PB.functor))))
  centralIso_halfBraiding p p' c c' :=
    braiding_square ((algProductBack π).centralIso_halfBraiding p p' c c')
      (((PrTensorLemmas.prodSectIso E.functor).hom.app
        (PA.functor.obj (p.1, p'.1), PB.functor.obj (p.2, p'.2))).comm
          ((algProductBack π).toProduct.functor.obj (c, c')))

/-- The comparison at a pair, in terms of the comparisons of the proofs. -/
theorem centralPairIso_hom_f (p : A.carrier × B.bop.carrier) (p' : A'.carrier × B'.bop.carrier) :
    (centralPairIso π p p').hom.f =
      (π.leftIso.hom.app (p.1, p'.1) ⊗ₘ π.rightIso.hom.app (p.2, p'.2)) ≫
        μ (algProductBack π).toProduct.functor ((C.left.obj p.1).1, (C'.left.obj p'.1).1)
            ((C.right.obj p.2).1, (C'.right.obj p'.2).1) ≫
          (algProductBack π).toProduct.functor.map
            (Prod.mkHom ((PrTensorLemmas.prodSectIso C.functor).hom.app p).f
              ((PrTensorLemmas.prodSectIso C'.functor).hom.app p').f) := by
  refine congrArg (_ ≫ ·) ?_
  change (μ (algProductBack π).toProduct.functor _ _ ≫
    (algProductBack π).toProduct.functor.map (𝟙 _)) ≫ _ = _
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- The tensor products of the comparisons of the central functors agree. -/
theorem slots_algebraProductOf (x : A.carrier × A'.carrier) (y : B.carrier × B'.carrier) :
    (slotIsoLeft (algebraProductOf π) x).hom ⊗ₘ (slotIsoRight (algebraProductOf π) y).hom =
      π.leftIso.hom.app x ⊗ₘ π.rightIso.hom.app y :=
  tensorHom_eq_of_comp (a := slotIsoLeft (algebraProductOf π) x)
    (b := slotIsoRight (algebraProductOf π) y)
    (s := (Center.forget E.carrier).mapIso ((PrTensorLemmas.prodSectIso E.functor).app
      (PA.functor.obj x, PB.functor.obj y)))
    (slots_comp_prodSectIso (algebraProductOf π) (x.1, y.1) (x.2, y.2))
    ((congrArg (· ≫ (centralPairIso π (x.1, y.1) (x.2, y.2)).inv.f)
      (centralPairIso_hom_f π (x.1, y.1) (x.2, y.2))).symm.trans
        (congrArg Center.Hom.f (centralPairIso π (x.1, y.1) (x.2, y.2)).hom_inv_id))

/-- A product of central algebras is determined by its functor of pairs and the comparisons of the
central functors. -/
theorem centralAlgebraProduct_ext {A A' B B' PA PB : Canon.BraidedTensorCat.{u, u, u + 1} k}
    {πA : Canon.BraidedTensorCatProduct A A' PA} {πB : Canon.BraidedTensorCatProduct B B' PB}
    {C : Canon.CentralAlgebra A B} {D : Canon.CentralAlgebra A' B'} {E : Canon.CentralAlgebra PA PB}
    {π : Canon.CentralAlgebraProduct πA πB C D E} {l h₁ h₂ r h₃ h₄} (hl : l = π.leftIso)
    (hr : r = π.rightIso) :
    (⟨π.toTensorCatProduct, l, h₁, h₂, r, h₃, h₄⟩ : Canon.CentralAlgebraProduct πA πB C D E) =
      π := by
  subst hl hr
  rfl

/-- **Products of official central algebras.** Each product of official central algebras in the
sense of the proofs comes from an official one. -/
theorem algProduct_algebraProductOf : algProduct (algebraProductOf π) = π := by
  let _ := π.monoidal
  refine centralAlgebraProduct_ext (π := π) (Iso.ext ?_) (Iso.ext ?_)
  · exact eq_of_tensor_unit (algProduct (algebraProductOf π)).rightIso_isMonoidal
      π.rightIso_isMonoidal (inferInstanceAs (IsIso (ε π.box ≫ π.box.map
        (ε ((alg C).rightFunctor.prod (alg C').rightFunctor)))))
      fun x => slots_algebraProductOf π x (𝟙_ _)
  · exact eq_of_unit_tensor (algProduct (algebraProductOf π)).leftIso_isMonoidal
      π.leftIso_isMonoidal (inferInstanceAs (IsIso (ε π.box ≫ π.box.map
        (ε ((alg C).leftFunctor.prod (alg C').leftFunctor)))))
      fun y => slots_algebraProductOf π (𝟙_ _) y

end Algebra

section Bimodule

variable {A A' AA B B' BB : PrTensor.BrTensCat k} {C D : PrTensor.CentralAlg A B}
  {C' D' : PrTensor.CentralAlg A' B'} {PA : PrTensor.BrTensCat.Product A A' AA}
  {PB : PrTensor.BrTensCat.Product B B' BB} {E F : PrTensor.CentralAlg AA BB}
  {P : PrTensor.CentralAlg.Product C C' PA PB E} {P' : PrTensor.CentralAlg.Product D D' PA PB F}
  {M : PrTensor.CenteredBimod C D} {M' : PrTensor.CenteredBimod C' D'}
  {Q : PrTensor.CenteredBimod E F}
  (b : Canon.CenteredBimoduleProduct (algProduct P) (algProduct P') (centered M) (centered M')
    (centered Q))

/-- A product of official centred bimodule categories in the sense of the proofs, as an official
one. -/
noncomputable def centeredProductOf : PrTensor.CenteredBimod.Product M M' P P' Q :=
  let b' := centeredProductBack P P' M M' b
  { toExternalProduct := b'.toExternalProduct
    centering_eq := fun p p' m m' => by
      have h := b'.centering_eq p p' m m'
      rw [centering_centeredBack] at h
      exact h }

/-- A product of centred bimodule categories is determined by its functor of pairs and the
comparisons of the actions. -/
theorem centeredBimoduleProduct_ext {A A' B B' PA PB : Canon.BraidedTensorCat.{u, u, u + 1} k}
    {πA : Canon.BraidedTensorCatProduct A A' PA} {πB : Canon.BraidedTensorCatProduct B B' PB}
    {C C₁ : Canon.CentralAlgebra A B} {D D₁ : Canon.CentralAlgebra A' B'}
    {E E₁ : Canon.CentralAlgebra PA PB} {π : Canon.CentralAlgebraProduct πA πB C D E}
    {π₁ : Canon.CentralAlgebraProduct πA πB C₁ D₁ E₁} {M : Canon.CenteredBimodule C C₁}
    {N : Canon.CenteredBimodule D D₁} {Z : Canon.CenteredBimodule E E₁}
    {b b' : Canon.CenteredBimoduleProduct π π₁ M N Z} (h : b.box = b'.box)
    (hl : ∀ p m n, HEq (b.leftIso p m n) (b'.leftIso p m n))
    (hr : ∀ m n q, HEq (b.rightIso m n q) (b'.rightIso m n q)) : b = b' := by
  obtain ⟨F, h₁, l, r, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := b
  obtain ⟨F', h₁', l', r', h₂', h₃', h₄', h₅', h₆', h₇', h₈', h₉'⟩ := b'
  obtain rfl : F = F' := h
  obtain rfl : l = l' := funext fun p => funext fun m => funext fun n => eq_of_heq (hl p m n)
  obtain rfl : r = r' := funext fun m => funext fun n => funext fun q => eq_of_heq (hr m n q)
  rfl

/-- **Products of official centred bimodule categories.** Each product of official centred bimodule
categories in the sense of the proofs comes from an official one. -/
theorem centeredProduct_centeredProductOf : centeredProduct (centeredProductOf b) = b :=
  centeredBimoduleProduct_ext (Functor.uncurry_obj_curry_obj b.box) (fun _ _ _ => HEq.rfl)
    fun _ _ _ => HEq.rfl

end Bimodule

section Transport

variable {A A' B B' PA PB : Canon.BraidedTensorCat.{u, u, u + 1} k}
  {πA : Canon.BraidedTensorCatProduct A A' PA} {πB : Canon.BraidedTensorCatProduct B B' PB}

/-- A product of central algebras stays one when its central structure is replaced by an isomorphic
one. -/
noncomputable def productTarget {S : Canon.TensorCat.{u, u, u + 1} k}
    {C : Canon.CentralAlgebra A B} {D : Canon.CentralAlgebra A' B'}
    {s t : Canon.CentralStructure k PA.carrier PB.carrier S.carrier} (e : CentralStructureIso s t)
    (π : Canon.CentralAlgebraProduct πA πB C D (⟨S, s⟩ : Canon.CentralAlgebra PA PB)) :
    Canon.CentralAlgebraProduct πA πB C D (⟨S, t⟩ : Canon.CentralAlgebra PA PB) where
  toTensorCatProduct := π.toTensorCatProduct
  leftIso := Functor.isoWhiskerLeft πA.box e.leftForget.symm ≪≫ π.leftIso
  leftIso_isMonoidal := by
    have := π.leftIso_isMonoidal
    dsimp
    infer_instance
  leftIso_crossing x p :=
    crossing_comp ((e.leftIso.inv.app (πA.box.obj x)).comm (π.box.obj p)).symm
      (π.leftIso_crossing x p)
  rightIso := Functor.isoWhiskerLeft πB.box e.rightForgetInv ≪≫ π.rightIso
  rightIso_isMonoidal := by
    have := π.rightIso_isMonoidal
    dsimp
    infer_instance
  rightIso_crossing y p :=
    crossing_comp ((e.rightIso.inv.app (πB.box.obj y)).comm (π.box.obj p)).symm
      (π.rightIso_crossing y p)

/-- A square stays commutative when all of its corners are changed. -/
theorem square_change {Z : Type*} [Category Z] {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ y₁ y₂ y₃ y₄ : Z}
    {a : x₀ ⟶ x₁} {c : x₁ ⟶ x₂} {t : x₂ ⟶ x₃} {t' : x₃ ⟶ x₅} {u : x₂ ⟶ x₄} {v : x₄ ⟶ x₅}
    {r' : x₅ ⟶ x₇} {r : x₄ ⟶ x₆} {w : x₆ ⟶ x₇} {p : x₁ ⟶ y₁} {l : y₁ ⟶ y₂} {q : y₂ ⟶ x₆}
    {s : x₀ ⟶ y₃} {b : y₁ ⟶ y₃} {l' : y₃ ⟶ y₄} {q' : y₄ ⟶ x₇} {w' : y₂ ⟶ y₄}
    (ht : t ≫ t' = u ≫ v) (hv : v ≫ r' = r ≫ w) (h : c ≫ u ≫ r = p ≫ l ≫ q) (hs : s = a ≫ p ≫ b)
    (hb : b ≫ l' = l ≫ w') (hq : w' ≫ q' = q ≫ w) :
    ((a ≫ c) ≫ t) ≫ t' ≫ r' = s ≫ l' ≫ q' := by
  subst hs
  simp only [Category.assoc]
  rw [reassoc_of% ht, hv, reassoc_of% h, reassoc_of% hb, hq]

/-- Mutually inverse morphisms cancel in both variables of a functor of pairs. -/
theorem map_prod_cancel {P Q Z : Type*} [Category P] [Category Q] [Category Z] (F : P × Q ⥤ Z)
    {p₀ p₁ p₂ p₃ : P} {q₀ q₁ q₂ q₃ : Q} {a : p₀ ⟶ p₁} {i : p₁ ⟶ p₀} {c : p₀ ⟶ p₂} {w : p₂ ⟶ p₃}
    {a' : q₀ ⟶ q₁} {i' : q₁ ⟶ q₀} {c' : q₀ ⟶ q₂} {w' : q₂ ⟶ q₃} (h : a ≫ i = 𝟙 _)
    (h' : a' ≫ i' = 𝟙 _) :
    F.map (a ×ₘ a') ≫ F.map (((i ≫ c) ≫ w) ×ₘ ((i' ≫ c') ≫ w')) =
      F.map (c ×ₘ c') ≫ F.map (w ×ₘ w') := by
  rw [← F.map_comp, ← F.map_comp]
  refine congrArg F.map (Prod.ext ?_ ?_)
  · change a ≫ (i ≫ c) ≫ w = c ≫ w
    rw [Category.assoc, reassoc_of% h]
  · change a' ≫ (i' ≫ c') ≫ w' = c' ≫ w'
    rw [Category.assoc, reassoc_of% h']

/-- Mutually inverse morphisms cancel under a left action. -/
theorem leftAction_cancel {D Q : Type*} [Category D] [MonoidalCategory D] [Category Q]
    [MonoidalLeftAction D Q] {d d' : D} {f : d ⟶ d'} {f' : d' ⟶ d} (h : f ≫ f' = 𝟙 d) (q : Q) :
    f ⊵ₗ q ≫ f' ⊵ₗ q = 𝟙 _ := by
  rw [← MonoidalLeftAction.comp_actionHomLeft, h, MonoidalLeftAction.id_actionHomLeft]

section Naturality

variable {C C₁ : Canon.CentralAlgebra A B} {D D₁ : Canon.CentralAlgebra A' B'}
  {E E₁ : Canon.CentralAlgebra PA PB} {π : Canon.CentralAlgebraProduct πA πB C D E}
  {π₁ : Canon.CentralAlgebraProduct πA πB C₁ D₁ E₁} {M : Canon.CenteredBimodule C C₁}
  {N : Canon.CenteredBimodule D D₁} {Z : Canon.CenteredBimodule E E₁}

/-- The componentwise left action is natural in the acting pair. -/
theorem product_leftIso_map (b : Canon.CenteredBimoduleProduct π π₁ M N Z) {c c' : C.carrier}
    (f : c ⟶ c') {d d' : D.carrier} (g : d ⟶ d') (m : M.carrier) (n : N.carrier) :
    π.box.map (f ×ₘ g) ⊵ₗ b.box.obj (m, n) ≫ (b.leftIso (c', d') m n).hom =
      (b.leftIso (c, d) m n).hom ≫ b.box.map ((f ⊵ₗ m) ×ₘ (g ⊵ₗ n)) := by
  simpa using b.leftIso_naturality (f ×ₘ g : (c, d) ⟶ (c', d')) (𝟙 m) (𝟙 n)

/-- The componentwise right action is natural in the acting pair. -/
theorem product_rightIso_map (b : Canon.CenteredBimoduleProduct π π₁ M N Z) {c c' : C₁.carrier}
    (f : c ⟶ c') {d d' : D₁.carrier} (g : d ⟶ d') (m : M.carrier) (n : N.carrier) :
    b.box.obj (m, n) ⊴ᵣ π₁.box.map (f ×ₘ g) ≫ (b.rightIso m n (c', d')).hom =
      (b.rightIso m n (c, d)).hom ≫ b.box.map ((m ⊴ᵣ f) ×ₘ (n ⊴ᵣ g)) := by
  simpa using b.rightIso_naturality (𝟙 m) (𝟙 n) (f ×ₘ g : (c, d) ⟶ (c', d'))

end Naturality

variable {R R' S S₁ R₁ R₁' : Canon.TensorCat.{u, u, u + 1} k}
  {r r₀ : Canon.CentralStructure k A.carrier B.carrier R.carrier}
  {r' r₀' : Canon.CentralStructure k A'.carrier B'.carrier R'.carrier}
  {s s₀ : Canon.CentralStructure k PA.carrier PB.carrier S.carrier}
  {q q₀ : Canon.CentralStructure k A.carrier B.carrier R₁.carrier}
  {q' q₀' : Canon.CentralStructure k A'.carrier B'.carrier R₁'.carrier}
  {t t₀ : Canon.CentralStructure k PA.carrier PB.carrier S₁.carrier}
  (e : CentralStructureIso r r₀) (e' : CentralStructureIso r' r₀') (f : CentralStructureIso s s₀)
  (e₁ : CentralStructureIso q q₀) (e₁' : CentralStructureIso q' q₀') (f₁ : CentralStructureIso t t₀)
  {π : Canon.CentralAlgebraProduct πA πB (⟨R, r⟩ : Canon.CentralAlgebra A B)
    (⟨R', r'⟩ : Canon.CentralAlgebra A' B') (⟨S, s⟩ : Canon.CentralAlgebra PA PB)}
  {π₁ : Canon.CentralAlgebraProduct πA πB (⟨R₁, q⟩ : Canon.CentralAlgebra A B)
    (⟨R₁', q'⟩ : Canon.CentralAlgebra A' B') (⟨S₁, t⟩ : Canon.CentralAlgebra PA PB)}
  {M : Canon.CenteredBimodule (⟨R, r⟩ : Canon.CentralAlgebra A B) ⟨R₁, q⟩}
  {N : Canon.CenteredBimodule (⟨R', r'⟩ : Canon.CentralAlgebra A' B') ⟨R₁', q'⟩}
  {Z : Canon.CenteredBimodule (⟨S, s⟩ : Canon.CentralAlgebra PA PB) ⟨S₁, t⟩}

/-- A product of centred bimodule categories stays one when the central structures of all algebras
are replaced by isomorphic ones. -/
noncomputable def bimoduleProductChange (b : Canon.CenteredBimoduleProduct π π₁ M N Z) :
    Canon.CenteredBimoduleProduct (productTarget f (productFactors e e' π))
      (productTarget f₁ (productFactors e₁ e₁' π₁)) (e₁.target (e.source M))
      (e₁'.target (e'.source N)) (f₁.target (f.source Z)) where
  box := b.box
  isDeligneKellyProduct := b.isDeligneKellyProduct
  leftIso := b.leftIso
  rightIso := b.rightIso
  leftIso_naturality := b.leftIso_naturality
  rightIso_naturality := b.rightIso_naturality
  leftIso_assoc := b.leftIso_assoc
  rightIso_assoc := b.rightIso_assoc
  leftIso_unit := b.leftIso_unit
  rightIso_unit := b.rightIso_unit
  leftIso_rightIso := b.leftIso_rightIso
  centeredLeft x (m : M.carrier) (n : N.carrier) := by
    have h : (e.leftIso.hom.app x.1).f ≫ (e.leftIso.inv.app x.1).f = 𝟙 _ :=
      congrArg Center.Hom.f (e.leftIso.hom_inv_id_app x.1)
    have h' : (e'.leftIso.hom.app x.2).f ≫ (e'.leftIso.inv.app x.2).f = 𝟙 _ :=
      congrArg Center.Hom.f (e'.leftIso.hom_inv_id_app x.2)
    have h₁ : (f₁.leftIso.hom.app (πA.box.obj x)).f ≫
        (f₁.leftIso.inv.app (πA.box.obj x)).f = 𝟙 _ :=
      congrArg Center.Hom.f (f₁.leftIso.hom_inv_id_app (πA.box.obj x))
    refine square_change ?_
      (product_rightIso_map b (e₁.leftIso.hom.app x.1).f (e₁'.leftIso.hom.app x.2).f m n)
      (b.centeredLeft x m n) ?_
      (product_leftIso_map b (e.leftIso.hom.app x.1).f (e'.leftIso.hom.app x.2).f m n)
      (map_prod_cancel b.box (leftAction_cancel (D := R.carrier) h m)
        (leftAction_cancel (D := R'.carrier) h' n))
    · exact (action_cancel (D := S₁.carrier) (Q := Z.carrier) h₁ _ _).trans
        (MonoidalRightAction.actionHomRight_comp _ _ _)
    · exact (MonoidalLeftAction.comp_actionHomLeft _ _ _).trans (congrArg (_ ≫ ·)
        (MonoidalLeftAction.comp_actionHomLeft _ _ _))
  centeredRight y (m : M.carrier) (n : N.carrier) := by
    have h : (e.rightIso.hom.app y.1).f ≫ (e.rightIso.inv.app y.1).f = 𝟙 _ :=
      congrArg Center.Hom.f (e.rightIso.hom_inv_id_app y.1)
    have h' : (e'.rightIso.hom.app y.2).f ≫ (e'.rightIso.inv.app y.2).f = 𝟙 _ :=
      congrArg Center.Hom.f (e'.rightIso.hom_inv_id_app y.2)
    have h₁ : (f₁.rightIso.hom.app (πB.box.obj y)).f ≫
        (f₁.rightIso.inv.app (πB.box.obj y)).f = 𝟙 _ :=
      congrArg Center.Hom.f (f₁.rightIso.hom_inv_id_app (πB.box.obj y))
    refine square_change ?_
      (product_rightIso_map b (e₁.rightIso.hom.app y.1).f (e₁'.rightIso.hom.app y.2).f m n)
      (b.centeredRight y m n) ?_
      (product_leftIso_map b (e.rightIso.hom.app y.1).f (e'.rightIso.hom.app y.2).f m n)
      (map_prod_cancel b.box (leftAction_cancel (D := R.carrier) h m)
        (leftAction_cancel (D := R'.carrier) h' n))
    · exact (action_cancel (D := S₁.carrier) (Q := Z.carrier) h₁ _ _).trans
        (MonoidalRightAction.actionHomRight_comp _ _ _)
    · exact (MonoidalLeftAction.comp_actionHomLeft _ _ _).trans (congrArg (_ ≫ ·)
        (MonoidalLeftAction.comp_actionHomLeft _ _ _))

end Transport

section Move

variable {A A' AA B B' BB : PrTensor.BrTensCat k}
  {πA : Canon.BraidedTensorCatProduct (br A) (br A') (br AA)}
  {πB : Canon.BraidedTensorCatProduct (br B) (br B') (br BB)}
  {C C₁ : Canon.CentralAlgebra (br A) (br B)} {D D₁ : Canon.CentralAlgebra (br A') (br B')}
  {E E₁ : Canon.CentralAlgebra (br AA) (br BB)}

/-- A product of central algebras of the proofs, moved to the corresponding official central
algebras. -/
noncomputable abbrev moveProduct (π : Canon.CentralAlgebraProduct πA πB C D E) :
    Canon.CentralAlgebraProduct πA πB (alg (algBack C)) (alg (algBack D)) (alg (algBack E)) :=
  productTarget (algBackIso E).symm (productFactors (algBackIso C).symm (algBackIso D).symm π)

/-- A product of centred bimodule categories between central algebras of the proofs, moved to the
corresponding official central algebras. -/
noncomputable def bimoduleProductMove {π : Canon.CentralAlgebraProduct πA πB C D E}
    {π₁ : Canon.CentralAlgebraProduct πA πB C₁ D₁ E₁} {M : Canon.CenteredBimodule C C₁}
    {N : Canon.CenteredBimodule D D₁} {Z : Canon.CenteredBimodule E E₁}
    (b : Canon.CenteredBimoduleProduct π π₁ M N Z) :
    Canon.CenteredBimoduleProduct (moveProduct π) (moveProduct π₁) (move M) (move N) (move Z) :=
  bimoduleProductChange _ _ _ _ _ _ b

end Move

end Published2.Links.BraidedMorita
