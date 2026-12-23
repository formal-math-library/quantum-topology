/-
Pairings under maps of symmetric monoidal Segal spaces.
-/
import Canon.Lemmas.Links2.Proofs.CobordismLow.UniversalArrow
import Canon.Published2.NondegeneratePairing
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Push
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# Pairings under maps of symmetric monoidal Segal spaces

A map `F : A ⟶ B` of functors from Segal's category takes a pairing `(x, y, e)` of `A` to a pairing
of `B`.  When `F` is an equivalence, the spaces of pairings are equivalent and a pairing is
nondegenerate exactly when its image is.

The proof reads a pairing as an arrow of the homotopy category, from the tensor product of its two
objects to the unit: the pairing is nondegenerate when its first object has a dual and its arrow is
universal.

## Main definitions

* `Published2.Links.CobordismLow.pairingMap F`: the images of the pairings of `A` in `B`.
* `Published2.Links.CobordismLow.pairingClass v`: the arrow of a pairing in the homotopy category.

## Main results

* `Published2.Links.CobordismLow.isWeakEquivalence_pairingMap`
* `Published2.Links.CobordismLow.isNondegenerate_iff`
* `Published2.Links.CobordismLow.isNondegenerate_pairingMap_iff`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace Published2.NondegeneratePairing
open CobordismLow.DimensionOne (IsUniversalArrow)

namespace Published2.Links.CobordismLow

section Fibre

variable {X Y Z X' Y' Z' : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}

/-- A map of homotopy pullbacks takes a point, seen in the homotopy fibre over its image in the
base, to its image, seen in the homotopy fibre over the image of that. -/
theorem toFibre_map {α : X ⟶ X'} {β : Y ⟶ Y'} {γ : Z ⟶ Z'} (hf : f ≫ γ = α ≫ f')
    (hg : g ≫ γ = β ≫ g') (v : (hoPullback f g) _⦋0⦌) {z : Δ[0] ⟶ Z} {z' : Δ[0] ⟶ Z'}
    (hz : z ≫ γ = 𝟙 _ ≫ z') (h : SSet.const ((hoPullback.snd f g ≫ g).app (op ⦋0⦌) v) = z)
    (h' : SSet.const ((hoPullback.snd f' g' ≫ g').app (op ⦋0⦌)
      ((hoPullback.map α β γ hf hg).app _ v)) = z') :
    (hoPullback.map α (𝟙 Δ[0]) γ hf hz).app _ (hoPullback.toFibre v h) =
      hoPullback.toFibre ((hoPullback.map α β γ hf hg).app _ v) h' := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
    (hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_))
  · rw [Category.assoc, hoPullback.map_fst, hoPullback.mk_fst_assoc, hoPullback.mk_fst,
      SSet.const_comp, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, hoPullback.map_fst]
  · rw [Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc, hoPullback.mk_path,
      SSet.const_comp, ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, hoPullback.map_path]

/-- The second coordinate of the image of a point under a map of homotopy pullbacks. -/
theorem snd_map_apply {α : X ⟶ X'} {β : Y ⟶ Y'} {γ : Z ⟶ Z'} (hf : f ≫ γ = α ≫ f')
    (hg : g ≫ γ = β ≫ g') (v : (hoPullback f g) _⦋0⦌) :
    (hoPullback.snd f' g').app (op ⦋0⦌) ((hoPullback.map α β γ hf hg).app _ v) =
      β.app _ ((hoPullback.snd f g).app _ v) :=
  congrArg (fun k => k.app (op ⦋0⦌) v) (hoPullback.map_snd α β γ hf hg)

end Fibre

variable {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}

/-- The space of pairings of a functor to spaces that are Kan complexes is a Kan complex. -/
theorem kanComplex_pairingSpace (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1)
    [hA : ∀ m K, SSet.KanComplex ((A.obj m).obj K)] : SSet.KanComplex (pairingSpace A) :=
  @kanComplex_hoPullback _ _ _ _ _ (hA _ _) (kanComplex_tensor _ _)
    (@kanComplex_tensor _ _ (hA _ _) (hA _ _))

/-- A map `F` commutes with taking a point of `A⟨m⟩` to an object of `A⟨1⟩` along `⟨m⟩ ⟶ ⟨1⟩`. -/
theorem map_toZero_comp_curryMap (F : A ⟶ B) {m : SegalGamma} (φ : m ⟶ (1 : ℕ)) :
    ((A.map φ).app (op (zeroIndex 1)) ≫ (A.obj (1 : ℕ)).map (toZero _).op) ≫
        ((curryMap (F.app (1 : ℕ))).app (op ⦋0⦌)).app (op (zeroIndex 0)) =
      (F.app m).app (op (zeroIndex 1)) ≫
        (B.map φ).app (op (zeroIndex 1)) ≫ (B.obj (1 : ℕ)).map (toZero _).op :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((F.app (1 : ℕ)).naturality _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (fun t => t.app (op (zeroIndex 1)) ≫ _)
      (F.naturality φ)).trans (Category.assoc _ _ _))))

/-- The map of spaces of pairings that a map `F : A ⟶ B` induces. -/
noncomputable def pairingMap (F : A ⟶ B) : pairingSpace A ⟶ pairingSpace B :=
  hoPullback.map (((curryMap (F.app (1 : ℕ))).app (op ⦋1⦌)).app (op (zeroIndex 0)))
    ((F.app (2 : ℕ)).app (op (zeroIndex 1)) ⊗ₘ (F.app (0 : ℕ)).app (op (zeroIndex 1)))
    (((curryMap (F.app (1 : ℕ))).app (op ⦋0⦌) ⊗ₘ
      (curryMap (F.app (1 : ℕ))).app (op ⦋0⦌)).app (op (zeroIndex 0)))
    (congrArg (fun t => t.app (op (zeroIndex 0)))
      (ArrowEnds.curryMap_comp_endpoints (F.app (1 : ℕ))).symm)
    ((tensorHom_comp_tensorHom _ _ _ _).trans ((congrArg₂ (· ⊗ₘ ·)
      (map_toZero_comp_curryMap F _) (map_toZero_comp_curryMap F _)).trans
        (tensorHom_comp_tensorHom _ _ _ _).symm))

/-- A levelwise weak equivalence of functors to Kan complexes induces a weak equivalence of the
spaces of pairings. -/
theorem isWeakEquivalence_pairingMap (F : A ⟶ B) [hA : ∀ m K, SSet.KanComplex ((A.obj m).obj K)]
    [hB : ∀ m K, SSet.KanComplex ((B.obj m).obj K)]
    (hF : ∀ m K, IsWeakEquivalence ((F.app m).app K)) : IsWeakEquivalence (pairingMap F) :=
  @isWeakEquivalence_hoPullback_map_of_isWeakEquivalence _ _ _ _ _ _ _ _ _ _ _ _ _
    (hF _ _) (isWeakEquivalence_tensorHom_of_kanComplex (hF _ _) (hF _ _))
    (isWeakEquivalence_tensorHom_of_kanComplex (hF _ _) (hF _ _)) _ _
    (hA _ _) (kanComplex_tensor _ _) (kanComplex_tensor _ _) (hB _ _) (kanComplex_tensor _ _)
    (kanComplex_tensor _ _)

/-- Renaming the ends of an arrow conjugates its class by the identifications of the objects. -/
theorem homMk_toFibre_eq {X : NUpleSimplicialSpace.{u} 1} {Y : SSet.{u}}
    {g : Y ⟶ (X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj (op (zeroIndex 0))}
    (v : (hoPullback ((ArrowEnds.endpoints X).app (op (zeroIndex 0))) g) _⦋0⦌) {x x' y y' : X.Obj}
    (hx : x' = x) (hy : y = y')
    (h : SSet.const ((hoPullback.snd _ _ ≫ g).app (op ⦋0⦌) v) =
      (lift (X.objPoint x) (X.objPoint y)).app (op (zeroIndex 0)))
    (h' : SSet.const ((hoPullback.snd _ _ ≫ g).app (op ⦋0⦌) v) =
      (lift (X.objPoint x') (X.objPoint y')).app (op (zeroIndex 0))) :
    hoCat.homMk (X := X) (x := x') (y := y') (hoPullback.toFibre v h') =
      eqToHom (congrArg hoCat.mk hx) ≫ hoCat.homMk (X := X) (x := x) (y := y)
        (hoPullback.toFibre v h) ≫ eqToHom (congrArg hoCat.mk hy) := by
  subst hx hy
  simp

/-- The pair of the two objects of a pairing, as an object of `A⟨2⟩`. -/
noncomputable def pairOf (v : (pairingSpace A) _⦋0⦌) : (A.obj (2 : ℕ)).Obj :=
  ((hoPullback.snd _ _).app (op ⦋0⦌) v).1

/-- The point of `A⟨0⟩` whose image is the unit that a pairing maps to. -/
noncomputable def pointOf (v : (pairingSpace A) _⦋0⦌) : (A.obj (0 : ℕ)).Obj :=
  ((hoPullback.snd _ _).app (op ⦋0⦌) v).2

/-- The arrow of a pairing in the homotopy category, from the image of the pair of its objects under
the fold `⟨2⟩ ⟶ ⟨1⟩` to the image of its point of `A⟨0⟩`. -/
noncomputable def pairingClass (v : (pairingSpace A) _⦋0⦌) :
    (hoCat.map (A.map (SegalGamma.ofFun ![1, 1]))).obj (hoCat.mk (pairOf v)) ⟶
      (hoCat.map (A.map (SegalGamma.unitHom (1 : ℕ)))).obj (hoCat.mk (pointOf v)) :=
  hoCat.homMk (X := A.obj (1 : ℕ)) (hoPullback.toFibre v rfl)

/-- The pair of objects and the point of `A⟨0⟩` of the image of a pairing. -/
theorem snd_pairingMap (F : A ⟶ B) (v : (pairingSpace A) _⦋0⦌) :
    (hoPullback.snd _ _).app (op ⦋0⦌) ((pairingMap F).app (op ⦋0⦌) v) =
      ((F.app (2 : ℕ)).app (op (zeroIndex 1)) ⊗ₘ (F.app (0 : ℕ)).app (op (zeroIndex 1))).app _
        ((hoPullback.snd _ _).app _ v) :=
  snd_map_apply _ _ v

/-- The pair of objects of the image of a pairing. -/
theorem pairOf_pairingMap (F : A ⟶ B) (v : (pairingSpace A) _⦋0⦌) :
    pairOf ((pairingMap F).app (op ⦋0⦌) v) = objMap (F.app (2 : ℕ)) (pairOf v) :=
  (congrArg Prod.fst (snd_pairingMap F v) :)

/-- The point of `B⟨0⟩` of the image of a pairing. -/
theorem pointOf_pairingMap (F : A ⟶ B) (v : (pairingSpace A) _⦋0⦌) :
    pointOf ((pairingMap F).app (op ⦋0⦌) v) = objMap (F.app (0 : ℕ)) (pointOf v) :=
  (congrArg Prod.snd (snd_pairingMap F v) :)

/-- Identifications of the ends of a morphism compose. -/
theorem eqToHom_comp_eqToHom_comp {C : Type*} [Category* C] {a b c d e : C} (h₁ : a = b)
    (h₂ : b = c) (f : c ⟶ d) (h₃ : d = e) :
    eqToHom (h₁.trans h₂) ≫ f ≫ eqToHom h₃ = eqToHom h₁ ≫ (eqToHom h₂ ≫ f) ≫ eqToHom h₃ := by
  simp

/-- The images of the objects of the values of `A` under its maps and a map `F`. -/
theorem objMap_app_objMap (F : A ⟶ B) {m l : SegalGamma} (φ : m ⟶ l) (x : (A.obj m).Obj) :
    objMap (F.app l) (objMap (A.map φ) x) = objMap (B.map φ) (objMap (F.app m) x) :=
  congrArg (fun k => objMap k x) (F.naturality φ)

/-- The arrow of the image of a pairing is the image of its arrow, up to the identifications of the
ends. -/
theorem pairingClass_pairingMap (F : A ⟶ B) (v : (pairingSpace A) _⦋0⦌) :
    pairingClass ((pairingMap F).app (op ⦋0⦌) v) =
      (hoCat.map (B.map (SegalGamma.ofFun ![1, 1]))).map
          (eqToHom (congrArg hoCat.mk (pairOf_pairingMap F v))) ≫
        (eqToHom (congrArg hoCat.mk (objMap_app_objMap F _ (pairOf v)).symm) ≫
          (hoCat.map (F.app (1 : ℕ))).map (pairingClass v)) ≫
        eqToHom (congrArg hoCat.mk ((objMap_app_objMap F _ (pointOf v)).trans
          (congrArg (objMap (B.map _)) (pointOf_pairingMap F v).symm))) := by
  let x := objMap (A.map (SegalGamma.ofFun (m' := 1) ![1, 1])) (pairOf v)
  let y := objMap (A.map (SegalGamma.unitHom (1 : ℕ))) (pointOf v)
  have hx : objMap (B.map (SegalGamma.ofFun (m' := 1) ![1, 1]))
      (pairOf ((pairingMap F).app (op ⦋0⦌) v)) = objMap (F.app (1 : ℕ)) x := by
    rw [pairOf_pairingMap, objMap_app_objMap]
  have hy : objMap (F.app (1 : ℕ)) y = objMap (B.map (SegalGamma.unitHom (1 : ℕ)))
      (pointOf ((pairingMap F).app (op ⦋0⦌) v)) := by
    rw [pointOf_pairingMap, objMap_app_objMap]
  have hz : lift ((A.obj (1 : ℕ)).objPoint x) ((A.obj (1 : ℕ)).objPoint y) ≫
      ((curryMap (F.app (1 : ℕ))).app (op ⦋0⦌) ⊗ₘ (curryMap (F.app (1 : ℕ))).app (op ⦋0⦌)) =
        𝟙 _ ≫ lift ((B.obj (1 : ℕ)).objPoint (objMap (F.app (1 : ℕ)) x))
          ((B.obj (1 : ℕ)).objPoint (objMap (F.app (1 : ℕ)) y)) := by
    ext : 1 <;> simp [objPoint_comp_curryMap]
  have h' : SSet.const ((hoPullback.snd _ _ ≫
        ((B.map (SegalGamma.ofFun ![1, 1])).app (op (zeroIndex 1)) ≫
          (B.obj (1 : ℕ)).map (toZero _).op ⊗ₘ
        (B.map (SegalGamma.unitHom (1 : ℕ))).app (op (zeroIndex 1)) ≫
          (B.obj (1 : ℕ)).map (toZero _).op)).app (op ⦋0⦌) ((pairingMap F).app (op ⦋0⦌) v)) =
      (lift ((B.obj (1 : ℕ)).objPoint (objMap (F.app (1 : ℕ)) x))
        ((B.obj (1 : ℕ)).objPoint (objMap (F.app (1 : ℕ)) y))).app (op (zeroIndex 0)) := by
    rw [← hx, hy]
    rfl
  have e : (hoCat.map (F.app (1 : ℕ))).map (pairingClass v) = hoCat.homMk (X := B.obj (1 : ℕ))
      (x := objMap (F.app (1 : ℕ)) x) (y := objMap (F.app (1 : ℕ)) y) (hoPullback.toFibre _ h') :=
    (hoCat.map_map_homMk _ _).trans (congrArg hoCat.homMk
      (toFibre_map _ _ v (congrArg (fun t => t.app (op (zeroIndex 0))) hz) rfl h'))
  refine (homMk_toFibre_eq _ hx hy h' rfl).trans ?_
  rw [← e, eqToHom_map]
  exact eqToHom_comp_eqToHom_comp _ _ _ _

section Universal

variable {D E D' E' : Type*} [Category* D] [Category* E] [Category* D'] [Category* E']
  {P μ : E ⥤ D} {P' μ' : E' ⥤ D'} (F₂ : E ⥤ E') [F₂.IsEquivalence] (F₁ : D ⥤ D')
  [F₁.IsEquivalence] (α : F₂ ⋙ P' ≅ P ⋙ F₁) (β : F₂ ⋙ μ' ≅ μ ⋙ F₁)

include α in
/-- Equivalences of categories that are compatible with the first object and the tensor product of
the pairs preserve and reflect universal arrows out of tensor products. -/
theorem forall_existsUnique_iff_of_equivalence {T : E} {u : D} (f : μ.obj T ⟶ u) :
    (∀ (S : E') (j : P'.obj S ≅ P'.obj (F₂.obj T)) (g : μ'.obj S ⟶ F₁.obj u),
      ∃! Φ : S ⟶ F₂.obj T, P'.map Φ = j.hom ∧ μ'.map Φ ≫ β.hom.app T ≫ F₁.map f = g) ↔
    ∀ (S : E) (j : P.obj S ≅ P.obj T) (g : μ.obj S ⟶ u),
      ∃! Φ : S ⟶ T, P.map Φ = j.hom ∧ μ.map Φ ≫ f = g := by
  have key : ∀ {S : E} (Φ : S ⟶ T) (j : P.obj S ⟶ P.obj T) (g : μ.obj S ⟶ u),
      (P'.map (F₂.map Φ) = α.hom.app S ≫ F₁.map j ≫ α.inv.app T ∧
        μ'.map (F₂.map Φ) ≫ β.hom.app T ≫ F₁.map f = β.hom.app S ≫ F₁.map g) ↔
      P.map Φ = j ∧ μ.map Φ ≫ f = g := by
    intro S Φ j g
    have hα := α.hom.naturality Φ
    have hβ := β.hom.naturality Φ
    dsimp at hα hβ
    rw [reassoc_of% hβ, cancel_epi, ← F₁.map_comp, F₁.map_injective.eq_iff,
      ← cancel_mono (α.hom.app T), hα]
    simp [F₁.map_injective.eq_iff]
  constructor
  · intro h S j g
    obtain ⟨Φ', h₁, h₂⟩ := h (F₂.obj S) (α.app S ≪≫ F₁.mapIso j ≪≫ (α.app T).symm)
      (β.hom.app S ≫ F₁.map g)
    refine ⟨F₂.preimage Φ', (key _ _ _).1 (by rw [F₂.map_preimage]; exact h₁), fun Φ hΦ => ?_⟩
    exact F₂.map_injective ((h₂ _ ((key _ _ _).2 hΦ)).trans (F₂.map_preimage _).symm)
  · intro h S' j' g'
    let S := F₂.objPreimage S'
    let i : F₂.obj S ≅ S' := F₂.objObjPreimageIso S'
    have key' : ∀ Φ : S ⟶ T,
        (P.map Φ = F₁.preimage (α.inv.app S ≫ P'.map i.hom ≫ j'.hom ≫ α.hom.app T) ∧
          μ.map Φ ≫ f = F₁.preimage (β.inv.app S ≫ μ'.map i.hom ≫ g')) ↔
        P'.map (i.inv ≫ F₂.map Φ) = j'.hom ∧
          μ'.map (i.inv ≫ F₂.map Φ) ≫ β.hom.app T ≫ F₁.map f = g' := by
      intro Φ
      rw [← key, F₁.map_preimage, F₁.map_preimage]
      simp [← cancel_epi (P'.map i.inv), ← cancel_epi (μ'.map i.inv)]
    obtain ⟨Φ, h₁, h₂⟩ := h S
      (F₁.preimageIso ((α.app S).symm ≪≫ P'.mapIso i ≪≫ j' ≪≫ α.app T))
      (F₁.preimage (β.inv.app S ≫ μ'.map i.hom ≫ g'))
    refine ⟨i.inv ≫ F₂.map Φ, (key' Φ).1 h₁, fun Φ' h' => ?_⟩
    obtain ⟨Φ', rfl⟩ : ∃ Ψ : S ⟶ T, i.inv ≫ F₂.map Ψ = Φ' := ⟨F₂.preimage (i.hom ≫ Φ'), by simp⟩
    rw [h₂ _ ((key' _).2 h')]

end Universal

section Zero

variable {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}

/-- **A pairing is nondegenerate** exactly when its first object has a dual and its arrow is
universal. -/
theorem isNondegenerate_iff [MonoidalCategory (hoCat (A.obj (1 : ℕ)))]
    [SymmetricCategory (hoCat (A.obj (1 : ℕ)))] (c : InducedComparisons A)
    (v : (pairingSpace A) _⦋0⦌) :
    IsNondegenerate c v ↔ Nonempty (HasLeftDual (hoCat.mk ((object A 0).app (op ⦋0⦌) v))) ∧
      IsUniversalArrow A (pairingClass v) := by
  refine (exists_evaluation_eq_iff _).trans (and_congr_right fun _ =>
    Iff.trans ?_ (isUniversalArrow_iff c (pairingClass v)).symm)
  let u := c.unitIso.app (hoCat.mk (pointOf v))
  have h : pairing c v =
      (c.tensorIso.hom.app (hoCat.mk (pairOf v)) ≫ pairingClass v) ≫ u.inv :=
    (Category.assoc _ _ _).symm
  exact ⟨CostructuredArrow.nonempty_isUniversal_of_iso (Iso.refl _) u
      ((Iso.comp_inv_eq _).1 h.symm |>.symm.trans (Category.id_comp _).symm),
    CostructuredArrow.nonempty_isUniversal_of_iso (Iso.refl _) u.symm
      (h.symm.trans (Category.id_comp _).symm)⟩

/-- A monoidal equivalence preserves and reflects the objects with a left dual. -/
theorem nonempty_hasLeftDual_iff_of_equivalence {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] (Φ : C ⥤ D) [Φ.Monoidal] [Φ.IsEquivalence] (x : C) :
    Nonempty (HasLeftDual (Φ.obj x)) ↔ Nonempty (HasLeftDual x) :=
  ⟨fun ⟨_⟩ => ⟨hasLeftDualOfEquivalence (F := Φ) Φ.asEquivalence.toAdjunction x⟩,
    fun ⟨d⟩ => ⟨@HasLeftDual.mk _ _ _ _ (Φ.obj d.leftDual)
      (Functor.Monoidal.mapExactPairing Φ _ _)⟩⟩

/-- A map of symmetric monoidal Segal spaces that is an equivalence from the homotopy category of
`A⟨1⟩` is one from that of `A⟨2⟩`. -/
theorem isEquivalence_hoCat_map_two (hA : IsSymmetricMonoidal A) (hB : IsSymmetricMonoidal B)
    (F : A ⟶ B) [(hoCat.map (F.app (1 : ℕ))).IsEquivalence] :
    (hoCat.map (F.app (2 : ℕ))).IsEquivalence := by
  let F₁ := hoCat.map (F.app (1 : ℕ))
  let F₂ := hoCat.map (F.app (2 : ℕ))
  let P (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) (i : Fin 2) :=
    hoCat.map (A.map (SegalGamma.segalMorphism 2 i))
  have : ((P A 0).prod' (P A 1)).IsEquivalence := Bridge.isEquivalence_segalPair hA
  have : ((P B 0).prod' (P B 1)).IsEquivalence := Bridge.isEquivalence_segalPair hB
  have h (i : Fin 2) : F₂ ⋙ P B i = P A i ⋙ F₁ := (Bridge.hoCat_map_comp_app F _).symm
  have : (F₂ ⋙ (P B 0).prod' (P B 1)).IsEquivalence := by
    change ((F₂ ⋙ P B 0).prod' (F₂ ⋙ P B 1)).IsEquivalence
    rw [h, h]
    have : (F₁.prod F₁).IsEquivalence :=
      (F₁.asEquivalence.prod F₁.asEquivalence).isEquivalence_functor
    exact inferInstanceAs ((P A 0).prod' (P A 1) ⋙ F₁.prod F₁).IsEquivalence
  exact Functor.isEquivalence_of_comp_right F₂ ((P B 0).prod' (P B 1))

/-- An equivalence of symmetric monoidal Segal spaces preserves and reflects universal arrows. -/
theorem isUniversalArrow_map_iff (hA : IsSymmetricMonoidal A) (hB : IsSymmetricMonoidal B)
    (F : A ⟶ B) [(hoCat.map (F.app (1 : ℕ))).IsEquivalence] {t : hoCat (A.obj (2 : ℕ))}
    {u : hoCat (A.obj (1 : ℕ))}
    (f : (hoCat.map (A.map (SegalGamma.ofFun ![1, 1]))).obj t ⟶ u) :
    IsUniversalArrow B (T := (hoCat.map (F.app (2 : ℕ))).obj t)
      (eqToHom (Functor.congr_obj (Bridge.hoCat_map_comp_app F _).symm t) ≫
        (hoCat.map (F.app (1 : ℕ))).map f) ↔
      IsUniversalArrow A f := by
  have := isEquivalence_hoCat_map_two hA hB F
  have h := forall_existsUnique_iff_of_equivalence (hoCat.map (F.app (2 : ℕ)))
    (hoCat.map (F.app (1 : ℕ)))
    (eqToIso (Bridge.hoCat_map_comp_app F (SegalGamma.segalMorphism 2 0)).symm)
    (eqToIso (Bridge.hoCat_map_comp_app F (SegalGamma.ofFun (m' := 1) ![1, 1])).symm) f
  rw [eqToIso.hom, eqToHom_app] at h
  exact h

/-- Whether an arrow is universal does not change when its ends are identified with others. -/
theorem isUniversalArrow_eqToHom_iff {t t' : hoCat (A.obj (2 : ℕ))} {u u' : hoCat (A.obj (1 : ℕ))}
    (ht : t' = t) (hu : u = u') (f : (hoCat.map (A.map (SegalGamma.ofFun ![1, 1]))).obj t ⟶ u) :
    IsUniversalArrow A
      ((hoCat.map (A.map (SegalGamma.ofFun ![1, 1]))).map (eqToHom ht) ≫ f ≫ eqToHom hu) ↔
      IsUniversalArrow A f := by
  subst ht hu
  simp

/-- An equivalence of symmetric monoidal Segal spaces preserves and reflects the pairings with a
universal arrow. -/
theorem isUniversalArrow_pairingMap_iff (hA : IsSymmetricMonoidal A) (hB : IsSymmetricMonoidal B)
    (F : A ⟶ B) [(hoCat.map (F.app (1 : ℕ))).IsEquivalence] (v : (pairingSpace A) _⦋0⦌) :
    IsUniversalArrow B (pairingClass ((pairingMap F).app _ v)) ↔
      IsUniversalArrow A (pairingClass v) := by
  rw [pairingClass_pairingMap]
  exact (isUniversalArrow_eqToHom_iff _ _ _).trans
    (isUniversalArrow_map_iff hA hB F (pairingClass v))

/-- **A pairing is nondegenerate** exactly when its image under an equivalence of symmetric monoidal
Segal spaces is. -/
theorem isNondegenerate_pairingMap_iff [MonoidalCategory (hoCat (A.obj (1 : ℕ)))]
    [SymmetricCategory (hoCat (A.obj (1 : ℕ)))] [MonoidalCategory (hoCat (B.obj (1 : ℕ)))]
    [SymmetricCategory (hoCat (B.obj (1 : ℕ)))] (c : InducedComparisons A)
    (c' : InducedComparisons B) (F : A ⟶ B) [(hoCat.map (F.app (1 : ℕ))).IsEquivalence]
    (v : (pairingSpace A) _⦋0⦌) :
    IsNondegenerate c' ((pairingMap F).app _ v) ↔ IsNondegenerate c v := by
  rw [isNondegenerate_iff, isNondegenerate_iff]
  refine and_congr ?_
    (isUniversalArrow_pairingMap_iff c.isSymmetricMonoidal c'.isSymmetricMonoidal F v)
  obtain ⟨b⟩ := InducedComparisons.nonempty_braided_map ⟨c⟩ c.isSymmetricMonoidal ⟨c'⟩ F
  have e : (object B 0).app (op ⦋0⦌) ((pairingMap F).app (op ⦋0⦌) v) =
      objMap (F.app (1 : ℕ)) ((object A 0).app (op ⦋0⦌) v) :=
    (congrArg (objMap (B.map (SegalGamma.segalMorphism 2 0))) (pairOf_pairingMap F v)).trans
      (objMap_app_objMap F _ _).symm
  rw [e]
  exact nonempty_hasLeftDual_iff_of_equivalence (hoCat.map (F.app (1 : ℕ))) _

end Zero

end Published2.Links.CobordismLow
