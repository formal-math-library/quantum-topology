import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.EnMonoidal
import Canon.Lemmas.FurtherNotions.UniversalDualizablePart.Objects

/-!
# Pointed (∞,k)-categories

An `E_0`-monoidal (∞,k)-category is an (∞,k)-category with an object.  In a localisation of the
category of complete k-fold Segal spaces at the levelwise weak equivalences, such a pair is an
object with a map from the point.

## Main results

* `HigherCat.EnMonoidalCategory.exists_basePoint_eq`: every (∞,k)-category with an object arises.
* `HigherCat.EnMonoidalCategory.exists_iso_comp_pick_iff`: the equivalences.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CobordismGeneral FurtherNotions

noncomputable section

namespace HigherCat

open InftyNCat

section Localization

variable {k : ℕ} {H : Type*} [Category* H] (G : InftyNCat.{u} k ⥤ H)
  [hG : G.IsLocalization (levelwiseWeakEquivalences k)]

/-- Fractions in a localisation at the levelwise weak equivalences. -/
theorem InftyNCat.exists_fraction {X Y : InftyNCat.{u} k} (m : G.obj X ⟶ G.obj Y) :
    ∃ (R : InftyNCat.{u} k) (f : X ⟶ R) (s : Y ⟶ R), levelwiseWeakEquivalences k s ∧
      m ≫ G.map s = G.map f := by
  have e := Models.diagramEquivalences_inftyNCat.{u} k
  have : G.IsLocalization (Models.diagramEquivalences
      (ObjectProperty.ι (IsCompleteNFoldSegal.{u} (n := k)))) := e.symm ▸ hG
  obtain ⟨R, f, s, hs, h⟩ := Models.exists_fraction (Models.isKanSaturated_inftyNCat k) G m
  exact ⟨R, f, s, e ▸ hs, h⟩

/-- Two objects give the same map from the point in a localisation exactly when a path joins
them. -/
theorem InftyNCat.map_pick_eq_iff {X : InftyNCat.{u} k} (x y : X.obj.Obj) :
    G.map (pick x) = G.map (pick y) ↔
      π₀.mk (X := X.obj.obj (op (zeroIndex k))) x = π₀.mk y := by
  have h := Q_map_eq_iff_π₀_of_point (pick x) (pick y)
  rw [pointValue_pick, pointValue_pick] at h
  let W := levelwiseWeakEquivalences.{u} k
  rw [← h, ← Localization.homEquiv_map W W.Q G, ← Localization.homEquiv_map W W.Q G,
    EmbeddingLike.apply_eq_iff_eq]

/-- Every map from the point in a localisation picks an object. -/
theorem InftyNCat.exists_map_pick_eq {X : InftyNCat.{u} k} (m : G.obj (point k) ⟶ G.obj X) :
    ∃ x : X.obj.Obj, G.map (pick x) = m := by
  let W := levelwiseWeakEquivalences.{u} k
  obtain ⟨p, hp⟩ := exists_Q_map_eq_of_point ((Localization.homEquiv W W.Q G).symm m)
  refine ⟨pointValue p, ?_⟩
  rw [(pointValue_bijective _).1 (pointValue_pick (pointValue p)),
    ← Localization.homEquiv_map W W.Q G, hp, Equiv.apply_symm_apply]

/-- The point is a final object of a localisation. -/
theorem InftyNCat.nonempty_unique_hom_point (z : H) : Nonempty (Unique (z ⟶ G.obj (point k))) := by
  have := Localization.essSurj G (levelwiseWeakEquivalences k)
  let i := G.objObjPreimageIso z
  refine ⟨⟨⟨i.inv ≫ G.map (toPoint _)⟩, fun f => (Iso.eq_inv_comp i).2 ?_⟩⟩
  let W := levelwiseWeakEquivalences.{u} k
  exact (Localization.homEquiv W G W.Q).injective (eq_of_hom_point _ _)

end Localization

/-- Putting entries in front of a multi-index and dropping them again. -/
theorem prependIndexFunctor_comp_dropIndexFunctor {n : ℕ} (a : Fin n → SimplexCategory) (k : ℕ) :
    prependIndexFunctor a k ⋙ dropIndexFunctor n k = 𝟭 _ :=
  Functor.pi_ext _ _ fun j => prependIndexFunctor_comp_eval_natAdd a k j

/-- Putting no entries in front of a multi-index is an equivalence. -/
instance isEquivalence_prependIndexFunctor (a : Fin 0 → SimplexCategory) (k : ℕ) :
    (prependIndexFunctor a k).IsEquivalence := by
  have h : dropIndexFunctor 0 k ⋙ prependIndexFunctor a k = 𝟭 _ := by
    refine Functor.pi_ext _ _ fun i => ?_
    induction i using Fin.addCases with
    | left i => exact i.elim0
    | right j =>
      rw [Functor.assoc, prependIndexFunctor_comp_eval_natAdd]
      rfl
  exact .mk' (dropIndexFunctor 0 k)
    (eqToIso (prependIndexFunctor_comp_dropIndexFunctor a k).symm) (eqToIso h)

namespace EnMonoidalCategory

variable {k : ℕ}

/-- The underlying (∞,k)-category of an `E_n`-monoidal one. -/
abbrev toInftyNCat {n : ℕ} (E : EnMonoidalCategory.{u} n k) : InftyNCat.{u} k :=
  ⟨E.underlying, E.isIteratedMonoid.1 _⟩

/-- An object of the carrier of an `E_0`-monoidal (∞,k)-category, as an object of the underlying
(∞,k)-category. -/
def underlyingObj (E : EnMonoidalCategory.{u} 0 k) (x : E.carrier.Obj) : E.toInftyNCat.obj.Obj :=
  (E.carrier.map (toZero _).op).app (op ⦋0⦌) x

/-- The unit of an `E_0`-monoidal (∞,k)-category, as an object of the underlying one. -/
abbrev basePoint (E : EnMonoidalCategory.{u} 0 k) : E.toInftyNCat.obj.Obj :=
  E.underlyingObj (E.unit rfl)

/-- Every (∞,k)-category with an object underlies an `E_0`-monoidal one. -/
theorem exists_basePoint_eq {Y : InftyNCat.{u} k} (y : Y.obj.Obj) :
    ∃ (E : EnMonoidalCategory.{u} 0 k) (i : E.toInftyNCat ≅ Y),
      (i.hom.hom.app (op (zeroIndex k))).app (op ⦋0⦌) E.basePoint = y := by
  have key (Φ : (Fin k → SimplexCategory) ⥤ (Fin k → SimplexCategory)) (e : Φ = 𝟭 _)
      (hΦ : IsInftyNCategory (Φ.op ⋙ Y.obj)) (t : Φ.obj (zeroIndex k) ⟶ zeroIndex k) :
      ∃ i : (⟨Φ.op ⋙ Y.obj, hΦ⟩ : InftyNCat.{u} k) ≅ Y,
        (i.hom.hom.app (op (zeroIndex k))).app (op ⦋0⦌) ((Y.obj.map t.op).app (op ⦋0⦌) y) = y := by
    subst e
    have ht : t = 𝟙 (zeroIndex k) := funext fun _ => Subsingleton.elim _ _
    refine ⟨Iso.refl Y, ?_⟩
    rw [ht]
    exact congrArg (fun f => f.app (op ⦋0⦌) y) (Y.obj.map_id _)
  let E : EnMonoidalCategory.{u} 0 k :=
    { carrier := (dropIndexFunctor 0 k).op ⋙ Y.obj
      isIteratedMonoid := ⟨fun a => by
        change IsInftyNCategory ((prependIndexFunctor a k ⋙ dropIndexFunctor 0 k).op ⋙ Y.obj)
        rw [prependIndexFunctor_comp_dropIndexFunctor]
        exact Y.property, fun i => i.elim0, fun i => i.elim0⟩
      unit := fun _ => y }
  exact ⟨E, key _ (prependIndexFunctor_comp_dropIndexFunctor _ k) (E.isIteratedMonoid.1 _)
    ((dropIndexFunctor 0 k).map (toZero ((prependIndexFunctor _ k).obj (zeroIndex k))))⟩

/-- Paths between objects are the same in the carrier and in the underlying (∞,k)-category. -/
theorem π₀_underlyingObj_eq_iff (E : EnMonoidalCategory.{u} 0 k) (x y : E.carrier.Obj) :
    π₀.mk (X := E.toInftyNCat.obj.obj (op (zeroIndex k))) (E.underlyingObj x) =
        π₀.mk (E.underlyingObj y) ↔
      π₀.mk (X := E.carrier.obj (op (zeroIndex (0 + k)))) x = π₀.mk y := by
  have h : (prependIndexFunctor (fun _ : Fin 0 => ⦋1⦌) k).obj (zeroIndex k) = zeroIndex _ := by
    funext i
    induction i using Fin.addCases with
    | left i => exact i.elim0
    | right j => exact prependIndexFunctor_obj_natAdd _ _ j
  have key (z : Fin (0 + k) → SimplexCategory) (hz : z = zeroIndex _) (t : z ⟶ zeroIndex _) :
      π₀.mk ((E.carrier.map t.op).app (op ⦋0⦌) x) = π₀.mk ((E.carrier.map t.op).app (op ⦋0⦌) y) ↔
        π₀.mk (X := E.carrier.obj (op (zeroIndex (0 + k)))) x = π₀.mk y := by
    subst hz
    have ht : t = 𝟙 _ := funext fun _ => Subsingleton.elim _ _
    rw [ht, op_id, E.carrier.map_id]
    rfl
  exact key _ h _

/-- The map of underlying (∞,k)-categories of a map of carriers. -/
def underlyingMap {n : ℕ} {E R : EnMonoidalCategory.{u} n k} (f : E.carrier ⟶ R.carrier) :
    E.toInftyNCat ⟶ R.toInftyNCat :=
  ObjectProperty.homMk (Functor.whiskerLeft (prependIndexFunctor _ k).op f)

/-- The map of underlying (∞,k)-categories on objects. -/
theorem pick_underlyingObj_comp {E R : EnMonoidalCategory.{u} 0 k} (f : E.carrier ⟶ R.carrier)
    (x : E.carrier.Obj) :
    pick (E.underlyingObj x) ≫ underlyingMap f =
      pick (R.underlyingObj ((f.app (op (zeroIndex _))).app (op ⦋0⦌) x)) := by
  refine (pointValue_bijective _).1 ?_
  rw [pointValue_comp, pointValue_pick, pointValue_pick]
  exact congrArg (fun q : E.carrier.obj (op (zeroIndex _)) ⟶ R.carrier.obj _ => q.app (op ⦋0⦌) x)
    (f.naturality (toZero ((prependIndexFunctor _ k).obj (zeroIndex k))).op)

variable {H : Type*} [Category* H] (G : InftyNCat.{u} k ⥤ H)
  [G.IsLocalization (levelwiseWeakEquivalences k)]

/-- A map of carriers respects the units up to a path exactly when it respects the maps from the
point. -/
theorem map_pick_comp_underlyingMap_eq_iff {E R : EnMonoidalCategory.{u} 0 k}
    (f : E.carrier ⟶ R.carrier) :
    G.map (pick E.basePoint) ≫ G.map (underlyingMap f) = G.map (pick R.basePoint) ↔
      π₀.mk ((f.app (op (zeroIndex _))).app (op ⦋0⦌) (E.unit rfl)) = π₀.mk (R.unit rfl) := by
  rw [← G.map_comp, pick_underlyingObj_comp, map_pick_eq_iff, π₀_underlyingObj_eq_iff]

/-- A map of underlying (∞,k)-categories comes from a map of carriers. -/
theorem exists_underlyingMap_eq {E R : EnMonoidalCategory.{u} 0 k}
    (h : E.toInftyNCat ⟶ R.toInftyNCat) : ∃ f : E.carrier ⟶ R.carrier, underlyingMap f = h := by
  let V := (Functor.whiskeringLeft _ _ SSet.{u}).obj
    (prependIndexFunctor (fun _ : Fin 0 => ⦋1⦌) k).op
  exact ⟨V.preimage (X := E.carrier) (Y := R.carrier) h.hom,
    ObjectProperty.hom_ext _ (V.map_preimage (X := E.carrier) (Y := R.carrier) h.hom)⟩

/-- A map of carriers is a levelwise weak equivalence if it is one of underlying
(∞,k)-categories. -/
theorem isWeakEquivalence_app {E R : EnMonoidalCategory.{u} 0 k} {f : E.carrier ⟶ R.carrier}
    (h : levelwiseWeakEquivalences k (underlyingMap f)) (x) : IsWeakEquivalence (f.app x) := by
  induction x using Opposite.rec with | _ x
  have hx := prependIndexFunctor_obj_comp x
  rw [Subsingleton.elim (fun i : Fin 0 => x (Fin.castAdd k i)) fun _ => ⦋1⦌] at hx
  exact hx ▸ h _

/-- **Equivalent pointed (∞,k)-categories.**  In a localisation, two (∞,k)-categories with an object
are isomorphic under the point exactly when levelwise weak equivalences that respect the objects up
to paths join them to a third one. -/
theorem exists_iso_comp_pick_iff (E E' : EnMonoidalCategory.{u} 0 k) :
    (∃ t : G.obj E.toInftyNCat ≅ G.obj E'.toInftyNCat,
      G.map (pick E.basePoint) ≫ t.hom = G.map (pick E'.basePoint)) ↔
    ∃ (R : EnMonoidalCategory.{u} 0 k) (f : E.carrier ⟶ R.carrier) (g : E'.carrier ⟶ R.carrier),
      (∀ x, IsWeakEquivalence (f.app x)) ∧ (∀ x, IsWeakEquivalence (g.app x)) ∧
      π₀.mk ((f.app (op (zeroIndex _))).app (op ⦋0⦌) (E.unit rfl)) = π₀.mk (R.unit rfl) ∧
      π₀.mk ((g.app (op (zeroIndex _))).app (op ⦋0⦌) (E'.unit rfl)) = π₀.mk (R.unit rfl) := by
  simp only [← map_pick_comp_underlyingMap_eq_iff G]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨Y, f, s, hs, h⟩ := exists_fraction G t.hom
    obtain ⟨R, i, hi⟩ := exists_basePoint_eq (pointValue (pick E.basePoint ≫ f))
    obtain ⟨f', hf'⟩ := exists_underlyingMap_eq (f ≫ i.inv)
    obtain ⟨s', hs'⟩ := exists_underlyingMap_eq (s ≫ i.inv)
    have hi' : pick R.basePoint ≫ i.hom = pick E.basePoint ≫ f := (pointValue_bijective _).1 (by
      rw [← hi, pointValue_comp, pointValue_pick])
    have := Localization.inverts G _ s hs
    have hf : IsIso (G.map f) := h ▸ inferInstance
    have h₁ : pick E.basePoint ≫ underlyingMap f' = pick R.basePoint := by
      rw [hf', ← reassoc_of% hi', Iso.hom_inv_id, Category.comp_id]
    refine ⟨R, f', s', isWeakEquivalence_app ?_, isWeakEquivalence_app ?_, ?_, ?_⟩
    · have : IsIso (G.map (underlyingMap f')) := by
        rw [hf', G.map_comp]
        infer_instance
      exact Models.mem_levelwiseWeakEquivalences_of_isIso_map G _
    · have : IsIso (G.map (underlyingMap s')) := by
        rw [hs', G.map_comp]
        infer_instance
      exact Models.mem_levelwiseWeakEquivalences_of_isIso_map G _
    · rw [← G.map_comp, h₁]
    · rw [← h₁, hf', hs', ← ht, G.map_comp, G.map_comp, G.map_comp, Category.assoc, reassoc_of% h]
  · rintro ⟨R, f, g, hf, hg, hf', hg'⟩
    have := Localization.inverts G (levelwiseWeakEquivalences k) (underlyingMap f) fun _ => hf _
    have := Localization.inverts G (levelwiseWeakEquivalences k) (underlyingMap g) fun _ => hg _
    exact ⟨asIso (G.map (underlyingMap f)) ≪≫ (asIso (G.map (underlyingMap g))).symm, by
      simp [← hg', reassoc_of% hf']⟩

/-- **Pointed (∞,k)-categories are objects with a map from the point**, in every category
equivalent to a localisation of the category of complete k-fold Segal spaces at the levelwise weak
equivalences. -/
theorem exists_maps_of_isEquivalence {U : Type*} [Category* U] (F : U ⥤ H) [F.IsEquivalence]
    {one : U} (hone : ∀ z, Nonempty (Unique (z ⟶ F.obj one))) :
    ∃ (A : EnMonoidalCategory.{u} 0 k → U) (η : ∀ E, one ⟶ A E),
      (∀ B (v : one ⟶ B), ∃ E, ∃ t : A E ≅ B, η E ≫ t.hom = v) ∧
      (∀ E E', (∃ t : A E ≅ A E', η E ≫ t.hom = η E') ↔
        ∃ (R : EnMonoidalCategory.{u} 0 k) (f : E.carrier ⟶ R.carrier)
          (g : E'.carrier ⟶ R.carrier),
          (∀ x, IsWeakEquivalence (f.app x)) ∧ (∀ x, IsWeakEquivalence (g.app x)) ∧
          π₀.mk ((f.app (op (zeroIndex _))).app (op ⦋0⦌) (E.unit rfl)) = π₀.mk (R.unit rfl) ∧
          π₀.mk ((g.app (op (zeroIndex _))).app (op ⦋0⦌) (E'.unit rfl)) = π₀.mk (R.unit rfl)) ∧
      ∀ E, ∃ t : F.obj (A E) ≅ G.obj E.toInftyNCat, ∀ s : F.obj one ⟶ G.obj (point k),
        F.map (η E) ≫ t.hom = s ≫ G.map (pick E.basePoint) := by
  have := Localization.essSurj G (levelwiseWeakEquivalences k)
  obtain ⟨hp⟩ := nonempty_unique_hom_point G (F.obj one)
  obtain ⟨h₁⟩ := hone (F.obj one)
  obtain ⟨h₂⟩ := nonempty_unique_hom_point G (G.obj (point k))
  obtain ⟨h₃⟩ := hone (G.obj (point k))
  obtain ⟨ω⟩ : Nonempty (F.obj one ≅ G.obj (point k)) := ⟨⟨hp.default, h₃.default,
    (h₁.uniq _).trans (h₁.uniq _).symm, (h₂.uniq _).trans (h₂.uniq _).symm⟩⟩
  let α (E : EnMonoidalCategory.{u} 0 k) := F.objObjPreimageIso (G.obj E.toInftyNCat)
  let η (E : EnMonoidalCategory.{u} 0 k) : one ⟶ F.objPreimage (G.obj E.toInftyNCat) :=
    F.preimage (ω.hom ≫ G.map (pick E.basePoint) ≫ (α E).inv)
  have hη (E) : F.map (η E) ≫ (α E).hom = ω.hom ≫ G.map (pick E.basePoint) := by
    simp [η]
  refine ⟨_, η, fun B v => ?_, fun E E' => ?_, fun E => ⟨α E, fun s => ?_⟩⟩
  · let β := G.objObjPreimageIso (F.obj B)
    obtain ⟨y, hy⟩ := exists_map_pick_eq G (ω.inv ≫ F.map v ≫ β.inv)
    obtain ⟨E, i, hi⟩ := exists_basePoint_eq y
    have hi' : pick E.basePoint ≫ i.hom = pick y := (pointValue_bijective _).1 (by
      rw [pointValue_comp, pointValue_pick, pointValue_pick, hi])
    refine ⟨E, F.preimageIso (α E ≪≫ G.mapIso i ≪≫ β), F.map_injective ?_⟩
    have h := congrArg (fun m => ω.hom ≫ m ≫ β.hom) ((congrArg G.map hi').trans hy)
    simpa [reassoc_of% hη E] using h
  · refine Iff.trans ⟨fun ⟨t, ht⟩ => ?_, fun ⟨t, ht⟩ => ?_⟩ (exists_iso_comp_pick_iff G E E')
    · refine ⟨(α E).symm ≪≫ F.mapIso t ≪≫ α E', ?_⟩
      rw [← cancel_epi ω.hom]
      simp [← reassoc_of% hη E, ← hη E', ← ht]
    · refine ⟨F.preimageIso (α E ≪≫ t ≪≫ (α E').symm), F.map_injective ?_⟩
      simp [reassoc_of% ht, η]
  · rw [hη, hp.uniq s, hp.uniq ω.hom]

end EnMonoidalCategory

end HigherCat
