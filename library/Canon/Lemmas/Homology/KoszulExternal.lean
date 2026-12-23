import Canon.Lemmas.Homology.MapBifunctorCone
import Mathlib.Algebra.Homology.BifunctorFlip
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The Koszul complex of an external product

If commuting endomorphisms `f` act on `K` and `g` on `L`, the Koszul complex of `f` and `g`
together on `F(K, L)` is `F` of the two Koszul complexes. With `F` the tensor product over the
constants and the covariant derivatives as endomorphisms, this says that the de Rham complex of
an external product is the tensor product of the de Rham complexes.

* `CochainComplex.nonempty_iteratedCone_append`: iterated cones compose.
* `CochainComplex.nonempty_iteratedCone_append_iso`: the external product.
-/

open CategoryTheory Limits HomologicalComplex

noncomputable section

namespace CochainComplex

section Compose

variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]

/-- Equal families of endomorphisms have isomorphic iterated cones. -/
theorem nonempty_iteratedCone_congr {n n' : ℕ} (e : n = n') {L : CochainComplex C ℤ}
    (f : Fin n → (L ⟶ L)) (f' : Fin n' → (L ⟶ L)) (h : ∀ i j, f i ≫ f j = f j ≫ f i)
    (h' : ∀ i j, f' i ≫ f' j = f' j ≫ f' i) (hf : ∀ i, f' (i.cast e) = f i) :
    Nonempty (iteratedCone n L f h ≅ iteratedCone n' L f' h') := by
  subst e
  obtain rfl : f' = f := funext hf
  exact ⟨Iso.refl _⟩

/-- The endomorphisms of an iterated cone induced by commuting ones commute. -/
theorem iteratedConeMap_comm (n : ℕ) {L : CochainComplex C ℤ} (f : Fin n → (L ⟶ L))
    (h : ∀ i j, f i ≫ f j = f j ≫ f i) {a b : L ⟶ L} (ha : ∀ i, f i ≫ a = a ≫ f i)
    (hb : ∀ i, f i ≫ b = b ≫ f i) (hab : a ≫ b = b ≫ a) :
    iteratedConeMap n f f h h a ha ≫ iteratedConeMap n f f h h b hb =
      iteratedConeMap n f f h h b hb ≫ iteratedConeMap n f f h h a ha := by
  rw [← iteratedConeMap_comp, ← iteratedConeMap_comp]
  simp only [hab]

/-- An iterated cone of an iterated cone is an iterated cone. -/
theorem nonempty_iteratedCone_append : ∀ (m n : ℕ) {L : CochainComplex C ℤ}
    (g : Fin m → (L ⟶ L)) (f : Fin n → (L ⟶ L)) (hg : ∀ i j, g i ≫ g j = g j ≫ g i)
    (hf : ∀ i j, f i ≫ f j = f j ≫ f i) (hgf : ∀ i j, g i ≫ f j = f j ≫ g i)
    (h : ∀ i j, Fin.append g f i ≫ Fin.append g f j = Fin.append g f j ≫ Fin.append g f i),
    Nonempty (iteratedCone (m + n) L (Fin.append g f) h ≅
      iteratedCone n (iteratedCone m L g hg)
        (fun i => iteratedConeMap m g g hg hg (f i) (fun j => hgf j i))
        fun i j => iteratedConeMap_comm m g hg _ _ (hf i j))
  | 0, n, L, g, f, hg, hf, hgf, h => by
    refine nonempty_iteratedCone_congr (Nat.zero_add n) _ _ _ _ fun i => ?_
    obtain rfl : g = Fin.elim0 := funext fun i => i.elim0
    exact (congrFun (Fin.elim0_append f) i).symm
  | m + 1, n, L, g, f, hg, hf, hgf, h => by
    have e : m + 1 + n = (m + n) + 1 := by omega
    have hF : ∀ i j, Fin.append g f (Fin.cast e.symm i) ≫ Fin.append g f (Fin.cast e.symm j) =
        Fin.append g f (Fin.cast e.symm j) ≫ Fin.append g f (Fin.cast e.symm i) :=
      fun i j => h _ _
    obtain ⟨e₁⟩ := nonempty_iteratedCone_congr e (Fin.append g f)
      (fun i => Fin.append g f (i.cast e.symm)) h hF (fun i => rfl)
    have h0 : Fin.append g f (Fin.cast e.symm 0) = g 0 := by
      rw [show Fin.cast e.symm 0 = Fin.castAdd n (0 : Fin (m + 1)) from Fin.ext rfl,
        Fin.append_left]
    have hsucc : ∀ i : Fin (m + n), Fin.append g f (Fin.cast e.symm i.succ) =
        Fin.append (fun j => g j.succ) f i := by
      intro i
      induction i using Fin.addCases with
      | left i =>
        rw [show Fin.cast e.symm (Fin.castAdd n i).succ = Fin.castAdd n i.succ from Fin.ext rfl,
          Fin.append_left, Fin.append_left]
      | right i =>
        rw [show Fin.cast e.symm (Fin.natAdd m i).succ = Fin.natAdd (m + 1) i from
          Fin.ext (by simp; omega), Fin.append_right, Fin.append_right]
    have hc : ∀ i, g 0 ≫ Fin.append (fun j => g j.succ) f i =
        Fin.append (fun j => g j.succ) f i ≫ g 0 := by
      intro i
      rw [← hsucc, ← h0]
      exact h _ _
    let g' := fun j : Fin m => coneEndo (g 0) (g j.succ) (hg _ _)
    let f' := fun j : Fin n => coneEndo (g 0) (f j) (hgf _ _)
    have happ : ∀ i, coneEndo (g 0) (Fin.append (fun j => g j.succ) f i) (hc i) =
        Fin.append g' f' i := by
      intro i
      induction i using Fin.addCases with
      | left i => simp [g']
      | right i => simp [f']
    obtain ⟨e₂⟩ := nonempty_iteratedCone_append m n g' f'
      (fun _ _ => coneEndo_comm _ _ _ _ _ (hg _ _)) (fun _ _ => coneEndo_comm _ _ _ _ _ (hf _ _))
      (fun _ _ => coneEndo_comm _ _ _ _ _ (hgf _ _))
      (fun i j => by
        rw [← happ, ← happ]
        refine coneEndo_comm _ _ _ _ _ ?_
        rw [← hsucc, ← hsucc]
        exact h _ _)
    refine ⟨e₁ ≪≫ eqToIso ?_ ≪≫ e₂⟩
    have key : ∀ (a : L ⟶ L) (Φ : Fin (m + n) → (L ⟶ L)) (hΦ : ∀ i, a ≫ Φ i = Φ i ≫ a)
        (hcm : ∀ i j, coneEndo a (Φ i) (hΦ i) ≫ coneEndo a (Φ j) (hΦ j) =
          coneEndo a (Φ j) (hΦ j) ≫ coneEndo a (Φ i) (hΦ i)),
        a = g 0 → (∀ i, Φ i = Fin.append (fun j => g j.succ) f i) →
        iteratedCone (m + n) (mappingCone a) (fun i => coneEndo a (Φ i) (hΦ i)) hcm =
          iteratedCone (m + n) (mappingCone (g 0)) (Fin.append g' f') (fun i j => by
            rw [← happ, ← happ]
            refine coneEndo_comm _ _ _ _ _ ?_
            rw [← hsucc, ← hsucc]
            exact h _ _) := by
      intro a Φ hΦ hcm ha hΦ'
      subst ha
      obtain rfl : Φ = _ := funext hΦ'
      simp only [happ]
    exact key _ _ _ _ h0 hsucc

end Compose

section External

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D] [Preadditive C₁]
  [Preadditive C₂] [Preadditive D] (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  [F.flip.Additive] [∀ Y, (F.flip.obj Y).Additive]
  [HasBinaryBiproducts C₁] [HasBinaryBiproducts C₂] [HasBinaryBiproducts D]
  [∀ (K : CochainComplex C₁ ℤ) (L : CochainComplex C₂ ℤ),
    HomologicalComplex.HasMapBifunctor K L F (ComplexShape.up ℤ)]
  [∀ (L : CochainComplex C₂ ℤ) (K : CochainComplex C₁ ℤ),
    HomologicalComplex.HasMapBifunctor L K F.flip (ComplexShape.up ℤ)]

omit [F.flip.Additive] [∀ Y, (F.flip.obj Y).Additive] [HasBinaryBiproducts C₁]
  [HasBinaryBiproducts C₂] [HasBinaryBiproducts D] in
/-- The exchange of the variables is natural. -/
theorem mapBifunctorFlipIso_naturality {K K' : CochainComplex C₁ ℤ} {L L' : CochainComplex C₂ ℤ}
    (a : K ⟶ K') (b : L ⟶ L') :
    mapBifunctorMap b a F.flip (ComplexShape.up ℤ) ≫
        (mapBifunctorFlipIso K' L' F (ComplexShape.up ℤ)).hom =
      (mapBifunctorFlipIso K L F (ComplexShape.up ℤ)).hom ≫
        mapBifunctorMap a b F (ComplexShape.up ℤ) :=
  HomologicalComplex.hom_ext _ _ fun n => mapBifunctor.hom_ext fun p q h => by
    simp only [HomologicalComplex.comp_f, ι_mapBifunctorMap_assoc, ι_mapBifunctorFlipIso_hom,
      ι_mapBifunctorFlipIso_hom_assoc, Linear.comp_units_smul, Linear.units_smul_comp,
      ι_mapBifunctorMap, Functor.flip_obj_map, Functor.flip_map_app]
    rw [NatTrans.naturality_assoc]

/-- The Koszul complex of commuting endomorphisms of `K` and of `L` acting on `F(K, L)` is `F` of
the two Koszul complexes. -/
theorem nonempty_iteratedCone_append_iso (m n : ℕ) {K : CochainComplex C₁ ℤ}
    {L : CochainComplex C₂ ℤ} (g : Fin m → (L ⟶ L)) (f : Fin n → (K ⟶ K))
    (hg : ∀ i j, g i ≫ g j = g j ≫ g i) (hf : ∀ i j, f i ≫ f j = f j ≫ f i)
    (h : ∀ i j, Fin.append (fun l => mapBifunctorMap (𝟙 K) (g l) F (ComplexShape.up ℤ))
        (fun l => mapBifunctorMap (f l) (𝟙 L) F (ComplexShape.up ℤ)) i ≫
      Fin.append (fun l => mapBifunctorMap (𝟙 K) (g l) F (ComplexShape.up ℤ))
        (fun l => mapBifunctorMap (f l) (𝟙 L) F (ComplexShape.up ℤ)) j =
      Fin.append (fun l => mapBifunctorMap (𝟙 K) (g l) F (ComplexShape.up ℤ))
        (fun l => mapBifunctorMap (f l) (𝟙 L) F (ComplexShape.up ℤ)) j ≫
      Fin.append (fun l => mapBifunctorMap (𝟙 K) (g l) F (ComplexShape.up ℤ))
        (fun l => mapBifunctorMap (f l) (𝟙 L) F (ComplexShape.up ℤ)) i) :
    Nonempty (iteratedCone (m + n) (HomologicalComplex.mapBifunctor K L F (ComplexShape.up ℤ))
        (Fin.append (fun l => mapBifunctorMap (𝟙 K) (g l) F (ComplexShape.up ℤ))
          (fun l => mapBifunctorMap (f l) (𝟙 L) F (ComplexShape.up ℤ))) h ≅
      HomologicalComplex.mapBifunctor (iteratedCone n K f hf) (iteratedCone m L g hg) F
        (ComplexShape.up ℤ)) := by
  set G := fun l => mapBifunctorMap (𝟙 K) (g l) F (ComplexShape.up ℤ)
  set Φ := fun l => mapBifunctorMap (f l) (𝟙 L) F (ComplexShape.up ℤ)
  have hG : ∀ i j, G i ≫ G j = G j ≫ G i := fun i j => by
    simpa using h (Fin.castAdd n i) (Fin.castAdd n j)
  have hΦ : ∀ i j, Φ i ≫ Φ j = Φ j ≫ Φ i := fun i j => by
    simpa using h (Fin.natAdd m i) (Fin.natAdd m j)
  have hGΦ : ∀ i j, G i ≫ Φ j = Φ j ≫ G i := fun i j => by
    simpa using h (Fin.castAdd n i) (Fin.natAdd m j)
  let e₂ : iteratedCone m (HomologicalComplex.mapBifunctor K L F (ComplexShape.up ℤ)) G hG ≅
      leftObj F (iteratedCone m L g hg) K :=
    iteratedConeIso m G (fun l => leftMap F.flip K (g l)) hG
        (fun i j => by simp only [← leftMap_comp, hg])
        (mapBifunctorFlipIso K L F (ComplexShape.up ℤ)).symm (fun l => by
          rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
          exact (mapBifunctorFlipIso_naturality F (𝟙 K) (g l)).symm) ≪≫
      (mapBifunctorIteratedConeIso F.flip K m g hg).symm ≪≫
        mapBifunctorFlipIso K (iteratedCone m L g hg) F (ComplexShape.up ℤ)
  have he₂ : ∀ l, iteratedConeMap m G G hG hG (Φ l) (fun j => hGΦ j l) ≫ e₂.hom =
      e₂.hom ≫ leftMap F (iteratedCone m L g hg) (f l) := fun l => by
    simp only [e₂, Iso.trans_hom, Iso.symm_hom, iteratedConeIso_hom, Category.assoc]
    rw [← mapBifunctorFlipIso_naturality F (f l) (𝟙 (iteratedCone m L g hg)),
      ← reassoc_of% mapBifunctorIteratedConeIso_inv_naturality F.flip (f l) m g hg,
      ← Category.assoc, ← iteratedConeMap_comp, ← Category.assoc, ← Category.assoc,
      ← iteratedConeMap_comp]
    rw [Category.assoc]
    have e : Φ l ≫ (mapBifunctorFlipIso K L F (ComplexShape.up ℤ)).inv =
        (mapBifunctorFlipIso K L F (ComplexShape.up ℤ)).inv ≫
          mapBifunctorMap (𝟙 L) (f l) F.flip (ComplexShape.up ℤ) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (mapBifunctorFlipIso_naturality F (f l) (𝟙 L)).symm
    simp only [e]
  obtain ⟨e₁⟩ := nonempty_iteratedCone_append m n G Φ hG hΦ hGΦ h
  exact ⟨e₁ ≪≫ iteratedConeIso n _ _ _ (fun i j => by simp only [← leftMap_comp, hf]) e₂ he₂ ≪≫
    (mapBifunctorIteratedConeIso F (iteratedCone m L g hg) n f hf).symm⟩

end External

end CochainComplex

end
