/-
Homogeneous functors that fix objects up to isomorphism.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.ZigzagObjects

/-!
# Homogeneous functors that fix objects

Let `K` be an endofunctor of a semisimple locally finite category that commutes with scalar
multiplication and takes every object to an isomorphic one.  Then `K` is additive, as it keeps
biproducts, and is an equivalence.

* `HigherFusion.isEquivalence_of_map_smul_of_obj_iso`: the equivalence.
-/

open CategoryTheory CategoryTheory.Limits TensorCat

noncomputable section

namespace HigherFusion

universe w v u

variable {k : Type w} [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [IsLocallyFinite k D]

include k in
/-- A split monomorphism between isomorphic objects with finite-dimensional endomorphisms is an
isomorphism. -/
theorem isIso_of_split_of_iso {x y : D} (v : x ⟶ y) (u : y ⟶ x) (h : v ≫ u = 𝟙 x) (φ : y ≅ x) :
    IsIso v := by
  have := IsLocallyFinite.finite_hom (k := k) x x
  let L := Linear.leftComp k x (φ.inv ≫ u)
  let R := Linear.rightComp k x (v ≫ φ.hom)
  -- right multiplication by an element with a right inverse is injective
  have hR : Function.Injective R := fun a b e => by
    have e' := congrArg (fun t => t ≫ φ.inv ≫ u) e
    simpa [R, Category.assoc, h] using e'
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 hR (𝟙 x)
  have hw' : w ≫ v ≫ φ.hom = 𝟙 x := hw
  have hl : (φ.hom ≫ w) ≫ v = 𝟙 y := by
    rw [← cancel_mono φ.hom, Category.assoc, Category.assoc, hw', Category.comp_id,
      Category.id_comp]
  exact ⟨u, h, by
    rw [show u = φ.hom ≫ w by rw [← Category.id_comp u, ← hl, Category.assoc, h, Category.comp_id]]
    exact hl⟩

include k in
/-- An endofunctor that commutes with scalars and fixes objects up to isomorphism is additive. -/
theorem additive_of_map_smul_of_obj_iso (K : D ⥤ D)
    (hK : ∀ {x y : D} (a : k) (f : x ⟶ y), K.map (a • f) = a • K.map f)
    (e : ∀ x, Nonempty (K.obj x ≅ x)) : K.Additive where
  map_add {x y f g} := by
    obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := D)
    subst ha
    have : HasBinaryBiproducts D := Abelian.hasBinaryBiproducts
    have h0 : ∀ x y : D, K.map (0 : x ⟶ y) = 0 := fun x y => by
      simpa using hK (0 : k) (0 : x ⟶ y)
    -- the comparison of the biproducts
    let v : (K.obj x ⊞ K.obj x) ⟶ K.obj (x ⊞ x) :=
      biprod.desc (K.map biprod.inl) (K.map biprod.inr)
    let u : K.obj (x ⊞ x) ⟶ (K.obj x ⊞ K.obj x) :=
      biprod.lift (K.map biprod.fst) (K.map biprod.snd)
    have hvu : v ≫ u = 𝟙 _ := by
      ext <;> simp [u, v, ← K.map_comp, h0]
    have : IsIso v := isIso_of_split_of_iso (k := k) v u hvu
      ((e _).some ≪≫ biprod.mapIso (e x).some.symm (e x).some.symm)
    have huv : u ≫ v = 𝟙 _ := by
      rw [← cancel_epi v, reassoc_of% hvu, Category.comp_id]
    have hd : ∀ {z : D} (f g : x ⟶ z),
        K.map (biprod.desc f g) = u ≫ biprod.desc (K.map f) (K.map g) := fun f g => by
      rw [← Category.id_comp (K.map (biprod.desc f g)), ← huv, Category.assoc]
      congr 1
      ext <;> simp [v, ← K.map_comp]
    have hl : K.map (biprod.lift (𝟙 x) (𝟙 x)) ≫ u = biprod.lift (𝟙 _) (𝟙 _) := by
      ext <;> simp [u, ← K.map_comp]
    rw [show f + g = biprod.lift (𝟙 x) (𝟙 x) ≫ biprod.desc f g by simp, K.map_comp, hd,
      reassoc_of% hl]
    simp

include k in
/-- **An endofunctor of a semisimple category that commutes with scalars and fixes objects up to
isomorphism is an equivalence.** -/
theorem isEquivalence_of_map_smul_of_obj_iso [IsSemisimple D] (K : D ⥤ D)
    (hK : ∀ {x y : D} (a : k) (f : x ⟶ y), K.map (a • f) = a • K.map f)
    (e : ∀ x, Nonempty (K.obj x ≅ x)) : K.IsEquivalence := by
  have := additive_of_map_smul_of_obj_iso (k := k) K hK e
  have : K.Linear k := ⟨fun f a => hK a f⟩
  exact FusionFieldTheory.Dualizable.isEquivalence_of_obj_iso (k := k) K (𝟭 D) e e

end HigherFusion
