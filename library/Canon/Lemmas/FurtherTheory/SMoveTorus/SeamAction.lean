/-
The twist along the seam of a glued torus acts by the twists of the simple objects.
-/
import Canon.Lemmas.FurtherTheory.SMoveTorus.Twist.Seam
import Canon.Lemmas.TensorCat.TwistScalar
import Canon.TensorCat.ExtendedModularFunctor

/-!
# The twist along a seam in a modular functor

The second and third circles of a standard sphere with three holes are glued.  The Dehn twist along
the seam comes from the full turn of the sphere at one of the two circles, so it multiplies the
summand of a simple object by its twist.

* `FurtherTheory.SMoveTorus.glueIso_map_seamTwist`.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat
open BordismB BordismB.ParametrizedSurface BordismPresentation.ModularFunctor
open scoped DirectSum

noncomputable section

namespace FurtherTheory.SMoveTorus

variable {C : Type u} [Category.{v} C]

section Labels

variable {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T) (X Y : C)
  (l : T.index → C)

/-- The first glued circle has the first label. -/
theorem labels_fst : G.labels X Y l a = X := by
  have h : ¬∃ k, G.keep k = a := fun ⟨k, h⟩ => by
    have h' := G.range_keep.subset ⟨k, h⟩
    simp at h'
  rw [Gluing.labels, Gluing.labelsAt, dif_neg h, if_pos rfl]
  rfl

/-- The second glued circle has the second label. -/
theorem labels_snd : G.labels X Y l b = Y := by
  have h : ¬∃ k, G.keep k = b := fun ⟨k, h⟩ => by
    have h' := G.range_keep.subset ⟨k, h⟩
    simp at h'
  rw [Gluing.labels, Gluing.labelsAt, dif_neg h, if_neg G.ne.symm]
  rfl

end Labels

variable [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hθ : IsRibbon θ}
  {hC : IsSemisimple C ∧ Finite (SimpleClass C)}

omit [BraidedCategory C] [RightRigidCategory C] in
/-- The twist at a simple letter is a number. -/
theorem twistAt_out [IsFusion ℂ C] (A : List C) (i : SimpleClass C) (B : List C) :
    twistAt θ A i.out B = twistScalar ℂ θ i.out • 𝟙 _ := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have h : θ.hom.app i.out = twistScalar ℂ θ i.out • 𝟙 i.out :=
    (twistScalar_smul_id ℂ θ (IsLocallyFinite.bijective_algebraMap_end ℂ i.out)).symm
  have hr : ∀ (t : i.out ⟶ i.out) (c : ℂ) (W : C), t = c • 𝟙 _ → t ▷ W = c • 𝟙 (i.out ⊗ W) := by
    rintro _ c W rfl
    rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight]
  have hl : ∀ (U W : C) (t : W ⟶ W) (c : ℂ), t = c • 𝟙 _ → U ◁ t = c • 𝟙 (U ⊗ W) := by
    rintro U W _ c rfl
    rw [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id]
  induction A with
  | nil => exact hr _ _ _ h
  | cons U A ih => exact hl U _ _ _ ih

/-- The full turn at a hole with a simple label acts by the twist of the label. -/
theorem map_turnAt_out [IsFusion ℂ C] (τ : ExtendedModularFunctor C θ hθ hC)
    {S : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n) (A : List C) (i : SimpleClass C)
    (B : List C) {c : Quot (Isotopic (σ := _root_.Equiv.refl S.index))}
    {h : S.surface.carrier ≃ₜ S.surface.carrier}
    (hr : (⟨_root_.Equiv.refl _, c, 0⟩ : Morphism S S).IsRepresentedBy h)
    (ht : P.IsTurnAt A.length h) (l : S.index → C)
    (hl : (List.ofFn fun k => l (P.order k)) = A ++ i.out :: B) (x : (τ.space S).obj l) :
    τ.map ⟨_root_.Equiv.refl _, c, 0⟩ l x = twistScalar ℂ θ i.out • x := by
  refine (τ.sphereIso P l).injective ((τ.ribbonData.twist P A i.out B _ h hr rfl ht l hl hl.symm
    x).trans ?_)
  rw [twistAt_out, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Category.id_comp,
    eqToHom_trans, map_smul]
  exact congrArg (twistScalar ℂ θ i.out • ·) (Category.comp_id (τ.sphereIso P l x))

/-- **The twist along the seam** multiplies the summand of a simple object by its twist. -/
theorem glueIso_map_seamTwist [IsFusion ℂ C] (τ : ExtendedModularFunctor C θ hθ hC)
    {S T : ParametrizedSurface} (P : StandardSphere S 3)
    (G : Gluing S (P.order 1) (P.order 2) T) {ta : T.surface.carrier ≃ₜ T.surface.carrier}
    (hta : T.IsTwistAlong (seamCurve P G) ta) (A : Morphism T T) (hA : A.IsRepresentedBy ta)
    (hw : A.weight = 0) (l : T.index → C) (hl : l = fun j => l (A.perm j))
    (x : (τ.space T).obj l) (i : SimpleClass C) :
    τ.glueIso G l (τ.map A l ((τ.space T).map (eqToHom hl) x)) i =
      twistScalar ℂ θ i.out • τ.glueIso G l x i := by
  obtain ⟨f, g, hf, hg, hfr, hgr, hturn, hfw, hgw, hfp, hgp, hbody, hgta⟩ :=
    exists_turn_seam P G hta
  obtain rfl : A = g := morphism_eq_of_isTwistAlong hta hta hA hgta (hw.trans hgw.symm)
  obtain ⟨p, c, w⟩ := f
  obtain ⟨q, d, v⟩ := A
  obtain rfl : p = _root_.Equiv.refl _ := hfp
  obtain rfl : q = _root_.Equiv.refl _ := hgp
  obtain rfl : w = 0 := hfw
  obtain rfl : v = 0 := hw
  have hT : ∀ h : l = l, (τ.space T).map (eqToHom h) x = x := fun h => by
    rw [eqToHom_refl, CategoryTheory.Functor.map_id]
    rfl
  have hS : ∀ (m : S.index → C) (h : m = m) (y : (τ.space S).obj m),
      (τ.space S).map (eqToHom h) y = y := fun m h y => by
    rw [eqToHom_refl, CategoryTheory.Functor.map_id]
    rfl
  let m : S.index → C := G.labels i.out (i.out)ᘁ l
  have hL : (List.ofFn fun k => m (P.order k)) = [m (P.order 0)] ++ i.out :: [(i.out)ᘁ] := by
    simp [m, List.ofFn_succ, labels_fst, labels_snd]
  exact (congrArg (fun y => τ.glueIso G l (τ.map ⟨_root_.Equiv.refl _, d, 0⟩ l y) i) (hT hl)).trans
    ((τ.glueIso_map G G ⟨_root_.Equiv.refl _, c, 0⟩ ⟨_root_.Equiv.refl _, d, 0⟩ hf hg hfr hgr hbody
      rfl rfl (fun _ => rfl) rfl l i rfl x).trans
    ((congrArg (fun y : (τ.space S).obj m => τ.map ⟨_root_.Equiv.refl _, c, 0⟩ m y)
      (hS m rfl (τ.glueIso G l x i))).trans
    (map_turnAt_out τ P [m (P.order 0)] i [(i.out)ᘁ] hfr hturn m hL (τ.glueIso G l x i))))

end FurtherTheory.SMoveTorus

end
