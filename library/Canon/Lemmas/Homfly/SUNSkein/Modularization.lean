/-
Blanchet's category `H^{N,K}` is a modularisation.
-/
import Canon.Lemmas.Homfly.SUNSkein.CompletionModular
import Canon.Lemmas.SkeinStructure.NegligibleSkein.ColumnUnit
import Canon.Lemmas.TensorCat.Equivalence.Ribbon
import Canon.Lemmas.Tangle.Ribbon.SignedCountHom

/-!
# `H^{N,K}` is the modularisation of the skein category without coupons

In the skein category without coupons, completed by idempotents and divided by its negligible
morphisms, the column with `N` cells is an object of its own, invertible and transparent.  In
Blanchet's category `H^{N,K}` coupons make it the unit object.  This is the modularisation of
Bruguières and Müger: `H^{N,K}` is modular, and a braided functor that preserves the twists leads to
it from the first category, such that every object is a finite direct sum of its values.

## Main results

* `SkeinStructure.NegligibleSkein.map_eq_zero_of_forall_ribbonTrace`: the evaluation in the Verlinde
  category kills the negligible morphisms, though it is not full.
* `Homfly.SUNSkeinCategory.exists_modularization`: the functor.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace CategoryTheory

/-- Two objects through which the same idempotent splits are isomorphic. -/
theorem nonempty_iso_of_split {D : Type*} [Category D] {A B Z : D} {i : A ⟶ Z} {r : Z ⟶ A}
    {i' : B ⟶ Z} {r' : Z ⟶ B} (h : i ≫ r = 𝟙 A) (h' : i' ≫ r' = 𝟙 B) (e : r ≫ i = r' ≫ i') :
    Nonempty (A ≅ B) :=
  ⟨{ hom := i ≫ r'
     inv := i' ≫ r
     hom_inv_id := by
       rw [Category.assoc, ← Category.assoc r', ← e, Category.assoc, reassoc_of% h, h]
     inv_hom_id := by
       rw [Category.assoc, ← Category.assoc r, e, Category.assoc, reassoc_of% h', h'] }⟩

end CategoryTheory

namespace SkeinStructure.NegligibleSkein

open Homfly VerlindeSL QuantumGroup TangleB BraidRep KazhdanWenzl

variable {N : ℕ} {x s : ℂˣ}

/-- A braided linear functor of the skein category without coupons to the Verlinde category that
sends the upward point to the vector object kills the morphisms whose composites have trace zero in
the Verlinde category. -/
theorem map_eq_zero_of_forall_ribbonTrace (hc : (x : ℂ) ^ N * (s : ℂ) = 1) (hN : 2 ≤ N)
    (hNl : N < orderOf (s ^ 2)) [hR : RightRigidCategory (Ver s N).1] :
    let _ := Ver.braided hc
    ∀ (G : baseSkein ℂ N x s ⥤ (Ver s N).1) [G.Braided] [G.Additive] [G.Linear ℂ]
      (_ : G.obj (word ℂ N x s [false]) ≅ Ver.vectorObj s N) {X Y : baseSkein ℂ N x s} (f : X ⟶ Y),
      (∀ g : Y ⟶ X, TensorCat.ribbonTrace (Ver.twist hc) (G.map (f ≫ g)) = 0) → G.map f = 0 := by
  intro _ G _ _ _ e X Y f hf
  let A := word ℂ N x s [false]
  let T := SkeinCategory.tangleFunctor x (s ^ N)⁻¹ ((s : ℂ) - (↑s⁻¹ : ℂ)) (qInt s N)
  have hF : TensorCat.IsFusion ℂ (Ver s N).1 := Ver.isFusion s N hN (by omega)
  obtain ⟨⟨u⟩⟩ := X
  obtain ⟨⟨v⟩⟩ := Y
  by_cases hd : FT.degree u = FT.degree v
  · have hEq : ∀ a, Function.Surjective
        (G.map : (tensorPow A a ⟶ tensorPow A a) → _) := by
      intro a f
      obtain ⟨b, hb⟩ := Ver.braidSumEnd_surjective hc hN hNl a
        ((powImageIso G e a).inv ≫ f ≫ (powImageIso G e a).hom)
      refine ⟨Homfly.braidSumEnd ℂ A a b, (cancel_mono (powImageIso G e a).hom).1 ?_⟩
      rw [Homfly.map_braidSumEnd G e a b, hb, Iso.hom_inv_id_assoc]
    let _ : ExactPairing A (word ℂ N x s [true]) :=
      let _ : ExactPairing (FT.of [false]) (FT.of [true]) := FT.strandPairing false
      Functor.Monoidal.mapExactPairing T (FT.of [false]) (FT.of [true])
    have hs := Functor.Monoidal.surjective_map_of_signedCount G A
      (word ℂ N x s [true]) (fun w => word ℂ N x s w) ⟨Iso.refl _⟩
      (fun c w => by cases c <;> exact ⟨Iso.refl _⟩) (fun d => d = 0) (fun a b hab => by
        obtain rfl : a = b := by omega
        exact hEq a) v u (sub_eq_zero.2 hd)
    by_contra h0
    obtain ⟨g, hg⟩ := TensorCat.exists_ribbonTrace_comp_ne_zero ℂ (Ver.twist hc) h0
    obtain ⟨g, rfl⟩ := hs g
    exact hg ((congrArg _ (G.map_comp f g).symm).trans (hf g))
  · have : IsEmpty (u ⟶ v) := ⟨fun t => hd (FT.degree_eq t)⟩
    have h0 : ∀ f : T.obj u ⟶ T.obj v, f = 0 := fun f => by
      have h := SkeinCategory.mem_span_map x (s ^ N)⁻¹ ((s : ℂ) - (↑s⁻¹ : ℂ)) (qInt s N) f
      rw [Set.range_eq_empty, Submodule.span_empty] at h
      exact (Submodule.mem_bot ℂ).1 h
    exact (congrArg G.map (h0 f)).trans (G.map_zero _ _)

end SkeinStructure.NegligibleSkein

namespace Homfly.SUNSkeinCategory

open SkeinStructure SkeinStructure.NegligibleSkein VerlindeSL BraidRep KazhdanWenzl

variable {N K : ℕ} {x s : ℂˣ}

open TensorCat in
/-- **`H^{N,K}` is the modularisation of the skein category without coupons.**  Let `C` be the
idempotent completion of the framed skein category with `v = s⁻ᴺ`, divided by its negligible
morphisms, in which the column `1^N` is an object of its own, and `H` the category `H^{N,K}` with
finite direct sums.  Then `H` is modular, and there is a faithful braided linear functor from `C` to
`H` that preserves the twists, sends the column to the unit object and is dominant: every object of
`H` is a finite direct sum of its values. -/
theorem exists_modularization (hN : 2 ≤ N) (hK : 1 ≤ K)
    (hx : IsPrimitiveRoot (x : ℂ) (2 * N * (N + K))) (hc : (x : ℂ) ^ N * (s : ℂ) = 1) :
    let C := purifiedSkein ℂ N x s
    let H := additiveCompletion (SUNSkeinCategory ℂ N x s)
    let θ : 𝟭 H ≅ 𝟭 H := additiveTwist (SUNSkeinCategory.twist x s)
    IsModular ℂ θ ∧ ∃ (F : C ⥤ H) (_ : F.Braided), F.Additive ∧ F.Linear ℂ ∧ F.Faithful ∧
      PreservesTwist F (SkeinStructure.purifiedTwist ℂ N x s) θ ∧
      Nonempty (F.obj (antisymmetriserImage ℂ N x s N) ≅ 𝟙_ H) ∧
      ∀ Y : H, ∃ (n : ℕ) (X : Fin n → C) (b : Limits.Bicone fun i => F.obj (X i)),
        Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Y) := by
  intro C H θ
  refine ⟨(SUNSkeinCategory.isModular_additiveCompletion hN hK hx hc).1, ?_⟩
  let _ := Ver.braided hc
  have hnl : N < N + K := by omega
  have hq : (s : ℂ) = ((x : ℂ) ^ N)⁻¹ := eq_inv_of_mul_eq_one_right hc
  have hl : orderOf (s ^ 2) = N + K :=
    orderOf_sq_of_isPrimitiveRoot (by omega) (by omega) hx hq
  have hF : TensorCat.IsFusion ℂ (Ver s N).1 := Ver.isFusion s N hN (by omega)
  obtain ⟨hRig⟩ := hF.rigid
  let hR : RightRigidCategory (Ver s N).1 := hRig.toRightRigidCategory
  have := hF.monoidalPreadditiveB
  have := Ver.isIdempotentComplete s N
  have hne : 𝟙 (𝟙_ (Ver s N).1) ≠ 0 := fun h => hF.unit_end.1.ne (one_ne_zero (α := ℂ))
    (by rw [map_one, map_zero]; exact h)
  obtain ⟨P, hP, hidem, E, hEb, hEa, hEl, hEe, hEt, hV, -, -⟩ :=
    SUNSkeinCategory.exists_verlindeEquivalence hN hK hx hc
  obtain ⟨G, hGb, hGa, hGl, hGt, ⟨e⟩⟩ := Ver.exists_skeinFunctor hc hN (by omega) hR
  obtain ⟨L, hLb, hLa, hLl, -, hLf, hLt, hLr⟩ :=
    exists_lift_negligibleCompletion_of_forall G hGt (fun a ha => by
      obtain ⟨c, rfl⟩ := exists_smul_id_unit a
      rw [G.map_smul, G.map_id, smul_eq_zero] at ha
      rcases ha with rfl | h0
      · exact zero_smul _ _
      · refine absurd ?_ hne
        rw [← Functor.Monoidal.ε_η G, ← Category.comp_id (Functor.LaxMonoidal.ε G), h0,
          Limits.comp_zero, Limits.zero_comp])
      (fun f => map_eq_zero_of_forall_ribbonTrace hc hN (by omega) G e f)
      (negligibleSkeinIdeal ℂ N x s) (fun f => Iff.rfl)
  let L' : C ⥤ (Ver s N).1 := L
  let _ : L'.Braided := hLb
  have : L'.Additive := hLa
  have : L'.Linear ℂ := hLl
  have : L'.Faithful := hLf
  let q := E.asEquivalence
  let _ : q.functor.Braided := hEb
  have : q.functor.Additive := hEa
  have : q.functor.Linear ℂ := hEl
  let _ : q.inverse.Braided := inverseBraided q
  have hqt : PreservesTwist q.inverse (Ver.twist hc) θ := PreservesTwist.inverse q hEt
  -- the image of an idempotent, read in the two ways
  have key : ∀ {X : baseSkein ℂ N x s} {p : X ⟶ X} (hp : p ≫ p = p) {W : (Ver s N).1}
      (i : W ⟶ G.obj X) (r : G.obj X ⟶ W), i ≫ r = 𝟙 _ → r ≫ i = G.map p →
      Nonempty (q.inverse.obj (L'.obj (idempotentImage ℂ N x s X p)) ≅ q.inverse.obj W) := by
    intro X p hp W i r hir hri
    obtain ⟨i', r', hir', hri'⟩ := hLr X p hp
    rw [idempotentImage, dif_pos hp]
    exact (nonempty_iso_of_split hir' hir (hri'.trans hri.symm)).map q.inverse.mapIso
  refine ⟨L' ⋙ q.inverse, inferInstance, inferInstance, inferInstance, inferInstance,
    PreservesTwist.comp (F := L') (G := q.inverse) hLt hqt, ?_, fun Y => ?_⟩
  · obtain ⟨i, r, hir, hri⟩ := Ver.exists_split_antisymmetriser hc hN (by omega)
    obtain ⟨a⟩ := key (antisymmetriser_comp_self (by omega)) (i ≫ (powImageIso G e N).inv)
      ((powImageIso G e N).hom ≫ r)
      (by rw [Category.assoc, Iso.inv_hom_id_assoc, hir])
      (by rw [Category.assoc, ← Category.assoc r, hri, ← Category.assoc,
        ← map_antisymmetriser G e x s N, Category.assoc, Iso.hom_inv_id, Category.comp_id])
    exact ⟨a ≪≫ (Functor.Monoidal.εIso q.inverse).symm⟩
  · obtain ⟨-, -, hdec, -⟩ := Ver.reducedObj_spec hN hl hnl hc hR hP hidem
    obtain ⟨m, S, b, ⟨hb⟩, ⟨f⟩⟩ := hdec (E.obj Y)
    have hX : ∀ μ : Reduced N (N + K), ∃ X : C,
        Nonempty ((L' ⋙ q.inverse).obj X ≅ q.inverse.obj (Ver.reducedObj P μ)) := by
      intro μ
      obtain ⟨i, r, hir, hri⟩ := Ver.exists_retract_youngMorphism hc hN hl hnl P hidem μ
      refine ⟨youngImage ℂ N x s μ.1, key
        (youngMorphism_comp_self x s _ _ (SkeinCategory.map_crossing _ _ _ _) rfl μ.1
          (hookProduct_ne_zero s μ.1 fun c hc h => ?_))
        (i ≫ (powImageIso G e _).inv) ((powImageIso G e _).hom ≫ r) ?_ ?_⟩
      · obtain ⟨h0, h1⟩ := μ.1.hookLength_lt_of_reduced μ.2.1 μ.2.2 hc
        have := orderOf_le_of_pow_eq_one h0 (x := s ^ 2) (Units.ext (by push_cast; exact h))
        omega
      · rw [Category.assoc, Iso.inv_hom_id_assoc, hir]
      · rw [Category.assoc, ← Category.assoc r, hri, ← Category.assoc,
          ← map_youngMorphism G e x s μ.1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    choose X a using fun i => hX (S i)
    exact ⟨m, X, Limits.biproduct.bicone _, ⟨Limits.biproduct.isBilimit _⟩,
      ⟨Limits.biproduct.mapIso (fun i => (a i).some) ≪≫
        (Limits.biproduct.uniqueUpToIso _ (Limits.isBilimitOfPreserves q.inverse hb)).symm ≪≫
          q.inverse.mapIso f.symm ≪≫ (q.unitIso.app Y).symm⟩⟩

end Homfly.SUNSkeinCategory

end
