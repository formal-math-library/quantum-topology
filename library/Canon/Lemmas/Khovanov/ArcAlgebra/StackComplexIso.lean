/-
The complex of two stacked codes is the tensor product of their complexes.
-/
import Canon.Khovanov.ArcAlgebra.Composition
import Canon.Lemmas.GradedModule.GradedBimoduleIso
import Canon.Lemmas.Khovanov.ArcAlgebra.ComposeSaddle
import Canon.Lemmas.Khovanov.ArcAlgebra.StackCrossings
import Canon.Lemmas.Khovanov.ArcAlgebra.StackModuleHom
import Canon.Lemmas.Khovanov.ArcAlgebra.VertexSplitting

/-!
# The complex of stacked codes

On the summand of a pair of sets of crossings Khovanov's contraction with its sign is a map from
the tensor product to the summand of the stack.  These maps carry the differential of the tensor
product with Koszul signs to that of the stack.  So when they are bijective they make an
isomorphism of complexes, and it is the contraction.

## Main results

* `KhovanovArc.pairMap`, `KhovanovArc.pairMap_cubeEdge_left`,
  `KhovanovArc.pairMap_cubeEdge_right`: the contraction on summands commutes with the edges.
* `KhovanovArc.exists_isContraction_iso`: the isomorphism of complexes.
-/

open CategoryTheory TangleB RightGradedModuleCat SplitTensorTotal

noncomputable section

namespace KhovanovArc

variable {k m n : ℕ} {D₂ : PD (2 * m) (2 * k)} {D₁ : PD (2 * n) (2 * m)} {o₂ : D₂.Orientation}
  {o₁ : D₁.Orientation}
  (h : ∀ j, o₂.out (Sum.inr (Sum.inl j)) = !o₁.out (Sum.inr (Sum.inr j)))

/-- The tensor product over the middle arc algebra. -/
abbrev middleTensor (k m n : ℕ) :
    GradedBimodule (ArcAlgebra.grading k) (ArcAlgebra.grading m) ℤ ⥤
      GradedBimodule (ArcAlgebra.grading m) (ArcAlgebra.grading n) ℤ ⥤
        GradedBimodule (ArcAlgebra.grading k) (ArcAlgebra.grading n) ℤ :=
  GradedBimodule.tensorOver (ArcAlgebra.grading k) (ArcAlgebra.grading m) (ArcAlgebra.grading n) ℤ

/-- The shifts of two summands add up to that of the summand of the stack. -/
theorem shift_stackSet (L₂ : Finset D₂.Crossing) (L₁ : Finset D₁.Crossing) :
    2 * ((D₂.stack D₁).xCount (o₂.stack o₁ h) : ℤ) - (D₂.stack D₁).yCount (o₂.stack o₁ h) -
        ((stackSet L₂ L₁).card : ℤ) =
      (2 * (D₂.xCount o₂ : ℤ) - D₂.yCount o₂ - (L₂.card : ℤ)) +
        (2 * (D₁.xCount o₁ : ℤ) - D₁.yCount o₁ - (L₁.card : ℤ)) := by
  rw [xCount_stack h, yCount_stack h, card_stackSet]
  push_cast
  ring

/-- The degrees of two summands add up to that of the summand of the stack. -/
theorem vertexDeg_stackSet (L₂ : Finset D₂.Crossing) (L₁ : Finset D₁.Crossing) :
    vertexDeg (D₂.stack D₁) (o₂.stack o₁ h) (stackSet L₂ L₁) =
      vertexDeg D₂ o₂ L₂ + vertexDeg D₁ o₁ L₁ := by
  simp only [vertexDeg, xCount_stack h, card_stackSet]
  push_cast
  ring

/-- Khovanov's contraction from the tensor product of two summands to the summand of the
stack. -/
def pairMap (L₂ : Finset D₂.Crossing) (L₁ : Finset D₁.Crossing) :
    ((middleTensor k m n).obj (vertexObj D₂ o₂ L₂)).obj (vertexObj D₁ o₁ L₁) ⟶
      vertexObj (D₂.stack D₁) (o₂.stack o₁ h) (stackSet L₂ L₁) :=
  composeTensorHom (resolutionAt_stackSet L₂ L₁) _ _ _ (shift_stackSet h L₂ L₁)

/-- The contraction commutes with an edge of the upper cube. -/
theorem pairMap_cubeEdge_left {L₂ : Finset D₂.Crossing} {L₁ : Finset D₁.Crossing}
    {l : D₂.Crossing} (hl : l ∉ L₂)
    (hc : Fin.castAdd D₁.numCrossings l ∉ stackSet L₂ L₁) :
    pairMap h L₂ L₁ ≫ vertexEdge (D₂.stack D₁) (o₂.stack o₁ h) (Fin.castAdd D₁.numCrossings l) hc
        (insert_castAdd_stackSet L₂ L₁ l).symm =
      ((middleTensor k m n).map (vertexEdge D₂ o₂ l hl rfl)).app _ ≫ pairMap h (insert l L₂) L₁ :=
  GradedBimodule.tensorOverObj_hom_ext fun v w =>
    saddleMap_composeMap_left (resolutionAt_stackSet L₂ L₁)
      (resolutionAt_stackSet (insert l L₂) L₁) (resolutionAt_eq_false D₂ hl)
      (resolutionAt_insert D₂ L₂ l) v w

/-- The contraction commutes with an edge of the lower cube. -/
theorem pairMap_cubeEdge_right {L₂ : Finset D₂.Crossing} {L₁ : Finset D₁.Crossing}
    {r : D₁.Crossing} (hr : r ∉ L₁)
    (hc : Fin.natAdd D₂.numCrossings r ∉ stackSet L₂ L₁) :
    pairMap h L₂ L₁ ≫ vertexEdge (D₂.stack D₁) (o₂.stack o₁ h) (Fin.natAdd D₂.numCrossings r) hc
        (insert_natAdd_stackSet L₂ L₁ r).symm =
      ((middleTensor k m n).obj _).map (vertexEdge D₁ o₁ r hr rfl) ≫ pairMap h L₂ (insert r L₁) :=
  GradedBimodule.tensorOverObj_hom_ext fun v w =>
    saddleMap_composeMap_right (resolutionAt_stackSet L₂ L₁)
      (resolutionAt_stackSet L₂ (insert r L₁)) (resolutionAt_eq_false D₁ hr)
      (resolutionAt_insert D₁ L₁ r) v w

/-- The sign of the contraction on a pair of summands. -/
abbrev pairSign (o₁ : D₁.Orientation) (L₂ : Finset D₂.Crossing) : ℤ :=
  (-1) ^ (D₁.xCount o₁ * L₂.card)

/-- The sign of the contraction squares to one. -/
theorem pairSign_mul_self (L₂ : Finset D₂.Crossing) : pairSign o₁ L₂ * pairSign o₁ L₂ = 1 := by
  rw [← mul_pow, show (-1 : ℤ) * -1 = 1 by norm_num, one_pow]

section Iso

variable (hbij : ∀ L₂ L₁, Function.Bijective (pairMap h L₂ L₁).1)

/-- The contraction as an isomorphism of summands. -/
def pairMapIso (L₂ : Finset D₂.Crossing) (L₁ : Finset D₁.Crossing) :
    ((middleTensor k m n).obj (vertexObj D₂ o₂ L₂)).obj (vertexObj D₁ o₁ L₁) ≅
      vertexObj (D₂.stack D₁) (o₂.stack o₁ h) (stackSetEquiv (L₂, L₁)) :=
  GradedBimodule.isoOfBijective (pairMap h L₂ L₁) (hbij L₂ L₁)

/-- The contraction with its sign as an isomorphism of summands. -/
def pairIso (L₂ : Finset D₂.Crossing) (L₁ : Finset D₁.Crossing) :
    ((middleTensor k m n).obj (vertexObj D₂ o₂ L₂)).obj (vertexObj D₁ o₁ L₁) ≅
      vertexObj (D₂.stack D₁) (o₂.stack o₁ h) (stackSetEquiv (L₂, L₁)) where
  hom := pairSign o₁ L₂ • (pairMapIso h hbij L₂ L₁).hom
  inv := pairSign o₁ L₂ • (pairMapIso h hbij L₂ L₁).inv
  hom_inv_id := by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, pairSign_mul_self, one_smul,
      Iso.hom_inv_id]
  inv_hom_id := by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, pairSign_mul_self, one_smul,
      Iso.inv_hom_id]

/-- The summands of the stack by pairs of sets of crossings. -/
abbrev stackSplitting :
    Splitting (tangleComplex (D₂.stack D₁) (o₂.stack o₁ h)).X
      (Finset D₂.Crossing × Finset D₁.Crossing)
      (fun x => vertexDeg D₂ o₂ x.1 + vertexDeg D₁ o₁ x.2)
      fun x => vertexObj (D₂.stack D₁) (o₂.stack o₁ h) (stackSetEquiv x) :=
  (vertexSplitting (D₂.stack D₁) (o₂.stack o₁ h)).reindex stackSetEquiv fun x =>
    vertexDeg_stackSet h x.1 x.2

/-- The entries of the differential of the stack between pairs of sets are those of the tensor
product with Koszul signs. -/
theorem pairIso_d (a : Finset D₂.Crossing) (b : Finset D₁.Crossing) (a' : Finset D₂.Crossing)
    (b' : Finset D₁.Crossing)
    (hdeg : vertexDeg D₂ o₂ a' + vertexDeg D₁ o₁ b' = vertexDeg D₂ o₂ a + vertexDeg D₁ o₁ b + 1) :
    (pairIso h hbij a b).hom ≫
        (stackSplitting h).inj (a, b) (vertexDeg D₂ o₂ a + vertexDeg D₁ o₁ b) ≫
          (tangleComplex (D₂.stack D₁) (o₂.stack o₁ h)).d (vertexDeg D₂ o₂ a + vertexDeg D₁ o₁ b)
              (vertexDeg D₂ o₂ a + vertexDeg D₁ o₁ b + 1) ≫
            (stackSplitting h).proj (a', b') (vertexDeg D₂ o₂ a + vertexDeg D₁ o₁ b + 1) =
      (if hb : b = b' then
        ((middleTensor k m n).map ((vertexSplitting D₂ o₂).inj a (vertexDeg D₂ o₂ a) ≫
            (tangleComplex D₂ o₂).d (vertexDeg D₂ o₂ a) (vertexDeg D₂ o₂ a + 1) ≫
              (vertexSplitting D₂ o₂).proj a' (vertexDeg D₂ o₂ a + 1))).app (vertexObj D₁ o₁ b) ≫
          eqToHom (congrArg (fun b => ((middleTensor k m n).obj (vertexObj D₂ o₂ a')).obj
            (vertexObj D₁ o₁ b)) hb) ≫ (pairIso h hbij a' b').hom else 0) +
      (vertexDeg D₂ o₂ a).negOnePow • (if ha : a = a' then
        ((middleTensor k m n).obj (vertexObj D₂ o₂ a)).map
            ((vertexSplitting D₁ o₁).inj b (vertexDeg D₁ o₁ b) ≫
              (tangleComplex D₁ o₁).d (vertexDeg D₁ o₁ b) (vertexDeg D₁ o₁ b + 1) ≫
                (vertexSplitting D₁ o₁).proj b' (vertexDeg D₁ o₁ b + 1)) ≫
          eqToHom (congrArg (fun a => ((middleTensor k m n).obj (vertexObj D₂ o₂ a)).obj
            (vertexObj D₁ o₁ b')) ha) ≫ (pairIso h hbij a' b').hom else 0) := by
  have hne : ¬(a = a' ∧ b = b') := fun hh => by
    rw [hh.1, hh.2] at hdeg
    omega
  have hzero : (∀ l, l ∉ a → b = b' → insert l a ≠ a') →
      (∀ r, r ∉ b → a = a' → insert r b ≠ b') →
      (stackSplitting h).inj (a, b) (vertexDeg D₂ o₂ a + vertexDeg D₁ o₁ b) ≫
        (tangleComplex (D₂.stack D₁) (o₂.stack o₁ h)).d (vertexDeg D₂ o₂ a + vertexDeg D₁ o₁ b)
            (vertexDeg D₂ o₂ a + vertexDeg D₁ o₁ b + 1) ≫
          (stackSplitting h).proj (a', b') (vertexDeg D₂ o₂ a + vertexDeg D₁ o₁ b + 1) = 0 := by
    intro hl hr
    refine inj_d_proj_eq_zero (D₂.stack D₁) (o₂.stack o₁ h) (fun c hc heq => ?_) _
    induction c using Fin.addCases with
    | left l =>
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj (stackSetEquiv.injective
        ((insert_castAdd_stackSet a b l).symm.trans heq :
          stackSetEquiv (insert l a, b) = stackSetEquiv (a', b')))
      exact hl l (fun hh => hc ((castAdd_mem_stackSet a b).2 hh)) h₂ h₁
    | right r =>
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj (stackSetEquiv.injective
        ((insert_natAdd_stackSet a b r).symm.trans heq :
          stackSetEquiv (a, insert r b) = stackSetEquiv (a', b')))
      exact hr r (fun hh => hc ((natAdd_mem_stackSet a b).2 hh)) h₁ h₂
  by_cases hb : b = b'
  · subst hb
    have ha : a ≠ a' := fun e => hne ⟨e, rfl⟩
    rw [dif_pos rfl, dif_neg ha, smul_zero, add_zero, eqToHom_refl, Category.id_comp]
    by_cases hl : ∃ l, l ∉ a ∧ insert l a = a'
    · obtain ⟨l, hl, rfl⟩ := hl
      have hc : Fin.castAdd D₁.numCrossings l ∉ stackSet a b :=
        fun hh => hl ((castAdd_mem_stackSet a b).1 hh)
      refine (congrArg ((pairIso h hbij a b).hom ≫ ·) (inj_d_proj_insert _ _ hc
        (insert_castAdd_stackSet a b l).symm (vertexDeg_stackSet h a b))).trans ?_
      rw [inj_d_proj_insert D₂ o₂ hl rfl rfl, Functor.map_zsmul, Functor.map_zsmul, NatTrans.app_zsmul,
        NatTrans.app_zsmul]
      simp only [pairIso, pairMapIso, GradedBimodule.isoOfBijective_hom]
      simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul]
      refine congr (congrArg HSMul.hSMul ?_) (pairMap_cubeEdge_left h hl hc)
      rw [cubeSign_stackSet_castAdd, xCount_stack h, Nat.cast_add, Int.negOnePow_add,
        Units.val_mul, pairSign, pairSign, Finset.card_insert_of_notMem hl, Nat.mul_add, pow_add,
        mul_one, Int.coe_negOnePow_natCast, Int.coe_negOnePow_natCast]
      ring
    · rw [inj_d_proj_eq_zero D₂ o₂ (fun l hl' e => hl ⟨l, hl', e⟩), Functor.map_zero,
        NatTrans.app_zero, Limits.zero_comp,
        hzero (fun l hl' _ e => hl ⟨l, hl', e⟩) fun r _ e _ => ha e, Limits.comp_zero]
  · rw [dif_neg hb, zero_add]
    by_cases ha : a = a'
    · subst ha
      rw [dif_pos rfl, eqToHom_refl, Category.id_comp]
      by_cases hr : ∃ r, r ∉ b ∧ insert r b = b'
      · obtain ⟨r, hr, rfl⟩ := hr
        have hc : Fin.natAdd D₂.numCrossings r ∉ stackSet a b :=
          fun hh => hr ((natAdd_mem_stackSet a b).1 hh)
        refine (congrArg ((pairIso h hbij a b).hom ≫ ·) (inj_d_proj_insert _ _ hc
          (insert_natAdd_stackSet a b r).symm (vertexDeg_stackSet h a b))).trans ?_
        rw [inj_d_proj_insert D₁ o₁ hr rfl rfl, Functor.map_zsmul, Functor.map_zsmul, Units.smul_def]
        simp only [pairIso, pairMapIso, GradedBimodule.isoOfBijective_hom]
        simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul]
        refine congr (congrArg HSMul.hSMul ?_) (pairMap_cubeEdge_right h hr hc)
        rw [cubeSign_stackSet_natAdd, xCount_stack h, Nat.cast_add, Int.negOnePow_add,
          Units.val_mul, vertexDeg, Int.negOnePow_sub, Units.val_mul, Int.coe_negOnePow_natCast,
          Int.coe_negOnePow_natCast, Int.coe_negOnePow_natCast]
        ring
      · rw [inj_d_proj_eq_zero D₁ o₁ (fun r hr' e => hr ⟨r, hr', e⟩), Functor.map_zero,
          Limits.zero_comp, smul_zero,
          hzero (fun l _ e _ => hb e) fun r hr' _ e => hr ⟨r, hr', e⟩, Limits.comp_zero]
    · rw [dif_neg ha, smul_zero, hzero (fun l _ e _ => hb e) fun r _ e _ => ha e,
        Limits.comp_zero]

end Iso

/-- **The complex of a stack is the tensor product.**  When the contraction is bijective on all
pairs of summands, the tensor product of the two complexes is isomorphic to the complex of the
stacked code by the contraction. -/
theorem exists_isContraction_iso (hbij : ∀ L₂ L₁, Function.Bijective (pairMap h L₂ L₁).1) :
    ∃ e : GradedBimodule.tensorComplex (tangleComplex D₂ o₂) (tangleComplex D₁ o₁) ≅
        tangleComplex (D₂.stack D₁) (o₂.stack o₁ h), IsContraction h e.hom := by
  refine ⟨SplitTensorTotal.iso (middleTensor k m n) (vertexSplitting D₂ o₂) (vertexSplitting D₁ o₁)
    (stackSplitting h) (pairIso h hbij) (pairIso_d h hbij), ?_⟩
  intro L₂ L₁ L hL i₂ i₁ i hi h₂ h₁ h' v₂ v₁
  obtain rfl := eq_stackSet_of_resolutionAt L₂ L₁ hL
  rw [vertexInclusion_eq_inj, vertexInclusion_eq_inj, vertexInclusion_eq_inj]
  have key : HomologicalComplex.ιMapBifunctor (tangleComplex D₂ o₂) (tangleComplex D₁ o₁)
      (middleTensor k m n) (ComplexShape.up ℤ) i₂ i₁ i hi ≫
        (SplitTensorTotal.iso (middleTensor k m n) (vertexSplitting D₂ o₂) (vertexSplitting D₁ o₁)
          (stackSplitting h) (pairIso h hbij) (pairIso_d h hbij)).hom.f i =
      component (middleTensor k m n) (vertexSplitting D₂ o₂) (vertexSplitting D₁ o₁)
        (stackSplitting h) (pairIso h hbij) i₂ i₁ i :=
    HomologicalComplex.ι_mapBifunctorDesc (j := i) (fun p q _ => component (middleTensor k m n)
      (vertexSplitting D₂ o₂) (vertexSplitting D₁ o₁) (stackSplitting h) (pairIso h hbij) p q i)
      i₂ i₁ hi
  refine (congrArg (fun f : ((middleTensor k m n).obj ((tangleComplex D₂ o₂).X i₂)).obj
      ((tangleComplex D₁ o₁).X i₁) ⟶ (tangleComplex (D₂.stack D₁) (o₂.stack o₁ h)).X i =>
    f.1 (GradedBimodule.tmulHom (((vertexSplitting D₂ o₂).inj L₂ i₂).1 v₂)
      (((vertexSplitting D₁ o₁).inj L₁ i₁).1 v₁))) key).trans ?_
  refine (congrArg (fun f => f.1 (GradedBimodule.tmulHom (M := (vertexObj D₂ o₂ L₂).carrier)
      (P := (vertexObj D₁ o₁ L₁).carrier) v₂ v₁))
    (inj_component (middleTensor k m n) (vertexSplitting D₂ o₂) (vertexSplitting D₁ o₁)
      (stackSplitting h) (pairIso h hbij) (a := L₂) (b := L₁) (p := i₂) (q := i₁)
      (by simp only [vertexDeg]; omega) (by simp only [vertexDeg]; omega) i)).trans ?_
  exact congrArg ((stackSplitting h).inj (L₂, L₁) i).1 (map_zsmul
    (⟨⟨fun f => f.1 (GradedBimodule.tmulHom (M := (vertexObj D₂ o₂ L₂).carrier)
      (P := (vertexObj D₁ o₁ L₁).carrier) v₂ v₁), rfl⟩, fun _ _ => rfl⟩ :
      (((middleTensor k m n).obj (vertexObj D₂ o₂ L₂)).obj (vertexObj D₁ o₁ L₁) ⟶
        vertexObj (D₂.stack D₁) (o₂.stack o₁ h) (stackSet L₂ L₁)) →+ _)
    (pairSign o₁ L₂) (pairMap h L₂ L₁))

end KhovanovArc
