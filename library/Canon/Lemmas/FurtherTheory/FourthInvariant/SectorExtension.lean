/-
Products and associativity isomorphisms of flux sectors with given isomorphisms.
-/
import Canon.Lemmas.FurtherTheory.FourthInvariant.SectorComparison

/-!
# Extension of isomorphisms of autoequivalences to flux sectors

* `FurtherTheory.SectorFamily.exists_isProduct`: every isomorphism `F ∘ F' ≅ F''` is carried by a
  product of the sectors.
* `FurtherTheory.SectorFamily.nonempty_assocIso`: products of sectors associate when the
  isomorphisms that they carry do.
-/

noncomputable section

namespace FurtherTheory.SectorFamily

open TensorCat CategoryTheory MonoidalCategory FourthInvariant

open SemisimpleModuleCat (TransportData)

universe w t

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] {J : Type t}
  {L : Discrete J ⥤ BraidedAutGroupoid k C.carrier} (S : SectorFamily L)

/-- **Every isomorphism `F ∘ F' ≅ F''` is carried by a product** of the sectors. -/
theorem exists_isProduct {i j l : J} (e : L.obj ⟨i⟩ ⊗ L.obj ⟨j⟩ ⟶ L.obj ⟨l⟩) :
    ∃ c, S.IsProduct c e := by
  obtain ⟨D⟩ := S.nonempty_revData
  have hC' := hasTrivialMugerCenter_reverseBraiding S.isNondegenerate.2
  obtain ⟨⟨c, hc⟩, hν⟩ := @TransportData.exists_product_tensors k _ C (reverseBraiding C.carrier)
    _ _ _ (D.data i) (D.data j) (D.data l) _ _ _ hC' (S.isInvertible i) (S.isInvertible j)
    (S.isInvertible l) ((D.hom i ⊗ₘ D.hom j) ≫ revTriangle e ≫ inv (D.hom l))
  exact ⟨c, hc, (carries_iff D e hν).2 (by simp)⟩

/-- **Products of sectors associate** when the isomorphisms that they carry do. -/
theorem nonempty_assocIso {i₁ i₂ i₃ i₁₂ i₂₃ m : J}
    {cP : FinBimodCat.Composite (S.module i₁).revBimod (S.module i₂).revBimod
      (S.module i₁₂).revBimod}
    {cX : FinBimodCat.Composite (S.module i₁₂).revBimod (S.module i₃).revBimod
      (S.module m).revBimod}
    {cQ : FinBimodCat.Composite (S.module i₂).revBimod (S.module i₃).revBimod
      (S.module i₂₃).revBimod}
    {cY : FinBimodCat.Composite (S.module i₁).revBimod (S.module i₂₃).revBimod
      (S.module m).revBimod} {eP eX eQ eY}
    (hP : S.IsProduct cP eP) (hX : S.IsProduct cX eX) (hQ : S.IsProduct cQ eQ)
    (hY : S.IsProduct cY eY)
    (h : eP ▷ L.obj ⟨i₃⟩ ≫ eX = (α_ (L.obj ⟨i₁⟩) (L.obj ⟨i₂⟩) (L.obj ⟨i₃⟩)).hom ≫
      L.obj ⟨i₁⟩ ◁ eQ ≫ eY) : Nonempty (BimodClass.AssocIso cP cX cQ cY) := by
  obtain ⟨D⟩ := S.nonempty_revData
  obtain ⟨νP, hνP⟩ := @TransportData.exists_tensors k _ C (reverseBraiding C.carrier) _ _ _
    (D.data i₁) (D.data i₂) (D.data i₁₂) cP
  obtain ⟨νX, hνX⟩ := @TransportData.exists_tensors k _ C (reverseBraiding C.carrier) _ _ _
    (D.data i₁₂) (D.data i₃) (D.data m) cX
  obtain ⟨νQ, hνQ⟩ := @TransportData.exists_tensors k _ C (reverseBraiding C.carrier) _ _ _
    (D.data i₂) (D.data i₃) (D.data i₂₃) cQ
  obtain ⟨νY, hνY⟩ := @TransportData.exists_tensors k _ C (reverseBraiding C.carrier) _ _ _
    (D.data i₁) (D.data i₂₃) (D.data m) cY
  have hT := congrArg revAutMap h
  rw [revAutMap_comp, revAutMap_comp, revAutMap_comp, revAutMap_associator, revAutMap_whiskerLeft,
    revAutMap_whiskerRight] at hT
  exact @TransportData.nonempty_assocIso_of_eq k _ C (reverseBraiding C.carrier) _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ (hasTrivialMugerCenter_reverseBraiding S.isNondegenerate.2) hP.1 hX.1
    hQ.1 hY.1 hνP hνX hνQ hνY (assoc_of_matching ((carries_iff D eP hνP).1 hP.2)
      ((carries_iff D eX hνX).1 hX.2) ((carries_iff D eQ hνQ).1 hQ.2)
      ((carries_iff D eY hνY).1 hY.2) hT.symm)

end FurtherTheory.SectorFamily

end
