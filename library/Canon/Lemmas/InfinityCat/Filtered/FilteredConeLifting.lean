import Canon.Lemmas.InfinityCat.Representability.ConeLifting
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Lifts of limit cones to a left fibration with cones on finite diagrams

Let `π : E ⟶ D` be a left fibration such that every finite diagram in `E` has a cone, and let `c`
be a strongly final cone over a finite diagram `p : K ⟶ D`.  Then, for finite parameters, lifts to
`E` of the cone `c`, constant in `K` over the apex, restrict to the lifts of `p` by a map with the
right lifting property against monomorphisms: a cone in `E` on a lifting problem, with apex `z`,
gives such a problem in the objects under `π z`, where the identity is initial, and the solution
there is transported to `E` along `π`.  This is the reason why the functors with filtered
elements preserve finite limits.

## Main results

* `InfinityCat.exists_lift_cone_of_finite_cones`: the lifting property.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Opposite

namespace InfinityCat

variable {K D E B : SSet.{u}}

/-- **Lifts of a limit cone along a left fibration with cones on finite diagrams.**  Given are
lifts `t` of a finite diagram, parametrised by a finite `B`, and over a simplicial subset `A` lifts
`L` of the cone that end at `t` and are constant in `K` at `a` over the apex; they extend to
`B`. -/
theorem exists_lift_cone_of_finite_cones [Quasicategory D] [K.Finite] [B.Finite] {π : E ⟶ D}
    (hπ : leftFibrations π)
    (hE : ∀ (N : SSet.{u}) [N.Finite] (v : N ⟶ E), ∃ (y : E _⦋0⦌) (H : N ⊗ Δ[1] ⟶ E),
      ι₀ ≫ H = SSet.const y ∧ ι₁ ≫ H = v)
    {p : K ⟶ D} {c : (coneSpace p) _⦋0⦌} (hc : IsStronglyFinal c) (A : B.Subcomplex)
    (a : (A : SSet.{u}) ⟶ E) (L : (K ⊗ (A : SSet.{u})) ⊗ Δ[1] ⟶ E) (t : K ⊗ B ⟶ E)
    (haπ : a ≫ π = SSet.const (coneApex c))
    (hLπ : L ≫ π = fst K _ ▷ Δ[1] ≫ coneCylinder c) (hL₀ : ι₀ ≫ L = snd K _ ≫ a)
    (hL₁ : ι₁ ≫ L = K ◁ A.ι ≫ t) (htπ : t ≫ π = fst K B ≫ p) :
    ∃ (a' : B ⟶ E) (L' : (K ⊗ B) ⊗ Δ[1] ⟶ E), A.ι ≫ a' = a ∧
      a' ≫ π = SSet.const (coneApex c) ∧ (K ◁ A.ι) ▷ Δ[1] ≫ L' = L ∧
      L' ≫ π = fst K B ▷ Δ[1] ≫ coneCylinder c ∧ ι₀ ≫ L' = snd K B ≫ a' ∧ ι₁ ≫ L' = t := by
  -- the lifting problem as one finite diagram
  have : (A : SSet.{u}).Finite := finite_of_mono A.ι
  let P := pushout (ι₀ : K ⊗ (A : SSet.{u}) ⟶ _) (snd K (A : SSet.{u}))
  have : P.Finite := finite_of_isColimit (colimit.isColimit
    (span (ι₀ : K ⊗ (A : SSet.{u}) ⟶ _) (snd K (A : SSet.{u})))) <| by
      rintro (_ | _ | _) <;> dsimp <;> infer_instance
  let g : K ⊗ (A : SSet.{u}) ⟶ P := ι₁ ≫ pushout.inl _ _
  have : (pushout g (K ◁ A.ι)).Finite := finite_of_isColimit (colimit.isColimit
    (span g (K ◁ A.ι))) <| by
      rintro (_ | _ | _) <;> dsimp <;> infer_instance
  let jL : (K ⊗ (A : SSet.{u})) ⊗ Δ[1] ⟶ pushout g (K ◁ A.ι) :=
    pushout.inl _ _ ≫ pushout.inl _ _
  let ja : (A : SSet.{u}) ⟶ pushout g (K ◁ A.ι) := pushout.inr _ _ ≫ pushout.inl _ _
  have hj₀ : ι₀ ≫ jL = snd K _ ≫ ja := pushout.condition_assoc _
  have hj₁ : ι₁ ≫ jL = K ◁ A.ι ≫ pushout.inr g (K ◁ A.ι) :=
    (Category.assoc _ _ _).symm.trans pushout.condition
  obtain ⟨z, H, hH₀, hH₁⟩ := hE _ (pushout.desc (pushout.desc L a hL₀) t
    (by rw [Category.assoc, pushout.inl_desc, hL₁]) : pushout g (K ◁ A.ι) ⟶ E)
  -- its three parts
  let Ha : (A : SSet.{u}) ⊗ Δ[1] ⟶ E := ja ▷ Δ[1] ≫ H
  let HL : ((K ⊗ (A : SSet.{u})) ⊗ Δ[1]) ⊗ Δ[1] ⟶ E := jL ▷ Δ[1] ≫ H
  let Ht : (K ⊗ B) ⊗ Δ[1] ⟶ E := pushout.inr g (K ◁ A.ι) ▷ Δ[1] ≫ H
  have hHa₀ : ι₀ ≫ Ha = SSet.const z := by rw [ι₀_comp_assoc, hH₀, comp_const]
  have hHa₁ : ι₁ ≫ Ha = a := by
    rw [ι₁_comp_assoc, hH₁, Category.assoc, pushout.inl_desc, pushout.inr_desc]
  have hHL₀ : ι₀ ≫ HL = SSet.const z := by rw [ι₀_comp_assoc, hH₀, comp_const]
  have hHL₁ : ι₁ ≫ HL = L := by
    rw [ι₁_comp_assoc, hH₁, Category.assoc, pushout.inl_desc, pushout.inl_desc]
  have hHt₀ : ι₀ ≫ Ht = SSet.const z := by rw [ι₀_comp_assoc, hH₀, comp_const]
  have hHt₁ : ι₁ ≫ Ht = t := by rw [ι₁_comp_assoc, hH₁, pushout.inr_desc]
  have hHLa : ι₀ ▷ Δ[1] ≫ HL = snd K _ ▷ Δ[1] ≫ Ha := by
    simp only [HL, Ha, ← comp_whiskerRight_assoc, hj₀]
  have hHLt : ι₁ ▷ Δ[1] ≫ HL = (K ◁ A.ι) ▷ Δ[1] ≫ Ht := by
    simp only [HL, Ht, ← comp_whiskerRight_assoc, hj₁]
  -- the problem under the image of the apex
  let d : D _⦋0⦌ := π.app _ z
  obtain ⟨u, hu, -⟩ := underObjects.isStronglyInitial_id d
  let aU : (A : SSet.{u}) ⟶ underObjects (𝟙 D) d :=
    underObjects.mk (SSet.const (coneApex c)) (Ha ≫ π)
      (by rw [reassoc_of% hHa₀, const_comp])
      (by rw [reassoc_of% hHa₁, haπ, Category.comp_id])
  let LU : (K ⊗ (A : SSet.{u})) ⊗ Δ[1] ⟶ underObjects (𝟙 D) d :=
    underObjects.mk (fst K _ ▷ Δ[1] ≫ coneCylinder c) (HL ≫ π)
      (by rw [reassoc_of% hHL₀, const_comp])
      (by rw [reassoc_of% hHL₁, hLπ, Category.comp_id])
  let tU : K ⊗ B ⟶ underObjects (𝟙 D) d :=
    underObjects.mk (fst K B ≫ p) (Ht ≫ π)
      (by rw [reassoc_of% hHt₀, const_comp])
      (by rw [reassoc_of% hHt₁, htπ, Category.comp_id])
  obtain ⟨a₁, L₁, ha₁A, ha₁, hL₁A, hL₁b, hL₁₀, hL₁₁⟩ :=
    exists_lift_cone (underObjects.leftFibrations_base (𝟙 D) d) hu hc A aU LU tU
      (underObjects.mk_base _ _ _ _) (underObjects.mk_base _ _ _ _)
      (underObjects.hom_ext
        (by rw [Category.assoc, Category.assoc, underObjects.mk_base, underObjects.mk_base,
          ← hLπ, reassoc_of% hL₀, haπ])
        (by rw [underObjects.homotopy_comp, underObjects.homotopy_comp, underObjects.homotopy_mk,
          underObjects.homotopy_mk, reassoc_of% hHLa]))
      (underObjects.hom_ext
        (by rw [Category.assoc, Category.assoc, underObjects.mk_base, underObjects.mk_base,
          ← hLπ, reassoc_of% hL₁, htπ])
        (by rw [underObjects.homotopy_comp, underObjects.homotopy_comp, underObjects.homotopy_mk,
          underObjects.homotopy_mk, reassoc_of% hHLt]))
      (underObjects.mk_base _ _ _ _)
  let Ga : B ⊗ Δ[1] ⟶ D := underObjects.homotopy a₁
  let Gsq : ((K ⊗ B) ⊗ Δ[1]) ⊗ Δ[1] ⟶ D := underObjects.homotopy L₁
  have hGaA : A.ι ▷ Δ[1] ≫ Ga = Ha ≫ π := by
    rw [← underObjects.homotopy_comp, ha₁A, underObjects.homotopy_mk]
  have hGLA : ((K ◁ A.ι) ▷ Δ[1]) ▷ Δ[1] ≫ Gsq = HL ≫ π := by
    rw [← underObjects.homotopy_comp, hL₁A, underObjects.homotopy_mk]
  -- the lift along the left fibration
  obtain ⟨Ha', hHa'π, hHa'A, hHa'₀⟩ := hπ.exists_homotopy_lift A.ι Ga Ha (SSet.const z) hGaA.symm
    (by rw [const_comp, (underObjects.homotopy_ends a₁).1]) (by rw [comp_const, hHa₀])
  let S : (K ⊗ B).Subcomplex := A.preimage (snd K B)
  let r : (S : SSet.{u}) ⟶ K ⊗ (A : SSet.{u}) :=
    CartesianMonoidalCategory.lift (S.ι ≫ fst _ _) (Subcomplex.lift (S.ι ≫ snd _ _) (by
      rintro d _ ⟨q, rfl⟩
      exact q.2))
  have hr : r ≫ K ◁ A.ι = S.ι := by ext d q <;> rfl
  let r' : K ⊗ (A : SSet.{u}) ⟶ (S : SSet.{u}) := Subcomplex.lift (K ◁ A.ι) (by
    rintro d _ ⟨q, rfl⟩
    exact q.2.2)
  have hr' : r' ≫ r = 𝟙 _ := by ext d q <;> rfl
  have hr'ι : r' ≫ S.ι = K ◁ A.ι := Subcomplex.lift_ι _ _
  obtain ⟨R, hRπ, hRf₀, hRf₁, -, hRS⟩ := hπ.exists_lift_square S Gsq
    ((r ▷ Δ[1]) ▷ Δ[1] ≫ HL) (snd K B ▷ Δ[1] ≫ Ha') Ht (SSet.const z)
    (by rw [← hr, comp_whiskerRight, comp_whiskerRight]; simp only [HL, Category.assoc, hGLA])
    (by
      rw [Category.assoc, hHa'π, ← underObjects.homotopy_comp, ← hL₁₀,
        underObjects.homotopy_comp])
    (by rw [← underObjects.homotopy_comp, hL₁₁, underObjects.homotopy_mk])
    (by rw [const_comp, (underObjects.homotopy_ends L₁).1])
    (by
      rw [← comp_whiskerRight_assoc, ι₀_comp, comp_whiskerRight_assoc, hHLa, ← hr,
        comp_whiskerRight_assoc r, ← comp_whiskerRight_assoc (K ◁ A.ι), whiskerLeft_snd,
        comp_whiskerRight_assoc, hHa'A])
    (by
      rw [← comp_whiskerRight_assoc, ι₁_comp, comp_whiskerRight_assoc, hHLt, ← hr,
        comp_whiskerRight_assoc])
    (by rw [ι₀_comp_assoc, hHL₀, comp_const, comp_const])
    (by rw [ι₀_comp_assoc, hHa'₀, comp_const, comp_const])
    (by rw [hHt₀, comp_const])
  refine ⟨ι₁ ≫ Ha', ι₁ ≫ R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ι₁_comp_assoc, hHa'A, hHa₁]
  · rw [Category.assoc, hHa'π, (underObjects.homotopy_ends a₁).2, Category.comp_id, ha₁]
  · rw [← hr'ι, ← ι₁_comp_assoc, comp_whiskerRight, comp_whiskerRight, Category.assoc, hRS,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight, hr', id_whiskerRight, id_whiskerRight,
      Category.id_comp, hHL₁]
  · rw [Category.assoc, hRπ, (underObjects.homotopy_ends L₁).2, Category.comp_id, hL₁b]
  · rw [← ι₁_comp_assoc, hRf₀, ι₁_comp_assoc]
  · rw [← ι₁_comp_assoc, hRf₁, hHt₁]

end InfinityCat
