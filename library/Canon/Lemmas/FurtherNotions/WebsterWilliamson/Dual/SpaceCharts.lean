import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ForgetGroup

/-!
# Charts of the space of a quotient stack in smooth schemes

Let `x` be a smooth map to a quotient stack from a closed subscheme of a smooth affine scheme `M`.
The fibre product with the space is a closed subscheme of the product of `M` and the group, which is
smooth, too.

## Main results

* `WebsterWilliamson.QuotientStack.exists_space_chart`
-/

open CategoryTheory TensorProduct FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] {S : QuotientStack k} {B : Type} [CommRing B] [Algebra k B]
  {I : Ideal B} {x : S.Points (B ⧸ I)}

/-- Let the group have a universal point. The product of a chart with the group is a chart of the
space. -/
theorem isSmooth_productPoint (hx : IsSmooth x) {H : Type} [CommRing H] [Algebra k H]
    {g : S.Group H} (hg : ∀ (B : Type) [CommRing B] [Algebra k B] (y : S.Group B),
      ∃! f : H →ₐ[k] B, mapGroup f g = y) {J : Ideal (B ⊗[k] H)}
    (hJ : I.map (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] H) = J)
    (v : B ⧸ I →ₐ[k] (B ⊗[k] H) ⧸ J) (hv : v.comp (Ideal.Quotient.mkₐ k I) =
      (Ideal.Quotient.mkₐ k J).comp Algebra.TensorProduct.includeLeft) :
    IsSmooth (S := S.spaceStack) (mapGroup (S := S) ((Ideal.Quotient.mkₐ k J).comp
      Algebra.TensorProduct.includeRight) g • mapPoint (S := S) v x) := by
  intro D _ _ L hL (z : S.Points D) f t ht
  let w : H →ₐ[k] (B ⊗[k] H) ⧸ J :=
    (Ideal.Quotient.mkₐ k J).comp Algebra.TensorProduct.includeRight
  replace ht : mapPoint f (mapGroup w g • mapPoint v x) = mapPoint (Ideal.Quotient.mkₐ k L) z := ht
  obtain ⟨f', g', h₁, h₂, h₃⟩ := hx D L hL z (f.comp v) (mapGroup (f.comp w) g) (by
    rw [← ht, mapPoint_smul, mapGroup_comp, mapPoint_comp])
  obtain ⟨b, hb, -⟩ := hg D g'
  have hb' : (Ideal.Quotient.mkₐ k L).comp b = f.comp w :=
    (hg _ _).unique (by rw [mapGroup_comp, hb, h₂]) rfl
  let c : B ⊗[k] H →ₐ[k] D :=
    Algebra.TensorProduct.productMap (f'.comp (Ideal.Quotient.mkₐ k I)) b
  have hc₁ : c.comp Algebra.TensorProduct.includeLeft = f'.comp (Ideal.Quotient.mkₐ k I) :=
    Algebra.TensorProduct.productMap_left ..
  have hc₂ : c.comp Algebra.TensorProduct.includeRight = b :=
    Algebra.TensorProduct.productMap_right ..
  have hc (a) (ha : a ∈ J) : c a = 0 := by
    rw [← hJ] at ha
    refine (Ideal.map_le_iff_le_comap (K := RingHom.ker c)).2 (fun a ha ↦ ?_) ha
    exact congr($hc₁ a).trans ((congrArg f' (Ideal.Quotient.eq_zero_iff_mem.2 ha)).trans
      (map_zero f'))
  let c' := Ideal.Quotient.liftₐ J c hc
  have h₅ : c'.comp v = f' := Ideal.Quotient.algHom_ext _ ((congrArg c'.comp hv).trans hc₁)
  have h₆ : c'.comp w = b := hc₂
  refine ⟨c', 1, Ideal.Quotient.algHom_ext _ (Algebra.TensorProduct.ext ?_ ?_),
    Subsingleton.elim _ _, ?_⟩
  · exact (congrArg (AlgHom.comp (Ideal.Quotient.mkₐ k L)) hc₁).trans
      ((congrArg (AlgHom.comp · _) h₁).trans (congrArg f.comp hv))
  · exact (congrArg (AlgHom.comp (Ideal.Quotient.mkₐ k L)) hc₂).trans hb'
  · change mapPoint c' (mapGroup w g • mapPoint v x) = z
    rw [mapPoint_smul, ← mapGroup_comp c' w, ← mapPoint_comp, h₅, h₆, hb, h₃]

/-- The fibre product of a chart in a smooth scheme with the space is a chart of the space in a
smooth scheme. This has a section. -/
theorem exists_space_chart [S.IsAlgebraic] [Algebra.Smooth k B] (hx : IsSmooth x) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra k C) (_ : Algebra.Smooth k C) (u : B →ₐ[k] C)
      (e : C →ₐ[k] B) (y : S.spaceStack.Points (C ⧸ I.map u)) (g : S.Group (C ⧸ I.map u)),
      u.toRingHom.FormallySmooth ∧ e.comp u = AlgHom.id k B ∧ IsSmooth y ∧
        g • S.fromSpace.onPoints y =
          mapPoint (Ideal.quotientMapₐ (I.map u) u Ideal.le_comap_map) x := by
  obtain ⟨H, _, _, g, _, hg⟩ := exists_universal_group S
  obtain ⟨e, -⟩ := hg k 1
  exact ⟨B ⊗[k] H, _, _, .comp k B _, Algebra.TensorProduct.includeLeft,
    Algebra.TensorProduct.productMap (.id k B) ((Algebra.ofId k B).comp e), _, _,
    RingHom.formallySmooth_algebraMap.2 (inferInstanceAs (Algebra.FormallySmooth B (B ⊗[k] H))),
    Algebra.TensorProduct.productMap_left .., isSmooth_productPoint hx hg rfl _ rfl,
    inv_smul_smul _ _⟩

end WebsterWilliamson.QuotientStack
