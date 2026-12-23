/-
The exchange of two summands and the integers of morphisms for the vacua.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.UnionSwap
import Canon.Lemmas.FurtherProofs.LevelVacua.Morphisms.SectionImage
import Canon.Lemmas.FurtherProofs.LevelVacua.Transport.Evaluation
import Canon.Lemmas.FurtherProofs.LevelVacua.Union.AssocImage
import Canon.Lemmas.FurtherProofs.LevelVacua.VacuaFunctor

/-!
# Exchanged summands and integers in the vacua

In a modular functor identified with the vacua the exchange of the two surfaces of a disjoint union
exchanges the factors, with scalar one, as it carries the one Lagrangian subgroup to the other.  Two
morphisms of one isotopy class differ by the anomaly `exp (-π i c s / 4)` of their integers.

## Main results

* `LevelVacua.IsVacuaIdentification.hasSymmetricUnion`: the exchange.
* `LevelVacua.IsVacuaIdentification.map_eq_smul_map_of_isotopyClass_eq`: the anomaly of the
  integers.
-/

open Function BordismB BordismB.MarkedSurface CFT FarTopology.ConformalBlocks
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace LevelVacua

variable {D : LevelData}

section Swap

variable {S T : MarkedSurface} {n : ℕ}
  {φ : Morphism.MarkedDiffeo (S.union T) (T.union S)}
  (h₁ : ∀ x, φ.1 (Sum.inl x) = Sum.inr x) (h₂ : ∀ y, φ.1 (Sum.inr y) = Sum.inl y)
  {c : PointedCurve (S.union T) n} {c' : PointedCurve (T.union S) n}
  (h : PointedCurve.IsImage φ c c') {k₁ k₂ : ℕ} {v : Fin k₁ ⊕ Fin k₂ ≃ Fin n}
  {l : (S.union T).points → D.Label} {l' : (T.union S).points → D.Label}
  {l₁ : S.points → D.Label} {l₂ : T.points → D.Label}
  (ha₁ : ∀ p, l (MarkedSurface.sumInl S T p) = l₁ p)
  (ha₂ : ∀ p, l (MarkedSurface.sumInr S T p) = l₂ p)
  (hb₂ : ∀ p, l' (MarkedSurface.sumInl T S p) = l₂ p)
  (hb₁ : ∀ p, l' (MarkedSurface.sumInr T S p) = l₁ p)
  (hl : ∀ p : (S.union T).points, l' ⟨φ.1 p, (φ.2.apply_mem_points_iff p).2 p.2⟩ = l p)

include h₁ h₂ in
/-- **The products of forms correspond** under the exchange. -/
theorem isPushforward_productForm_exchange (a : Module.Dual ℂ (StateSpace D l₁ k₂))
    (b : Module.Dual ℂ (StateSpace D l₂ k₁)) :
    IsPushforward D φ l l' hl (productForm D ha₁ ha₂ ((Equiv.sumComm _ _).trans v) (a ⊗ₜ b))
      (productForm D hb₂ hb₁ v (b ⊗ₜ a)) := by
  intro w w' hw₁ hw₂
  rw [productForm_tprod, productForm_tprod, mul_comm]
  have hq : ∀ (q q' : (T.union S).points) (e : q = q'), HEq (w' (.inl q)) (w' (.inl q')) := by
    rintro q _ rfl
    exact HEq.rfl
  refine congrArg₂ (· * ·) (congrArg a (congrArg _ (funext fun i => ?_)))
    (congrArg b (congrArg _ (funext fun i => ?_)))
  · rcases i with p | k
    · refine eq_of_heq ((heq_moduleCast _ _).symm.trans (HEq.trans ?_ (heq_moduleCast _ _)))
      refine (hq _ ⟨φ.1 (MarkedSurface.sumInl S T p),
        (φ.2.apply_mem_points_iff _).2 (MarkedSurface.sumInl S T p).2⟩
          (Subtype.ext (h₁ p).symm)).trans ?_
      exact (heq_moduleCast (hl (MarkedSurface.sumInl S T p)) _).trans
        (heq_of_eq (hw₁ (MarkedSurface.sumInl S T p)))
    · exact congrArg _ (hw₂ _)
  · rcases i with p | k
    · refine eq_of_heq ((heq_moduleCast _ _).symm.trans (HEq.trans ?_ (heq_moduleCast _ _)))
      refine (hq _ ⟨φ.1 (MarkedSurface.sumInr S T p),
        (φ.2.apply_mem_points_iff _).2 (MarkedSurface.sumInr S T p).2⟩
          (Subtype.ext (h₂ p).symm)).trans ?_
      exact (heq_moduleCast (hl (MarkedSurface.sumInr S T p)) _).trans
        (heq_of_eq (hw₁ (MarkedSurface.sumInr S T p)))
    · exact congrArg _ (hw₂ _)

include h₁ h₂ h in
/-- **Products of sections correspond** under the exchange. -/
theorem isPushforward_sectionProduct_exchange (Φ : flatSections D l₁) (Ψ : flatSections D l₂) :
    IsPushforward D φ l l' hl ((sectionProduct ha₁ ha₂ (Φ ⊗ₜ Ψ)).1 n c)
      ((sectionProduct hb₂ hb₁ (Ψ ⊗ₜ Φ)).1 n c') := by
  obtain ⟨k₁, k₂, v, hv'⟩ := exists_isSplit c'
  have hv := IsSplit.exchange h₁ h₂ h hv'
  rw [sectionProduct_apply _ _ hv, sectionProduct_apply _ _ hv']
  simp only [splitValue, LinearMap.comp_apply, TensorProduct.map_tmul]
  have e₁ : sectionForm D l₁ hv.left Φ = sectionForm D l₁ hv'.right Φ :=
    sectionForm_restrictCurve_eq (isPiece_inl S T) (isPiece_inr T S) h₁ h
      hv.mem_range_inl_iff hv'.mem_range_inr_iff Φ
  have e₂ : sectionForm D l₂ hv.right Ψ = sectionForm D l₂ hv'.left Ψ :=
    sectionForm_restrictCurve_eq (isPiece_inr S T) (isPiece_inl T S) h₂ h
      hv.mem_range_inr_iff hv'.mem_range_inl_iff Ψ
  rw [e₁, e₂]
  exact isPushforward_productForm_exchange h₁ h₂ ha₁ ha₂ hb₂ hb₁ hl _ _

end Swap

variable {X Y : Labeled D.Label}

/-- **The exchange carries a product of sections to the exchanged product.** -/
theorem labeledProduct_exchange {f : X.sum Y ⟶ Y.sum X}
    {φ : Morphism.MarkedDiffeo (X.sum Y).toMarkedSurface (Y.sum X).toMarkedSurface}
    (hf : f.toMorphism = ⟨Quot.mk _ φ, 0⟩) (h₁ : ∀ x, φ.1 (Sum.inl x) = Sum.inr x)
    (h₂ : ∀ y, φ.1 (Sum.inr y) = Sum.inl y) (t : sectionSpace X ⊗[ℂ] sectionSpace Y)
    {Ξ : sectionSpace (Y.sum X)} (h : IsSectionImage f (labeledProduct X Y t) Ξ) :
    Ξ = labeledProduct Y X (TensorProduct.comm ℂ (sectionSpace X) (sectionSpace Y) t) := by
  refine Subtype.ext (funext fun n => funext fun c' => ?_)
  have himg : PointedCurve.IsImage φ (c'.image ⟨φ.1.symm, φ.2.symm⟩) c' :=
    (c'.isImage_image ⟨φ.1.symm, φ.2.symm⟩).symm
  have hcl : Quot.mk _ φ = f.toMorphism.isotopyClass := by rw [hf]
  have hz : letI := c'.complexStructure.chartedSpace; IsMorphismFactor f 1 := by
    let := c'.complexStructure.chartedSpace
    obtain ⟨Λ, hΛ⟩ := exists_isFrameExponent c'.complexStructure
      (Morphism.oneClass (Y.sum X).toMarkedSurface)
    rw [Morphism.push_oneClass] at hΛ
    refine ⟨0, ?_, ?_⟩
    · rw [← hcl]
      exact (congrArg (fun L' => IsFrameExponent (Y.sum X).toMarkedSurface.surface L'
        (Y.sum X).toMarkedSurface.lagrangian 0) (push_lagrangian_of_exchange h₁ h₂)).mpr
          hΛ.exists_zero
    · rw [hf]
      simp [frameFactor]
  have e := h φ hcl n _ c' 1 himg hz
  rw [one_smul] at e
  refine ((isPushforward_iff _).1 e).trans ?_
  clear h e
  induction t with
  | zero => simp [map_zero]
  | tmul Φ Ψ =>
    rw [TensorProduct.comm_tmul]
    exact ((isPushforward_iff _).1 (isPushforward_sectionProduct_exchange (D := D)
      (l := (X.sum Y).label) (l' := (Y.sum X).label) (l₁ := X.label) (l₂ := Y.label) h₁ h₂ himg
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun p => f.preservesLabels φ hcl p) Φ Ψ)).symm
  | add x y hx hy => simp only [map_add, Submodule.coe_add, Pi.add_apply, hx, hy]

/-- Products of sections determine their tensors. -/
theorem labeledProduct_injective (X Y : Labeled D.Label) : Injective (labeledProduct X Y) := by
  obtain ⟨n, ⟨c⟩⟩ := exists_pointedCurve (X.sum Y).toMarkedSurface
  obtain ⟨m₁, m₂, v, hv⟩ := exists_isSplit c
  exact (bijective_sectionProduct _ _ hv (bijective_vacuumValue D _ _)
    (bijective_vacuumValue D _ _) (bijective_vacuumValue D _ _)).1

namespace IsVacuaIdentification

variable {V : BordismB.ModularFunctor D.Label} {e : SectionIdentification V}
  (he : IsVacuaIdentification V e)

include he in
/-- **The exchange of two summands exchanges the factors.** -/
theorem hasSymmetricUnion : HasSymmetricUnion V := by
  obtain ⟨hmap, hunion, -⟩ := he
  intro X Y f φ hf h₁ h₂ z
  have h := hmap _ _ f z
  rw [IsSectionProduct.unique (hunion X Y z) (isSectionProduct_sectionProduct _)] at h
  have key := (labeledProduct_exchange hf h₁ h₂ _ h).symm.trans
    (IsSectionProduct.unique (hunion Y X (V.map f z)) (isSectionProduct_sectionProduct _))
  have key' := labeledProduct_injective Y X key
  rw [← TensorProduct.map_comm] at key'
  exact ((TensorProduct.congr (e Y) (e X)).injective key').symm

include he in
/-- **Morphisms of one isotopy class differ by the anomaly of their integers.** -/
theorem map_eq_smul_map_of_isotopyClass_eq (f g : X ⟶ Y)
    (hfg : f.toMorphism.isotopyClass = g.toMorphism.isotopyClass) (x : V.obj X) :
    V.map f x = Complex.exp (-((Real.pi : ℂ) * Complex.I * D.centralCharge *
      ((f.toMorphism.weight - g.toMorphism.weight : ℤ) : ℂ)) / 4) • V.map g x := by
  obtain ⟨hmap, -, -⟩ := he
  set r := Complex.exp (-((Real.pi : ℂ) * Complex.I * D.centralCharge *
    ((f.toMorphism.weight - g.toMorphism.weight : ℤ) : ℂ)) / 4)
  refine (e Y).injective ?_
  rw [map_smul]
  refine (existsUnique_isSectionImage f (e X x)).unique (hmap X Y f x) ?_
  intro φ hφ m c c' z hc hz
  obtain ⟨Λ, hΛ, rfl⟩ := hz
  rw [hfg] at hΛ
  have hg := hmap X Y g x φ (hφ.trans hfg) m c c'
    (frameFactor D.centralCharge Λ g.toMorphism.weight) hc ⟨Λ, hΛ, rfl⟩
  have hr : frameFactor D.centralCharge Λ f.toMorphism.weight =
      r * frameFactor D.centralCharge Λ g.toMorphism.weight := by
    rw [frameFactor, frameFactor, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  refine (isPushforward_iff _).2 ?_
  rw [hr, mul_smul, map_smul]
  show r • (e Y (V.map g x)).1 m c' = _
  rw [(isPushforward_iff _).1 hg]

end IsVacuaIdentification

end LevelVacua

end
