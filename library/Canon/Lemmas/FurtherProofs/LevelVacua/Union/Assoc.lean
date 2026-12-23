/-
Products of sections on a disjoint union of three surfaces.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.Assoc
import Canon.Lemmas.FurtherProofs.LevelVacua.Union.Equiv

/-!
# Associativity of products of sections

The diffeomorphism which moves the brackets of a disjoint union of three carries a product of
three sections, bracketed one way, to the product bracketed the other way.

## Main results

* `LevelVacua.isPushforward_sectionProduct_assoc`: the products correspond.
-/

open Set Filter Function Topology BordismB BordismB.MarkedSurface CFT LieAlgebra
  FarTopology.ConformalBlocks
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace LevelVacua

variable {S T U : MarkedSurface} {n : ℕ}

variable {m m₁ m₂ m₃ : ℕ} {v : Fin m ⊕ Fin m₃ ≃ Fin n} {u : Fin m₁ ⊕ Fin m₂ ≃ Fin m}

variable {c : PointedCurve ((S.union T).union U) n} {c' : PointedCurve (S.union (T.union U)) n}
  {hv : IsSplit c v}

variable {D : LevelData}

/-- Restrictions which correspond to one another under a diffeomorphism fixing the part have the
same values of sections. -/
theorem sectionForm_restrictCurve_eq {A W W' : MarkedSurface}
    {ι : A.surface.carrier → W.surface.carrier} {e : A.points → W.points}
    {ι' : A.surface.carrier → W'.surface.carrier} {e' : A.points → W'.points}
    (h : IsPiece ι e) (h' : IsPiece ι' e') {φ : Morphism.MarkedDiffeo W W'}
    (hsq : ∀ x, φ.1 (ι x) = ι' x) {c : PointedCurve W n} {c' : PointedCurve W' n}
    (hc : PointedCurve.IsImage φ c c') {k : ℕ} {j : Fin k ↪ Fin n}
    (hj : ∀ i, c.point (.inr i) ∈ range ι ↔ i ∈ range j)
    (hj' : ∀ i, c'.point (.inr i) ∈ range ι' ↔ i ∈ range j) {l : A.points → D.Label}
    (Φ : flatSections D l) :
    sectionForm D l (h.restrictCurve c j hj) Φ = sectionForm D l (h'.restrictCurve c' j hj') Φ :=
  (isPropagation_sectionForm
    ((PointedCurve.IsImage.refl (h.restrictCurve c j hj)).isExtension_refl
      (h.isImage_restrictCurve h' (ψ := ⟨_, Morphism.isMarkedDiffeo_refl A⟩) hsq hc hj hj'))
        Φ).eq_of_refl

/-- A part of a part of a restricted curve gives the values of the restriction to the composite
part. -/
theorem sectionForm_restrictCurve_trans {A W V : MarkedSurface}
    {ι : A.surface.carrier → W.surface.carrier} {e : A.points → W.points}
    {κ : W.surface.carrier → V.surface.carrier} {f : W.points → V.points}
    (h : IsPiece ι e) (h' : IsPiece κ f) {c : PointedCurve V n} {k k' : ℕ} {j : Fin k ↪ Fin k'}
    {j' : Fin k' ↪ Fin n} {J : Fin k ↪ Fin n} (hJ : J = j.trans j')
    (hj' : ∀ i, c.point (.inr i) ∈ range κ ↔ i ∈ range j')
    (hj : ∀ i, (h'.restrictCurve c j' hj').point (.inr i) ∈ range ι ↔ i ∈ range j)
    (hJ' : ∀ i, c.point (.inr i) ∈ range (κ ∘ ι) ↔ i ∈ range J)
    {l : A.points → D.Label} (Φ : flatSections D l) :
    sectionForm D l ((h.trans h').restrictCurve c J hJ') Φ =
      sectionForm D l (h.restrictCurve (h'.restrictCurve c j' hj') j hj) Φ := by
  subst hJ
  exact (isPropagation_sectionForm
    (h.isExtension_restrictCurve_trans h' hj' hJ' hj) Φ).eq_of_refl

variable {m m₁ m₂ m₃ : ℕ} {v : Fin m ⊕ Fin m₃ ≃ Fin n} {u : Fin m₁ ⊕ Fin m₂ ≃ Fin m}
  {c : PointedCurve ((S.union T).union U) n} {c' : PointedCurve (S.union (T.union U)) n}
  {hv : IsSplit c v} (hu : IsSplit hv.left u)
  (h : PointedCurve.IsImage (assocDiffeo S T U) c c') (hv' : IsSplit c' (assocSplit v u))

include hu h in
/-- The values at the first of three restrictions agree. -/
theorem sectionForm_assoc_left {l : S.points → D.Label} (Φ : flatSections D l) :
    sectionForm D l hu.left Φ = sectionForm D l hv'.left Φ :=
  (sectionForm_restrictCurve_trans (isPiece_inl S T) (isPiece_inl (S.union T) U) rfl
      hv.mem_range_inl_iff hu.mem_range_inl_iff (mem_range_inl_inl_iff hu) Φ).symm.trans
    (sectionForm_restrictCurve_eq ((isPiece_inl S T).trans (isPiece_inl (S.union T) U))
      (isPiece_inl S (T.union U)) (fun _ => rfl) h (mem_range_inl_inl_iff hu)
      hv'.mem_range_inl_iff Φ)

include hu h in
/-- The values at the second of three restrictions agree. -/
theorem sectionForm_assoc_middle (hu' : IsSplit hv'.right finSumFinEquiv)
    {l : T.points → D.Label} (Φ : flatSections D l) :
    sectionForm D l hu.right Φ = sectionForm D l hu'.left Φ := by
  have he : (rightEmb u).trans (leftEmb v) =
      (leftEmb finSumFinEquiv).trans (rightEmb (assocSplit v u)) :=
    Embedding.ext fun k => (assocSplit_castAdd k).symm
  have hj : ∀ i, c'.point (.inr i) ∈
      range ((Sum.inr : (T.union U).surface.carrier → _) ∘ Sum.inl) ↔
        i ∈ range ((rightEmb u).trans (leftEmb v)) := fun i => by
    rw [he]
    exact mem_range_comp_iff Sum.inr_injective hv'.mem_range_inr_iff hu'.mem_range_inl_iff
      (fun k => (isPiece_inr S (T.union U)).map_point hv'.mem_range_inr_iff (.inr k)) i
  exact (sectionForm_restrictCurve_trans (isPiece_inr S T) (isPiece_inl (S.union T) U) rfl
      hv.mem_range_inl_iff hu.mem_range_inr_iff (mem_range_inl_inr_iff hu) Φ).symm.trans
    ((sectionForm_restrictCurve_eq ((isPiece_inr S T).trans (isPiece_inl (S.union T) U))
      ((isPiece_inl T U).trans (isPiece_inr S (T.union U))) (fun _ => rfl) h
      (mem_range_inl_inr_iff hu) hj Φ).trans
      (sectionForm_restrictCurve_trans (isPiece_inl T U) (isPiece_inr S (T.union U)) he
        hv'.mem_range_inr_iff hu'.mem_range_inl_iff hj Φ))

include h in
/-- The values at the last of three restrictions agree. -/
theorem sectionForm_assoc_right (hu' : IsSplit hv'.right finSumFinEquiv)
    {l : U.points → D.Label} (Φ : flatSections D l) :
    sectionForm D l hv.right Φ = sectionForm D l hu'.right Φ := by
  have he : rightEmb v = (rightEmb finSumFinEquiv).trans (rightEmb (assocSplit v u)) :=
    Embedding.ext fun k => (assocSplit_natAdd k).symm
  have hj : ∀ i, c'.point (.inr i) ∈
      range ((Sum.inr : (T.union U).surface.carrier → _) ∘ Sum.inr) ↔
        i ∈ range (rightEmb v) := fun i => by
    rw [he]
    exact mem_range_comp_iff Sum.inr_injective hv'.mem_range_inr_iff hu'.mem_range_inr_iff
      (fun k => (isPiece_inr S (T.union U)).map_point hv'.mem_range_inr_iff (.inr k)) i
  exact (sectionForm_restrictCurve_eq (isPiece_inr (S.union T) U)
    ((isPiece_inr T U).trans (isPiece_inr S (T.union U))) (fun _ => rfl) h
    hv.mem_range_inr_iff hj Φ).trans
    (sectionForm_restrictCurve_trans (isPiece_inr T U) (isPiece_inr S (T.union U)) he
      hv'.mem_range_inr_iff hu'.mem_range_inr_iff hj Φ)

variable {l : ((S.union T).union U).points → D.Label}
  {l₁₂ : (S.union T).points → D.Label} {l' : (S.union (T.union U)).points → D.Label}
  {l₂₃ : (T.union U).points → D.Label} {l₁ : S.points → D.Label}
  {l₂ : T.points → D.Label} {l₃ : U.points → D.Label}
  (hl₁₂ : ∀ p, l (MarkedSurface.sumInl (S.union T) U p) = l₁₂ p)
  (hl₃ : ∀ p, l (MarkedSurface.sumInr (S.union T) U p) = l₃ p)
  (ha₁ : ∀ p, l₁₂ (MarkedSurface.sumInl S T p) = l₁ p)
  (ha₂ : ∀ p, l₁₂ (MarkedSurface.sumInr S T p) = l₂ p)
  (hl₁ : ∀ p, l' (MarkedSurface.sumInl S (T.union U) p) = l₁ p)
  (hl₂₃ : ∀ p, l' (MarkedSurface.sumInr S (T.union U) p) = l₂₃ p)
  (hb₂ : ∀ p, l₂₃ (MarkedSurface.sumInl T U p) = l₂ p)
  (hb₃ : ∀ p, l₂₃ (MarkedSurface.sumInr T U p) = l₃ p)
  (hl : ∀ p : ((S.union T).union U).points, l' ⟨(assocDiffeo S T U).1 p,
    ((assocDiffeo S T U).2.apply_mem_points_iff p).2 p.2⟩ = l p)

/-- **Products of three forms correspond** when the brackets are moved. -/
theorem isPushforward_productForm_assoc (a : Module.Dual ℂ (StateSpace D l₁ m₁))
    (b : Module.Dual ℂ (StateSpace D l₂ m₂)) (d : Module.Dual ℂ (StateSpace D l₃ m₃)) :
    IsPushforward D (assocDiffeo S T U) l l' hl
      (productForm D hl₁₂ hl₃ v (productForm D ha₁ ha₂ u (a ⊗ₜ b) ⊗ₜ d))
      (productForm D hl₁ hl₂₃ (assocSplit v u)
        (a ⊗ₜ productForm D hb₂ hb₃ finSumFinEquiv (b ⊗ₜ d))) := by
  intro w w' h₁ h₂
  rw [productForm_tprod, productForm_tprod, productForm_tprod, productForm_tprod, mul_assoc]
  refine congrArg₂ (· * ·) (congrArg a (congrArg _ (funext fun i => ?_)))
    (congrArg₂ (· * ·) (congrArg b (congrArg _ (funext fun i => ?_)))
      (congrArg d (congrArg _ (funext fun i => ?_))))
  · rcases i with p | k
    · exact eq_of_heq ((heq_moduleCast _ _).symm.trans ((heq_moduleCast _ _).trans
        ((heq_of_eq (h₁ (MarkedSurface.sumInl _ _ (MarkedSurface.sumInl _ _ p)))).trans
          ((heq_moduleCast _ _).trans (heq_moduleCast _ _)))))
    · exact h₂ _
  · rcases i with p | k
    · exact eq_of_heq ((heq_moduleCast _ _).symm.trans ((heq_moduleCast _ _).symm.trans
        ((heq_moduleCast _ _).trans
          ((heq_of_eq (h₁ (MarkedSurface.sumInl _ _ (MarkedSurface.sumInr _ _ p)))).trans
            ((heq_moduleCast _ _).trans (heq_moduleCast _ _))))))
    · show w' (.inr (assocSplit v u (.inr (Fin.castAdd m₃ k)))) = _
      rw [assocSplit_castAdd]
      exact h₂ _
  · rcases i with p | k
    · exact eq_of_heq ((heq_moduleCast _ _).symm.trans ((heq_moduleCast _ _).symm.trans
        ((heq_moduleCast _ _).trans
          ((heq_of_eq (h₁ (MarkedSurface.sumInr _ _ p))).trans (heq_moduleCast _ _)))))
    · show w' (.inr (assocSplit v u (.inr (Fin.natAdd m₂ k)))) = _
      rw [assocSplit_natAdd]
      exact h₂ _

include h in
/-- **The products of three sections correspond** at a curve and at its image with the brackets
moved. -/
theorem isPushforward_sectionProduct_assoc (Φ : flatSections D l₁) (Ψ : flatSections D l₂)
    (Θ : flatSections D l₃) :
    IsPushforward D (assocDiffeo S T U) l l' hl
      ((sectionProduct hl₁₂ hl₃ (sectionProduct ha₁ ha₂ (Φ ⊗ₜ Ψ) ⊗ₜ Θ)).1 n c)
      ((sectionProduct hl₁ hl₂₃ (Φ ⊗ₜ sectionProduct hb₂ hb₃ (Ψ ⊗ₜ Θ))).1 n c') := by
  obtain ⟨k, k₃, v, hv⟩ := exists_isSplit c
  obtain ⟨k₁, k₂, u, hu⟩ := exists_isSplit hv.left
  obtain ⟨hv', hu'⟩ := IsSplit.assoc hu h
  rw [sectionProduct_apply _ _ hv, sectionProduct_apply _ _ hv']
  simp only [splitValue, LinearMap.comp_apply, TensorProduct.map_tmul]
  simp only [sectionForm_apply (hv.left), sectionForm_apply (hv'.right)]
  rw [sectionProduct_apply _ _ hu, sectionProduct_apply _ _ hu']
  simp only [splitValue, LinearMap.comp_apply, TensorProduct.map_tmul]
  rw [sectionForm_assoc_left hu h hv', sectionForm_assoc_middle hu h hv' hu',
    sectionForm_assoc_right (u := u) h hv' hu']
  exact isPushforward_productForm_assoc hl₁₂ hl₃ ha₁ ha₂ hl₁ hl₂₃ hb₂ hb₃ hl _ _ _

end LevelVacua

end
