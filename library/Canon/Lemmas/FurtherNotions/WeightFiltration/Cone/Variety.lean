import Canon.Lemmas.FurtherTheory.Grassmannian.Jacobian
import Canon.Lemmas.FurtherTheory.Grassmannian.RegularMap
import Canon.Lemmas.FloerAnalysis.SS.MorseSard
import Canon.Lemmas.FurtherNotions.WeightFiltration.TorusQuotient.Basic

/-!
# The smooth projective variety of a cone

A subset `C` of `ℂ^n` without the origin that is stable under scalars is the set of the homogeneous
coordinates of the points of a subset of the projective space `G(1, ℂ^n) × G(0, ℂ^n)`.

## Main definitions

* `FurtherNotions.WeightFiltration.conePoints C`: the points with homogeneous coordinates in `C`.

## Main results

* `FurtherNotions.WeightFiltration.isZariskiClosedPair_conePoints`
* `FurtherNotions.WeightFiltration.isNonsingularPair_conePoints`
-/

open FurtherTheory Module Module.Grassmannian MvPolynomial Topology

namespace FurtherNotions.WeightFiltration

variable {n : ℕ} {C : Set (Fin n → ℂ)}

/-- The set `C` is a cone without its vertex. -/
structure IsPuncturedCone (C : Set (Fin n → ℂ)) : Prop where
  zero_notMem : 0 ∉ C
  smul_mem : ∀ {c : ℂ}, c ≠ 0 → ∀ {x}, x ∈ C → c • x ∈ C

/-- The points of the projective space `G(1, ℂ^n) × G(0, ℂ^n)` with homogeneous coordinates in
`C`. -/
def conePoints (C : Set (Fin n → ℂ)) :
    Set (Grassmannian ℂ (Fin n → ℂ) 1 × Grassmannian ℂ (Fin n → ℂ) 0) :=
  {W | ∀ φ, W.1.IsCoframe φ → homogeneousCoord φ ∈ C}

/-- Homogeneous coordinates are not all zero. -/
theorem homogeneousCoord_ne_zero {W : Grassmannian ℂ (Fin n → ℂ) 1}
    {φ : Fin 1 → Dual ℂ (Fin n → ℂ)} (hφ : W.IsCoframe φ) : homogeneousCoord φ ≠ 0 := by
  intro h
  refine hφ.linearIndependent.ne_zero 0 ((Pi.basisFun ℂ (Fin n)).ext fun j => ?_)
  rw [Pi.basisFun_apply]
  exact congrFun h j

/-- A point has homogeneous coordinates in a cone as soon as this holds for one coframe. -/
theorem mem_conePoints_iff (hC : IsPuncturedCone C)
    {W : Grassmannian ℂ (Fin n → ℂ) 1 × Grassmannian ℂ (Fin n → ℂ) 0}
    {φ : Fin 1 → Dual ℂ (Fin n → ℂ)} (hφ : W.1.IsCoframe φ) :
    W ∈ conePoints C ↔ homogeneousCoord φ ∈ C := by
  refine ⟨fun h => h φ hφ, fun h ψ hψ => ?_⟩
  obtain ⟨c, hc⟩ := exists_homogeneousCoord_eq_smul hφ hψ
  rw [hc]
  refine hC.smul_mem ?_ h
  rintro rfl
  exact homogeneousCoord_ne_zero hψ (by rw [hc, zero_smul])

/-- Every vector but zero is the vector of homogeneous coordinates of a point. -/
theorem exists_homogeneousCoord_eq {x : Fin n → ℂ} (hx : x ≠ 0) :
    ∃ W : Grassmannian ℂ (Fin n → ℂ) 1 × Grassmannian ℂ (Fin n → ℂ) 0,
      W.1.IsCoframe (rowForm fun _ : Fin 1 => x) := by
  have key : ∀ {c : ℕ} (f : Fin c → Fin n → ℂ), LinearIndependent ℂ (rowForm f) →
      ∃ W : Grassmannian ℂ (Fin n → ℂ) c, W.IsCoframe (rowForm f) := fun f hf => by
    rw [rowForm_eq_rowForms] at hf ⊢
    exact exists_isCoframe_rowForms hf
  obtain ⟨W, hW⟩ := key (fun _ : Fin 1 => x) (linearIndependent_unique_iff.2 fun hz => hx (by
    rw [← homogeneousCoord_rowForm fun _ : Fin 1 => x]
    exact funext fun j => LinearMap.congr_fun hz (Pi.single j 1)))
  obtain ⟨W', -⟩ := key (Fin.elim0 : Fin 0 → Fin n → ℂ) linearIndependent_empty_type
  exact ⟨(W, W'), hW⟩

/-- Every vector of a cone is the vector of homogeneous coordinates of a point. -/
theorem exists_mem_conePoints (hC : IsPuncturedCone C) {x : Fin n → ℂ} (hx : x ∈ C) :
    ∃ (s : conePoints C) (φ : Fin 1 → Dual ℂ (Fin n → ℂ)),
      s.1.1.IsCoframe φ ∧ homogeneousCoord φ = x := by
  obtain ⟨W, hW⟩ := exists_homogeneousCoord_eq (ne_of_mem_of_not_mem hx hC.zero_notMem)
  have hx' := homogeneousCoord_rowForm fun _ : Fin 1 => x
  exact ⟨⟨W, (mem_conePoints_iff hC hW).2 (hx'.symm ▸ hx)⟩, _, hW, hx'⟩

/-- The points of an algebraic cone are Zariski closed. -/
theorem isZariskiClosedPair_conePoints (hC : IsPuncturedCone C)
    (h : IsZariskiClosed (insert 0 C)) : IsZariskiClosedPair (conePoints C) := by
  obtain ⟨P, hP⟩ := h
  refine ⟨(rename fun j => Sum.inl fun _ => Pi.single j 1) '' P, fun W φ ψ hφ _ => ?_⟩
  rw [mem_conePoints_iff hC hφ, ← Set.mem_insert_iff.trans (or_iff_right
    (homogeneousCoord_ne_zero hφ)), hP, Set.forall_mem_image]
  simp only [eval_rename]
  rw [show pairCoord φ ψ ∘ (fun j => Sum.inl fun _ => Pi.single j 1) = homogeneousCoord φ from
    funext fun j => (homogeneousCoord_eq_pluckerCoord φ j).symm]

/-- Between finite-dimensional complex spaces the surjective linear maps form an open set. -/
theorem isOpen_setOf_surjective {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] :
    IsOpen {L : E →L[ℂ] F | Function.Surjective L} := by
  let _ := NormedSpace.restrictScalars ℝ ℂ E
  let _ := NormedSpace.restrictScalars ℝ ℂ F
  have : FiniteDimensional ℝ F := FiniteDimensional.trans ℝ ℂ F
  exact FloerAnalysis.MorseSard.isOpen_setOf_surjective.preimage
    (ContinuousLinearMap.restrictScalarsL ℂ E F ℝ ℝ).continuous

/-- The empty family is a coframe of the whole space. -/
theorem isCoframe_fin_zero (W : Grassmannian ℂ (Fin n → ℂ) 0) (ψ : Fin 0 → Dual ℂ (Fin n → ℂ)) :
    W.IsCoframe ψ := by
  obtain ⟨φ, hφ⟩ := exists_isCoframe W
  rwa [Subsingleton.elim ψ φ]

/-- The coframes of the points of a cone are its members. -/
theorem mem_coframeSpace_conePoints_iff (hC : IsPuncturedCone C) (A : Fin 1 ⊕ Fin 0 → Fin n → ℂ) :
    A ∈ coframeSpace (conePoints C) ↔ A (Sum.inl 0) ∈ C := by
  have hrow : homogeneousCoord (rowForm (A ∘ Sum.inl)) = A (Sum.inl 0) :=
    homogeneousCoord_rowForm _
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨W, hW, h₁, -⟩
    exact hrow ▸ hW _ h₁
  · obtain ⟨W, hW⟩ := exists_homogeneousCoord_eq (ne_of_mem_of_not_mem h hC.zero_notMem)
    have hA : (fun _ : Fin 1 => A (Sum.inl 0)) = A ∘ Sum.inl := funext fun i => by
      rw [Subsingleton.elim i 0, Function.comp_apply]
    rw [hA] at hW
    exact ⟨W, (mem_conePoints_iff hC hW).2 (hrow.symm ▸ h), hW, isCoframe_fin_zero _ _⟩

/-- If a cone is a complex submanifold, then the variety of its points is nonsingular. -/
theorem isNonsingularPair_conePoints (hC : IsPuncturedCone C)
    (h : ∀ x ∈ C, IsSubmanifoldAt C x) : IsNonsingularPair (conePoints C) := by
  intro A hA
  obtain ⟨r, g, hg, hsurj, hmem⟩ := h _ ((mem_coframeSpace_conePoints_iff hC A).1 hA)
  obtain ⟨u, hu, hgu⟩ := hg.contDiffOn le_rfl (by simp)
  obtain ⟨v, hv, hvo, hAv⟩ := mem_nhds_iff.1 (Filter.inter_mem hu hmem)
  have hgv : ContDiffOn ℂ 1 g v := hgu.mono fun x hx => (hv hx).1
  have hO : IsOpen (v ∩ fderiv ℂ g ⁻¹' {L | Function.Surjective L}) :=
    (hgv.continuousOn_fderiv_of_isOpen hvo le_rfl).isOpen_inter_preimage hvo isOpen_setOf_surjective
  let P : (Fin 1 ⊕ Fin 0 → Fin n → ℂ) →L[ℂ] Fin n → ℂ := ContinuousLinearMap.proj (Sum.inl 0)
  refine ⟨P ⁻¹' (v ∩ fderiv ℂ g ⁻¹' {L | Function.Surjective L}), r, g ∘ P,
    hO.preimage P.continuous, ⟨hAv, hsurj⟩, (hgv.comp P.contDiff.contDiffOn fun B hB => hB.1),
    ?_, ?_⟩
  · rintro B ⟨hB, hBs⟩
    have hd : HasFDerivAt (g ∘ P) ((fderiv ℂ g (P B)).comp P) B :=
      (((hgv.contDiffAt (hvo.mem_nhds hB)).differentiableAt one_ne_zero).hasFDerivAt).comp B
        P.hasFDerivAt
    rw [hd.fderiv]
    exact (show Function.Surjective (fderiv ℂ g (P B)) from hBs).comp
      (show Function.Surjective P from fun x => ⟨fun _ => x, rfl⟩)
  · ext B
    rw [Set.mem_inter_iff, mem_coframeSpace_conePoints_iff hC]
    exact ⟨fun hB => ⟨hB.2, (hv hB.2.1).2.1 hB.1⟩, fun hB => ⟨(hv hB.1.1).2.2 hB.2, hB.1⟩⟩

end FurtherNotions.WeightFiltration
