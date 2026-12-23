/-
The circles of a diagram of an integral homology sphere span the homology of the surface.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.TripleClasses
import Canon.Lemmas.FloerTheory.GradingAgreement.DualArcs
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.RealisationHomology
import Canon.Lemmas.FloerTheory.NegativeDefinite.Wind.Proofs.SquarePeriodic
import Canon.Lemmas.FloerAnalysis.CLS.TriangleFromArcs
import Canon.Manifold3.HomologySphere

/-!
# Systems of an integral homology sphere

The intersection matrix of the two systems of a diagram of an integral homology sphere has
determinant `±1`.  So every integral functional on the classes of maps of the surface to the
circle is that of an integral combination of the circles of the two systems, the tori of the
systems meet, and any three corners of a triple with such a pair are those of a class of
triangles.

## Main results

* `FloerTheory.InvolutiveCobordism.isUnit_det_of_isIntegralHomologySphere`: the determinant.
* `FloerTheory.InvolutiveCobordism.exists_circleSum_add_eq`: the combination.
* `FloerTheory.InvolutiveCobordism.exists_mem_tori`: a common point of the tori.
* `FloerTheory.InvolutiveCobordism.nonempty_triangleClass`: the class of triangles.
-/

open scoped Manifold ContDiff Matrix
open Set Function Module Manifold Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily Manifold3
  FloerAnalysis FloerAnalysis.Surgery FloerTheory.AbsoluteGrading Matrix

noncomputable section

namespace FloerTheory.InvolutiveCobordism

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S}

/-- **A complex diagram of an integral homology sphere has unimodular intersection matrix.** -/
theorem isUnit_det_of_isIntegralHomologySphere (ha : IsAttachingFamily a z)
    (hb : IsAttachingFamily b z) (hab : IsTransversePair a b)
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {A B : Set M} {ι : S → M}
    {w : Fin 1 → M}
    (D : IsComplexHeegaardDiagram o d 1 A B (fun k : Fin (d + 1 - 1) => ι ∘ a k)
      (fun k : Fin (d + 1 - 1) => ι ∘ b k) w ι)
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    IsUnit (Matrix.of fun i j => algebraicIntersection (a i) (b j)).det := by
  have h : IsHeegaardDiagram d A B (fun k => ι ∘ a k) (fun k => ι ∘ b k) :=
    D.isPointed.isHeegaardDiagram
  have : ConnectedSpace M := h.isHeegaardSplitting.connectedSpace
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨y⟩ : Nonempty M := ConnectedSpace.toNonempty
  rw [Int.isUnit_iff_natAbs_eq, ← GradingAgreement.natCard_abelianization_eq_natAbs_det h
    D.complexStructure.isEmbedding D.complexStructure.range_eq ha hb hab (fun i => rfl)
    (fun i => rfl) y]
  have := hM.2.2.2.2.2
  have : Subsingleton (Abelianization (FundamentalGroup M y)) :=
    ((Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv y).toEquiv
      |>.symm.trans Additive.toMul).symm.subsingleton
  exact Nat.card_unique

omit [RiemannSurface S] in
/-- **The tori of two systems with nondegenerate intersection matrix meet.** -/
theorem exists_mem_tori (hdet : (Matrix.of fun i j => algebraicIntersection (a i) (b j)).det ≠ 0) :
    ∃ p : Fin d → S,
      SymmetricProductSpace.mk p ∈ torus (range ∘ a) ∩ torus (range ∘ b) := by
  classical
  rw [Matrix.det_apply] at hdet
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  have hmeet : ∀ j, ∃ q, q ∈ range (a (σ j)) ∧ q ∈ range (b j) := fun j => by
    by_contra h
    push Not at h
    exact hσ (by
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by
        simpa using AbsoluteGrading.algebraicIntersection_eq_zero_of_disjoint
          (disjoint_left.2 fun q hq hq' => h q hq hq')), smul_zero])
  choose p hpa hpb using hmeet
  exact ⟨p, ⟨fun i => p (σ.symm i), fun i => by simpa using hpa (σ.symm i),
    (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ, funext fun k => by simp⟩⟩, ⟨p, hpb, rfl⟩⟩

variable [CompactSpace S]

/-- **Every integral functional is an integral combination of the circles** of two systems with
unimodular intersection matrix. -/
theorem exists_circleSum_add_eq (hS : _root_.Surface.IsOfType S d 0 0)
    (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z) (hab : IsTransversePair a b)
    (hdet : IsUnit (Matrix.of fun i j => algebraicIntersection (a i) (b j)).det)
    (φ : H1 S →ₗ[ℤ] ℤ) :
    ∃ ja jb : Fin d → ℤ, circleSum a ha.isCurveFamily.continuous ja +
      circleSum b hb.isCurveFamily.continuous jb = φ := by
  classical
  set M : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j => algebraicIntersection (a i) (b j)
  obtain ⟨hfin, -, hrk⟩ := hS.finrank_H1
  obtain ⟨hfd, hle⟩ := NegativeDefinite.finrank_hom_rat_le (G := H1 S)
  have hli := NegativeDefinite.linearIndependent_circleClass_sum ha hb hab hdet.ne_zero
  have htop : Submodule.span ℚ (range (Sum.elim (fun i => circleClass ℚ (circleMap (ha.1 i)))
      fun i => circleClass ℚ (circleMap (hb.1 i)))) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    rw [finrank_span_eq_card hli, Fintype.card_sum, Fintype.card_fin]
    have := hrk rfl
    omega
  set Φ : H1 S →ₗ[ℤ] ℚ := (Int.castAddHom ℚ).toIntLinearMap ∘ₗ φ
  obtain ⟨r, hr⟩ :=
    (Submodule.mem_span_range_iff_exists_fun ℚ).1 (htop.symm ▸ (Submodule.mem_top (x := Φ)))
  choose ua hua hua0 using fun i => exists_isDualClass (ha.1 i)
  choose ub hub hub0 using fun i => exists_isDualClass (hb.1 i)
  have hba := GradingAgreement.isTransversePair_comm hab
  set jb : Fin d → ℤ := M⁻¹ *ᵥ fun i => φ (ua i)
  set ja : Fin d → ℤ := (fun i => -φ (ub i)) ᵥ* M⁻¹
  have hjb : M *ᵥ jb = fun i => φ (ua i) := by
    simp [jb, mulVec_mulVec, mul_nonsing_inv M hdet]
  have hja : ja ᵥ* M = fun i => -φ (ub i) := by
    simp [ja, vecMul_vecMul, nonsing_inv_mul M hdet]
  have hdetQ : (M.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
    rw [show M.map (Int.cast : ℤ → ℚ) = (Int.castRingHom ℚ).mapMatrix M from rfl,
      ← RingHom.map_det]
    exact Int.cast_ne_zero.2 hdet.ne_zero
  -- the coefficients at the circles of the second system
  have hb' : ∀ j, r (Sum.inr j) = (jb j : ℚ) := fun j => sub_eq_zero.1 <| congrFun
    (eq_zero_of_mulVec_eq_zero hdetQ (v := fun j => r (Sum.inr j) - (jb j : ℚ)) <|
      funext fun i => by
      have h := LinearMap.congr_fun hr (ua i)
      have h' := congrArg (Int.cast : ℤ → ℚ) (congrFun hjb i)
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, LinearMap.add_apply,
        LinearMap.sum_apply, LinearMap.smul_apply, circleClass_apply,
        NegativeDefinite.degree_dual_system ha (hua i) (hua0 i), hua i _ (hb.1 _) (hab i _),
        Int.cast_zero, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add] at h
      simp only [mulVec, dotProduct, M, Matrix.of_apply, Int.cast_sum, Int.cast_mul] at h'
      simp only [mulVec, dotProduct, M, Matrix.map_apply, Matrix.of_apply, Pi.zero_apply, mul_sub,
        Finset.sum_sub_distrib]
      rw [h', sub_eq_zero]
      exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h) j
  have ha' : ∀ j, r (Sum.inl j) = (ja j : ℚ) := fun j => sub_eq_zero.1 <| congrFun
    (eq_zero_of_vecMul_eq_zero hdetQ (v := fun j => r (Sum.inl j) - (ja j : ℚ)) <|
      funext fun i => by
      have h := LinearMap.congr_fun hr (ub i)
      have h' := congrArg (Int.cast : ℤ → ℚ) (congrFun hja i)
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, LinearMap.add_apply,
        LinearMap.sum_apply, LinearMap.smul_apply, circleClass_apply,
        NegativeDefinite.degree_dual_system hb (hub i) (hub0 i), hub i _ (ha.1 _) (hba i _),
        algebraicIntersection_swap (a _) (b i), Int.cast_zero, Int.cast_neg, smul_eq_mul, mul_zero,
        Finset.sum_const_zero, add_zero, mul_neg, Finset.sum_neg_distrib] at h
      simp only [vecMul, dotProduct, M, Matrix.of_apply, Int.cast_sum, Int.cast_mul,
        Int.cast_neg] at h'
      simp only [vecMul, dotProduct, M, Matrix.map_apply, Matrix.of_apply, Pi.zero_apply, sub_mul,
        Finset.sum_sub_distrib]
      rw [h', sub_eq_zero]
      exact neg_eq_iff_eq_neg.1 h) j
  refine ⟨ja, jb, LinearMap.ext fun u => ?_⟩
  have h := LinearMap.congr_fun hr u
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ha', hb', LinearMap.add_apply,
    sum_smul_circleClass_apply] at h
  rw [LinearMap.add_apply]
  simp only [Φ, LinearMap.coe_comp, Function.comp_apply, AddMonoidHom.coe_toIntLinearMap,
    Int.coe_castAddHom] at h
  exact_mod_cast h

/-- **A class of triangles through any three corners** of a triple whose first two systems have
unimodular intersection matrix. -/
theorem nonempty_triangleClass [Nonempty S] (hd : 2 ≤ d) (hT : IsPointedTriple a b c z)
    (hdet : IsUnit (Matrix.of fun i j => algebraicIntersection (a i) (b j)).det)
    {x θ y : SymmetricProductSpace S d} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hθ : θ ∈ torus (range ∘ b) ∩ torus (range ∘ c))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ c)) :
    Nonempty (TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y) := by
  obtain ⟨hS, ha, hb, hc, hab, -⟩ := id hT
  have := hS.connectedSpace
  have : LocallyPathConnectedSpace S := ChartedSpace.locallyPathConnectedSpace ℂ S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hca := ha.isCurveFamily.continuous
  have hcb := hb.isCurveFamily.continuous
  obtain ⟨sc, ec, sa, ea, sb, eb, h₁, h₂, h₃, h₄, h₅, h₆, hsum⟩ :=
    GradingAgreement.exists_angles_triple (a := c) (b := a) (c := b) hc.isCurveFamily.continuous
      hca hcb (fun γ => by
        obtain ⟨n, m, hnm⟩ := exists_circleSum_add_eq hS ha hb hab hdet (degree γ)
        refine ⟨n, m, fun u => ?_⟩
        have h := LinearMap.congr_fun hnm (cls u)
        rw [LinearMap.add_apply, circleSum_cls, circleSum_cls, degree_cls] at h
        exact h.symm)
      ⟨hy.2, hy.1⟩ hx ⟨hθ.2, hθ.1⟩
  obtain ⟨ψ, -⟩ := exists_triangleClass_of_arcs hS (Or.inl hd) ha.isCurveFamily hb.isCurveFamily
    hc.isCurveFamily (sa := sa) (ea := ea) (sb := sb) (eb := eb) (sc := sc) (ec := ec) h₅ h₆ h₁ h₂
    h₃ h₄ fun u Ha Hb Hc la lb lc => by
      have := hsum u Hc Ha Hb lc la lb
      linarith
  exact ⟨ψ⟩

end FloerTheory.InvolutiveCobordism

end
