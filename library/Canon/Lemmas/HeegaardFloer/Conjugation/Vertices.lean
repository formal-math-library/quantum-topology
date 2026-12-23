/-
The conjugate pairs of a vertex.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.Matching
import Canon.Lemmas.HeegaardFloer.Conjugation.SymmetricProduct

/-!
# Conjugate vertices

Conjugation of diagrams with paths is symmetric, and two conjugates of one vertex are transports
of one another along the identity of the manifold: the identification of their surfaces is a
composite of two antiholomorphic maps, so a biholomorphism, and it carries the one path to the
other.

## Main results

* `FloerAnalysis.FloerVertex.IsConjugate.symm`: symmetry.
* `FloerAnalysis.FloerVertex.IsConjugate.conjugationIso_comp`: the map `η` back is the inverse.
* `FloerAnalysis.FloerVertex.IsConjugate.isTransport`: two conjugates differ by a transport.
-/

open scoped Manifold ContDiff
open HeegaardFloer

noncomputable section

namespace HeegaardFloer.IsAntiholomorphic

variable {S S' S'' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S'] [TopologicalSpace S''] [ChartedSpace ℂ S''] {h : S → S'} {k : S' → S''}

/-- Two antiholomorphic maps compose to a holomorphic one. -/
theorem mdifferentiable_comp (hk : IsAntiholomorphic k) (hh : IsAntiholomorphic h) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (k ∘ h) := fun p => by
  have hhd := hh.1.mdifferentiableAt (x := p) (by simp)
  have hkd := hk.1.mdifferentiableAt (x := h p) (by simp)
  obtain ⟨A, hA⟩ : ∃ A : ℂ →L[ℝ] ℂ, A = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k (h p) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℂ →L[ℝ] ℂ, B = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h p := ⟨_, rfl⟩
  have hA' : ∀ w, A (Complex.I * w) = -(Complex.I * A w) := fun w => by rw [hA]; exact hk.2 (h p) w
  have hB' : ∀ w, B (Complex.I * w) = -(Complex.I * B w) := fun w => by rw [hB]; exact hh.2 p w
  have e : (A.comp B) Complex.I = Complex.I • (A.comp B) 1 := by
    have := hB' 1
    rw [mul_one] at this
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, this, map_neg, hA',
      neg_neg, smul_eq_mul]
  have hc := hkd.hasMFDerivAt.comp p hhd.hasMFDerivAt
  have hf : HasFDerivAt (writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) p (k ∘ h)) (A.comp B)
      (extChartAt 𝓘(ℝ, ℂ) p p) := by
    have h₂ : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) p (k ∘ h)) (A.comp B)
        (Set.range 𝓘(ℝ, ℂ)) (extChartAt 𝓘(ℝ, ℂ) p p) := by rw [hA, hB]; exact hc.2
    rw [ModelWithCorners.Boundaryless.range_eq_univ] at h₂
    exact hasFDerivWithinAt_univ.1 h₂
  rw [mdifferentiableAt_iff]
  exact ⟨(hkd.comp p hhd).continuousAt,
    (hf.complexOfReal_hasFDerivAt e).differentiableAt.differentiableWithinAt⟩

end HeegaardFloer.IsAntiholomorphic

namespace FloerAnalysis

section Paths

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {n n' : ℕ}
  {h : S → S'}

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] [ChartedSpace ℂ S]
  [ChartedSpace ℂ S'] in
/-- There is only one map of symmetric products along which tuples are carried. -/
theorem eq_of_forall_carries {F G : SymmetricProductSpace S n → SymmetricProductSpace S' n'}
    (hF : ∀ x, Carries h x (F x)) (hG : ∀ x, Carries h x (G x)) : F = G :=
  funext fun x => Carries.unique (hF x) (hG x)

/-- An antiholomorphic identification of surfaces gives a diffeomorphism of symmetric products
that carries each tuple to its image, also when only the numbers of entries are equal. -/
theorem exists_diffeomorph_carries {h : S ≃ₜ S'} (hh : Conjugation.IsAntiBiholomorphic h)
    (e : n' = n) :
    ∃ F : SymmetricProductSpace S n ≃ₘ^∞⟮𝓘(ℝ, Fin n → ℂ), 𝓘(ℝ, Fin n' → ℂ)⟯
        SymmetricProductSpace S' n',
      ∀ x, Carries h x (F x) := by
  subst e
  exact ⟨Conjugation.symDiffeomorph hh n', fun x =>
    (Conjugation.carries_iff_eq h x _).2 (Conjugation.symDiffeomorph_apply hh x).symm⟩

end Paths

namespace FloerVertex.IsConjugate

variable {X : BasedThreeManifold} {f : Flavour}
  {s s' s'' : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {n : FloerVertex X f s} {n' : FloerVertex X f s'}
  {h : n.diagram.Surface ≃ₜ n'.diagram.Surface}

/-- At conjugate vertices the map of symmetric products is a diffeomorphism that turns the path
into the conjugate one. -/
theorem exists_diffeomorph (hc : n.IsConjugate n' h) :
    ∃ F : n.diagram.SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ),
        𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ)⟯ n'.diagram.SymProduct,
      (∀ x, Carries h x (F x)) ∧ ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x v,
        mfderiv 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ)
            𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ) F x (n.path r x v) =
          -n'.path (1 - r) (F x) (mfderiv 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ)
            𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ) F x v) := by
  obtain ⟨F, hF⟩ := exists_diffeomorph_carries
    (Conjugation.IsAntiBiholomorphic.mk hc.1.2.2.2.2.1 fun p => (hc.1.bijective_mfderiv p).1)
    (show n'.diagram.genus + 1 - 1 = n.diagram.genus + 1 - 1 by rw [hc.1.1])
  obtain ⟨G, hG, hJ⟩ := hc.2
  obtain rfl : G = F := eq_of_forall_carries hG hF
  exact ⟨F, hF, hJ⟩

/-- Conjugation of vertices is symmetric. -/
protected theorem symm (hc : n.IsConjugate n' h) : n'.IsConjugate n h.symm := by
  obtain ⟨F, hF, hJ⟩ := hc.exists_diffeomorph
  refine ⟨hc.1.symm, F.symm, fun y => ?_, fun r hr y v => ?_⟩
  · have e := (hF (F.symm y)).symm
    rwa [show F (F.symm y) = y from F.apply_symm_apply y] at e
  · set x := F.symm y with hx
    have hy : F x = y := F.apply_symm_apply y
    have hr' : 1 - r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hd : ∀ w, mfderiv 𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ)
        𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) F.symm y
          (mfderiv 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ)
            𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ) F x w) = w := fun w => by
      have hcomp := mfderiv_comp x (F.symm.mdifferentiable (by simp) (F x))
        (F.mdifferentiable (by simp) x)
      rw [show (⇑F.symm ∘ ⇑F) = id from funext F.symm_apply_apply, mfderiv_id, hy] at hcomp
      exact (DFunLike.congr_fun hcomp w).symm
    have hd' : mfderiv 𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ)
        𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ) F x
          (mfderiv 𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ)
            𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) F.symm y v) = v := by
      have hcomp := mfderiv_comp (g := ⇑F) (f := ⇑F.symm) y (F.mdifferentiable (by simp) x)
        (F.symm.mdifferentiable (by simp) y)
      rw [show (⇑F ∘ ⇑F.symm) = id from funext F.apply_symm_apply, mfderiv_id] at hcomp
      exact (DFunLike.congr_fun hcomp v).symm
    have key := hJ (1 - r) hr' x (mfderiv 𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ)
            𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) F.symm y v)
    rw [hd', hy, sub_sub_cancel] at key
    have := congrArg (mfderiv 𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ)
      𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ) F.symm y) key
    exact (neg_eq_iff_eq_neg.1 (((hd _).symm.trans this).trans (map_neg _ _)).symm)

/-- The map back along the inverse identification is inverse to `η`. -/
theorem conjugationIso_comp (hc : n.IsConjugate n' h) (hs : SmoothEulerStructure.conj s = s')
    (hs' : SmoothEulerStructure.conj s' = s) :
    n'.conjugationIso n h.symm ∘ₗ n.conjugationIso n' h = LinearMap.id := by
  obtain ⟨e, he, he'⟩ := hc.exists_equiv hs hs'
  have hsymm : ∀ y x, Carries h.symm y.1.1 x.1.1 ↔ x = e.symm y := fun y x => by
    refine ⟨fun hyx => ?_, ?_⟩
    · rw [Equiv.eq_symm_apply]
      exact ((he x y).1 (by simpa using hyx.symm)).symm
    · rintro rfl
      exact ((he _ y).2 (e.apply_symm_apply y).symm).symm
  rw [he', hc.symm.conjugationIso_eq hs', carryTuples_eq_lmapDomain e.symm hsymm]
  refine (Finsupp.lmapDomain_comp (ZMod 2) (ZMod 2) (Prod.map (⇑e) id)
    (Prod.map (⇑e.symm) id)).symm.trans ?_
  rw [Prod.map_comp_map, Equiv.symm_comp_self, Function.comp_id, Prod.map_id]
  exact Finsupp.lmapDomain_id (ZMod 2) (ZMod 2)

/-- **Two conjugates of one vertex** are transports of one another along the identity of the
manifold. -/
theorem isTransport {n'' : FloerVertex X f s''} {k : n.diagram.Surface ≃ₜ n''.diagram.Surface}
    (hc : n.IsConjugate n' h) (hc' : n.IsConjugate n'' k) :
    IsTransport (Diffeomorph.refl (𝓡 3) X.carrier ∞) n'.diagram n'.path n''.diagram n''.path
      (h.symm.trans k) := by
  obtain ⟨g₁, l₁, u₁, c₁, -, a₁, b₁, z₁⟩ := id hc.1
  obtain ⟨g₂, l₂, u₂, c₂, -, a₂, b₂, z₂⟩ := id hc'.1
  refine ⟨⟨g₂.trans g₁.symm, by rw [Diffeomorph.coe_refl, Set.image_id, l₂, l₁], by rw [Diffeomorph.coe_refl, Set.image_id, u₂, u₁], ?_,
    by simp only [Diffeomorph.coe_refl, Set.image_id]; exact a₁.trans a₂.symm,
    by simp only [Diffeomorph.coe_refl, Set.image_id]; exact b₁.trans b₂.symm,
    (congrArg k (h.injective ((h.apply_symm_apply _).trans z₁.symm))).trans z₂⟩, ?_, ?_, ?_⟩
  · funext q
    exact (congrFun c₂ (h.symm q)).trans (((congrFun c₁ (h.symm q)).symm).trans
      (congrArg n'.diagram.inclusion (h.apply_symm_apply q)))
  · exact hc'.1.2.2.2.2.1.mdifferentiable_comp hc.1.isAntiholomorphic_symm
  · exact hc.1.2.2.2.2.1.mdifferentiable_comp hc'.1.isAntiholomorphic_symm
  · obtain ⟨G, hG, hGJ⟩ := hc.symm.exists_diffeomorph
    obtain ⟨K, hK, hKJ⟩ := hc'.exists_diffeomorph
    refine ⟨K ∘ G, fun y => ?_, fun r hr y v => ?_⟩
    · obtain ⟨p, σ, rfl, hσ⟩ := hG y
      obtain ⟨q, τ, hq, hτ⟩ := hK (G (SymmetricProductSpace.mk p))
      obtain ⟨π, hπ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hq.trans hσ.symm)
      refine ⟨p, τ.trans (π.symm.trans σ), rfl, ?_⟩
      rw [Function.comp_apply, ← hτ]
      refine congrArg SymmetricProductSpace.mk (funext fun i => ?_)
      have := congrFun hπ (π.symm (τ i))
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
      simp [this]
    · have hr' : 1 - r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
      rw [mfderiv_comp y (K.mdifferentiable (by simp) (G y)) (G.mdifferentiable (by simp) y)]
      simp only [ContinuousLinearMap.comp_apply, Function.comp_apply]
      rw [hGJ r hr y v, map_neg, hKJ (1 - r) hr', sub_sub_cancel, neg_neg]

end FloerVertex.IsConjugate

end FloerAnalysis
