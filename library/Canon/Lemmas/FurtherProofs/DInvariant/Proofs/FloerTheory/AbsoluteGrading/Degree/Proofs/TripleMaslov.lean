import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.TripleClasses
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Classes

/-!
# The signature of a triple of a model

The real classes of the standard and the dual circles identify the space of the vertex function
with the real classes of the surface, form to intersection form, and the space of a frame to the
span of the system that it moves.  So the signature of the triple of the standard system and two
moved ones is minus the Maslov index of the three frames.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.isTripleSignature_iff_frameMaslov`:
  the signature. -/

open Set Function Module Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FiniteTypeFoundations.MoritaCore FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore
  Matrix LinearMap.BilinForm

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {n : ℕ} (M : GradingModel n)

/-- The real class of a real vector. -/
def realClass : (Fin n ⊕ Fin n → ℝ) →ₗ[ℝ] (H1 M.Surface →ₗ[ℤ] ℝ) :=
  Fintype.linearCombination ℝ fun j => circleClass ℝ (M.generatorMap j)

variable {M}

/-- It is bijective. -/
theorem realClass_bijective : Bijective M.realClass := by
  obtain ⟨-, -, -, -, hfin, hdim⟩ := exists_intersectionForm ℝ M.isOfType M.isDualPair
    M.circle_attaching M.dual_attaching
  have hinj : Injective M.realClass := by
    intro a b hab
    obtain ⟨v, hvb, hvc⟩ := M.isDualPair.exists_dual_classes M.circle_attaching M.dual_attaching
    obtain ⟨w, hwc, hwb⟩ :=
      M.isDualPair.symm.exists_dual_classes M.dual_attaching M.circle_attaching
    funext l
    have := LinearMap.congr_fun hab (Sum.elim v w l)
    rcases l with i | i <;>
      simpa [realClass, Fintype.linearCombination_apply, Fintype.sum_sum_type, generatorMap,
        FloerTheory.AbsoluteGrading.circleMap, LinearMap.sum_apply, hvb, hvc, hwb, hwc, apply_ite (Int.cast : ℤ → ℝ)] using this
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
  rw [hdim, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]
  omega

/-- It carries the form to an intersection form. -/
theorem compl₁₂_realClass {Q : LinearMap.BilinForm ℝ (H1 M.Surface →ₗ[ℤ] ℝ)}
    (hQ : IsIntersectionForm ℝ Q) :
    Q.compl₁₂ M.realClass M.realClass = meyerSymplecticForm (Fin n) := by
  have hgen : ∀ j k, Q (circleClass ℝ (M.generatorMap j)) (circleClass ℝ (M.generatorMap k)) =
      (omega (Pi.single j 1) (Pi.single k 1 : Vec n) : ℝ) := by
    intro j k
    have key : ∀ (γ δ : Circle → M.Surface) (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
        (hδ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ),
        FloerTheory.AbsoluteGrading.circleMap hγ = M.generatorMap j → FloerTheory.AbsoluteGrading.circleMap hδ = M.generatorMap k →
        Q (circleClass ℝ (M.generatorMap j)) (circleClass ℝ (M.generatorMap k)) =
          (omega (Pi.single j 1) (Pi.single k 1 : Vec n) : ℝ) := by
      intro γ δ hγ hδ ej ek
      obtain ⟨u, hu, -⟩ := exists_isDualClass hγ
      have h := M.form_spec.1 γ δ hγ hδ u hu
      rw [ej, ek, M.form_generatorMap, Int.cast_inj] at h
      rw [← ej, ← ek, hQ γ δ hγ hδ u hu, ek, h]
    rcases j with i | i <;> rcases k with l | l
    exacts [key _ _ (M.circle_attaching.1 i) (M.circle_attaching.1 l) rfl rfl,
      key _ _ (M.circle_attaching.1 i) (M.dual_attaching.1 l) rfl rfl,
      key _ _ (M.dual_attaching.1 i) (M.circle_attaching.1 l) rfl rfl,
      key _ _ (M.dual_attaching.1 i) (M.dual_attaching.1 l) rfl rfl]
  have hsingle : ∀ j : Fin n ⊕ Fin n, realVec (Pi.single j 1 : Vec n) = Pi.single j 1 := fun j => by
    funext i
    simp [realVec, Pi.single_apply]
  refine LinearMap.BilinForm.ext_basis (Pi.basisFun ℝ (Fin n ⊕ Fin n)) fun j k => ?_
  simp only [Pi.basisFun_apply, LinearMap.compl₁₂_apply, realClass,
    Fintype.linearCombination_apply_single, one_smul, hgen]
  rw [← hsingle, ← hsingle, ← cast_omega]

/-- **The space of a frame** is the span of a system with the classes of the frame. -/
theorem map_frameSpace (φ : wordStabilizer n) {z : M.Surface} {g : Fin n → Circle → M.Surface}
    (hg : IsAttachingFamily g z)
    (h : ∀ i u, degree (FloerTheory.AbsoluteGrading.circleMap (hg.1 i)) u =
      ∑ k, classMatrix (φ : Aut n) k (.inl i) * degree (M.generatorMap k) u) :
    (frameSpace φ).map M.realClass = systemSpan ℝ hg := by
  set A := (realEquiv n φ : (Fin n ⊕ Fin n → ℝ) →ₗ[ℝ] Fin n ⊕ Fin n → ℝ)
  have hm : meridianSpace n =
      Submodule.span ℝ (range fun i => (Pi.single (Sum.inl i) 1 : Fin n ⊕ Fin n → ℝ)) := by
    refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
    · rw [show x = ∑ i, x (.inl i) • (Pi.single (Sum.inl i) 1 : Fin n ⊕ Fin n → ℝ) from by
        ext (j | j)
        · simp [Finset.sum_apply, Pi.single_apply]
        · simp [Finset.sum_apply, hx j]]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩ j
      simp
  rw [frameSpace, hm, Submodule.map_span, Submodule.map_span, systemSpan, ← range_comp,
    ← range_comp]
  refine congrArg _ (congrArg range (funext fun i => LinearMap.ext fun u => ?_))
  simp only [Function.comp_apply, realClass, Fintype.linearCombination_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, circleClass_apply, h, LinearEquiv.coe_coe, realEquiv,
    MonoidHom.comp_apply, Matrix.linearEquivHom_apply, coe_realHom, Matrix.mulVec_single_one,
    Matrix.col_apply, Matrix.map_apply, Int.cast_sum, Int.cast_mul, smul_eq_mul,
    eq_intCast]

variable {s u : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}
  {x y v : SymmetricProductSpace M.Surface n}

/-- **The signature of a triple of a model** with a class of triangles is minus the Maslov index
of its three frames. -/
theorem isTripleSignature_iff_frameMaslov (hs : s ∈ M.fixedGroup) (hu : u ∈ M.fixedGroup)
    (hn : 0 < n) (hT : IsPointedTriple M.circle (M.movedCircle s) (M.movedCircle (u.trans s))
      M.base)
    (ψ : TriangleClass (torus (range ∘ M.circle)) (torus (range ∘ M.movedCircle s))
      (torus (range ∘ M.movedCircle (u.trans s))) x y v) {σ : ℤ} :
    IsTripleSignature M.circle (M.movedCircle s) (M.movedCircle (u.trans s)) M.base σ ↔
      σ = -frameMaslov 1 (M.reading s) (M.reading (u.trans s)) := by
  obtain ⟨Q, hQ, halt, -, hfin, -⟩ := exists_intersectionForm ℝ M.isOfType M.isDualPair
    M.circle_attaching M.dual_attaching
  have hmem : u.trans s ∈ M.fixedGroup :=
    ⟨fun p _ => det_mfderiv_trans_pos (fun q => hs.1 q (mem_univ q))
      (fun q => hu.1 q (mem_univ q)) p, fun p hp => by
      show s (u p) = p
      rw [show u p = p from hu.2 hp, show s p = p from hs.2 hp]⟩
  have hmoved : ∀ {t : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}, t ∈ M.fixedGroup →
      ∀ (hg : IsAttachingFamily (M.movedCircle t)
          M.base) i a, degree (FloerTheory.AbsoluteGrading.circleMap (hg.1 i)) a =
        ∑ k, classMatrix (M.reading t : Aut n) k (.inl i) * degree (M.generatorMap k) a :=
    fun ht _ i a => M.degree_moved _ ht M.generatorMap M.coe_generatorMap (.inl i) a
  have h1 : ∀ i a, degree (FloerTheory.AbsoluteGrading.circleMap (hT.2.1.1 i)) a =
      ∑ k, classMatrix ((1 : wordStabilizer n) : Aut n) k (.inl i) *
        degree (M.generatorMap k) a := fun i a => by
    rw [Subgroup.coe_one, classMatrix_one]
    simp [Matrix.one_apply, generatorMap]
  rw [isTripleSignature_iff_maslov_systemSpan hQ halt hT hn ψ, frameMaslov,
    ← map_frameSpace 1 hT.2.1 h1, ← map_frameSpace (M.reading s) hT.2.2.1 (hmoved hs hT.2.2.1),
    ← map_frameSpace (M.reading (u.trans s)) hT.2.2.2.1 (hmoved hmem hT.2.2.2.1),
    ← maslovIndexB_compl₁₂ Q M.realClass realClass_bijective, compl₁₂_realClass hQ]

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel
