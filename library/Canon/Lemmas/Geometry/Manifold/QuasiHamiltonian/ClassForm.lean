import Canon.Geometry.Manifold.QuasiHamiltonian.FusionProduct
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ClassExamples
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ConjugacyClassSpace

/-!
# The two-form of a conjugacy class

The inclusion of a conjugacy class of a compact Lie group is the moment map of exactly one
quasi-Hamiltonian structure.  Its two-form is the one with the values of
`LieGroup.OrthogonalStructure.IsConjugacyClassForm`, which for a map into the class describes the
pullback of that form.

## Main results

* `LieGroup.exists_isConjugacyClassForm_iff`.
-/

open Function Manifold
open scoped Manifold ContDiff

universe u v w

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G]

/-- **The two-form of a conjugacy class.**  A conjugacy class of a compact Lie group with an
invariant inner product is an embedded submanifold and carries exactly one two-form that makes it
a quasi-Hamiltonian space with the inclusion as moment map.  For a map `g` from a manifold into
the class, the two-forms with the property `IsConjugacyClassForm` are the pullback by `g` of this
form and no other. -/
theorem exists_isConjugacyClassForm_iff (m : OrthogonalStructure I G)
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) (c : G) :
    letI : MulAction G (MulAction.orbit (ConjAct G) c) :=
      MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
    ∃ (n : ℕ) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) (MulAction.orbit (ConjAct G) c))
      (_ : IsManifold (𝓡 n) ∞ (MulAction.orbit (ConjAct G) c))
      (σ : (p : MulAction.orbit (ConjAct G) c) → TangentSpace (𝓡 n) p [⋀^Fin 2]→L[ℝ] ℝ),
      IsEmbeddedSubmanifold (𝓡 n) I (Subtype.val : MulAction.orbit (ConjAct G) c → G) ∧
      (∀ σ', IsQuasiHamiltonian (𝓡 n) m σ' Subtype.val ↔ σ' = σ) ∧
      ∀ {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
        (J : ModelWithCorners ℝ F K) [TopologicalSpace M] [ChartedSpace K M]
        (g : M → MulAction.orbit (ConjAct G) c), MDifferentiable J (𝓡 n) g →
        ∀ τ, m.IsConjugacyClassForm J (fun x => (g x : G)) τ ↔ τ = pullback J (𝓡 n) g σ := by
  let act : MulAction G (MulAction.orbit (ConjAct G) c) :=
    MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
  let _ : SMul G (MulAction.orbit (ConjAct G) c) := act.toSemigroupAction.toSMul
  obtain ⟨n, hch, hman, hemb, hsurj, σ, hσ, huniq, hq⟩ :=
    exists_isQuasiHamiltonian_conjugacyClass m hm c
  refine ⟨n, hch, hman, σ, hemb, fun σ' => ⟨fun h => huniq σ' fun p ξ η =>
    h.apply_generatingVectorField_pair p ξ η, fun h => h ▸ hq⟩, ?_⟩
  intro F K M _ _ _ J _ _ g hg τ
  have hval := hemb.contMDiff.mdifferentiable (n := ∞) (by simp)
  have hact := hq.contMDiffSMul
  have hgen (p : MulAction.orbit (ConjAct G) c) (ζ : GroupLieAlgebra I G) :
      mfderiv (𝓡 n) I Subtype.val p (generatingVectorField I (𝓡 n) ζ p) =
        mfderiv I I (fun h : G => h * p.1 * h⁻¹) 1 ζ := by
    have hp : MDifferentiableAt I (𝓡 n) (fun h : G => h • p) 1 :=
      ((contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable
        (n := ∞) (by simp)) 1
    have hc := mfderiv_comp_apply (g := (Subtype.val : MulAction.orbit (ConjAct G) c → G))
      (f := fun h : G => h • p) 1 (hval _) hp ζ
    rw [show (1 : G) • p = p from one_smul G p] at hc
    exact hc.symm
  have hcomp (x : M) (v : TangentSpace J x) : mfderiv J I (fun x => (g x : G)) x v =
      mfderiv (𝓡 n) I Subtype.val (g x) (mfderiv J (𝓡 n) g x v) :=
    mfderiv_comp_apply x (hval _) (hg x) v
  have hpull (x : M) (v w : TangentSpace J x) : pullback J (𝓡 n) g σ x ![v, w] =
      σ (g x) ![mfderiv J (𝓡 n) g x v, mfderiv J (𝓡 n) g x w] := by
    rw [pullback_apply]
    exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
  constructor
  · refine fun h => eq_of_toBilin_eq fun x v w => ?_
    obtain ⟨ξ, hξ⟩ := hsurj (g x) (mfderiv J (𝓡 n) g x v)
    obtain ⟨η, hη⟩ := hsurj (g x) (mfderiv J (𝓡 n) g x w)
    rw [ContinuousAlternatingMap.toBilin_apply, ContinuousAlternatingMap.toBilin_apply, hpull,
      ← hξ, ← hη, hσ]
    refine h x v w ξ η ?_ ?_
    · rw [hcomp, ← hξ, hgen]
    · rw [hcomp, ← hη, hgen]
  · rintro rfl x v w ξ η hv hw
    have key (u : TangentSpace J x) (ζ : GroupLieAlgebra I G)
        (hu : mfderiv J I (fun x => (g x : G)) x u =
          mfderiv I I (fun h : G => h * (g x : G) * h⁻¹) 1 ζ) :
        mfderiv J (𝓡 n) g x u = generatingVectorField I (𝓡 n) ζ (g x) :=
      hemb.injective_mfderiv (g x) (((hcomp x u).symm.trans hu).trans (hgen (g x) ζ).symm)
    rw [hpull, key v ξ hv, key w η hw, hσ]
    rfl

end LieGroup

end
