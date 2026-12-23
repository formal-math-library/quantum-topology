/-
The parts of the holonomy manifold exist and make up the quotient by the based loops.
-/
import Canon.Geometry.Manifold.LoopGroup.HolonomyParts
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondencePieces
import Canon.Lemmas.Geometry.Manifold.LoopGroup.CorrespondenceQuotient

/-!
# Existence of the parts

* `LieGroup.HolonomyParts.exists_of_isProperMap`: a loop group space with proper moment map has
  parts, compact, whose disjoint sum is the quotient by the based loops, each quasi-Hamiltonian
  for its one induced two-form.
-/

open Set Function
open scoped Manifold ContDiff

universe v

noncomputable section

namespace LieGroup

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G]
  [T2Space G] [ConnectedSpace G] {s : ℝ} [Fact (1 / 2 < s)] {m : OrthogonalStructure 𝓘(ℝ, E) G}

/-- A loop group space with proper moment map has parts, compact, each quasi-Hamiltonian
for its one induced form, and the quotient by the based loops is their disjoint sum. -/
theorem HolonomyParts.exists_of_isProperMap (hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    (N : HamiltonianLoopSpace.{v} m s) (hproper : IsProperMap N.momentMap) :
    ∃ (P : HolonomyParts N) (e : HolonomyQuotient E G s N.carrier ≃ₜ Σ d, P.part d),
      ∀ d, (∀ x hx, e (Quotient.mk _ x) = ⟨d, P.proj d ⟨x, hx⟩⟩) ∧
        CompactSpace (P.part d) ∧
        ∃ τ : (p : P.part d) → TangentSpace (𝓡 d) p [⋀^Fin 2]→L[ℝ] ℝ,
          P.IsInducedForm d τ ∧ (∀ τ', P.IsInducedForm d τ' → τ' = τ) ∧
            IsQuasiHamiltonian (𝓡 d) m τ (P.momentMap d) := by
  obtain ⟨-, -, hcpt, hT2, act, Φ, U, hcompat, hΦ, hopen, hdisj, hcov, hpiece⟩ :=
    N.isHamiltonian.exists_holonomyManifold hm hproper
  choose V a₁ a₂ ch mf q τ hV hval hG hqv hH hp hc hQ hM huniq using hpiece
  have hV' : ∀ (d : ℕ) (γ : SobolevLoop E G s), ∀ x ∈ V d, γ • x ∈ V d := fun d γ x hx =>
    hval d γ ⟨x, hx⟩ ▸ (γ • (⟨x, hx⟩ : V d)).2
  obtain rfl : a₁ = fun d => (N.restrict (V d) (hV' d)).mulAction :=
    funext fun d => MulAction.ext (funext fun γ => funext fun x => Subtype.ext (hval d γ x))
  have hVdisj : Pairwise (Function.onFun Disjoint V) := fun d d' h => by
    refine disjoint_iff.2 (eq_bot_iff.2 fun x hx => ?_)
    exact absurd ((hV d' x).1 hx.2) (Set.disjoint_left.1 (hdisj h) ((hV d x).1 hx.1))
  have hVtop : (⨆ d, V d) = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨d, hd⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ (Quotient.mk _ x) :
      (Quotient.mk _ x : HolonomyQuotient E G s N.carrier) ∈ ⋃ d, U d)
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨d, (hV d x).2 hd⟩
  let P : HolonomyParts N :=
    { part := fun d => U d
      momentMap := fun d p => Φ p
      preimage := V
      smul_mem := hV'
      proj := q
      pairwise_disjoint := hVdisj
      iSup_eq_top := hVtop
      isHolonomyManifold := hM }
  let g : (Σ d, U d) → HolonomyQuotient E G s N.carrier := fun p => p.2.1
  have hgbij : Bijective g := by
    refine ⟨fun ⟨d, p, hp⟩ ⟨d', p', hp'⟩ h => ?_, fun y => ?_⟩
    · obtain rfl : p = p' := h
      obtain rfl : d = d' := by
        by_contra hne
        exact Set.disjoint_left.1 (hdisj hne) hp hp'
      rfl
    · obtain ⟨d, hd⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ y : y ∈ ⋃ d, U d)
      exact ⟨⟨d, y, hd⟩, rfl⟩
  have hgcont : Continuous g := continuous_sigma fun d => continuous_subtype_val
  have hgopen : IsOpenMap g := isOpenMap_sigma.2 fun d => (hopen d).isOpenMap_subtype_val
  let e : (Σ d, U d) ≃ₜ HolonomyQuotient E G s N.carrier :=
    (Equiv.ofBijective g hgbij).toHomeomorphOfContinuousOpen hgcont hgopen
  refine ⟨P, e.symm, fun d => ⟨fun x hx => ?_, hc d, τ d, (huniq d (τ d)).2 rfl,
    fun τ' h => (huniq d τ').1 h, hQ d⟩⟩
  rw [Homeomorph.symm_apply_eq]
  exact (hqv d ⟨x, hx⟩).symm

end LieGroup
