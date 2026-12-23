import Canon.Lemmas.LatticeConjectures.WalkerWang.General.FamilyKernels

/-!
# Contractions of families whose bundles differ at the two ends of an edge

When each dart carries its own strings, with a family at each root, and maps from them to the
bundles of the edges carry these families to those of a network, the contraction by the matrices
of the maps at the tail followed by the adjoints at the head is the operator of the network.

## Main results

* `LatticeConjectures.linkedOperator_eq_networkOperator_of_intertwines`.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB

universe u

namespace LatticeConjectures

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- Equal bundles linked by equal junctions give the matrix of the composite. -/
theorem sum_link_mul_junctionMap {E : Type*} [DecidableEq E] {X : E → T.Obj} {e e' : E}
    (he : e = e') {Z Z' : T.Obj} (f : Z ⟶ X e) (h : X e' ⟶ Z') (x : Junction T Z)
    (x' : Junction T Z') :
    (∑ j : Junction T (X e), ∑ j' : Junction T (X e'),
      (if (⟨e, j⟩ : Σ e, Junction T (X e)) = ⟨e', j'⟩ then (1 : ℂ) else 0) *
        (junctionMap f x j * junctionMap h j' x')) =
      junctionMap (f ≫ eqToHom (congrArg X he) ≫ h) x x' := by
  subst he
  simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, sum_junctionMap_mul_junctionMap, eqToHom_refl,
    Category.id_comp]

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}} (hΓ : Γ.IsTrivalent)
include hΓ

/-- **From strings at the darts to bundles of edges.** If maps `g` carry the families `F` of the
darts to the families `F'` of edge bundles, the contraction of `F` by the matrices of `g` at the
tail followed by the adjoint of `g` at the head is the network of `F'`. -/
theorem linkedOperator_eq_networkOperator_of_intertwines {Z : D → T.Obj} {X : E → T.Obj}
    {K : ∀ r, VertexKernel T (Z r) (Z (Γ.firstLeg b.1 r)) (Z (Γ.secondLeg b.1 r))}
    {K' : BundleKernels Γ b X}
    {H : ∀ e, Junction T (Z (b.1 e)) → Junction T (Z (Γ.flip (b.1 e))) → ℂ}
    (F : ∀ r, SplitFamily (Z r) (Z (Γ.firstLeg b.1 r)) (Z (Γ.secondLeg b.1 r)))
    (F' : ∀ r, SplitFamily (X (Γ.edge r)) (X (Γ.edge (Γ.firstLeg b.1 r)))
      (X (Γ.edge (Γ.secondLeg b.1 r))))
    (g : ∀ d, Z d ⟶ X (Γ.edge d)) (hg : ∀ d, adjointHom (g d) ≫ g d = 𝟙 (X (Γ.edge d)))
    (hK : ∀ r, Γ.IsRoot b.1 r →
      K r = if b.1 (Γ.edge r) = r then (F r).mirror.kernel else (F r).kernel)
    (hK' : ∀ r, Γ.IsRoot b.1 r →
      K' r = if b.1 (Γ.edge r) = r then (F' r).mirror.kernel else (F' r).kernel)
    (hF : ∀ r, Γ.IsRoot b.1 r → ∀ A B, g r ▷ (A ⊗ B) ≫ (F' r).app A B =
      (F r).app A B ≫ (g (Γ.firstLeg b.1 r) ▷ A ⊗ₘ g (Γ.secondLeg b.1 r) ▷ B))
    (hH : ∀ e x x', H e x x' = junctionMap (g (b.1 e) ≫
      eqToHom (congrArg X (Γ.edge_flip_apply (b.1 e)).symm) ≫
        adjointHom (g (Γ.flip (b.1 e)))) x x') :
    linkedOperator Γ b Z K H = networkOperator Γ b X K' := by
  refine (linkedOperator_gauge (Z := fun d => X (Γ.edge d)) hΓ
    (fun d x j => dartMap b d (g d) (adjointHom (g d)) x j) (fun r hr y y' jr j₁ j₂ => ?_)
    fun e x x' => ?_).symm
  · obtain ⟨ho₁, ho₂⟩ := decide_edge_legs hr
    have happ : (F' r).kernel = ((F r).restrict (adjointHom (g r)) (g (Γ.firstLeg b.1 r))
        (g (Γ.secondLeg b.1 r))).kernel := by
      funext a b' c ψ u
      simp only [SplitFamily.kernel, SplitFamily.restrict]
      rw [← hF r hr, ← comp_whiskerRight_assoc, hg, id_whiskerRight, Category.id_comp]
    have h := SplitFamily.kernelEntry_restrict (F r) (adjointHom (g r)) (g (Γ.firstLeg b.1 r))
      (g (Γ.secondLeg b.1 r)) y y' jr j₁ j₂
    rw [← happ] at h
    rw [hK' r hr]
    by_cases ho : b.1 (Γ.edge r) = r
    · simp only [ho, decide_true, Bool.not_true, decide_eq_false_iff_not] at ho₁ ho₂
      rw [if_pos ho, hK r hr, if_pos ho, SplitFamily.kernelEntry_mirror, h]
      simp only [dartMap, if_pos ho, if_neg ho₁, if_neg ho₂, SplitFamily.kernelEntry_mirror,
        junctionMap_adjointHom, star_sum, star_mul', star_star]
    · simp only [ho, decide_false, Bool.not_false, decide_eq_true_iff] at ho₁ ho₂
      rw [if_neg ho, hK r hr, if_neg ho, h]
      simp only [dartMap, if_neg ho, if_pos ho₁, if_pos ho₂]
  · have htail : b.1 (Γ.edge (b.1 e)) = b.1 e := congrArg b.1 (b.2.1 e)
    have hhead : b.1 (Γ.edge (Γ.flip (b.1 e))) ≠ Γ.flip (b.1 e) := by
      rw [Γ.edge_flip_apply, b.2.1 e]
      exact (Γ.flip_ne _).symm
    simp only [dartMap, if_pos htail, if_neg hhead, hH, bundleLink]
    exact (sum_link_mul_junctionMap (Γ.edge_flip_apply (b.1 e)).symm _ _ x x').symm

end LatticeConjectures
