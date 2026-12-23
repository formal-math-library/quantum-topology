import Canon.Lemmas.LatticeConjectures.CraneYetter.ConfigEquiv
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.Network

/-!
# The entries of a network on a dual cellulation

Between two admissible configurations on the graph dual to glued tetrahedra, a network of bundles
is the sum over the junctions on the edges across the triangles of the product over the
tetrahedra; at a tetrahedron the two vertices share the junction on the inner edge, over which
the product of their kernel entries is summed.

## Main definitions

* `LatticeConjectures.DualCellulation.Gluing.vertexKernel`: the kernel at a vertex between the
  bundles of the inner edge and of the two legs in the order of their splitting.

## Main results

* `LatticeConjectures.DualCellulation.Gluing.networkOperator_configEquiv`: the entries.
-/

namespace LatticeConjectures.DualCellulation

open CombinatorialMapB FusionTheory

universe u v w

namespace Gluing

noncomputable section

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {Tet : Type u} {Tri : Type v} {Q : Type w} (G : Gluing Tet Tri Q) [Fintype Tet]
  [DecidableEq Tet]

/-- The dual graph with its branching. -/
abbrev dualBranching : {dir : Tet ⊕ Tri → (Tet × Bool) × Fin 3 // G.dualMap.IsBranching dir} :=
  ⟨G.dualDir, G.dualDir_isBranching⟩

omit [DecidableEq Tet] in
/-- The inner edge is that of the root. -/
theorem edge_root (σ : Tet) (s : Bool) : G.dualMap.edge ((σ, s), 0) = .inl σ :=
  congrArg Prod.fst (G.dartEquiv_inner σ s)

/-- The first leg of a vertex, and the second. -/
theorem legs_root (σ : Tet) (s : Bool) :
    G.dualMap.firstLeg G.dualDir ((σ, s), 0) = ((σ, s), bif s then 2 else 1) ∧
      G.dualMap.secondLeg G.dualDir ((σ, s), 0) = ((σ, s), bif s then 1 else 2) := by
  have h : (G.dualDir (G.dualMap.edge ((σ, s), 0)) = ((σ, s), 0)) ↔ (!s) = true := by
    rw [G.dualDir_eq_iff, G.dartEquiv_inner]
  have hr : ∀ k : Fin 3, G.dualMap.rot ((σ, s), k) = ((σ, s), k + 1) := fun _ => rfl
  unfold CombinatorialMapB.firstLeg CombinatorialMapB.secondLeg
  cases s <;> simp [h, hr]

/-- The edges of the legs of a vertex, in the order of their splitting. -/
theorem edge_legs (σ : Tet) (s : Bool) :
    G.dualMap.edge (G.dualMap.firstLeg G.dualDir ((σ, s), 0)) =
        .inr (G.face σ (statePair (G.pos σ) s).1) ∧
      G.dualMap.edge (G.dualMap.secondLeg G.dualDir ((σ, s), 0)) =
        .inr (G.face σ (statePair (G.pos σ) s).2) := by
  rw [(G.legs_root σ s).1, (G.legs_root σ s).2, statePair_eq]
  exact ⟨congrArg Prod.fst (G.dartEquiv_leg σ s (by cases s <;> decide)),
    congrArg Prod.fst (G.dartEquiv_leg σ s (by cases s <;> decide))⟩

variable {X : Tet ⊕ Tri → T.Obj}

/-- The kernel at a vertex between the bundles of the inner edge and of the two legs in the order
of their splitting. -/
def vertexKernel (K : BundleKernels G.dualMap G.dualBranching X) (σ : Tet) (s : Bool) :
    VertexKernel T (X (.inl σ)) (X (.inr (G.face σ (statePair (G.pos σ) s).1)))
      (X (.inr (G.face σ (statePair (G.pos σ) s).2))) :=
  cast (by rw [G.edge_root σ s, (G.edge_legs σ s).1, (G.edge_legs σ s).2]) (K ((σ, s), 0))

/-- An entry of the kernel at a vertex is that of the kernel of its root. -/
theorem kernelEntry_vertexKernel (K : BundleKernels G.dualMap G.dualBranching X) (σ : Tet)
    (s : Bool) (y y' : Σ a b c, T.V a b c) (J : ∀ e, Junction T (X e)) :
    kernelEntry (K ((σ, s), 0)) y (y', J (G.dualMap.edge ((σ, s), 0)),
        J (G.dualMap.edge (G.dualMap.firstLeg G.dualDir ((σ, s), 0))),
        J (G.dualMap.edge (G.dualMap.secondLeg G.dualDir ((σ, s), 0)))) =
      kernelEntry (G.vertexKernel K σ s) y (y', J (.inl σ),
        J (.inr (G.face σ (statePair (G.pos σ) s).1)),
        J (.inr (G.face σ (statePair (G.pos σ) s).2))) := by
  unfold vertexKernel
  obtain ⟨h1, h2⟩ := G.edge_legs σ s
  have h0 := G.edge_root σ s
  have key : ∀ {e₀ e₁ e₂ f₀ f₁ f₂ : Tet ⊕ Tri} (K : VertexKernel T (X e₀) (X e₁) (X e₂))
      (hK : VertexKernel T (X e₀) (X e₁) (X e₂) = VertexKernel T (X f₀) (X f₁) (X f₂)),
      e₀ = f₀ → e₁ = f₁ → e₂ = f₂ →
      kernelEntry K y (y', J e₀, J e₁, J e₂) =
        kernelEntry (cast hK K) y (y', J f₀, J f₁, J f₂) := by
    rintro e₀ e₁ e₂ f₀ f₁ f₂ K hK rfl rfl rfl
    rfl
  exact key _ _ h0 h1 h2

variable [Fintype Tri] [DecidableEq Tri]

/-- **The entries of a network between admissible configurations.** -/
theorem networkOperator_configEquiv (K : BundleKernels G.dualMap G.dualBranching X)
    (p p' : Σ l, G.Coupons T l) :
    networkOperator G.dualMap G.dualBranching X K
        (EuclideanSpace.single (configEquiv T G p).1 1) (configEquiv T G p').1 =
      ∑ J : ∀ t, Junction T (X (.inr t)), ∏ σ : Tet, ∑ j : Junction T (X (.inl σ)),
        kernelEntry (G.vertexKernel K σ false) (tetState p.2 (σ, false))
            (tetState p'.2 (σ, false), j, J (G.face σ (statePair (G.pos σ) false).1),
              J (G.face σ (statePair (G.pos σ) false).2)) *
          kernelEntry (G.vertexKernel K σ true) (tetState p.2 (σ, true))
            (tetState p'.2 (σ, true), j, J (G.face σ (statePair (G.pos σ) true).1),
              J (G.face σ (statePair (G.pos σ) true).2)) := by
  classical
  have hΓ := G.dualMap_isTrivalent
  let Φ : (∀ e, Junction T (X e)) → ∀ d, Junction T (X (G.dualMap.edge d)) := fun Je d =>
    Je (G.dualMap.edge d)
  have hroot : ∀ (σ : Tet) (s : Bool) (Je : ∀ e, Junction T (X e)),
      rootFactor G.dualMap G.dualBranching (σ, s) K
          (localConfig G.dualMap G.dualDir (configEquiv T G p').1 (σ, s))
          (localConfig G.dualMap G.dualDir (configEquiv T G p).1 (σ, s)) (Φ Je) =
        kernelEntry (G.vertexKernel K σ s) (tetState p.2 (σ, s))
          (tetState p'.2 (σ, s), Je (.inl σ), Je (.inr (G.face σ (statePair (G.pos σ) s).1)),
            Je (.inr (G.face σ (statePair (G.pos σ) s).2))) := by
    intro σ s Je
    have hinj := stateConfig_injective (T := T) G.dualDir_isBranching hΓ (σ, s)
    rw [rootFactor_eq hΓ (b := G.dualBranching) (v := (σ, s)) (r := ((σ, s), 0)) rfl
        ((isRoot_dualDir_iff (G := G) _).2 rfl),
      localConfig_configEquiv, localConfig_configEquiv,
      Finset.sum_eq_single (tetState p'.2 (σ, s)), Finset.sum_eq_single (tetState p.2 (σ, s))]
    · rw [if_pos ⟨rfl, rfl⟩]
      exact G.kernelEntry_vertexKernel K σ s _ _ Je
    · exact fun y _ hy => if_neg fun h => hy (hinj h.2)
    · simp
    · exact fun y _ hy => Finset.sum_eq_zero fun _ _ => if_neg fun h => hy (hinj h.1)
    · simp
  simp only [networkOperator, linkedOperator, Matrix.ofLp_toEuclideanCLM, PiLp.ofLp_single,
    Matrix.mulVec_single, MulOpposite.op_one, one_smul]
  -- junctions that disagree at the ends of an edge give nothing
  have hlink : ∀ e (Je : ∀ e, Junction T (X e)),
      bundleLink G.dualMap G.dualBranching X e (Φ Je (G.dualDir e))
        (Φ Je (G.dualMap.flip (G.dualDir e))) = 1 := fun e Je =>
    if_pos (congrArg (fun e => (⟨e, Je e⟩ : Σ e, Junction T (X e)))
      ((G.dualMap.edge_flip_apply _).symm))
  refine Eq.trans (Fintype.sum_of_injective Φ ?_
    (fun Je => ∏ σ : Tet, kernelEntry (G.vertexKernel K σ false) (tetState p.2 (σ, false))
        (tetState p'.2 (σ, false), Je (.inl σ),
          Je (.inr (G.face σ (statePair (G.pos σ) false).1)),
          Je (.inr (G.face σ (statePair (G.pos σ) false).2))) *
      kernelEntry (G.vertexKernel K σ true) (tetState p.2 (σ, true))
        (tetState p'.2 (σ, true), Je (.inl σ), Je (.inr (G.face σ (statePair (G.pos σ) true).1)),
          Je (.inr (G.face σ (statePair (G.pos σ) true).2)))) _ ?_ ?_).symm ?_
  · intro Je Je' h
    funext e
    have := congrFun h (G.dualDir e)
    simp only [Φ] at this
    rwa [G.dualDir_isBranching.1 e] at this
  · intro J hJ
    refine mul_eq_zero_of_left ?_ _
    obtain ⟨e, he⟩ : ∃ e, bundleLink G.dualMap G.dualBranching X e (J (G.dualDir e))
        (J (G.dualMap.flip (G.dualDir e))) = 0 := by
      by_contra hne
      simp only [not_exists, bundleLink, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hne
      refine hJ ⟨fun e => cast (by rw [G.dualDir_isBranching.1 e]) (J (G.dualDir e)), ?_⟩
      funext d
      have hd := G.dualDir_isBranching.1 (G.dualMap.edge d)
      refine eq_of_heq ((cast_heq _ _).trans ?_)
      rcases (G.dualMap.edge_eq_iff _ d).1 hd with h | h
      · rw [← h]
      · refine HEq.trans (Sigma.mk.inj (hne (G.dualMap.edge d))).2 ?_
        rw [← h]
    exact Finset.prod_eq_zero (Finset.mem_univ e) he
  · intro Je
    rw [Finset.prod_eq_one fun e _ => hlink e Je, one_mul, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [Fintype.prod_bool, hroot, hroot, mul_comm]
  · rw [← (Equiv.sumPiEquivProdPi fun e => Junction T (X e)).symm.sum_comp,
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Fintype.prod_sum]
    rfl

end

end Gluing

end LatticeConjectures.DualCellulation
