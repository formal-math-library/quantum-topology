/-
Cap products of a cochain which is a cocycle away from finitely many points.
-/
import Canon.Lemmas.AlgebraicTopology.CapLeibniz
import Canon.Lemmas.SingularCohomology.Reindex
import Canon.Lemmas.SingularHomology.SubdivisionCarried

/-!
# Residues of cap products

Let `μ` be a three-cycle of a space and let the two-cochain `α` be a cocycle on the simplices
which avoid finitely many points.  For every open set `W` around the points, the cap product of
`α` with a cycle homologous to `μ` and small for `W` and the complement of the points is
independent of that cycle up to boundaries and chains in `W`.  All these classes are those of one
chain with boundary carried by the points, the residue.  A cocycle which agrees with `α` outside a
compact part of a contractible open set `B` therefore has as cap product the residue plus paths
in `B` to the points, with the multiplicities of the boundary of the residue.
-/

open CategoryTheory Simplicial Opposite Set SingularSimplex SingularSubdivision

noncomputable section

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

open _root_.AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

/-- The one-chains which are boundaries up to chains carried by `W`. -/
def modIn (W : Set X) : Submodule ℤ (singularChain X 1) :=
  LinearMap.range (singularChainBoundary X 2) ⊔ singularChainsIn X W 1

/-- A chain small for two sets. -/
def IsSmallFor (W A : Set X) {n : ℕ} (c : singularChain X n) : Prop :=
  ∀ τ ∈ c.support, (∀ t, toMap τ t ∈ W) ∨ ∀ t, toMap τ t ∈ A

private theorem iUnion_interior_pair {W A : Set X} (hW : IsOpen W) (hA : IsOpen A)
    (hWA : W ∪ A = univ) : ⋃ V ∈ ({W, A} : Set (Set X)), interior V = Set.univ := by
  simp [hW.interior_eq, hA.interior_eq, hWA]

/-- Every cycle is homologous to one which is small for two open sets covering the space. -/
theorem exists_isSmallFor {W A : Set X} (hW : IsOpen W) (hA : IsOpen A) (hWA : W ∪ A = univ)
    {μ : singularChain X 3} (hμ : singularChainBoundary X 3 μ = 0) :
    ∃ μ' : singularChain X 3, singularChainBoundary X 3 μ' = 0 ∧ IsSmallFor W A μ' ∧
      μ - μ' ∈ LinearMap.range (singularChainBoundary X 4) := by
  obtain ⟨μ', hμ', hs, v, hv, w, hw⟩ := exists_small_boundary_eq_sub_sub (S := ∅)
    (iUnion_interior_pair hW hA hWA) (n := 2) (μ := μ)
    (by rw [hμ]; exact zero_mem _)
  have h0 : ∀ {n : ℕ} {c : singularChain X n}, c ∈ singularChainsIn X ∅ n → c = 0 :=
    fun hc => eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_empty ∅) hc hc
  refine ⟨μ', h0 hμ', fun τ hτ => ?_, w, ?_⟩
  · obtain ⟨V, rfl | rfl, hV⟩ := hs τ hτ
    exacts [Or.inl hV, Or.inr hV]
  · rw [hw, h0 hv, sub_zero]

/-- The faces of a simplex in a set lie in it. -/
theorem toMap_map_mem {S : Set X} {m n : ℕ} {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌}
    (h : ∀ t, toMap σ t ∈ S) (f : ⦋m⦌ ⟶ ⦋n⦌) (t : stdSimplex ℝ (Fin (m + 1))) :
    toMap ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ) t ∈ S := by
  rw [map_eq_reindex, reindex, toMap_ofMap]
  exact h _

/-- The cap product with a chain small for `W` and a set on which the cochain vanishes is
carried by `W`. -/
theorem capChain_mem_singularChainsIn {W A : Set X} {p q n : ℕ} {α : singularCochain X ℤ q}
    (hα : ∀ τ, (∀ t, toMap τ t ∈ A) → α τ = 0) {c : singularChain X n} (hc : IsSmallFor W A c) :
    capChain p q n α c ∈ singularChainsIn X W p := by
  rw [capChain, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun σ hσ => Submodule.smul_mem _ _ ?_
  rcases hc σ hσ with h | h
  · exact single_mem_singularChainsIn_of_forall_mem _ (toMap_map_mem h _) _
  · rw [hα _ (toMap_map_mem h _), Finsupp.single_zero]
    exact zero_mem _

/-- Cochains which agree on the simplices in `A` have cap products with a chain small for `W`
and `A` which agree up to chains in `W`. -/
theorem capChain_sub_mem_of_eqOn {W A : Set X} {α β : singularCochain X ℤ 2}
    (h : ∀ τ, (∀ t, toMap τ t ∈ A) → α τ = β τ) {μ : singularChain X 3} (hμ : IsSmallFor W A μ) :
    capChain 1 2 3 α μ - capChain 1 2 3 β μ ∈ modIn W := by
  rw [← capChain_sub_left 1 2 3]
  exact Submodule.mem_sup_right (capChain_mem_singularChainsIn
    (fun τ hτ => sub_eq_zero.2 (h τ hτ)) hμ)

/-! ### Small balls around finitely many points -/

/-- Finitely many points of an open three-cell have disjoint contractible open neighbourhoods in
any open set around them. -/
theorem exists_disjoint_balls {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ψ : E → X}
    (hψ : Topology.IsOpenEmbedding ψ) {Z : Set X} (hZ : Z.Finite) (hZψ : Z ⊆ range ψ) {W : Set X}
    (hW : IsOpen W) (hZW : Z ⊆ W) :
    ∃ V : Z → Set X, (∀ z, IsOpen (V z)) ∧ (∀ z, ContractibleSpace (V z)) ∧
      (∀ z : Z, (z : X) ∈ V z) ∧ (∀ z, V z ⊆ W) ∧ Pairwise fun z z' => Disjoint (V z) (V z') := by
  classical
  choose y hy using fun z : Z => hZψ z.2
  have := hZ.to_subtype
  have hev : ∀ z : Z, ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), ψ '' Metric.ball (y z) r ⊆ W ∧
      ∀ z', z' ≠ z → 2 * r ≤ dist (y z) (y z') := fun z => by
    refine (Filter.Eventually.and ?_ ?_)
    · obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 (hW.preimage hψ.continuous) (y z)
        (show ψ (y z) ∈ W from (hy z).symm ▸ hZW z.2)
      filter_upwards [Ioo_mem_nhdsGT hr] with s hs
      exact image_subset_iff.2 ((Metric.ball_subset_ball hs.2.le).trans hrW)
    · refine Filter.eventually_all.2 fun z' => ?_
      by_cases h : z' = z
      · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
      · have hd : 0 < dist (y z) (y z') := dist_pos.2 fun e => h (Subtype.ext
          (by rw [← hy z, ← hy z', e]))
        filter_upwards [Ioo_mem_nhdsGT (half_pos hd)] with s hs _
        linarith [hs.2]
  obtain ⟨r, hr, hr0⟩ := ((Filter.eventually_all.2 hev).and self_mem_nhdsWithin).exists
  refine ⟨fun z => ψ '' Metric.ball (y z) r, fun z => hψ.isOpenMap _ Metric.isOpen_ball,
    fun z => ?_, fun z => ⟨y z, Metric.mem_ball_self hr0, hy z⟩, fun z => (hr z).1,
    fun z z' h => disjoint_image_of_injective hψ.injective ?_⟩
  · have : ContractibleSpace (Metric.ball (y z) r) :=
      (convex_ball _ _).contractibleSpace ⟨y z, Metric.mem_ball_self hr0⟩
    exact ((hψ.isEmbedding.comp Topology.IsEmbedding.subtypeVal).toHomeomorph.trans
      (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe]))).symm.contractibleSpace
  · refine Metric.ball_disjoint_ball ?_
    linarith [(hr z).2 z' (Ne.symm h)]

/-! ### Chains in disjoint contractible sets -/

variable {Z : Set X} {V : Z → Set X}

/-! ### The residue -/

/-- **Two cocycles**: if they agree outside a closed part of an open set `W`, their cap products
differ by boundaries and chains in `W`. -/
theorem capChain_sub_capChain_mem {W K : Set X} (hW : IsOpen W) (hK : IsClosed K) (hKW : K ⊆ W)
    {α β : singularCochain X ℤ 2} (hαβ : ∀ τ, (∀ t, toMap τ t ∉ K) → α τ = β τ)
    (hα : singularCoboundary ℤ X ℤ 2 α = 0) (hβ : singularCoboundary ℤ X ℤ 2 β = 0)
    {μ : singularChain X 3} (hμ : singularChainBoundary X 3 μ = 0) :
    capChain 1 2 3 α μ - capChain 1 2 3 β μ ∈ modIn W := by
  obtain ⟨μ', -, hs, ⟨w, hw⟩⟩ := exists_isSmallFor hW hK.isOpen_compl
    (eq_univ_of_forall fun x => (em (x ∈ K)).imp (fun h => hKW h) id) hμ
  have key : ∀ {δ : singularCochain X ℤ 2}, singularCoboundary ℤ X ℤ 2 δ = 0 →
      capChain 1 2 3 δ μ - capChain 1 2 3 δ μ' ∈ LinearMap.range (singularChainBoundary X 2) :=
    fun {δ} hδ => by
      rw [← map_sub, ← hw]
      exact ⟨_, (capChain_singularChainBoundary 1 2 4 rfl δ hδ w).symm⟩
  rw [show capChain 1 2 3 α μ - capChain 1 2 3 β μ =
    (capChain 1 2 3 α μ - capChain 1 2 3 α μ') - (capChain 1 2 3 β μ - capChain 1 2 3 β μ') +
      (capChain 1 2 3 α μ' - capChain 1 2 3 β μ') by abel]
  exact add_mem (Submodule.mem_sup_left (sub_mem (key hα) (key hβ)))
    (capChain_sub_mem_of_eqOn hαβ hs)

end FurtherProofs.RationalSurgery.AlgebraicTopology
