/-
A definite intersection form capped off by a rational ball.
-/
import Canon.Bridge.Proofs.CassonGordon.SliceExteriorPair
import Canon.Bridge.Proofs.Manifold.FundamentalCycleRelUnique
import Canon.Lemmas.CassonGordon.Uniqueness.GluedOrientation
import Canon.Lemmas.Duality.OrientationToManifold
import Canon.Lemmas.Knot.SliceRibbon.Lisca.Proofs.Definite.Lattice
import Canon.Lemmas.Knot.SliceRibbon.Lisca.Definite.SeamClasses
import Canon.Lemmas.Knot.SliceRibbon.Lisca.Definite.SeamCycles
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.SingularCohomology.Kronecker

/-!
# A definite form capped off by a rational ball

Let a compact connected four-manifold `X` and a manifold `V` without rational two-cycles have
homeomorphic boundaries without rational one-cycles, and let the intersection form of `X` have
matrix `ε • A`, `A` positive definite, on generators of its second homology.  Then `A = M * Mᵀ`
for a square integral `M`, by diagonalisation on the manifold glued from `V` and `X`.

## Main results

* `Knot.SliceRibbon.Lisca.Definite.DiagonalForms`.
* `Knot.SliceRibbon.Lisca.Definite.exists_mul_transpose_eq_of_glue`.
-/

open scoped Manifold ContDiff
open Set Function Topology AlgebraicTopology Module Matrix BordismB

noncomputable section

namespace Knot.SliceRibbon.Lisca.Definite

variable {X V N : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] [T2Space X] [CompactSpace X] [TopologicalSpace V]
  [ChartedSpace (EuclideanHalfSpace 4) V] [IsManifold (𝓡∂ 4) ∞ V] [T2Space V] [CompactSpace V]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  [T2Space N] [CompactSpace N] [ConnectedSpace N]

/-- Smooth boundary parametrisations and fundamental chains which they bound with one cycle. -/
theorem exists_param_and_chains (oX : Manifold.Orientation (𝓡∂ 4) X)
    (oV : Manifold.Orientation (𝓡∂ 4) V) (oN : Manifold.Orientation (𝓡 3) N)
    (gX : C(N, X)) (hXi : Injective gX) (hXr : range gX = (𝓡∂ 4).boundary X)
    (gV : C(N, V)) (hVi : Injective gV) (hVr : range gV = (𝓡∂ 4).boundary V) :
    ∃ (g : C(N, V)) (g' : C(N, X)) (o : Manifold.Orientation (𝓡∂ 4) V)
      (o' : Manifold.Orientation (𝓡∂ 4) X) (zN : singularChain N 3) (z b : singularChain V 4)
      (z' b' : singularChain X 4),
      (Injective g ∧ range g = (𝓡∂ 4).boundary V ∧ ContMDiff (𝓡 3) (𝓡∂ 4) ∞ g ∧
        ∀ v, Injective (mfderiv (𝓡 3) (𝓡∂ 4) g v)) ∧
      (Injective g' ∧ range g' = (𝓡∂ 4).boundary X ∧ ContMDiff (𝓡 3) (𝓡∂ 4) ∞ g' ∧
        ∀ v, Injective (mfderiv (𝓡 3) (𝓡∂ 4) g' v)) ∧
      Manifold.IsFundamentalCycle o z ∧ Manifold.IsFundamentalCycle o' z' ∧
      b ∈ singularChainsIn V ((𝓡∂ 4).boundary V) 4 ∧
      b' ∈ singularChainsIn X ((𝓡∂ 4).boundary X) 4 ∧
      singularChainBoundary V 4 z = singularChainPush 3 g zN + singularChainBoundary V 4 b ∧
      singularChainBoundary X 4 z' = singularChainPush 3 g' zN + singularChainBoundary X 4 b' := by
  obtain ⟨g, hgi, hgr, hgs, hgd, -⟩ :=
    Manifold.exists_homotopic_smooth_boundaryParam gV hVi hVr
  obtain ⟨g', hgi', hgr', hgs', hgd', -⟩ :=
    Manifold.exists_homotopic_smooth_boundaryParam gX hXi hXr
  obtain ⟨o, z, zN, b, hz, hzN, hb, hzb⟩ :=
    Manifold.exists_isFundamentalCycle_boundary_eq_push_add oV oN hgi hgr
  obtain ⟨o', z', zN', b', hz', hzN', hb', hzb'⟩ :=
    Manifold.exists_isFundamentalCycle_boundary_eq_push_add oX oN hgi' hgr'
  obtain ⟨w, hw⟩ := hzN.exists_boundary_eq_sub hzN'
  refine ⟨g, g', o, o', zN, z, b, z', b' + singularChainPush 4 g' w,
    ⟨hgi, hgr, hgs, hgd⟩, ⟨hgi', hgr', hgs', hgd'⟩, hz, hz', hb, add_mem hb' ?_, hzb, ?_⟩
  · exact singularChainPush_mem_singularChainsIn_of_forall 4 g'
      (fun v => hgr' ▸ mem_range_self v) w
  · rw [hzb', map_add, singularChainBoundary_singularChainPush, hw, map_sub]
    abel

/-- The diagonalisation of negative definite intersection forms, as a property of all closed
oriented four-manifolds. -/
abbrev DiagonalForms : Prop :=
  ∀ (Z : ClosedOrientedManifold (2 + 2))
    (Q : LinearMap.BilinForm ℤ (singularCohomologyB ℤ Z.carrier ℤ 2 ⧸
      Submodule.torsion ℤ (singularCohomologyB ℤ Z.carrier ℤ 2))),
    Z.IsCupPairing ℤ (Q.compl₁₂ (Submodule.mkQ _) (Submodule.mkQ _)) →
      (∀ x, x ≠ 0 → Q x x < 0) →
        ∃ (n : ℕ) (b : Basis (Fin n) ℤ (singularCohomologyB ℤ Z.carrier ℤ 2 ⧸
            Submodule.torsion ℤ (singularCohomologyB ℤ Z.carrier ℤ 2))),
          ∀ i j, Q (b i) (b j) = if i = j then -1 else 0

/-- **A definite form capped off by a rational ball** embeds in the standard lattice of its
rank. -/
theorem exists_mul_transpose_eq_of_glue [PreconnectedSpace X] (hDiag : DiagonalForms)
    {oX : Manifold.Orientation (𝓡∂ 4) X}
    {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))}
    (hQ : Manifold.IsHomologyIntersectionForm oX Q) (oV : Manifold.Orientation (𝓡∂ 4) V)
    (oN : Manifold.Orientation (𝓡 3) N) (gX : C(N, X)) (hXi : Injective gX)
    (hXr : range gX = (𝓡∂ 4).boundary X)
    (gV : C(N, V)) (hVi : Injective gV) (hVr : range gV = (𝓡∂ 4).boundary V)
    (hN : ∀ c : singularChain N 1, singularChainBoundary N 1 c = 0 →
      ∃ (k : ℤ) (d : singularChain N 2), k ≠ 0 ∧ singularChainBoundary N 2 d = k • c)
    (hV : ∀ c : singularChain V 2, singularChainBoundary V 2 c = 0 →
      ∃ (k : ℤ) (d : singularChain V 3), k ≠ 0 ∧ singularChainBoundary V 3 d = k • c)
    {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} (hAs : A.IsSymm)
    (hA : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ A *ᵥ v)
    {x : Fin r → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)}
    (hx : Submodule.span ℤ (range x) = ⊤) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hQx : ∀ i j, Q (x i) (x j) = ε * A i j) :
    ∃ M : Matrix (Fin r) (Fin r) ℤ, M * Mᵀ = A := by
  classical
  obtain ⟨g, g', o, o', zN, z, b, z', b', ⟨hgi, hgr, hgs, hgd⟩, ⟨hgi', hgr', hgs', hgd'⟩,
    hz, hz', hb, hb', hzb, hzb'⟩ := exists_param_and_chains oX oV oN gX hXi hXr gV hVi hVr
  -- the fundamental chain of the form
  obtain ⟨⟨μ, hμ, hcap⟩, hform⟩ := hQ
  choose α hα using fun i => hcap (x i)
  have hαd : ∀ i, (α i).1 ∈ singularCocyclesB ℤ X ℤ (1 + 1) := fun i => (α i).2.2
  have hαS : ∀ i, IsVanishingOn (α i).1 ((𝓡∂ 4).boundary X) := fun i =>
    mem_relativeCochains_iff_forall.1 (α i).2.1
  obtain ⟨σ, hσ, hμσ⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      ∀ φ ∈ singularCocyclesB ℤ X ℤ (1 + 1), ∀ i,
        Finsupp.linearCombination ℤ
          (cochainCupAux (LinearMap.mul ℤ ℤ) (1 + 1) (1 + 1) 4 φ (α i).1) z' =
        σ * Finsupp.linearCombination ℤ
          (cochainCupAux (LinearMap.mul ℤ ℤ) (1 + 1) (1 + 1) 4 φ (α i).1) μ := by
    have key : ∀ y : singularChain X 4, Manifold.IsFundamentalCycle oX y →
        ∀ φ ∈ singularCocyclesB ℤ X ℤ (1 + 1), ∀ i,
          Finsupp.linearCombination ℤ
            (cochainCupAux (LinearMap.mul ℤ ℤ) (1 + 1) (1 + 1) 4 φ (α i).1) y =
          Finsupp.linearCombination ℤ
            (cochainCupAux (LinearMap.mul ℤ ℤ) (1 + 1) (1 + 1) 4 φ (α i).1) μ := by
      intro y hy φ hφ i
      obtain ⟨v, hv, w, hw⟩ :=
        Manifold.IsFundamentalCycle.exists_boundary_eq_sub_sub_halfSpace (m := 2) hy hμ
      have h0 := linearCombination_cochainCupAux_boundary (R := ℤ) (LinearMap.mul ℤ ℤ)
        (N := 5) rfl φ (α i).1 w
      rw [LinearMap.mem_ker.1 hφ, LinearMap.mem_ker.1 (hαd i), map_zero, map_zero,
        LinearMap.zero_apply, linearCombination_zero_cochain,
        smul_zero, add_zero, hw, map_sub, map_sub,
        ((hαS i).cochainCupAux_right (LinearMap.mul ℤ ℤ) (1 + 1) _ φ).linearCombination_eq_zero hv,
        sub_zero] at h0
      exact sub_eq_zero.1 h0
    rcases Manifold.Orientation.eq_or_eq_neg o' oX with h | h
    · exact ⟨1, Or.inl rfl, fun φ hφ i => by rw [one_mul, key z' (h ▸ hz') φ hφ i]⟩
    · have hneg := hz'.neg_orientation
      rw [h, show -(-oX) = oX from Manifold.Orientation.ext fun p => neg_neg (oX.toFun p)] at hneg
      exact ⟨-1, Or.inr rfl, fun φ hφ i => by
        rw [← key (-z') hneg φ hφ i, map_neg, neg_mul_neg, one_mul]⟩
  -- the glued manifold
  obtain ⟨Z, _, _, _, _, _, ⟨S⟩⟩ := Knot.CassonGordon.exists_seamGluing
    (g := fun _ : Fin 1 => g) (fun _ => hgs) (fun _ => hgd)
    (fun p q h => Prod.ext (Subsingleton.elim _ _) (hgi h))
    (by rw [← hgr]; ext y; simp) (g' := fun _ : Fin 1 => g') (fun _ => hgs') (fun _ => hgd')
    (fun p q h => Prod.ext (Subsingleton.elim _ _) (hgi' h)) (by rw [← hgr']; ext y; simp)
  have hr₁ : range (fun p : Fin 1 × N => g p.2) = (𝓡∂ 4).boundary V := by
    rw [← hgr]; ext y; simp
  have hr₂ : range (fun p : Fin 1 × N => g' p.2) = (𝓡∂ 4).boundary X := by
    rw [← hgr']; ext y; simp
  obtain ⟨zZ, hdZ, hOZ, -, -, hzZ⟩ := S.exists_orientation_eq hr₁ hr₂ hz hz' hb hb'
    (by rw [Fin.sum_univ_one]; exact hzb) (by rw [Fin.sum_univ_one]; exact hzb')
  rw [Fin.sum_univ_one, Fin.sum_univ_one] at hzZ
  have : LocallyConnectedSpace Z :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 4)) Z
  obtain ⟨oZ, hoZ⟩ := Manifold.exists_orientation_isLocalCycleAt_iff (I := 𝓡 4) (M := Z)
    finrank_euclideanSpace_fin (by norm_num) hOZ
  have hfZ : Manifold.IsFundamentalCycle oZ zZ := ⟨finrank_euclideanSpace_fin,
    by rw [hdZ]; exact Submodule.zero_mem _, fun p _ => (hoZ zZ p).1 (HomologousRel.refl _ _)⟩
  -- the classes
  choose E hE hER hEv using fun i =>
    S.exists_cocycle_extending hr₁ hr₂ (zN := zN) (z' := z') hzb hb' (hαd i) (hαS i)
  set R := S.rightCopy 0
  have hEval : ∀ φ ∈ singularCocyclesB ℤ Z ℤ (1 + 1), ∀ i,
      Finsupp.linearCombination ℤ
          (cochainCupAux (LinearMap.mul ℤ ℤ) (1 + 1) (1 + 1) 4 φ (E i)) zZ =
        -σ * Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℤ ℤ) (1 + 1) (1 + 1) 4
          (singularCochainMap ℤ ℤ (1 + 1) R φ) (α i).1) μ := fun φ hφ i => by
    rw [hzZ, hEv i φ hφ, hμσ _ ?_ i, neg_mul]
    exact (singularCocycleMap ℤ ℤ (1 + 1) R ⟨φ, hφ⟩).2
  have hgram : ∀ i j, Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul ℤ ℤ) 2 2 (E i) (E j)) zZ = -(σ * ε) * A i j := fun i j => by
    have h := hform μ (α i) (α j) (x i) (x j) hμ (hα i) (hα j)
    rw [hQx] at h
    rw [cochainCup_eq_cochainCupAux]
    refine (hEval (E i) (hE i) j).trans ?_
    rw [hER i, ← cochainCup_eq_cochainCupAux, ← h]
    ring
  have hspan : ∀ φ : singularCocyclesB ℤ Z ℤ 2, (∀ i, Finsupp.linearCombination ℤ
      (cochainCup (LinearMap.mul ℤ ℤ) 2 2 φ.1 (E i)) zZ = 0) →
        ∀ c : singularChain Z 2, singularChainBoundary Z 2 c = 0 →
          Finsupp.linearCombination ℤ φ.1 c = 0 := by
    intro φ hφ c hc
    refine S.linearCombination_eq_zero_of_forall_copy hr₁ hr₂ hN φ.2 (fun d hd => ?_)
      (fun d hd => ?_) hc
    · obtain ⟨k, w, hk, hw⟩ := hV d hd
      have h := linearCombination_singularCoboundary_eq (R := ℤ) 2 φ.1
        (singularChainPush 3 (S.leftCopy 0) w)
      rw [LinearMap.mem_ker.1 φ.2, linearCombination_zero_cochain,
        singularChainBoundary_singularChainPush, hw, map_zsmul, map_zsmul] at h
      exact (smul_eq_zero.1 h.symm).resolve_left hk
    · set ψ : singularCocyclesB ℤ X ℤ 2 := singularCocycleMap ℤ ℤ 2 R φ
      have hψ : singularCohomologyB.kronecker ℤ X ℤ 2 (Submodule.Quotient.mk ψ) = 0 := by
        refine LinearMap.ext_on_range hx fun i => ?_
        obtain ⟨e, he, hev⟩ := hα i
        rw [← he]
        refine (singularCohomologyB.kronecker_mk_homologyπ (R := ℤ) ψ e).trans
          ((hev ψ.1).trans ?_)
        have h := (hEval φ.1 φ.2 i).symm.trans
          ((congrArg (fun f => Finsupp.linearCombination ℤ (f φ.1 (E i)) zZ)
            (cochainCup_eq_cochainCupAux (LinearMap.mul ℤ ℤ) 2 2)).symm.trans (hφ i))
        rw [cochainCup_eq_cochainCupAux]
        refine (mul_eq_zero.1 h).resolve_left ?_
        rcases hσ with rfl | rfl <;> norm_num
      rw [← linearCombination_singularCochainMap_eq (R := ℤ)]
      exact (kronecker_mk_cycleClass_symm ψ d hd).symm.trans (LinearMap.congr_fun hψ _)
  -- the orientation in which the form is negative
  have hsign : σ * ε = 1 ∨ σ * ε = -1 := by
    rcases hσ with rfl | rfl <;> rcases hε with rfl | rfl <;> norm_num
  rcases hsign with hs | hs
  · exact exists_mul_transpose_eq_of_classes { carrier := Z, orientation := oZ }
      (hDiag _) hAs hA hfZ (fun i => ⟨E i, hE i⟩)
      (fun i j => by rw [hgram, hs, neg_one_mul]) hspan
  · refine exists_mul_transpose_eq_of_classes { carrier := Z, orientation := -oZ }
      (hDiag _) hAs hA hfZ.neg_orientation (fun i => ⟨E i, hE i⟩) (fun i j => ?_)
      fun φ h => hspan φ fun i => ?_
    · rw [map_neg, hgram, hs, neg_neg, one_mul]
    · have := h i
      rwa [map_neg, neg_eq_zero] at this

end Knot.SliceRibbon.Lisca.Definite
