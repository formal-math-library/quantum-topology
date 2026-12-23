/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.Rho.Glue.Additivity

/-!
# Additivity of the signature along a part of the boundary

Let two 4-manifolds be glued along a common part of their boundaries.  The twisted cocycles that
are zero on the first piece and on the boundary of the second one, and exact on the second piece,
are isotropic.  If every cocycle orthogonal to them is, up to a nonzero factor and a relative
coboundary, zero on both boundaries, the signature of the glued manifold is the sum of those of
the two pieces.

## Main definitions

* `FurtherTheory.RhoInvariant.CornerGluing`: two pieces glued along a part of their boundaries.

## Main results

* `FurtherTheory.RhoInvariant.CornerGluing.signature_eq_add`: additivity.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set Function Topology SingularSimplex
open GroupRing TopManifold TopManifold.IsEquivariantL2Signature TopologicalFour
open TopologicalFour.InfiniteRank TopologicalFour.LTwo FarTopology.Rho

noncomputable section

namespace FurtherTheory.RhoInvariant

/-- A collapse also keeps a part of the first piece. -/
def enlarge {X : Type} [TopologicalSpace X] {A B P : Set X} (c : Collapse A B) (hP : P ⊆ A) :
    Collapse A (B ∪ P) where
  U := c.U
  subset := c.subset
  cover := univ_subset_iff.1 (c.cover.symm.subset.trans
    (union_subset_union_right _ (interior_mono subset_union_left)))
  H := c.H
  zero := c.zero
  fixed := c.fixed
  mapsU := c.mapsU
  mapsB x hx := hx.imp (c.mapsB x) fun h => by rwa [c.fixed x (hP h)]

variable {X V W M N : Type} [TopologicalSpace X] [TopologicalSpace V] [TopologicalSpace W]
  [TopologicalSpace M] [TopologicalSpace N]

/-- A space made of copies of `V` and `W` that meet in a common part of the copies of their
boundaries `M` and `N`.  The set `R` is made of the rest of the boundaries. -/
structure CornerGluing (iV : C(M, V)) (iW : C(N, W)) (R : Set X) where
  /-- The copy of the first piece. -/
  eV : C(V, X)
  /-- The copy of the second piece. -/
  eW : C(W, X)
  /-- The first copy is embedded. -/
  isEmbedding_eV : IsEmbedding eV
  /-- The second copy is embedded. -/
  isEmbedding_eW : IsEmbedding eW
  /-- A neighbourhood of the first piece can be pushed onto it. -/
  collapseV : Collapse (range eV) (range eW)
  /-- A neighbourhood of the second piece can be pushed onto it. -/
  collapseW : Collapse (range eW) (range eV)
  /-- The common part lies in the first boundary. -/
  inter_left : range eV ∩ range eW ⊆ range (eV.comp iV)
  /-- The common part lies in the second boundary. -/
  inter_right : range eV ∩ range eW ⊆ range (eW.comp iW)
  /-- The rest lies in the boundaries. -/
  rest : R ⊆ range (eV.comp iV) ∪ range (eW.comp iW)

namespace CornerGluing

variable {iV : C(M, V)} {iW : C(N, W)} {R : Set X} (G : CornerGluing iV iW R) {Γ : Type} [Group Γ]
  {a : singularCochain X Γ 1}

/-- The chain of the glued manifold. -/
def chain (zV : singularChain V 4) (zW : singularChain W 4) : singularChain X 4 :=
  singularChainPush 4 G.eV zV + singularChainPush 4 G.eW zW

/-- Intersection numbers on the glued chain are sums of those of the pieces. -/
theorem cupValue_chain (zV : singularChain V 4) (zW : singularChain W 4)
    (φ ψ : singularCochain X (MonoidAlgebra ℂ Γ) 2) :
    cupValue a 2 2 4 (G.chain zV zW) φ ψ =
      cupValue (pullCochain G.eV a) 2 2 4 zV (pullCochain G.eV φ) (pullCochain G.eV ψ) +
        cupValue (pullCochain G.eW a) 2 2 4 zW (pullCochain G.eW φ) (pullCochain G.eW ψ) := by
  rw [← cupValue_map G.eV 2 2 zV φ ψ, ← cupValue_map G.eW 2 2 zW φ ψ, cupValue_apply,
    cupValue_apply, cupValue_apply, chain, map_add]
  rfl

/-- The cocycles that are zero on the first piece with the boundary of the second one, and exact
on the second piece. -/
def classes (a : singularCochain X Γ 1) :
    Submodule (MonoidAlgebra ℂ Γ)ᵐᵒᵖ (twistedCocycles a R) :=
  Submodule.comap (twistedCocycles a R).subtype
    (twistedCocycles a (range G.eV ∪ range (G.eW.comp iW)) ⊓ Submodule.comap (pullLinear G.eW 2)
      (LinearMap.range (twistedCoboundary (pullCochain G.eW a) 1)))

variable {zM : singularChain M 3} {zN : singularChain N 3} {zV : singularChain V 4}
  {zW : singularChain W 4}

/-- Such a class pairs with a cocycle as the primitive does with its restriction to the second
boundary. -/
theorem cupValue_class (ha : IsGroupCocycle a)
    (hzW : singularChainBoundary W 4 zW = singularChainPush 3 iW zN)
    {θ y : singularCochain X (MonoidAlgebra ℂ Γ) 2} (hy : equivariantCoboundary a y = 0)
    (hθ : pullCochain G.eV θ = 0) {ε : singularCochain W (MonoidAlgebra ℂ Γ) 1}
    (hε : equivariantCoboundary (pullCochain G.eW a) ε = pullCochain G.eW θ) :
    cupValue a 2 2 4 (G.chain zV zW) θ y =
      cupValue (pullCochain (G.eW.comp iW) a) 1 2 3 zN (pullCochain iW ε)
        (pullCochain (G.eW.comp iW) y) := by
  have hyW : equivariantCoboundary (pullCochain G.eW a) (pullCochain G.eW y) = 0 := by
    rw [equivariantCoboundary_pullCochain, hy]; rfl
  have hst := cupValue_singularChainBoundary (isGroupCocycle_pullCochain ha G.eW) 1 2 zW ε
    (pullCochain G.eW y)
  rw [hyW, map_zero, smul_zero, add_zero, hε, hzW] at hst
  have h0 : cupValue (pullCochain G.eV a) 2 2 4 zV 0 (pullCochain G.eV y) = 0 := by
    simpa using cupValue_smul_left (a := pullCochain G.eV a) zV 0 0 (pullCochain G.eV y)
  rw [G.cupValue_chain, hθ, h0, zero_add]
  exact hst.symm.trans (cupValue_map iW 1 2 zN ε (pullCochain G.eW y))

/-- A cocycle in the submodule is zero on the first piece. -/
theorem pullCochain_eV_of_mem {θ : singularCochain X (MonoidAlgebra ℂ Γ) 2}
    (hθ : θ ∈ vanishingCochains (range G.eV ∪ range (G.eW.comp iW)) 2) :
    pullCochain G.eV θ = 0 :=
  (mem_vanishingCochains_range_iff G.isEmbedding_eV).1
    (relativeCochains_le_of_subset subset_union_left 2 hθ)

/-- The submodule is isotropic. -/
theorem classes_isotropic (ha : IsGroupCocycle a)
    (hzW : singularChainBoundary W 4 zW = singularChainPush 3 iW zN) :
    ∀ x ∈ G.classes a, ∀ y ∈ G.classes a, cupValue a 2 2 4 (G.chain zV zW) x.1 y.1 = 0 := by
  rintro x ⟨hx, ε, hε⟩ y ⟨hy, -⟩
  have h : pullCochain (G.eW.comp iW) y.1 = 0 := funext fun σ =>
    mem_relativeCochains_iff_forall.1 hy.1 _ fun s => Or.inr (mem_range_self (toMap σ s))
  rw [G.cupValue_class ha hzW (θ := x.1) y.2.2 (G.pullCochain_eV_of_mem hx.1) hε, h, map_zero]

/-- A cocycle of the first piece relative to its boundary extends by zero over the second piece
and the boundaries. -/
theorem exists_extension_left (ha : IsGroupCocycle a) {x : singularCochain V (MonoidAlgebra ℂ Γ) 2}
    (hx : x ∈ twistedCocycles (pullCochain G.eV a) (range iV)) :
    ∃ ψ ∈ twistedCocycles a (range G.eW ∪ range (G.eV.comp iV)), pullCochain G.eV ψ = x := by
  obtain ⟨ψ, hψ, h, hv⟩ := exists_cocycle_extension ha G.isEmbedding_eV
    (enlarge G.collapseV (P := range (G.eV.comp iV)) (range_subset_iff.2 fun m =>
      mem_range_self (iV m))) rfl (S := range iV) (fun v hv => by
        obtain ⟨m, hm⟩ : G.eV v ∈ range (G.eV.comp iV) :=
          hv.elim (fun h => G.inter_left ⟨mem_range_self v, h⟩) id
        exact ⟨m, G.isEmbedding_eV.injective hm⟩) hx.1 hx.2
  exact ⟨ψ, ⟨hv, hψ⟩, h⟩

/-- A cocycle of the second piece relative to its boundary extends by zero over the first piece
and the boundaries. -/
theorem exists_extension_right (ha : IsGroupCocycle a) {x : singularCochain W (MonoidAlgebra ℂ Γ) 2}
    (hx : x ∈ twistedCocycles (pullCochain G.eW a) (range iW)) :
    ∃ ψ ∈ twistedCocycles a (range G.eV ∪ range (G.eW.comp iW)), pullCochain G.eW ψ = x := by
  obtain ⟨ψ, hψ, h, hv⟩ := exists_cocycle_extension ha G.isEmbedding_eW
    (enlarge G.collapseW (P := range (G.eW.comp iW)) (range_subset_iff.2 fun m =>
      mem_range_self (iW m))) rfl (S := range iW) (fun v hv => by
        obtain ⟨m, hm⟩ : G.eW v ∈ range (G.eW.comp iW) :=
          hv.elim (fun h => G.inter_right ⟨h, mem_range_self v⟩) id
        exact ⟨m, G.isEmbedding_eW.injective hm⟩) hx.1 hx.2
  exact ⟨ψ, ⟨hv, hψ⟩, h⟩

/-- The rest of the boundaries lies in the second piece and the first boundary. -/
theorem rest_left : R ⊆ range G.eW ∪ range (G.eV.comp iV) := fun _ hx =>
  (G.rest hx).symm.imp_left fun ⟨n, hn⟩ => ⟨iW n, hn⟩

/-- The rest of the boundaries lies in the first piece and the second boundary. -/
theorem rest_right : R ⊆ range G.eV ∪ range (G.eW.comp iW) := fun _ hx =>
  (G.rest hx).imp_left fun ⟨n, hn⟩ => ⟨iV n, hn⟩

omit [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace M] [TopologicalSpace N] in
/-- Relative cocycles are relative to smaller sets. -/
theorem twistedCocycles_mono {S T : Set X} (h : S ⊆ T) :
    twistedCocycles a T ≤ twistedCocycles a S :=
  fun _ hx => ⟨relativeCochains_le_of_subset h 2 hx.1, hx.2⟩

/-- Two relative cocycles of the pieces give a cocycle with these restrictions. -/
theorem exists_sum_cocycle (ha : IsGroupCocycle a)
    (x : twistedCocycles (pullCochain G.eV a) (range iV))
    (x' : twistedCocycles (pullCochain G.eW a) (range iW)) :
    ∃ ψ : twistedCocycles a R, pullCochain G.eV ψ.1 = x.1 ∧ pullCochain G.eW ψ.1 = x'.1 := by
  obtain ⟨ψ, hψ, h⟩ := G.exists_extension_left ha x.2
  obtain ⟨ψ', hψ', h'⟩ := G.exists_extension_right ha x'.2
  refine ⟨⟨ψ + ψ', add_mem (twistedCocycles_mono G.rest_left hψ)
    (twistedCocycles_mono G.rest_right hψ')⟩, ?_, ?_⟩
  · show pullCochain G.eV ψ + pullCochain G.eV ψ' = x.1
    rw [h, G.pullCochain_eV_of_mem hψ'.1, add_zero]
  · show pullCochain G.eW ψ + pullCochain G.eW ψ' = x'.1
    rw [h', (mem_vanishingCochains_range_iff G.isEmbedding_eW).1
      (relativeCochains_le_of_subset subset_union_left 2 hψ.1), zero_add]

/-- A cocycle orthogonal to the submodule pairs to zero with the cocycles of the second boundary.
-/
theorem cupValue_eq_zero_of_orth (ha : IsGroupCocycle a) (hiW : IsEmbedding iW)
    (hzW : singularChainBoundary W 4 zW = singularChainPush 3 iW zN)
    (hR : singularChainBoundary X 4 (G.chain zV zW) ∈ singularChainsIn X R 3)
    {y : twistedCocycles a R}
    (hy : ∀ l ∈ G.classes a, cupValue a 2 2 4 (G.chain zV zW) y.1 l.1 = 0)
    {η : singularCochain N (MonoidAlgebra ℂ Γ) 1}
    (hη : equivariantCoboundary (pullCochain (G.eW.comp iW) a) η = 0) :
    cupValue (pullCochain (G.eW.comp iW) a) 1 2 3 zN η (pullCochain (G.eW.comp iW) y.1) = 0 := by
  have haW := isGroupCocycle_pullCochain ha G.eW
  obtain ⟨θ, hθ, hθW⟩ := G.exists_extension_right ha
    (x := equivariantCoboundary (pullCochain G.eW a) (extendCochain iW η))
    ⟨(mem_vanishingCochains_range_iff hiW).2 (by
      rw [← equivariantCoboundary_pullCochain, pullCochain_extendCochain hiW]
      exact hη), twistedCoboundary_twistedCoboundary haW _⟩
  have hθR := twistedCocycles_mono G.rest_right hθ
  have h := hy ⟨θ, hθR⟩ ⟨hθ, _, hθW.symm⟩
  rw [← equivariantPairing_eq_cupValue, equivariantPairing_symm ha hR y.2 hθR,
    adjointElement_eq_zero, equivariantPairing_eq_cupValue,
    G.cupValue_class ha hzW y.2.2 (G.pullCochain_eV_of_mem hθ.1) hθW.symm,
    pullCochain_extendCochain hiW] at h
  exact h

/-- **Additivity of the signature along a part of the boundary.**  If every relative cocycle that
pairs to zero with the cocycles of the second boundary is zero on both boundaries, up to a nonzero
factor and a relative coboundary, the signature is the sum of those of the two pieces. -/
theorem signature_eq_add [NoZeroDivisors (MonoidAlgebra ℂ Γ)] (hΓ : HasFolnerSets Γ)
    (ha : IsGroupCocycle a) (hiV : IsEmbedding iV) (hiW : IsEmbedding iW)
    (hzV : singularChainBoundary V 4 zV = singularChainPush 3 iV zM)
    (hzW : singularChainBoundary W 4 zW = singularChainPush 3 iW zN)
    (hR : singularChainBoundary X 4 (G.chain zV zW) ∈ singularChainsIn X R 3)
    (hsplit : ∀ y ∈ twistedCocycles a R,
      (∀ η, equivariantCoboundary (pullCochain (G.eW.comp iW) a) η = 0 →
        cupValue (pullCochain (G.eW.comp iW) a) 1 2 3 zN η (pullCochain (G.eW.comp iW) y) = 0) →
      ∃ t : MonoidAlgebra ℂ Γ, t ≠ 0 ∧ ∃ w ∈ vanishingCochains R 1,
        pullCochain (G.eV.comp iV) (MulOpposite.op t • y - equivariantCoboundary a w) = 0 ∧
          pullCochain (G.eW.comp iW) (MulOpposite.op t • y - equivariantCoboundary a w) = 0)
    {sV sW s : ℝ}
    (hV : HasPairingSignature (cocyclePairing (pullCochain G.eV a) zV (range iV)) sV)
    (hW : HasPairingSignature (cocyclePairing (pullCochain G.eW a) zW (range iW)) sW)
    (hX : HasPairingSignature (cocyclePairing a (G.chain zV zW) R) s) : s = sV + sW := by
  have haV := isGroupCocycle_pullCochain ha G.eV
  have haW := isGroupCocycle_pullCochain ha G.eW
  have hA := hermitianPairing_cocycles (S := range iV) (z := zV) haV (by
    rw [hzV]
    exact singularChainPush_mem_singularChainsIn_of_forall 3 iV (fun m => mem_range_self m) zM)
  have hB := hermitianPairing_cocycles (S := range iW) (z := zW) haW (by
    rw [hzW]
    exact singularChainPush_mem_singularChainsIn_of_forall 3 iW (fun m => mem_range_self m) zN)
  have hH := hermitianPairing_cocycles (S := R) (z := G.chain zV zW) ha hR
  have hO := hH.hasPairingSignature_orth hΓ hX (G.classes a) (G.classes_isotropic ha hzW)
  have hV' : HasPairingSignature (fun p q : twistedCocycles (pullCochain G.eV a) (range iV) =>
      cupValue (pullCochain G.eV a) 2 2 4 zV p.1 q.1) sV := hV
  have hW' : HasPairingSignature (fun p q : twistedCocycles (pullCochain G.eW a) (range iW) =>
      cupValue (pullCochain G.eW a) 2 2 4 zW p.1 q.1) sW := hW
  have hsum := HasPairingSignature.prod hΓ (a := 0) hA.zero_left hA.zero_right (b := 0)
    hB.zero_left hB.zero_right hV' hW'
  refine HasPairingSignature.unique hΓ (fun p q => hH.symm _ _) hO ?_
  choose f hfV hfW using fun p : twistedCocycles (pullCochain G.eV a) (range iV) ×
    twistedCocycles (pullCochain G.eW a) (range iW) => G.exists_sum_cocycle ha p.1 p.2
  have horth : ∀ p, ∀ l ∈ G.classes a, cupValue a 2 2 4 (G.chain zV zW) (f p).1 l.1 = 0 := by
    rintro p l ⟨hl, ε, hε⟩
    have h0 : pullCochain (G.eW.comp iW) (f p).1 = 0 := by
      rw [← pullCochain_pullCochain, hfW]
      exact funext fun σ => mem_relativeCochains_iff_forall.1 p.2.2.1 _ fun s => mem_range_self _
    rw [hH.symm (f p) l, G.cupValue_class ha hzW (θ := l.1) (f p).2.2
      (G.pullCochain_eV_of_mem hl.1) hε, h0, map_zero, adjointElement_zero]
  refine hasPairingSignature_of_map_mul (fun p => ⟨f p, horth p⟩) (fun p q => ?_)
    (fun p q => hH.symm _ _) (fun y => ?_) hsum
  · rw [G.cupValue_chain, hfV, hfV, hfW, hfW]
  · obtain ⟨t, ht, w, hw, h1, h2⟩ := hsplit y.1.1 y.1.2 fun η hη =>
      G.cupValue_eq_zero_of_orth ha hiW hzW hR y.2 hη
    set y' := MulOpposite.op t • y.1.1 - equivariantCoboundary a w with hy'
    have hδ : equivariantCoboundary a y' = 0 := by
      rw [hy', ← twistedCoboundary_apply, map_sub, map_smul, twistedCoboundary_apply,
        twistedCoboundary_apply, y.1.2.2, twistedCoboundary_twistedCoboundary ha, smul_zero,
        sub_zero]
    have hx : pullCochain G.eV y' ∈ twistedCocycles (pullCochain G.eV a) (range iV) :=
      ⟨(mem_vanishingCochains_range_iff hiV).2 h1, by
        rw [equivariantCoboundary_pullCochain, hδ]; rfl⟩
    have hx' : pullCochain G.eW y' ∈ twistedCocycles (pullCochain G.eW a) (range iW) :=
      ⟨(mem_vanishingCochains_range_iff hiW).2 h2, by
        rw [equivariantCoboundary_pullCochain, hδ]; rfl⟩
    refine ⟨adjointElement t, fun h0 => ht (adjointElement_eq_zero.1 h0), (⟨_, hx⟩, ⟨_, hx'⟩),
      fun l => ?_⟩
    have hst := cupValue_singularChainBoundary ha 1 2 (G.chain zV zW) w l.1.1
    rw [show cupValue a 1 2 (1 + 2) (singularChainBoundary X (1 + 2 + 1) (G.chain zV zW)) w
      l.1.1 = 0 from cupValue_eq_zero_of_left hR hw _, l.1.2.2, map_zero, smul_zero,
      add_zero] at hst
    have h3 : cupValue a 2 2 4 (G.chain zV zW) y' l.1.1 =
        adjointElement t * cupValue a 2 2 4 (G.chain zV zW) y.1.1 l.1.1 := by
      rw [hy', cupValue_sub_left, show cupValue a 2 2 4 (G.chain zV zW) (equivariantCoboundary a w)
        l.1.1 = 0 from hst.symm, sub_zero, cupValue_smul_left, MulOpposite.unop_op]
    refine h3.symm.trans ?_
    rw [G.cupValue_chain, G.cupValue_chain, hfV, hfW]

end CornerGluing

end FurtherTheory.RhoInvariant

end
