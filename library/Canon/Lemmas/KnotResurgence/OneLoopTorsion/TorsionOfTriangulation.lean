/-
The adjoint torsion of a decorated ideal gluing is that of its twisted spine.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.Coefficients
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.CuspedSections
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.DiscClasses
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.LoopImages
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.SimplexChains
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.SpineBlocks
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.SpineExact
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.Local
import Canon.Lemmas.Torsion.ExactBlocksClasses

/-!
# The adjoint torsion of an ideal gluing

Let an ideal gluing with torus cusps have a hyperbolic interior and a decoration whose transitions
are the holonomies of the crossings, and let normal loops with non-zero translations represent
curves on the cusps.  The chain map from any triangulation to the spine carries the classes of the
curves and of the tori to multiples of those of the spine, so every adjoint torsion squares to the
square of the scaled gluing determinant by twice the squared areas of the edges.

* `TuraevViro.GluedTetrahedra.Decoration.exists_classImages`: the images of the classes.
* `TuraevViro.GluedTetrahedra.Decoration.sq_eq_of_isAdjointTorsion`: every torsion.
* `TuraevViro.GluedTetrahedra.Decoration.exists_isAdjointTorsion`: a torsion.
* `TuraevViro.GluedTetrahedra.Decoration.isAdjointTorsion_eq_or_neg`: no other up to sign.
-/

noncomputable section

open Set Matrix Hyperbolic Torsion
open scoped Classical MatrixGroups

attribute [-simp] CategoryTheory.End.mul_def CategoryTheory.End.one_def

namespace TuraevViro.GluedTetrahedra.Decoration

variable {M : Type} [TopologicalSpace M] {T : GluedTetrahedra M} (D : T.Decoration)
  (hT : T.IsTorusCusped) (S : Hyperbolic.CompleteStructure (IdealDeveloping.InteriorSpace T))
  {x₀ : M} (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t))
  (ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
  (hA : ∀ t b, D.adTrans t b = TriangulationB.coeffHom (adjointPSL.comp ρ) (T.sideLoop γ t b))
  {n : ℕ} (c : Fin n ≃ T.Cusp) (μ : Fin n → C(Circle, M)) (L : Fin n → T.CuspLoop)
  (hL : ∀ i, (L i).Represents (μ i))
  (htr : ∀ i, T.cuspPairing D.sideVec (T.complexFlux (loopFlux (L i))) ≠ 0)

include hT S hA hL htr in
/-- **The images of the classes of a triangulation.**  A chain map to the spine carries the curves
to multiples of the fluxes of the loops, up to boundaries, and the tori to the same multiples of
the cusps, up to sign. -/
theorem exists_classImages (K : TriangulationB M) (γK : ∀ x, Path.Homotopic.Quotient x₀ x)
    (hK : ∀ i, ∀ x ∈ T.cuspTorus (c i), ∃ s ∈ K.faces,
      K.carrier s ⊆ T.cuspTorus (c i) ∧ x ∈ K.carrier s)
    (u : Fin n → Fin K.numVertices → Fin 3 → ℂ)
    (hu0 : ∀ i x, K.vertex x ∈ T.cuspTorus (c i) → u i x ≠ 0)
    (hu : ∀ i x y, {x, y} ∈ K.faces → K.carrier {x, y} ⊆ T.cuspTorus (c i) →
      (adjointPSL (ρ (K.edgeLoop γK x y)) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ u i x = u i y)
    (m : Fin n → ℕ) (v : ∀ i, Fin (m i + 1) → Fin K.numVertices) (cK : Fin n → C(Circle, M))
    (ε : Fin n → K.Simplex 2 → ℤ)
    (hdata : ∀ i, K.IsEdgeLoop (T.cuspTorus (c i)) (v i) (cK i) ∧
      (cK i).HomotopicWith (μ i) (fun l => ∀ θ, l θ ∈ T.cuspTorus (c i)) ∧
      K.IsTriangleSigning (T.cuspTorus (c i)) (ε i))
    (hcyc : ∀ i, K.twistedBoundary (adjointPSL.comp ρ) γK 1 *ᵥ
      (fun q => (ε i q.1 : ℂ) * u i (q.1.vertex 0) q.2) = 0) :
    ∃ f : ∀ k, Matrix (T.SpineCell k) (K.Simplex k) (LoopRing x₀),
      (∀ k, spineMatrix γ hT.1 k * f (k + 1) = f k * K.universalBoundary γK k) ∧
      (∀ q, ∑ p, TriangulationB.augmentation x₀ (f 0 p q) = 1) ∧
      ∀ i, ∃ s s' : ℂ, s ≠ 0 ∧ (s' = s ∨ s' = -s) ∧
        (∃ w, Matrix.comp _ _ _ _ ℂ ((spineMatrix γ hT.1 1).map
            (representationBlocks (TriangulationB.coeffHom (adjointPSL.comp ρ)))) *ᵥ w =
          Matrix.comp _ _ _ _ ℂ ((f 1).map
              (representationBlocks (TriangulationB.coeffHom (adjointPSL.comp ρ)))) *ᵥ
              K.edgeLoopChain (v i) (u i) -
            s • fun q => D.faceVec (T.complexFlux (loopFlux (L i))) q.1 q.2) ∧
        Matrix.comp _ _ _ _ ℂ ((f 2).map
            (representationBlocks (TriangulationB.coeffHom (adjointPSL.comp ρ)))) *ᵥ
            (fun q => (ε i q.1 : ℂ) * u i (q.1.vertex 0) q.2) =
          s' • D.discChain (Sum.elim (fun v => if CuspVertex.cusp T v = c i then 1 else 0) 0) := by
  have hI := hT.1.1
  obtain ⟨C, hC, p, hp, c₀, hc₀⟩ := IdealDeveloping.exists_convexCover hI S x₀
  have hri := IdealDeveloping.unroot_retract hI
  have hf : ((IdealDeveloping.unroot hI).comp p) c₀ = x₀ := by
    rw [ContinuousMap.comp_apply, hc₀, hri]
  have hloc : T.HasLocalCharts γ := hasLocalCharts γ
  have hexact := isAugmentedExact_spineMatrix γ hT.1 hC hp _ _ hri c₀ hc₀ hloc hI
  have : T2Space M := SpineCalculus.t2Space T
  have hKall : ∀ a, ∀ y ∈ T.cuspTorus a, ∃ s ∈ K.faces,
      K.carrier s ⊆ T.cuspTorus a ∧ y ∈ K.carrier s := fun a => by
    obtain ⟨i, rfl⟩ := c.surjective a
    exact hK i
  obtain ⟨Ls, hLs, hclass, hchain⟩ :=
    exists_simplexFlagLifts γ hT.1 hC c₀ hp _ _ hri hc₀ hf K γK hloc
  obtain ⟨pick, δ₀, hδ₀, hpick, hdeg⟩ :=
    D.exists_pick_discClass γ hT.1 hA hloc hC ((IdealDeveloping.unroot hI).comp p) c₀ hf K γK hKall
  obtain ⟨N₁, hN₁⟩ := hchain pick hδ₀ hpick
  have hdisc := fun i => hdeg (c i) (ε i) (hdata i).2.2 Ls hLs fun s t => hclass 2 s t
  choose N₀ k hk hdiscEq using hdisc
  set N := max N₁ (Finset.univ.sup N₀) with hN
  obtain ⟨hfmul, hfaug, -⟩ := hN₁ N (le_max_left _ _)
  refine ⟨fun j => flagMatrix γ hT.1 hC ((IdealDeveloping.unroot hI).comp p) c₀ hf pick K Ls N j,
    hfmul, hfaug, fun i => ?_⟩
  obtain ⟨s, hs, hsu, hw⟩ := D.exists_loopImage γ hA hloc hT.1 K γK hexact _ _ (hfmul 0) hfaug
    (hK i) (u i) (hu0 i) (hu i) (v i) (cK i) (μ i) (hdata i).1 (hdata i).2.1 (L i) (hL i) (htr i)
  refine ⟨s, s * k i, hs, ?_, hw, ?_⟩
  · rcases hk i with e | e <;> simp [e]
  · have hz : (fun q : K.Simplex 2 × Fin 3 => (ε i q.1 : ℂ) * u i (q.1.vertex 0) q.2) =
        s • fun q : K.Simplex 2 × Fin 3 => (ε i q.1 : ℂ) * D.cuspVec γ
          (TriangulationB.coeffHom (adjointPSL.comp ρ)) (γK (K.vertex (q.1.vertex 0))) q.2 := by
      funext q
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases hq : K.carrier q.1.1 ⊆ T.cuspTorus (c i)
      · rw [hsu (q.1.vertex 0) (hq (K.vertex_mem_carrier (Finset.orderEmbOfFin_mem _ _ _))),
          Pi.smul_apply, smul_eq_mul, mul_left_comm]
      · rw [((hdata i).2.2 q.1).2 hq]
        simp
    have hzero := hcyc i
    rw [hz, K.twistedBoundary_eq_comp, mulVec_smul, smul_eq_zero, or_iff_right hs] at hzero
    rw [hz, mulVec_smul, hdiscEq i N
      (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _)) (hfmul 1) hzero,
      smul_smul]

variable {Γ : FundamentalGroup M x₀ →* Matrix (Fin 3) (Fin 3) GaussianInt} {G : SL(2, ℂ)}
  (hΓ : ∀ x, Torsion.IsParityTriangular ![false, true, false] ![false, true, false] (Γ x))
  (hG : ∀ x, (Γ x).map GaussianInt.toComplex * adjointMatrixHom G =
    adjointMatrixHom G * (adjointPSL (ρ x) : Matrix (Fin 3) (Fin 3) ℂ))
  (e : T.Tet ≃ T.Edge) (r : Fin n ↪ T.Tet)
  (hc : ∀ i, T.cuspAt ((L i).step 0).1 (((L i).step 0).2 0) = c i)
  (hinc : (Matrix.of fun k h => (T.cuspIncidence h (e (r k)) : ℂ)).sqDet = 4)
  (hdet : (D.scaledMatrix e r L).det ≠ 0)

include hT S hA hL htr hΓ hG hc hinc hdet in
/-- **Every adjoint torsion squares to the square of the scaled determinant** by twice the
squared areas of the edges. -/
theorem sq_eq_of_isAdjointTorsion {τ : ℂ}
    (hτ : TriangulationB.IsAdjointTorsion ρ (fun i => T.cuspTorus (c i)) μ τ) :
    τ ^ 2 = ((D.scaledMatrix e r L).det / (2 * ∏ x, D.edgeAreaSq x)) ^ 2 := by
  obtain ⟨K, γK, N, eK, hbK, u, m, v, cK, ε, z₁, z₂, hK, hu0, hu, hdata, hz, rfl⟩ := hτ
  obtain ⟨hK', htK, hzK⟩ := K.exists_blocks_basis γK (adjointPSL.comp ρ) eK hbK
  have hcyc : ∀ i, K.twistedBoundary (adjointPSL.comp ρ) γK 1 *ᵥ
      (fun q => (ε i q.1 : ℂ) * u i (q.1.vertex 0) q.2) = 0 := by
    intro i
    have h := d_iCycles_apply (K.twistedChainComplex (adjointPSL.comp ρ) γK) 2 1 (z₂ i)
    rw [(hz i).2.2.1] at h
    exact (matrixComplex_d_apply (fun k => K.twistedBoundary (adjointPSL.comp ρ) γK k)
      (fun k => K.twistedBoundary_mul_twistedBoundary (adjointPSL.comp ρ) γK k) 1 _).symm.trans h
  obtain ⟨f, hf, hf0, himg⟩ := D.exists_classImages hT S γ ρ hA c μ L hL htr K γK hK u hu0 hu m v
    cK ε hdata hcyc
  choose s s' hs hs' himg₁ himg₂ using himg
  let eN : ∀ i, T.SpineCell i × Fin 3 ≃ Fin (Fintype.card (T.SpineCell i × Fin 3)) :=
    fun i => Fintype.equivFin _
  obtain ⟨hb, y₁, y₂, hy₁, hy₂, ht⟩ := D.exists_torsion_sq_spineBlocks γ hT.1 hA hT e r L c hc
    hinc htr hdet eN
  choose z₁' hz₁' hz₁h using fun i => hzK 1 (z₁ i)
  choose z₂' hz₂' hz₂h using fun i => hzK 2 (z₂ i)
  have hI := hT.1.1
  obtain ⟨C, hC, p, hp, c₀, hc₀⟩ := IdealDeveloping.exists_convexCover hI S x₀
  have hexact := isAugmentedExact_spineMatrix γ hT.1 hC hp _ _ (IdealDeveloping.unroot_retract hI)
    c₀ hc₀ (hasLocalCharts γ) hI
  rw [← htK, ← ht]
  refine torsion_sq_eq_of_classes (representationBlocks (TriangulationB.coeffHom (adjointPSL.comp
      ρ)))
    (representationBlocks Γ) GaussianInt.toComplex (adjointMatrixHom G)
    (isParityTriangular_representationBlocks Γ hΓ)
    (representationBlocks_comm GaussianInt.toComplex Γ _ _ hG)
    (Or.inl (by simpa [adjointPSL] using det_adjointPSL (G : Matrix.ProjectiveSpecialLinearGroup
        (Fin 2) ℂ)))
    (TriangulationB.augmentation x₀) hexact
    (IdealDeveloping.isAugmentedExact_universalBoundary hI S K γK) f hf hf0 eN eK hb hK'
    y₁ y₂ z₁' z₂' (fun i q => D.faceVec (T.complexFlux (loopFlux (L i))) q.1 q.2)
    (fun i => D.discChain (Sum.elim (fun v => if CuspVertex.cusp T v = c i then 1 else 0) 0))
    (fun i => K.edgeLoopChain (v i) (u i))
    (fun i q => (ε i q.1 : ℂ) * u i (q.1.vertex 0) q.2)
    (fun i => (hy₁ i).1) (fun i => (hy₂ i).1)
    (fun i => (hz₁' i).trans (hz i).1) (fun i => (hz₂' i).trans (hz i).2.2.1)
    (fun i => (hy₁ i).2) (fun i => (hy₂ i).2)
    (fun i => hz₁h i _ (hz i).2.1) (fun i => hz₂h i _ (hz i).2.2.2) s s' hs hs' himg₁
    (fun i => ⟨0, by rw [himg₂ i, sub_self, mulVec_zero]⟩)
    (max 2 K.numVertices) (le_max_left _ _) (fun j hj => ?_) fun j hj => ?_
  · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 3 := ⟨j - 3, by omega⟩
    exact inferInstanceAs (IsEmpty Empty)
  · exact K.isEmpty_simplex_of_numVertices_le (by omega)

include hT S hA hL htr hc hinc hdet in
/-- **An adjoint torsion exists** in the tori of the cusps and the curves. -/
theorem exists_isAdjointTorsion (hμ : ∀ i θ, μ i θ ∈ T.cuspTorus (c i)) :
    ∃ τ, TriangulationB.IsAdjointTorsion ρ (fun i => T.cuspTorus (c i)) μ τ := by
  have hI := hT.1.1
  have hloc : T.HasLocalCharts γ := hasLocalCharts γ
  obtain ⟨C, hC, p, hp, c₀, hc₀⟩ := IdealDeveloping.exists_convexCover hI S x₀
  have hexact := isAugmentedExact_spineMatrix γ hT.1 hC hp _ _ (IdealDeveloping.unroot_retract hI)
    c₀ hc₀ hloc hI
  obtain ⟨K, γK, m, v, cK, ε, hK, hu0, hu, hdata, hz⟩ :=
    D.exists_adjointData γ hA hloc hT.1 c μ hμ L hL
  obtain ⟨f, hf, hf0, himg⟩ := D.exists_classImages hT S γ ρ hA c μ L hL htr K γK hK _ hu0 hu m v
    cK ε hdata fun i => (hz i).2
  choose s s' hs hs' himg₁ himg₂ using himg
  obtain ⟨hb, y₁, y₂, hy₁, hy₂, -⟩ := D.exists_torsion_sq_spineBlocks γ hT.1 hA hT e r L c hc hinc
    htr hdet fun i => Fintype.equivFin _
  let B := fun k => Matrix.comp _ _ _ _ ℂ ((K.universalBoundary γK k).map
    (representationBlocks (TriangulationB.coeffHom (adjointPSL.comp ρ))))
  have hB : ∀ k, B k * B (k + 1) = 0 := comp_map_mul_eq_zero _ _ (K.universalBoundary_mul γK)
  have hcyc : ∀ (k : ℕ) (x : K.Simplex (k + 1) × Fin 3 → ℂ),
      K.twistedBoundary (adjointPSL.comp ρ) γK k *ᵥ x = 0 →
        ∃ z, ((matrixComplex B hB).iCycles (k + 1)).hom z = x := fun k x hx =>
    exists_cycle_of_d_eq_zero (C := matrixComplex B hB) k x <|
      (matrixComplex_d_apply B hB k x).trans <| Eq.trans
        (congrArg (fun M => M *ᵥ x) (K.twistedBoundary_eq_comp (adjointPSL.comp ρ) γK k).symm) hx
  choose z₁ hz₁ using fun i => hcyc 0 _ (hz i).1
  choose z₂ hz₂ using fun i => hcyc 1 _ (hz i).2
  obtain ⟨h', hh₁, hh₂⟩ := exists_homology_basis_of_classes
    (representationBlocks (TriangulationB.coeffHom (adjointPSL.comp ρ)))
    (TriangulationB.augmentation x₀) hexact
    (IdealDeveloping.isAugmentedExact_universalBoundary hI S K γK) f hf hf0 hb y₁ y₂ z₁ z₂
    (fun i q => D.faceVec (T.complexFlux (loopFlux (L i))) q.1 q.2)
    (fun i => D.discChain (Sum.elim (fun v => if CuspVertex.cusp T v = c i then 1 else 0) 0))
    _ _ (fun i => (hy₁ i).1) (fun i => (hy₂ i).1) hz₁ hz₂
    (fun i => (hy₁ i).2) (fun i => (hy₂ i).2) s s' hs
    (fun i => by rcases hs' i with e | e <;> simp [e, hs i]) himg₁
    fun i => ⟨0, by rw [himg₂ i, sub_self, mulVec_zero]⟩
  let eK : ∀ k, K.Simplex k × Fin 3 ≃ Fin (Fintype.card (K.Simplex k × Fin 3)) :=
    fun k => Fintype.equivFin _
  obtain ⟨hK', -, hzK⟩ := K.exists_twisted_basis γK (adjointPSL.comp ρ) eK h'
  choose w₁ hw₁ hw₁h using fun i => hzK 1 (z₁ i)
  choose w₂ hw₂ hw₂h using fun i => hzK 2 (z₂ i)
  exact ⟨_, K, γK, _, eK, hK', _, m, v, cK, ε, w₁, w₂, hK, hu0, hu, hdata,
    fun i => ⟨(hw₁ i).trans (hz₁ i), hw₁h i _ (hh₁ i), (hw₂ i).trans (hz₂ i), hw₂h i _ (hh₂ i)⟩,
    rfl⟩

include hT S hA hL htr hΓ hG hc hinc hdet in
/-- **The adjoint torsion is unique up to sign.** -/
theorem isAdjointTorsion_eq_or_neg {τ τ' : ℂ}
    (hτ : TriangulationB.IsAdjointTorsion ρ (fun i => T.cuspTorus (c i)) μ τ)
    (hτ' : TriangulationB.IsAdjointTorsion ρ (fun i => T.cuspTorus (c i)) μ τ') :
    τ' = τ ∨ τ' = -τ :=
  sq_eq_sq_iff_eq_or_eq_neg.1
    ((D.sq_eq_of_isAdjointTorsion hT S γ ρ hA c μ L hL htr hΓ hG e r hc hinc hdet hτ').trans
      (D.sq_eq_of_isAdjointTorsion hT S γ ρ hA c μ L hL htr hΓ hG e r hc hinc hdet hτ).symm)

end TuraevViro.GluedTetrahedra.Decoration

end
