/-
The maps of changes of the circles are homotopic to homogeneous maps.
-/
import Canon.Lemmas.FloerTheory.ConjugationDegree.Proofs.StripMoves
import Canon.Lemmas.FloerTheory.ConjugationDegree.Triangle
import Canon.Lemmas.FloerTheory.GradingDefect.Proofs.CommonSurface
import Canon.Lemmas.FloerTheory.TriangleEdges.FreeLoops
import Canon.Lemmas.FloerTheory.TriangleEdges.Reduction
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.HS.PairData

/-!
# The degree of triangle maps

The top generator is a combination of torsion corners of one degree in one `Spin^c` structure, and
every such corner has loops with all jumps across either of the two equivalent families.  So two
triangles of index zero through its corners shift a relative degree of a torsion structure alike,
and the triangle maps of isotopies and handleslides are homotopic to homogeneous maps.

## Main results

* `FloerTheory.ConjugationDegree.isHomogeneousUpToHomotopy_upper`,
  `FloerTheory.ConjugationDegree.isHomogeneousUpToHomotopy_lower`: the two kinds of moves.
-/

open scoped Manifold ContDiff
open Set Function Metric FloerAnalysis HeegaardFloer
open KnotFloer (IsHomogeneous)

noncomputable section

namespace FloerTheory.ConjugationDegree

variable {X : BasedThreeManifold} {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}

section Loops

variable {D : AnalyticDiagram X.orientation} {a b : Fin (D.genus + 1 - 1) → Circle → D.Surface}
  {q : D.SymProduct} (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
  (hq : q ∈ torus (range ∘ a) ∩ torus (range ∘ b))
include ha hb hq

/-- A corner of two families has loops with all jumps across a family of which the windings are
among those of the other. -/
theorem exists_loop (h : AreEquivalentFamilies D.basepoint a b ∨
      AreEquivalentFamilies D.basepoint b a) :
    (∀ p : Fin (D.genus + 1 - 1) → ℤ, ∃ π : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) q q,
      ∀ g, IsDomain (range ∘ a) (range ∘ b) π g →
        ∀ k t, (∀ j, a k (Circle.exp t) ∉ range (b j)) → HasJump g (a k) t (p k)) ∧
    ∀ p : Fin (D.genus + 1 - 1) → ℤ, ∃ π : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) q q,
      ∀ g, IsDomain (range ∘ a) (range ∘ b) π g →
        ∀ k t, (∀ j, b k (Circle.exp t) ∉ range (a j)) → HasJump g (b k) t (p k) := by
  rcases Nat.eq_zero_or_pos D.genus with h0 | h0
  · have hk : ∀ k : Fin (D.genus + 1 - 1), False := fun k => by
      have := k.isLt
      omega
    let π : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) q q :=
      Quot.mk _ ⟨ContinuousMap.const _ q, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => hq.1,
        fun _ _ _ => hq.2⟩
    exact ⟨fun _ => ⟨π, fun _ _ k => (hk k).elim⟩, fun _ => ⟨π, fun _ _ k => (hk k).elim⟩⟩
  have hS := GradingDefect.isOfType_surface D
  have := INV.compactSpace_surface D.isDiagram
  have hd : 2 ≤ D.genus + 1 - 1 ∨ (D.genus + 1 - 1 = 1 ∧ D.genus ≤ 1) := by omega
  have hae := fun k => (CurveFamily.IsCurveFamily.continuous ha k).isClosedEmbedding
    (ha.injective k) |>.isEmbedding
  have hbe := fun k => (CurveFamily.IsCurveFamily.continuous hb k).isClosedEmbedding
    (hb.injective k) |>.isEmbedding
  have e : windingSpan (range (range ∘ a)) = windingSpan (range (range ∘ b)) := by
    rcases h with h | h
    · exact TriangleEdges.windingSpan_eq_of_areEquivalentFamilies h
    · exact (TriangleEdges.windingSpan_eq_of_areEquivalentFamilies h).symm
  refine ⟨fun p => ?_, fun p => ?_⟩
  · obtain ⟨r, hr⟩ := TriangleEdges.exists_combination_of_windingSpan_le
      (a := fun k => ⟨a k, ha.continuous k⟩) (b := fun k => ⟨b k, hb.continuous k⟩) hae hbe
      e.le p
    obtain ⟨π, hπ⟩ := TriangleEdges.exists_loop_of_combination hS hd ha hb hq hr
    exact ⟨π, fun g hg => (hπ g hg).1⟩
  · obtain ⟨r, hr⟩ := TriangleEdges.exists_combination_of_windingSpan_le
      (a := fun k => ⟨b k, hb.continuous k⟩) (b := fun k => ⟨a k, ha.continuous k⟩) hbe hae
      e.ge p
    obtain ⟨π, hπ⟩ := TriangleEdges.exists_loop_of_combination hS hd ha hb hq
      fun u => (add_comm _ _).trans (hr u)
    exact ⟨π, fun g hg => (hπ g hg).2⟩

end Loops

/-- The basepoint is off the third family. -/
theorem basepoint_notMem_third {D : AnalyticDiagram X.orientation} (T : TripleData D)
    (k : Fin (D.genus + 1 - 1)) : D.basepoint ∉ range (T.third k) := fun hk => by
  obtain ⟨p, hp⟩ := (dense_compl_iUnion_range
    (Diag.isCurveFamily_of_isSmoothEmbedding T.third_isSmoothEmbedding T.third_disjoint)).nonempty
  exact connectedComponentIn_subset _ _ (T.third_component p hp) (mem_iUnion.2 ⟨k, hk⟩)

/-- A non-zero count of triangles comes from a class. -/
theorem exists_class_of_triangleLevelCount {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b c : Fin d → Set S} {z : S}
    {J : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {x y v : SymmetricProductSpace S d} {k : ℤ} (h : triangleLevelCount a b c z J x y v k ≠ 0) :
    ∃ ψ : TriangleClass (torus a) (torus b) (torus c) x y v,
      IsTriangleIndex a b c ψ 0 ∧ IsTriangleMultiplicity z ψ k := by
  obtain ⟨u, ψ, hμ, hn, -⟩ := Set.nonempty_of_ncard_ne_zero fun h0 => h <| by
    rw [triangleLevelCount, h0, Nat.cast_zero]
  exact ⟨ψ, (hμ 0).2 rfl, (hn k).2 rfl⟩

/-- A non-zero term of a sum over the corners of a chain. -/
theorem exists_mem_support_of_sum_ne_zero {Q : Type*} {θ : Q →₀ ZMod 2} {F : Q → ZMod 2}
    (h : (θ.sum fun q e => e * F q) ≠ 0) : ∃ q ∈ θ.support, F q ≠ 0 := by
  obtain ⟨q, hq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨q, hq, right_ne_zero_of_mul hne⟩

/-- A class between two corners on the first surface gives one between the carried points. -/
theorem exists_class_of_holomorphic {D D' : AnalyticDiagram X.orientation}
    {a c : Fin (D.genus + 1 - 1) → Circle → D.Surface} (ha : CurveFamily.IsCurveFamily a)
    (hc : CurveFamily.IsCurveFamily c) {h : D.Surface ≃ₜ D'.Surface}
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm)
    (hl : (range fun i => range (h ∘ a i)) = range (range ∘ D'.lower))
    (hu : (range fun i => range (h ∘ c i)) = range (range ∘ D'.upper)) {z : D.Surface}
    (hz : h z = D'.basepoint) {v v' : D.SymProduct}
    {χ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v v'} {μ k : ℤ}
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ c) χ μ)
    (hk : IsClassMultiplicity (range ∘ a) (range ∘ c) z χ k) {y y' : D'.SymProduct}
    (hy : Carries h v y) (hy' : Carries h v' y') :
    ∃ ψ : WhitneyClass (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper)) y y',
      IsMaslovIndex (range ∘ D'.lower) (range ∘ D'.upper) ψ μ ∧
        IsClassMultiplicity (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint ψ k := by
  obtain ⟨hl', hu', -⟩ := RationalGrading.crossing_families D'
  obtain ⟨g', H₁, H₂, S', ι', α', β', z', hD', B, V, η, h₁, h₂, h₃, h₄, h₅⟩ := D'
  have hd : g' + 1 - 1 = D.genus + 1 - 1 := by
    have hi : Injective fun i => range (h ∘ a i) := fun i i' hii' =>
      Transport.injective_range_of_disjoint ha.disjoint (h.injective.image_injective (by
        simpa only [range_comp] using hii'))
    obtain ⟨τ, -⟩ := Transport.exists_equiv_of_range_eq hi
      (Transport.injective_range_of_disjoint hl'.disjoint) hl
    exact Fin.equiv_iff_eq.1 ⟨τ⟩
  obtain rfl : g' = D.genus := by omega
  let σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S' :=
    { toEquiv := h.toEquiv
      contMDiff_toFun := (Transport.contMDiff_omega hh.1).of_le le_top
      contMDiff_invFun := (Transport.contMDiff_omega hh.2).of_le le_top }
  obtain ⟨π, hπ⟩ := Transport.exists_perm_of_range_eq (σ := ⇑σ) σ.injective ha.disjoint
    hl'.disjoint hl
  obtain ⟨ρ, hρ⟩ := Transport.exists_perm_of_range_eq (σ := ⇑σ) σ.injective hc.disjoint
    hu'.disjoint hu
  have hcarry : ∀ (u : D.SymProduct) (u' : SymmetricProductSpace S' (D.genus + 1 - 1)),
      Carries h u u' → Transport.symMap σ u = u' := by
    rintro u u' ⟨p, τ, hp, hτ⟩
    rw [← hp, ← hτ, Transport.symMap_mk]
    exact (Transport.mk_comp_perm (h ∘ p) τ).symm
  have hA : ∀ i, range (α' i) = σ '' (range ∘ a) (π i) := fun i => by
    simpa [range_comp] using hπ i
  have hB : ∀ i, range (β' i) = σ '' (range ∘ c) (ρ i) := fun i => by
    simpa [range_comp] using hρ i
  have e1 := (Transport.isMaslovIndex_classMap_iff hA hB χ μ).2 hμ
  have e2 := (Transport.isClassMultiplicity_classMap_iff hA hB z χ k).2 hk
  generalize Transport.classMap hA hB v v' χ = ψ at e1 e2
  revert ψ
  rw [hcarry v y hy, hcarry v' y' hy', show σ z = z' from hz]
  exact fun ψ e1 e2 => ⟨ψ, e1, e2⟩

variable (ht : HasTorsionChernClass X.orientation s)
include ht

/-- **The map of a change of the upper circles.** -/
theorem isHomogeneousUpToHomotopy_upper {n n' : FloerVertex X f s}
    (σ : UpperTriangleStep f s n.diagram n.path n'.diagram n'.path)
    {M : n.diagram.Generator → ℤ} {M' : n'.diagram.Generator → ℤ}
    (hM : n.diagram.IsRelativeGrading (n.diagram.spinGenerators s) M)
    (hM' : n'.diagram.IsRelativeGrading (n'.diagram.spinGenerators s) M')
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (hφ : IsUpperChainMap n n' σ φ) :
    IsHomogeneousUpToHomotopy n n' M M' φ := by
  classical
  have := INV.compactSpace_surface n.diagram.isDiagram
  obtain ⟨J₂, ⟨θ, hθ⟩, hfam⟩ := hφ.exists_path
  obtain ⟨K, e⟩ := TriangleEdges.exists_family (hfam θ hθ)
  obtain ⟨hone, M₂, d, hM₂, hθM, -⟩ := hθ
  obtain ⟨ha, hb, hab⟩ := RationalGrading.crossing_families n.diagram
  have hc := Diag.isCurveFamily_of_isSmoothEmbedding σ.third_isSmoothEmbedding σ.third_disjoint
  have hwa := fun k => (notMem_of_mem_offCurves
    (RationalGrading.basepoint_mem_offCurves n.diagram)).1 k
  have hwb := fun k => (notMem_of_mem_offCurves
    (RationalGrading.basepoint_mem_offCurves n.diagram)).2 k
  refine isHomogeneousUpToHomotopy_of_levelMap e fun x y k x' y' k' h₁ h₂ => ?_
  have aux : ∀ (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s) (k : ℤ),
      σ.coefficient K θ x y k ≠ 0 → ∃ (v : ↥(torus (range ∘ n.diagram.lower) ∩
          torus (range ∘ σ.third))), Carries σ.surfaceEquiv v.1 y.1.1 ∧ ∃ q ∈ θ.support,
        triangleLevelCount (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) (range ∘ σ.third)
          n.diagram.basepoint K x.1.1 q.1.1 v.1 (k + (q.2 : ℤ)) ≠ 0 := by
    intro x y k hne
    obtain ⟨v, hv⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero hne)
    rw [ite_eq_right_iff, not_forall] at hv
    obtain ⟨hcv, hv⟩ := hv
    exact ⟨v, hcv, exists_mem_support_of_sum_ne_zero hv⟩
  obtain ⟨v, hv, q, hq, hqn⟩ := aux x y k h₁
  obtain ⟨v', hv', q', hq', hqn'⟩ := aux x' y' k' h₂
  obtain ⟨ψ, hψ, hψn⟩ := exists_class_of_triangleLevelCount hqn
  obtain ⟨ψ', hψ', hψn'⟩ := exists_class_of_triangleLevelCount hqn'
  obtain ⟨φ₁, μ, m, hμ, hm⟩ := exists_class x.2 x'.2
  obtain ⟨π, ν, m₂, hν, hm₂⟩ := hone q.1 q'.1 (hθM q hq).1 (hθM q' hq').1
  obtain ⟨χ, μ', m', hμ', hm', hdiff⟩ := exists_class_third_of_torsion_second ha hb hc hab
    σ.transverse_upper σ.transverse_lower hwa hwb (basepoint_notMem_third σ.toTripleData)
    x.1.2 q.1.2 v.2 v'.2 hμ hm hν hm₂ hψ hψn hψ' hψn' (hθM q hq).1
    (exists_loop hb hc q.1.2 (.inl σ.isEquivalent)).1
  obtain ⟨ξ, hξμ, hξn⟩ := exists_class_of_holomorphic ha hc σ.holomorphic σ.lower_eq σ.upper_eq
    σ.inclusion_eq.2 hμ' hm' hv hv'
  have e₁ := sub_eq_shiftedIndex ht hM' y.2 y'.2 ξ hξμ hξn
  have e₂ := sub_eq_shiftedIndex ht hM x.2 x'.2 φ₁ hμ hm
  have e₃ := hM₂ q.1 q'.1 (hθM q hq).1 (hθM q' hq').1 π ν m₂ hν hm₂
  have e₄ := (hθM q hq).2
  have e₅ := (hθM q' hq').2
  omega

/-- **The map of a change of the lower circles.** -/
theorem isHomogeneousUpToHomotopy_lower {n n' : FloerVertex X f s}
    (σ : LowerTriangleStep f s n.diagram n.path n'.diagram n'.path)
    {M : n.diagram.Generator → ℤ} {M' : n'.diagram.Generator → ℤ}
    (hM : n.diagram.IsRelativeGrading (n.diagram.spinGenerators s) M)
    (hM' : n'.diagram.IsRelativeGrading (n'.diagram.spinGenerators s) M')
    {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (hφ : IsLowerChainMap n n' σ φ) :
    IsHomogeneousUpToHomotopy n n' M M' φ := by
  classical
  have := INV.compactSpace_surface n.diagram.isDiagram
  obtain ⟨J₂, ⟨θ, hθ⟩, hfam⟩ := hφ.exists_path
  obtain ⟨K, e⟩ := TriangleEdges.exists_family (hfam θ hθ)
  obtain ⟨hone, M₂, d, hM₂, hθM, -⟩ := hθ
  obtain ⟨ha, hb, hab⟩ := RationalGrading.crossing_families n.diagram
  have hc := Diag.isCurveFamily_of_isSmoothEmbedding σ.third_isSmoothEmbedding σ.third_disjoint
  have hwa := fun k => (notMem_of_mem_offCurves
    (RationalGrading.basepoint_mem_offCurves n.diagram)).1 k
  have hwb := fun k => (notMem_of_mem_offCurves
    (RationalGrading.basepoint_mem_offCurves n.diagram)).2 k
  refine isHomogeneousUpToHomotopy_of_levelMap e fun x y k x' y' k' h₁ h₂ => ?_
  have aux : ∀ (x : n.diagram.spinGenerators s) (y : n'.diagram.spinGenerators s) (k : ℤ),
      σ.coefficient K θ x y k ≠ 0 → ∃ (v : ↥(torus (range ∘ σ.third) ∩
          torus (range ∘ n.diagram.upper))), Carries σ.surfaceEquiv v.1 y.1.1 ∧ ∃ q ∈ θ.support,
        triangleLevelCount (range ∘ σ.third) (range ∘ n.diagram.lower) (range ∘ n.diagram.upper)
          n.diagram.basepoint K q.1.1 x.1.1 v.1 (k + (q.2 : ℤ)) ≠ 0 := by
    intro x y k hne
    obtain ⟨v, hv⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero hne)
    rw [ite_eq_right_iff, not_forall] at hv
    obtain ⟨hcv, hv⟩ := hv
    exact ⟨v, hcv, exists_mem_support_of_sum_ne_zero hv⟩
  obtain ⟨v, hv, q, hq, hqn⟩ := aux x y k h₁
  obtain ⟨v', hv', q', hq', hqn'⟩ := aux x' y' k' h₂
  obtain ⟨ψ, hψ, hψn⟩ := exists_class_of_triangleLevelCount hqn
  obtain ⟨ψ', hψ', hψn'⟩ := exists_class_of_triangleLevelCount hqn'
  obtain ⟨φ₁, μ, m, hμ, hm⟩ := exists_class x.2 x'.2
  obtain ⟨π, ν, m₂, hν, hm₂⟩ := hone q.1 q'.1 (hθM q hq).1 (hθM q' hq').1
  have hca : CurveFamily.Crosses σ.third n.diagram.lower :=
    Duality.crosses_symm σ.transverse_lower
  have hcb : CurveFamily.Crosses σ.third n.diagram.upper :=
    Duality.crosses_symm σ.transverse_upper
  obtain ⟨χ, μ', m', hμ', hm', hdiff⟩ := exists_class_third_of_torsion_first hc ha hb hca
    hab hcb (basepoint_notMem_third σ.toTripleData) hwa hwb
    q.1.2 x.1.2 v.2 v'.2 hν hm₂ hμ hm hψ hψn hψ' hψn' (hθM q hq).1
    (exists_loop hc ha q.1.2 (.inr σ.isEquivalent)).2
  obtain ⟨ξ, hξμ, hξn⟩ := exists_class_of_holomorphic hc hb σ.holomorphic σ.lower_eq σ.upper_eq
    σ.inclusion_eq.2 hμ' hm' hv hv'
  have e₁ := sub_eq_shiftedIndex ht hM' y.2 y'.2 ξ hξμ hξn
  have e₂ := sub_eq_shiftedIndex ht hM x.2 x'.2 φ₁ hμ hm
  have e₃ := hM₂ q.1 q'.1 (hθM q hq).1 (hθM q' hq').1 π ν m₂ hν hm₂
  have e₄ := (hθM q hq).2
  have e₅ := (hθM q' hq').2
  omega

end FloerTheory.ConjugationDegree
