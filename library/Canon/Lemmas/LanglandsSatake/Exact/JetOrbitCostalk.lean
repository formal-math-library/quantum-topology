import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.SchubertClauses
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Density
import Canon.Lemmas.LanglandsSatake.Exact.FibreDimension
import Canon.Lemmas.LanglandsSatake.Exact.InvariantCostalk
import Canon.Lemmas.LanglandsStatement.Satake.BoundaryBound
import Canon.Lemmas.LanglandsStatement.Satake.JetTranslation

/-!
# The costalks of a module invariant under jets

A Schubert variety has dimension at least `⟨2ρ, ν⟩`, and the translates by jets of a rational
point of the cell of `ν` are dense in it. So a module on the lattice ambient invariant under the
jets has its costalk at such a point in degrees at least `⟨2ρ, ν⟩`.

## Main results

* `LanglandsSatake.exists_le_topologicalKrullDim_schubertVariety`
* `LanglandsSatake.schubertPoints_subset_image_fibre`: the translates.
* `LanglandsSatake.exists_isGE_costalk_schubertCell`: the costalks.
-/

noncomputable section

universe w w' u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands Topology TopologicalSpace
open LanglandsStatement (MatrixRealisation jacobsonSpace_latticeAmbient)

namespace LanglandsSatake

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  sectionsAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ} {ν : X →+ ℤ}
include hG

/-- A Schubert variety with a point of level `N` has dimension at least `⟨2ρ, ν⟩`. -/
theorem exists_le_topologicalKrullDim_schubertVariety (hν : P.IsDominant ν)
    (hne : (ρ.schubertPoints P N ν).Nonempty) :
    ∃ d : ℕ, (d : ℤ) = ν P.twoRho ∧
      (d : WithBot ℕ∞) ≤ topologicalKrullDim ↥(ρ.schubertVariety P N ν) := by
  have := hG.1
  have := hG.2
  have : NeZero (2 : k) := ⟨two_ne_zero⟩
  obtain ⟨ι, _, D, b, F, n, _, V, μ, htor, -, hsurj, _, hev, -, -, -, -, hpos, hgen, hμ⟩ :=
    P.exists_latticeModel hG
  obtain ⟨d, hd, hdim⟩ := V.exists_pointsDimension_image_arcCell b hsurj
    ((HopfAlgebra.BorelTorus.isDominant_iff hev hpos).1 hν) hgen hμ
  refine ⟨d, by rw [hd, RootPairing.Base.posRootPairing, hev,
    HopfAlgebra.BorelTorus.twoRho_eq hpos], ?_⟩
  rw [← HopfAlgebra.BorelTorus.arcOrbit_eq_image_arcCell hev htor, pointsDimension] at hdim
  rw [← hdim]
  refine (topologicalKrullDim_le_levelPoints P hG ρ fun y hy =>
    ρ.exists_isBounded_of_mem_closure hG P hne (subset_closure hy)).trans ?_
  exact topologicalKrullDim_mono (s := ρ.levelPoints N (P.arcOrbit ν))
    fun x hx => ((ρ.schubertCell_inter_closedPoints hG P hν).superset hx).1.1

/-- A point of an orbit is a translate by a jet of any closed point of its cell. -/
theorem exists_jetTranslation_apply_eq (hν : P.IsDominant ν) {x y : (ρ.latticeAmbient N k).left}
    (hx : x ∈ ρ.schubertCell P N ν) (hxc : IsClosed ({x} : Set (ρ.latticeAmbient N k).left))
    (hy : y ∈ ρ.schubertPoints P N ν) :
    ∃ φ : JetAlgebra k H (2 * N) →ₐ[k] k, (ρ.jetTranslation N φ).hom.left x = y := by
  obtain ⟨g, ⟨hg, a, ha⟩, rfl⟩ := (ρ.schubertCell_inter_closedPoints hG P hν).subset ⟨hx, hxc⟩
  obtain ⟨g', ⟨hg', a', ha'⟩, rfl⟩ := hy
  obtain ⟨c, hc⟩ := loopQuotientPoint_ground_eq_iff.1 ha
  let h := a' * a⁻¹
  have hb : ρ.IsBounded N (ArcGroup.toLoopGroup k H k h * g) := by
    simpa using hg.arc_mul_mul_arc h 1
  have hcl : loopQuotientPoint k H (CommAlgCat.of k k) g' =
      loopQuotientPoint k H (CommAlgCat.of k k) (ArcGroup.toLoopGroup k H k h * g) := by
    refine Eq.trans (Eq.symm ha') (loopQuotientPoint_ground_eq_iff.2 ⟨c, ?_⟩)
    rw [eq_inv_mul_iff_mul_eq] at hc
    rw [← hc, map_mul, map_inv]
    group
  have hmove := ρ.jetTranslation_loopClosedPoint N h (x := g) fun j =>
    ((ρ.isBounded_iff N).1 hg j).1
  exact ⟨_, hmove.trans ((ρ.loopClosedPoint_eq_iff_class hG P hg' hb).2 hcl).symm⟩

/-- The points of an orbit lie in the image of the fibre over any closed point of its cell. -/
theorem schubertPoints_subset_image_fibre (hν : P.IsDominant ν) {x : (ρ.latticeAmbient N k).left}
    (hx : x ∈ ρ.schubertCell P N ν) (hxc : IsClosed ({x} : Set (ρ.latticeAmbient N k).left)) :
    ρ.schubertPoints P N ν ⊆ (ρ.ambientAction N).left ''
      ((ρ.ambientProjection N (JetAlgebra k H (2 * N))).left ⁻¹' {x}) := by
  intro y hy
  obtain ⟨φ, rfl⟩ := exists_jetTranslation_apply_eq hG P ρ hν hx hxc hy
  refine ⟨(ρ.jetSlice N φ).left x, ?_, ?_⟩
  · change (ρ.ambientProjection N _).left ((ρ.jetSlice N _).left _) = _
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ρ.jetSlice_projection, Over.id_left]
    rfl
  · rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ρ.jetSlice_action]

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf
    (ρ.latticeAmbient N k)))]
  [HasDerivedCategory.{w'}
    (SheafOfModules.{u} (differentialOperatorSheaf (Over.mk (𝟙 (Spec (CommRingCat.of k))))))]
  [Smooth (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom]
  [QuasiCompact (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom]

/-- **Costalks of modules invariant under jets.** At a rational point of the cell of a dominant `ν`
the costalk of a module invariant under the jets is in degrees at least `⟨2ρ, ν⟩`. -/
theorem exists_isGE_costalk_schubertCell
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hinv : IsInvariantAlong (ρ.ambientAction N)
      (ρ.ambientProjection N (JetAlgebra k H (2 * N))) M)
    (hν : P.IsDominant ν) (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ ρ.latticeAmbient N k)
    (hx : x.left (IsLocalRing.closedPoint k) ∈ ρ.schubertCell P N ν) :
    ∃ δ : ℕ, (δ : ℤ) = ν P.twoRho ∧
      ((shriekPullback x).obj ((DerivedCategory.singleFunctor _ 0).obj M)).IsGE (δ : ℤ) := by
  have := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have := JetAlgebra.isDomain_of_smooth k H (2 * N)
  have := ρ.smooth_latticeAmbient_jets (k := k) N
  have := ρ.smooth_ambientAction N
  have := ρ.smooth_ambientProjection N
  have hxc : IsClosed ({x.left (IsLocalRing.closedPoint k)} : Set (ρ.latticeAmbient N k).left) :=
    (pointEquivClosedPoint (ρ.latticeAmbient N k).hom ⟨x.left, Over.w x⟩).2
  have hne : (ρ.schubertPoints P N ν).Nonempty :=
    have hmem := (ρ.schubertCell_inter_closedPoints hG P hν).subset ⟨hx, hxc⟩
    hmem.elim fun g hg => ⟨_, g, hg.1, rfl⟩
  obtain ⟨δ, hδ, hdim⟩ := exists_le_topologicalKrullDim_schubertVariety hG P ρ hν hne
  have hsub : ρ.schubertVariety P N ν ⊆ closure ((ρ.ambientAction N).left ''
      ((ρ.ambientProjection N (JetAlgebra k H (2 * N))).left ⁻¹'
        {x.left (IsLocalRing.closedPoint k)})) :=
    closure_mono (schubertPoints_subset_image_fibre hG P ρ hν hx hxc)
  have hpre := ρ.isPreirreducible_preimage_projection (K := JetAlgebra k H (2 * N)) N hxc
  obtain ⟨_, z, hz, -⟩ := hne.mono (schubertPoints_subset_image_fibre hG P ρ hν hx hxc)
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober ⟨⟨z, hz⟩, hpre⟩ (hxc.preimage
    (ρ.ambientProjection N (JetAlgebra k H (2 * N))).left.continuous)
  rw [← hξ, closure_image_closure (ρ.ambientAction N).left.continuous, Set.image_singleton]
    at hsub
  exact ⟨δ, hδ, isGE_shriekPullback_of_isInvariantAlong hinv x hξ.mem (hsub hx.1)
    (hdim.trans (topologicalKrullDim_mono hsub))⟩

end LanglandsSatake

end
