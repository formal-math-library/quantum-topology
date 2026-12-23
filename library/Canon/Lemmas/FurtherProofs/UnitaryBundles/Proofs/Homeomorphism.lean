/-
The moduli space of semistable bundles is the space of classes of representations.
-/
import Canon.Lemmas.FurtherProofs.ThetaMetric.SurfaceGroup
import Canon.Lemmas.FurtherProofs.UnitaryBundles.MemberCharts
import Canon.Lemmas.FurtherProofs.UnitaryBundles.ModuliStructure
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Proofs.ModuliPoints
import Canon.Lemmas.StatementNotions.PairingForm.GroupIsomorphism

/-!
# The moduli space as the space of classes of representations

A quotient of an atlas of theta functions for the stack of semistable bundles is homeomorphic to the
space of classes of representations of the surface group in the compact group.  The charts of the
quotient, their functions and the complex structure on the manifold of irreducible classes are those
of the flat bundles of the representations.

## Main results

* `UnitaryBundles.exists_homeomorph`
-/

noncomputable section

open TensorProduct Filter Topology Polynomial BundleQuotient QuantumRep.SUn UpperHalfPlane
open FlatConnection Goldman RightComodule LowDimensionalTopology.TwistedHodge FurtherProofs.LaszloSection
open CategoryTheory AlgebraicGeometry ClassicalLanglands CharacterVariety StatementNotions ThetaMetric
open LaszloTheta
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCover)
open HopfAlgebra (IsComplexification)
open scoped ContDiff Manifold MatrixGroups

namespace UnitaryBundles

/-- An isomorphism of groups gives a homeomorphism of the spaces of classes. -/
theorem exists_homeomorph_homConj {π π' G : Type*} [Group π] [Group π'] [Group G]
    [TopologicalSpace G] (e : π' ≃* π) :
    letI : TopologicalSpace (HomConj π G) := homConjTopology π G
    letI : TopologicalSpace (HomConj π' G) := homConjTopology π' G
    ∃ Ψ : HomConj π' G ≃ₜ HomConj π G,
      ∀ φ : π →* G, Ψ (HomConj.mk (φ.comp e.toMonoidHom)) = HomConj.mk φ := by
  let _ := Goldman.homTopology π G
  let _ := Goldman.homTopology π' G
  let _ : TopologicalSpace (HomConj π G) := homConjTopology π G
  let _ : TopologicalSpace (HomConj π' G) := homConjTopology π' G
  exact ⟨{
    toFun := Quotient.map (fun φ => φ.comp e.symm.toMonoidHom) fun _ _ ⟨k, h⟩ => ⟨k, by rw [h]; rfl⟩
    invFun := Quotient.map (fun φ => φ.comp e.toMonoidHom) fun _ _ ⟨k, h⟩ => ⟨k, by rw [h]; rfl⟩
    left_inv := Quotient.ind fun φ => congrArg HomConj.mk (comp_mulEquiv_comp_symm e.symm φ)
    right_inv := Quotient.ind fun φ => congrArg HomConj.mk (comp_mulEquiv_comp_symm e φ)
    continuous_toFun := continuous_coinduced_dom.2
      (continuous_coinduced_rng.comp (continuous_comp_mulEquiv e.symm))
    continuous_invFun := continuous_coinduced_dom.2
      (continuous_coinduced_rng.comp (continuous_comp_mulEquiv e)) },
    fun φ => congrArg HomConj.mk (comp_mulEquiv_comp_symm e φ)⟩

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {X : Over (Spec (CommRingCat.of ℂ))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {U : Cover (mirrorHom h) C.toTwoChartCurve} {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  [Algebra.FinitePresentation ℂ A] {G : Type} [Group G] {ι : G →* WithConv (A →ₐ[ℂ] ℂ)}
  {D : Setting C.toTwoChartCurve A} {L J : Type} [CommRing L] [HopfAlgebra ℂ L]
  {l : J → Fin (D.r * D.e) → Fin D.r → ℂ} {γ : Fin D.a → Fin D.a → L}
  {𝒜 : QuotientCharts L (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := A)) ⋙
    Bun.toBase) J}
  [TopologicalSpace G] [T2Space G] [CompactSpace G]
  {d : ℕ} {V : G →* Matrix.specialUnitaryGroup (Fin D.n) ℂ} {e : RelatorGroup g ≃* SurfaceGroup g}
  {xs : Fin (D.r * D.e) → ℍ} {μ : L →ₗ[ℂ] ℂ} [IsDomain L] [Algebra.FiniteType ℂ L]
  [∀ i, Algebra.FiniteType ℂ (𝒜.B i)]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ConnectedSpace G] [SimplyConnectedSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- **The moduli space is the space of classes of representations.**  A chart of the quotient holds
the representations for which its equations have no solution, its functions are ratios of the
determinants of these equations, and on the manifold of irreducible classes the complex structure
rotates the periods. -/
theorem exists_homeomorph (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) (hU : U.IsPointed d)
    (hn : IsSharpDegree (mirrorMarking h) D.n (D.m * d).toNat) (hA' : HopfAlgebra.IsReductive ℂ A)
    (hι : IsComplexification ι) (hV : ∀ k i j, (V k).1 i j = (ι k).ofConv (D.c i j))
    (hV' : Function.Injective V)
    (hx : ∀ i, ∃ hz : xs i ∉ U.D₀, U.v₀ ⟨xs i, hz⟩ = D.x i)
    (hirr : D.toBlockRepresentation.IsIrreducible) (hD : D.DetectsSemistable)
    (hγ : IsBlockLinear ℂ D.frameBlock γ) (hμ : IsNormalizedIntegral μ)
    (h𝒜 : D.IsThetaAtlas l γ 𝒜) (hA : 𝒜.IsAtlas) (Q : 𝒜.Quotient) [IsSeparated Q.pt.hom]
    (hline : ∀ T T' : TwoChartTorsor A C.toTwoChartCurve ℂ,
      ∃ F : TwoChartTorsor A C.toTwoChartCurve ℂ[X],
        Nonempty (TwoChartTorsor.Hom (aeval (0 : ℂ)) F T) ∧
          Nonempty (TwoChartTorsor.Hom (aeval (1 : ℂ)) F T')) {π : Type} [Group π]
    (e : π ≃* SurfaceGroup g) :
    letI : TopologicalSpace (HomConj π G) := homConjTopology π G
    let R := fun φ : π →* G => (rep V e φ).value
    let n := (D.m * d).toNat
    ∃ Φ : analyticPoints Q.pt ≃ₜ HomConj π G,
      (∀ (φ : π →* G) (i : J), (sectionEquations (mirrorMarking h) (R φ) n xs (l i)).ker = ⊥ ↔
          ∃ b, Φ (Q.point i b) = HomConj.mk φ) ∧
      (∀ (φ : π →* G) (i j : J) (b : 𝒜.B i →ₐ[ℂ] ℂ)
        (B : Module.End ℂ (Fin (D.r * D.e) → Fin D.n → ℂ)), Φ (Q.point i b) = HomConj.mk φ →
        B ∘ₗ sectionEquations (mirrorMarking h) (R φ) n xs (l i) =
          sectionEquations (mirrorMarking h) (R φ) n xs (l j) → b (𝒜.ratio i j) = B.det) ∧
      ∀ {m : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
        [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
        {p : centralLocus π G → M}, IsSmoothQuotient 𝓘(ℝ, E) (𝓡 m) (centralLocus π G) p →
        ∃ (j : M → analyticPoints Q.pt)
          (I : ∀ y : M, TangentSpace (𝓡 m) y →L[ℝ] TangentSpace (𝓡 m) y),
          (∀ φ : centralLocus π G, Φ (j (p φ)) = HomConj.mk φ.1) ∧ IsComplexStructure (𝓡 m) j I ∧
            IsPeriodRotation E h (fun φ : centralLocus π G => rep V e φ.1) p I := by
  have := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞ (G := G)
  let _ : TopologicalSpace (HomConj π G) := homConjTopology π G
  let _ : TopologicalSpace (HomConj (RelatorGroup g) G) := homConjTopology _ G
  obtain ⟨ε, hε⟩ := exists_pairGenerator_equiv g
  let f : RelatorGroup g ≃* π := ε.trans e.symm
  have hrep (φ : π →* G) : rep V ε (φ.comp f.toMonoidHom) = rep V e φ :=
    Subtype.ext (funext fun o => o.casesOn rfl fun x => by simp [rep, f])
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_point (E := E) hg hh hU hn hA' hι hV hV' hirr hD hγ hμ h𝒜 hA Q
    hline
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_homConj (G := G) f
  have hmk {φ : π →* G} {i : J} {x : 𝒜.B i →ₐ[ℂ] ℂ}
      (hx : U.IsMember ι (φ.comp f.toMonoidHom) x) : Ψ (Φ (Q.point i x)) = HomConj.mk φ := by
    rw [hΦ _ _ _ hx, hΨ]
  have hmem {φ : π →* G} {i : J} {b : 𝒜.B i →ₐ[ℂ] ℂ}
      (hb : Ψ (Φ (Q.point i b)) = HomConj.mk φ) : ∃ y : 𝒜.B i →ₐ[ℂ] ℂ,
        U.IsMember ι (φ.comp f.toMonoidHom) y ∧ Q.point i b = Q.point i y := by
    obtain ⟨k, z, hz⟩ := exists_isMember hg hh hU hι hD hA (φ.comp f.toMonoidHom)
    have h1 : Q.point i b = Q.point k z := Φ.injective (Ψ.injective (hb.trans (hmk hz).symm))
    obtain ⟨y, hy⟩ := hz.exists_isMember hA Q h1
    exact ⟨y, hy, h1.trans (hz.point_eq Q hy)⟩
  refine ⟨Φ.trans Ψ, fun φ i => ?_, fun φ i j b B hb hB => ?_, fun {m M} _ _ _ _ {p} hp => ?_⟩
  · have h1 := exists_isMember_iff hg hh hU hι hV hε hx h𝒜 (φ.comp f.toMonoidHom) i
    rw [hrep] at h1
    exact h1.symm.trans ⟨fun ⟨x, hx⟩ => ⟨x, hmk hx⟩, fun ⟨b, hb⟩ => (hmem hb).imp fun y hy => hy.1⟩
  · obtain ⟨y, hy, h1⟩ := hmem hb
    have h2 := hy.apply_ratio (j := j) (B := B) hg hh hU hV hε hx h𝒜
    rw [hrep] at h2
    rw [(Q.point_eq_iff.1 h1) _ (hA.ratio_mem_invariants i j), h2 hB]
  · have hf (φ : π →* G) : (φ.comp f.toMonoidHom).comp f.symm.toMonoidHom = φ :=
      comp_mulEquiv_comp_symm f φ
    have key {W : Set (RelatorGroup g →* G)} (hW : W = centralLocus (RelatorGroup g) G) {q : W → M}
        (hq : IsSmoothQuotient 𝓘(ℝ, E) (𝓡 m) W q) : ∃ (j : M → analyticPoints Q.pt)
          (I : ∀ y : M, TangentSpace (𝓡 m) y →L[ℝ] TangentSpace (𝓡 m) y),
          (∀ φ : W, Φ (j (q φ)) = HomConj.mk φ.1) ∧ IsComplexStructure (𝓡 m) j I ∧
            IsPeriodRotation E h (fun φ : W => rep V ε φ.1) q I := by
      subst hW
      exact exists_isPeriodRotation hg hh hU hn hA' hι hV hV' hε hirr hD hγ hμ h𝒜 hA Q Φ hΦ hq
    have hS : {φ : RelatorGroup g →* G | φ.comp f.symm.toMonoidHom ∈ centralLocus π G} =
        centralLocus (RelatorGroup g) G := by
      refine Set.ext fun φ => forall_congr' fun k => imp_congr_left ⟨fun h1 => ?_, fun h1 => ?_⟩
      · refine MonoidHom.ext fun γ => ?_
        simpa using DFunLike.congr_fun h1 (f γ)
      · exact congrArg (fun χ : RelatorGroup g →* G => χ.comp f.symm.toMonoidHom) h1
    obtain ⟨j, I, h1, h2, h3⟩ := key hS (isSmoothQuotient_comp_mulEquiv f hp)
    · let F (φ : centralLocus π G) : {φ : RelatorGroup g →* G |
          φ.comp f.symm.toMonoidHom ∈ centralLocus π G} :=
        ⟨φ.1.comp f.toMonoidHom, (congrArg (· ∈ centralLocus π G) (hf φ.1)).mpr φ.2⟩
      have hF (φ : centralLocus π G) :
          p ⟨(F φ).1.comp f.symm.toMonoidHom, (F φ).2⟩ = p φ := congrArg p (Subtype.ext (hf φ.1))
      have h4 : IsPeriodRotation E h ((fun φ => rep V ε φ.1) ∘ F)
          ((fun φ => p ⟨φ.1.comp f.symm.toMonoidHom, φ.2⟩) ∘ F) I := fun a b hab ha hb =>
        h3 (F ∘ a) (F ∘ b) (congrArg F hab) (ha.imp fun s hs => ⟨hs.1, fun γ => hs.2 (f γ)⟩)
          (hb.imp fun s hs => ⟨hs.1, fun γ => hs.2 (f γ)⟩)
      rw [show (fun φ => rep V ε φ.1) ∘ F = fun φ => rep V e φ.1 from funext fun φ => hrep φ.1,
        show (fun φ => p ⟨φ.1.comp f.symm.toMonoidHom, φ.2⟩) ∘ F = p from funext hF] at h4
      exact ⟨j, I, fun φ => (congrArg Ψ ((congrArg (fun y => Φ (j y)) (hF φ)).symm.trans
        (h1 (F φ)))).trans (hΨ φ.1), h2, h4⟩

end UnitaryBundles
