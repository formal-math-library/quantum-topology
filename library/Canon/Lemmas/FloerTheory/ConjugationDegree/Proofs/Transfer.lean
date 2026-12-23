/-
Relative degrees under identifications of the surfaces of two diagrams.
-/
import Canon.Lemmas.FloerTheory.ConjugationDegree.Proofs.Grading
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlacedOfKnotDiagram
import Canon.Lemmas.FloerAnalysis.CONT.Family.Matching
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.StageSurface
import Canon.FloerAnalysis.Naturality.DiagramImage

/-!
# Relative degrees under identifications of surfaces

An orientation preserving diffeomorphism of two surfaces that carries the circles and the
basepoint of one diagram to those of the other, in any order, keeps the numbers `μ - 2 n` of the
classes.  The identity of a Heegaard surface with two complex structures is such a diffeomorphism.

## Main results

* `FloerTheory.ConjugationDegree.sub_eq_of_diffeomorph`: the differences agree.
* `FloerTheory.ConjugationDegree.exists_diffeomorph_of_inclusion`: the identity of a surface.
-/

open scoped Manifold ContDiff
open Set Function FloerAnalysis FloerAnalysis.SymFamily HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FloerTheory.ConjugationDegree

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o' : Manifold.Orientation (𝓡 3) Y'} {s' : Manifold.VectorFieldClass (𝓡 3) Y'}

/-- **The differences of relative gradings agree** along an orientation preserving diffeomorphism
of the surfaces that carries the circles and the basepoint. -/
theorem sub_eq_of_diffeomorph (ht : HasTorsionChernClass o s) (ht' : HasTorsionChernClass o' s')
    {D : AnalyticDiagram o} {D' : AnalyticDiagram o'}
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) (he : IsOrientationPreservingOn e univ)
    (hg : D'.genus = D.genus)
    (hl : (range fun i => range (e ∘ D.lower i)) = range (range ∘ D'.lower))
    (hu : (range fun i => range (e ∘ D.upper i)) = range (range ∘ D'.upper))
    (hz : e D.basepoint = D'.basepoint)
    {M : D.Generator → ℤ} {M' : D'.Generator → ℤ}
    (hM : D.IsRelativeGrading (D.spinGenerators s) M)
    (hM' : D'.IsRelativeGrading (D'.spinGenerators s') M') {x y : D.Generator}
    {x' y' : D'.Generator} (hx : x ∈ D.spinGenerators s) (hy : y ∈ D.spinGenerators s)
    (hx' : x' ∈ D'.spinGenerators s') (hy' : y' ∈ D'.spinGenerators s')
    (hcx : Carries e x.1 x'.1) (hcy : Carries e y.1 y'.1) :
    M' x' - M' y' = M x - M y := by
  rcases Nat.eq_zero_or_pos D.genus with h0 | h0
  · obtain ⟨-, ⟨u⟩⟩ := gradingIndeterminacy_eq_zero_of_genus_eq_zero h0 (D.spinGenerators s)
    obtain ⟨-, ⟨u'⟩⟩ := gradingIndeterminacy_eq_zero_of_genus_eq_zero (hg.trans h0)
      (D'.spinGenerators s')
    rw [(u.uniq x).trans (u.uniq y).symm, (u'.uniq x').trans (u'.uniq y').symm, sub_self, sub_self]
  have hd : 0 < D.genus + 1 - 1 := by omega
  obtain ⟨φ, μ, n, hμ, hn⟩ := exists_class hx hy
  set P := AnalyticBridge.pointed D hd
  have hμ' := (P.isMaslovIndex_pushClass_iff e he x y φ μ).2 hμ
  have hn' := (P.isClassMultiplicity_pushClass_iff e he x.1 y.1 φ D.basepoint n).2 hn
  obtain ⟨g', H₁, H₂, S', ι', α', β', z', hD', B, V, η, h₁, h₂, h₃, h₄, h₅⟩ := D'
  dsimp only at hg
  subst hg
  obtain ⟨π, hπ⟩ := Transport.exists_perm_of_range_eq e.injective P.lower_disjoint
    (AnalyticBridge.pointed (⟨D.genus, H₁, H₂, S', ι', α', β', z', hD', B, V, η, h₁, h₂, h₃, h₄,
      h₅⟩ : AnalyticDiagram o') hd).lower_disjoint hl
  obtain ⟨ρ, hρ⟩ := Transport.exists_perm_of_range_eq e.injective P.upper_disjoint
    (AnalyticBridge.pointed (⟨D.genus, H₁, H₂, S', ι', α', β', z', hD', B, V, η, h₁, h₂, h₃, h₄,
      h₅⟩ : AnalyticDiagram o') hd).upper_disjoint hu
  have hA : ∀ k, range (α' k) =
      Diffeomorph.refl 𝓘(ℂ) S' ∞ '' (range ∘ (P.pushforward e he).lower) (π k) := fun k => by
    simpa [range_comp] using hπ k
  have hB : ∀ k, range (β' k) =
      Diffeomorph.refl 𝓘(ℂ) S' ∞ '' (range ∘ (P.pushforward e he).upper) (ρ k) := fun k => by
    simpa [range_comp] using hρ k
  have hsym : ∀ q : SymmetricProductSpace S' P.d,
      Transport.symMap (Diffeomorph.refl 𝓘(ℂ) S' ∞) q = q := fun q => by
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective q
    rw [Transport.symMap_mk]
    rfl
  have hcarry : ∀ (z : D.Generator) (z₁ : SymmetricProductSpace S' (D.genus + 1 - 1)),
      Carries e z.1 z₁ → symmetricHomeomorph (d := P.d) e z.1 = z₁ := by
    rintro z z₁ ⟨p, σ, hp, hσ⟩
    rw [← hp, ← hσ]
    exact (symmetricMap_mk _ p).trans (Transport.mk_comp_perm (e ∘ p) σ).symm
  have key : ∀ (a b : SymmetricProductSpace S' (D.genus + 1 - 1)) {a₀ b₀ : SymmetricProductSpace S'
      P.d} (φ' : WhitneyClass (torus (range ∘ (P.pushforward e he).lower))
        (torus (range ∘ (P.pushforward e he).upper)) a₀ b₀), a₀ = a → b₀ = b →
      IsMaslovIndex (range ∘ (P.pushforward e he).lower) (range ∘ (P.pushforward e he).upper)
        φ' μ → IsClassMultiplicity (range ∘ (P.pushforward e he).lower)
        (range ∘ (P.pushforward e he).upper) (e D.basepoint) φ' n →
      ∃ ψ : WhitneyClass (torus (range ∘ α')) (torus (range ∘ β')) a b,
        IsMaslovIndex (range ∘ α') (range ∘ β') ψ μ ∧
          IsClassMultiplicity (range ∘ α') (range ∘ β') z' ψ n := by
    rintro a b a₀ b₀ φ' rfl rfl h1 h2
    have e1 := (Transport.isMaslovIndex_classMap_iff hA hB φ' μ).2 h1
    have e2 := (Transport.isClassMultiplicity_classMap_iff hA hB (e D.basepoint) φ' n).2 h2
    generalize Transport.classMap hA hB a₀ b₀ φ' = ψ at e1 e2
    revert ψ
    rw [hsym, hsym, show Diffeomorph.refl 𝓘(ℂ) S' ∞ (e D.basepoint) = z' from hz]
    exact fun ψ e1 e2 => ⟨ψ, e1, e2⟩
  obtain ⟨ψ, hψμ, hψn⟩ := key x'.1 y'.1 _ (hcarry x _ hcx) (hcarry y _ hcy) hμ' hn'
  rw [sub_eq_shiftedIndex ht hM hx hy φ hμ hn, sub_eq_shiftedIndex ht' hM' hx' hy' ψ hψμ hψn]

omit [CompactSpace Y] in
/-- **The identity of a Heegaard surface** with the complex structures of two diagrams of one
splitting is an orientation preserving diffeomorphism. -/
theorem exists_diffeomorph_of_inclusion [CompactSpace Y] {D D' : AnalyticDiagram o}
    (hd : 0 < D.genus) (hd' : 0 < D'.genus) (h₁ : D'.lowerBody = D.lowerBody)
    (h : D.Surface ≃ₜ D'.Surface) (hh : D'.inclusion ∘ h = D.inclusion) :
    ∃ e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface,
      IsOrientationPreservingOn e univ ∧ ⇑e = h := by
  have hs := D.isDiagram.complexStructure
  have : ConnectedSpace Y := hs.isHeegaardSplitting.connectedSpace
  let M : Canon.ClosedOrientedManifold 3 := { carrier := Y, orientation := o.toOther }
  have : ConnectedSpace M.carrier := inferInstanceAs (ConnectedSpace Y)
  have hg : 0 < D.genus + 1 - 1 := by omega
  have hg' : 0 < D'.genus + 1 - 1 := by omega
  have hside : MOV.IsSide (M := M) (interior D.lowerBody) :=
    BP.isSide_interior_fst (M := M) hs.isHeegaardSplitting hs.contMDiff hs.isEmbedding
      hs.injective_mfderiv hs.range_eq
  have hp := (MOV.Stage.ofDiagram (M := M) (D := AnalyticBridge.pointed D hg) rfl D.isDiagram).placed
  have hp' :=
    (MOV.Stage.ofDiagram (M := M) (D := AnalyticBridge.pointed D' hg') rfl D'.isDiagram).placed
  have hU : (MOV.Stage.ofDiagram (M := M) (D := AnalyticBridge.pointed D' hg') rfl
      D'.isDiagram).side = interior D.lowerBody := congrArg interior h₁
  obtain ⟨φ, hφ, he⟩ := MOV.exists_diffeomorph_of_isPlaced_isSide hside hp (hU ▸ hp')
  exact ⟨φ, hφ, funext fun x =>
    D'.isDiagram.complexStructure.isEmbedding.injective ((he x).trans (congrFun hh x).symm)⟩

end FloerTheory.ConjugationDegree
