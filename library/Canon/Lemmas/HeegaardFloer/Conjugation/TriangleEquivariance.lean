/-
Conjugation carries the triangle maps of moves to triangle maps.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.CanonicalVertex
import Canon.Lemmas.HeegaardFloer.Conjugation.Moves
import Canon.Lemmas.HeegaardFloer.Conjugation.Relabel
import Canon.Lemmas.HeegaardFloer.Conjugation.TriangleCount
import Canon.Lemmas.HeegaardFloer.GenericPathIntersection
import Canon.Lemmas.Manifold3.Heegaard

/-!
# Conjugation and triangle maps

A triangle map of a move of the upper circles is carried by `η` to one of the conjugate move of
the lower circles, and conversely.  The conjugate of a family over the triangle agrees with the
conjugate paths at the vertices only in the limit, as the automorphism of the disc is a
translation of the strip coordinates only in the limit; so the agreement of the counts of a
generic family with those of some conjugate of a family with any given generic property is a
hypothesis here.

## Main results

* `FloerAnalysis.exists_chainMove_upper`, `FloerAnalysis.exists_chainMove_lower`: equivariance.
* `FloerAnalysis.IsConjugationSystem.of_conjugateCounts`: the conjugation system.
-/

open Set
open scoped Manifold ContDiff
open HeegaardFloer HeegaardFloer.Conjugation

noncomputable section

namespace FloerAnalysis

variable {X : BasedThreeManifold}

/-- The surface of a diagram is compact. -/
private theorem compactSpace_surface (D : AnalyticDiagram X.orientation) :
    CompactSpace D.Surface := by
  have hι := D.isDiagram.complexStructure.isEmbedding
  have hsp := D.isDiagram.complexStructure.isHeegaardSplitting
  have : CompactSpace X.carrier := hsp.compactSpace
  refine ⟨hι.isCompact_iff.2 ?_⟩
  rw [image_univ, D.isDiagram.complexStructure.range_eq]
  exact (hsp.isClosed_fst.inter hsp.isClosed_snd).isCompact

section Generic

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {P Q : (ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop}

/-- A consequence, for families over the triangle, of a generic property is generic. -/
private theorem HoldsForGenericTriangleFamily.of_imp
    (hP : HoldsForGenericTriangleFamily a b c B V g Jab Jbc Jac P)
    (hPQ : ∀ T K, IsTriangleFamily a b c B V g Jab Jbc Jac T K → P K → Q K) :
    HoldsForGenericTriangleFamily a b c B V g Jab Jbc Jac Q := fun T hT =>
  let ⟨hne, G, hδ, hd, hG⟩ := hP T hT
  ⟨hne, G, hδ, hd, fun J hJ => hPQ T J.1 J.2 (hG J hJ)⟩

/-- The structures of a family over the triangle square to `-1` over the open disc. -/
private theorem IsTriangleFamily.sq_eq_neg {T : ℝ}
    {K : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hK : IsTriangleFamily a b c B V g Jab Jbc Jac T K) :
    ∀ w ∈ Metric.ball (0 : ℂ) 1, ∀ q e, K w q (K w q e) = -e := fun w hw =>
  (hK.2.1 w ⟨Metric.ball_subset_closedBall hw, fun h => by
    rcases h with rfl | rfl | rfl <;> simp at hw⟩).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩

/-- A property of generic families holds for some family. -/
private theorem HoldsForGenericTriangleFamily.exists_family
    (hP : HoldsForGenericTriangleFamily a b c B V g Jab Jbc Jac P) :
    ∃ T K, IsTriangleFamily a b c B V g Jab Jbc Jac T K ∧ P K := by
  obtain ⟨⟨K, hK⟩, G, -, hd, hG⟩ := hP 1 le_rfl
  have : Nonempty {J : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
      IsTriangleFamily a b c B V g Jab Jbc Jac 1 J} := ⟨⟨K, hK⟩⟩
  obtain ⟨J, hJ⟩ := hd.nonempty
  exact ⟨1, J.1, J.2, hG J hJ⟩

/-- A path and its conjugate are conjugate along the diffeomorphism of symmetric products. -/
private theorem intertwinesConjugate_conjPath {S' : Type*} [TopologicalSpace S']
    [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {h : S ≃ₜ S'}
    (hh : IsAntiBiholomorphic h)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    IntertwinesConjugate (symDiffeomorph hh d) J (conjPath hh J) := fun r _ q w => by
  have h1 := conjPath_symDeriv hh J (1 - r) q w
  rw [sub_sub_cancel] at h1
  exact (neg_neg _).symm.trans (congrArg Neg.neg h1).symm

end Generic

variable {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) X.carrier} {n m : FloerVertex X f s}

/-- A triangle map of a move of the upper circles gives a composite. -/
private theorem composite_of_upper {σ : UpperTriangleStep f s n.diagram n.path m.diagram m.path}
    {φ : n.Chains →ₗ[ZMod 2] m.Chains} (hφ : IsUpperChainMap n m σ φ) :
    IsChainMoveComposite n m φ :=
  .move (.upper n m σ) φ hφ

/-- A triangle map of a move of the lower circles gives a composite. -/
private theorem composite_of_lower {σ : LowerTriangleStep f s n.diagram n.path m.diagram m.path}
    {φ : n.Chains →ₗ[ZMod 2] m.Chains} (hφ : IsLowerChainMap n m σ φ) :
    IsChainMoveComposite n m φ :=
  .move (.lower n m σ) φ hφ

/-- The chain map that `η` carries `φ` to. -/
private theorem exists_transferred (hs : SmoothEulerStructure.conj s = s)
    {φ : n.Chains →ₗ[ZMod 2] m.Chains}
    (hφ : IsEquivariantChainMap n.chainU n.chainDifferential m.chainU m.chainDifferential φ)
    {n' m' : FloerVertex X f s} {h : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    {k : m.diagram.Surface ≃ₜ m'.diagram.Surface} (hn : n.IsConjugate n' h)
    (hm : m.IsConjugate m' k) :
    ∃ ψ : n'.Chains →ₗ[ZMod 2] m'.Chains,
      n.AreHomotopic m' (ψ ∘ₗ n.conjugationIso n' h) (m.conjugationIso m' k ∘ₗ φ) ∧
      ∀ (c : n.diagram.spinGenerators s → m.diagram.spinGenerators s → ℤ → ZMod 2)
        (c' : n'.diagram.spinGenerators s → m'.diagram.spinGenerators s → ℤ → ZMod 2),
        (∀ x y x' y', Carries h x.1.1 x'.1.1 → Carries k y.1.1 y'.1.1 →
          ∀ i, c' x' y' i = c x y i) →
        n.AreHomotopic m φ (levelMap c f.levels) →
          n'.AreHomotopic m' ψ (levelMap c' f.levels) := by
  have hη := hn.isEquivariantChainMap_conjugationIso hs hs
  have hη' := hm.isEquivariantChainMap_conjugationIso hs hs
  have hηs := hn.symm.isEquivariantChainMap_conjugationIso hs hs
  have hinv : n'.conjugationIso n h.symm ∘ₗ n.conjugationIso n' h = LinearMap.id :=
    hn.conjugationIso_comp hs hs
  have hinv' : n.conjugationIso n' h ∘ₗ n'.conjugationIso n h.symm = LinearMap.id := by
    simpa using hn.symm.conjugationIso_comp hs hs
  refine ⟨(m.conjugationIso m' k ∘ₗ φ) ∘ₗ n'.conjugationIso n h.symm, ?_, fun c c' hc hhom => ?_⟩
  · rw [LinearMap.comp_assoc, hinv, LinearMap.comp_id]
    exact (hη'.comp hφ).homotopic
  · have key := (hn.homotopic_levelMap hm hs hs hs hs hc hhom).2.symm.comp_right hηs
    have e : ((levelMap c' f.levels : n'.Chains →ₗ[ZMod 2] m'.Chains) ∘ₗ
        n.conjugationIso n' h) ∘ₗ n'.conjugationIso n h.symm = levelMap c' f.levels :=
      (LinearMap.comp_assoc _ _ _).trans ((congrArg _ hinv').trans (LinearMap.comp_id _))
    exact (congrArg (n'.AreHomotopic m' _) e).mp key

variable {φ : n.Chains →ₗ[ZMod 2] m.Chains}

/-- Generic families of the conjugate of a move of the upper circles count, up to homotopy, as
the conjugates of families of the move with any given generic property. -/
def HasUpperConjugateCounts (hs : SmoothEulerStructure.conj s = s)
    (σ : UpperTriangleStep f s n.diagram n.path m.diagram m.path)
    (hadm : (conjugateDiagram n.diagram).IsAdmissibleFor f s)
    (hP : conjPath (isAntiBiholomorphic_conjugateHomeomorph n.diagram) n.path ∈
      GenericPaths (conjugateDiagram n.diagram))
    (hadm' : (conjugateDiagram m.diagram).IsAdmissibleFor f s)
    (hP' : conjPath (isAntiBiholomorphic_conjugateHomeomorph m.diagram) m.path ∈
      GenericPaths (conjugateDiagram m.diagram)) : Prop :=
  HeegaardFloer.HoldsForGenericPath (a := range ∘ n.diagram.upper)
    (b := range ∘ σ.third) (B := σ.marked) (V := σ.nearDiagonal) (g := σ.metric)
    (σ.exists_isNearlySymmetric.imp fun _ h => h.2.1) fun J₂ =>
      ∀ θ, IsTopGenerator (range ∘ n.diagram.upper) (range ∘ σ.third) n.diagram.basepoint J₂ θ →
        ∀ Q, HoldsForGenericTriangleFamily (range ∘ n.diagram.lower) (range ∘ n.diagram.upper)
            (range ∘ σ.third) σ.marked σ.nearDiagonal σ.metric n.path J₂ σ.output Q →
          HoldsForGenericTriangleFamily (range ∘ (σ.conjugate hs).third)
            (range ∘ (conjugateDiagram n.diagram).lower)
            (range ∘ (conjugateDiagram n.diagram).upper) (σ.conjugate hs).marked
            (σ.conjugate hs).nearDiagonal (σ.conjugate hs).metric
            (conjPath (isAntiBiholomorphic_conjugateHomeomorph n.diagram) J₂)
            (n.conjugate hadm hP).path (σ.conjugate hs).output fun K' => ∃ K, Q K ∧
              (n.conjugate hadm hP).AreHomotopic (m.conjugate hadm' hP')
                (levelMap ((σ.conjugate hs).coefficient K'
                  (σ.toTripleData.isConjugateCurves_upper.chainMap _ θ)) f.levels)
                (levelMap ((σ.conjugate hs).coefficient
                  (conjTriangleFamily (isAntiBiholomorphic_conjugateHomeomorph n.diagram) K)
                  (σ.toTripleData.isConjugateCurves_upper.chainMap _ θ)) f.levels)

/-- **Conjugation carries the triangle maps of moves of the upper circles to those of moves of the
lower circles**, given that the counts of generic families of the conjugate move are those of
conjugates of families with any generic property. -/
theorem exists_chainMove_upper (hs : SmoothEulerStructure.conj s = s)
    {σ : UpperTriangleStep f s n.diagram n.path m.diagram m.path} (hφ : IsUpperChainMap n m σ φ)
    (hadm : (conjugateDiagram n.diagram).IsAdmissibleFor f s)
    (hP : conjPath (isAntiBiholomorphic_conjugateHomeomorph n.diagram) n.path ∈
      GenericPaths (conjugateDiagram n.diagram))
    (hadm' : (conjugateDiagram m.diagram).IsAdmissibleFor f s)
    (hP' : conjPath (isAntiBiholomorphic_conjugateHomeomorph m.diagram) m.path ∈
      GenericPaths (conjugateDiagram m.diagram))
    (hflip : HasUpperConjugateCounts hs σ hadm hP hadm' hP') :
    ∃ ψ, IsChainMoveComposite (n.conjugate hadm hP) (m.conjugate hadm' hP') ψ ∧
      n.AreHomotopic (m.conjugate hadm' hP')
        (ψ ∘ₗ n.conjugationIso (n.conjugate hadm hP) (conjugateHomeomorph n.diagram))
        (m.conjugationIso (m.conjugate hadm' hP') (conjugateHomeomorph m.diagram) ∘ₗ φ) := by
  have := compactSpace_surface n.diagram
  have hboth := HeegaardFloer.HoldsForGenericPath.and_of_compactSpace hφ hflip
  have hchain : IsEquivariantChainMap n.chainU n.chainDifferential m.chainU m.chainDifferential
      φ := by
    obtain ⟨J₂, ⟨⟨θ, hθ⟩, hall⟩, -⟩ := hboth.exists_path
    obtain ⟨T, K, -, hK⟩ := (hall θ hθ).exists_family
    exact hK.1
  have hn := n.isConjugate_conjugate hadm hP
  have hm := m.isConjugate_conjugate hadm' hP'
  obtain ⟨ψ, hψ, hψc⟩ := exists_transferred hs hchain hn hm
  have H := σ.toTripleData.isConjugateCurves_upper
  have hz : (conjugateHomeomorph n.diagram) n.diagram.basepoint =
      (conjugateDiagram n.diagram).basepoint := rfl
  refine ⟨ψ, composite_of_lower (σ := σ.conjugate hs) ?_, hψ⟩
  refine (σ.toTripleData.isConjugateTriple_image n.diagram.upper σ.third).holdsForGenericPath
    (fun J₂ hJ₂ hJ => ?_) hboth
  obtain ⟨⟨⟨θ₀, hθ⟩, hall⟩, hfl⟩ := hJ
  have hJ₂' := isAlmostComplexPath_conjPath
    (isAntiBiholomorphic_conjugateHomeomorph n.diagram) hJ₂.1
  have hint := intertwinesConjugate_conjPath
    (isAntiBiholomorphic_conjugateHomeomorph n.diagram) J₂
  refine ⟨⟨_, hz ▸ isTopGenerator_conj H _ hJ₂.1 hJ₂' hint hθ⟩,
    fun θ' hθ' => ?_⟩
  obtain ⟨θ, rfl⟩ := (H.chainMap (Set.Iic (0 : ℤ))).surjective θ'
  have hθ₀ : IsTopGenerator (range ∘ n.diagram.upper) (range ∘ σ.third) n.diagram.basepoint J₂
      θ := by
    have h1 := isTopGenerator_conj H.symm _ hJ₂' hJ₂.1 hint.symm hθ'
    exact (congrArg₂ (fun z t => IsTopGenerator _ _ z J₂ t)
      ((conjugateHomeomorph n.diagram).symm_apply_apply n.diagram.basepoint)
      (H.symm.chainMap_symm_chainMap _ θ)).mp h1
  have hQ := (hall _ hθ₀).of_imp (Q := fun K =>
    (∀ w ∈ Metric.ball (0 : ℂ) 1, ∀ q e, K w q (K w q e) = -e) ∧
      n.AreHomotopic m φ (levelMap (σ.coefficient K θ) f.levels))
    fun T K hK hhom => ⟨hK.sq_eq_neg, hhom⟩
  refine (hfl _ hθ₀ _ hQ).of_imp fun T K' _ hK' => ?_
  obtain ⟨K, ⟨hsq, hhom⟩, hcmp⟩ := hK'
  refine (hψc _ _ (fun x y x' y' hx hy i => ?_) hhom).trans hcmp.symm
  exact σ.coefficient_conjugate hs hsq θ hx hy i

/-- Generic families of the conjugate of a move of the lower circles count, up to homotopy, as
the conjugates of families of the move with any given generic property. -/
def HasLowerConjugateCounts (hs : SmoothEulerStructure.conj s = s)
    (σ : LowerTriangleStep f s n.diagram n.path m.diagram m.path)
    (hadm : (conjugateDiagram n.diagram).IsAdmissibleFor f s)
    (hP : conjPath (isAntiBiholomorphic_conjugateHomeomorph n.diagram) n.path ∈
      GenericPaths (conjugateDiagram n.diagram))
    (hadm' : (conjugateDiagram m.diagram).IsAdmissibleFor f s)
    (hP' : conjPath (isAntiBiholomorphic_conjugateHomeomorph m.diagram) m.path ∈
      GenericPaths (conjugateDiagram m.diagram)) : Prop :=
  HeegaardFloer.HoldsForGenericPath (a := range ∘ σ.third)
    (b := range ∘ n.diagram.lower) (B := σ.marked) (V := σ.nearDiagonal) (g := σ.metric)
    (σ.exists_isNearlySymmetric.imp fun _ h => h.2.2) fun J₂ =>
      ∀ θ, IsTopGenerator (range ∘ σ.third) (range ∘ n.diagram.lower) n.diagram.basepoint J₂ θ →
        ∀ Q, HoldsForGenericTriangleFamily (range ∘ σ.third) (range ∘ n.diagram.lower)
            (range ∘ n.diagram.upper) σ.marked σ.nearDiagonal σ.metric J₂ n.path σ.output Q →
          HoldsForGenericTriangleFamily (range ∘ (conjugateDiagram n.diagram).lower)
            (range ∘ (conjugateDiagram n.diagram).upper) (range ∘ (σ.conjugate hs).third)
            (σ.conjugate hs).marked (σ.conjugate hs).nearDiagonal (σ.conjugate hs).metric
            (n.conjugate hadm hP).path
            (conjPath (isAntiBiholomorphic_conjugateHomeomorph n.diagram) J₂)
            (σ.conjugate hs).output fun K' => ∃ K, Q K ∧
              (n.conjugate hadm hP).AreHomotopic (m.conjugate hadm' hP')
                (levelMap ((σ.conjugate hs).coefficient K'
                  (σ.toTripleData.isConjugateCurves_third_lower.chainMap _ θ)) f.levels)
                (levelMap ((σ.conjugate hs).coefficient
                  (conjTriangleFamily (isAntiBiholomorphic_conjugateHomeomorph n.diagram) K)
                  (σ.toTripleData.isConjugateCurves_third_lower.chainMap _ θ)) f.levels)

/-- **Conjugation carries the triangle maps of moves of the lower circles to those of moves of the
upper circles**, given that the counts of generic families of the conjugate move are those of
conjugates of families with any generic property. -/
theorem exists_chainMove_lower (hs : SmoothEulerStructure.conj s = s)
    {σ : LowerTriangleStep f s n.diagram n.path m.diagram m.path} (hφ : IsLowerChainMap n m σ φ)
    (hadm : (conjugateDiagram n.diagram).IsAdmissibleFor f s)
    (hP : conjPath (isAntiBiholomorphic_conjugateHomeomorph n.diagram) n.path ∈
      GenericPaths (conjugateDiagram n.diagram))
    (hadm' : (conjugateDiagram m.diagram).IsAdmissibleFor f s)
    (hP' : conjPath (isAntiBiholomorphic_conjugateHomeomorph m.diagram) m.path ∈
      GenericPaths (conjugateDiagram m.diagram))
    (hflip : HasLowerConjugateCounts hs σ hadm hP hadm' hP') :
    ∃ ψ, IsChainMoveComposite (n.conjugate hadm hP) (m.conjugate hadm' hP') ψ ∧
      n.AreHomotopic (m.conjugate hadm' hP')
        (ψ ∘ₗ n.conjugationIso (n.conjugate hadm hP) (conjugateHomeomorph n.diagram))
        (m.conjugationIso (m.conjugate hadm' hP') (conjugateHomeomorph m.diagram) ∘ₗ φ) := by
  have := compactSpace_surface n.diagram
  have hboth := HeegaardFloer.HoldsForGenericPath.and_of_compactSpace hφ hflip
  have hchain : IsEquivariantChainMap n.chainU n.chainDifferential m.chainU m.chainDifferential
      φ := by
    obtain ⟨J₂, ⟨⟨θ, hθ⟩, hall⟩, -⟩ := hboth.exists_path
    obtain ⟨T, K, -, hK⟩ := (hall θ hθ).exists_family
    exact hK.1
  have hn := n.isConjugate_conjugate hadm hP
  have hm := m.isConjugate_conjugate hadm' hP'
  obtain ⟨ψ, hψ, hψc⟩ := exists_transferred hs hchain hn hm
  have H := σ.toTripleData.isConjugateCurves_third_lower
  have hz : (conjugateHomeomorph n.diagram) n.diagram.basepoint =
      (conjugateDiagram n.diagram).basepoint := rfl
  refine ⟨ψ, composite_of_upper (σ := σ.conjugate hs) ?_, hψ⟩
  refine (σ.toTripleData.isConjugateTriple_image σ.third n.diagram.lower).holdsForGenericPath
    (fun J₂ hJ₂ hJ => ?_) hboth
  obtain ⟨⟨⟨θ₀, hθ⟩, hall⟩, hfl⟩ := hJ
  have hJ₂' := isAlmostComplexPath_conjPath
    (isAntiBiholomorphic_conjugateHomeomorph n.diagram) hJ₂.1
  have hint := intertwinesConjugate_conjPath
    (isAntiBiholomorphic_conjugateHomeomorph n.diagram) J₂
  refine ⟨⟨_, hz ▸ isTopGenerator_conj H _ hJ₂.1 hJ₂' hint hθ⟩,
    fun θ' hθ' => ?_⟩
  obtain ⟨θ, rfl⟩ := (H.chainMap (Set.Iic (0 : ℤ))).surjective θ'
  have hθ₀ : IsTopGenerator (range ∘ σ.third) (range ∘ n.diagram.lower) n.diagram.basepoint J₂
      θ := by
    have h1 := isTopGenerator_conj H.symm _ hJ₂' hJ₂.1 hint.symm hθ'
    exact (congrArg₂ (fun z t => IsTopGenerator _ _ z J₂ t)
      ((conjugateHomeomorph n.diagram).symm_apply_apply n.diagram.basepoint)
      (H.symm.chainMap_symm_chainMap _ θ)).mp h1
  have hQ := (hall _ hθ₀).of_imp (Q := fun K =>
    (∀ w ∈ Metric.ball (0 : ℂ) 1, ∀ q e, K w q (K w q e) = -e) ∧
      n.AreHomotopic m φ (levelMap (σ.coefficient K θ) f.levels))
    fun T K hK hhom => ⟨hK.sq_eq_neg, hhom⟩
  refine (hfl _ hθ₀ _ hQ).of_imp fun T K' _ hK' => ?_
  obtain ⟨K, ⟨hsq, hhom⟩, hcmp⟩ := hK'
  refine (hψc _ _ (fun x y x' y' hx hy i => ?_) hhom).trans hcmp.symm
  exact σ.coefficient_conjugate hs hsq θ hx hy i

/-- **A conjugation system from naturality.**  For a self-conjugate `s` it is enough
that composites exist and are unique up to homotopy and that generic families of conjugate
triangle moves count as the conjugates of families with any generic property. -/
theorem IsConjugationSystem.of_conjugateCounts (hs : SmoothEulerStructure.conj s = s)
    (hex : ∀ n n' : FloerVertex X f s, ∃ Φ, IsChainMoveComposite n n' Φ)
    (huniq : ∀ (n n' : FloerVertex X f s) Φ Φ', IsChainMoveComposite n n' Φ →
      IsChainMoveComposite n n' Φ' → n.AreHomotopic n' Φ Φ')
    (hupper : ∀ (n m : FloerVertex X f s)
      (σ : UpperTriangleStep f s n.diagram n.path m.diagram m.path) (a : _) (b : _) (a' : _)
      (b' : _), HasUpperConjugateCounts hs σ a b a' b')
    (hlower : ∀ (n m : FloerVertex X f s)
      (σ : LowerTriangleStep f s n.diagram n.path m.diagram m.path) (a : _) (b : _) (a' : _)
      (b' : _), HasLowerConjugateCounts hs σ a b a' b') :
    IsConjugationSystem f s := by
  have hadm : ∀ n : FloerVertex X f s, (conjugateDiagram n.diagram).IsAdmissibleFor f s :=
    fun n => (congrArg _ hs).mp (isAdmissibleFor_conjugateDiagram n.diagram n.isAdmissible)
  have hmem : ∀ n : FloerVertex X f s,
      conjPath (isAntiBiholomorphic_conjugateHomeomorph n.diagram) n.path ∈
        GenericPaths (conjugateDiagram n.diagram) := fun n =>
    GenericPaths.conjPath_mem n.mem_generic
  refine of_triangles hs hex huniq fun n m φ hφ => ?_
  have hn := n.isConjugate_conjugate (hadm n) (hmem n)
  have hm := m.isConjugate_conjugate (hadm m) (hmem m)
  rcases hφ with ⟨σ, hσ⟩ | ⟨σ, hσ⟩
  · obtain ⟨ψ, hψ, e⟩ := exists_chainMove_upper hs hσ (hadm n) (hmem n) (hadm m) (hmem m)
      (hupper n m σ (hadm n) (hmem n) (hadm m) (hmem m))
    exact ⟨_, _, _, _, ψ, hn, hm, hψ, e⟩
  · obtain ⟨ψ, hψ, e⟩ := exists_chainMove_lower hs hσ (hadm n) (hmem n) (hadm m) (hmem m)
      (hlower n m σ (hadm n) (hmem n) (hadm m) (hmem m))
    exact ⟨_, _, _, _, ψ, hn, hm, hψ, e⟩

end FloerAnalysis
