/-
A surface diagram that computes the sutured Floer homology of a decomposed sutured manifold.
-/
import Canon.Lemmas.FurtherTheory.SuturedGraded.Proofs.DiagramSystems
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Adapted.Proofs.Admissible
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.Proofs.Assembly
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Nice.Proofs.HNice
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Proofs.Pair
import Canon.Lemmas.FurtherNotions.InducedSystem.Proofs.CarriedGroups
import Canon.Lemmas.FurtherNotions.InducedSystem.Proofs.InducedSigns
import Canon.Lemmas.FurtherNotions.SuturedFloer.AdaptedDiagram

/-!
# The surface diagram of a decomposition

Let a balanced sutured manifold be decomposed into a balanced one along a nice surface.  There is
an admissible surface diagram with an admissible decomposed diagram on which the outer structures
are those of the generators off the region.  Every system of orientations of the first induces
systems of the second, and their homology is the sum of the groups of the outer structures, and so a
direct summand of the homology of the first.  A system of another diagram is carried to systems of
the surface diagram whose induced systems have the groups that all other diagrams of the decomposed
manifold have.

## Main results

* `FurtherNotions.InducedSystem.nonempty_equiv_directSum`: the homology is the sum of the groups of all
  structures.
* `FurtherNotions.InducedSystem.exists_surfaceDiagram`: the diagrams.
* `FurtherNotions.InducedSystem.exists_forall_isInducedSystem`: the induced systems and their homology.
-/

open scoped Manifold ContDiff DirectSum
open Set HeegaardFloer Sutured SymmetricProductSpace FarFloer.Sutured
open FurtherTheory.SuturedGraded
open StatementNotions (IsSuturedFloerHomology)

noncomputable section

namespace FurtherNotions.InducedSystem

/-- A tuple off a set is one all of whose points are off it. -/
theorem mem_torus_const_iff {S : Type*} [TopologicalSpace S] {d : ℕ} {x : SymmetricProductSpace S d}
    {P : Set S} : x ∈ torus (fun _ : Fin d => P) ↔ ∀ p ∈ points x, p ∈ P := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨q, hq, rfl⟩ p hp
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hp
    exact hq k
  · obtain ⟨q, rfl⟩ := SymmetricProductSpace.mk_surjective x
    exact ⟨q, fun k => h _ (mem_points_mk.2 ⟨k, rfl⟩), rfl⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'} {S : DecomposingSurface γ}

/-- The sutured Floer homology of a system is the sum of its groups for the single structures. -/
theorem nonempty_equiv_directSum {D : BalancedDiagram γ} [Nonempty D.Surface]
    {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} {or : T.Orientations}
    {A : ModuleCat ℤ} {B : γ.Spinc → ModuleCat ℤ} (h : IsSuturedFloerHomology or A B) :
    Nonempty (A ≃+ ⨁ s, B s) := by
  obtain ⟨J, ⟨⟨a⟩, -⟩, ⟨b⟩, -⟩ := h.2.exists_and
    (isSuturedFloerHomology_directSum h.1 fun s => h.2.mono fun J hJ => hJ.2 s).2
  exact ⟨a.symm.trans b⟩

/-- **The surface diagram of a decomposition** along a nice surface: every system of orientations
induces systems of the decomposed diagram, and their homology is the sum of the groups of the outer
structures.  The systems can be chosen with the groups of a system of another diagram, and so that
the induced systems have the groups that all diagrams of the decomposed manifold have. -/
theorem exists_surfaceDiagram [Nonempty M] (hγ : γ.IsBalanced) (hγ' : γ'.IsBalanced)
    (hS : S.IsNice) (h : S.IsDecomposition γ') :
    ∃ (D : BalancedDiagram γ) (_ : Nonempty D.Surface) (D' : BalancedDiagram γ')
      (_ : Nonempty D'.Surface) (Q : DecomposedDiagram (range ∘ D.lower) (range ∘ D.upper)
        (range ∘ D'.lower) (range ∘ D'.upper)),
      D.IsAdmissible ∧ D'.IsAdmissible ∧
      (∀ (x : D.Generator) (s : γ.Spinc), D.IsGeneratorSpinc x s →
        (S.IsOuter s ↔ (x : D.SymProduct) ∈ torus fun _ => Q.regionᶜ)) ∧
      (∀ (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (or : T.Orientations),
        (∀ T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper),
          ∃ or' : T'.Orientations, Q.IsInducedSystem or or') ∧
        ∀ (A : ModuleCat ℤ) (B : γ.Spinc → ModuleCat ℤ), IsSuturedFloerHomology or A B →
          ∃ (A' : ModuleCat ℤ) (B' : γ'.Spinc → ModuleCat ℤ),
            Nonempty (A' ≃+ ⨁ s : {s : γ.Spinc // S.IsOuter s}, B s) ∧
            (∃ C : ModuleCat.{0} ℤ, Nonempty (A ≃+ A' × C)) ∧
            ∀ (T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)) (or' : T'.Orientations),
              Q.IsInducedSystem or or' → IsSuturedFloerHomology or' A' B') ∧
      ∀ (D₀ : BalancedDiagram γ) [Nonempty D₀.Surface], D₀.IsAdmissible →
        (∀ {K : Set D₀.Surface}, IsCompact K → ∃ C : D₀.Capping K, IsLinkedCapping C) →
        ∀ (T₀ : SurfaceFloerData (range ∘ D₀.lower) (range ∘ D₀.upper)) (or₀ : T₀.Orientations),
        ∃ (A : ModuleCat ℤ) (B : γ.Spinc → ModuleCat ℤ) (A' : ModuleCat ℤ)
          (B' : γ'.Spinc → ModuleCat ℤ),
          IsSuturedFloerHomology or₀ A B ∧
          (∀ (D₁ : BalancedDiagram γ) [Nonempty D₁.Surface], D₁.IsAdmissible →
            ∀ T₁ : SurfaceFloerData (range ∘ D₁.lower) (range ∘ D₁.upper),
              ∃ or₁ : T₁.Orientations, IsSuturedFloerHomology or₁ A B) ∧
          (∀ T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper),
            ∃ or : T.Orientations, IsSuturedFloerHomology or A B ∧
              ∀ (T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper))
                (or' : T'.Orientations),
                Q.IsInducedSystem or or' → IsSuturedFloerHomology or' A' B') ∧
          (∀ (D₁' : BalancedDiagram γ') [Nonempty D₁'.Surface], D₁'.IsAdmissible →
            ∀ T₁' : SurfaceFloerData (range ∘ D₁'.lower) (range ∘ D₁'.upper),
              ∃ or₁' : T₁'.Orientations, IsSuturedFloerHomology or₁' A' B') ∧
          Nonempty (A' ≃+ ⨁ s : {s : γ.Spinc // S.IsOuter s}, B s) ∧
          ∃ C : ModuleCat.{0} ℤ, Nonempty (A ≃+ A' × C) := by
  have hT := hγ.tori_eq_empty
  have hgood : Nice.IsMoveInvariant fun S₁ : DecomposingSurface γ =>
      S₁.IsDecomposition γ' ∧ S₁.IsGood :=
    (Nice.isMoveInvariant_isDecomposition γ' hT).and fun G hG S₁ T hT' he hS₁ =>
      isGood_withTube hS₁ hT' fun x _ =>
        ⟨by rw [he, hG.mem_rPlus_iff], by rw [he, hG.mem_rMinus_iff]⟩
  obtain ⟨D, _, C, S₁, D', _, hd, e, ha, hD, hpic, hgd, hO, he, hel, heu, hD'⟩ :=
    exists_countedPair hγ hγ' hS h
      (fun _ S' hg hdec => exists_adapted_admissible hγ hg hdec)
      (fun D C S₁ ha _ hcr hg hS₁ => exists_nice_decomposition hγ hgood D C S₁ ha hcr hg hS₁)
      fun D C S₁ ha hS₁ => exists_decomposedDiagram (S := S₁) (D := D) (C := C) hγ' ha hS₁.1
  obtain ⟨Q, hQr, hQp⟩ := exists_decomposedDiagram_of_isAdaptedTo ha hgd.2 hd e
    (isLocalDiffeomorph_proj_comp e he) hel heu
  rw [← show S₁.IsOuter = S.IsOuter from funext fun s => propext (hO s)]
  have hind : ∀ {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} {or : T.Orientations}
      {T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)} {or' : T'.Orientations},
      Q.IsInducedSystem or or' → IsInducedOrientation (fun p => C.proj (e p)) or or' := fun h => by
    have h := isInducedOrientation_of_isInducedSystem h
    rwa [hQp] at h
  have hex := fun {T} (or : SurfaceFloerData.Orientations T) T' =>
    exists_isInducedSystem e ha hel heu he hpic hD' hQp T' or
  have hsum : ∀ {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} {or : T.Orientations}
      {A : ModuleCat ℤ} {B : γ.Spinc → ModuleCat ℤ}, IsSuturedFloerHomology or A B →
      ∃ (A' : ModuleCat ℤ) (B' : γ'.Spinc → ModuleCat ℤ),
        Nonempty (A' ≃+ ⨁ s : {s : γ.Spinc // S₁.IsOuter s}, B s) ∧
        (∃ C : ModuleCat.{0} ℤ, Nonempty (A ≃+ A' × C)) ∧
        ∀ (T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)) (or' : T'.Orientations),
          Q.IsInducedSystem or or' → IsSuturedFloerHomology or' A' B' := fun {T or A B} hAB => by
    obtain ⟨A', B', ⟨f⟩, hor'⟩ := exists_groups_of_induced hγ' ha hpic e he hel heu hD' hAB
    obtain ⟨b⟩ := nonempty_equiv_directSum hAB
    obtain ⟨K, ⟨l⟩⟩ := exists_directSum_equiv_prod S₁.IsOuter B
    exact ⟨A', B', ⟨f⟩, ⟨K, ⟨(b.trans l).trans (f.symm.prodCongr (AddEquiv.refl _))⟩⟩,
      fun T' or' h => hor' T' or' (hind h)⟩
  refine ⟨D, inferInstance, D', inferInstance, Q, hD, hD', fun x s hs => ?_, fun T or =>
    ⟨hex or, fun A B => hsum⟩, fun D₀ _ h₀ hlink T₀ or₀ => ?_⟩
  · rw [BalancedDiagram.isOuter_iff_of_isAdaptedTo ha hs, mem_torus_const_iff, hQr]
    rfl
  -- the groups of the given system and the common groups of the induced ones
  obtain ⟨H, hH, hgen⟩ := exists_groups_of_orientations hγ h₀ hlink T₀ or₀
  obtain ⟨H', hH', hT⟩ := exists_carried_groups e ha hel heu hγ hγ' hD hD' he hpic fun s =>
    (hH s).transfer hγ h₀ hD
  have hT' : ∀ T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper), ∃ or : T.Orientations,
      IsSuturedFloerHomology or (ModuleCat.of ℤ (⨁ s, H s)) H ∧
      ∀ (T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)) (or' : T'.Orientations),
        Q.IsInducedSystem or or' →
          IsSuturedFloerHomology or' (ModuleCat.of ℤ (⨁ s, H' s)) H' := fun T => by
    obtain ⟨or, hor, hor'⟩ := hT T
    exact ⟨or, isSuturedFloerHomology_directSum hD hor, fun T' or' hi =>
      isSuturedFloerHomology_directSum hD' (hor' T' or' (hind hi))⟩
  -- the sum of the outer groups
  obtain ⟨T⟩ := D.nonempty_surfaceFloerData
  obtain ⟨T'⟩ := D'.nonempty_surfaceFloerData
  obtain ⟨or, hor, hall⟩ := hT' T
  obtain ⟨or', hi⟩ := hex or T'
  obtain ⟨A', B', ⟨f⟩, ⟨K, ⟨l⟩⟩, hAB'⟩ := hsum hor
  obtain ⟨J, ⟨⟨a⟩, -⟩, ⟨b⟩, -⟩ := (hAB' T' or' hi).2.exists_and (hall T' or' hi).2
  have g := b.symm.trans a
  exact ⟨_, H, _, H', isSuturedFloerHomology_directSum h₀ hgen,
    fun D₁ _ h₁ T₁ => exists_isSuturedFloerHomology hγ h₀ hH h₁ T₁, hT',
    fun D₁' _ h₁' T₁' => exists_isSuturedFloerHomology hγ' hD' hH' h₁' T₁',
    ⟨g.trans f⟩, K, ⟨l.trans (g.symm.prodCongr (AddEquiv.refl _))⟩⟩

/-- **Induced systems of orientations.**  A nice surface has a surface diagram all of whose systems
induce systems of the decomposed diagram, and the sutured Floer homology of each induced one is the
sum of the groups of the outer structures. -/
theorem exists_forall_isInducedSystem [Nonempty M] (hγ : γ.IsBalanced) (hγ' : γ'.IsBalanced)
    (hS : S.IsNice) (h : S.IsDecomposition γ') :
    ∃ (D : BalancedDiagram γ) (_ : Nonempty D.Surface) (D' : BalancedDiagram γ')
      (_ : Nonempty D'.Surface) (Q : DecomposedDiagram (range ∘ D.lower) (range ∘ D.upper)
        (range ∘ D'.lower) (range ∘ D'.upper)),
      D.IsAdmissible ∧ D'.IsAdmissible ∧
      ∀ (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (or : T.Orientations)
        (T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)),
        (∃ or' : T'.Orientations, Q.IsInducedSystem or or') ∧
        ∀ or' : T'.Orientations, Q.IsInducedSystem or or' →
          ∀ (A : ModuleCat ℤ) (B : γ.Spinc → ModuleCat ℤ), IsSuturedFloerHomology or A B →
            ∃ (A' : ModuleCat ℤ) (B' : γ'.Spinc → ModuleCat ℤ),
              Nonempty (A' ≃+ ⨁ s : {s : γ.Spinc // S.IsOuter s}, B s) ∧
              IsSuturedFloerHomology or' A' B' := by
  obtain ⟨D, hD, D', hD', Q, ha, ha', -, hQ, -⟩ := exists_surfaceDiagram hγ hγ' hS h
  refine ⟨D, hD, D', hD', Q, ha, ha', fun T or T' => ⟨(hQ T or).1 T', fun or' hi A B hAB => ?_⟩⟩
  obtain ⟨A', B', hA', -, hall⟩ := (hQ T or).2 A B hAB
  exact ⟨A', B', hA', hall T' or' hi⟩

end FurtherNotions.InducedSystem

end
