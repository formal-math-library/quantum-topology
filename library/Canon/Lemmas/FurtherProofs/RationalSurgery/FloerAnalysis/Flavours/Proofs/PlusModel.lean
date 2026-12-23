/-
Models of quadruples give maps of the counts of discs of every multiplicity.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FloerAnalysis.HS.QuadrupleChoice
import Canon.Lemmas.HeegaardFloer.GradedTriangle
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Flavours.Proofs.PlusQuadruple
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Flavours.Proofs.SpinChain
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.TopDegree

/-!
# Maps of all multiplicities from models of quadruples

An equivalence up to each multiplicity in one direction between sets of generators that passes
degrees, at regular paths of any data, is half of plus equivalence on the sets.  Counts being
independent of data and path, one pair of regular paths suffices for it.  A model quadruple gives
such a pair: among structures with the facts of a handleslide we
choose some for which the triangles of each multiplicity have their ends and the top generator
is a cycle (Ozsváth and Szabó, Theorem 9.5).  When the classes of triangles through the top
generator respect two sets closed under classes of discs, so does the map, and as its
coefficients come from such classes of index zero it passes the relative degrees.

## Main definitions

* `FloerAnalysis.FlavourLevels.HasPlusMap D S D' S'`: maps from the counts of `D` on `S` to those
  of `D'` on `S'`.

## Main results

* `FloerAnalysis.FlavourLevels.hasPlusMap_of_exists`: one pair of regular paths suffices.
* `FloerAnalysis.FlavourLevels.hasPlusMap_of_quadrupleModel`: the maps of a model.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels

open _root_.FloerAnalysis _root_.FloerAnalysis.FlavourLevels

variable {C D D' C' : PointedDiagram} {T : Set C.Generator} {S : Set D.Generator}
  {S' : Set D'.Generator} {T' : Set C'.Generator}

/-- At regular paths of any data some coefficients are, for each multiplicity, an equivalence up
to it from the counts of `D` on `S` to those of `D'` on `S'` that passes degrees. -/
def HasPlusMap (D : PointedDiagram) (S : Set D.Generator) (D' : PointedDiagram)
    (S' : Set D'.Generator) : Prop :=
  ∀ (A : AnalyticData D) (A' : AnalyticData D') (J : PlusPath D) (J' : PlusPath D'),
    IsPlusRegular A J → IsPlusRegular A' J' → ∀ (m : Fin D.k) (m' : Fin D'.k) (N : ℕ),
      ∃ f, IsEquivUpTo N (setCount D m J S) (setCount D' m' J' S') f ∧
        PassesDegrees (setDegree D S) (setDegree D' S') f

/-- Plus equivalence on sets is maps in both directions. -/
theorem arePlusEquivalentOn_of_hasPlusMap (h : HasPlusMap D S D' S') (h' : HasPlusMap D' S' D S) :
    ArePlusEquivalentOn D S D' S' :=
  fun A A' J J' hJ hJ' m m' N => ⟨h A A' J J' hJ hJ' m m' N, h' A' A J' J hJ' hJ m' m N⟩

/-- **One pair of regular paths suffices** for a map between sets of diagrams that are plus
equivalent to the ends. -/
theorem hasPlusMap_of_exists (e : ArePlusEquivalentOn C T D S)
    (e' : ArePlusEquivalentOn C' T' D' S')
    {A : AnalyticData D} {A' : AnalyticData D'} {J : PlusPath D} {J' : PlusPath D'}
    (hJ : IsPlusRegular A J) (hJ' : IsPlusRegular A' J') (m : Fin D.k) (m' : Fin D'.k)
    (h : ∀ N : ℕ, ∃ f, IsEquivUpTo N (setCount D m J S) (setCount D' m' J' S') f ∧
      PassesDegrees (setDegree D S) (setDegree D' S') f) :
    HasPlusMap C T C' T' := by
  intro B B' L L' hL hL' l l' N
  have := C.finite_generator
  have := D.finite_generator
  have := D'.finite_generator
  have := C'.finite_generator
  obtain ⟨g, hg, hgd⟩ := (e B A L J hL hJ l m N).1
  obtain ⟨f, hf, hfd⟩ := h N
  obtain ⟨g', hg', hgd'⟩ := (e' B' A' L' J' hL' hJ' l' m' N).2
  exact ⟨_, (hg.comp hf (setCount_of_neg l L T) (setCount_of_neg m J S)
    (setCount_of_neg m' J' S')).comp hg' (setCount_of_neg l L T) (setCount_of_neg m' J' S')
    (setCount_of_neg l' L' T'), (hgd.convolve hfd).convolve hgd'⟩

/-- A generic property of the paths of one pair joins one of generic paths and families. -/
theorem holdsForGenericPaths_and_pair {M : MultiDiagram 4} {Δ : MultiAnalyticData M}
    {i₀ j₀ : Fin 4} (h₀ : i₀ < j₀) {P : PlusPath (M.pair i₀ j₀ h₀.ne) → Prop}
    {R : (Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace M.Surface M.d,
        TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x) →
      (Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace M.Surface M.d,
        TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x) → Prop}
    (hP : (Δ.pairData i₀ j₀ h₀.ne).HoldsForGenericPath P)
    (hR : Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun K _ => R J K) :
    Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun K _ => R J K ∧ P (J i₀ j₀) := by
  obtain ⟨S, hS, hR⟩ := hR
  obtain ⟨G, hG, hGd, hGP⟩ := hP
  refine ⟨fun i j J => S i j J ∧ (i = i₀ ∧ j = j₀ → P J), fun i j h => ?_, fun J hJ => ?_⟩
  · have hpair : (Δ.pairData i j h.ne).HoldsForGenericPath fun J => i = i₀ ∧ j = j₀ → P J := by
      by_cases e : i = i₀ ∧ j = j₀
      · obtain ⟨rfl, rfl⟩ := e
        exact ⟨G, hG, hGd, fun J hJ _ => hGP J hJ⟩
      · exact HS.holdsForGenericPath_of_forall _ fun J e' => absurd e' e
    obtain ⟨U, hU, hUd, hUP⟩ :=
      (Δ.pairData i j h.ne).toNearlySymmetricData.holdsForGenericPath_forall
        (P := fun b : Bool => cond b (S i j) fun J => i = i₀ ∧ j = j₀ → P J)
        (Bool.forall_bool.2 ⟨hpair, hS i j h⟩)
    exact ⟨U, hU, hUd, fun J hJ => ⟨hUP J hJ true, hUP J hJ false⟩⟩
  · obtain ⟨F, hF, hK⟩ := hR J fun i j h => (hJ i j h).1
    exact ⟨F, hF, fun K K' a b => ⟨hK K K' a b, (hJ i₀ j₀ h₀).2 ⟨rfl, rfl⟩⟩⟩

/-- **The maps of a model.**  On an admissible quadruple with one basepoint let the first top of
a model have periodic classes of all jumps and top degree, and let the classes of triangles
through it respect a set of generators of the pair `(0, 1)` and one of the pair `(0, 2)`, both
closed under classes of discs.  When the hat complexes of the pairs are equivalent, the theorem on
triangles and the ends in every multiplicity give maps from sets plus equivalent to the first to
those plus equivalent to the second. -/
theorem hasPlusMap_of_quadrupleModel
    (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (u : Finset M.Surface),
      M.IsAdmissible → (∀ p ∈ u, p ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ p ∈ u, φ p = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts M u J K)
    (hsq : ∀ E : PointedDiagram, E.IsAdmissible → ∀ A : AnalyticData E,
      A.HoldsForGenericPath fun J => E.hatDifferential J ∘ₗ E.hatDifferential J = 0)
    (hends : HasLevelEnds) {M : MultiDiagram 4} (hk : M.k = 1) (hadm : M.IsAdmissible)
    {Δ : MultiAnalyticData M}
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d))}
    {θ : M.Generator 1 2} {θ' : M.Generator 2 3} {θ'' : M.Generator 1 3}
    (hq : HS.QuadrupleModel Δ ∅ O θ θ' θ'') (hjumps : HS.HasPrescribedJumps M θ)
    (htop : MinusMoves.IsTopOfDegree M θ)
    (hhat : AreHatEquivalentForGenericPaths (Δ.pairData 0 1 (by decide)) ∅
      (Δ.pairData 0 2 (by decide)) ∅)
    {U : Set (M.pair 0 1 (by decide)).Generator} {U' : Set (M.pair 0 2 (by decide)).Generator}
    (hU : IsClassClosed _ U) (hU' : IsClassClosed _ U')
    (hclass : ∀ x y, Nonempty (TriangleClass (torus (range ∘ M.curve 0)) (torus (range ∘ M.curve 1))
      (torus (range ∘ M.curve 2)) x.1 θ.1 y.1) → (x ∈ U ↔ y ∈ U'))
    (e : ArePlusEquivalentOn C T (M.pair 0 1 (by decide)) U)
    (e' : ArePlusEquivalentOn C' T' (M.pair 0 2 (by decide)) U') : HasPlusMap C T C' T' := by
  obtain ⟨m⟩ : Nonempty (Fin M.k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨H₁, H₂, hH₁, hH₂, hhat⟩ := hhat
  obtain ⟨J, K, hJ₁, hJ₂, hf, hlevel, hcycle⟩ := HS.exists_quadrupleFacts_and hq
    (fun i j hij => hsq _ (hadm.pair hij.ne) (Δ.pairData i j hij.ne))
    (fun u hu hv => htri M Δ u hadm hu hv) (fun _ => ⟨_, HS.isLevelSystem_zero M⟩)
    (R := fun J K => MinusTriangle.LevelEnds (M.curve 0) (M.curve 1) (M.curve 2) (M.w m) (J 0 1)
      (J 1 2) (J 0 2) (K 0 1 2) ∧
        (M.pair 1 2 (by decide)).hatDifferential (J 1 2) (Finsupp.single θ 1) = 0)
    (holdsForGenericPaths_and_pair (i₀ := 1) (j₀ := 2) (by decide)
      (P := fun J => (M.pair 1 2 (by decide)).hatDifferential J (Finsupp.single θ 1) = 0)
      hq.cycle₁₂ (hends M m Δ hk hadm))
    (fun J => ∀ b : Bool, cond b (H₁ J) (IsPlusRegular (Δ.pairData 0 1 (by decide)) J))
    (fun J => ∀ b : Bool, cond b (H₂ J) (IsPlusRegular (Δ.pairData 0 2 (by decide)) J))
    ((Δ.pairData 0 1 (by decide)).holdsForGenericPath_forall
      (Bool.forall_bool.2 ⟨holdsForGenericPath_isPlusRegular _, hH₁⟩))
    ((Δ.pairData 0 2 (by decide)).holdsForGenericPath_forall
      (Bool.forall_bool.2 ⟨holdsForGenericPath_isPlusRegular _, hH₂⟩))
  obtain ⟨f, hfcls, hfN⟩ := exists_isEquivUpTo_of_quadrupleFacts hk m hf
    (HS.rankLE_of_areEquivalent (hhat _ _ (hJ₁ true) (hJ₂ true))).2 hlevel
    fun y n => MinusMoves.levelCount_eq_zero_of_isTopOfDegree hk m hjumps htop hcycle y n
  have := (M.pair 0 1 (by decide)).finite_generator
  have := (M.pair 0 2 (by decide)).finite_generator
  have hdeg : PassesDegrees (setDegree (M.pair 0 1 (by decide)) univ)
      (setDegree (M.pair 0 2 (by decide)) univ) f := fun x y n x' y' n' hne hne' d => by
    obtain ⟨ψ, hψ, hψn⟩ := hfcls x y n hne
    obtain ⟨ψ', hψ', hψn'⟩ := hfcls x' y' n' hne'
    have : Subsingleton (Fin M.k) := hk ▸ inferInstance
    have h := HS.hasDegreeDifference_iff_of_triangles hjumps hψ hψ' (nx := fun _ => n)
      (ny := fun _ => n') (fun i => by rwa [Subsingleton.elim i m])
      (fun i => by rwa [Subsingleton.elim i m]) d
    simpa [setDegree, hk] using h
  refine hasPlusMap_of_exists e e' (hJ₁ false) (hJ₂ false) m m fun N => ?_
  exact exists_isEquivUpTo_setCount hU hU'
    (fun x y n hne => hclass x.1 y.1 ⟨(hfcls x y n hne).choose⟩) hdeg (hfN N)

end FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels
