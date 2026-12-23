import Canon.Lemmas.FloerTheory.Invariance.ModTwo.Proofs.SignedCountReduction
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.LevelEquivalence
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.SystemInputs
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Proofs.TamedContinuation

/-!
# Matched homology modulo two

On a set of generators with the antichain that a flavour asks for, the homology modulo two of
that flavour does not depend on the path or the data, diffeomorphisms keep it, and it is that of
the signed counts reduced modulo two.  So a move between two such sets keeps it as soon as the
reduced counts at one pair of regular paths have isomorphic homology (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, Theorem 4.1 and
Lemma 4.14).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.ModTwo.areLevelEquivalentOn_refl_of_admitsFlavour`: the path
  and data do not matter.
*
  `FurtherProofs.DInvariant.FloerTheory.ModTwo.areLevelEquivalentOn_of_isPointedDiffeomorphism_of_admitsFlavour`:
  diffeomorphisms.
* `FurtherProofs.DInvariant.FloerTheory.ModTwo.areLevelEquivalentOn_of_castTamedCount`: one pair of
  regular paths is enough.
*
  `FurtherProofs.DInvariant.FloerTheory.ModTwo.haveMatchedHomologies_of_signedMatched_of_areLevelEquivalentOn`:
  with a matching over the integers this gives matched homologies of diagrams. -/

open scoped Manifold ContDiff Polynomial ENNReal

open Set HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer FloerAnalysis
  FloerAnalysis.Degeneration FloerAnalysis.FlavourLevels

open FloerAnalysis.AnalyticBridge (pointed data)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.ModTwo

open _root_.FloerTheory.ModTwo

open FurtherProofs.DInvariant

variable {D D' : PointedDiagram} {S : Set D.Generator} {S' : Set D'.Generator} {f : Flavour}

/-- A flavour whose levels are bounded below has no negative level. -/
theorem neg_one_notMem_levels (hf : BddBelow f.levels) : (-1 : ℤ) ∉ f.levels := by
  obtain ⟨L, hL⟩ := f
  change BddBelow L at hf
  show (-1 : ℤ) ∉ L
  rcases hL with rfl | rfl | rfl | rfl
  · simp
  · simp
  · exact absurd hf (not_bddBelow_Iio 0)
  · exact absurd hf not_bddBelow_univ

/-- **Plus equivalence gives isomorphic homology in a flavour without negative levels**, the two
sets being closed under classes with domain antichains. -/
theorem areLevelEquivalentOn_of_arePlusEquivalentOn (hk : D.k = 1) (hk' : D'.k = 1)
    (hS : IsClassClosed D S) (hS' : IsClassClosed D' S') (ha : HasDomainAntichain D S)
    (ha' : HasDomainAntichain D' S') (hf : BddBelow f.levels)
    (h : ArePlusEquivalentOn D S D' S') : AreLevelEquivalentOn f D S D' S' := by
  intro A A' J J' hJ hJ' m m'
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have := D.finite_generator
  have := D'.finite_generator
  have hsq : ∀ {E : PointedDiagram} (_ : E.k = 1) (B : AnalyticData E) {T : Set E.Generator}
      (_ : IsClassClosed E T) (_ : HasDomainAntichain E T) {K : PlusPath E}
      (_ : IsPlusRegular B K) (i : Fin E.k), ∀ v,
      levelMap (setCount E i K T) Flavour.plus.levels
        (levelMap (setCount E i K T) Flavour.plus.levels v) = 0 := by
    intro E hE B T hT haT K hK i v
    have := E.finite_generator
    obtain ⟨l, w, hw⟩ := B.exists_range_eq_marked
    have hI := B.levelInputs (by norm_num) ENNReal.ofNat_ne_top hK.1 hK.2 hE i hw haT
      (fun x y hx hc => (hT x y hc).1 hx)
      fun x _ => MinusParity.parity_eq_zero MinusParity.systemInputs E hE B hK.1 hK.2 x
    exact levelMap_plus_sq_eq_zero (setCount_of_neg i K T)
      (fun x y n => hI.convolve_eq_zero E.isCurveFamily_lower E.isCurveFamily_upper E.crosses
        x y n) v
  have hN := h A A' J J' hJ hJ' m m'
  rcases eq_hat_or_plus (neg_one_notMem_levels hf) with rfl | rfl
  · obtain ⟨g, hg, -⟩ := (hN 0).1
    exact nonempty_linearEquiv_hat (setCount_of_neg m J S) (setCount_of_neg m' J' S') hg
  · exact nonempty_linearEquiv_plus (setCount_of_neg m J S) (setCount_of_neg m' J' S')
      (hsq hk A hS ha hJ m) (hsq hk' A' hS' ha' hJ' m') fun N => (hN N).areEquivalentUpTo

/-- **Independence of the path and the data** in a flavour that the set admits. -/
theorem areLevelEquivalentOn_refl_of_admitsFlavour (hk : D.k = 1) (hS : IsClassClosed D S)
    (h : AdmitsFlavour D S f) : AreLevelEquivalentOn f D S D S := by
  rcases h with h | ⟨h, hf⟩
  · exact areLevelEquivalentOn_refl hk hS h f
  · exact areLevelEquivalentOn_of_arePlusEquivalentOn hk hk hS hS h h hf
      (arePlusEquivalentOn_refl hk hS h)

/-- **A diffeomorphism keeps the homology modulo two** in a flavour that both sets admit in the
same way. -/
theorem areLevelEquivalentOn_of_isPointedDiffeomorphism_of_admitsFlavour (hk : D.k = 1)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) (he : D.IsPointedDiffeomorphism D' e)
    (hS : IsClassClosed D S) (hS' : IsClassClosed D' S') (himg : IsImageSet e S S')
    (h : AdmitsFlavour D S f) (h' : AdmitsFlavour D' S' f) :
    AreLevelEquivalentOn f D S D' S' := by
  by_cases hf : BddBelow f.levels
  · obtain ⟨σ, -, -, -, hw⟩ := Beltrami.Deformation.exists_biholomorph_diagramAt_one e he
      (show (Beltrami.Deformation.ofDiffeomorph e he.1).weight 1 = 1 from
        Real.smoothTransition.one)
    exact areLevelEquivalentOn_of_arePlusEquivalentOn hk
      ((k_eq_of_image_range_eq σ.injective hw).trans hk) hS hS' h.hasDomainAntichain
      h'.hasDomainAntichain hf (arePlusEquivalentOn_of_isPointedDiffeomorphism_of_antichain
        hasPlusPersistence hk e he hS hS' himg h.hasDomainAntichain h'.hasDomainAntichain)
  · rcases h with h | ⟨-, hb⟩
    · rcases h' with h' | ⟨-, hb'⟩
      · exact areLevelEquivalentOn_of_isPointedDiffeomorphism hk e he hS hS' h h' himg f
      · exact absurd hb' hf
    · exact absurd hb hf

/-- **One pair of regular paths is enough**: if the signed counts there, reduced modulo two, have
isomorphic homology, so have the counts at all regular paths of all data. -/
theorem areLevelEquivalentOn_of_castTamedCount (hk : D.k = 1) (hk' : D'.k = 1)
    (hS : IsClassClosed D S) (hS' : IsClassClosed D' S') (ha : AdmitsFlavour D S f)
    (ha' : AdmitsFlavour D' S' f) {A : AnalyticData D} {A' : AnalyticData D'} {J : PlusPath D}
    {J' : PlusPath D'} (hJ : IsPlusRegular A J) (hJ' : IsPlusRegular A' J')
    (õ : TamedOrientations D) (q : TamedOrientations D') (m : Fin D.k) (m' : Fin D'.k)
    (h : Nonempty
      (levelHomology (fun a b n => Int.castRingHom (ZMod 2) (tamedCount õ m J S a b n))
          f.levels ≃ₗ[(ZMod 2)[X]]
        levelHomology (fun a b n => Int.castRingHom (ZMod 2) (tamedCount q m' J' S' a b n))
          f.levels)) :
    AreLevelEquivalentOn f D S D' S' := by
  have e : (fun a b n => Int.castRingHom (ZMod 2) (tamedCount õ m J S a b n)) =
      setCount D m J S :=
    funext fun a => funext fun b => funext fun n =>
      intCast_tamedCount hk hJ ha.hasDomainAntichain õ m a b n
  have e' : (fun a b n => Int.castRingHom (ZMod 2) (tamedCount q m' J' S' a b n)) =
      setCount D' m' J' S' :=
    funext fun a => funext fun b => funext fun n =>
      intCast_tamedCount hk' hJ' ha'.hasDomainAntichain q m' a b n
  rw [e, e'] at h
  exact .of_paths (isCountRelation_levelIso f) hJ hJ'
    (areLevelEquivalentOn_refl_of_admitsFlavour hk hS ha)
    (areLevelEquivalentOn_refl_of_admitsFlavour hk' hS' ha') h

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : _root_.Manifold.Orientation (𝓡 3) Y} {X X' : AnalyticDiagram o}
  {hd : 0 < X.genus + 1 - 1} {hd' : 0 < X'.genus + 1 - 1}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) Y}

/-- **Matched homologies of two diagrams** from a matching over the integers and isomorphic
homology modulo two of their pointed diagrams. -/
theorem haveMatchedHomologies_of_signedMatched_of_areLevelEquivalentOn
    (hf : X.IsAdmissibleFor f s) (hf' : X'.IsAdmissibleFor f s)
    (h : SignedMatched f (placedSet X hd (X.spinGenerators s))
      (placedSet X' hd' (X'.spinGenerators s)))
    (h₂ : AreLevelEquivalentOn f (pointed X hd) (X.spinGenerators s) (pointed X' hd')
      (X'.spinGenerators s)) :
    HaveMatchedHomologies X X' f s :=
  haveMatchedHomologies_of_signedMatched hf hf' h
    (AnalyticDiagram.holdsForGenericPath_mono (AnalyticBridge.holdsForGenericPath_isRegular X hd)
      fun J hJ => AnalyticDiagram.holdsForGenericPath_mono
        (AnalyticBridge.holdsForGenericPath_isRegular X' hd') fun J' hJ' =>
          h₂ (data X hd) (data X' hd') J J' hJ hJ' (0 : Fin 1) (0 : Fin 1))

end FurtherProofs.DInvariant.FloerTheory.ModTwo

end
