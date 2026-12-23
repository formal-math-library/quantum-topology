/-
Two manifolds with a common open part that contains the holomorphic discs.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.GeneratorSigns
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.OpenEmbedding
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.SameCohomology

/-!
# A common open part

If two manifolds have a common open part that contains the holomorphic discs, then the cohomology
with signs is the same in both, as soon as the systems of orientations of the common part are
unique up to signs of the generators.

## Main definitions and results

* `SeidelSmith.ContainsStrips`: an open embedding whose image contains the discs.
* `SeidelSmith.ContainsStrips.sameSignedCohomology`: the open part has the same cohomology.
* `SeidelSmith.SameSignedCohomology.of_containsStrips`: a common open part gives equal cohomology.
* `SeidelSmith.SameSignedCohomology.image`: diffeomorphisms carry cohomology along.
-/

open Set HeegaardFloer FloerAnalysis.Orientation Function
open EmbeddedKahler (rigidStrips)
open FarFloer.Sutured (restrictPath inclMap mfderiv_opens_val)
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {Z X X' : Type} [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X']

/-- The map `j` is an open embedding that carries the structures `K` to `J`, and its image contains
the holomorphic discs between the subsets `Tα` and `Tβ`, of which finitely many are rigid. -/
structure ContainsStrips (j : C(Z, X)) (K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (Tα Tβ : Set X) : Prop where
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ j
  injective : Injective j
  intertwinesPaths : IntertwinesPaths j K J
  isAlmostComplexPath : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J
  inter_subset : Tα ∩ Tβ ⊆ range j
  containsDiscs : ContainsDiscs J Tα Tβ (range j)
  finite_rigidStrips : ∀ x ∈ Tα ∩ Tβ, ∀ y ∈ Tα ∩ Tβ, (rigidStrips J Tα Tβ x y).Finite

variable {j : C(Z, X)} {j' : C(Z, X')} {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'}
  {Tα Tβ : Set X} {Tα' Tβ' : Set X'} {deg : X → ℤ} {deg' : X' → ℤ} {R : Type*} [CommRing R]

/-- An open subset that contains the discs. -/
theorem containsStrips_inclMap (O : TopologicalSpace.Opens X)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hx : Tα ∩ Tβ ⊆ O) (hd : ContainsDiscs J Tα Tβ O)
    (hfin : ∀ x ∈ Tα ∩ Tβ, ∀ y ∈ Tα ∩ Tβ, (rigidStrips J Tα Tβ x y).Finite) :
    ContainsStrips (inclMap O) (restrictPath O J) J Tα Tβ where
  isLocalDiffeomorph := Manifold.isLocalDiffeomorph_subtype_val O
  injective := Subtype.val_injective
  intertwinesPaths s _ z v := (DFunLike.congr_fun (mfderiv_opens_val O z) _).trans
    (congrArg (J s z) (DFunLike.congr_fun (mfderiv_opens_val O z) v).symm)
  isAlmostComplexPath := hJ
  inter_subset x h := ⟨⟨x, hx h⟩, rfl⟩
  containsDiscs x hx y hy u hu hh z := ⟨⟨u z, hd x hx y hy u hu hh z⟩, rfl⟩
  finite_rigidStrips := hfin

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- An open subset contains the discs of a manifold to which a diffeomorphism carries its discs. -/
theorem containsStrips_opens (e : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X')
    (O : TopologicalSpace.Opens X) (he : IntertwinesOn e O J J')
    (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J') (hx : Tα' ∩ Tβ' ⊆ e '' O)
    (hd : ContainsDiscs J' Tα' Tβ' (e '' O))
    (hfin : ∀ x ∈ Tα' ∩ Tβ', ∀ y ∈ Tα' ∩ Tβ', (rigidStrips J' Tα' Tβ' x y).Finite) :
    ContainsStrips (⟨fun z : O => e z, e.continuous.comp continuous_subtype_val⟩ : C(O, X'))
      (restrictPath O J) J' Tα' Tβ' where
  isLocalDiffeomorph z :=
    (Manifold.isLocalDiffeomorph_subtype_val O z).comp _ _ (e.isLocalDiffeomorph _)
  injective := e.injective.comp Subtype.val_injective
  intertwinesPaths s hs z v := by
    have h : (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (fun z : O => e z) z :
        (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) = mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e z :=
      (mfderiv_comp z (e.mdifferentiable (by simp) _)
        ((contMDiff_subtype_val (n := ∞) z).mdifferentiableAt (by simp))).trans
          (congrArg (ContinuousLinearMap.comp _) (mfderiv_opens_val O z))
    exact (DFunLike.congr_fun h _).trans ((he s hs z z.2 v).symm.trans
      (congrArg (J' s (e z)) (DFunLike.congr_fun h v).symm))
  isAlmostComplexPath := hJ'
  inter_subset _ h := let ⟨z, hz, hzx⟩ := hx h; ⟨⟨z, hz⟩, hzx⟩
  containsDiscs x hx y hy u hu hh z :=
    let ⟨w, hw, hwz⟩ := hd x hx y hy u hu hh z; ⟨⟨w, hw⟩, hwz⟩
  finite_rigidStrips := hfin

/-- **Systems up to signs of the generators.**  If the systems of orientations of one pair differ by
signs of the generators only, and all systems of another pair have the cohomology of some of these,
the cohomology with signs is the same. -/
theorem SameSignedCohomology.of_forall_exists {d₀ : ℕ} {X₀ : Type} [TopologicalSpace X₀]
    [ChartedSpace (Fin d₀ → ℂ) X₀] [IsManifold 𝓘(ℝ, Fin d₀ → ℂ) ∞ X₀]
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin d₀ → ℂ) X₀} {A B : Set X₀} {deg₀ : X₀ → ℤ} {c : ℤ}
    (h : ∀ o₀ : CoherentOrientation {J₀} A B, ∃ o : CoherentOrientation {J} Tα Tβ,
      (signedDifferential R o J ∘ₗ signedDifferential R o J = 0 ↔
        signedDifferential R o₀ J₀ ∘ₗ signedDifferential R o₀ J₀ = 0) ∧
      ∀ k, Nonempty (SignedCohomology R o₀ J₀ deg₀ (k + c) ≃ₗ[R] SignedCohomology R o J deg k))
    (hu : ∀ o o' : CoherentOrientation {J} Tα Tβ, ∃ f, DiffersAtGenerators o o' f)
    (hne : Nonempty (CoherentOrientation {J₀} A B)) (h0 : ∃ o : CoherentOrientation {J} Tα Tβ,
      signedDifferential R o J ∘ₗ signedDifferential R o J = 0) :
    SameSignedCohomology R J₀ A B deg₀ J Tα Tβ deg c := by
  obtain ⟨o₁, h₁⟩ := h0
  have h2 : ∀ o : CoherentOrientation {J} Tα Tβ,
      signedDifferential R o J ∘ₗ signedDifferential R o J = 0 := fun o =>
    let ⟨_, hf⟩ := hu o₁ o
    (nonempty_signedCohomology_equiv hf R deg 0).2 h₁
  refine ⟨hne, ⟨o₁⟩, fun o₀ => ?_, h2, fun o₀ o k => ?_⟩
  · obtain ⟨o, ho, -⟩ := h o₀
    exact ho.1 (h2 o)
  · obtain ⟨o', -, he⟩ := h o₀
    obtain ⟨f, hf⟩ := hu o' o
    exact (he k).map2 LinearEquiv.trans (nonempty_signedCohomology_equiv hf R deg k).1

/-- **An open part that contains the discs** has the same cohomology with signs, if its systems of
orientations are unique up to signs of the generators. -/
theorem ContainsStrips.sameSignedCohomology (hj : ContainsStrips j K J Tα Tβ)
    (hK : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) K) (deg : X → ℤ)
    (hu : ∀ o o' : CoherentOrientation ({K} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z)) (j ⁻¹' Tα)
      (j ⁻¹' Tβ), ∃ f, DiffersAtGenerators o o' f) (h : Nonempty (CoherentOrientation {J} Tα Tβ))
    (h0 : (∃ o : CoherentOrientation {J} Tα Tβ,
        signedDifferential R o J ∘ₗ signedDifferential R o J = 0) ∨
      ∃ o : CoherentOrientation ({K} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z)) (j ⁻¹' Tα)
        (j ⁻¹' Tβ), signedDifferential R o K ∘ₗ signedDifferential R o K = 0) :
    SameSignedCohomology R J Tα Tβ deg K (j ⁻¹' Tα) (j ⁻¹' Tβ) (deg ∘ j) 0 := by
  have key := fun o => (exists_signedCohomology_equiv_of_isLocalDiffeomorph hj.isLocalDiffeomorph
    hj.injective hj.intertwinesPaths hK hj.isAlmostComplexPath hj.inter_subset hj.containsDiscs
    hj.finite_rigidStrips o).imp fun _ h => h R
  refine .of_forall_exists (fun o => (key o).imp fun o' ho => ⟨ho.1, fun k => ?_⟩) hu h
    (h0.elim (fun ⟨o, ho⟩ => (key o).imp fun _ h => h.1.2 ho) id)
  rw [add_zero]
  exact ho.2 deg k

/-- **A common open part** that contains the discs, with one system of orientations up to signs of
the generators, gives the same cohomology with signs. -/
theorem SameSignedCohomology.of_containsStrips (hj : ContainsStrips j K J Tα Tβ)
    (hj' : ContainsStrips j' K J' Tα' Tβ') (hK : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) K)
    (hα : j ⁻¹' Tα = j' ⁻¹' Tα') (hβ : j ⁻¹' Tβ = j' ⁻¹' Tβ') (hdeg : deg ∘ j = deg' ∘ j')
    (hu : ∀ o o' : CoherentOrientation ({K} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z)) (j ⁻¹' Tα)
      (j ⁻¹' Tβ), ∃ f, DiffersAtGenerators o o' f) (h : Nonempty (CoherentOrientation {J} Tα Tβ))
    (h' : Nonempty (CoherentOrientation {J'} Tα' Tβ'))
    (h0 : ∀ o : CoherentOrientation {J} Tα Tβ,
      signedDifferential R o J ∘ₗ signedDifferential R o J = 0) :
    SameSignedCohomology R J Tα Tβ deg J' Tα' Tβ' deg' 0 := by
  have h1 := hj.sameSignedCohomology hK deg hu h (h.elim fun o => .inl ⟨o, h0 o⟩)
  rw [hα, hβ] at hu h1
  have h2 := hj'.sameSignedCohomology hK deg' hu h'
    (h1.nonempty_snd.elim fun o => .inr ⟨o, h1.comp_self_snd o⟩)
  rw [hdeg] at h1
  simpa using h1.trans h2.symm

/-- **Diffeomorphisms** carry cohomology with signs along. -/
theorem SameSignedCohomology.image {d₀ : ℕ} {X₀ : Type*} [TopologicalSpace X₀]
    [ChartedSpace (Fin d₀ → ℂ) X₀] [IsManifold 𝓘(ℝ, Fin d₀ → ℂ) ∞ X₀]
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin d₀ → ℂ) X₀} {A B : Set X₀} {deg₀ : X₀ → ℤ} {c : ℤ}
    (h : SameSignedCohomology R J₀ A B deg₀ J Tα Tβ deg c)
    (e : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X') (he : IntertwinesOn e univ J J')
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J')
    (hα : e ⁻¹' Tα' = Tα) (hβ : e ⁻¹' Tβ' = Tβ) (hdeg : deg' ∘ e = deg)
    (hfin : ∀ x ∈ Tα ∩ Tβ, ∀ y ∈ Tα ∩ Tβ, (rigidStrips J Tα Tβ x y).Finite)
    (hfin' : ∀ x ∈ Tα' ∩ Tβ', ∀ y ∈ Tα' ∩ Tβ', (rigidStrips J' Tα' Tβ' x y).Finite) :
    SameSignedCohomology R J₀ A B deg₀ J' Tα' Tβ' deg' c := by
  have key := fun o => (exists_signedCohomology_equiv_of_isLocalDiffeomorph
    (j := ⟨e, e.continuous⟩) e.isLocalDiffeomorph e.injective
    (fun s hs p v => (he s hs p trivial v).symm) hJ hJ' (fun x _ => e.surjective x)
    (fun _ _ _ _ _ _ _ z => e.surjective _) hfin' o).imp fun _ h => h R
  have hI : IntertwinesPaths e.symm J' J := fun s hs p v =>
    (show ModuliTransport.Intertwines e (fun _ => J s) fun _ => J' s from
      fun _ p v => (he s hs p trivial v).symm).symm 0 p v
  obtain ⟨o⟩ := h.nonempty_snd
  obtain ⟨o', -⟩ := exists_signedCohomology_equiv_of_isLocalDiffeomorph.{0}
    (j := ⟨e.symm, e.symm.continuous⟩) e.symm.isLocalDiffeomorph e.symm.injective hI hJ' hJ
    (fun x _ => e.symm.surjective x) (fun _ _ _ _ _ _ _ z => e.symm.surjective _) hfin o
  subst hα hβ hdeg
  have hs : ∀ T : Set X', e.symm ⁻¹' (e ⁻¹' T) = T := e.toEquiv.symm_preimage_preimage
  refine ⟨h.nonempty_fst, hs Tα' ▸ hs Tβ' ▸ ⟨o'⟩, h.comp_self_fst, fun o' => ?_, fun o₀ o' k => ?_⟩
  · obtain ⟨o₁, h₁, -⟩ := key o'
    exact h₁.1 (h.comp_self_snd o₁)
  · obtain ⟨o₁, -, h₁⟩ := key o'
    exact (h.nonempty_equiv o₀ o₁ k).map2 (fun e₁ e₂ => e₁.trans e₂.symm) (h₁ deg' k)

end SeidelSmith
