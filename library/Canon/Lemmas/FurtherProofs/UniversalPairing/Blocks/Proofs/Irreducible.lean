/-
The union of irreducible manifolds along a surface with injective fundamental groups.
-/
import Canon.Bridge.Proofs.CassonGordon.CutAndPaste
import Canon.Bridge.Proofs.CassonGordon.Sides
import Canon.Bridge.Proofs.Waldhausen.InjectsGlue
import Canon.Lemmas.Manifold3.Pi1Injective
import Canon.Lemmas.FurtherProofs.UniversalPairing.Blocks.Wall
import Canon.Lemmas.FieldTheoryResults.UniversalPairing.FiniteGroupCount

/-!
# Unions along an incompressible surface

Let `A` and `B` be irreducible three-manifolds bounded by the surface `S`, whose fundamental groups
inject in theirs.  Then the union is irreducible, by cutting and pasting along `S`, and the
fundamental groups of `S` inject in that of the union.

## Main results

* `UniversalPairing.isIrreducible_of_isUnionAlong`
-/

open scoped Manifold ContDiff
open Set Function Topology Metric BordismB Manifold FieldTheoryResults.UniversalPairing

noncomputable section

namespace UniversalPairing

section Spaces

variable {S M X : Type*} [TopologicalSpace S] [TopologicalSpace M] [TopologicalSpace X]

/-- The range of an embedding which is injective on fundamental groups. -/
theorem isPi1Injective_range {f : C(S, M)} (hf : IsEmbedding f)
    (hinj : ∀ p, Injective (FundamentalGroup.map f p)) : Manifold3.IsPi1Injective (range f) := by
  rintro ⟨_, p, rfl⟩
  refine Injective.of_comp_right ?_ (FundamentalGroup.map_homeomorph_bijective hf.toHomeomorph p).2
  intro c c' h
  refine hinj p ?_
  induction c using Path.Homotopic.Quotient.ind with | mk l => ?_
  induction c' using Path.Homotopic.Quotient.ind with | mk l' => ?_
  exact h

/-- A zero set which is the image of a surface injects in the image of a manifold if the surface
does so in the manifold. -/
theorem injectsIn_range {f : C(S, M)} (hf : IsEmbedding f)
    (hinj : ∀ p, Injective (FundamentalGroup.map f p)) {i : M → X} (hi : IsEmbedding i)
    {g : X → ℝ} (hg : ∀ x, g x = 0 ↔ ∃ p, i (f p) = x) :
    WaldhausenSphere.InjectsIn g (range i) := by
  intro F γ hF hFA hγ
  let d : closedBall (0 : ℂ) 1 → M := fun z => hi.toHomeomorph.symm ⟨F z, hFA z.2⟩
  have hd : ∀ z, i (d z) = F z := fun z =>
    congrArg Subtype.val (hi.toHomeomorph.apply_symm_apply ⟨F z, hFA z.2⟩)
  obtain ⟨G, hG, hGS, hGd⟩ := (isPi1Injective_range hf hinj).exists_extension d
    (hi.toHomeomorph.symm.continuous.comp
      ((continuousOn_iff_continuous_domRestrict.1 hF).subtype_mk _)) fun z hz => by
    obtain ⟨p, hp⟩ := (hg _).1 (γ ⟨z, mem_sphere_zero_iff_norm.2 hz⟩).2
    exact ⟨p, hi.injective (hp.trans ((hγ _).trans (hd z).symm))⟩
  refine (Circle.nullhomotopic_iff_exists_extension_closedBall γ).2
    ⟨⟨fun z => ⟨i (G z), (hg _).2 ?_⟩, (hi.continuous.comp hG).subtype_mk _⟩, fun u =>
      Subtype.ext ?_⟩
  · obtain ⟨p, hp⟩ := hGS ⟨z, rfl⟩
    exact ⟨p, congrArg i hp⟩
  · change i (G (Circle.toClosedBall u)) = γ u
    rw [hGd _ (Circle.norm_coe u), hd, hγ]
    rfl

end Spaces

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S} {X : ClosedOrientedManifold 3}

/-- Smooth spheres in the image of the inside of an irreducible manifold bound balls there. -/
theorem spheresBoundBalls_image_compl_range {i : A.carrier → X.carrier} (hi : IsEmbedding i)
    (hO : IsOpen (i '' (range A.boundaryMap)ᶜ)) (hA : Manifold3.IsIrreducible A.carrier) :
    Canon.Chartwise.SpheresBoundBalls (i '' (range A.boundaryMap)ᶜ) := by
  have hint : Canon.manifoldInterior 3 A.carrier = (range A.boundaryMap)ᶜ := by
    rw [A.isBoundary_boundaryMap.2.2.1, ← Canon.manifoldBoundary_eq_boundary]
    exact (compl_compl _).symm
  have h := (hA.toOther (TopManifold.isTopologicalManifold_of_compactSpace fun x =>
    ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩)).isIrreducible_manifoldInterior
  exact Canon.Chartwise.spheresBoundBalls_of_isIrreducible X.orientation.toOther ⟨_, hO⟩
    (h.of_homeomorph ((Homeomorph.setCongr hint).trans (hi.homeomorphImage _)))

variable {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {i : A.carrier → X.carrier}
  {j : B.carrier → X.carrier}

/-- The wall injects in both halves of a union if the surface injects in both manifolds. -/
theorem injectsIn_range_union (h : A.IsUnionAlong B a b X i j)
    (hSA : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion A) p))
    (hSB : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion B) p)) {g : X.carrier → ℝ}
    (hg : ∀ x, g x = 0 ↔ ∃ p, i (A.boundaryMap p) = x) :
    WaldhausenSphere.InjectsIn g (range i) ∧ WaldhausenSphere.InjectsIn g (range j) := by
  obtain ⟨-, -, hi, hj, hi', hj', -, hmeet, -⟩ := h
  exact ⟨injectsIn_range A.isBoundary_boundaryMap.2.1 hSA
      (hi.continuous.isClosedEmbedding hi').isEmbedding hg,
    injectsIn_range B.isBoundary_boundaryMap.2.1 hSB
      (hj.continuous.isClosedEmbedding hj').isEmbedding fun x => (hg x).trans
        (exists_congr fun p => by rw [(hmeet _ _).2 ⟨p, rfl, rfl⟩]; rfl)⟩

/-- **The union of irreducible manifolds along an incompressible surface is irreducible.** -/
theorem isIrreducible_of_isUnionAlong (h : A.IsUnionAlong B a b X i j)
    (hA : Manifold3.IsIrreducible A.carrier) (hB : Manifold3.IsIrreducible B.carrier)
    (hSA : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion A) p))
    (hSB : ∀ p, Injective (FundamentalGroup.map (boundaryInclusion B) p)) :
    Manifold3.IsIrreducible X.carrier := by
  obtain ⟨g, hg, hreg, h0, h1, h2, h3, h4⟩ := exists_wallFunction h
  obtain ⟨h5, h6⟩ := injectsIn_range_union h hSA hSB h0
  have hi := (h.2.2.1.continuous.isClosedEmbedding h.2.2.2.2.1).isEmbedding
  have hj := (h.2.2.2.1.continuous.isClosedEmbedding h.2.2.2.2.2.1).isEmbedding
  have ho : IsOpen {x | 0 < g x} := isOpen_lt continuous_const hg.continuous
  have ho' : IsOpen {x | g x < 0} := isOpen_lt hg.continuous continuous_const
  have hS : {x | x ∈ univ ∧ g x = 0} = {x | g x = 0} := by simp
  have : SecondCountableTopology X.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) X.carrier
  refine CassonGordon.isIrreducible_of_ballsIn_univ X.orientation (fun Z hZ _ => ?_)
    (Homeomorph.refl _)
  refine CassonGordon.boundsSmoothBallIn_of_cut (φ := g) (A := {x | 0 < g x})
    (B := {x | g x < 0}) (V := univ) (W := univ) isOpen_univ ho ho' isOpen_univ
    (disjoint_left.2 fun x (hx : 0 < g x) hx' => lt_asymm hx hx') hg.contMDiffOn
    (fun x _ => hreg x) ?_ (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) isOpen_univ ?_ ?_ ?_ ?_ hZ
    (subset_univ _) (subset_univ _)
  · refine (eq_univ_of_forall fun x => ?_).symm
    rcases lt_trichotomy (g x) 0 with h | h | h
    exacts [.inl (.inr h), .inr ⟨trivial, h⟩, .inl (.inl h)]
  · rw [hS, inter_univ, show {x | 0 < g x} ∪ {x | g x = 0} = {x | 0 ≤ g x} from
      ext fun x => (or_congr_right eq_comm).trans (le_iff_lt_or_eq (a := 0) (b := g x)).symm, ← h2]
    exact h5.fillable
  · rw [hS, inter_univ, show {x | g x < 0} ∪ {x | g x = 0} = {x | g x ≤ 0} from
      ext fun x => (le_iff_lt_or_eq (a := g x) (b := 0)).symm, ← h4]
    exact h6.fillable
  · exact CassonGordon.ballsIn_of_spheresBoundBalls
      (h1 ▸ spheresBoundBalls_image_compl_range hi (h1 ▸ ho) hA)
  · exact CassonGordon.ballsIn_of_spheresBoundBalls
      (h3 ▸ spheresBoundBalls_image_compl_range hj (h3 ▸ ho') hB)

end UniversalPairing
