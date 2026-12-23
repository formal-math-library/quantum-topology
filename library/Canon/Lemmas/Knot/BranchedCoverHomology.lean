/-
The first homology of a double covering of the 3-sphere branched along a link.
-/
import Canon.Lemmas.BranchedCover.Group
import Canon.Lemmas.BranchedCover.Homeomorph
import Canon.Lemmas.Braid.ArtinDoubleCover
import Canon.Lemmas.Knot.ClosedBraidMeridianSphere
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.IsotopyExtensionLink
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Diagram.Presents

/-!
# The group of a double covering of the 3-sphere branched along a link

Let `K` be a link of the 3-sphere with at least one component and `p : M → S³` a double covering
branched along `K`.  By Alexander's theorem `K` is the closed braid of a word `w` on `n + 1`
strands.  The group of the complement of a closed braid is presented by the generators
`x_0, …, x_n` and the Artin relators of `w`, the generators being meridians
(`Braid.IsClosedBraid.exists_mulEquiv_presentedGroup_flatChart_sphere`); the group of `M` is the
kernel of the homomorphism to the group with two elements that is not trivial on the meridians,
modulo the squares of the meridians (`BranchedCover.exists_monoidHom_ker_of_flatChart`); and the
abelianisation of this quotient is the colouring group of the braid, `ℤ ^ (n + 1)` modulo the
rows of `1 - B` and the first basis vector, `B` being the Burau matrix of the braid at `t = -1`
(`Braid.nonempty_addEquiv_abelianization_of_isConj`).

## Main results

* `Braid.IsClosedBraid.nonempty_addEquiv_abelianization_of_isDoubleBranchedCover`: the
  abelianised group of a double covering branched along a closed braid.
* `Knot.Link.exists_isClosedBraid_isDiagramOf_closureDiagram`: a link with a diagram is a closed
  braid of a non-empty word whose closure diagram is a diagram of the same link.
* `Knot.Link.exists_closureDiagram_addEquiv_abelianization`: the abelianised group of a double
  covering branched along a link with a diagram.
-/

open Set Topology Manifold3 unitInterval
open scoped Manifold

noncomputable section

namespace Braid

open BranchedCover Metric

/-- **The first homology of a double branched covering of a closed braid.**  Let `L` be the
closed braid of a non-empty word `w` on `n + 1` strands and `p : M → S³` a double covering
branched along the image of `L` in the 3-sphere.  Then `M` is path-connected and its
abelianised fundamental group is the colouring group of the braid of `w`. -/
theorem IsClosedBraid.nonempty_addEquiv_abelianization_of_isDoubleBranchedCover {n m : ℕ}
    {w : List (Fin (n + 1 - 1) × Bool)} (hw : w ≠ [])
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraid w L) {M : Type*} [TopologicalSpace M]
    {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : IsDoubleBranchedCover p (Knot.stereoInv '' L.carrier)) :
    PathConnectedSpace M ∧ ∀ m₀ : M,
      Nonempty (Additive (Abelianization (FundamentalGroup M m₀)) ≃+ (Fin (n + 1) → ℤ) ⧸
        Burau.colouringRelations (BraidGroup.mk (n + 1) (FreeGroup.mk w))) := by
  -- the complement of the branch set is path-connected and the branch set is not empty
  have hpole : Knot.spherePole ∈ (Knot.stereoInv '' L.carrier)ᶜ := by
    rintro ⟨z, -, hz⟩
    have h1 : Knot.stereoInv z ∈ Set.range Knot.stereoInv := Set.mem_range_self z
    rw [Knot.range_stereoInv_eq_compl_pole, hz] at h1
    exact h1 rfl
  obtain ⟨hpcB, -, J₀, -, k₀, c₀, hk₀, -, -⟩ :=
    hL.exists_mulEquiv_presentedGroup_flatChart_sphere hw ⟨_, hpole⟩
  have : PathConnectedSpace ↥(Knot.stereoInv '' L.carrier)ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 hpcB
  have hB : (Knot.stereoInv '' L.carrier).Nonempty := by
    obtain ⟨j, -⟩ := hk₀ 0
    exact ⟨((c₀ j).toHomeomorph.symm (0, 0) : _),
      ((c₀ j).mem_iff _).2 (by rw [Homeomorph.apply_symm_apply])⟩
  -- a base point of the covering space off the branch set
  have := BranchedCover.pathConnectedSpace_preimage_compl hp hB
  obtain ⟨a⟩ : Nonempty ↥(p ⁻¹' (Knot.stereoInv '' L.carrier)ᶜ) := inferInstance
  -- the group of the complement, with its meridians, and the group of the covering space
  obtain ⟨-, e, J, hJ, k, c, hk, hcov, hconj⟩ :=
    hL.exists_mulEquiv_presentedGroup_flatChart_sphere hw
      ((Knot.stereoInv '' L.carrier)ᶜ.restrictPreimage p a)
  have := hJ
  let γ : ∀ j, Path (c j).base ((Knot.stereoInv '' L.carrier)ᶜ.restrictPreimage p a) :=
    fun j => PathConnectedSpace.somePath _ _
  obtain ⟨hpcM, χ, ι, hχ, hι, hker⟩ :=
    BranchedCover.exists_monoidHom_ker_of_flatChart hp hB c hcov a γ
  refine ⟨hpcM, fun m₀ => ?_⟩
  obtain ⟨E⟩ := nonempty_addEquiv_abelianization_of_isConj w e k hk
    (fun j => FundamentalGroup.fundamentalGroupMulEquivOfPath (γ j)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c j).meridian)))
    (fun j => hconj j (γ j)) χ hχ ι hι hker
  have F : FundamentalGroup M m₀ ≃* FundamentalGroup M (a : M) :=
    FundamentalGroup.fundamentalGroupMulEquivOfPathConnected m₀ a
  exact ⟨(MulEquiv.toAdditive F.abelianizationCongr).trans E⟩

end Braid

namespace Knot

open Diagram Metric

/-- A link of the 3-sphere with at least one component and with a diagram `(P, o)` is isotopic
to the image of a closed braid `L` of a non-empty word on `n + 1` strands, and `(P, o)` and the
closure diagram of the word are diagrams of `L`.  (Alexander's theorem and one
stabilisation.) -/
theorem Link.exists_isClosedBraid_isDiagramOf_closureDiagram {m : ℕ} (hm : 0 < m)
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {P : PD} {o : P.Orientation} (hP : P.IsDiagramOfSphere o K) :
    ∃ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool))
      (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      w ≠ [] ∧ Braid.IsClosedBraid w L ∧ K.IsotopicB L.toSphere ∧ P.IsDiagramOf o L ∧
        (Braid.closureDiagram w).IsDiagramOf (Braid.closureOrientation w) L := by
  obtain ⟨L, hKL, hPL⟩ := hP
  obtain ⟨L₁, h01, hbr⟩ := L.exists_isotopic_braided
  obtain ⟨n, β, w₀, L₀, -, hL₀, hiso₀⟩ := Braid.IsBraided.exists_isClosure (K := L₁) hbr
  have hn : 0 < n := by
    obtain ⟨f, -⟩ := hL₀
    exact Nat.pos_of_ne_zero fun h0 => by subst h0; exact (f ⟨0, hm⟩).elim0
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin (n + 1 + 1 - 1), i = Fin.last n := ⟨_, rfl⟩
  obtain ⟨L₂, hL₂, hiso₂⟩ := hL₀.exists_isotopic_stabilised i (by simp [hi]) true
  have hiso : L₂.IsotopicB L := hiso₂.symm.trans (hiso₀.trans h01.symm)
  obtain ⟨D, hD, L', h1, h2⟩ := hL₂.isDiagramOf
  exact ⟨n + 1, _, L₂, by simp, hL₂, hKL.trans (Knot.Link.isotopic_toSphere_iff.2 hiso).symm,
    hPL.of_isotopic hiso.symm, D, hD, L', h1, h2⟩

/-- **The first homology of a double branched covering of a link.**  Let `K` be a link of the
3-sphere with at least one component, `(P, o)` an oriented diagram of `K`, and `p : M → S³` a
double covering branched along `K`.  Then there is a braid word `w` on `n + 1` strands whose
closure diagram is a diagram of the same link of `ℝ³` as `(P, o)`, such that `M` is
path-connected and its abelianised fundamental group is the colouring group of the braid of
`w`. -/
theorem Link.exists_closureDiagram_addEquiv_abelianization {m : ℕ} (hm : 0 < m)
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {P : PD} {o : P.Orientation}
    (hP : P.IsDiagramOfSphere o K) {M : Type*} [TopologicalSpace M]
    {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : IsDoubleBranchedCover p K.carrier) :
    ∃ (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool))
      (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m),
      P.IsDiagramOf o L ∧
        (Braid.closureDiagram w).IsDiagramOf (Braid.closureOrientation w) L ∧
        PathConnectedSpace M ∧ ∀ m₀ : M,
          Nonempty (Additive (Abelianization (FundamentalGroup M m₀)) ≃+ (Fin (n + 1) → ℤ) ⧸
            Burau.colouringRelations (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w))) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨n, w, L, hw, hL, hKL, hPL, hQ⟩ :=
    Link.exists_isClosedBraid_isDiagramOf_closureDiagram hm hP
  obtain ⟨Φ, hΦ⟩ := hKL.exists_homeomorph_sphere
  have hΦ' : Knot.stereoInv '' L.carrier = Φ '' K.carrier := by
    rw [Knot.Link.image_carrier_eq_of_forall hΦ, Knot.Link.carrier_toSphere]
  have hp' : IsDoubleBranchedCover (Φ ∘ p) (Knot.stereoInv '' L.carrier) := by
    rw [hΦ']
    exact BranchedCover.isDoubleBranchedCover_homeomorph_comp hp Φ
  obtain ⟨hpc, hiso⟩ := hL.nonempty_addEquiv_abelianization_of_isDoubleBranchedCover hw hp'
  exact ⟨n, w, L, hPL, hQ, hpc, hiso⟩

end Knot
