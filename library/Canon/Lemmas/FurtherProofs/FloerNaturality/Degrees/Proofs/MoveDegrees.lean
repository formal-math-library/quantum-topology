/-
The maps of moves keep the degrees of plus homology.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Assembly.Proofs.FromSystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.Assembly.Proofs.HomologySystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.Involutive.Proofs.Degrees
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ModelLoops

/-!
# The degrees of the maps of moves

In a structure with torsion first Chern class naturality maps are homotopic to homogeneous maps, so
the isomorphism of `HF⁺` that one of them induces shifts all degrees by one number.  In a rational
grading some isomorphism keeps the degrees.  They are bounded below, so the number is zero.

## Main results

* `FurtherProofs.FloerNaturality.IsJoinedSystem.hasPlusDegree_iff`: canonical isomorphisms.
* `FurtherProofs.FloerNaturality.hasPlusDegree_iff_of_isMoveMaps`: the maps of moves.
-/

open Set HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis StatementNotions
open FloerTheory.ConjugationDegree FloerTheory.VertexShift
open FloerTheory.TorsionGrading (gradingIndeterminacy_eq_zero)
open KnotFloer (IsHomogeneous)
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- An injective map of graded groups that shifts the degrees carries only the elements of one
degree to those of the shifted degree. -/
theorem mem_iff_of_isInternal {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {𝒜 : ℤ → AddSubgroup A} {ℬ : ℤ → AddSubgroup B} (h𝒜 : DirectSum.IsInternal 𝒜)
    (hℬ : DirectSum.IsInternal ℬ) {c : ℤ} {e : A →+ B} (he : Function.Injective e)
    (h : ∀ k, ∀ a ∈ 𝒜 k, e a ∈ ℬ (k + c)) {k : ℤ} {a : A} : a ∈ 𝒜 k ↔ e a ∈ ℬ (k + c) := by
  refine ⟨h k a, fun ha => ?_⟩
  obtain ⟨u, hu, w, hw, rfl⟩ := AddSubgroup.mem_sup.1
    (show a ∈ 𝒜 k ⊔ ⨆ (j) (_ : j ≠ k), 𝒜 j by
      obtain ⟨v, rfl⟩ := h𝒜.surjective a
      classical
      rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum]
      refine sum_mem fun j _ => ?_
      rcases eq_or_ne j k with rfl | hj
      · exact AddSubgroup.mem_sup_left (v j).2
      · exact AddSubgroup.mem_sup_right
          (AddSubgroup.mem_iSup_of_mem j (AddSubgroup.mem_iSup_of_mem hj (v j).2)))
  have hw' : e w ∈ ⨆ (i) (_ : i ≠ k + c), ℬ i :=
    (iSup₂_le fun j hj a ha => AddSubgroup.mem_iSup_of_mem (j + c)
      (AddSubgroup.mem_iSup_of_mem (by simpa using hj) (h j a ha)) :
        ⨆ (j) (_ : j ≠ k), 𝒜 j ≤ (⨆ (i) (_ : i ≠ k + c), ℬ i).comap e) hw
  have h0 : e w = 0 := AddSubgroup.disjoint_def.1 (hℬ.addSubgroup_iSupIndep (k + c))
    (by simpa using sub_mem ha (h k u hu)) hw'
  rwa [he (h0.trans (map_zero e).symm), add_zero]

section Levels

variable {G G' : Type*} [Finite G] [Finite G'] {c : G → G → ℤ → ZMod 2}
  {c' : G' → G' → ℤ → ZMod 2} {M : G → ℤ} {M' : G' → ℤ} (H : GradedTower.IsGradedBy c M)
include H

/-- Homology that is not zero has a generator. -/
theorem nonempty_of_nontrivial (h : Nontrivial (levelHomology c Flavour.plus.levels)) :
    Nonempty G := by
  obtain ⟨q, a, ha, hne⟩ := exists_levelPlusPiece_ne_zero H h
  by_contra hG
  exact hne (levelPlusPiece_eq_zero_of_lt H (fun x => absurd ⟨x⟩ hG) ha)

/-- **An injective map induced by a homogeneous map** shifts the degrees of all classes. -/
theorem mem_levelPlusPiece_iff (H' : GradedTower.IsGradedBy c' M')
    {φ : (G × Flavour.plus.levels →₀ ZMod 2) →ₗ[ZMod 2] (G' × Flavour.plus.levels →₀ ZMod 2)}
    {k : ℤ} (hφ : IsHomogeneous (levelDegree M) (levelDegree M') k φ)
    {m : levelHomology c Flavour.plus.levels →ₗ[(ZMod 2)[X]] levelHomology c' Flavour.plus.levels}
    (hm : InducesOnHomology φ m) (hi : Function.Injective m) {q : ℤ}
    {a : levelHomology c Flavour.plus.levels} :
    a ∈ levelPlusPiece c M q ↔ m a ∈ levelPlusPiece c' M' (q + k) := by
  refine mem_iff_of_isInternal (e := m.toAddMonoidHom) (GradedTower.isInternal_piece H .plus)
    (GradedTower.isInternal_piece H' .plus) hi fun j a ha => ?_
  obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece (H.commute .plus) ha
  obtain ⟨hfv, e⟩ := hm.2.2 v ((mem_stableCycles (H.commute .plus)).2 hv)
  exact e ▸ cycleClass_mem_piece (H'.commute .plus)
    (hv := (mem_stableCycles (H'.commute .plus)).1 hfv)
    (KnotFloer.SurgeryFormula.apply_mem_supported hφ hs)

end Levels

namespace IsJoinedSystem

variable {X : BasedThreeManifold} {s : X.SpinClass}

/-- Every isomorphism of the system is induced by a naturality map. -/
theorem exists_isNaturalityMap {f : Flavour}
    {Φ : ∀ n k : FloerVertex X f s, n.floerGroup ≃ₗ[(ZMod 2)[X]] k.floerGroup}
    (hΦ : IsJoinedSystem Φ) (n k : FloerVertex X f s) :
    ∃ φ, IsNaturalityMap n k φ ∧ InducesOnHomology φ (Φ n k).toLinearMap := by
  have S := hasNaturalityMaps (f := f) s
  induction hΦ.joined n k with
  | refl => exact ⟨_, .refl n, by rw [hΦ.isTransitiveSystem.1]; exact .id⟩
  | @tail b c _ hbc ih =>
    obtain ⟨φ, hφ, hi⟩ := ih
    obtain ⟨ψ, hψ, hi'⟩ := exists_isNaturalityMap_of_isStepMap S.exists_map S.areHomotopic hbc
    rw [← hΦ.isTransitiveSystem.2 n b c]
    exact ⟨_, hφ.trans hψ, hi'.comp hi⟩

/-- The classes of degree `i` at a vertex. -/
abbrev piece (n : FloerVertex X .plus s) (M : n.diagram.Generator → ℤ) (i : ℤ) :
    AddSubgroup n.floerGroup :=
  levelPlusPiece (fun x y : n.diagram.spinGenerators s => levelCount SymmetricProductSpace.mk
    (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) n.diagram.basepoint n.path
    (x.1 : n.diagram.SymProduct) (y.1 : n.diagram.SymProduct)) (fun x => M x) i

variable {Φ : ∀ n k : FloerVertex X .plus s, n.floerGroup ≃ₗ[(ZMod 2)[X]] k.floerGroup}
  (hΦ : IsJoinedSystem Φ) (ht : HasTorsionChernClass X.orientation s) {deg : DegreeFamily}
  {n k : FloerVertex X .plus s} {M : n.diagram.Generator → ℤ} {M' : k.diagram.Generator → ℤ}
include hΦ ht

/-- **The canonical isomorphisms** shift all degrees by one number. -/
theorem exists_mem_piece_iff (hM : n.diagram.IsRelativeGrading (n.diagram.spinGenerators s) M)
    (hM' : k.diagram.IsRelativeGrading (k.diagram.spinGenerators s) M') :
    ∃ r : ℤ, ∀ i a, a ∈ piece n M i ↔ Φ n k a ∈ piece k M' (i + r) := by
  have := AnalyticBridge.finite_generator n.diagram
  have := AnalyticBridge.finite_generator k.diagram
  obtain ⟨φ, hφ, hi⟩ := hΦ.exists_isNaturalityMap n k
  obtain ⟨r, ψ, hψ, e⟩ := isHomogeneousUpToHomotopy_of_isNaturalityMap ht hφ hM hM'
  exact ⟨r, fun _ _ => mem_levelPlusPiece_iff
    (GradedTower.isGradedBy_levelCount n.path hM (gradingIndeterminacy_eq_zero ht _ subset_rfl))
    (GradedTower.isGradedBy_levelCount k.path hM' (gradingIndeterminacy_eq_zero ht _ subset_rfl))
    hψ (inducesOnHomology_of_areHomotopic hi e) (Φ n k).injective⟩

/-- Changes of the path keep the degrees. -/
theorem mem_piece_path_iff (hM : n.diagram.IsRelativeGrading (n.diagram.spinGenerators s) M)
    {J : n.diagram.StructurePath} (hJ : J ∈ GenericPaths n.diagram) {i : ℤ} {a : n.floerGroup} :
    a ∈ piece n M i ↔
      Φ n { n with path := J, mem_generic := hJ } a ∈
        piece { n with path := J, mem_generic := hJ } M i := by
  have := AnalyticBridge.finite_generator n.diagram
  obtain ⟨m, ⟨T, K, hK, hreg, hi⟩, -⟩ :=
    FloerTheory.ContinuationEdge.exists_bijective_of_mem_genericPaths' n.isAdmissible n.mem_generic hJ
  have e := hΦ.eq_of_isStepMap n { n with path := J, mem_generic := hJ } m
    (.continuation (n := n) (J := J) (hJ := hJ) m ⟨T, K, hK, hreg, hi⟩)
  have h0 := gradingIndeterminacy_eq_zero ht n.diagram (subset_refl (n.diagram.spinGenerators s))
  have hd : ShiftsBy (fun x : n.diagram.spinGenerators s => M x)
      (fun x : n.diagram.spinGenerators s => M x) 0 fun x y =>
        continuationCount (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) n.diagram.basepoint K
          x.1.1 y.1.1 := fun x y j hj => by
    simpa using (sub_eq_of_continuationCount ht hM x.2 hj).2
  rw [continuationChainMap_eq_levelMap] at hi
  have := mem_levelPlusPiece_iff (GradedTower.isGradedBy_levelCount n.path hM h0)
    (GradedTower.isGradedBy_levelCount J hM h0) hd.isHomogeneous (e ▸ hi)
    (Φ n { n with path := J, mem_generic := hJ }).injective (q := i) (a := a)
  rwa [add_zero] at this

omit hΦ in
/-- The classes of degree `i + b` are those of the piece `i`. -/
theorem hasPlusDegree_add_iff {b : ℚ} (hM : IsLiftedGrading deg n.diagram s M b)
    {x : n.diagram.Generator} (hx : x ∈ n.diagram.spinGenerators s) (i : ℤ) (a : n.floerGroup) :
    HasPlusDegree deg n.diagram s n.path (i + b) a ↔ a ∈ piece n M i := by
  refine (FloerAnalysis.hasPlusDegree_iff (gradingIndeterminacy_eq_zero ht _ subset_rfl)
    hx hM _ a).trans ⟨fun ⟨l, hl, e⟩ => ?_, fun h => ⟨i, h, rfl⟩⟩
  obtain rfl : i = l := by exact_mod_cast add_right_cancel e
  exact hl

/-- **The canonical isomorphisms of `HF⁺` keep the degrees** of an absolute grading. -/
theorem hasPlusDegree_iff (hdeg : IsAbsoluteGrading deg) (hn : 0 < n.diagram.genus)
    (hk : 0 < k.diagram.genus) (q : ℚ) (a : n.floerGroup) :
    HasPlusDegree deg n.diagram s n.path q a ↔
      HasPlusDegree deg k.diagram s k.path q (Φ n k a) := by
  have := AnalyticBridge.finite_generator n.diagram
  have := AnalyticBridge.finite_generator k.diagram
  have : ConnectedSpace X.carrier :=
    n.diagram.isDiagram.complexStructure.isHeegaardSplitting.connectedSpace
  -- generic paths at which some isomorphism keeps the degrees
  obtain ⟨J, hJ, hiso⟩ := FlavourLevels.exists_path n.diagram
    (AnalyticDiagram.holdsForGenericPath_and
      (InvolutiveCobordism.holdsForGenericPath_mem_genericPaths n.diagram (by omega)
        (n.mem_generic.2.1.imp fun _ hU => hU.1))
      (hdeg.invariant (Diffeomorph.refl (𝓡 3) X.carrier ∞) s s n.diagram k.diagram
        X.orientation.preserves_diffeomorph_refl
        (DInvariant.FloerTheory.CorrectionTerm.isCarriedBy_refl s) ht hn hk n.isAdmissible
        k.isAdmissible))
  obtain ⟨J', hJ', Θ, hΘ⟩ := FlavourLevels.exists_path k.diagram
    (AnalyticDiagram.holdsForGenericPath_and
      (InvolutiveCobordism.holdsForGenericPath_mem_genericPaths k.diagram (by omega)
        (k.mem_generic.2.1.imp fun _ hU => hU.1)) hiso)
  let n₀ : FloerVertex X .plus s := { n with path := J, mem_generic := hJ }
  let k₀ : FloerVertex X .plus s := { k with path := J', mem_generic := hJ' }
  rcases subsingleton_or_nontrivial n₀.floerGroup with hz | hz
  · -- only the zero class, whose degrees do not depend on the path
    obtain rfl : a = 0 := (Φ n n₀).injective (Subsingleton.elim _ _)
    have key : ∀ (D : AnalyticDiagram X.orientation) (J J' : D.StructurePath),
        HasPlusDegree deg D s J q 0 ↔ HasPlusDegree deg D s J' q 0 := fun D J J' =>
      exists₃_congr fun _ _ _ => exists_congr fun _ =>
        and_congr_left' (iff_of_true (zero_mem _) (zero_mem _))
    rw [map_zero]
    exact (key n.diagram n.path J).trans ((hΘ q 0).trans (by rw [map_zero]; exact key ..))
  obtain ⟨M, b, hM⟩ := hdeg.lifts n.diagram s hn ht
  obtain ⟨M', b', hM'⟩ := hdeg.lifts k.diagram s hk ht
  have h0 := gradingIndeterminacy_eq_zero ht n.diagram (subset_refl (n.diagram.spinGenerators s))
  have h0' := gradingIndeterminacy_eq_zero ht k.diagram (subset_refl (k.diagram.spinGenerators s))
  have H := GradedTower.isGradedBy_levelCount J hM.1 h0
  have H' := GradedTower.isGradedBy_levelCount J' hM'.1 h0'
  obtain ⟨x, hx⟩ := nonempty_of_nontrivial H hz
  obtain ⟨y, hy⟩ := nonempty_of_nontrivial H' Θ.symm.surjective.nontrivial
  -- this isomorphism and the canonical one shift the integral degrees alike
  obtain ⟨j, -, hj⟩ := (FloerAnalysis.hasPlusDegree_iff h0' hy hM' _ _).1
    ((hΘ _ 0).1 ((hasPlusDegree_add_iff ht (n := n₀) hM hx 0 0).2 (zero_mem _)))
  have hb : ∀ i : ℤ, (i : ℚ) + b = (i + j : ℤ) + b' := fun i => by
    push_cast at hj ⊢
    linarith
  obtain ⟨r, hr⟩ := hΦ.exists_mem_piece_iff (n := n₀) (k := k₀) ht hM.1 hM'.1
  obtain rfl : r = j := eq_of_plusEquiv H hz (Φ n₀ k₀) Θ hr fun i c =>
    (hasPlusDegree_add_iff ht (n := n₀) hM hx i c).symm.trans ((hΘ _ _).trans
      (hb i ▸ hasPlusDegree_add_iff ht (n := k₀) hM' hy _ _))
  have key : ∀ i, a ∈ piece n M i ↔ Φ n k a ∈ piece k M' (i + r) := fun i => by
    rw [← hΦ.isTransitiveSystem.2 n n₀ k, ← hΦ.isTransitiveSystem.2 n₀ k₀ k]
    exact (hΦ.mem_piece_path_iff ht hM.1 hJ).trans
      ((hr i _).trans (hΦ.mem_piece_path_iff (n := k₀) ht hM'.1 k.mem_generic))
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := (FloerAnalysis.hasPlusDegree_iff h0 hx hM _ _).1 h
    exact hb i ▸ (hasPlusDegree_add_iff ht hM' hy _ _).2 ((key i).1 hi)
  · intro h
    obtain ⟨i, hi, rfl⟩ := (FloerAnalysis.hasPlusDegree_iff h0' hy hM' _ _).1 h
    have e := hb (i - r)
    rw [sub_add_cancel] at e
    exact e ▸ (hasPlusDegree_add_iff ht hM hx _ _).2 ((key _).2 (by rwa [sub_add_cancel]))

end IsJoinedSystem

/-- **The maps of moves keep the degrees** of an absolute grading on `HF⁺`. -/
theorem hasPlusDegree_iff_of_isMoveMaps {X : BasedThreeManifold} {s : X.SpinClass}
    (ht : HasTorsionChernClass X.orientation s) {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg)
    {n k : FloerVertex X .plus s} {M : Set (n.floerGroup →ₗ[(ZMod 2)[X]] k.floerGroup)}
    (h : IsMoveMaps n k M) {m : n.floerGroup →ₗ[(ZMod 2)[X]] k.floerGroup} (hm : m ∈ M)
    (hn : 0 < n.diagram.genus) (hk : 0 < k.diagram.genus) (q : ℚ) (a : n.floerGroup) :
    HasPlusDegree deg n.diagram s n.path q a ↔ HasPlusDegree deg k.diagram s k.path q (m a) := by
  have : Nonempty (FloerVertex X .plus s) := ⟨n⟩
  have S := hasNaturalityMaps (f := .plus) s
  obtain ⟨Φ, hΦ⟩ := exists_isJoinedSystem S.exists_map S.areHomotopic
  rw [hΦ.eq_singleton_of_isMoveMaps h, mem_singleton_iff] at hm
  rw [hm]
  exact hΦ.hasPlusDegree_iff ht hdeg hn hk q a

end FurtherProofs.FloerNaturality

end
