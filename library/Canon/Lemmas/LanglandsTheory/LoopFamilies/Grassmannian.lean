import Canon.Lemmas.AlgebraicGeometry.OpenDenseDimension
import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Topology
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Model
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.SchubertClauses
import Canon.Lemmas.LanglandsTheory.LoopFamilies.Dimension
import Mathlib.Topology.NoetherianSpace

/-!
# Families of loops in an orbit

A loop over a reduced algebra of finite type whose classes at the rational points lie in a locally
closed set of a Schubert variety, each class attained finitely often, makes the algebra of at most
the dimension of the set: `⟨2ρ, l⟩` for an orbit.

## Main results

* `LanglandsTheory.LoopFamilies.ringKrullDim_le_twoRho`: families in one orbit.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology TopologicalSpace HopfAlgebra

attribute [local instance] zariskiTopologyPoints

namespace LanglandsTheory.LoopFamilies

/-- In a noetherian scheme locally of finite type over a field a locally closed set has the
dimension of its closure: it meets every component of the closure in a non-empty open piece. -/
theorem topologicalKrullDim_closure_le_of_isLocallyClosed {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] [NoetherianSpace Y] {W : Set Y}
    (hW : IsLocallyClosed W) : topologicalKrullDim ↥(closure W) ≤ topologicalKrullDim ↥W := by
  refine topologicalKrullDim_le_of_forall_irreducibleComponents fun C hC => ?_
  obtain ⟨o, ho, hone, hoC⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent C hC
  obtain ⟨x, hx⟩ := hone
  obtain ⟨o', ho', rfl⟩ := isOpen_induced_iff.1 ho
  obtain ⟨y, hyo, hyW⟩ := mem_closure_iff.1 x.2 o' ho' hx
  let C' : Set Y := Subtype.val '' C
  have hsub : C' ⊆ closure W := Subtype.coe_image_subset _ _
  calc topologicalKrullDim ↥C = topologicalKrullDim ↥C' :=
        (IsEmbedding.subtypeVal.homeomorphImage C).isHomeomorph.topologicalKrullDim_eq
    _ ≤ topologicalKrullDim ↥(C' ∩ coborder W) :=
        AlgebraicGeometry.topologicalKrullDim_le_inter_of_isOpen f
          (isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _
            (isClosed_of_mem_irreducibleComponents C hC))
          (hC.1.image _ continuous_subtype_val.continuousOn) hW.isOpen_coborder
          ⟨y, ⟨⟨y, subset_closure hyW⟩, hoC hyo, rfl⟩, subset_coborder hyW⟩
    _ ≤ topologicalKrullDim ↥W := topologicalKrullDim_mono fun z hz =>
        coborder_inter_closure.subset ⟨hz.2, hsub hz.1⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ) (hG : IsReductive k H)
include hG

/-- An orbit of a dominant cocharacter has dimension `⟨2ρ, l⟩`. -/
theorem exists_pointsDimension_arcOrbit {l : Λ →+ ℤ} (hl : P.IsDominant l) :
    ∃ d : ℕ, (d : ℤ) = l P.twoRho ∧ topologicalKrullDim ↥(P.arcOrbit l) = d := by
  have := hG.1
  have : NeZero (2 : k) := ⟨two_ne_zero⟩
  obtain ⟨ι, _, D, b, F, n, _, V, μ, htor, -, hsurj, _, hev, -, -, -, -, hpos, hgen, hμ⟩ :=
    P.exists_latticeModel hG
  obtain ⟨d, hd, hdim⟩ := V.exists_pointsDimension_image_arcCell b hsurj
    ((BorelTorus.isDominant_iff hev hpos).1 hl) hgen hμ
  refine ⟨d, ?_, ?_⟩
  · rw [hd, RootPairing.Base.posRootPairing, hev, BorelTorus.twoRho_eq hpos]
  · rw [BorelTorus.arcOrbit_eq_image_arcCell hev htor]
    exact hdim

/-- An orbit of a dominant cocharacter is open in its closure. -/
theorem isLocallyClosed_arcOrbit {l : Λ →+ ℤ} (hl : P.IsDominant l) :
    IsLocallyClosed (P.arcOrbit l) := by
  have := hG.1
  have := hG.2
  have : NeZero (2 : k) := ⟨two_ne_zero⟩
  obtain ⟨ι, _, D, b, F, n, _, V, μ, htor, -, hsurj, _, hev, -, -, -, -, hpos, hgen, hμ⟩ :=
    P.exists_latticeModel hG
  rw [isLocallyClosed_iff_isOpen_coborder, coborder, isOpen_compl_iff,
    BorelTorus.arcOrbit_eq_image_arcCell hev htor]
  exact V.isClosed_closure_diff_image_arcCell b hsurj
    ((BorelTorus.isDominant_iff hev hpos).1 hl) hgen hμ

/-- A set in a Schubert variety has its closure represented by a projective scheme. -/
theorem exists_scheme_of_subset {m : Λ →+ ℤ} (hm : P.IsDominant m)
    {S : Set ((loopQuotient k H).obj (CommAlgCat.of k k))} (hS : S ⊆ closure (P.arcOrbit m)) :
    ∃ Y : Over (Spec (CommRingCat.of k)), LocallyOfFiniteType Y.hom ∧ NoetherianSpace Y.left ∧
      Nonempty (schemePointsUlift.{u, u + 1} Y ≅
        (pointsClosure (loopQuotient k H) S).toFunctor) := by
  have := hG.1
  have : NeZero (2 : k) := ⟨two_ne_zero⟩
  obtain ⟨ι, _, D, b, F, n, _, V, μ, htor, -, hsurj, _, hev, -, -, -, -, hpos, hgen, hμ⟩ :=
    P.exists_latticeModel hG
  obtain ⟨Y₁, e₁, -, -, hY₁, -⟩ :=
    BorelTorus.exists_schubertVariety_arcOrbit hev htor hsurj hpos V hgen hμ hm
  have hY₁p : IsProper Y₁.hom := hY₁.isProper
  obtain ⟨Y, eY, -, -, -, hY, hp, -⟩ := exists_scheme_pointsClosure e₁
    (isClosedSubfunctor_pointsClosure _) (hS.trans (pointsClosure_obj_eq_closure _).ge) hY₁
  have : IsProper Y.hom := hp.isProper
  have := QuasiCompact.compactSpace_of_compactSpace Y.hom
  have := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : AlgebraicGeometry.IsNoetherian Y.left := {}
  exact ⟨Y, inferInstance, inferInstance, ⟨eY⟩⟩

variable {B : CommAlgCat.{u} k} [Algebra.FiniteType k B] [IsReduced B]

/-- **A family in a locally closed set of a Schubert variety**, each value taken finitely often,
has at most the dimension of the set. -/
theorem ringKrullDim_le_of_isLocallyClosed {m : Λ →+ ℤ} (hm : P.IsDominant m)
    {S : Set ((loopQuotient k H).obj (CommAlgCat.of k k))} (hS : S ⊆ closure (P.arcOrbit m))
    (hSl : IsLocallyClosed S) (g : LoopGroup k H B)
    (hg : ∀ z : B ⟶ CommAlgCat.of k k,
      loopQuotientPoint k H (CommAlgCat.of k k) ((loopGroupPresheaf k H).map z g) ∈ S)
    (hfin : ∀ s ∈ S, {z : B ⟶ CommAlgCat.of k k |
      loopQuotientPoint k H (CommAlgCat.of k k) ((loopGroupPresheaf k H).map z g) = s}.Finite) :
    ringKrullDim B ≤ topologicalKrullDim ↥S := by
  obtain ⟨Y, _, _, ⟨e⟩⟩ := exists_scheme_of_subset P hG hm hS
  simp only [← loopQuotientPoint_map] at hg hfin
  refine (ringKrullDim_le e (loopQuotientPoint k H B g) hg hfin).trans ?_
  have hB := isClosedSubfunctor_pointsClosure (F := loopQuotient k H) S
  have hemb := isClosedEmbedding_closedPointEmbedding e hB
  have hrange : Set.range (closedPointEmbedding e) = closure S :=
    (range_closedPointEmbedding e).trans (pointsClosure_obj_eq_closure S)
  have := LocallyOfFiniteType.jacobsonSpace Y.hom
  obtain ⟨U, E, hU, hE, hUE⟩ := hSl.preimage hemb.continuous
  obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨E', hE', rfl⟩ := isClosed_induced_iff.1 hE
  have hZ : IsLocallyClosed (U' ∩ E') := ⟨U', E', hU', hE', rfl⟩
  have himage : closedPointEmbedding e '' (Subtype.val ⁻¹' (U' ∩ E')) = S := by
    rw [show (Subtype.val ⁻¹' (U' ∩ E') : Set (closedPoints Y.left)) =
      closedPointEmbedding e ⁻¹' S from hUE.symm]
    exact Set.image_preimage_eq_of_subset (hrange.symm ▸ subset_closure)
  have hclos : closure S ⊆ closedPointEmbedding e '' (Subtype.val ⁻¹' closure (U' ∩ E')) :=
    closure_minimal (himage.symm.subset.trans (Set.image_mono (Set.preimage_mono subset_closure)))
      (hemb.isClosedMap _ (isClosed_closure.preimage continuous_subtype_val))
  calc topologicalKrullDim ↥(closure S)
      ≤ topologicalKrullDim ↥(closedPointEmbedding e '' (Subtype.val ⁻¹' closure (U' ∩ E'))) :=
        topologicalKrullDim_mono hclos
    _ = topologicalKrullDim ↥(closure (U' ∩ E')) :=
        pointsDimension_image_closedPointEmbedding e hB isClosed_closure.isLocallyClosed
    _ ≤ topologicalKrullDim ↥(U' ∩ E') :=
        topologicalKrullDim_closure_le_of_isLocallyClosed Y.hom hZ
    _ = topologicalKrullDim ↥S :=
        (pointsDimension_image_closedPointEmbedding e hB hZ).symm.trans (by rw [himage]; rfl)

/-- **A family of loops in one orbit has dimension at most `⟨2ρ, l⟩`.** -/
theorem ringKrullDim_le_twoRho {l : Λ →+ ℤ} (hl : P.IsDominant l) (g : LoopGroup k H B)
    (hg : ∀ z : B ⟶ CommAlgCat.of k k,
      loopQuotientPoint k H (CommAlgCat.of k k) ((loopGroupPresheaf k H).map z g) ∈ P.arcOrbit l)
    (hfin : ∀ s ∈ P.arcOrbit l, {z : B ⟶ CommAlgCat.of k k |
      loopQuotientPoint k H (CommAlgCat.of k k) ((loopGroupPresheaf k H).map z g) = s}.Finite) :
    ∃ d : ℕ, (d : ℤ) = l P.twoRho ∧ ringKrullDim B ≤ d := by
  obtain ⟨d, hd, hdim⟩ := exists_pointsDimension_arcOrbit P hG hl
  exact ⟨d, hd, (ringKrullDim_le_of_isLocallyClosed P hG hl subset_closure
    (isLocallyClosed_arcOrbit P hG hl) g hg hfin).trans_eq hdim⟩

end LanglandsTheory.LoopFamilies

end
