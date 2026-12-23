/-
The hyperbolic structures on Dehn fillings that deformations induce, in the two forms.
-/
import Canon.Bridge.Proofs.Manifold.DehnFilling
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Links2.Proofs.DehnSurgery.GeneralizedCoefficient
import Canon.Lemmas.Links2.Proofs.HyperbolicStructures.Completion
import Canon.Lemmas.Links2.Proofs.HyperbolicStructures.ComplexLength
import Canon.Lemmas.Links2.Proofs.HyperbolicStructures.Deformation
import Canon.Lemmas.Links2.Proofs.HyperbolicStructures.SurgeryEnd
import Canon.Lemmas.Manifold3.DehnFillingManifold
import Canon.Lemmas.Manifold3.PantsFilling
import Canon.Manifold3.CoefficientFilling
import Canon.Published2.HyperbolicDeformation.InducedStructure

/-!
# Hyperbolic structures on Dehn fillings that deformations induce

In the proofs and officially a deformation of the complete structure of a manifold with cusps
induces a hyperbolic structure on the space with given surgery coefficients if the deformed
structure has these coefficients at the cusps. The proofs ask for two things more: the complex
lengths of the meridians and longitudes are continued from zero along the deformation, and if the
coefficients are coprime integers or `∞`, the completion is the filled manifold, by a map that is
homotopic to the inclusion. With these two conditions the notions are equivalent.

## Main results

* `Published2.Links.HyperbolicStructures.inducesDeformedStructure_iff`: how the notions differ.
* `Published2.Links.HyperbolicStructures.exists_isFilling_isCompletedBy`: with the conditions of the
  proofs the completion is officially the filled manifold.
-/

open Canon Set Topology
open Hyperbolic (CompleteStructure DevelopingPair HasAxisLengths UpperHalfSpace isometryGroupEquiv
  otherGroup otherGroupEquiv)
open scoped Manifold MatrixGroups

noncomputable section

namespace Published2.Links.HyperbolicStructures

universe u

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {M : Type u}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {k : ℕ}
  (T : Manifold3.BoundaryTori M k)

/-- The interior of a filled manifold of the proofs is an official Dehn filling with the same
coefficients. -/
theorem isFilling_of_isDehnFillingBy (hM : TopManifold.IsTopologicalManifold 3 M)
    (d : Fin k → PrimitiveSurgeryCoefficient) {N : Type u} [TopologicalSpace N] {j : M → N}
    {f : {i // (d i).isSome} → SolidTorus → N}
    (h : IsDehnFillingBy (fun (i : {i // (d i).isSome}) z => T.torus i z.swap)
      (fun i => Slope.ofCoprime _ _ ((d i).get i.2).2) j f) :
    T.IsFilling (fun i => DehnSurgery.primitiveCoefficientEquiv (d i)) (manifoldInterior 3 N) := by
  obtain ⟨g, hg⟩ := h.exists_isDehnFillingGluing
  have hd : ∀ i, (DehnSurgery.primitiveCoefficientEquiv (d i) : OnePoint (ℤ × ℤ)) ≠ OnePoint.infty ↔
      (d i).isSome := fun i => by
    cases d i <;> simp
  have hT : ∀ i, range (T.torus i) ⊆ TopManifold.boundary 3 M := fun i => by
    rw [TopManifold.boundary_eq_modelBoundary, ← T.iUnion_range]
    exact subset_iUnion (fun i => range (T.torus i)) i
  have hr : ∀ i, range (fun z : Torus => T.torus i z.swap) = range (T.torus i) := fun i =>
    Prod.swap_surjective.range_comp (T.torus i)
  simp only [hr] at hg
  have hg' := hg.comp_equiv (Equiv.subtypeEquivRight hd)
  refine ⟨fun i => ((d i).get ((hd i).1 i.2)).1, fun i => ⟨?_, ((d i).get _).2⟩, N, _,
    hg'.isDehnFilling_of_subset_boundary hM fun i => hT i, ?_⟩
  · obtain ⟨i, hi⟩ := i
    cases h : d i with
    | none => simp [h] at hi
    | some p => simp [h]
  · rw [(hg'.isTopologicalManifold hM fun i => hT i).compl_boundary_eq_other]
    exact ⟨Homeomorph.refl _⟩

/-- The meridian and the longitude of a boundary torus in the sense of the proofs are the official
ones, when the two identifications of the interior of `M`, with `X` and with an orbit space,
agree. -/
theorem isPeripheralPair_other_iff (ι : X ≃ₜ (𝓡∂ 3).interior M)
    {φ : manifoldInterior 3 M ≃ₜ MulAction.orbitRel.Quotient (otherGroup S.Γ) UpperHalfSpace3}
    (hι : ∀ x, (ι x : M) = φ.symm (S.otherHomeomorph x)) {i : Fin k} {m l : S.Γ} :
    IsPeripheralPair (fun i z => T.torus i z.swap) φ i (otherGroupEquiv S.Γ m)
        (otherGroupEquiv S.Γ l) ↔
      HyperbolicDeformation.IsPeripheralPair S.universalCovering (fun x => (ι x : M)) (T.torus i) m
        l := by
  have hs : ∀ (γ : S.Γ) q, UpperHalfSpace.toOther (γ • q) =
      otherGroupEquiv S.Γ γ • UpperHalfSpace.toOther q := fun γ q =>
    (Hyperbolic.otherGroupEquiv_smul γ q).symm
  have hproj : ∀ q, (φ.symm (Quotient.mk _ (UpperHalfSpace.toOther q)) : M) =
      ι (S.universalCovering.proj q) := fun q => by
    rw [hι]
    exact congrArg (fun x => (φ.symm x : M)) (S.otherHomeomorph_proj q).symm
  constructor
  · rintro ⟨K, w, hK, hw, hKw⟩
    refine ⟨⟨fun z => UpperHalfSpace.toOther.symm (w z.swap), by fun_prop⟩,
      ⟨fun z => K (z.1.swap, z.2), by fun_prop⟩, fun x y => ⟨?_, ?_⟩, fun z => hK z.swap,
      fun x y => ?_⟩
    · refine UpperHalfSpace.toOther.injective ((?_ : _ = _).trans (hs m _).symm)
      simpa using (hw y x).2
    · refine UpperHalfSpace.toOther.injective ((?_ : _ = _).trans (hs l _).symm)
      simpa using (hw y x).1
    · refine (hKw y x).trans (Eq.trans ?_ (hproj _))
      simp
  · rintro ⟨F, K, hF, hK, hKF⟩
    refine ⟨⟨fun z => K (z.1.swap, z.2), by fun_prop⟩,
      ⟨fun z => UpperHalfSpace.toOther (F z.swap), by fun_prop⟩, fun z => hK z.swap,
      fun s t => ⟨?_, ?_⟩, fun s t => (hKF t s).trans (hproj _).symm⟩
    · exact (congrArg _ (hF t s).2).trans (hs l _)
    · exact (congrArg _ (hF t s).1).trans (hs m _)

/-- A torus that closes a cusp in the sense of the proofs is officially at this cusp. -/
theorem ClosesCusp.exists_isCuspNeighbourhood (ι : X ≃ₜ (𝓡∂ 3).interior M)
    {φ : manifoldInterior 3 M ≃ₜ MulAction.orbitRel.Quotient (otherGroup S.Γ) UpperHalfSpace3}
    (hι : ∀ x, (ι x : M) = φ.symm (S.otherHomeomorph x)) {i : Fin k} {m l : S.Γ} {g : SL(2, ℂ)}
    {a b : ℂ} (hg : IsCuspFrame m l g a b) (h : ClosesCusp S (fun i z => T.torus i z.swap) φ i g) :
    ∃ C, S.IsCuspNeighbourhood C ∧
      range (T.torus i) ∪ (fun x => (ι x : M)) '' C ∈ 𝓝ˢ (range (T.torus i)) := by
  have hr : range (fun z : Torus => T.torus i z.swap) = range (T.torus i) :=
    Prod.swap_surjective.range_comp (T.torus i)
  refine ⟨_, ⟨_, S.isCuspHoroball_mul_dilationMatrix_of_cusps hg.1 hg.2 hg.3 hg.4,
    rfl⟩, hr ▸ Filter.mem_of_superset ((h (UpperHalfSpace.toOther '' Hyperbolic.closedHoroball
      (g * Hyperbolic.dilationMatrix 2 two_pos))).2 ⟨2, fun p hp => ⟨1, _, ?_, rfl⟩⟩)
        (union_subset_union_right _ ?_)⟩
  · rw [Hyperbolic.closedHoroball_mul_dilationMatrix]
    exact ⟨p, hp.le, rfl⟩
  · rintro _ ⟨y, ⟨_, ⟨q, hq, rfl⟩, hy⟩, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, (hι _).trans (congrArg Subtype.val
      (φ.symm_apply_eq.2 ((S.otherHomeomorph_proj q).trans hy)))⟩

/-- The complex lengths of `m` and `l` can be continued from `0` along the family `P` of structures,
and are `u` and `v` at its end: at every time the holonomies of `m` and `l` have these lengths along
a common axis, or they are translations about a common point at infinity and the lengths are `0`. -/
def HasContinuedLengths (P : unitInterval → DevelopingPair S.homeomorph) (m l : S.Γ) (u v : ℂ) :
    Prop :=
  ∃ L : C(unitInterval, ℂ × ℂ), L 0 = 0 ∧ L 1 = (u, v) ∧ ∀ t,
    HasAxisLengths ((P t).hol m) ((P t).hol l) (L t).1 (L t).2 ∨ L t = 0 ∧
      ∃ (g : SL(2, ℂ)) (a b : ℂ), ∀ p, (P t).hol m (g • p) = g • UpperHalfSpace.shift a p ∧
        (P t).hol l (g • p) = g • UpperHalfSpace.shift b p

/-- Complex lengths in the sense of the proofs are lengths along a common axis, or the lengths `0`
of two translations about a common point. -/
theorem hasComplexLengths_ofOther_iff (D : HyperbolicDevelopingPair (otherGroup S.Γ)) (m l : S.Γ)
    (u v : ℂ) :
    HasComplexLengths (D.holonomy (otherGroupEquiv S.Γ m)) (D.holonomy (otherGroupEquiv S.Γ l)) u
        v ↔
      HasAxisLengths ((DevelopingPair.ofOther S D).hol m) ((DevelopingPair.ofOther S D).hol l) u v ∨
        (u, v) = 0 ∧ ∃ (g : SL(2, ℂ)) (a b : ℂ), ∀ p,
          (DevelopingPair.ofOther S D).hol m (g • p) = g • UpperHalfSpace.shift a p ∧
            (DevelopingPair.ofOther S D).hol l (g • p) = g • UpperHalfSpace.shift b p := by
  have hhol : ∀ γ : S.Γ, isometryGroupEquiv ((DevelopingPair.ofOther S D).hol γ) =
      D.holonomy (otherGroupEquiv S.Γ γ) := fun γ => isometryGroupEquiv.apply_symm_apply _
  rw [← hhol, ← hhol, HasComplexLengths]
  simp only [hasComplexLengthAlong_iff_forall, ← forall_and, forall_translationMatrix_iff,
    Prod.mk_eq_zero, HasAxisLengths, and_assoc]

section Truncation

variable (ι : X ≃ₜ (𝓡∂ 3).interior M)
  (φ : manifoldInterior 3 M ≃ₜ MulAction.orbitRel.Quotient (otherGroup S.Γ) UpperHalfSpace3)
  (hι : ∀ x, (ι x : M) = φ.symm (S.otherHomeomorph x)) {g : Fin k → SL(2, ℂ)} {h : Fin k → ℝ}
  {a b : Fin k → ℂ} {j : M → MulAction.orbitRel.Quotient (otherGroup S.Γ) UpperHalfSpace3}
  (H : IsHoroballTruncationBy (otherGroup S.Γ) g h a b j fun i z => T.torus i z.swap)
  (hφ : (φ : C(manifoldInterior 3 M,
    MulAction.orbitRel.Quotient (otherGroup S.Γ) UpperHalfSpace3)).Homotopic
      ⟨fun x => j x, H.isEmbedding.continuous.comp continuous_subtype_val⟩)
  {F : unitInterval → HyperbolicDevelopingPair (otherGroup S.Γ)} {d : Fin k → OnePoint (ℝ × ℝ)}

include hι H hφ

/-- **Induced structures.** Let `M` be a horoball truncation of a manifold `X` with the complete
structure `S`, and let `T` be its boundary tori. A deformation `F` of the complete structure induces
a hyperbolic structure on the space with the surgery coefficients `d` in the sense of the proofs
exactly if it does so officially, for some meridians `m i` and longitudes `l i` of the tori, and
moreover

* the complex lengths of `m i` and `l i` that solve the equation of the coefficient `d i` are
  continued from `0` along the deformation, and the end with `d i = ∞`, near which the deformed
  structure is complete, is a cusp;
* if the coefficients are coprime integers or `∞`, the completion of the deformed structure is the
  filled manifold, by a map that is homotopic to the inclusion of `M`. -/
theorem inducesDeformedStructure_iff :
    InducesDeformedStructure (fun i z => T.torus i z.swap) φ F d ↔
      (∃ m l : Fin k → S.Γ, HyperbolicDeformation.InducesStructure S T ι m l
          (fun t => DevelopingPair.ofOther S (F t)) d ∧
        ∀ i, ∃ u v : ℂ,
          HasContinuedLengths (fun t => DevelopingPair.ofOther S (F t)) (m i) (l i) u v ∧
            (d i = OnePoint.infty ∧ u = 0 ∧ v = 0 ∧
                (DevelopingPair.ofOther S (F 1)).IsCuspEnd (m i) (l i) ∨ ∃ x : ℝ × ℝ, d i = x ∧
              HyperbolicDeformation.IsSurgeryEnd (DevelopingPair.ofOther S (F 1)) (m i) (l i) u v ∧
                x.1 * u + x.2 * v = 2 * Real.pi * Complex.I)) ∧
      ∀ d' : Fin k → PrimitiveSurgeryCoefficient, (∀ i, d i = (d' i).toReal) →
      ∃ (N : Type u) (_ : TopologicalSpace N) (j : C(M, N))
        (f : {i : Fin k // (d' i).isSome} → SolidTorus → N) (κ : C(manifoldInterior 3 M, N)),
        IsDehnFillingBy (fun i : {i : Fin k // (d' i).isSome} => fun z => T.torus i z.swap)
          (fun i => Slope.ofCoprime _ _ ((d' i.1).get i.2).2) j f ∧
        IsCompletedBy φ (F 1) κ ∧
        (j.restrict (manifoldInterior 3 M)).HomotopicWith κ fun g => Set.range g ⊆ Set.range κ := by
  have hdef : IsDeformationOfComplete F ↔ HyperbolicDeformation.IsDeformation S.developingPair
      fun t => DevelopingPair.ofOther S (F t) := by
    rw [← isDeformationOfComplete_iff S]
    exact iff_of_eq (congrArg _ (funext fun t => ((developingPairEquiv S).right_inv (F t)).symm))
  have hcoeff : ∀ {i : Fin k} {m l : S.Γ}, IsPeripheralPair (fun i z => T.torus i z.swap) φ i
      (otherGroupEquiv S.Γ m) (otherGroupEquiv S.Γ l) → ∀ u v,
      (HasSurgeryCoefficient (fun i z => T.torus i z.swap) φ (F 1) i (otherGroupEquiv S.Γ m)
        (otherGroupEquiv S.Γ l) u v (d i) ↔
      (DevelopingPair.ofOther S (F 1)).HasDehnSurgeryCoefficient m l (d i) ∧
        (d i = OnePoint.infty ∧ u = 0 ∧ v = 0 ∧
            (DevelopingPair.ofOther S (F 1)).IsCuspEnd m l ∨ ∃ x : ℝ × ℝ, d i = x ∧
          HyperbolicDeformation.IsSurgeryEnd (DevelopingPair.ofOther S (F 1)) m l u v ∧
            x.1 * u + x.2 * v = 2 * Real.pi * Complex.I)) := fun {i m l} hp u v => by
    have hex := exists_hasSurgeryCoefficient_iff H φ hφ hp (F 1) (d i)
    have hend := fun u v => hasSurgeryEnd_iff H φ hφ hp (F 1) (u := u) (v := v)
    have hcusp := hasCuspEnd_iff H φ hφ hp (F 1)
    generalize d i = x at *
    cases x with
    | infty =>
      constructor
      · exact fun h => ⟨(hex.1 ⟨u, v, h⟩).1, .inl ⟨rfl, h.1, h.2.1, hcusp.1 h.2.2⟩⟩
      · rintro ⟨-, ⟨-, hu, hv, hc⟩ | ⟨y, hy, -⟩⟩
        · exact ⟨hu, hv, hcusp.2 hc⟩
        · exact absurd hy (OnePoint.infty_ne_coe _)
    | coe x =>
      constructor
      · exact fun h => ⟨(hex.1 ⟨u, v, h⟩).1, .inr ⟨x, rfl, (hend _ _).1 h.1, h.2⟩⟩
      · rintro ⟨-, ⟨h0, -⟩ | ⟨y, hy, h, h'⟩⟩
        · exact absurd h0 (OnePoint.coe_ne_infty _)
        · obtain rfl := OnePoint.coe_eq_coe.1 hy
          exact ⟨(hend _ _).2 h, h'⟩
  have hlen : ∀ (m l : S.Γ) u v,
      (HasContinuedLengths (fun t => DevelopingPair.ofOther S (F t)) m l u v ↔
        ∃ L : C(unitInterval, ℂ × ℂ), L 0 = 0 ∧ L 1 = (u, v) ∧ ∀ t,
          HasComplexLengths ((F t).holonomy (otherGroupEquiv S.Γ m))
            ((F t).holonomy (otherGroupEquiv S.Γ l)) (L t).1 (L t).2) := fun m l u v => by
    simp only [hasComplexLengths_ofOther_iff]
    rfl
  rw [InducesDeformedStructure, hdef, ← and_assoc]
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨h1, h2⟩
    choose m l L hp hL0 hL hc using h2
    have he : ∀ γ, otherGroupEquiv S.Γ ((otherGroupEquiv S.Γ).symm γ) = γ :=
      (otherGroupEquiv S.Γ).apply_symm_apply
    have hp' : ∀ i, IsPeripheralPair (fun i z => T.torus i z.swap) φ i
        (otherGroupEquiv S.Γ ((otherGroupEquiv S.Γ).symm (m i)))
        (otherGroupEquiv S.Γ ((otherGroupEquiv S.Γ).symm (l i))) := fun i => by
      rw [he, he]
      exact hp i
    have hc' := fun i => (hcoeff (hp' i) (L i 1).1 (L i 1).2).1 (by
      rw [he, he]
      exact hc i)
    refine ⟨fun i => (otherGroupEquiv S.Γ).symm (m i), fun i => (otherGroupEquiv S.Γ).symm (l i),
      ⟨fun i => ?_, fun i => (isPeripheralPair_other_iff T ι hι).1 (hp' i), h1, fun i => (hc' i).1⟩,
        fun i => ⟨_, _, (hlen _ _ _ _).2 ⟨L i, hL0 i, rfl, fun t => ?_⟩, (hc' i).2⟩⟩
    · obtain ⟨g, a, b, hg, hc⟩ := exists_isCuspFrame_of_isPeripheralPair H φ hφ (hp' i)
      exact hc.exists_isCuspNeighbourhood T ι hι hg
    · rw [he, he]
      exact hL i t
  · rintro ⟨m, l, ⟨-, hp, h1, hc⟩, h2⟩
    refine ⟨h1, fun i => ?_⟩
    obtain ⟨u, v, hL, huv⟩ := h2 i
    obtain ⟨L, hL0, hL1, hL⟩ := (hlen _ _ _ _).1 hL
    have hp' := (isPeripheralPair_other_iff T ι hι).2 (hp i)
    exact ⟨_, _, L, hp', hL0, hL, (hcoeff hp' _ _).2 ⟨hc i, by rwa [hL1]⟩⟩

end Truncation

/-- **The completion is the filled manifold.** If moreover the coefficients are coprime integers or
`∞`, then the completion of the deformed structure is officially a hyperbolic manifold, the Dehn
filling of `M` with these coefficients. -/
theorem exists_isFilling_isCompletedBy [T2Space M] [CompactSpace M]
    (φ : manifoldInterior 3 M ≃ₜ MulAction.orbitRel.Quotient (otherGroup S.Γ) UpperHalfSpace3)
    {F : unitInterval → HyperbolicDevelopingPair (otherGroup S.Γ)} {d : Fin k → OnePoint (ℝ × ℝ)}
    (hd : InducesDeformedStructure (fun i z => T.torus i z.swap) φ F d)
    {c : Fin k → DehnFilling.primitiveCoefficients}
    (hc : ∀ i, DehnFilling.toGeneralized (c i) = d i) :
    ∃ (N : Type u) (_ : TopologicalSpace N), T.IsFilling (fun i => c i) N ∧
      HyperbolicDeformation.IsCompletedBy (DevelopingPair.ofOther S (F 1)) N := by
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.isTopologicalManifold_of_compactSpace fun x => ⟨chartAt _ x, mem_chart_source _ x⟩
  obtain ⟨N, _, j, f, κ, hf, hκ, -⟩ := hd.2.2
    (fun i => DehnSurgery.primitiveCoefficientEquiv.symm (c i)) fun i => by
      rw [DehnSurgery.toReal_eq_toGeneralized, Equiv.apply_symm_apply, hc]
  have h1 := isFilling_of_isDehnFillingBy T hM _ hf
  simp only [Equiv.apply_symm_apply] at h1
  exact ⟨manifoldInterior 3 N, _, h1, (exists_isCompletedBy_iff φ (F 1)).1 ⟨κ, hκ⟩⟩

end Published2.Links.HyperbolicStructures

end
