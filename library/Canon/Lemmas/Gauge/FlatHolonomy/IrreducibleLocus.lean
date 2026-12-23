/-
The irreducible flat connections on a surface less a point.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Adjoint
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Topology
import Canon.Lemmas.Gauge.FlatHolonomy.PuncturedSurface

/-!
# The irreducible locus of the moduli space of flat connections

A flat `SU(n)`-connection is irreducible when its holonomy leaves no subspace of `ℂⁿ` invariant but
zero and the whole space.  On a closed oriented surface less a point the irreducible flat
connections with holonomy `exp(2πid/n)` round the point are, up to gauge equivalence, the points of
`QuantumRep.SUn.irreducibleModuli`.

## Main results

* `FlatConnection.exists_homeomorph_irreducibleModuli`
-/

open FurtherTheory.Faithful Matrix QuantumRep.SUn Surface Surface.PunctureMarking
open TopologicalSpace Topology
open scoped Manifold ContDiff

noncomputable section

namespace FlatConnection

/-- A representation is irreducible when its values at generators form an irreducible family, and
conversely. -/
theorem isIrreducible_iff_of_closure_eq_top {Γ ι : Type*} [Group Γ] {n : ℕ}
    (φ : Γ →* specialUnitaryGroup (Fin n) ℂ) {a : ι → Γ}
    (ha : Subgroup.closure (Set.range a) = ⊤) :
    IsIrreducible φ ↔ IsIrreducible fun i => φ (a i) := by
  refine ⟨fun h => (isIrreducible_iff h.1 _).2 fun X hX => ?_,
    fun h => ⟨h.1, fun W hW => h.2 W fun i => hW (a i)⟩⟩
  refine (isIrreducible_iff h.1 _).1 h X fun γ => ?_
  have hγ : γ ∈ Subgroup.closure (Set.range a) := ha ▸ Subgroup.mem_top γ
  induction hγ using Subgroup.closure_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hX i
  | one => rw [map_one, map_one]; rfl
  | mul x y _ _ hx hy => rw [map_mul, map_mul]; exact (congrArg _ hy).trans hx
  | inv x _ hx =>
    conv_lhs => rw [← hx]
    rw [← Module.End.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
    rfl

/-- The homomorphism that a representation gives through a marking is irreducible exactly when the
representation is. -/
theorem isIrreducible_markedHolonomy_iff {S : Type*} [TopologicalSpace S] {p : S}
    {q : ({p}ᶜ : Set S)} {g n : ℕ} {z : Subgroup.center (specialUnitaryGroup (Fin n) ℂ)}
    {μ : PuncturedExtension p q ≃* SurfaceGroupExtension g} (ρ : centralHolonomyVariety g _ z) :
    IsIrreducible (markedHolonomy μ ρ) ↔ IsIrreducible ρ.1 := by
  have h : Function.Surjective fun γ => μ (QuotientGroup.mk γ : PuncturedExtension p q) :=
    μ.surjective.comp (QuotientGroup.mk'_surjective _)
  refine Iff.trans ?_ ((isIrreducible_iff_of_closure_eq_top (PresentedGroup.toGroup ρ.2.1)
    (PresentedGroup.closure_range_of _)).trans ?_)
  · exact and_congr_right' (forall_congr' fun W => imp_congr_left (h.forall
      (p := fun γ => ∀ v ∈ W, (PresentedGroup.toGroup ρ.2.1 γ).1 *ᵥ v ∈ W)).symm)
  · simp only [PresentedGroup.toGroup.of]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {g : ℕ} (Sg : Surface.ClosedOriented S g) {p : S} {q : ({p}ᶜ : Set S)}
  {μ : PuncturedExtension p q ≃* SurfaceGroupExtension g}
  (hμ : QuantumRep.SUn.MarkingPreservesOrientation Sg.orientation μ)
  {D : EuclideanSpace ℝ (Fin 2) → S} (hD : IsOpenEmbedding D) (h0 : D 0 = p)
  (ho : (Manifold.Orientation.euclidean 2).PreservesAt Sg.orientation D 0)
  {c : C(Circle, ({p}ᶜ : Set S))} (hc : ∀ t, (c t : S) = D (circlePlane t)) (δ : Path (c 1) q)

include hμ hD h0 ho hc

/-- **The irreducible flat `SU(n)`-connections** on a closed oriented surface less the point `p`
with holonomy `exp(2πid/n)` along a positive circle `c` round `p` form, up to gauge equivalence, a
space homeomorphic to `irreducibleModuli g n d`. -/
theorem exists_homeomorph_irreducibleModuli {n : ℕ} (d : ZMod n)
    [ChartedSpace H (specialUnitaryGroup (Fin n) ℂ)]
    [LieGroup I ∞ (specialUnitaryGroup (Fin n) ℂ)] :
    ∃ e : {A : GaugeModuli.{0} (𝓡 2) I (specialUnitaryGroup (Fin n) ℂ)
        (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens S) // ∃ φ, A.HasHolonomy q φ ∧
          φ (loopClass c δ) = specialUnitaryCentre n d ∧ IsIrreducible φ} ≃ₜ
            irreducibleModuli g n d,
      ∀ A ρ, e A = IrreducibleRep.toModuli ρ ↔ A.1.HasHolonomy q (markedHolonomy μ ρ.1) := by
  obtain ⟨e, he⟩ := exists_homeomorph_specialUnitaryModuli Sg hμ hD h0 ho hc δ (I := I) d
  have := Sg.isOfType.compactSpace
  have : PathConnectedSpace ({p}ᶜ : Set S) :=
    (Sg.isOfType.compl_of_closed (Set.finite_singleton p)).pathConnectedSpace
  have hφ := exists_markedHolonomy_eq (G := specialUnitaryGroup (Fin n) ℂ) (μ := μ)
    (z := specialUnitaryCentre n d) (punctureKernel_eq_normalClosure hD h0 c hc δ) <| by
      obtain ⟨D', c', δ', hD', h0', ho', hc', hμ'⟩ := hμ
      exact (congrArg μ
        (mk_loopClass_eq_of_preservesAt hD h0 ho hD' h0' ho' hc hc' δ δ')).trans hμ'
  have hA : ∀ A, e A ∈ irreducibleModuli g n d ↔ ∃ φ, A.1.HasHolonomy q φ ∧
      φ (loopClass c δ) = specialUnitaryCentre n d ∧ IsIrreducible φ := by
    refine fun A => ⟨fun hA => ?_, fun ⟨φ, hA, hz, hi⟩ => ?_⟩
    · obtain ⟨φ, h, hz⟩ := A.2
      obtain ⟨ρ, rfl⟩ := (hφ φ).2 hz
      exact ⟨_, h, hz, (isIrreducible_markedHolonomy_iff ρ).2
        (isIrreducible_of_mk_mem ((he A ρ).2 h ▸ hA))⟩
    · obtain ⟨ρ, rfl⟩ := (hφ φ).2 hz
      exact ⟨ρ, (isIrreducible_markedHolonomy_iff ρ).1 hi, ((he A ρ).2 hA).symm⟩
  refine ⟨{
    toFun A := ⟨e ⟨A.1, A.2.imp fun φ h => ⟨h.1, h.2.1⟩⟩, (hA _).2 A.2⟩
    invFun m := ⟨(e.symm m.1).1, (hA _).1 ((e.apply_symm_apply m.1).symm ▸ m.2)⟩
    left_inv A := Subtype.ext (congrArg (fun x => x.1) (e.symm_apply_apply ⟨A.1, _⟩))
    right_inv m := Subtype.ext (e.apply_symm_apply m.1)
    continuous_toFun := (e.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp
      (e.symm.continuous.comp continuous_subtype_val)).subtype_mk _ }, fun A ρ => ?_⟩
  exact Subtype.ext_iff.trans (he _ ρ.1)

end FlatConnection
