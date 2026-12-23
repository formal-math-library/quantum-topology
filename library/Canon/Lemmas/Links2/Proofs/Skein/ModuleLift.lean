/-
Linear maps out of the skein module, in the two parts of the library.
-/
import Canon.Lemmas.Links2.Proofs.Skein.SkeinModule
import Canon.Other.Proofs.Skein.SkeinModule.Lift
import Canon.Published2.SkeinModule.Lift

/-!
# Linear maps given by functions of framed links

A function of framed links that is invariant under isotopy and respects the two skein relations
extends to a linear map of the skein module.  The proofs have this for links given by curves with
vector fields, the official version is for unions of annuli.  Functions of the two kinds of links
correspond when they take the same value on links whose isotopy classes correspond.  Then one of
them satisfies the conditions if and only if the other does, and the two linear maps are the same up
to the isomorphism of the skein modules.  This holds for every oriented three-manifold, with or
without boundary.

## Main results

* `Published2.Links.SkeinModule.exists_corresponds_right`,
  `Published2.Links.SkeinModule.exists_corresponds_left`: every isotopy-invariant function of one
  kind of links corresponds to one of the other kind.
* `Published2.Links.SkeinModule.Corresponds.triple_iff`,
  `Published2.Links.SkeinModule.Corresponds.circle_iff`: the conditions are the same.
* `Published2.Links.SkeinModule.Corresponds.lift_eq`: the linear maps are the same.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Published2.Links.SkeinModule

open LinkClass
open Canon.Skein (IsKauffmanTriple IsTrivialCircleExtension)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
  {V : Type*}

/-- A function `f` of curves with vector fields and a function `g` of unions of annuli correspond if
they take the same values on links whose isotopy classes correspond. -/
def Corresponds (f : Canon.FramedLink I M → V) (g : Skein.FramedLink I M → V) : Prop :=
  ∀ L K, linkClassEquiv o hE (Canon.LinkClass.mk L) =
    Quotient.mk (Skein.FramedLink.isotopySetoid I M) K → f L = g K

variable {o hE} {f : Canon.FramedLink I M → V} {g : Skein.FramedLink I M → V}

/-- Corresponding functions are invariant under isotopy. -/
theorem Corresponds.isotopy_invariant (h : Corresponds o hE f g) :
    (∀ L L', Canon.FramedLink.IsotopyStep L L' → f L = f L') ∧
      ∀ K K' : Skein.FramedLink I M, K.IsotopicB K' → g K = g K' := by
  refine ⟨fun L L' e => ?_, fun K K' e => ?_⟩
  · obtain ⟨K, hK⟩ := Quotient.exists_rep (linkClassEquiv o hE (Canon.LinkClass.mk L))
    have e' : Canon.LinkClass.mk L = Canon.LinkClass.mk L' := Quotient.sound (.rel _ _ e)
    rw [h L K hK.symm, h L' K (e' ▸ hK.symm)]
  · obtain ⟨c, hc⟩ := (linkClassEquiv o hE).surjective (Quotient.mk _ K)
    obtain ⟨L, rfl⟩ := Quotient.exists_rep c
    rw [← h L K hc, ← h L K' (hc.trans (Quotient.sound e))]

variable (o hE) in
/-- Every isotopy-invariant function of curves with vector fields corresponds to a function of
unions of annuli. -/
theorem exists_corresponds_right
    (hf : ∀ L L', Canon.FramedLink.IsotopyStep L L' → f L = f L') :
    ∃ g : Skein.FramedLink I M → V, Corresponds o hE f g := by
  have hf' : ∀ L L' : Canon.FramedLink I M, L.IsIsotopic L' → f L = f L' := fun L L' h => by
    induction h with
    | rel x y h => exact hf x y h
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact ⟨fun K => Quotient.lift f hf' ((linkClassEquiv o hE).symm (Quotient.mk _ K)),
    fun L K h => congrArg (Quotient.lift f hf') ((Equiv.eq_symm_apply _).2 h)⟩

variable (o hE) in
/-- Every isotopy-invariant function of unions of annuli corresponds to a function of curves with
vector fields. -/
theorem exists_corresponds_left (hg : ∀ K K' : Skein.FramedLink I M, K.IsotopicB K' → g K = g K') :
    ∃ f : Canon.FramedLink I M → V, Corresponds o hE f g :=
  ⟨fun L => Quotient.lift g hg (linkClassEquiv o hE (Canon.LinkClass.mk L)),
    fun _ _ h => congrArg (Quotient.lift g hg) h⟩

variable [SecondCountableTopology M] {R : Type*} [CommRing R] {A : Rˣ} [AddCommGroup V] [Module R V]

/-- Of two corresponding functions, one respects the skein relation of a crossing if and only if the
other does. -/
theorem Corresponds.triple_iff (h : Corresponds o hE f g) :
    (∀ L LA LB, IsKauffmanTriple o.toOther L LA LB →
        f L = (A : R) • f LA + ((A⁻¹ : Rˣ) : R) • f LB) ↔
      ∀ K K₀ K₁ : Skein.FramedLink I M, Skein.IsSkeinTriple o K K₀ K₁ →
        g K = (A : R) • g K₀ + ((A⁻¹ : Rˣ) : R) • g K₁ := by
  constructor
  · intro hf K K₀ K₁ ht
    obtain ⟨c, hc⟩ := (linkClassEquiv o hE).surjective (Quotient.mk _ K)
    obtain ⟨c₀, hc₀⟩ := (linkClassEquiv o hE).surjective (Quotient.mk _ K₀)
    obtain ⟨c₁, hc₁⟩ := (linkClassEquiv o hE).surjective (Quotient.mk _ K₁)
    obtain ⟨L, LA, LB, rfl, rfl, rfl, hL⟩ := (isKauffmanTriple_iff o hE c c₀ c₁).2
      ⟨K, K₀, K₁, hc.symm, hc₀.symm, hc₁.symm, ht⟩
    rw [← h L K hc, ← h LA K₀ hc₀, ← h LB K₁ hc₁, hf L LA LB hL]
  · intro hg L LA LB hL
    obtain ⟨K, K₀, K₁, hK, hK₀, hK₁, ht⟩ :=
      (isKauffmanTriple_iff o hE _ _ _).1 ⟨L, LA, LB, rfl, rfl, rfl, hL⟩
    rw [h L K hK.symm, h LA K₀ hK₀.symm, h LB K₁ hK₁.symm, hg K K₀ K₁ ht]

omit [SecondCountableTopology M] in
/-- Of two corresponding functions, one respects the skein relation of a trivial circle if and only
if the other does. -/
theorem Corresponds.circle_iff (h : Corresponds o hE f g) :
    (∀ L L', IsTrivialCircleExtension o.toOther L L' →
        f L' = -((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2) • f L) ↔
      ∀ K K' : Skein.FramedLink I M, Skein.IsTrivialUnion o K K' →
        g K' = -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • g K) := by
  constructor
  · intro hf K K' hu
    obtain ⟨c, hc⟩ := (linkClassEquiv o hE).surjective (Quotient.mk _ K)
    obtain ⟨c', hc'⟩ := (linkClassEquiv o hE).surjective (Quotient.mk _ K')
    obtain ⟨L, L', rfl, rfl, hL⟩ := (isTrivialCircleExtension_iff o hE c c').2
      ⟨K, K', hc.symm, hc'.symm, hu⟩
    rw [← h L K hc, ← h L' K' hc', hf L L' hL, neg_smul, sq, sq]
  · intro hg L L' hL
    obtain ⟨K, K', hK, hK', hu⟩ :=
      (isTrivialCircleExtension_iff o hE _ _).1 ⟨L, L', rfl, rfl, hL⟩
    rw [h L K hK.symm, h L' K' hK'.symm, hg K K' hu, neg_smul, sq, sq]

/-- **The linear maps given by corresponding functions agree**: the isomorphism of the skein modules
takes the linear map that extends `f` to the one that extends `g`. -/
theorem Corresponds.lift_eq (h : Corresponds o hE f g) (h₁ h₂ h₃ h₁' h₂' h₃')
    (x : Canon.SkeinModule o.toOther R A) :
    Canon.SkeinModule.lift f h₁ h₂ h₃ x =
      Published2.SkeinModule.lift o R A g h₁' h₂' h₃' (moduleEquiv o hE R A x) := by
  refine LinearMap.congr_fun (Canon.SkeinModule.hom_ext
    (h := Published2.SkeinModule.lift o R A g h₁' h₂' h₃' ∘ₗ (moduleEquiv o hE R A).toLinearMap)
    fun L => ?_) x
  obtain ⟨K, hK⟩ := Quotient.exists_rep (linkClassEquiv o hE (Canon.LinkClass.mk L))
  rw [Canon.SkeinModule.lift_mk, LinearMap.comp_apply, LinearEquiv.coe_coe,
    moduleEquiv_mk o hE R A L K hK.symm, h L K hK.symm]
  exact (Skein.SkeinModule.lift_mk o R A g h₁' h₂' h₃' K).symm

end Published2.Links.SkeinModule
