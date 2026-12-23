import Canon.Lemmas.LanglandsSpectral.HK.Segal.RootFamilies

/-!
# Roots on a chain covered by parts

Let every cut of a chain lie over a cut of an inner part or be the cut after an initial run of a
part with a colour as output.  Then maps of roots into the chain are determined by their
composites to the parts.

## Main results

* `LanglandsSpectral.exists_initial_split`
* `LanglandsSpectral.isStep_of_split`
* `LanglandsSpectral.rootedHom_eq_of_comp_eq`
-/

noncomputable section

universe u w v

open CategoryTheory AlgebraicGeometry MonoidalCategory ClassicalLanglands LanglandsStatement
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral

/-- A run with something before it is the later part of an initial run split after another one. -/
theorem exists_initial_split {ρ : FactorisationOperation.{w}} (D : RootSet ρ)
    (h : D.before.inputs.Nonempty) : ∃ D₁ D₃ : RootSet ρ, RootSet.IsSplit D₁ D D₃ ∧
      D₁.before.inputs = ∅ ∧ D₃.before.inputs = ∅ := by
  let U := D.before.inputs
  have hU : ∀ {a b}, FactorisationOperation.Precedes ρ a b → b ∈ U → a ∈ U :=
    fun hab hb => D.before.mem_of_precedes _ _ hab hb
  have hU' : ∀ {a b}, Relation.TransGen (FactorisationOperation.Precedes ρ) a b → b ∈ U →
      a ∈ U := by
    intro a b hab
    induction hab with
    | single h => exact hU h
    | tail _ h ih => exact fun hc => ih (hU h hc)
  have hUD : ∀ {a b}, Relation.TransGen (FactorisationOperation.Precedes ρ) a b →
      b ∈ U ∪ D.carrier → a ∈ U ∪ D.carrier := by
    intro a b hab
    induction hab with
    | single h => exact fun hb => D.after.mem_of_precedes _ _ h hb
    | tail _ h ih => exact fun hc => ih (D.after.mem_of_precedes _ _ h hc)
  refine ⟨⟨U, D.before.inputs_subset, h, fun _ hb _ hcb => hU' hcb hb⟩,
    ⟨U ∪ D.carrier, D.after.inputs_subset, h.mono Set.subset_union_left,
      fun _ hb _ hcb => hUD hcb hb⟩,
    ⟨rfl, Set.disjoint_left.2 fun _ ha => ha.1,
      fun ha _ hba => D.not_mem_of_precedes_predecessor hba ha ‹_›⟩,
    Set.eq_empty_of_forall_notMem ?_, Set.eq_empty_of_forall_notMem ?_⟩
  · rintro a ⟨ha, b, hb, hab⟩
    exact ha (hU' hab hb)
  · rintro a ⟨ha, b, hb, hab⟩
    exact ha (hUD hab hb)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, w} L}
  {A B Q : RootedGlobalChain.{u, w} L}

omit [Algebra.FiniteType k H] in
/-- The cut before a run of a composite is the lift of the cut before it. -/
theorem cutBefore_precomp {B₁ : ColourChain.{u, w} X (hopfGroup k H)} (f : CrossChain B.chain B₁)
    (h : GlobalChain.Hom A.chain B.chain) (D : RootSet B₁.chain.operation) :
    (f.precomp h).cutBefore D = (f.cutBefore D).lift h.operation :=
  Subtype.ext (f.operation.lift_precomp h.operation (B₁.node D.before))

omit [Algebra.FiniteType k H] in
/-- The cut after a run of a composite is the lift of the cut after it. -/
theorem cutAfter_precomp {B₁ : ColourChain.{u, w} X (hopfGroup k H)} (f : CrossChain B.chain B₁)
    (h : GlobalChain.Hom A.chain B.chain) (D : RootSet B₁.chain.operation) :
    (f.precomp h).cutAfter D = (f.cutAfter D).lift h.operation :=
  Subtype.ext (f.operation.lift_precomp h.operation (B₁.node D.after))

/-- The maps of roots at the ends of a run are compatible with those to the root of the run. -/
def StepAt {B₀ : RootedColourChain.{u, w} k H X} {h : GlobalChain.Hom A.chain B.chain}
    (f : RootedCrossChain χ B B₀)
    (t : ∀ D, (f.chain.precomp h).RootRatio D →ₛₗ[(f.chain.precomp h).map.hom.toRingHom]
      B₀.rootModule D)
    (r : RootFamily A B h) (D : RootSet B₀.colourChain.chain.operation) : Prop :=
  IsStep f h D (t D) (r (cutBefore_precomp f.chain h D)) (r (cutAfter_precomp f.chain h D))

/-- Compatibility on an earlier run and on the union gives it on the later one. -/
theorem isStep_of_split {B₀ : RootedColourChain.{u, w} k H X}
    {h : GlobalChain.Hom A.chain B.chain} {f : RootedCrossChain χ B B₀}
    {t : ∀ D, (f.chain.precomp h).RootRatio D →ₛₗ[(f.chain.precomp h).map.hom.toRingHom]
      B₀.rootModule D}
    (ht : ∀ D, Submodule.span B₀.colourChain.chain.algebra (Set.range (t D)) = ⊤)
    (htm : ∀ {D₁ D₂ D₃} (hs : RootSet.IsSplit D₁ D₂ D₃) u₁ u₂,
      t D₃ ((f.chain.precomp h).composeRatio hs u₁ u₂) =
        B₀.point.mul hs (t D₁ u₁ ⊗ₜ t D₂ u₂))
    {r : RootFamily A B h} {D₁ D₂ D₃ : RootSet B₀.colourChain.chain.operation}
    (hs : RootSet.IsSplit D₁ D₂ D₃) (hr : IsRootMap h r (f.chain.cutBefore D₁))
    (h₁ : StepAt f t r D₁) (h₃ : StepAt f t r D₃) : StepAt f t r D₂ := by
  intro u₂ U₂ hU₂
  have hsp := (hr (cutBefore_precomp f.chain h D₁)).1
  let R := B₀.colourChain.chain.algebra
  have key : ∀ u₁ : (f.chain.precomp h).RootRatio D₁,
      B₀.point.mul hs (t D₁ u₁ ⊗ₜ f.root D₂ U₂) = B₀.point.mul hs (t D₁ u₁ ⊗ₜ t D₂ u₂) := by
    intro u₁
    let U₁ : f.chain.RootRatio D₁ :=
      transfer hsp (r (cutAfter_precomp f.chain h D₁)) u₁
    have hU₁ : ∀ x, U₁ (r (cutBefore_precomp f.chain h D₁) x) =
        r (cutAfter_precomp f.chain h D₁) (u₁ x) := transfer_apply _ _ _
    have e₃ := h₃ ((f.chain.precomp h).composeRatio hs u₁ u₂) (f.chain.composeRatio hs U₁ U₂)
      fun x => by
        simp only [CrossChain.composeRatio, LinearMap.comp_apply]
        rw [rootFamily_rootCast r ((f.chain.precomp h).cutBefore_split hs)
            (f.chain.cutBefore_split hs) _ (cutBefore_precomp f.chain h D₁), hU₁,
          rootFamily_rootCast r ((f.chain.precomp h).cut_split hs) (f.chain.cut_split hs) _
            (cutBefore_precomp f.chain h D₂), hU₂,
          rootFamily_rootCast r ((f.chain.precomp h).cutAfter_split hs)
            (f.chain.cutAfter_split hs) _ (cutAfter_precomp f.chain h D₃)]
    rw [f.root_mul, htm, h₁ u₁ U₁ hU₁] at e₃
    exact e₃
  have key' : ∀ m : B₀.rootModule D₁, m ⊗ₜ[R] f.root D₂ U₂ = m ⊗ₜ[R] t D₂ u₂ := by
    intro m
    induction ((ht D₁).ge (Submodule.mem_top (x := m))) using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨u₁, rfl⟩ := hm
      exact (B₀.point.mul_bijective hs).1 (key u₁)
    | zero => rw [TensorProduct.zero_tmul, TensorProduct.zero_tmul]
    | add a b _ _ ha hb => rw [TensorProduct.add_tmul, TensorProduct.add_tmul, ha, hb]
    | smul c a _ ha => rw [← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', ha]
  obtain ⟨n, ξ, e, he⟩ := exists_sum_dual_eq_one R (B₀.rootModule D₁)
  calc f.root D₂ U₂ = ∑ i, TensorProduct.lift ((LinearMap.lsmul R _).comp (ξ i))
        (e i ⊗ₜ[R] f.root D₂ U₂) := by
        simp only [TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.lsmul_apply,
          ← Finset.sum_smul, he, one_smul]
    _ = t D₂ u₂ := by
        simp only [key', TensorProduct.lift.tmul, LinearMap.comp_apply, LinearMap.lsmul_apply,
          ← Finset.sum_smul, he, one_smul]

/-- Every cut lies over one of the inner part or, in exactly one way, after an initial run of a
part with a colour as output, above the cut before the run. -/
structure IsCutCover {ι : Type v} {B₀ : ι → RootedColourChain.{u, w} k H X}
    (v' : GlobalChain.Hom B.chain Q.chain)
    (vc' : ∀ b, CrossChain B.chain (B₀ b).colourChain) : Prop where
  cases (c : GlobalCut B.chain.operation) :
    (∃ d : GlobalCut Q.chain.operation, c = d.lift v'.operation) ∨
      ∃ b D, D.before.inputs = ∅ ∧ (vc' b).cutAfter D = c
  lt {b} {D} (hD : D.before.inputs = ∅) :
    ((vc' b).cutBefore D).1.inputs ⊂ ((vc' b).cutAfter D).1.inputs
  lift_injective : Function.Injective (GlobalCut.lift v'.operation)
  ne_lift {b} {D} (hD : D.before.inputs = ∅) (d : GlobalCut Q.chain.operation) :
    (vc' b).cutAfter D ≠ d.lift v'.operation
  eq_of_eq {b} {D} {b'} {D'} (hD : D.before.inputs = ∅) (hD' : D'.before.inputs = ∅)
    (h : (vc' b).cutAfter D = (vc' b').cutAfter D') :
    (⟨b, D⟩ : Σ b, RootSet (B₀ b).colourChain.chain.operation) = ⟨b', D'⟩

/-- Equal maps to a chain with roots on discs have equal roots. -/
theorem crossRoot_eq_of_eq {B₀ : RootedColourChain.{u, w} k H X} {f g : RootedCrossChain χ A B₀}
    (e : f = g) (D : RootSet B₀.colourChain.chain.operation) (u : f.chain.RootRatio D)
    (u' : g.chain.RootRatio D)
    (hu : ∀ (eb : f.chain.cutBefore D = g.chain.cutBefore D)
      (ea : f.chain.cutAfter D = g.chain.cutAfter D) x,
        u' (A.rootCast eb x) = A.rootCast ea (u x)) : f.root D u = g.root D u' := by
  subst e
  exact congrArg (f.root D) (LinearMap.ext fun x => (hu rfl rfl x).symm)

variable {ι : Type v} {B₀ : ι → RootedColourChain.{u, w} k H X} {v' : B ⟶ Q}
  {vc' : ∀ b, RootedCrossChain χ B (B₀ b)}

/-- **Maps of chains with roots into a covered chain are determined by their composites to the
parts.** -/
theorem rootedHom_eq_of_comp_eq (hχ : IsDetRatio χ)
    (hcov : IsCutCover v'.chain fun b => (vc' b).chain)
    (hv' : Function.Bijective v'.chain.map.hom.toRingHom)
    (hvc' : ∀ b, Function.Bijective (vc' b).chain.map.hom.toRingHom)
    {g g' : A ⟶ B} (hg : g.chain = g'.chain) (hv : g ≫ v' = g' ≫ v')
    (hvc : ∀ b, (vc' b).precomp g hχ = (vc' b).precomp g' hχ) : g = g' := by
  obtain ⟨h, r, hp⟩ := g
  obtain ⟨h', r', hp'⟩ := g'
  change h = h' at hg
  subst hg
  let g : RootedGlobalChain.Hom A B := ⟨h, r, hp⟩
  let g' : RootedGlobalChain.Hom A B := ⟨h, r', hp'⟩
  suffices ∀ (c : GlobalCut B.chain.operation) {D} (e : D = c.lift h.operation) x,
      g.rootMap e x = g'.rootMap e x from
    RootedGlobalChain.Hom.ext' rfl fun {_ c} e _ => AddMonoidHom.ext (this c e)
  suffices ∀ (U : Set (Fin B.chain.operation.src.points.index.card))
      (c : GlobalCut B.chain.operation), c.1.inputs = U → ∀ {D} (e : D = c.lift h.operation) x,
        g.rootMap e x = g'.rootMap e x from fun c => this c.1.inputs c rfl
  intro U
  induction U using WellFoundedLT.induction with
  | ind U ih =>
    rintro c rfl D e x
    rcases hcov.cases c with ⟨d, rfl⟩ | ⟨b, D₀, hD₀, rfl⟩
    · have e' : D = d.lift (RootedGlobalChain.Hom.comp g v').chain.operation :=
        e.trans (Subtype.ext (d.1.lift_comp h.operation v'.chain.operation).symm)
      have : ∀ (w w' : RootedGlobalChain.Hom A Q) (_ : w = w') (ew : D = d.lift w.chain.operation)
          (ew' : D = d.lift w'.chain.operation), w.rootMap ew x = w'.rootMap ew' x := by
        rintro w _ rfl _ _
        rfl
      have e₁ := this (RootedGlobalChain.Hom.comp g v') (RootedGlobalChain.Hom.comp g' v') hv e' e'
      rw [RootedGlobalChain.rootMap_comp g v' e' e rfl,
        RootedGlobalChain.rootMap_comp g' v' e' e rfl] at e₁
      exact (bijective_of_span_range hv' _ (v'.span_range_rootMap rfl)).1 e₁
    · have eb := cutBefore_precomp (vc' b).chain h D₀
      have ea := cutAfter_precomp (vc' b).chain h D₀
      have hb : g.rootMap eb = g'.rootMap eb :=
        LinearMap.ext fun y => ih _ (hcov.lt hD₀) _ rfl eb y
      have h₁ : IsStep (vc' b) h D₀ ((vc' b).precompRoot g D₀) (g.rootMap eb) (g.rootMap ea) :=
        fun u U hU => congrArg ((vc' b).root D₀) (transfer_eq _ _ hU).symm
      have h₂ : IsStep (vc' b) h D₀ ((vc' b).precompRoot g D₀) (g.rootMap eb) (g'.rootMap ea) :=
        fun u U hU => (congrArg ((vc' b).root D₀) (transfer_eq _ _
          (fun y => (congrArg U (LinearMap.congr_fun hb.symm y)).trans (hU y))).symm).trans
            (crossRoot_eq_of_eq (hvc b) D₀ u u fun _ _ _ => rfl).symm
      have hra := rootStep_unique (hvc' b) (g.span_range_rootMap eb) h₁ h₂
      obtain rfl : D = ((vc' b).chain.precomp h).cutAfter D₀ := e.trans ea.symm
      exact LinearMap.congr_fun hra x

end LanglandsSpectral

end
