import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.PartRoots
import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.RootsAfter

/-!
# Roots on a chain covered by a part and the runs of a colour

Let a chain map along isomorphisms of algebras to a chain with roots on the curve and to one on
discs, compatibly over a chain with roots on discs of one step, so that every cut is, in one way,
a lift from the part on the curve or the cut after an initial run short of all steps.  Then it has
roots with maps to both that are compatible over the one step.

## Main results

* `LanglandsTheory.SegalSquare.exists_rooted_of_colourCover`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.SegalSquare

/-- A family on the source of a bijection is that of exactly one family on its target. -/
theorem exists_family_of_bijective {α β : Type*} {Q : β → Sort*} {f : α → β}
    (hf : Function.Bijective f) (S : ∀ a, Q (f a)) : ∃ T : ∀ b, Q b, ∀ a, T (f a) = S a :=
  ⟨(Equiv.piCongrLeft Q (Equiv.ofBijective f hf)) S,
    fun a => Equiv.piCongrLeft_apply_apply (P := Q) (e := Equiv.ofBijective f hf) S a⟩

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, w} L}
  {P : RootedGlobalChain.{u, w} L} {B₀ E₀ : RootedColourChain.{u, w} k H X}
  {C : GlobalChain.{u, w} X (hopfGroup k H)}

/-- The cut before a run without steps before it is the same for all such runs. -/
theorem cut_before_eq (f : CrossChain C B₀.colourChain)
    {D D' : RootSet B₀.colourChain.chain.operation}
    (hD : D.before.inputs = ∅) (hD' : D'.before.inputs = ∅) :
    f.cut D.before rfl = f.cut D'.before rfl := by
  let n : ChainNode B₀.colourChain.chain.operation :=
    ⟨Set.univ, ∅, ∅, D.isHecke, Set.empty_subset _, Set.empty_subset _, fun _ _ _ h => h.elim⟩
  have key : ∀ {D : RootSet B₀.colourChain.chain.operation}, D.before.inputs = ∅ →
      f.cut n rfl = f.cut D.before rfl := fun {D} hD => by
    have hle : n ≤ D.before := D.le_before rfl (Set.subset_univ _)
      (show D.IsBefore ∅ from hD ▸ D.isBefore_before)
    exact Subtype.ext (GlobalNode.eq_of_le
      (f.operation.lift_mono (B₀.colourChain.node_mono hle)
        (B₀.colourChain.node_support_nonempty D.labels_nonempty))
      (f.lift_punctured_eq_empty rfl))
  exact (key hD).symm.trans (key hD')

omit [Algebra.FiniteType k H] in
/-- The cut under the start of a run over one of a part is the cut under the start of that
one. -/
theorem cut_before_postcomp {B B' : ColourChain.{u, w} X (hopfGroup k H)} (f : CrossChain C B)
    (g : B ⟶ B') {D : RootSet B.chain.operation} {D' : RootSet B'.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain g)) D D') :
    f.cut D.before rfl = (f.postcomp g).cut D'.before rfl :=
  Subtype.ext (GlobalNode.eq_of_le
    ((f.operation.lift_mono (B.node_mono hD.before_le_lift)
      (B.node_support_nonempty (D'.labels_nonempty.image _))).trans
      ((f.operation.lift_postcomp (ColourChain.Hom.operation g) (B'.node D'.before)).trans
        (congrArg f.operation.lift (ColourChain.node_lift g D'.before).symm)).ge)
    ((f.postcomp g).lift_punctured_eq_empty rfl))

omit [Algebra.FiniteType k H] in
/-- The cut under the end of a run over one of a part is the cut under the end of that one. -/
theorem cut_after_postcomp {B B' : ColourChain.{u, w} X (hopfGroup k H)} (f : CrossChain C B)
    (g : B ⟶ B') {D : RootSet B.chain.operation} {D' : RootSet B'.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain g)) D D') :
    f.cut D.after rfl = (f.postcomp g).cut D'.after rfl :=
  Subtype.ext (GlobalNode.eq_of_le
    ((f.operation.lift_mono (B.node_mono hD.after_le_lift)
      (B.node_support_nonempty (D'.labels_nonempty.image _))).trans
      ((f.operation.lift_postcomp (ColourChain.Hom.operation g) (B'.node D'.after)).trans
        (congrArg f.operation.lift (ColourChain.node_lift g D'.after).symm)).ge)
    ((f.postcomp g).lift_punctured_eq_empty rfl))

omit [Algebra.FiniteType k H] in
/-- The root of a cut of the part pulls back to one at its lift. -/
theorem exists_rootAt_lift (u₀ : GlobalChain.Hom C P.chain) [IsIso u₀.map]
    (p : GlobalCut P.chain.operation) :
    ∃ (N : ModuleCat.{u} ((bunStack X (hopfGroup k H)).p.obj
        (C.cutBundle (GlobalCut.lift u₀.operation p).1 (GlobalCut.lift u₀.operation p).2)))
      (hN : Module.Invertible _ N)
      (s : N →ₗ[_] N →ₗ[_] L.module
        (C.cutBundle (GlobalCut.lift u₀.operation p).1 (GlobalCut.lift u₀.operation p).2))
      (hs : Function.Surjective (TensorProduct.lift s))
      (r : (⟨_, N, hN, s, hs⟩ : SquareRootPoint L) ⟶ P.rootPoint p),
      r.point = GlobalChain.cutMap u₀ (le_refl (p.1.lift u₀.operation)) := by
  have := isIso_cutMap_of_isIso_map u₀ (le_refl (p.1.lift u₀.operation))
    (D := GlobalCut.lift u₀.operation p) (c := p)
  exact exists_root_pullback (P.rootPoint p) (GlobalChain.cutMap u₀
    (le_refl (p.1.lift u₀.operation)) (D := GlobalCut.lift u₀.operation p) (c := p))

omit [Algebra.FiniteType k H] in
/-- The lifts from the part and the cuts after the runs index the cuts. -/
theorem bijective_cuts {ι : Type*} {l : GlobalCut P.chain.operation → GlobalCut C.operation}
    {a : ι → GlobalCut C.operation} (hl : Function.Injective l) (ha : Function.Injective a)
    (hne : ∀ p i, a i ≠ l p) (hcover : ∀ c, (∃ p, c = l p) ∨ ∃ i, a i = c) :
    Function.Bijective (Sum.elim l a) := by
  refine ⟨hl.sumElim ha fun p i => (hne p i).symm, fun c => ?_⟩
  rcases hcover c with ⟨p, rfl⟩ | ⟨i, rfl⟩
  · exact ⟨Sum.inl p, rfl⟩
  · exact ⟨Sum.inr i, rfl⟩

/-- Lines with squares on an indexed set, given on a part, with given ratios to one of them. -/
theorem exists_lineRoots {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S}
    (hσ : Function.Bijective σ) {α β ι : Type*} {l : α → β} {a b : ι → β}
    (hcut : Function.Bijective (Sum.elim l a)) (p₀ : α) (hb : ∀ i, b i = l p₀)
    (ℓ : β → ModuleCat.{u} R) (hℓ : ∀ c, Module.Invertible R (ℓ c))
    (Good : ∀ p (N : ModuleCat.{u} R) (_ : Module.Invertible R N)
      (s : N →ₗ[R] N →ₗ[R] ℓ (l p)), Function.Surjective (TensorProduct.lift s) → Prop)
    (hout : ∀ p, ∃ N hN s hs, Good p N hN s hs) (M : ι → ModuleCat.{u} S)
    (hM : ∀ i, Module.Invertible S (M i)) (Q : ι → ModuleCat.{u} S)
    (sq : ∀ i, TensorProduct S (M i) (M i) →ₗ[S] Q i) (hsq : ∀ i, Function.Surjective (sq i))
    (χ : ∀ i, (ℓ (b i) →ₗ[R] ℓ (a i)) →ₛₗ[σ] Q i) (hχ : ∀ i, Function.Bijective (χ i)) :
    ∃ (N : β → ModuleCat.{u} R) (hN : ∀ c, Module.Invertible R (N c))
      (s : ∀ c, N c →ₗ[R] N c →ₗ[R] ℓ c)
      (hs : ∀ c, Function.Surjective (TensorProduct.lift (s c))),
      (∀ p, Good p (N (l p)) (hN _) (s _) (hs _)) ∧
      ∀ i, ∃ t : (N (b i) →ₗ[R] N (a i)) →ₛₗ[σ] M i, ∀ u v w,
        (∀ x y, w (s (b i) x y) = s (a i) (u x) (v y)) → sq i (t u ⊗ₜ t v) = χ i w := by
  let T : β → Type (u + 1) := fun c => Σ' (N : ModuleCat.{u} R) (_ : Module.Invertible R N)
    (s : N →ₗ[R] N →ₗ[R] ℓ c), Function.Surjective (TensorProduct.lift s)
  choose N₁ hN₁ s₁ hs₁ hgood using hout
  let Z : ∀ p, T (l p) := fun p => ⟨N₁ p, hN₁ p, s₁ p, hs₁ p⟩
  have hcast : ∀ c, c = l p₀ → ∃ S₁ : T c, ∀ F : ∀ c, T c, F (l p₀) = Z p₀ → F c = S₁ := by
    rintro _ rfl
    exact ⟨_, fun F e => e⟩
  choose Sb hSb using fun i => hcast _ (hb i)
  choose N₂ hN₂ s₂ hs₂ t ht using fun i => @exists_root_after R S _ _ σ hσ (Sb i).1 (Sb i).2.1
    (ℓ (b i)) (ℓ (a i)) _ _ (hℓ _) _ _ (Sb i).2.2.1 (Sb i).2.2.2 (M i) (hM i) (Q i) _ _
    (sq i) (hsq i) (χ i) (hχ i)
  obtain ⟨F, hF⟩ := exists_family_of_bijective (Q := T) hcut fun
    | .inl p => Z p
    | .inr i => ⟨N₂ i, hN₂ i, s₂ i, hs₂ i⟩
  refine ⟨fun c => (F c).1, fun c => (F c).2.1, fun c => (F c).2.2.1, fun c => (F c).2.2.2,
    fun p => ?_, fun i => ?_⟩
  · have key : ∀ Z' : T (l p), Z' = Z p → Good p Z'.1 Z'.2.1 Z'.2.2.1 Z'.2.2.2 := by
      rintro _ rfl
      exact hgood p
    exact key _ (hF (.inl p))
  · have key : ∀ (S₁ : T (b i)) (S₂ : T (a i)), S₁ = Sb i →
        S₂ = ⟨N₂ i, hN₂ i, s₂ i, hs₂ i⟩ →
          ∃ t : (S₁.1 →ₗ[R] S₂.1) →ₛₗ[σ] M i, ∀ u v w,
            (∀ x y, w (S₁.2.2.1 x y) = S₂.2.2.1 (u x) (v y)) → sq i (t u ⊗ₜ t v) = χ i w := by
      rintro _ _ rfl rfl
      exact ⟨t i, ht i⟩
    exact key _ _ (hSb i F (hF (.inl p₀))) (hF (.inr i))

/-- **A chain covered by a part on the curve and the runs of a colour has roots with maps to
both.** -/
theorem exists_rooted_of_colourCover (hχ : IsDetRatio χ) (pc : RootedCrossChain χ P E₀)
    (qc : B₀ ⟶ E₀)
    (hτ : Function.Bijective
      (ChainPoint.Hom.map (RootedColourChain.Hom.colourChain qc).chain).hom.toRingHom)
    (u₀ : GlobalChain.Hom C P.chain) [IsIso u₀.map] (vc₀ : CrossChain C B₀.colourChain)
    (hσ : Function.Bijective vc₀.map.hom.toRingHom)
    (hchain : CrossChain.precomp u₀ pc.chain =
      vc₀.postcomp (RootedColourChain.Hom.colourChain qc))
    (D₁ : RootSet E₀.colourChain.chain.operation) (hone : ∀ D, D = D₁)
    {D₀ : RootSet B₀.colourChain.chain.operation}
    (hD : RootSet.IsComap
      (ChainPoint.Hom.operation (RootedColourChain.Hom.colourChain qc).chain) D₀ D₁)
    (hD₀ : D₀.before.inputs = ∅)
    (hnear : ∀ (D : RootSet B₀.colourChain.chain.operation) j,
      FactorisationOperation.Near _ D.labels j)
    (hmul : ∀ {D₁ D₂ D₃ : RootSet B₀.colourChain.chain.operation}
      (h : RootSet.IsSplit D₁ D₂ D₃),
      ∃ c : TensorProduct B₀.colourChain.chain.algebra (B₀.colourChain.chain.RunDet D₁)
          (B₀.colourChain.chain.RunDet D₂) →ₗ[B₀.colourChain.chain.algebra]
            B₀.colourChain.chain.RunDet D₃,
        ∀ a₁ a₂ a₃, B₀.colourChain.chain.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
    (hcover : ∀ c : GlobalCut C.operation, (∃ p, c = GlobalCut.lift u₀.operation p) ∨
      ∃ D, D.before.inputs = ∅ ∧ D ≠ D₀ ∧ vc₀.cut D.after rfl = c)
    (hu : Function.Injective (GlobalCut.lift u₀.operation))
    (hv : ∀ {D D'}, D.before.inputs = ∅ → D'.before.inputs = ∅ → D ≠ D₀ → D' ≠ D₀ →
      vc₀.cut D.after rfl = vc₀.cut D'.after rfl → D = D')
    (hne : ∀ {D} p, D.before.inputs = ∅ → D ≠ D₀ →
      vc₀.cut D.after rfl ≠ GlobalCut.lift u₀.operation p) :
    ∃ (N : ∀ c : GlobalCut C.operation,
        ModuleCat.{u} ((bunStack X (hopfGroup k H)).p.obj (C.cutBundle c.1 c.2)))
      (hN : ∀ c, Module.Invertible _ (N c))
      (s : ∀ c, N c →ₗ[_] N c →ₗ[_] L.module (C.cutBundle c.1 c.2))
      (hs : ∀ c, Function.Surjective (TensorProduct.lift (s c)))
      (u : RootedGlobalChain.Hom (⟨C, N, hN, s, hs⟩ : RootedGlobalChain.{u, w} L) P)
      (vc : RootedCrossChain χ (⟨C, N, hN, s, hs⟩ : RootedGlobalChain.{u, w} L) B₀),
      u.chain = u₀ ∧ vc.chain = vc₀ ∧ pc.precomp u hχ = vc.postcomp hχ qc := by
  classical
  let ι := {D : RootSet B₀.colourChain.chain.operation // D.before.inputs = ∅ ∧ D ≠ D₀}
  have hcut : Function.Bijective (Sum.elim (GlobalCut.lift u₀.operation)
      fun i : ι => vc₀.cut i.1.after rfl) :=
    bijective_cuts hu (fun i j e => Subtype.ext (hv i.2.1 j.2.1 i.2.2 j.2.2 e))
      (fun p i => hne p i.2.1 i.2.2) fun c => (hcover c).imp id fun ⟨D, h₁, h₂, e⟩ =>
        ⟨⟨D, h₁, h₂⟩, e⟩
  have hbefore : ∀ i : ι,
      vc₀.cut i.1.before rfl = GlobalCut.lift u₀.operation (pc.chain.cutBefore D₁) := fun i =>
    (cut_before_eq vc₀ i.2.1 hD₀).trans
      ((cut_before_postcomp vc₀ (RootedColourChain.Hom.colourChain qc) hD).trans
        ((congrArg (fun f : CrossChain C E₀.colourChain => f.cut D₁.before rfl) hchain).symm.trans
          (show (CrossChain.precomp u₀ pc.chain).cut D₁.before rfl = _ from Subtype.ext
            (pc.chain.operation.lift_precomp u₀.operation (E₀.colourChain.node D₁.before)))))
  let ℓ : GlobalCut C.operation → ModuleCat.{u} C.algebra := fun c =>
    L.module (C.cutBundle c.1 c.2)
  have hℓ : ∀ c, Module.Invertible C.algebra (ℓ c) := fun c => L.invertible (C.cutBundle c.1 c.2)
  have hbij : ∀ i : ι, Function.Bijective (χ vc₀ i.1) := fun i =>
    have := invertible_runDet B₀ i.1
    have : Module.Invertible C.algebra (vc₀.cutLine L i.1.before rfl) :=
      L.invertible (vc₀.cutPoint i.1.before rfl)
    have : Module.Invertible C.algebra (vc₀.cutLine L i.1.after rfl) :=
      L.invertible (vc₀.cutPoint i.1.after rfl)
    have : Module.Invertible C.algebra (vc₀.LineRatio L i.1.before i.1.after rfl rfl) :=
      invertible_linearMap (M := vc₀.cutLine L i.1.before rfl)
        (M' := vc₀.cutLine L i.1.after rfl)
    bijective_of_span_range hσ (χ vc₀ i.1) (hχ.span_range vc₀ i.1)
  obtain ⟨N, hN, s, hs, hgood, hafter⟩ := exists_lineRoots hσ hcut (pc.chain.cutBefore D₁) hbefore
    ℓ hℓ (fun p N hN s hs => ∃ m : (⟨C.cutBundle (GlobalCut.lift u₀.operation p).1
        (GlobalCut.lift u₀.operation p).2, N, hN, s, hs⟩ : SquareRootPoint L) ⟶ P.rootPoint p,
      m.point = GlobalChain.cutMap u₀ (D := GlobalCut.lift u₀.operation p) (c := p)
        (le_refl (p.1.lift u₀.operation)))
    (fun p => exists_rootAt_lift u₀ p) (fun i : ι => B₀.rootModule i.1) (fun _ => inferInstance)
    (fun i => B₀.colourChain.chain.RunDet i.1) (fun i => B₀.square i.1)
    (fun i => (B₀.point.square_bijective i.1).2) (fun i => χ vc₀ i.1) hbij
  have hroot : ∀ D p (e : D = GlobalCut.lift u₀.operation p),
      ∃ m : (⟨C.cutBundle D.1 D.2, N D, hN D, s D, hs D⟩ : SquareRootPoint L) ⟶ P.rootPoint p,
        m.point = GlobalChain.cutMap u₀ (congrArg Subtype.val e).le := by
    rintro D p rfl
    exact hgood p
  let A : RootedGlobalChain.{u, w} L := ⟨C, N, hN, s, hs⟩
  choose m hm using hroot
  let u : RootedGlobalChain.Hom A P := ⟨u₀, fun {D p} e => m D p e, fun {D p} e => hm D p e⟩
  let f : CrossChain A.chain B₀.colourChain := vc₀
  obtain ⟨t₀, ht₀, hpost⟩ :=
    exists_root_under hχ f hσ qc hτ (pc.precomp u hχ) hchain hD
  have hinit : ∀ (D) (_ : D.before.inputs = ∅),
      ∃ t : f.RootRatio D →ₛₗ[f.map.hom.toRingHom] B₀.rootModule D,
        f.RootSquaresTo t (B₀.square D) (χ f D) ∧ (D = D₀ → HEq t t₀) := by
    intro D hD'
    by_cases e : D = D₀
    · subst e
      exact ⟨t₀, ht₀, fun _ => HEq.rfl⟩
    obtain ⟨t, ht⟩ := hafter ⟨D, hD', e⟩
    exact ⟨t, ht, fun e' => absurd e' e⟩
  choose t ht ht' using hinit
  obtain ⟨rt, h₁, h₂, h₃, hrt⟩ := exists_roots_of_initial hχ f hnear hmul t ht
  exact ⟨N, hN, s, hs, u,
    ⟨f, rt, h₁, h₂, h₃, hχ⟩, rfl, rfl,
    (hpost rt h₁ h₂ h₃ ((hrt D₀ hD₀).trans (eq_of_heq (ht' D₀ hD₀ rfl))) hone).symm⟩

end LanglandsTheory.SegalSquare

end
