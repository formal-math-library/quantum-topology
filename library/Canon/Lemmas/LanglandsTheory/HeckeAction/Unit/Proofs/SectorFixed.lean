import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.PairSigns
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.TwistKept
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.InsertionMiddle
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.StartSign
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.UnitInsertion

/-!
# What the sign before all modifications fixes

The change of sign of the roots at the cuts before all modifications is an element of the centre
of the fibres of chains over an operation.  Transport to a part after which every modification
has been made kills it, so what is pulled back from such a part is fixed.  Over the Hecke map it
becomes minus one at the colour and at the module of the start, so it fixes the product of the
values of a half-twisted tuple there.

## Main definitions and results

* `LanglandsTheory.startHom`: the action of the sign.
* `LanglandsTheory.sectionsCentre_startHom_pullFunctor_eq_id`: **pulled sections are fixed**.
* `LanglandsTheory.sectionsCentre_startHom_tensor_eq_id`: **the product at the start is fixed**.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat InfinityCat.Operators ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad SSet LanglandsSpectral

noncomputable section

namespace LanglandsTheory

open Hecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

omit [Algebra.FiniteType k H] in
/-- In a fibre a map between chains on the curve keeps the cuts before all modifications. -/
theorem lift_inputs_eq_empty_iff_of_toBase {A B : RootedGlobalChain.{u, u + 1} L} (φ : A ⟶ B)
    (e : A.chain.operation.toOperationObj = B.chain.operation.toOperationObj)
    (h : ((RootedGlobalChain.toBase L).map φ).1 = eqToHom e)
    (c : GlobalCut B.chain.operation) :
    (c.lift φ.chain.operation).1.inputs = ∅ ↔ c.1.inputs = ∅ := by
  have hinj : ∀ {ρ ρ' : ModuleOperation.{u + 1}},
      ρ.toOperationObj = ρ'.toOperationObj → ρ = ρ' := by
    rintro ⟨s, t, g⟩ ⟨s', t', g'⟩ h
    obtain ⟨rfl, rfl, rfl, -⟩ := (Operation.mk.injEq ..).mp h
    rfl
  obtain e' := hinj e
  refine lift_inputs_eq_empty_iff _ e' ?_ c
  have key : ∀ {ρ ρ' : ModuleOperation.{u + 1}} (p : ρ = ρ')
      (q : ρ.toOperationObj = ρ'.toOperationObj) (g : ρ ⟶ ρ'),
      ModuleOperation.toOperation.map g = eqToHom q → g = eqToHom p := by
    rintro ρ _ rfl q g h
    exact h
  exact key e' e _ h

/-- The sign before all modifications is natural in the fibre over an operation. -/
theorem startSign_fibre_naturality {ρ : HeckeOperation.{u}}
    {b d : (HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ} (φ : b ⟶ d) :
    startSign χ hχ b.1 ≫ φ.1 = φ.1 ≫ startSign χ hχ d.1 := by
  have h := fiber_map_fst (HeckeChain.toBase χ hχ) φ
  obtain ⟨b, hb⟩ := b
  obtain ⟨d, hd⟩ := d
  obtain ⟨g, hg⟩ := φ
  change startSign χ hχ b ≫ g = g ≫ startSign χ hχ d
  rcases b with A | B <;> rcases d with A' | B'
  · exact cutNeg_naturality g fun c => lift_inputs_eq_empty_iff_of_toBase g (hb.trans hd.symm) h c
  · exfalso
    have key : ∀ {ρ' : HeckeOperation.{u}}, ρ' = ρ →
        ρ'.root = ModuleOperation.modulePosition ρ'.tgt →
        ρ.root = ModuleOperation.modulePosition ρ.tgt := by
      rintro _ rfl h
      exact h
    have hρ := key hb rfl
    obtain ⟨A', hA'⟩ := exists_eq_left χ hχ (Collage.right B' : HeckeChain χ hχ) (by
      have key' : ∀ {ρ' : HeckeOperation.{u}}, ρ' = ρ →
          ρ'.root = ModuleOperation.modulePosition ρ'.tgt := by
        rintro _ rfl
        exact hρ
      exact key' hd)
    exact nomatch hA'
  · exact PEmpty.elim g
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

variable
  (hlift : ∀ (a : HeckeChain χ hχ) {d : HeckeOperationWithAlgebra k}
    (f : (HeckeChain.toBase χ hχ).obj a ⟶ d),
    ∃ (b : HeckeChain χ hχ) (φ : a ⟶ b), (HeckeChain.toBase χ hχ).IsHomLift f φ)
  (hfac : ∀ {a b c : HeckeChain χ hχ} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (HeckeChain.toBase χ hχ).obj b ⟶ (HeckeChain.toBase χ hχ).obj c),
    (HeckeChain.toBase χ hχ).map φ ≫ w = (HeckeChain.toBase χ hχ).map g →
      ∃! ξ : b ⟶ c, (HeckeChain.toBase χ hχ).map ξ = w ∧ φ ≫ ξ = g)

/-- The group of order two acting on the fibre over an operation through the sign before all
modifications. -/
abbrev startHom (ρ : HeckeOperation.{u}) :
    ULift.{u + 1} ℤˣ →* (operationFibre (HeckeChain.toBase χ hχ) hlift hfac ρ).baseCenter :=
  signHom hlift hfac (fun b => startSign χ hχ b.1) (fun b => toBase_map_startSign χ hχ b.1)
    (fun φ => startSign_fibre_naturality χ hχ φ) (fun b => startSign_comp_self χ hχ b.1)

/-- The inputs of a lifted cut are those over it and those that act along the map. -/
theorem lift_inputs_of_eqToHom {ρ σ : HeckeOperation.{u}} (f : ρ ⟶ σ)
    {A B : ModuleOperation.{u + 1}} (e : A.toOperationObj = ρ) (e' : σ = B.toOperationObj)
    (g : A ⟶ B) (hg : ModuleOperation.toOperation.map g = eqToHom e ≫ f ≫ eqToHom e')
    (c : GlobalCut B) :
    ((∃ a : Fin ρ.src.points.index.card, IsActingHecke ρ.hom.act a ∧ (f.pre.act a).isSome) →
      (c.lift g).1.inputs ≠ ∅) ∧
    ((∀ a : Fin ρ.src.points.index.card, ¬ (f.pre.act a).isSome) →
      (∀ a : Fin σ.src.points.index.card, ¬ IsActingHecke σ.hom.act a) →
        (c.lift g).1.inputs = ∅) := by
  subst e e'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg
  obtain rfl : g = f := hg
  refine ⟨?_, fun h₁ h₂ => Set.eq_empty_of_forall_notMem ?_⟩
  · rintro ⟨a, ha, ha'⟩
    exact Set.Nonempty.ne_empty ⟨a, ha, Or.inl ha'⟩
  · rintro a ⟨-, ha | ⟨a', -, ha'⟩⟩
    · exact h₁ a ha
    · exact h₂ a' (c.1.inputs_subset ha')

/-- A chain over an operation with the module as output is a chain on the curve. -/
theorem exists_eq_left_of_obj_eq {ρ : HeckeOperation.{u}}
    (hρ : ρ.root = ModuleOperation.modulePosition ρ.tgt) (c : HeckeChain χ hχ)
    (e : ((HeckeChain.toBase χ hχ).obj c).1 = ρ) :
    ∃ A : RootedGlobalChain.{u, u + 1} L, c = Collage.left A := by
  subst e
  exact exists_eq_left χ hχ c hρ

/-- **The sign disappears** along a map to a part over the module after which every modification
has been made. -/
theorem startSign_comp_of_acting {ρ σ : HeckeOperation.{u}} (f : ρ ⟶ σ)
    (hρ : ρ.root = ModuleOperation.modulePosition ρ.tgt)
    (hσ : σ.root = ModuleOperation.modulePosition σ.tgt)
    (hact : ∃ a : Fin ρ.src.points.index.card, IsActingHecke ρ.hom.act a ∧ (f.pre.act a).isSome)
    {c d : HeckeChain χ hχ} (t : c ⟶ d) (e : ((HeckeChain.toBase χ hχ).obj c).1 = ρ)
    (e' : σ = ((HeckeChain.toBase χ hχ).obj d).1)
    (ht : ((HeckeChain.toBase χ hχ).map t).1 = eqToHom e ≫ f ≫ eqToHom e') :
    startSign χ hχ c ≫ t = t := by
  obtain ⟨A, rfl⟩ := exists_eq_left_of_obj_eq χ hχ hρ c e
  obtain ⟨B, rfl⟩ := exists_eq_left_of_obj_eq χ hχ hσ d e'.symm
  obtain ⟨g, rfl⟩ : ∃ g, (Collage.inclLeft (P := partMaps χ hχ)).map g = t := ⟨t, rfl⟩
  exact ((Collage.inclLeft (P := partMaps χ hχ)).map_comp _ _).symm.trans (congrArg _
    (startNeg_comp_of_nonempty g fun c =>
      (lift_inputs_of_eqToHom f e e' g.chain.operation ht c).1 hact))

/-- **The sign becomes the change of all signs** along a map to a part over the module before all
modifications. -/
theorem startSign_comp_of_not_acting {ρ σ : HeckeOperation.{u}} (f : ρ ⟶ σ)
    (hρ : ρ.root = ModuleOperation.modulePosition ρ.tgt)
    (hσ : σ.root = ModuleOperation.modulePosition σ.tgt)
    (hpre : ∀ a : Fin ρ.src.points.index.card, ¬ (f.pre.act a).isSome)
    (hnot : ∀ a : Fin σ.src.points.index.card, ¬ IsActingHecke σ.hom.act a)
    {c d : HeckeChain χ hχ} (t : c ⟶ d) (e : ((HeckeChain.toBase χ hχ).obj c).1 = ρ)
    (e' : σ = ((HeckeChain.toBase χ hχ).obj d).1)
    (ht : ((HeckeChain.toBase χ hχ).map t).1 = eqToHom e ≫ f ≫ eqToHom e') :
    startSign χ hχ c ≫ t = t ≫ (curveSign χ hχ).app d := by
  obtain ⟨A, rfl⟩ := exists_eq_left_of_obj_eq χ hχ hρ c e
  obtain ⟨B, rfl⟩ := exists_eq_left_of_obj_eq χ hχ hσ d e'.symm
  obtain ⟨g, rfl⟩ : ∃ g, (Collage.inclLeft (P := partMaps χ hχ)).map g = t := ⟨t, rfl⟩
  exact ((Collage.inclLeft (P := partMaps χ hχ)).map_comp _ _).symm.trans ((congrArg _
    (startNeg_comp_of_empty g fun c =>
      (lift_inputs_of_eqToHom f e e' g.chain.operation ht c).2 hpre hnot)).trans
        ((Collage.inclLeft (P := partMaps χ hχ)).map_comp _ _))

/-- **The sign becomes the sign of the modification** along a map to a part with a colour as
output, over a single input. -/
theorem startSign_comp_of_colour {ρ σ : HeckeOperation.{u}} (f : ρ ⟶ σ)
    (hρ : ρ.root = ModuleOperation.modulePosition ρ.tgt)
    (hσ : σ.root ∈ Set.range (algebraEmbedding.toFun σ.tgt))
    (hone : Subsingleton (Fin ρ.src.points.index.card)) {m : ℕ}
    (hm : ∀ a : Fin σ.src.points.index.card, (a : ℕ) = m)
    {c d : HeckeChain χ hχ} (t : c ⟶ d) (e : ((HeckeChain.toBase χ hχ).obj c).1 = ρ)
    (e' : σ = ((HeckeChain.toBase χ hχ).obj d).1) :
    startSign χ hχ c ≫ t = t ≫ colourSign χ hχ m d := by
  obtain ⟨A, rfl⟩ := exists_eq_left_of_obj_eq χ hχ hρ c e
  obtain ⟨B, rfl⟩ := LanglandsSpectral.exists_colourChain_eq χ hχ d (by
    subst e'
    exact hσ)
  subst e e'
  have : Subsingleton (Fin A.chain.operation.src.points.index.card) := hone
  exact precomp_startNeg hχ t (hasMark_of_forall B fun a _ => hm a)

variable {n : ℕ} {σ : ComposableArrows HeckeActionOperad.{u + 1} n}
  {x y : SubOperation HeckeActionOperad.toFinPtd σ} {r : x ⟶ y}

variable [CharZero k] [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))

omit [CharZero k] in
include hm in
/-- **Pulled sections are fixed**: along any transport from an operation over the module to a part
after which some modification of it has been made, what is pulled back is fixed by the sign before
all modifications. -/
theorem sectionsCentre_startHom_pullFunctor_eq_id
    (hW' : leftFibrations (CartesianMonoidalCategory.lift (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k))))
    (T : PartTransport (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) r)
    (hx : x.root = ModuleOperation.modulePosition (σ.obj x.last))
    (hy : y.root = ModuleOperation.modulePosition (σ.obj y.last))
    (hact : ∃ a : Fin (partOperation x).src.points.index.card,
      IsActingHecke (partOperation x).hom.act a ∧
        (((SubOperation.toOperation σ).map r).pre.act a).isSome)
    (m : ULift.{u + 1} ℤˣ)
    (b : PartSections (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k))
      (moduleFamilyProj k) y) :
    (sectionsCentre (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (partFibre hlift hfac x).deRham)
      (centrePoints (startHom χ hχ hlift hfac (partOperation x)))
      (lift_basePoint_centrePoints _) (centrePoints_algebra _) m).app
        ((toFibre hlift hfac (isPullback_globalChains χ hχ)
          (leftFibrations_toOperation χ hχ hlift hfac) x).obj
            ((T.pullFunctor (moduleFamilyProj k)).obj b)) = 𝟙 _ := by
  refine sectionsCentre_app_pullFunctor_eq_id hlift @hfac (isPullback_globalChains χ hχ)
    (leftFibrations_toOperation χ hχ hlift @hfac) hm hW' T
    (startHom χ hχ hlift hfac (partOperation x)) (fun m a => transport_map_signHom_eq_id
      (hn := fun φ => startSign_fibre_naturality χ hχ φ)
      ((SubOperation.toOperation σ).map r) (fun b => ?_) m a) b
  exact (startSign_comp_of_acting χ hχ ((SubOperation.toOperation σ).map r) hx hy hact _ b.2
    (transportObj (HeckeChain.toBase χ hχ) hlift _ b).2.symm
    (congrArg Prod.fst (map_transportHom (HeckeChain.toBase χ hχ) hlift _ b))).symm

/-- The map from a level to itself moves no colour to the module. -/
theorem not_isSome_act_map_self {n : ℕ} (σ : ComposableArrows HeckeActionOperad.{u + 1} n)
    {i : Fin (n + 1)} (h : i ≤ i) (a : Fin (σ.obj i).points.index.card) :
    ¬ ((σ.map (homOfLE h)).act a).isSome := by
  rw [show σ.map (homOfLE h) = 𝟙 _ from σ.map_id _]
  exact Bool.false_ne_true

/-- The leaf of an input of an output along a map of Hecke actions. -/
abbrev inputLeaf {σ : ComposableArrows HeckeActionOperad.{u + 1} 1}
    (out : Fin (HeckeActionOperad.toFinPtd.{u + 1}.obj (σ.obj 1)).card)
    (i : Fin (startPart (π := HeckeActionOperad.toFinPtd) (σ := σ) out).leaves.card) :
    SubOperation HeckeActionOperad.toFinPtd σ :=
  leafPart (π := HeckeActionOperad.toFinPtd) (ρ := σ) out i

/-- The map to it. -/
abbrev inputHom {σ : ComposableArrows HeckeActionOperad.{u + 1} 1}
    (out : Fin (HeckeActionOperad.toFinPtd.{u + 1}.obj (σ.obj 1)).card)
    (i : Fin (startPart (π := HeckeActionOperad.toFinPtd) (σ := σ) out).leaves.card) :
    startPart (π := HeckeActionOperad.toFinPtd) (σ := σ) out ⟶ inputLeaf out i :=
  leafHom (π := HeckeActionOperad.toFinPtd) (ρ := σ) out i

omit [Quasicategory (DGAlgebra k)] in
/-- The sign becomes one that negates the value at a leaf with a colour as output, when the
colour is the only input and the colours of the start are half-twisted. -/
theorem exists_negating_sign_of_colour_leaf
    {σ : ComposableArrows HeckeActionOperad.{u + 1} 1}
    {s : partPoints (globalOperations χ hχ) σ ⟶ moduleFamily k}
    (hs : IsCorrespondenceSection (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k)
      σ s)
    (hx : IsHalfTwisted
      ((globalHeckeSheaves.keepColours χ hχ).app _ ((globalHeckeSheaves χ hχ).δ 1 ⟨σ, s, hs⟩)))
    {out : Fin (HeckeActionOperad.toFinPtd.{u + 1}.obj (σ.obj 1)).card}
    (hout : out = ModuleOperation.modulePosition (σ.obj 1))
    [hone : Subsingleton (Fin (σ.obj 0).points.index.card)]
    (a₀ : Fin (σ.obj 0).points.index.card) (ha₀ : ((σ.obj 0).points.colour a₀).isHecke = true)
    (i : Fin (startPart (π := HeckeActionOperad.toFinPtd) (σ := σ) out).leaves.card)
    (hi : (inputLeaf out i).root = algebraEmbedding.toFun (σ.obj 0) a₀) :
    ∃ (ε : ∀ b : (HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.fst _ _).Fiber
          (partOperation (inputLeaf out i)), b.1 ⟶ b.1)
      (hε : ∀ b, (HeckeChain.toBase χ hχ).map (ε b) = 𝟙 _)
      (hn : ∀ {b d : (HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.fst _ _).Fiber
          (partOperation (inputLeaf out i))} (φ : b ⟶ d), ε b ≫ φ.1 = φ.1 ≫ ε d)
      (hs' : ∀ b, ε b ≫ ε b = 𝟙 _),
      (∀ b, transportHom (HeckeChain.toBase χ hχ) hlift
            ((SubOperation.toOperation σ).map (inputHom out i)) b ≫
          ε (transportObj (HeckeChain.toBase χ hχ) hlift _ b) =
        startSign χ hχ b.1 ≫ transportHom (HeckeChain.toBase χ hχ) hlift _ b) ∧
      ∀ z, Prestack.IsNegationEdge
        ((Prestack.dgPoints.algebra
          (partFibre hlift hfac (inputLeaf out i)).deRham).app _ z)
        ((fibreModules hlift hfac (isPullback_globalChains χ hχ)
          (leftFibrations_toOperation χ hχ hlift hfac) (inputLeaf out i) (s := s)).app _ z)
        ((fibreModules hlift hfac (isPullback_globalChains χ hχ)
          (leftFibrations_toOperation χ hχ hlift hfac) (inputLeaf out i) (s := s)).app _
            (signLoop hlift hfac (partOperation (inputLeaf out i)) hε hn hs' z)) := by
  subst hout
  have hra : (inputLeaf (ModuleOperation.modulePosition (σ.obj 1)) i).root ∈
      Set.range (algebraEmbedding.toFun (σ.obj 0)) := ⟨a₀, hi.symm⟩
  have hm₀ : ∃ a : Fin (σ.obj 0).points.index.card, (a : ℕ) = a₀ ∧
      ((σ.obj 0).points.colour a).isHecke = true := ⟨a₀, rfl, ha₀⟩
  refine ⟨fun b => colourSign χ hχ a₀ b.1, fun b => toBase_map_colourSign χ hχ a₀ b.1,
    fun φ => colourSign_fibre_naturality χ hχ a₀ hra hm₀ φ,
    fun b => colourSign_comp_self χ hχ a₀ b.1, fun b => ?_, ?_⟩
  · exact (startSign_comp_of_colour χ hχ ((SubOperation.toOperation σ).map (inputHom _ i)) rfl hra
      hone (fun a => congrArg Fin.val (hone.elim a a₀)) _ b.2
      (transportObj (HeckeChain.toBase χ hχ) hlift _ b).2.symm).symm
  · exact isNegationEdge_colourSignLoop χ hχ hlift @hfac
      (SimplexCategory.δ (n := 0) 1).toOrderHom s a₀ ha₀ hx
      (inputLeaf (ModuleOperation.modulePosition (σ.obj 1)) i)
      (congrArg (fun r => (⟨0, 0, 0, le_rfl, le_rfl, r⟩ :
        SubOperation HeckeActionOperad.toFinPtd σ)) hi) hra hm₀

omit [CharZero k] [Quasicategory (DGAlgebra k)] in
/-- The sign becomes one that negates the value at the leaf with the module as output when the
start is half-twisted on the curve. -/
theorem exists_negating_sign_of_module_leaf
    {σ : ComposableArrows HeckeActionOperad.{u + 1} 1}
    {s : partPoints (globalOperations χ hχ) σ ⟶ moduleFamily k}
    (hs : IsCorrespondenceSection (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k)
      σ s)
    (hx : IsHalfTwistedOnCurve χ hχ ((globalHeckeSheaves χ hχ).δ 1 ⟨σ, s, hs⟩))
    {out : Fin (HeckeActionOperad.toFinPtd.{u + 1}.obj (σ.obj 1)).card}
    (hout : out = ModuleOperation.modulePosition (σ.obj 1))
    (i : Fin (startPart (π := HeckeActionOperad.toFinPtd) (σ := σ) out).leaves.card)
    (hi : (inputLeaf out i).root = ModuleOperation.modulePosition (σ.obj 0)) :
    ∃ (ε : ∀ b : (HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.fst _ _).Fiber
          (partOperation (inputLeaf out i)), b.1 ⟶ b.1)
      (hε : ∀ b, (HeckeChain.toBase χ hχ).map (ε b) = 𝟙 _)
      (hn : ∀ {b d : (HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.fst _ _).Fiber
          (partOperation (inputLeaf out i))} (φ : b ⟶ d), ε b ≫ φ.1 = φ.1 ≫ ε d)
      (hs' : ∀ b, ε b ≫ ε b = 𝟙 _),
      (∀ b, transportHom (HeckeChain.toBase χ hχ) hlift
            ((SubOperation.toOperation σ).map (inputHom out i)) b ≫
          ε (transportObj (HeckeChain.toBase χ hχ) hlift _ b) =
        startSign χ hχ b.1 ≫ transportHom (HeckeChain.toBase χ hχ) hlift _ b) ∧
      ∀ z, Prestack.IsNegationEdge
        ((Prestack.dgPoints.algebra
          (partFibre hlift hfac (inputLeaf out i)).deRham).app _ z)
        ((fibreModules hlift hfac (isPullback_globalChains χ hχ)
          (leftFibrations_toOperation χ hχ hlift hfac) (inputLeaf out i) (s := s)).app _ z)
        ((fibreModules hlift hfac (isPullback_globalChains χ hχ)
          (leftFibrations_toOperation χ hχ hlift hfac) (inputLeaf out i) (s := s)).app _
            (signLoop hlift hfac (partOperation (inputLeaf out i)) hε hn hs' z)) := by
  subst hout
  refine ⟨fun b => (curveSign χ hχ).app b.1, fun b => toBase_map_curveSign χ hχ b.1,
    fun φ => ((curveSign χ hχ).naturality φ.1).symm,
    fun b => curveSign_comp_self χ hχ b.1, fun b => ?_, ?_⟩
  · exact (startSign_comp_of_not_acting χ hχ
      ((SubOperation.toOperation σ).map (inputHom _ i)) rfl hi
      (fun a => not_isSome_act_map_self σ le_rfl a)
      (fun a ha => not_isSome_act_map_self σ le_rfl a ha.1) _ b.2
      (transportObj (HeckeChain.toBase χ hχ) hlift _ b).2.symm
      (congrArg Prod.fst (map_transportHom (HeckeChain.toBase χ hχ) hlift _ b))).symm
  · have key := fun (x' : SubOperation HeckeActionOperad.toFinPtd
        (σ.whiskerLeft (SimplexCategory.δ (n := 0) 1).toOrderHom.monotone.functor))
      (h : x'.root = ModuleOperation.modulePosition _) =>
        isNegationEdge_partSignLoop χ hχ hlift @hfac (SimplexCategory.δ (n := 0) 1).toOrderHom s
          x' h hx
    exact key ⟨0, 0, 0, le_rfl, le_rfl,
      (inputLeaf (ModuleOperation.modulePosition (σ.obj 1)) i).root⟩ hi

/-- A position of the source of the Hecke map is the colour or the module. -/
theorem eq_colourPosition_or_eq_modulePosition (n : ℕ)
    (r : Fin (heckeObject.{u + 1} n).positions) :
    r = colourPosition.{u + 1} n ∨ r = ModuleOperation.modulePosition (heckeObject.{u + 1} n) := by
  induction r using Fin.addCases with
  | left a => exact Or.inl (congrArg (Fin.castAdd _) (Subsingleton.elim (α := Fin 1) a _))
  | right a => exact Or.inr (congrArg (Fin.natAdd _) (Subsingleton.elim (α := Fin 1) a _))

/-- The Hecke map as the last face of the stages. -/
abbrev actedChain (n : ℕ) : ComposableArrows HeckeActionOperad.{u + 1} 1 :=
  InsertionData.SingleInsertion.lastFace.{u + 1} ⋙ (unitInsertion.{u + 1} n).toBase

/-- The start of the module along the Hecke map. -/
abbrev actedStart (n : ℕ) :
    SubOperation HeckeActionOperad.toFinPtd.{u + 1} (actedChain.{u} n) :=
  startPart (π := HeckeActionOperad.toFinPtd) (unitSingle.{u + 1} n).output

/-- Both positions of the source go to the module. -/
theorem card_leaves_actedStart (n : ℕ) : (actedStart.{u} n).leaves.card = 2 := by
  refine (congrArg Finset.card (Finset.eq_univ_iff_forall.2 fun a => ?_)).trans
    ((Finset.card_univ.trans (Fintype.card_fin _)).trans rfl)
  refine SubOperation.mem_leaves.2 ?_
  change positionsMap (heckeMap n) a = _
  induction a using Fin.addCases with
  | left a =>
    obtain rfl : a = onlyColour.{u + 1} n := Subsingleton.elim (α := Fin 1) _ _
    exact positionsMap_hecke_colour.{u + 1} n
  | right i =>
    obtain rfl : i = Fin.last _ := Subsingleton.elim (α := Fin 1) _ _
    exact ModuleOperation.positionsMap_modulePosition (heckeMap n)

include hm in
/-- **The product at the start is fixed**: where the start of the Hecke map is half-twisted the
sign before all modifications fixes the product of the values of its colour and module. -/
theorem sectionsCentre_startHom_tensor_eq_id (n : ℕ)
    {v : partPoints (globalOperations χ hχ) (actedChain.{u} n) ⟶ moduleFamily k}
    (hv : IsCorrespondenceSection (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k)
      (actedChain.{u} n) v)
    (hcurve : IsHalfTwistedOnCurve χ hχ ((globalHeckeSheaves χ hχ).δ 1 ⟨_, v, hv⟩))
    (hcolour : IsHalfTwisted
      ((globalHeckeSheaves.keepColours χ hχ).app _ ((globalHeckeSheaves χ hχ).δ 1 ⟨_, v, hv⟩)))
    {ψ : FinPtd.of.{u + 1} (actedStart.{u} n).leaves.card ⟶ FinPtd.of 1}
    (hψ : ∀ i : Fin (actedStart.{u} n).leaves.card, ψ i = some (0 : Fin 1))
    (T : Colour (sectionsIndex (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (partFibre hlift hfac (actedStart.{u} n)).deRham)))
    (w : (toFibre hlift hfac (isPullback_globalChains χ hχ)
      (leftFibrations_toOperation χ hχ hlift hfac) (actedStart.{u} n)).obj
        (valueObj hv (actedStart.{u} n)) ⟶ T.1)
    (hw : IsUniversalArrow (sectionsIndex (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (partFibre hlift hfac (actedStart.{u} n)).deRham)) w)
    (hψw : (sectionsIndex (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (partFibre hlift hfac (actedStart.{u} n)).deRham)).IsHomLift ψ w) :
    (sectionsCentre (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (partFibre hlift hfac (actedStart.{u} n)).deRham)
      (centrePoints (startHom χ hχ hlift hfac (partOperation (actedStart.{u} n))))
      (lift_basePoint_centrePoints _) (centrePoints_algebra _) ⟨-1⟩).app T.1 = 𝟙 _ := by
  let out := (unitSingle.{u + 1} n).output
  have hout : out = ModuleOperation.modulePosition ((actedChain.{u} n).obj 1) := rfl
  have : Subsingleton (Fin ((actedChain.{u} n).obj 0).points.index.card) :=
    inferInstanceAs (Subsingleton (Fin 1))
  have hleaf := fun i => (eq_colourPosition_or_eq_modulePosition.{u} n
      (inputLeaf (σ := actedChain.{u} n) out i).root).elim
    (fun hi => exists_negating_sign_of_colour_leaf χ hχ hlift @hfac hv hcolour hout
      (onlyColour.{u + 1} n) rfl i hi)
    (fun hi => exists_negating_sign_of_module_leaf χ hχ hlift @hfac hv hcurve hout i hi)
  choose ε hε hn hs hf hneg using hleaf
  exact sectionsCentre_app_eq_id_of_negated_leaves hlift @hfac (isPullback_globalChains χ hχ)
    (leftFibrations_toOperation χ hχ hlift @hfac) hv hm (ULift.ext _ _ (by simp))
    (card_leaves_actedStart n) _
    (leafPart (π := HeckeActionOperad.toFinPtd) (ρ := actedChain.{u} n) out)
    (leafHom (π := HeckeActionOperad.toFinPtd) (ρ := actedChain.{u} n) out) (fun _ => rfl)
    (fun i => card_leaves_eq_one (inputLeaf (σ := actedChain.{u} n) out i) rfl)
    (leafHom_rho (π := HeckeActionOperad.toFinPtd) (ρ := actedChain.{u} n) out)
    (fun i => signHom hlift hfac (ε i) (hε i) (hn i) (hs i))
    (fun i => transport_map_signHom (hn := fun φ => startSign_fibre_naturality χ hχ φ)
      (hn' := hn i) _ (hf i)) hneg hψ T w hw hψw

end LanglandsTheory

end
