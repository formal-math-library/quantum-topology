import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.KeptChains
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.TwistKeptOnCurve

/-!
# Universal values keep half twists

Over an output that is a colour of Hecke kind some input of Hecke kind reaches each of its labels.
Changing the sign at that input is an element of the centre of the fibres of chains, trivial on
those of the other inputs and carried to the change of sign of the root over the output.  So the
end of an edge with universal values is half-twisted when its start is.

## Main results

* `LanglandsTheory.Hecke.isHalfTwisted_keepColours_end`
* `LanglandsTheory.Hecke.isHalfTwisted_end_of_isUniversalGlobalEdge`: **universal values keep half
  twists**.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad SSet LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Hecke

/-- The map from a level to itself fixes the colours. -/
theorem index_map_self {n : ℕ} {σ : ComposableArrows HeckeActionOperad.{u + 1} n} {i : Fin (n + 1)}
    (h : i ≤ i) (a : Fin (σ.obj i).points.index.card) :
    (σ.map (homOfLE h)).points.index a = some a := by
  rw [show σ.map (homOfLE h) = 𝟙 _ from σ.map_id _]
  rfl

/-- Parts of the value at colours are distinct parts. -/
theorem injective_keep_obj {n : ℕ} (σ : ComposableArrows HeckeActionOperad.{u + 1} n) :
    Function.Injective (SubOperation.keep algebraEmbedding σ).obj := by
  rintro ⟨f, l, la, _, _, r⟩ ⟨f', l', la', _, _, r'⟩ h
  obtain rfl : f = f' := congrArg SubOperation.first h
  obtain rfl : l = l' := congrArg SubOperation.level h
  obtain rfl : la = la' := congrArg SubOperation.last h
  obtain rfl : r = r' := (algebraEmbedding.strictMono _).injective
    (eq_of_heq (congr_arg_heq SubOperation.root h))
  rfl

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- The sign at a Hecke input is natural in the fibre over an operation with a colour as
output. -/
theorem colourSign_fibre_naturality {ρ : HeckeOperation.{u}} (m : ℕ)
    (hroot : ρ.root ∈ Set.range (algebraEmbedding.toFun ρ.tgt))
    (hm : ∃ a : Fin ρ.src.points.index.card, (a : ℕ) = m ∧
      (ρ.src.points.colour a).isHecke = true)
    {b d : (HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ} (φ : b ⟶ d) :
    colourSign χ hχ m b.1 ≫ φ.1 = φ.1 ≫ colourSign χ hχ m d.1 := by
  have hb : ((HeckeChain.toBase χ hχ).obj b.1).1 = ρ := b.2
  have hd : ((HeckeChain.toBase χ hχ).obj d.1).1 = ρ := d.2
  refine colourSign_naturality χ hχ φ.1 ?_ ?_ ?_
  · rw [hb]
    exact hroot
  · rw [hd]
    exact hroot
  · rw [fiber_map_fst (HeckeChain.toBase χ hχ) φ]
    have key : ∀ {ρ₁ ρ₂ : HeckeOperation.{u}} (_ : ρ₁ = ρ) (h : ρ₁ = ρ₂),
        Carries (eqToHom h) m m := by
      rintro _ _ rfl h
      obtain ⟨a, rfl, ha⟩ := hm
      exact carries_eqToHom h a ha
    exact key hb _

variable
  (hlift : ∀ (a : HeckeChain χ hχ) {d : HeckeOperationWithAlgebra k}
    (f : (HeckeChain.toBase χ hχ).obj a ⟶ d),
    ∃ (b : HeckeChain χ hχ) (φ : a ⟶ b), (HeckeChain.toBase χ hχ).IsHomLift f φ)
  (hfac : ∀ {a b c : HeckeChain χ hχ} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (HeckeChain.toBase χ hχ).obj b ⟶ (HeckeChain.toBase χ hχ).obj c),
    (HeckeChain.toBase χ hχ).map φ ≫ w = (HeckeChain.toBase χ hχ).map g →
      ∃! ξ : b ⟶ c, (HeckeChain.toBase χ hχ).map ξ = w ∧ φ ≫ ξ = g)

/-- The sign commutes with transport along a map that carries the marked input to the marked
one. -/
theorem colourSign_transportHom {ρ ρ' : HeckeOperation.{u}} (f : ρ ⟶ ρ') {m m' : ℕ}
    (hρ : ρ.root ∈ Set.range (algebraEmbedding.toFun ρ.tgt))
    (hρ' : ρ'.root ∈ Set.range (algebraEmbedding.toFun ρ'.tgt)) (hf : Carries f m m')
    (b : (HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ) :
    transportHom (HeckeChain.toBase χ hχ) hlift f b ≫
        colourSign χ hχ m' (transportObj (HeckeChain.toBase χ hχ) hlift f b).1 =
      colourSign χ hχ m b.1 ≫ transportHom (HeckeChain.toBase χ hχ) hlift f b := by
  refine (colourSign_naturality χ hχ _ ?_ ?_ ?_).symm
  · rw [show ((HeckeChain.toBase χ hχ).obj b.1).1 = ρ from b.2]
    exact hρ
  · rw [show ((HeckeChain.toBase χ hχ).obj
      (transportObj (HeckeChain.toBase χ hχ) hlift f b).1).1 = ρ' from (transportObj _ hlift f b).2]
    exact hρ'
  · rw [map_transportHom]
    exact (carries_eqToHom_comp _ f _ m m').2 hf

/-- The loops of the sign at a Hecke input lie in the fibre of a part over a colour. -/
abbrev colourSignLoop {n : ℕ} {σ : ComposableArrows HeckeActionOperad.{u + 1} n}
    (x : SubOperation HeckeActionOperad.toFinPtd σ) (m : ℕ)
    (hroot : x.root ∈ Set.range (algebraEmbedding.toFun (σ.obj x.last)))
    (hm : ∃ a : Fin (σ.obj x.first).points.index.card, (a : ℕ) = m ∧
      ((σ.obj x.first).points.colour a).isHecke = true) :=
  signLoop hlift hfac (ε := fun b => colourSign χ hχ m b.1) (partOperation x)
    (fun b => toBase_map_colourSign χ hχ m b.1)
    (fun φ => colourSign_fibre_naturality χ hχ m hroot hm φ)
    (fun b => colourSign_comp_self χ hχ m b.1)

variable [CharZero k]

/-- The points over the parts of the value at colours among the points over the parts. -/
abbrev colourPartPoints {n : ℕ} (σ : ComposableArrows HeckeActionOperad.{u + 1} n) :
    partPoints (localOperations k H X) (σ ⋙ algebraPart) ⟶
      partPoints (globalOperations χ hχ) σ :=
  partPoints.keep algebraEmbedding (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ) σ

/-- They keep the dg algebras. -/
theorem colourPartPoints_dgAlgebra {n : ℕ} (σ : ComposableArrows HeckeActionOperad.{u + 1} n) :
    colourPartPoints χ hχ σ ≫ pullback.snd _ _ ≫
        pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k) =
      pullback.snd _ _ ≫ pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k) := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (partPoints.keep_snd _ _ _ σ)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)))
  exact pullback.lift_snd_assoc _ _ _ _

/-- Negation on the value at colours is negation at the points it comes from. -/
theorem isNegationEdge_keep_iff {n : ℕ} (σ : ComposableArrows HeckeActionOperad.{u + 1} n)
    (t : partPoints (globalOperations χ hχ) σ ⟶ moduleFamily k)
    (bp : (partPoints (localOperations k H X) (σ ⋙ algebraPart)) _⦋1⦌) :
    Prestack.IsNegationEdge
        ((pullback.snd _ (localOperations k H X) ≫
          pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _
            ((partPoints (localOperations k H X) (σ ⋙ algebraPart)).δ 1 bp))
        ((colourPartPoints χ hχ σ ≫ t).app _
          ((partPoints (localOperations k H X) (σ ⋙ algebraPart)).δ 1 bp))
        ((colourPartPoints χ hχ σ ≫ t).app _ bp) ↔
      Prestack.IsNegationEdge
        ((pullback.snd _ (globalOperations χ hχ) ≫
          pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _
            ((partPoints (globalOperations χ hχ) σ).δ 1 ((colourPartPoints χ hχ σ).app _ bp)))
        (t.app _ ((partPoints (globalOperations χ hχ) σ).δ 1 ((colourPartPoints χ hχ σ).app _ bp)))
        (t.app _ ((colourPartPoints χ hχ σ).app _ bp)) := by
  rw [← colourPartPoints_dgAlgebra χ hχ σ, ← SSet.δ_naturality_apply]
  rfl

/-- The operation of the kept point under a point over the parts of the value at colours. -/
theorem operation_toKept {n : ℕ} (σ : ComposableArrows HeckeActionOperad.{u + 1} n)
    (bp : (partPoints (localOperations k H X) (σ ⋙ algebraPart)) _⦋1⦌)
    (x : SubOperation FactorisationOperad.toFinPtd (σ ⋙ algebraPart))
    (h : (pullback.fst _ (localOperations k H X)).app _ bp =
      (nerve (SubOperation FactorisationOperad.toFinPtd (σ ⋙ algebraPart))).σ 0
        (nerveEquiv.symm x)) :
    keptLocalPoints.operation.app _ ((partPoints.toKept algebraEmbedding σ).app _ bp) =
      (nerve ColourOperation.{u + 1}).σ 0
        (nerveEquiv.symm ((SubOperation.toKeptOperation algebraEmbedding σ).obj x)) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (show partPoints.toKept algebraEmbedding σ
    ≫ keptLocalPoints.operation (k := k) (H := H) (X := X) = pullback.fst _ _ ≫
      nerveMap (SubOperation.toKeptOperation algebraEmbedding σ) from pullback.lift_fst _ _ _)
      (op ⦋1⦌)) bp).trans ?_
  refine (congrArg ((nerveMap (SubOperation.toKeptOperation algebraEmbedding σ)).app _) h).trans ?_
  exact (SSet.σ_naturality_apply _ 0 _).trans
    (congrArg ((nerve ColourOperation.{u + 1}).σ 0) (ComposableArrows.ext₀ rfl))

include hlift hfac in
/-- The half twist of an object of a face negates the sign at a colour of Hecke kind. -/
theorem isNegationEdge_colourSignLoop {n : ℕ}
    {σ : ComposableArrows HeckeActionOperad.{u + 1} n} (τ : Fin 1 →o Fin (n + 1))
    (s : partPoints (globalOperations χ hχ) σ ⟶ moduleFamily k)
    (b : Fin ((σ.whiskerLeft τ.monotone.functor).obj 0).points.index.card)
    (hb : (((σ.whiskerLeft τ.monotone.functor).obj 0).points.colour b).isHecke = true)
    (hx : ∀ bp : (partPoints (localOperations k H X)
        (σ.whiskerLeft τ.monotone.functor ⋙ algebraPart)) _⦋1⦌,
      (pullback.fst _ (localOperations k H X)).app _ bp =
          (nerve (SubOperation FactorisationOperad.toFinPtd _)).σ 0 ((nerve (SubOperation
            FactorisationOperad.toFinPtd _)).δ 1
              ((pullback.fst _ (localOperations k H X)).app _ bp)) →
        IsNegationLoop ((pullback.snd _ (localOperations k H X)).app _ bp) →
          Prestack.IsNegationEdge
            ((pullback.snd _ (localOperations k H X) ≫
              pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _
                ((partPoints (localOperations k H X) _).δ 1 bp))
            ((colourPartPoints χ hχ _ ≫ partPoints.restrict (globalOperations χ hχ) σ τ ≫ s).app _
                ((partPoints (localOperations k H X) _).δ 1 bp))
            ((colourPartPoints χ hχ _ ≫ partPoints.restrict (globalOperations χ hχ) σ τ ≫ s).app _
              bp))
    (x : SubOperation HeckeActionOperad.toFinPtd σ)
    (hxb : x = (SubOperation.restrict σ τ).obj
      ((SubOperation.keep algebraEmbedding (σ.whiskerLeft τ.monotone.functor)).obj
        ⟨0, 0, 0, le_rfl, le_rfl, b⟩))
    (hroot : x.root ∈ Set.range (algebraEmbedding.toFun (σ.obj x.last)))
    (hm : ∃ a : Fin (σ.obj x.first).points.index.card, (a : ℕ) = b ∧
      ((σ.obj x.first).points.colour a).isHecke = true)
    (v : (Prestack.dgPoints (partFibre hlift hfac x).deRham : SSet.{u + 1}) _⦋0⦌) :
    Prestack.IsNegationEdge
      ((Prestack.dgPoints.algebra (partFibre hlift hfac x).deRham).app _ v)
      ((fibreModules hlift hfac (isPullback_globalChains χ hχ) (leftFibrations_toOperation χ hχ hlift
        hfac) x (s := s)).app _ v)
      ((fibreModules hlift hfac (isPullback_globalChains χ hχ) (leftFibrations_toOperation χ hχ hlift
        hfac) x (s := s)).app _ (colourSignLoop χ hχ hlift hfac x b hroot hm v)) := by
  subst hxb
  let σ₀ := σ.whiskerLeft τ.monotone.functor
  let y : SubOperation FactorisationOperad.toFinPtd (σ₀ ⋙ algebraPart) :=
    ⟨0, 0, 0, le_rfl, le_rfl, b⟩
  obtain ⟨e₂, hq₂, hr₂⟩ := exists_constantPart_edge (ω := globalOperations χ hχ)
    (x := (SubOperation.keep algebraEmbedding σ₀).obj y)
    ((fibreSpaceIso hlift hfac (isPullback_globalChains χ hχ) (leftFibrations_toOperation χ hχ hlift
      @hfac) _).hom.app _ (colourSignLoop χ hχ hlift hfac _ b hroot hm v))
  have hparts : ∀ z : SubOperation HeckeActionOperad.toFinPtd σ₀,
      z = (SubOperation.keep algebraEmbedding σ₀).obj y →
        z.root ∈ Set.range (algebraEmbedding.toFun (σ₀.obj z.last)) := by
    rintro _ rfl
    exact ⟨b, rfl⟩
  obtain ⟨bp, hbp⟩ := mem_range_keep_of_root_mem χ hχ σ₀ e₂
    fun i => hparts _ (congrArg (fun F : ComposableArrows _ 1 => F.obj i) hq₂)
  have hq : (pullback.fst _ (localOperations k H X)).app _ bp =
      (nerve (SubOperation FactorisationOperad.toFinPtd (σ₀ ⋙ algebraPart))).σ 0
        (nerveEquiv.symm y) := by
    have : (SubOperation.keep algebraEmbedding σ₀).Faithful :=
      ⟨fun _ => Subsingleton.elim (α := SubOperation.Hom _ _) _ _⟩
    refine nerveMap_app_injective _ (injective_keep_obj σ₀) (op ⦋1⦌) ?_
    refine ((ConcreteCategory.congr_hom (NatTrans.congr_app (partPoints.keep_fst algebraEmbedding
      (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ) σ₀) (op ⦋1⦌)) bp).symm.trans
        ((congrArg ((pullback.fst _ (globalOperations χ hχ)).app _) hbp).trans hq₂)).trans ?_
    exact (congrArg _ (ComposableArrows.ext₀ rfl)).trans
      (SSet.σ_naturality_apply (nerveMap (SubOperation.keep algebraEmbedding σ₀)) 0
        (nerveEquiv.symm y)).symm
  let w := (partPoints.toKept algebraEmbedding σ₀).app _ bp
  have hw : keptLocalPoints.point.app _ w = (pullback.snd _ (localOperations k H X)).app _ bp :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (show partPoints.toKept algebraEmbedding σ₀ ≫
      keptLocalPoints.point (k := k) (H := H) (X := X) = pullback.snd _ _ from
        pullback.lift_snd _ _ _) (op ⦋1⦌)) bp
  have hwg : (keptColourDgPoints χ hχ).app _ w =
      (pullback.snd _ (globalOperations χ hχ)).app _ e₂ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (partPoints.keep_snd algebraEmbedding
      (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ) σ₀) (op ⦋1⦌)) bp).symm.trans
        (congrArg ((pullback.snd _ (globalOperations χ hχ)).app _) hbp)
  have hRw : keptLocalPoints.dgAlgebra.app _ w = (DGAlgebra k).σ 0 v.1.2 := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (show keptColourDgPoints χ hχ ≫
      pullback.snd _ _ = keptLocalPoints.dgAlgebra from pullback.lift_snd _ _ _) (op ⦋1⦌))
        w).symm.trans ?_
    exact (congrArg _ (hwg.trans hr₂)).trans (signLoop_algebra hlift @hfac _ _ _
      (fun c => toBase_map_colourSign χ hχ b c.1)
      (fun φ => colourSign_fibre_naturality χ hχ b hroot hm φ)
      (fun c => colourSign_comp_self χ hχ b c.1) v)
  have key := (isNegationEdge_keep_iff χ hχ σ₀ (partPoints.restrict _ σ τ ≫ s) bp).1
    (hx bp (eq_σ_δ_of_eq_σ hq) (hw ▸ isNegationLoop_of_toChains χ hχ w
      (operation_toKept σ₀ bp y hq) (m := (b : ℕ))
      (fun a ha => congrArg Fin.val
        (Option.some_injective _ ((index_map_self _ a).symm.trans ha)))
      ⟨σ₀.obj 0, b, congrArg (fun g => (⟨_, _, g, b⟩ : ColourOperation.{u + 1})) (σ₀.map_id 0), hb⟩
      (eq_σ_δ_of_eq_σ hRw) (v.1.1.1.1.obj 0).1
      ((congrArg _ (congrArg _ (hwg.trans hr₂))).trans
        (signLoop_chains hlift @hfac _ _ _ (fun c => toBase_map_colourSign χ hχ b c.1)
          (fun φ => colourSign_fibre_naturality χ hχ b hroot hm φ)
          (fun c => colourSign_comp_self χ hχ b c.1) v))))
  refine (isNegationEdge_restrict_iff hlift @hfac (isPullback_globalChains χ hχ)
    (leftFibrations_toOperation χ hχ hlift @hfac) τ s _
    (εx := fun c => colourSign χ hχ b c.1) (fun c => toBase_map_colourSign χ hχ b c.1)
    (fun φ => colourSign_fibre_naturality χ hχ b hroot hm φ)
    (fun c => colourSign_comp_self χ hχ b c.1) e₂ v (restrict_eq_partPoint e₂ _ hq₂ hr₂)).1 ?_
  rw [hbp] at key
  exact key

include hlift hfac in
/-- **Universal values keep the half twist at the colours.** -/
theorem isHalfTwisted_keepColours_end (e : (globalHeckeSheaves χ hχ) _⦋1⦌)
    (he : IsUniversalGlobalEdge χ hχ e)
    (hx : IsHalfTwisted
      ((globalHeckeSheaves.keepColours χ hχ).app _ ((globalHeckeSheaves χ hχ).δ 1 e))) :
    IsHalfTwisted
      ((globalHeckeSheaves.keepColours χ hχ).app _ ((globalHeckeSheaves χ hχ).δ 0 e)) := by
  have hc := isPullback_globalChains χ hχ
  have hW := leftFibrations_toOperation χ hχ hlift @hfac
  have hW' := leftFibrations_globalOperations χ hχ (leftFibrations_toBase χ hχ hlift @hfac)
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  intro bp hq hloop
  let σ : ComposableArrows HeckeActionOperad.{u + 1} 1 := e.1
  let σ₀ := σ.whiskerLeft (SimplexCategory.δ (n := 0) 0).toOrderHom.monotone.functor
  obtain ⟨x', hx'⟩ : ∃ x', (pullback.fst _ (localOperations k H X)).app _ bp =
      (nerve (SubOperation FactorisationOperad.toFinPtd (σ₀ ⋙ algebraPart))).σ 0
        (nerveEquiv.symm x') :=
    ⟨_, hq.trans (congrArg ((nerve _).σ 0) (ComposableArrows.ext₀ rfl))⟩
  obtain ⟨f, l, la, h₁, h₂, b⟩ := x'
  obtain rfl : f = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : la = 0 := Subsingleton.elim (α := Fin 1) _ _
  let y : SubOperation FactorisationOperad.toFinPtd (σ₀ ⋙ algebraPart) :=
    ⟨0, 0, 0, le_rfl, le_rfl, b⟩
  let out : Fin (HeckeActionOperad.toFinPtd.obj (σ.obj 1)).card := algebraEmbedding.toFun _ b
  -- the colour is of Hecke kind
  have hb : ((σ.obj 1).points.colour b).isHecke = true := by
    obtain ⟨-, -, A, g, hg, hA⟩ := hloop
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := reducedChains (k := k)) (g := nerveMap (RootedChainPoint.toBase k H X))) (op ⦋1⦌))
        ((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _
          ((pullback.snd _ (localOperations k H X)).app _ bp))
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := nerveMap (SubOperation.toOperation (σ₀ ⋙ algebraPart)))
      (g := localOperations k H X)) (op ⦋1⦌)) bp
    have hop : A.chain.operation = (SubOperation.toOperation (σ₀ ⋙ algebraPart)).obj y :=
      (((congrArg (fun F : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) 1 =>
        ((RootedChainPoint.toBase k H X).obj (F.obj 0)).1) hA).symm.trans
          (congrArg (fun F : ComposableArrows (OperationWithAlgebra k) 1 => (F.obj 0).1) h₁).symm
            ).trans
        (congrArg (fun F : ComposableArrows FactorisationOperation.{u + 1} 1 => F.obj 0) h₂).symm
          ).trans (congrArg (SubOperation.toOperation (σ₀ ⋙ algebraPart)).obj
            (congrArg (fun F : ComposableArrows _ 1 => F.obj 0) hx'))
    obtain ⟨D⟩ := hg.1
    exact (congrArg (fun o => (FactorisationOperation.colour o).isHecke) hop).symm.trans D.isHecke
  -- its Hecke input
  obtain ⟨a₀, ha₀, -, hak, -⟩ :=
    (σ.map (homOfLE (Fin.zero_le (1 : Fin 2)))).points.exists_eq_label b hb 0
  obtain ⟨j, hj⟩ : ∃ j, (startPart (π := HeckeActionOperad.toFinPtd) out).leaves.orderEmbOfFin
      rfl j = algebraEmbedding.toFun _ a₀ := by
    have hmem : algebraEmbedding.toFun _ a₀ ∈
        (startPart (π := HeckeActionOperad.toFinPtd) out).leaves :=
      SubOperation.mem_leaves.2 ((algebraEmbedding.map_eq_some _ _ _).2 ⟨a₀, rfl, ha₀⟩)
    exact ⟨((startPart (π := HeckeActionOperad.toFinPtd) out).leaves.orderIsoOfFin rfl).symm
      ⟨_, hmem⟩, congrArg Subtype.val
        (((startPart (π := HeckeActionOperad.toFinPtd) out).leaves.orderIsoOfFin
          rfl).apply_symm_apply ⟨_, hmem⟩)⟩
  have hleaf : ∀ i, (leafPart out i).root ∈ Set.range (algebraEmbedding.toFun (σ.obj 0)) :=
    fun i => by
      obtain ⟨a, ha, -⟩ := (algebraEmbedding.map_eq_some _ _ _).1
        ((SubOperation.mem_leaves (x := startPart (π := HeckeActionOperad.toFinPtd) out)).1
          (Finset.orderEmbOfFin_mem _ rfl i))
      exact ⟨a, ha⟩
  have hm₀ : ∃ a : Fin (σ.obj 0).points.index.card, (a : ℕ) = a₀ ∧
      ((σ.obj 0).points.colour a).isHecke = true := ⟨a₀, rfl, hak⟩
  -- the half twist at the input
  have hneg := isNegationEdge_colourSignLoop χ hχ hlift @hfac
    (SimplexCategory.δ (n := 0) 1).toOrderHom e.2.1 a₀ hak hx (leafPart out j)
    (congrArg (fun r => (⟨0, 0, 0, le_rfl, le_rfl, r⟩ :
      SubOperation HeckeActionOperad.toFinPtd σ)) hj) (hleaf j) hm₀
  -- the loop at the end
  have hy : (pullback.fst _ (globalOperations χ hχ)).app _ ((colourPartPoints χ hχ σ₀).app _ bp) =
      (nerve (SubOperation HeckeActionOperad.toFinPtd σ₀)).σ 0
        (nerveEquiv.symm ((SubOperation.keep algebraEmbedding σ₀).obj y)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (partPoints.keep_fst algebraEmbedding
      (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ) σ₀) (op ⦋1⦌)) bp).trans
        ((congrArg ((nerveMap (SubOperation.keep algebraEmbedding σ₀)).app _) hx').trans
          ((SSet.σ_naturality_apply (nerveMap (SubOperation.keep algebraEmbedding σ₀)) 0
            (nerveEquiv.symm y)).trans (congrArg _ (ComposableArrows.ext₀ rfl))))
  obtain ⟨e₁, he₁⟩ := exists_partSpace_edge (σ := σ)
    (τ := (SimplexCategory.δ (n := 0) 0).toOrderHom) _ hy
  let w := (partPoints.toKept algebraEmbedding σ₀).app _ bp
  have hw : keptLocalPoints.point.app _ w = (pullback.snd _ (localOperations k H X)).app _ bp :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (show partPoints.toKept algebraEmbedding σ₀ ≫
      keptLocalPoints.point (k := k) (H := H) (X := X) = pullback.snd _ _ from
        pullback.lift_snd _ _ _) (op ⦋1⦌)) bp
  have hwg : (keptColourDgPoints χ hχ).app _ w = (pullback.snd _ (globalOperations χ hχ)).app _ e₁ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (partPoints.keep_snd algebraEmbedding
      (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ) σ₀) (op ⦋1⦌)) bp).symm.trans
        he₁
  obtain ⟨c₀, hc₀⟩ := exists_toChains_eq_colourSign χ hχ w (operation_toKept σ₀ bp y hx')
    (m := (b : ℕ))
    (fun a ha => congrArg Fin.val (Option.some_injective _ ((index_map_self _ a).symm.trans ha)))
    (hw.symm ▸ hloop)
  have hR : (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _
      ((dgPointUnder _).app _ e₁) =
      (DGAlgebra k).σ 0 ((DGAlgebra k).δ 1
        ((pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _
          ((dgPointUnder _).app _ e₁))) := by
    have h : (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _
        ((dgPointUnder _).app _ e₁) = _ :=
      (congrArg _ he₁).symm.trans (ConcreteCategory.congr_hom
        (NatTrans.congr_app (colourPartPoints_dgAlgebra χ hχ σ₀) (op ⦋1⦌)) bp)
    rw [h]
    exact hloop.2.1
  have hrx : (startPart (π := HeckeActionOperad.toFinPtd) out).root ∈
      Set.range (algebraEmbedding.toFun (σ.obj 1)) := ⟨b, rfl⟩
  have hry : (endPart (π := HeckeActionOperad.toFinPtd) out).root ∈
      Set.range (algebraEmbedding.toFun (σ.obj 1)) := ⟨b, rfl⟩
  have hym : ∃ a : Fin (σ.obj 1).points.index.card, (a : ℕ) = b ∧
      ((σ.obj 1).points.colour a).isHecke = true := ⟨b, rfl, hb⟩
  obtain ⟨v, hv⟩ := exists_signLoop_eq hlift @hfac hc hW (partOperation (endPart out))
    (ε := fun c => colourSign χ hχ b c.1) (fun c => toBase_map_colourSign χ hχ b c.1)
    (fun φ => colourSign_fibre_naturality χ hχ b hry hym φ)
    (fun c => colourSign_comp_self χ hχ b c.1)
    e₁ hR c₀ (colourSign χ hχ b c₀) (hwg ▸ hc₀) (fun c h => by
      obtain ⟨c, hc⟩ := c
      change c = _ at h
      subst h
      simp)
  refine (isNegationEdge_keep_iff χ hχ σ₀ _ bp).2 ?_
  refine (isNegationEdge_restrict_iff hlift @hfac hc hW (SimplexCategory.δ (n := 0) 0).toOrderHom
    e.2.1 (endPart out) (εx := fun c => colourSign χ hχ b c.1) _ _ _ _ v
    ((restrict_eq_partPoint _ e₁ hy he₁).trans (congrArg _ hv.symm))).2 ?_
  refine isNegationEdge_endPart hlift @hfac hc hW hm hW' e.2.2 out (he out)
    (fun c => colourSign χ hχ a₀ c.1) (fun c => toBase_map_colourSign χ hχ a₀ c.1)
    (fun φ => colourSign_fibre_naturality χ hχ a₀ hrx hm₀ φ)
    (fun c => colourSign_comp_self χ hχ a₀ c.1)
    (fun c => colourSign χ hχ b c.1) (fun c => toBase_map_colourSign χ hχ b c.1)
    (fun φ => colourSign_fibre_naturality χ hχ b hry hym φ)
    (fun c => colourSign_comp_self χ hχ b c.1)
    (colourSign_transportHom χ hχ hlift _ hrx hry ⟨a₀, b, rfl, rfl, hak, ha₀⟩) j
    (fun c => colourSign χ hχ a₀ c.1) (fun c => toBase_map_colourSign χ hχ a₀ c.1)
    (fun φ => colourSign_fibre_naturality χ hχ a₀ (hleaf j) hm₀ φ)
    (fun c => colourSign_comp_self χ hχ a₀ c.1)
    (colourSign_transportHom χ hχ hlift _ hrx (hleaf j)
      ⟨a₀, a₀, rfl, rfl, hak, index_map_self _ a₀⟩) hneg (fun i hi c => ?_) v
  refine Eq.trans ?_ (colourSign_transportHom χ hχ hlift _ hrx (hleaf i)
    ⟨a₀, a₀, rfl, rfl, hak, index_map_self _ a₀⟩ c)
  refine (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (colourSign_eq_id χ hχ _ _ ?_).symm)
  intro ρ b' hb' a ha hab
  have key : ∀ ρ : HeckeOperation.{u}, ρ = partOperation (leafPart out i) →
      ∀ b', algebraEmbedding.toFun ρ.tgt b' = ρ.root →
        ∀ a : Fin ρ.src.points.index.card, (a : ℕ) = a₀ →
          ρ.hom.points.index a = some b' → False := by
    rintro _ rfl b' hb' a ha hab
    obtain rfl : a = a₀ := Fin.ext ha
    obtain rfl : a = b' := Option.some_injective _ ((index_map_self _ a).symm.trans hab)
    exact hi ((Finset.orderEmbOfFin _ rfl).injective (hb'.symm.trans hj.symm))
  exact key ρ (transportObj _ hlift _ c).2 b' hb' a ha hab

/-- **Universal values keep half twists.** -/
theorem isHalfTwisted_end_of_isUniversalGlobalEdge
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (e : (globalHeckeSheaves χ hχ) _⦋1⦌) (he : IsUniversalGlobalEdge χ hχ e)
    (hx : IsHalfTwistedOnCurve χ hχ ((globalHeckeSheaves χ hχ).δ 1 e) ∧
      IsHalfTwisted
        ((globalHeckeSheaves.keepColours χ hχ).app _ ((globalHeckeSheaves χ hχ).δ 1 e))) :
    IsHalfTwistedOnCurve χ hχ ((globalHeckeSheaves χ hχ).δ 0 e) ∧
      IsHalfTwisted
        ((globalHeckeSheaves.keepColours χ hχ).app _ ((globalHeckeSheaves χ hχ).δ 0 e)) :=
  ⟨isHalfTwistedOnCurve_end χ hχ (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) e he hx.1,
    isHalfTwisted_keepColours_end χ hχ (exists_isHomLift_of_leftFibrations hG)
      (existsUnique_factor_of_leftFibrations hG) e he hx.2⟩

end LanglandsTheory.Hecke

end
