import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ColourPullback
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.StepChanges
import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.CompositeHoms
import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.KeptLifts

/-!
# Morphisms into chains at a changed position under the module

In the square of operations at a position under the module of a composite, suppose that objects
correspond along the pushes at all other positions under the module.  Then compatible morphisms
into the two sides of a chain over the composite come from exactly one morphism into it: the parts
at the other positions are those lifted along the pushes, and a chain with roots over a composite
receives one morphism from compatible morphisms to all parts.

## Main results

* `LanglandsTheory.Hecke.crossChain_eq_of_not_isHecke`: maps to colours that are not Hecke.
* `LanglandsTheory.Hecke.existsUnique_hom_of_moduleSquare`: the unique morphism.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry
open ClassicalLanglands LanglandsStatement LanglandsStatement.HeckeActionOperad LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}

section Outputs

variable [IsProper X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) {R : CommAlgCat.{u} k}

/-- **Maps from the curve to a colour that is not Hecke are determined by the maps of operations
and algebras**: it has no nodes and no runs. -/
theorem crossChain_eq_of_not_isHecke {A : RootedGlobalChain.{u, u + 1} L}
    {B : RootedColourChain.{u, u + 1} k H X}
    (hB : ¬ (B.operation.tgt.points.colour B.operation.root).isHecke = true)
    {f g : RootedCrossChain χ A B} (ho : f.chain.operation = g.chain.operation)
    (hm : f.chain.map = g.chain.map) : f = g := by
  have key : ¬ (FactorisationOperation.colour B.colourChain.chain.operation).isHecke = true := by
    rw [show B.colourChain.chain.operation = _ from B.operation_eq]
    exact hB
  refine RootedCrossChain.ext' (CrossChain.ext' ho hm (fun n => absurd n.isHecke key)
    fun n => absurd n.isHecke key) fun D _ _ _ => ?_
  obtain ⟨a, ha⟩ := D.nonempty
  obtain ⟨hk, hab⟩ := D.subset_heckeInputs ha
  exact absurd (B.colourChain.chain.operation.hom.hecke_of_meets hab hk) key

/-- A chain over an operation with the module as output is one on the curve. -/
theorem exists_eq_module {ρ : ModuleOperation.{u + 1}} {c : HeckeChain χ hχ}
    (h : (HeckeChain.toBase χ hχ).obj c = (ρ.toOperationObj, R)) :
    ∃ A : RootedGlobalChain.{u, u + 1} L, A.chain.operation = ρ ∧ A.chain.algebra = R ∧
      c = Collage.inclLeft.obj A := by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  rcases c with A | B | s
  · refine ⟨A, ?_, h₂, rfl⟩
    have h' : A.chain.operation.toOperationObj = ρ.toOperationObj := h₁
    revert h'
    generalize A.chain.operation = τ
    intro h'
    obtain ⟨τ₁, τ₂, τ₃⟩ := τ
    obtain ⟨ρ₁, ρ₂, ρ₃⟩ := ρ
    simp only [ModuleOperation.toOperationObj] at h'
    cases h'
    rfl
  · exact ((isEmpty_colour_to_module B.operation ρ).false (eqToHom h₁)).elim
  · exact ((isEmpty_scalar_to_module s.1 ρ).false (eqToHom h₁)).elim

/-- A morphism of chains on the curve over a map of operations and an algebra. -/
theorem moduleHom_of_isHomLift {A B : RootedGlobalChain.{u, u + 1} L}
    {ρ σ : ModuleOperation.{u + 1}} (hA : A.chain.operation = ρ) (hB : B.chain.operation = σ)
    (o : ρ ⟶ σ) (m : A ⟶ B)
    (hm : (HeckeChain.toBase χ hχ).IsHomLift
      (Prod.mkHom (o : ρ.toOperationObj ⟶ σ.toOperationObj) (𝟙 R))
      ((Collage.inclLeft : _ ⥤ HeckeChain χ hχ).map m)) :
    m.chain.operation = eqToHom hA ≫ o ≫ eqToHom hB.symm ∧ IsIso m.chain.map := by
  have e := @IsHomLift.fac' _ _ _ _ (HeckeChain.toBase χ hχ) _ _ _ _ _ _ hm
  refine ⟨?_, ?_⟩
  · subst hA hB
    exact (congrArg Prod.fst e).trans (by simp; exact Category.id_comp _)
  · rw [show m.chain.map = _ from congrArg Prod.snd e]
    simp
    infer_instance

/-- A map from the curve to discs over a map of operations and an algebra. -/
theorem crossHom_of_isHomLift {A : RootedGlobalChain.{u, u + 1} L}
    {B : RootedColourChain.{u, u + 1} k H X} {ρ : ModuleOperation.{u + 1}}
    {τ : ColourOperation.{u + 1}} (hA : A.chain.operation = ρ) (hB : B.operation = τ)
    (o : CrossMap ρ τ) (x : RootedCrossChain χ A B)
    (hx : (HeckeChain.toBase χ hχ).IsHomLift
      (Prod.mkHom (o : ρ.toOperationObj ⟶ τ.whole) (𝟙 R))
      (show Collage.inclLeft.obj A ⟶ (colourPartInclusion χ hχ).obj B from x)) :
    x.chain.operation = (o.precomp (eqToHom hA)).postcomp (eqToHom hB.symm) ∧
      IsIso x.chain.map := by
  have e := @IsHomLift.fac' _ _ _ _ (HeckeChain.toBase χ hχ) _ _ _ _ _ _ hx
  refine ⟨?_, ?_⟩
  · subst hA hB
    exact (congrArg Prod.fst e).trans
      (by
        simp
        exact congrArg (𝟙 (A.chain.operation.toOperationObj) ≫ ·)
          (Category.comp_id (obj := Operation toFinPtd.{u + 1}) o).symm)
  · rw [show x.chain.map = _ from congrArg Prod.snd e]
    simp
    infer_instance

/-- A morphism of chains on discs over a map of operations and an algebra. -/
theorem colourHom_of_isHomLift {B B' : RootedColourChain.{u, u + 1} k H X}
    {τ τ' : ColourOperation.{u + 1}} (hB : B.operation = τ) (hB' : B'.operation = τ')
    (g : τ ⟶ τ') (m : B ⟶ B')
    (hm : (HeckeChain.toBase χ hχ).IsHomLift
      (Prod.mkHom ((KeptOperation.toWhole algebraEmbedding).map g) (𝟙 R))
      ((colourPartInclusion χ hχ).map m)) :
    m.operation = eqToHom hB ≫ g ≫ eqToHom hB'.symm ∧
      IsIso (ChainPoint.Hom.map (ColourChain.Hom.chain (RootedColourChain.Hom.colourChain m))) := by
  refine ⟨?_, ?_⟩
  · subst hB hB'
    exact ((isHomLift_point χ hχ (hP := B.operation_eq) (hQ := B'.operation_eq) g m hm).1).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  · have e := @IsHomLift.fac' _ _ _ _ (HeckeChain.toBase χ hχ) _ _ _ _ _ _ hm
    rw [show ChainPoint.Hom.map (ColourChain.Hom.chain (RootedColourChain.Hom.colourChain m)) = _
      from congrArg Prod.snd e]
    simp
    infer_instance

end Outputs

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  {a b z : HeckeActionOperad.{u + 1}} {h : a ⟶ b} {g : b ⟶ z}
  {d : Fin (toFinPtd.obj b).card}

/-- **At a position under the module compatible morphisms into the two sides of a chain over the
composite come from one morphism into it**, when objects correspond along the pushes at the other
positions under the module. -/
theorem existsUnique_hom_of_moduleSquare
    (hkept : ∀ d', positionMap toFinPtd g d' = some (ModuleOperation.modulePosition z) → d' ≠ d →
      ∀ q : (⟨a, b, h, d'⟩ : Operation toFinPtd.{u + 1}) ⟶ ⟨b, b, 𝟙 b, d'⟩,
        q.pre = h → q.post = 𝟙 b → ObjectsCorrespond χ hχ hG q)
    (e : (⟨a, z, h ≫ g, ModuleOperation.modulePosition z⟩ : Operation toFinPtd.{u + 1}) ⟶
      ⟨b, z, g, ModuleOperation.modulePosition z⟩)
    (f : (⟨a, z, h ≫ g, ModuleOperation.modulePosition z⟩ : Operation toFinPtd.{u + 1}) ⟶
      ⟨a, b, h, d⟩)
    (e' : (⟨a, b, h, d⟩ : Operation toFinPtd.{u + 1}) ⟶ ⟨b, b, 𝟙 b, d⟩)
    (f' : (⟨b, z, g, ModuleOperation.modulePosition z⟩ : Operation toFinPtd.{u + 1}) ⟶
      ⟨b, b, 𝟙 b, d⟩)
    (he₁ : e.pre = h) (he₂ : e.post = 𝟙 z) (hf₁ : f.pre = 𝟙 a) (hf₂ : f.post = g)
    (he₁' : e'.pre = h) (he₂' : e'.post = 𝟙 b) (hf₁' : f'.pre = 𝟙 b) (hf₂' : f'.post = g)
    {R : CommAlgCat.{u} k} (hR : IsReduced R) {A A' U Y V : HeckeChain χ hχ}
    (φu : A' ⟶ U) (φy : A' ⟶ Y) (ψu : U ⟶ V) (ψy : Y ⟶ V) (m : A ⟶ U) (n : A ⟶ Y)
    (hφu : (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom f (𝟙 R)) φu)
    (hφy : (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom e (𝟙 R)) φy)
    (hψu : (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom e' (𝟙 R)) ψu)
    (hψy : (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom f' (𝟙 R)) ψy)
    (w : φu ≫ ψu = φy ≫ ψy)
    (hm : (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom f (𝟙 R)) m)
    (hn : (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom e (𝟙 R)) n)
    (w' : m ≫ ψu = n ≫ ψy) :
    ∃! c : A ⟶ A', (HeckeChain.toBase χ hχ).IsHomLift
      (Prod.mkHom (𝟙 (⟨a, z, h ≫ g, ModuleOperation.modulePosition z⟩ :
        Operation toFinPtd.{u + 1})) (𝟙 R)) c ∧ c ≫ φu = m ∧ c ≫ φy = n := by
  let X₀ : Operation toFinPtd.{u + 1} := ⟨a, z, h ≫ g, ModuleOperation.modulePosition z⟩
  have hlift := exists_isHomLift_of_leftFibrations hG
  have hfac {a b c : HeckeChain χ hχ} (φ : a ⟶ b) (g : a ⟶ c)
      (w : (HeckeChain.toBase χ hχ).obj b ⟶ (HeckeChain.toBase χ hχ).obj c)
      (hw : (HeckeChain.toBase χ hχ).map φ ≫ w = (HeckeChain.toBase χ hχ).map g) :=
    existsUnique_factor_of_leftFibrations hG φ g w hw
  have hid : ∀ {σ : Operation toFinPtd.{u + 1}} (o : X₀ ⟶ σ) {C : HeckeChain χ hχ}
      (c : A ⟶ A') (v : A' ⟶ C),
      (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom (𝟙 X₀) (𝟙 R)) c →
      (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom o (𝟙 R)) v →
        (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom o (𝟙 R)) (c ≫ v) := by
    intro σ o C c v _ _
    have h₀ := mkHom_comp_mkHom (R := R) (𝟙 X₀) o
    rw [Category.id_comp] at h₀
    rw [← h₀]
    infer_instance
  -- the part at one position
  have part : ∀ (d' : Fin (toFinPtd.obj b).card),
      positionMap toFinPtd g d' = some (ModuleOperation.modulePosition z) →
      ∀ (o : X₀ ⟶ ⟨a, b, h, d'⟩)
        (q : (⟨a, b, h, d'⟩ : Operation toFinPtd.{u + 1}) ⟶ ⟨b, b, 𝟙 b, d'⟩)
        (o' : (⟨b, z, g, ModuleOperation.modulePosition z⟩ : Operation toFinPtd.{u + 1}) ⟶
          ⟨b, b, 𝟙 b, d'⟩),
      o.pre = 𝟙 a → o.post = g → q.pre = h → q.post = 𝟙 b → o'.pre = 𝟙 b → o'.post = g →
      ∃ (Q E : HeckeChain χ hχ) (vd : A' ⟶ Q) (pd : Y ⟶ E) (qd : Q ⟶ E) (mv : A ⟶ Q),
        (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom o (𝟙 R)) vd ∧
        (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom o' (𝟙 R)) pd ∧
        (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom q (𝟙 R)) qd ∧
        (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom o (𝟙 R)) mv ∧
        φy ≫ pd = vd ≫ qd ∧ n ≫ pd = mv ≫ qd ∧
        (∀ c c' : A ⟶ A', (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom (𝟙 X₀) (𝟙 R)) c →
          (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom (𝟙 X₀) (𝟙 R)) c' →
          c ≫ φy = c' ≫ φy → c ≫ φu = c' ≫ φu → c ≫ vd = c' ≫ vd) ∧
        ∀ c : A ⟶ A', c ≫ vd = mv → d' = d → c ≫ φu = m := by
    intro d' hd' o q o' h₁ h₂ h₃ h₄ h₅ h₆
    by_cases hdd : d' = d
    · subst hdd
      obtain rfl : o = f := Operation.Hom.ext (h₁.trans hf₁.symm) (h₂.trans hf₂.symm)
      obtain rfl : q = e' := Operation.Hom.ext (h₃.trans he₁'.symm) (h₄.trans he₂'.symm)
      obtain rfl : o' = f' := Operation.Hom.ext (h₅.trans hf₁'.symm) (h₆.trans hf₂'.symm)
      exact ⟨U, V, φu, ψy, ψu, m, hφu, hψy, hψu, hm, w.symm, w'.symm,
        fun _ _ _ _ _ hu => hu, fun _ hc _ => hc⟩
    · obtain ⟨Q, vd, hvd⟩ := exists_lift_of_obj_eq hlift
        (IsHomLift.domain_eq (HeckeChain.toBase χ hχ) (Prod.mkHom e (𝟙 R) : (X₀, R) ⟶ _) φy)
        (Prod.mkHom o (𝟙 R))
      obtain ⟨E, pd, hpd⟩ := exists_lift_of_obj_eq hlift
        (IsHomLift.codomain_eq (HeckeChain.toBase χ hχ) (Prod.mkHom e (𝟙 R) : (X₀, R) ⟶ _) φy)
        (Prod.mkHom o' (𝟙 R))
      have hoq : o ≫ q = e ≫ o' := by
        refine Operation.Hom.ext ?_ ?_
        · change o.pre ≫ q.pre = e.pre ≫ o'.pre
          rw [h₁, h₃, he₁, h₅, Category.id_comp, Category.comp_id]
        · change q.post ≫ o.post = o'.post ≫ e.post
          rw [h₄, h₂, h₆, he₂, Category.id_comp, Category.comp_id]
      have hlow : ∀ {C : HeckeChain χ hχ} (v : C ⟶ Y),
          (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom e (𝟙 R) : (X₀, R) ⟶ _) v →
            (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom (o ≫ q) (𝟙 R) : (X₀, R) ⟶ _)
              (v ≫ pd) := by
        intro C v _
        rw [hoq, ← mkHom_comp_mkHom]
        infer_instance
      obtain ⟨qd, ⟨hqd, hqd'⟩, -⟩ := existsUnique_factor_isHomLift hfac
        (g := (Prod.mkHom q (𝟙 R) : ((⟨a, b, h, d'⟩ : Operation toFinPtd.{u + 1}), R) ⟶ _))
        vd (φy ≫ pd) hvd (by rw [mkHom_comp_mkHom]; exact hlow φy hφy)
      have : (Functor.Fiber.inducedFunctor (ClassicalPrestack.fiberInclusion_comp_eq
          (operationTransport (HeckeChain.toBase χ hχ) hlift hfac q) R)).IsEquivalence :=
        hkept d' hd' hdd q h₃ h₄ R hR
      have hq : ∀ v : A ⟶ E,
          (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom (o ≫ q) (𝟙 R) : (X₀, R) ⟶ _) v →
          ∃! vc : A ⟶ Q, (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom o (𝟙 R)) vc ∧
            vc ≫ qd = v :=
        fun v hv => existsUnique_lift_of_fullyFaithful hlift hfac o q qd v hqd hv
      obtain ⟨mv, ⟨hmv, hmv'⟩, -⟩ := hq (n ≫ pd) (hlow n hn)
      refine ⟨Q, E, vd, pd, qd, mv, hvd, hpd, hqd, hmv, hqd'.symm, hmv'.symm, ?_,
        fun _ _ hd => absurd hd hdd⟩
      intro c c' hc hc' hy _
      refine (hq (c ≫ φy ≫ pd) ?_).unique ⟨hid o c vd hc hvd, ?_⟩ ⟨hid o c' vd hc' hvd, ?_⟩
      · exact hid _ c _ hc (hlow φy hφy)
      · rw [Category.assoc, hqd']
      · rw [Category.assoc, hqd', ← Category.assoc, ← hy, Category.assoc]
  -- the chains on the curve
  obtain ⟨A, hA, hAR, rfl⟩ := exists_eq_module χ hχ (ρ := moduleOp (h ≫ g)) (R := R)
    (IsHomLift.domain_eq (HeckeChain.toBase χ hχ) (Prod.mkHom e (𝟙 R) : (X₀, R) ⟶ _) n)
  obtain ⟨A', hA', hAR', rfl⟩ := exists_eq_module χ hχ (ρ := moduleOp (h ≫ g)) (R := R)
    (IsHomLift.domain_eq (HeckeChain.toBase χ hχ) (Prod.mkHom e (𝟙 R) : (X₀, R) ⟶ _) φy)
  obtain ⟨Y, hY, hYR, rfl⟩ := exists_eq_module χ hχ (ρ := moduleOp g) (R := R)
    (IsHomLift.codomain_eq (HeckeChain.toBase χ hχ) (Prod.mkHom e (𝟙 R) : (X₀, R) ⟶ _) n)
  obtain rfl : e = toOuter h g := Operation.Hom.ext he₁ he₂
  obtain ⟨hy, _⟩ := moduleHom_of_isHomLift χ hχ hA' hY (toOuter h g) φy hφy
  obtain ⟨hn₁, _⟩ := moduleHom_of_isHomLift χ hχ hA hY (toOuter h g) n hn
  -- the part at the module
  obtain ⟨Q, E, v', pE, qE, v, hv', hpE, hqE, hv, sq', sq, uni, chg⟩ :=
    part (ModuleOperation.modulePosition b) (ModuleOperation.positionsMap_modulePosition g)
      (toInner h g) (innerToMiddle h) (outerToMiddle g) rfl rfl rfl rfl rfl rfl
  obtain ⟨Q, hQ, -, rfl⟩ := exists_eq_module χ hχ (ρ := moduleOp h) (R := R)
    (IsHomLift.codomain_eq (HeckeChain.toBase χ hχ) (Prod.mkHom (toInner h g : X₀ ⟶ _) (𝟙 R)) v')
  obtain ⟨E, hE, -, rfl⟩ := exists_eq_module χ hχ (ρ := moduleOp (𝟙 b)) (R := R)
    (IsHomLift.codomain_eq (HeckeChain.toBase χ hχ) (Prod.mkHom (outerToMiddle g :
      (⟨b, z, g, ModuleOperation.modulePosition z⟩ : Operation toFinPtd.{u + 1}) ⟶ _) (𝟙 R)) pE)
  obtain ⟨hv'₁, _⟩ := moduleHom_of_isHomLift χ hχ hA' hQ (toInner h g) v' hv'
  obtain ⟨hv₁, _⟩ := moduleHom_of_isHomLift χ hχ hA hQ (toInner h g) v hv
  obtain ⟨hpE₁, _⟩ := moduleHom_of_isHomLift χ hχ hY hE (outerToMiddle g) pE hpE
  obtain ⟨hqE₁, _⟩ := moduleHom_of_isHomLift χ hχ hQ hE (innerToMiddle h) qE hqE
  -- the maps of operations and algebras
  let o : A.chain.operation ⟶ A'.chain.operation := eqToHom (hA.trans hA'.symm)
  let φ : A.chain.algebra ⟶ A'.chain.algebra := eqToHom (hAR.trans hAR'.symm)
  have ho : ∀ {σ : ModuleOperation.{u + 1}} {τ : ModuleOperation.{u + 1}}
      (s : moduleOp (h ≫ g) ⟶ σ) (hs : τ = σ),
      o ≫ eqToHom hA' ≫ s ≫ eqToHom hs.symm = eqToHom hA ≫ s ≫ eqToHom hs.symm := by
    intros
    rw [← Category.assoc, eqToHom_trans]
  have hmap : ∀ {σ : Operation toFinPtd.{u + 1}} {C : HeckeChain χ hχ} (s : X₀ ⟶ σ)
      (x : Collage.inclLeft.obj A ⟶ C) (x' : Collage.inclLeft.obj A' ⟶ C),
      (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom s (𝟙 R)) x →
      (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom s (𝟙 R)) x' →
      φ ≫ ((HeckeChain.toBase χ hχ).map x').2 = ((HeckeChain.toBase χ hχ).map x).2 := by
    intro σ C s x x' _ _
    rw [IsHomLift.fac' (HeckeChain.toBase χ hχ) (Prod.mkHom s (𝟙 R)) x,
      IsHomLift.fac' (HeckeChain.toBase χ hχ) (Prod.mkHom s (𝟙 R)) x']
    simp [φ]
  -- the parts at the colours that act
  have parts : ∀ c : {c // (g.act c).isSome ∧ (b.points.colour c).isHecke = true},
      ∃ (B₀ E₀ : RootedColourChain.{u, u + 1} k H X) (vc' : RootedCrossChain χ A' B₀)
        (pc : RootedCrossChain χ Y E₀) (qc : B₀ ⟶ E₀) (vc : RootedCrossChain χ A B₀)
        (hB₀ : B₀.operation = colourOp h c.1) (hE₀ : E₀.operation = colourOp (𝟙 b) c.1),
        (vc'.chain.operation =
          ((toInnerColour h g c.2.1).precomp (eqToHom hA')).postcomp (eqToHom hB₀.symm) ∧
            IsIso vc'.chain.map) ∧
        (vc.chain.operation =
          ((toInnerColour h g c.2.1).precomp (eqToHom hA)).postcomp (eqToHom hB₀.symm) ∧
            IsIso vc.chain.map) ∧
        (pc.chain.operation =
          ((outerToColour g c.2.1).precomp (eqToHom hY)).postcomp (eqToHom hE₀.symm) ∧
            IsIso pc.chain.map) ∧
        (qc.operation = eqToHom hB₀ ≫ innerToColour h c.1 ≫ eqToHom hE₀.symm ∧
          IsIso (ChainPoint.Hom.map (ColourChain.Hom.chain
            (RootedColourChain.Hom.colourChain qc)))) ∧
        pc.precomp φy hχ = vc'.postcomp hχ qc ∧ pc.precomp n hχ = vc.postcomp hχ qc ∧
        φ ≫ vc'.chain.map = vc.chain.map ∧
        (∀ c₁ c₂ : A ⟶ A', (HeckeChain.toBase χ hχ).IsHomLift
            (Prod.mkHom (𝟙 X₀) (𝟙 R)) ((Collage.inclLeft : _ ⥤ HeckeChain χ hχ).map c₁) →
          (HeckeChain.toBase χ hχ).IsHomLift
            (Prod.mkHom (𝟙 X₀) (𝟙 R)) ((Collage.inclLeft : _ ⥤ HeckeChain χ hχ).map c₂) →
          c₁ ≫ φy = c₂ ≫ φy →
          (Collage.inclLeft : _ ⥤ HeckeChain χ hχ).map c₁ ≫ φu =
            (Collage.inclLeft : _ ⥤ HeckeChain χ hχ).map c₂ ≫ φu →
          vc'.precomp c₁ hχ = vc'.precomp c₂ hχ) ∧
        ∀ c₁ : A ⟶ A', vc'.precomp c₁ hχ = vc → Fin.castAdd _ c.1 = d →
          (Collage.inclLeft : _ ⥤ HeckeChain χ hχ).map c₁ ≫ φu = m := by
    rintro ⟨c, hc, hk⟩
    obtain ⟨B₀, E₀, vc', pc, qc, vc, hvc', hpc, hqc, hvc, sqc', sqc, unic, chgc⟩ :=
      part (Fin.castAdd _ c) (positionsMap_of_isSome g hc) (toInnerColour h g hc)
        ((KeptOperation.toWhole algebraEmbedding).map (innerToColour h c)) (outerToColour g hc)
        rfl rfl rfl rfl rfl rfl
    obtain ⟨B₀, hB₀, rfl⟩ := exists_eq_colour χ hχ (τ := colourOp h c) (R := R)
      (IsHomLift.codomain_eq (HeckeChain.toBase χ hχ)
        (Prod.mkHom (toInnerColour h g hc : X₀ ⟶ _) (𝟙 R)) vc')
    obtain ⟨E₀, hE₀, rfl⟩ := exists_eq_colour χ hχ (τ := colourOp (𝟙 b) c) (R := R)
      (IsHomLift.codomain_eq (HeckeChain.toBase χ hχ) (Prod.mkHom (outerToColour g hc :
        (⟨b, z, g, ModuleOperation.modulePosition z⟩ : Operation toFinPtd.{u + 1}) ⟶ _) (𝟙 R)) pc)
    obtain ⟨qc, rfl⟩ := exists_colourPartInclusion_map χ hχ qc
    exact ⟨_, _, vc', pc, qc, vc, rfl, rfl, crossHom_of_isHomLift χ hχ hA' rfl _ vc' hvc',
      crossHom_of_isHomLift χ hχ hA rfl _ vc hvc, crossHom_of_isHomLift χ hχ hY rfl _ pc hpc,
      colourHom_of_isHomLift χ hχ rfl rfl _ qc hqc, sqc', sqc, hmap _ _ _ hvc hvc', unic, chgc⟩
  choose B₀ E₀ vc' pc qc vc hB₀ hE₀ hvc' hvc hpc hqc sqc' sqc hmc unic chgc using parts
  have := fun c => (hvc' c).2
  have := fun c => (hpc c).2
  have := fun c => (hqc c).2
  -- morphisms with equal composites to the outer part and over the square agree
  have huniq : ∀ c₁ c₂ : A ⟶ A', (HeckeChain.toBase χ hχ).IsHomLift
        (Prod.mkHom (𝟙 X₀) (𝟙 R)) ((Collage.inclLeft : _ ⥤ HeckeChain χ hχ).map c₁) →
      (HeckeChain.toBase χ hχ).IsHomLift
        (Prod.mkHom (𝟙 X₀) (𝟙 R)) ((Collage.inclLeft : _ ⥤ HeckeChain χ hχ).map c₂) →
      c₁ ≫ φy = c₂ ≫ φy →
      (Collage.inclLeft : _ ⥤ HeckeChain χ hχ).map c₁ ≫ φu =
        (Collage.inclLeft : _ ⥤ HeckeChain χ hχ).map c₂ ≫ φu → c₁ = c₂ := by
    intro c₁ c₂ h₁ h₂ h₃ h₄
    refine SegalSquare.rootedHom_eq_of_compositeParts h g hA' hY hQ hB₀ hy hv'₁ (fun c => (hvc' c).1) hχ ?_ ?_ h₃
      (uni _ _ h₁ h₂ h₃ h₄) fun c => unic c c₁ c₂ h₁ h₂ h₃ h₄
    · exact (moduleHom_of_isHomLift χ hχ hA hA' (𝟙 _) c₁ h₁).1.trans
        (moduleHom_of_isHomLift χ hχ hA hA' (𝟙 _) c₂ h₂).1.symm
    · exact (congrArg Prod.snd (IsHomLift.fac' (HeckeChain.toBase χ hχ)
          (Prod.mkHom (𝟙 X₀) (𝟙 R)) ((Collage.inclLeft : _ ⥤ HeckeChain χ hχ).map c₁))).trans
        (congrArg Prod.snd (IsHomLift.fac' (HeckeChain.toBase χ hχ)
          (Prod.mkHom (𝟙 X₀) (𝟙 R)) ((Collage.inclLeft : _ ⥤ HeckeChain χ hχ).map c₂))).symm
  -- the morphism
  have hp : ∀ i, A'.chain.points i = testHom φ ≫
      A.chain.points (ModuleOperation.labelMap o i) := by
    intro i
    have surj : ∀ {ρ σ : ModuleOperation.{u + 1}} (hρ : ρ = moduleOp (h ≫ g))
        (hσ : σ = moduleOp g) (V : ρ ⟶ σ), V = eqToHom hρ ≫ toOuter h g ≫ eqToHom hσ.symm →
          Function.Surjective (ModuleOperation.labelMap V) := by
      intro ρ σ hρ hσ V hV
      subst hρ hσ
      obtain rfl : V = toOuter h g := by simpa using hV
      exact fun i => ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := surj hA' hY _ hy i
    have hop : o ≫ φy.chain.operation = n.chain.operation := by
      rw [hy, hn₁]
      exact ho _ hY
    have hlab : ModuleOperation.labelMap n.chain.operation j =
        ModuleOperation.labelMap o i := by
      rw [← hop, ← hj]
      rfl
    have hmn : φ ≫ φy.chain.map = n.chain.map := hmap _ _ _ hn hφy
    have h₁ : Y.chain.points j = testHom φy.chain.map ≫
        A'.chain.points (ModuleOperation.labelMap φy.chain.operation j) :=
      φy.chain.points_eq j
    have h₂ : Y.chain.points j = testHom n.chain.map ≫
        A.chain.points (ModuleOperation.labelMap n.chain.operation j) := n.chain.points_eq j
    rw [hj] at h₁
    rw [hlab, ← hmn, PuncturedDiscData.testHom_comp, Category.assoc] at h₂
    have h₃ := congrArg (testHom (inv φy.chain.map) ≫ ·) (h₁.symm.trans h₂)
    simp only [← Category.assoc, ← PuncturedDiscData.testHom_comp, IsIso.hom_inv_id,
      PuncturedDiscData.testHom_id, Category.id_comp] at h₃
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at h₃
    exact h₃
  have hvo : ∀ c, (vc' c).chain.operation.precomp o = (vc c).chain.operation := by
    intro c
    have key : ∀ {ρ ρ' ρ₀ : ModuleOperation.{u + 1}} (hρ : ρ = ρ₀) (hρ' : ρ' = ρ₀)
        {τ τ₀ : ColourOperation.{u + 1}} (hτ : τ₀ = τ) (s : CrossMap ρ₀ τ₀),
        ((s.precomp (eqToHom hρ')).postcomp (eqToHom hτ)).precomp
            (eqToHom (hρ.trans hρ'.symm)) = (s.precomp (eqToHom hρ)).postcomp (eqToHom hτ) := by
      intro ρ ρ' ρ₀ hρ hρ' τ τ₀ hτ s
      subst hρ hρ' hτ
      exact Category.id_comp (obj := Operation toFinPtd.{u + 1}) _
    rw [(hvc' c).1, (hvc c).1]
    exact key hA hA' _ _
  obtain ⟨c, hco, hcm, hcy, hcv, hcc⟩ := SegalSquare.exists_rootedHom_of_compositeParts h g hA' hY hQ hB₀ hv'₁
    (fun c => (hvc' c).1) hE hE₀ hpE₁ hqE₁ (fun c => (hpc c).1) (fun c => (hqc c).1) hχ sq'
    sqc' o φ hp (hy ▸ (ho _ hY).trans hn₁.symm) (hv'₁ ▸ (ho _ hQ).trans hv₁.symm) hvo
    (hmap _ _ _ hn hφy) (hmap _ _ _ hv hv') hmc sq sqc
  have hc : (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom (𝟙 X₀) (𝟙 R))
      ((Collage.inclLeft : _ ⥤ HeckeChain χ hχ).map c) := by
    refine IsHomLift.of_fac' _ _ _ (Prod.ext (congrArg ModuleOperation.toOperationObj hA) hAR)
      (Prod.ext (congrArg ModuleOperation.toOperationObj hA') hAR') (Prod.ext ?_ ?_)
    · change ModuleOperation.toOperation.map c.chain.operation = _
      rw [hco, eqToHom_map]
      simp
    · change c.chain.map = _
      rw [hcm]
      simp [φ]
  have hcu : (Collage.inclLeft : _ ⥤ HeckeChain χ hχ).map c ≫ φu = m := by
    have hd : positionsMap g d = some (ModuleOperation.modulePosition z) := hf₂ ▸ f.map_root
    have hcl := hid f _ φu hc hφu
    have hbase : (HeckeChain.toBase χ hχ).map
        ((Collage.inclLeft : _ ⥤ HeckeChain χ hχ).map c ≫ φu) = (HeckeChain.toBase χ hχ).map m :=
      (IsHomLift.fac' (HeckeChain.toBase χ hχ) (Prod.mkHom f (𝟙 R) : (X₀, R) ⟶ _) _).trans
        (IsHomLift.fac' (HeckeChain.toBase χ hχ) (Prod.mkHom f (𝟙 R) : (X₀, R) ⟶ _) m).symm
    change Fin b.positions at d
    induction d using Fin.addCases with
    | right i =>
      induction i using Fin.lastCases with
      | last => exact chg _ hcv rfl
      | cast s =>
        obtain ⟨h₁, -⟩ := Prod.ext_iff.1
          (IsHomLift.codomain_eq (HeckeChain.toBase χ hχ) (Prod.mkHom f (𝟙 R) : (X₀, R) ⟶ _) m)
        rcases U with U | U | s'
        · exact ((isEmpty_scalar_to_module ⟨a, b, h, s⟩ U.chain.operation).false
            (eqToHom h₁.symm)).elim
        · exact ((isEmpty_colour_to_scalar U.operation ⟨a, b, h, s⟩).false (eqToHom h₁)).elim
        · exact hbase
    | left i =>
      have hi : (g.act i).isSome := isSome_act_of_positionsMap g i hd
      by_cases hk : (b.points.colour i).isHecke = true
      · exact chgc ⟨i, hi, hk⟩ c (hcc _) rfl
      · obtain ⟨U, hU, rfl⟩ := exists_eq_colour χ hχ (τ := colourOp h i) (R := R)
          (IsHomLift.codomain_eq (HeckeChain.toBase χ hχ) (Prod.mkHom f (𝟙 R) : (X₀, R) ⟶ _) m)
        exact crossChain_eq_of_not_isHecke χ hk (congrArg Prod.fst hbase)
          (congrArg Prod.snd hbase)
  refine ⟨(Collage.inclLeft : _ ⥤ HeckeChain χ hχ).map c, ⟨hc, hcu, hcy⟩, ?_⟩
  intro c' hc'
  exact huniq c' c hc'.1 hc (hc'.2.2.trans hcy.symm) (hc'.2.1.trans hcu.symm)

end LanglandsTheory.Hecke

end
