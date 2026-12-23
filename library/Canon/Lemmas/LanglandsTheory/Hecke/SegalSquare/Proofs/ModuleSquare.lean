import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.KeptCuts
import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.Proofs.ModuleMorphisms
import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.SquareObjects
import Canon.Lemmas.LanglandsTheory.HeckeSteps.KeptPositions

/-!
# Squares at changed positions under the module are pullbacks of chains

The square of operations at a position under the module of a composite is a pullback of objects of
the chains of all outputs when objects correspond along the pushes at the other positions and
chains on the curve glue from an outer part with an inner part at the module, or with an inner part
at one Hecke colour that acts, the other colours that act being kept.  At a colour that is not
Hecke nothing is glued: a map to it from a chain on the curve has no nodes and no roots.

## Main results

* `LanglandsTheory.Hecke.exists_crossChain_of_not_isHecke`: maps to colours that are not Hecke.
* `LanglandsTheory.Hecke.isObjectPullback_module`: the square from the gluing of chains.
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

/-- **A map to a colour that is not Hecke exists through a map to its push**, the points being
those of the push. -/
theorem exists_crossChain_of_not_isHecke {A : RootedGlobalChain.{u, u + 1} L}
    {B C : RootedColourChain.{u, u + 1} k H X}
    (hB : ¬ (B.operation.tgt.points.colour B.operation.root).isHecke = true)
    (hC : ¬ (C.operation.tgt.points.colour C.operation.root).isHecke = true)
    (o : CrossMap A.chain.operation B.operation) (pc : RootedCrossChain χ A C) (qc : B ⟶ C)
    [IsIso (ChainPoint.Hom.map (ColourChain.Hom.chain (RootedColourChain.Hom.colourChain qc)))]
    (ho : pc.chain.operation = o.postcomp qc.operation)
    (hsurj : Function.Surjective
      (FactorisationOperation.labelMap (ColourOperation.toFactorisation.map qc.operation))) :
    ∃ x : RootedCrossChain χ A B, x.chain.operation = o ∧ x.postcomp hχ qc = pc := by
  let q := RootedColourChain.Hom.colourChain qc
  have key : ¬ (FactorisationOperation.colour B.colourChain.chain.operation).isHecke = true := by
    rw [show B.colourChain.chain.operation = _ from B.operation_eq]
    exact hB
  have nroot : ∀ D : RootSet B.colourChain.chain.operation, False := fun D => by
    obtain ⟨a, ha⟩ := D.nonempty
    obtain ⟨hk, hab⟩ := D.subset_heckeInputs ha
    exact key (B.colourChain.chain.operation.hom.hecke_of_meets hab hk)
  let φ : A.chain.algebra ⟶ B.colourChain.chain.algebra :=
    pc.chain.map ≫ inv (ChainPoint.Hom.map (ColourChain.Hom.chain q))
  have hφ : φ ≫ ChainPoint.Hom.map (ColourChain.Hom.chain q) = pc.chain.map := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hp : ∀ i, B.colourChain.chain.points (B.colourChain.label i) =
      testHom φ ≫ A.chain.points (o.labelMap i) := by
    intro i
    obtain ⟨j, rfl⟩ := hsurj i
    have h₁ : C.colourChain.chain.points (C.colourChain.label j) = testHom pc.chain.map ≫
        A.chain.points (pc.chain.operation.labelMap j) := pc.chain.points_eq j
    have h₂ := ChainPoint.Hom.points_eq (ColourChain.Hom.chain q) (C.colourChain.label j)
    rw [← ColourChain.label_map q j, h₁, ho, CrossMap.labelMap_postcomp, ← hφ,
      PuncturedDiscData.testHom_comp, Category.assoc] at h₂
    have h₃ := congrArg
      (testHom (inv (ChainPoint.Hom.map (ColourChain.Hom.chain q))) ≫ ·) h₂.symm
    simp only [← Category.assoc, ← PuncturedDiscData.testHom_comp, IsIso.hom_inv_id,
      PuncturedDiscData.testHom_id, Category.id_comp] at h₃
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at h₃
    exact h₃
  let x₀ : CrossChain A.chain B.colourChain :=
    ⟨o, φ, hp, fun n => absurd n.isHecke key, fun {n} _ _ _ => absurd n.isHecke key⟩
  refine ⟨⟨x₀, fun D => (nroot D).elim, fun D => (nroot D).elim, fun D => (nroot D).elim,
    fun {D} _ _ _ _ _ => (nroot D).elim, hχ⟩, rfl, crossChain_eq_of_not_isHecke χ hC ?_ ?_⟩
  · exact ho.symm
  · exact hφ

/-- A morphism of chains on the curve with a given map of operations lies over it and its map of
algebras. -/
theorem isHomLift_moduleHom {A B : RootedGlobalChain.{u, u + 1} L}
    {ρ σ : ModuleOperation.{u + 1}} (hA : A.chain.operation = ρ) (hB : B.chain.operation = σ)
    (hBR : B.chain.algebra = R) (o : ρ ⟶ σ) (m : A ⟶ B)
    (hm : m.chain.operation = eqToHom hA ≫ o ≫ eqToHom hB.symm) :
    (HeckeChain.toBase χ hχ).IsHomLift
      (Prod.mkHom (o : ρ.toOperationObj ⟶ σ.toOperationObj) (m.chain.map ≫ eqToHom hBR))
      ((Collage.inclLeft : _ ⥤ HeckeChain χ hχ).map m) := by
  refine IsHomLift.of_fac' _ _ _ (Prod.ext (congrArg ModuleOperation.toOperationObj hA) rfl)
    (Prod.ext (congrArg ModuleOperation.toOperationObj hB) hBR) (Prod.ext ?_ ?_)
  · change ModuleOperation.toOperation.map m.chain.operation = _
    rw [hm, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    simp
    rfl
  · change m.chain.map = _
    simp
    exact (Category.id_comp _).symm

/-- A map to discs with a given map of operations lies over it and its map of algebras. -/
theorem isHomLift_crossHom {A : RootedGlobalChain.{u, u + 1} L}
    {B : RootedColourChain.{u, u + 1} k H X} {ρ : ModuleOperation.{u + 1}}
    {τ : ColourOperation.{u + 1}} (hA : A.chain.operation = ρ) (hB : B.operation = τ)
    (hBR : B.point.chain.algebra = R) (o : CrossMap ρ τ) (x : RootedCrossChain χ A B)
    (hx : x.chain.operation = (o.precomp (eqToHom hA)).postcomp (eqToHom hB.symm)) :
    (HeckeChain.toBase χ hχ).IsHomLift
      (Prod.mkHom (o : ρ.toOperationObj ⟶ τ.whole) (x.chain.map ≫ eqToHom hBR))
      (show Collage.inclLeft.obj A ⟶ (colourPartInclusion χ hχ).obj B from x) := by
  subst hA hB
  refine IsHomLift.of_fac' _ _ _ (Prod.ext rfl rfl) (Prod.ext rfl hBR) (Prod.ext ?_ ?_)
  · change x.chain.operation = _
    rw [hx]
    simp
    exact (Category.id_comp (obj := Operation toFinPtd.{u + 1}) _).trans
      (Category.comp_id (obj := Operation toFinPtd.{u + 1}) o)
  · change x.chain.map = _
    simp

/-- The map of algebras of a lift. -/
theorem map_snd_of_isHomLift {c c' : HeckeChain χ hχ}
    {σ σ' : Operation toFinPtd.{u + 1}} (o : σ ⟶ σ') (m : c ⟶ c')
    (hm : (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom o (𝟙 R) : (σ, R) ⟶ (σ', R)) m)
    (h : ((HeckeChain.toBase χ hχ).obj c).2 = R) (h' : ((HeckeChain.toBase χ hχ).obj c').2 = R) :
    ((HeckeChain.toBase χ hχ).map m).2 ≫ eqToHom h' = eqToHom h := by
  rw [IsHomLift.fac' (HeckeChain.toBase χ hχ) (Prod.mkHom o (𝟙 R) : (σ, R) ⟶ (σ', R)) m]
  simp

end Outputs

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ} (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

/-- **Squares at changed positions under the module are pullbacks of objects of chains**, when
objects correspond along the pushes at kept positions and chains on the curve glue from an outer
part and an inner part at the module or at one Hecke colour. -/
theorem isObjectPullback_module
    (hkept : ∀ {a b : HeckeActionOperad.{u + 1}} (h : a ⟶ b)
      (r : Fin (toFinPtd.obj b).card), HeckeSteps.IsKeptPosition h r →
        ∀ f : (⟨a, b, h, r⟩ : Operation toFinPtd.{u + 1}) ⟶ ⟨b, b, 𝟙 b, r⟩,
          f.pre = h → f.post = 𝟙 b → ObjectsCorrespond χ hχ hG f)
    (hglueModule : ∀ {a b z : HeckeActionOperad.{u + 1}} (h : a ⟶ b) (g : b ⟶ z),
      Segal.KeepsActing h g →
      ∀ (P Q E : RootedGlobalChain.{u, u + 1} L) (pE : P ⟶ E) (qE : Q ⟶ E)
        [IsIso pE.chain.map] [IsIso qE.chain.map] (hP : P.chain.operation = moduleOp g)
        (hQ : Q.chain.operation = moduleOp h) (hE : E.chain.operation = moduleOp (𝟙 b)),
        pE.chain.operation = eqToHom hP ≫ outerToMiddle g ≫ eqToHom hE.symm →
        qE.chain.operation = eqToHom hQ ≫ innerToMiddle h ≫ eqToHom hE.symm →
        IsReduced P.chain.algebra →
        ∃ (B : RootedGlobalChain.{u, u + 1} L) (hB : B.chain.operation = moduleOp (h ≫ g))
          (u : B ⟶ P) (v : B ⟶ Q),
          u.chain.operation = eqToHom hB ≫ toOuter h g ≫ eqToHom hP.symm ∧
          v.chain.operation = eqToHom hB ≫ toInner h g ≫ eqToHom hQ.symm ∧
          IsIso u.chain.map ∧ IsIso v.chain.map ∧ u ≫ pE = v ≫ qE)
    (hglueColour : ∀ {a b z : HeckeActionOperad.{u + 1}} (h : a ⟶ b) (g : b ⟶ z)
      (c : Fin b.points.index.card) (hc : (g.act c).isSome),
      (b.points.colour c).isHecke = true →
      (∀ c', (g.act c').isSome → (b.points.colour c').isHecke = true → c' ≠ c →
        HeckeSteps.IsKeptColour h c') →
      HeckeSteps.IsKeptModule h →
      ∀ (P : RootedGlobalChain.{u, u + 1} L) (B₀ E₀ : RootedColourChain.{u, u + 1} k H X)
        (pc : RootedCrossChain χ P E₀) (qc : B₀ ⟶ E₀) [IsIso pc.chain.map]
        [IsIso (ChainPoint.Hom.map (ColourChain.Hom.chain
          (RootedColourChain.Hom.colourChain qc)))]
        (hP : P.chain.operation = moduleOp g) (hB₀ : B₀.operation = colourOp h c)
        (hE₀ : E₀.operation = colourOp (𝟙 b) c),
        pc.chain.operation =
          ((outerToColour g hc).precomp (eqToHom hP)).postcomp (eqToHom hE₀.symm) →
        qc.operation = eqToHom hB₀ ≫ innerToColour h c ≫ eqToHom hE₀.symm →
        IsReduced P.chain.algebra →
        ∃ (B : RootedGlobalChain.{u, u + 1} L) (hB : B.chain.operation = moduleOp (h ≫ g))
          (u : B ⟶ P) (vc : RootedCrossChain χ B B₀),
          u.chain.operation = eqToHom hB ≫ toOuter h g ≫ eqToHom hP.symm ∧
          vc.chain.operation =
            ((toInnerColour h g hc).precomp (eqToHom hB)).postcomp (eqToHom hB₀.symm) ∧
          IsIso u.chain.map ∧ IsIso vc.chain.map ∧ pc.precomp u hχ = vc.postcomp hχ qc)
    {a b z : HeckeActionOperad.{u + 1}} (h : a ⟶ b) (g : b ⟶ z)
    (d : Fin (toFinPtd.obj b).card)
    (hd : positionMap toFinPtd g d = some (ModuleOperation.modulePosition z))
    (hk : ¬ HeckeSteps.IsKeptPosition h d)
    (hothers : ∀ d', positionMap toFinPtd g d' = some (ModuleOperation.modulePosition z) →
      d' ≠ d → HeckeSteps.IsKeptPosition h d')
    (e : (⟨a, z, h ≫ g, ModuleOperation.modulePosition z⟩ : Operation toFinPtd.{u + 1}) ⟶
      ⟨b, z, g, ModuleOperation.modulePosition z⟩)
    (f : (⟨a, z, h ≫ g, ModuleOperation.modulePosition z⟩ : Operation toFinPtd.{u + 1}) ⟶
      ⟨a, b, h, d⟩)
    (e' : (⟨a, b, h, d⟩ : Operation toFinPtd.{u + 1}) ⟶ ⟨b, b, 𝟙 b, d⟩)
    (f' : (⟨b, z, g, ModuleOperation.modulePosition z⟩ : Operation toFinPtd.{u + 1}) ⟶
      ⟨b, b, 𝟙 b, d⟩)
    (he₁ : e.pre = h) (he₂ : e.post = 𝟙 z) (hf₁ : f.pre = 𝟙 a) (hf₂ : f.post = g)
    (he₁' : e'.pre = h) (he₂' : e'.post = 𝟙 b) (hf₁' : f'.pre = 𝟙 b) (hf₂' : f'.post = g) :
    IsObjectPullback (HeckeChain.toBase χ hχ) e f e' f' where
  existsUnique_hom hR _ _ _ _ _ φu φy ψu ψy m n hφu hφy hψu hψy w hm hn w' :=
    existsUnique_hom_of_moduleSquare hG
      (fun d' hd' hne => hkept h d' (hothers d' hd' hne)) e f e' f' he₁ he₂ hf₁ hf₂ he₁' he₂'
      hf₁' hf₂' hR φu φy ψu ψy m n hφu hφy hψu hψy w hm hn w'
  exists_obj {R} hR U Y V ψu ψy hu hy := by
    have hlift := exists_isHomLift_of_leftFibrations hG
    have hfac {a b c : HeckeChain χ hχ} (φ : a ⟶ b) (g : a ⟶ c)
        (w : (HeckeChain.toBase χ hχ).obj b ⟶ (HeckeChain.toBase χ hχ).obj c)
        (hw : (HeckeChain.toBase χ hχ).map φ ≫ w = (HeckeChain.toBase χ hχ).map g) :=
      existsUnique_factor_of_leftFibrations hG φ g w hw
    have hkc : ∀ c, (g.act c).isSome → (Fin.castAdd _ c : Fin b.positions) ≠ d →
        HeckeSteps.IsKeptColour h c := fun c hc hne =>
      (HeckeSteps.isKeptPosition_castAdd h c).1 (hothers _ (positionsMap_of_isSome g hc) hne)
    obtain rfl : e = toOuter h g := Operation.Hom.ext he₁ he₂
    obtain ⟨Y, hY, hYR, rfl⟩ := exists_eq_module χ hχ (ρ := moduleOp g) (R := R)
      (IsHomLift.domain_eq (HeckeChain.toBase χ hχ) (Prod.mkHom f' (𝟙 R) :
        ((⟨b, z, g, ModuleOperation.modulePosition z⟩ : Operation toFinPtd.{u + 1}), R) ⟶ _) ψy)
    have hYred : IsReduced Y.chain.algebra := hYR ▸ hR
    -- the glue at the module with the given inner part, over the algebra of the square
    have glue : Segal.KeepsActing h g → ∀ (Q E : RootedGlobalChain.{u, u + 1} L)
        (pE : Y ⟶ E) (qE : Q ⟶ E) (hQ : Q.chain.operation = moduleOp h)
        (hE : E.chain.operation = moduleOp (𝟙 b)),
        (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom (outerToMiddle g :
            (moduleOp g).toOperationObj ⟶ (moduleOp (𝟙 b)).toOperationObj) (𝟙 R))
          ((Collage.inclLeft : _ ⥤ HeckeChain χ hχ).map pE) →
        (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom (innerToMiddle h :
            (moduleOp h).toOperationObj ⟶ (moduleOp (𝟙 b)).toOperationObj) (𝟙 R))
          ((Collage.inclLeft : _ ⥤ HeckeChain χ hχ).map qE) →
        ∃ (A : HeckeChain χ hχ) (φq : A ⟶ Collage.inclLeft.obj Q)
          (φy : A ⟶ Collage.inclLeft.obj Y),
          (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom (toInner h g :
            (moduleOp (h ≫ g)).toOperationObj ⟶ (moduleOp h).toOperationObj) (𝟙 R)) φq ∧
          (HeckeChain.toBase χ hχ).IsHomLift (Prod.mkHom (toOuter h g :
            (moduleOp (h ≫ g)).toOperationObj ⟶ (moduleOp g).toOperationObj) (𝟙 R)) φy ∧
          φq ≫ (Collage.inclLeft : _ ⥤ HeckeChain χ hχ).map qE =
            φy ≫ (Collage.inclLeft : _ ⥤ HeckeChain χ hχ).map pE := by
      intro hK Q E pE qE hQ hE hp hq
      obtain ⟨hp₁, _⟩ := moduleHom_of_isHomLift χ hχ hY hE (outerToMiddle g) pE hp
      obtain ⟨hq₁, _⟩ := moduleHom_of_isHomLift χ hχ hQ hE (innerToMiddle h) qE hq
      obtain ⟨B, hB, u, v, hu₁, hv₁, -, -, w⟩ :=
        hglueModule h g hK Y Q E pE qE hY hQ hE hp₁ hq₁ hYred
      have hQR : Q.chain.algebra = R := congrArg Prod.snd
        (@IsHomLift.domain_eq _ _ _ _ (HeckeChain.toBase χ hχ) _ _ _ _ _ _ hq)
      have hER : E.chain.algebra = R := congrArg Prod.snd
        (@IsHomLift.codomain_eq _ _ _ _ (HeckeChain.toBase χ hχ) _ _ _ _ _ _ hq)
      have hmap : v.chain.map ≫ eqToHom hQR = u.chain.map ≫ eqToHom hYR := by
        have hp' : pE.chain.map ≫ eqToHom hER = eqToHom hYR :=
          map_snd_of_isHomLift χ hχ _ _ hp hYR hER
        have hq' : qE.chain.map ≫ eqToHom hER = eqToHom hQR :=
          map_snd_of_isHomLift χ hχ _ _ hq hQR hER
        rw [← hp', ← hq', ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ eqToHom hER) (congrArg (fun t => t.chain.map) w.symm)
      have hv' := isHomLift_moduleHom χ hχ hB hQ hQR (toInner h g) v hv₁
      rw [hmap] at hv'
      exact exists_corner_of_algebraHom hlift hfac
        (toOuter_outerToMiddle h g).symm (u.chain.map ≫ eqToHom hYR)
        ((Collage.inclLeft : _ ⥤ HeckeChain χ hχ).map v)
        ((Collage.inclLeft : _ ⥤ HeckeChain χ hχ).map u) _ _ hv'
        (isHomLift_moduleHom χ hχ hB hY hYR (toOuter h g) u hu₁) hq hp
        (congrArg (Collage.inclLeft : _ ⥤ HeckeChain χ hχ).map w.symm)
    change Fin b.positions at d
    induction d using Fin.addCases with
    | right i =>
      induction i using Fin.lastCases with
      | cast s => exact absurd (HeckeSteps.isKeptPosition_scalar h s) hk
      | last =>
        obtain rfl : f = toInner h g := Operation.Hom.ext hf₁ hf₂
        obtain rfl : e' = innerToMiddle h := Operation.Hom.ext he₁' he₂'
        obtain rfl : f' = outerToMiddle g := Operation.Hom.ext hf₁' hf₂'
        obtain ⟨Q, hQ, -, rfl⟩ := exists_eq_module χ hχ (ρ := moduleOp h) (R := R)
          (IsHomLift.domain_eq (HeckeChain.toBase χ hχ) (Prod.mkHom (innerToMiddle h :
            (moduleOp h).toOperationObj ⟶ (moduleOp (𝟙 b)).toOperationObj) (𝟙 R)) ψu)
        obtain ⟨E, hE, -, rfl⟩ := exists_eq_module χ hχ (ρ := moduleOp (𝟙 b)) (R := R)
          (IsHomLift.codomain_eq (HeckeChain.toBase χ hχ) (Prod.mkHom (innerToMiddle h :
            (moduleOp h).toOperationObj ⟶ (moduleOp (𝟙 b)).toOperationObj) (𝟙 R)) ψu)
        refine glue (fun c hc _ => hkc c hc fun he => ?_) Q E ψy ψu hQ hE hy hu
        have := congrArg Fin.val he
        simp at this
        have := c.isLt
        omega
    | left c =>
      have hc : (g.act c).isSome := isSome_act_of_positionsMap g c hd
      have hm : HeckeSteps.IsKeptPosition h (ModuleOperation.modulePosition b) := by
        refine hothers _ (ModuleOperation.positionsMap_modulePosition g) fun he => ?_
        have := congrArg Fin.val he
        simp at this
        have := c.isLt
        omega
      obtain rfl : f = toInnerColour h g hc := Operation.Hom.ext hf₁ hf₂
      obtain rfl : e' = (KeptOperation.toWhole algebraEmbedding).map (innerToColour h c) :=
        Operation.Hom.ext he₁' he₂'
      obtain rfl : f' = outerToColour g hc := Operation.Hom.ext hf₁' hf₂'
      obtain ⟨U, hU, rfl⟩ := exists_eq_colour χ hχ (τ := colourOp h c) (R := R)
        (IsHomLift.domain_eq (HeckeChain.toBase χ hχ) (Prod.mkHom
          ((KeptOperation.toWhole algebraEmbedding).map (innerToColour h c)) (𝟙 R) : (_, R) ⟶ _)
          ψu)
      obtain ⟨V, hV, rfl⟩ := exists_eq_colour χ hχ (τ := colourOp (𝟙 b) c) (R := R)
        (IsHomLift.codomain_eq (HeckeChain.toBase χ hχ) (Prod.mkHom
          ((KeptOperation.toWhole algebraEmbedding).map (innerToColour h c)) (𝟙 R) : (_, R) ⟶ _)
          ψu)
      obtain ⟨qc, rfl⟩ := exists_colourPartInclusion_map χ hχ ψu
      let U' : RootedColourChain.{u, u + 1} k H X := ⟨colourOp h c, U, hU⟩
      let V' : RootedColourChain.{u, u + 1} k H X := ⟨colourOp (𝟙 b) c, V, hV⟩
      let pc : RootedCrossChain χ Y V' := ψy
      obtain ⟨hpc₁, _⟩ := crossHom_of_isHomLift χ hχ hY rfl (outerToColour g hc) pc hy
      obtain ⟨hqc₁, _⟩ := colourHom_of_isHomLift χ hχ (B := U') (B' := V') rfl rfl
        (innerToColour h c) qc hu
      have hUR : U'.point.chain.algebra = R := congrArg Prod.snd
        (@IsHomLift.domain_eq _ _ _ _ (HeckeChain.toBase χ hχ) _ _ _ _ _ _ hu)
      have hVR : V'.point.chain.algebra = R := congrArg Prod.snd
        (@IsHomLift.codomain_eq _ _ _ _ (HeckeChain.toBase χ hχ) _ _ _ _ _ _ hu)
      have hp' : pc.chain.map ≫ eqToHom hVR = eqToHom hYR :=
        map_snd_of_isHomLift χ hχ _ _ hy hYR hVR
      have hq' : ChainPoint.Hom.map (ColourChain.Hom.chain
          (RootedColourChain.Hom.colourChain qc)) ≫ eqToHom hVR = eqToHom hUR :=
        map_snd_of_isHomLift χ hχ _ _ hu hUR hVR
      by_cases hH : (b.points.colour c).isHecke = true
      · obtain ⟨B, hB, u, vc, hu₁, hv₁, -, -, w⟩ := hglueColour h g c hc hH
          (fun c' hc' _ hne => hkc c' hc' fun he => hne (Fin.castAdd_injective _ _ he))
          ((HeckeSteps.isKeptPosition_module h).1 hm) Y U' V' pc qc hY rfl rfl hpc₁ hqc₁ hYred
        have hmap : vc.chain.map ≫ eqToHom hUR = u.chain.map ≫ eqToHom hYR := by
          rw [← hp', ← hq', ← Category.assoc, ← Category.assoc]
          exact congrArg (· ≫ eqToHom hVR) (congrArg (fun t => t.chain.map) w.symm)
        have hv' := isHomLift_crossHom χ hχ hB rfl hUR (toInnerColour h g hc) vc hv₁
        rw [hmap] at hv'
        exact exists_corner_of_algebraHom hlift hfac (toOuter_outerToColour h g hc).symm
          (u.chain.map ≫ eqToHom hYR) _ ((Collage.inclLeft : _ ⥤ HeckeChain χ hχ).map u) _ _ hv'
          (isHomLift_moduleHom χ hχ hB hY hYR (toOuter h g) u hu₁) hu hy w.symm
      · -- the kept part at the module
        obtain ⟨E, pE, hpE⟩ := exists_lift_of_obj_eq hlift
          (IsHomLift.domain_eq (HeckeChain.toBase χ hχ) (Prod.mkHom (outerToColour g hc :
            (moduleOp g).toOperationObj ⟶ _) (𝟙 R) : (_, R) ⟶ _) ψy)
          (Prod.mkHom (outerToMiddle g :
            (moduleOp g).toOperationObj ⟶ (moduleOp (𝟙 b)).toOperationObj) (𝟙 R))
        have hEo := IsHomLift.codomain_eq (HeckeChain.toBase χ hχ) (Prod.mkHom (outerToMiddle g :
          (moduleOp g).toOperationObj ⟶ (moduleOp (𝟙 b)).toOperationObj) (𝟙 R)) pE
        have hq : (Functor.Fiber.inducedFunctor (ClassicalPrestack.fiberInclusion_comp_eq
            (operationTransport (HeckeChain.toBase χ hχ) hlift hfac
              (innerToMiddle h : (moduleOp h).toOperationObj ⟶
                (moduleOp (𝟙 b)).toOperationObj)) R)).IsEquivalence :=
          hkept h _ hm (innerToMiddle h) rfl rfl R hR
        obtain ⟨Q, qE, hqE⟩ := exists_source_of_essSurj hlift hfac
          (innerToMiddle h : (moduleOp h).toOperationObj ⟶ (moduleOp (𝟙 b)).toOperationObj) hEo
        obtain ⟨E, hE, -, rfl⟩ := exists_eq_module χ hχ (ρ := moduleOp (𝟙 b)) hEo
        obtain ⟨Q, hQ, -, rfl⟩ := exists_eq_module χ hχ (ρ := moduleOp h) (R := R)
          (IsHomLift.domain_eq (HeckeChain.toBase χ hχ) (Prod.mkHom (innerToMiddle h :
            (moduleOp h).toOperationObj ⟶ (moduleOp (𝟙 b)).toOperationObj) (𝟙 R)) qE)
        obtain ⟨A, -, φy, -, hφy, -⟩ := glue (fun c' hc' hk' => hkc c' hc' fun he =>
          hH (Fin.castAdd_injective _ _ he ▸ hk')) Q E pE qE hQ hE hpE hqE
        obtain ⟨A, hA, hAR, rfl⟩ := exists_eq_module χ hχ (ρ := moduleOp (h ≫ g)) (R := R)
          (IsHomLift.domain_eq (HeckeChain.toBase χ hχ) (Prod.mkHom (toOuter h g :
            (moduleOp (h ≫ g)).toOperationObj ⟶ (moduleOp g).toOperationObj) (𝟙 R)) φy)
        obtain ⟨hφy₁, _⟩ := moduleHom_of_isHomLift χ hχ hA hY (toOuter h g) φy hφy
        have hop : (pc.precomp φy hχ).chain.operation =
            ((toInnerColour h g hc).precomp (eqToHom hA)).postcomp qc.operation := by
          change pc.chain.operation.precomp φy.chain.operation = _
          rw [hpc₁, hφy₁, hqc₁]
          have key : ∀ {ρ ρ₁ : ModuleOperation.{u + 1}} (h₀ : ρ = moduleOp (h ≫ g))
              (h₁ : ρ₁ = moduleOp g),
              (((outerToColour g hc).precomp (eqToHom h₁)).postcomp
                  (eqToHom (rfl : colourOp (𝟙 b) c = colourOp (𝟙 b) c))).precomp
                (eqToHom h₀ ≫ toOuter h g ≫ eqToHom h₁.symm) =
              ((toInnerColour h g hc).precomp (eqToHom h₀)).postcomp
                (eqToHom rfl ≫ innerToColour h c ≫ eqToHom rfl) := by
            intro ρ ρ₁ h₀ h₁
            subst h₀ h₁
            refine InfinityCat.Operation.Hom.ext ?_ ?_
            · change ((𝟙 a ≫ h ≫ 𝟙 b) ≫ (𝟙 b ≫ 𝟙 b) ≫ 𝟙 b : a ⟶ b) =
                (𝟙 a ≫ 𝟙 a) ≫ 𝟙 a ≫ h ≫ 𝟙 b
              simp
            · change ((𝟙 b ≫ g ≫ 𝟙 z) ≫ (𝟙 z ≫ 𝟙 z) ≫ 𝟙 z : b ⟶ z) =
                ((𝟙 b ≫ 𝟙 b) ≫ 𝟙 b) ≫ g ≫ 𝟙 z
              simp
          exact key hA hY
        obtain ⟨x, hx, hxw⟩ := exists_crossChain_of_not_isHecke χ hχ (B := U') (C := V') hH hH
          ((toInnerColour h g hc).precomp (eqToHom hA)) (pc.precomp φy hχ) qc hop (by
            rw [hqc₁]
            simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            exact fun i => ⟨i, rfl⟩)
        have hx' := isHomLift_crossHom χ hχ hA (B := U') rfl hUR (toInnerColour h g hc) x
          (hx.trans (Category.comp_id (obj := Operation toFinPtd.{u + 1}) _).symm)
        have hmx : x.chain.map ≫ eqToHom hUR = eqToHom hAR := by
          have hyy : φy.chain.map ≫ eqToHom hYR = eqToHom hAR :=
            map_snd_of_isHomLift χ hχ _ _ hφy hAR hYR
          rw [← hyy, ← hp', ← hq', ← Category.assoc, ← Category.assoc]
          exact congrArg (· ≫ eqToHom hVR) (congrArg (fun t => t.chain.map) hxw)
        rw [hmx] at hx'
        refine exists_corner_of_algebraHom hlift hfac (toOuter_outerToColour h g hc).symm
          (eqToHom hAR) _ ((Collage.inclLeft : _ ⥤ HeckeChain χ hχ).map φy) _ _ hx' ?_ hu hy hxw
        have hy' := isHomLift_moduleHom χ hχ hA hY hYR (toOuter h g) φy hφy₁
        rw [show φy.chain.map ≫ eqToHom hYR = eqToHom hAR from
          map_snd_of_isHomLift χ hχ _ _ hφy hAR hYR] at hy'
        exact hy'

end LanglandsTheory.Hecke

end
