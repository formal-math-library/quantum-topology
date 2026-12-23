import Canon.Lemmas.InfinityCat.MarkedDescent.InvertibleSections
import Canon.Lemmas.LanglandsTheory.Sections.BaseChangeEdges
import Canon.Lemmas.LanglandsTheory.Sections.KeptEdges
import Canon.Lemmas.LanglandsTheory.Sections.TriangleValues
import Canon.Lemmas.LanglandsSpectral.HK.Family.FamilyEdges
import Canon.Lemmas.InfinityCat.Operators.TensorTriple
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.InfinityCat.CoCartesianInvertible

/-!
# Values of coCartesian edges

A coCartesian edge of a family on correspondences differs by an invertible edge of the fibre over
its target from one with coCartesian values, and an invertible edge of a fibre comes from sections
over the tuple.  So its arrow between values from the inputs to an output is universal.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry I*, Chapter 7, §1.

## Main results

* `LanglandsTheory.Sections.isCoCartesianEdge_toFamily_of_isInvertibleEdge`.
* `LanglandsTheory.Sections.UnderFamily.isUniversalArrow_valueHom_of_isCoCartesianEdge`.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsTheory.Sections

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n m : ℕ} {σ : ComposableArrows O n}
  {B E W K : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {a : K ⟶ B} {ρ₀ : Operation π}

/-- The images of an invertible edge under maps of the interval are invertible. -/
theorem isInvertibleEdge_map {V : SSet.{w}} {γ : V _⦋1⦌} (hγ : V.IsInvertibleEdge γ)
    (t : ⦋1⦌ ⟶ ⦋1⦌) : V.IsInvertibleEdge (V.map t.op γ) := by
  obtain rfl | rfl | rfl : t = SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 ∨ t = 𝟙 _ ∨
      t = SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 := by
    have h := t.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) (t.toOrderHom 0) with h₀ | h₀ <;>
      rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) (t.toOrderHom 1) with h₁ | h₁
    · exact Or.inl (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun i => by fin_cases i; exacts [h₀, h₁])))
    · exact Or.inr (Or.inl (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun i => by fin_cases i; exacts [h₀, h₁]))))
    · exact absurd h (by rw [h₀, h₁]; decide)
    · exact Or.inr (Or.inr (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun i => by fin_cases i; exacts [h₀, h₁]))))
  · rw [show SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 = SimplexCategory.σ 0 ≫ SimplexCategory.δ 1 from
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl)),
      op_comp, CategoryTheory.Functor.map_comp]
    exact ⟨(SSet.Edge.InvStruct.invStructId (V.δ 1 γ)).ofEq rfl⟩
  · rw [op_id, CategoryTheory.Functor.map_id]
    exact hγ
  · rw [show SimplexCategory.const ⦋1⦌ ⦋1⦌ 1 = SimplexCategory.σ 0 ≫ SimplexCategory.δ 0 from
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl)),
      op_comp, CategoryTheory.Functor.map_comp]
    exact ⟨(SSet.Edge.InvStruct.invStructId (V.δ 0 γ)).ofEq rfl⟩

/-- An edge of points over a restricted edge of parts comes from the restricted chain. -/
theorem exists_restrict_eq (τ : Fin (m + 1) →o Fin (n + 1))
    {x y : SubOperation π (σ.whiskerLeft τ.monotone.functor)} (f : x ⟶ y)
    (e : (partPoints ω σ) _⦋1⦌)
    (he : (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e =
      (nerve.edgeMk ((SubOperation.restrict σ τ).map f)).edge) :
    ∃ e', (partPoints.restrict ω σ τ).app (op ⦋1⦌) e' = e := by
  let c : (Δ[1] : SSet.{w}) ⟶ nerve (SubOperation π (σ.whiskerLeft τ.monotone.functor)) :=
    SSet.yonedaEquiv.symm (nerve.edgeMk f).edge
  let pt : (Δ[1] : SSet.{w}) ⟶ W :=
    SSet.yonedaEquiv.symm ((pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ e)
  have hc : c ≫ nerveMap (SubOperation.restrict σ τ) =
      SSet.yonedaEquiv.symm ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e) := by
    rw [SSet.yonedaEquiv_symm_comp, he]
    refine congrArg SSet.yonedaEquiv.symm ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hcond : c ≫ nerveMap (SubOperation.toOperation (σ.whiskerLeft τ.monotone.functor)) =
      pt ≫ ω := by
    have h := congrArg (· ≫ nerveMap (SubOperation.toOperation σ)) hc
    simp only [Category.assoc] at h
    refine h.trans ?_
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    exact congrArg SSet.yonedaEquiv.symm (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := nerveMap (SubOperation.toOperation σ)) (g := ω)) (op ⦋1⦌)) e)
  refine ⟨SSet.yonedaEquiv (pullback.lift c pt hcond), ?_⟩
  rw [← SSet.yonedaEquiv_comp, ← Equiv.eq_symm_apply]
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, partPoints.restrict, pullback.lift_fst]
    erw [pullback.lift_fst_assoc]
    rw [hc, SSet.yonedaEquiv_symm_comp]
  · rw [Category.assoc, partPoints.restrict, pullback.lift_snd, pullback.lift_snd,
      SSet.yonedaEquiv_symm_comp]

/-- **An invertible edge of sections over a tuple has coCartesian values.** -/
theorem isCoCartesianEdge_toFamily_of_isInvertibleEdge [Quasicategory (B ⊗ NFin.{w})]
    (hp : InnerFibration p) {σ₀ : ComposableArrows O 0}
    {γ : (vertexSections ω β p σ₀) _⦋1⦌}
    (hγ : (vertexSections ω β p σ₀).IsInvertibleEdge γ)
    (e : (partPoints ω (constantChain σ₀ 1)) _⦋1⦌) :
    IsCoCartesianEdge p (((toFamily ω β p σ₀).app _ γ).2.1.app _ e) := by
  let c : (partPoints ω (constantChain σ₀ 0) ⊗ (Δ[1] : SSet.{w}) : SSet.{w}) _⦋1⦌ :=
    (toLevel ω σ₀ 1).app _ e
  obtain ⟨t, ht⟩ := SSet.stdSimplex.objEquiv.symm.surjective c.2
  have hval : (vertexSections ω β p σ₀).IsInvertibleEdge
      ((SSet.yonedaEquiv.symm γ).app _ c.2) := by
    rw [← ht]
    exact isInvertibleEdge_map hγ t
  exact MarkedPair.isCoCartesianEdge_sectionFamily_of_isInvertibleEdge hp c.1 _ hval

namespace UnderFamily

variable (P : UnderFamily ω β a ρ₀) [Quasicategory B] (hq : IsCoCartesianFamily p)

/-- The chain of an arrow followed by the identity. -/
abbrev idChain (σ : ComposableArrows O 1) : ComposableArrows O 2 :=
  σ.whiskerLeft (SimplexCategory.σ (1 : Fin 2)).toOrderHom.monotone.functor

include hq in
/-- **In a triangle over an arrow and an identity** whose short sides have coCartesian values the
arrow between values from the inputs to an output is universal. -/
theorem isUniversalArrow_valueHom_triangle {σ : ComposableArrows O 1}
    {s : partPoints ω (idChain σ) ⟶ E} (hs : IsCorrespondenceSection ω β p (idChain σ) s)
    (h₂ : ∀ e, IsCoCartesianEdge p
      ((partPoints.restrict ω (idChain σ) (SimplexCategory.δ (2 : Fin 3)).toOrderHom ≫ s).app
        (op ⦋1⦌) e))
    (h₀ : ∀ e, IsCoCartesianEdge p
      ((partPoints.restrict ω (idChain σ) (SimplexCategory.δ (0 : Fin 3)).toOrderHom ≫ s).app
        (op ⦋1⦌) e))
    {r : Fin (π.obj (σ.obj 1)).card}
    (u : ρ₀ ⟶ (SubOperation.toOperation (idChain σ)).obj
      ⟨0, 0, 2, le_rfl, Fin.zero_le _, r⟩)
    (f : (⟨0, 0, 2, le_rfl, Fin.zero_le _, r⟩ : SubOperation π (idChain σ)) ⟶
      ⟨0, 2, 2, Fin.zero_le _, le_rfl, r⟩) :
    Operators.IsUniversalArrow (sectionsIndex p a) (P.valueHom hs u f) := by
  let x : SubOperation π (idChain σ) := ⟨0, 0, 2, le_rfl, Fin.zero_le _, r⟩
  let y01 : SubOperation π (idChain σ) := ⟨0, 0, 1, le_rfl, Fin.zero_le _, r⟩
  let y11 : SubOperation π (idChain σ) := ⟨0, 1, 1, Fin.zero_le _, le_rfl, r⟩
  let y12 : SubOperation π (idChain σ) := ⟨0, 1, 2, Fin.zero_le _, by decide, r⟩
  let z12 : SubOperation π (idChain σ) := ⟨1, 1, 2, le_rfl, by decide, r⟩
  let z22 : SubOperation π (idChain σ) := ⟨1, 2, 2, by decide, le_rfl, r⟩
  let y22 : SubOperation π (idChain σ) := ⟨0, 2, 2, Fin.zero_le _, le_rfl, r⟩
  have hid : ∀ {i j : Fin 3} (h : i ≤ j) (hi : (1 : Fin 3) ≤ i),
      positionMap π ((idChain σ).map (homOfLE h)) =
        positionMap π (σ.map (homOfLE
          ((SimplexCategory.σ (1 : Fin 2)).toOrderHom.monotone h))) := fun _ _ => rfl
  have h12 : positionMap π ((idChain σ).map (homOfLE (by decide : (1 : Fin 3) ≤ 2))) r = some r := by
    rw [hid _ le_rfl]
    exact congrFun (show positionMap π (σ.map (homOfLE (le_refl (1 : Fin 2)))) = some by
      rw [show σ.map (homOfLE (le_refl (1 : Fin 2))) = 𝟙 _ from σ.map_id _, positionMap_id]) r
  have h22 : ∀ (l : Fin 3), positionMap π ((idChain σ).map (homOfLE (le_refl l))) = some :=
    fun l => by
      rw [show (idChain σ).map (homOfLE (le_refl l)) = 𝟙 _ from (idChain σ).map_id _, positionMap_id]
  have le12 : (1 : Fin 3) ≤ 2 := by decide
  let fa : x ⟶ y01 := ⟨le_rfl, le_rfl, le12, h12⟩
  let fb : x ⟶ y11 := ⟨le_rfl, Fin.zero_le _, le12, h12⟩
  let fc : x ⟶ y12 := ⟨le_rfl, Fin.zero_le _, le_rfl, congrFun (h22 _) _⟩
  let fd : x ⟶ z12 := ⟨Fin.zero_le _, Fin.zero_le _, le_rfl, congrFun (h22 _) _⟩
  let fe : x ⟶ z22 := ⟨Fin.zero_le _, Fin.zero_le _, le_rfl, congrFun (h22 _) _⟩
  let gab : y01 ⟶ y11 := ⟨le_rfl, Fin.zero_le _, le_rfl, congrFun (h22 _) _⟩
  let gcb : y12 ⟶ y11 := ⟨le_rfl, le_rfl, le12, h12⟩
  let gcd : y12 ⟶ z12 := ⟨Fin.zero_le _, le_rfl, le_rfl, congrFun (h22 _) _⟩
  let gde : z12 ⟶ z22 := ⟨le_rfl, le12, le_rfl, congrFun (h22 _) _⟩
  let gfe : y22 ⟶ z22 := ⟨Fin.zero_le _, le_rfl, le_rfl, congrFun (h22 _) _⟩
  have ia : IsIso (P.valueHom hs u fa) :=
    P.isIso_valueStep hs u hq (𝟙 x) fa fa rfl (isIso_toFinPtd_map fa fun b hb => by
      rw [SubOperation.mem_leaves] at hb ⊢
      exact hb)
  have iab : Operators.IsUniversalArrow (sectionsIndex p a) (P.valueStep hs u fa fb gab) :=
    P.isUniversalArrow_values_map hs hq u _ fun e he => by
      obtain ⟨e', rfl⟩ := exists_restrict_eq (SimplexCategory.δ (2 : Fin 3)).toOrderHom
        (advanceHom ((idChain σ).whiskerLeft
          (SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone.functor) r) e he
      exact h₂ e'
  have icb : IsIso (P.valueStep hs u fc fb gcb) :=
    P.isIso_valueStep hs u hq fc fb gcb rfl (isIso_toFinPtd_map gcb fun b hb => by
      rw [SubOperation.mem_leaves] at hb ⊢
      exact hb)
  have hc : Operators.IsUniversalArrow (sectionsIndex p a) (P.valueHom hs u fc) := by
    have e := (P.valueHom_comp_valueStep hs u fa fb gab).trans
      (P.valueHom_comp_valueStep hs u fc fb gcb).symm
    have h := (((Operators.isUniversalArrow_of_isIso (P := sectionsIndex p a)
      (P.valueHom hs u fa)).comp iab).comp
      (Operators.isUniversalArrow_of_isIso (inv (P.valueStep hs u fc fb gcb))))
    rw [e, Category.assoc, IsIso.hom_inv_id, Category.comp_id] at h
    exact h
  have icd : IsIso (P.valueStep hs u fc fd gcd) :=
    P.isIso_valueStep hs u hq fc fd gcd rfl (isIso_toFinPtd_map gcd fun b hb => hb)
  have ide : Operators.IsUniversalArrow (sectionsIndex p a) (P.valueStep hs u fd fe gde) :=
    P.isUniversalArrow_values_map hs hq u _ fun e he => by
      obtain ⟨e', rfl⟩ := exists_restrict_eq (SimplexCategory.δ (0 : Fin 3)).toOrderHom
        (advanceHom ((idChain σ).whiskerLeft
          (SimplexCategory.δ (0 : Fin 3)).toOrderHom.monotone.functor) r) e he
      exact h₀ e'
  have ife : IsIso (P.valueStep hs u f fe gfe) :=
    P.isIso_valueStep hs u hq f fe gfe rfl (isIso_toFinPtd_map gfe fun b hb => hb)
  have e := ((congrArg (· ≫ P.valueStep hs u fd fe gde)
    (P.valueHom_comp_valueStep hs u fc fd gcd)).trans
      (P.valueHom_comp_valueStep hs u fd fe gde)).trans
        (P.valueHom_comp_valueStep hs u f fe gfe).symm
  have h := ((hc.comp (Operators.isUniversalArrow_of_isIso (P.valueStep hs u fc fd gcd))).comp
    ide).comp (Operators.isUniversalArrow_of_isIso (inv (P.valueStep hs u f fe gfe)))
  rw [e, Category.assoc, IsIso.hom_inv_id, Category.comp_id] at h
  exact h

omit [Quasicategory B] in
/-- An arrow of a restricted section is universal if that of the section is. -/
theorem isUniversalArrow_valueHom_restrict {s : partPoints ω σ ⟶ E}
    (hs : IsCorrespondenceSection ω β p σ s) (τ : Fin (m + 1) →o Fin (n + 1))
    {x y : SubOperation π (σ.whiskerLeft τ.monotone.functor)} (f : x ⟶ y)
    (u : ρ₀ ⟶ (SubOperation.toOperation σ).obj ((SubOperation.restrict σ τ).obj x))
    (h : Operators.IsUniversalArrow (sectionsIndex p a)
      (P.valueHom hs u ((SubOperation.restrict σ τ).map f))) :
    Operators.IsUniversalArrow (sectionsIndex p a)
      (P.valueHom (hs.restrict ω β p τ) (x := x) u f) := by
  have key : ∀ {F G : Under x ⥤ SectionsHo p a}, F = G → ∀ {c c' : Under x} (φ : c ⟶ c'),
      Operators.IsUniversalArrow (sectionsIndex p a) (G.map φ) →
        Operators.IsUniversalArrow (sectionsIndex p a) (F.map φ) := by
    rintro F _ rfl c c' φ hφ
    exact hφ
  refine key (P.values_restrict hs τ x u) _ ?_
  have key' : ∀ {A A' C C' : Under ((SubOperation.restrict σ τ).obj x)}, A = A' → C = C' →
      ∀ (φ : A ⟶ C) (ψ : A' ⟶ C'),
        Operators.IsUniversalArrow (sectionsIndex p a) ((P.values hs u).map ψ) →
          Operators.IsUniversalArrow (sectionsIndex p a) ((P.values hs u).map φ) := by
    rintro A _ C _ rfl rfl φ ψ hψ
    rwa [show φ = ψ from
      Under.UnderMorphism.ext (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)]
  exact key' (congrArg Under.mk (Subsingleton.elim (α := SubOperation.Hom _ _) _ _))
    (congrArg Under.mk (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)) _ _ h

omit [Quasicategory B] in
/-- The universality of the arrow from the inputs to an output is the same for equal edges. -/
theorem isUniversalArrow_advance_congr {e e' : (correspondenceFamily ω β p).obj (op ⦋1⦌)}
    (h : e' = e) (r : Fin (π.obj (e.1.obj 1)).card) (r' : Fin (π.obj (e'.1.obj 1)).card)
    (hr : r.val = r'.val) (u : ρ₀ ⟶ (SubOperation.toOperation e.1).obj (inputPart e.1 r))
    (u' : ρ₀ ⟶ (SubOperation.toOperation e'.1).obj (inputPart e'.1 r'))
    (hpre : HEq u'.pre u.pre) (hpost : HEq u'.post u.post)
    (h' : Operators.IsUniversalArrow (sectionsIndex p a)
      (P.valueHom e'.2.2 u' (advanceHom e'.1 r'))) :
    Operators.IsUniversalArrow (sectionsIndex p a) (P.valueHom e.2.2 u (advanceHom e.1 r)) := by
  subst h
  obtain rfl : r = r' := Fin.ext hr
  obtain rfl : u' = u := Operation.Hom.ext (eq_of_heq hpre) (eq_of_heq hpost)
  exact h'

variable (hW : leftFibrations (lift ω β)) (hO : LiftsAlongOutputs ω β)
  (hpart : HasPartitionExtensions p)

include hq hW hO hpart in
/-- **A coCartesian edge has universal arrows between values** from the inputs to every
output. -/
theorem isUniversalArrow_valueHom_of_isCoCartesianEdge {e : (correspondenceFamily ω β p) _⦋1⦌}
    (he : IsCoCartesianEdge (correspondenceFamily.proj ω β p) e)
    (r : Fin (π.obj (e.1.obj 1)).card)
    (u : ρ₀ ⟶ (SubOperation.toOperation e.1).obj (inputPart e.1 r)) :
    Operators.IsUniversalArrow (sectionsIndex p a) (P.valueHom e.2.2 u (advanceHom e.1 r)) := by
  have := quasicategory_tensor_NFin B
  have hp := hq.1
  have := hp.1
  have hfib := isCoCartesianFibration_proj_of_liftsAlongOutputs hW hO hp hpart
  have := hfib.1
  let X : SSet.{w} := correspondenceFamily ω β p
  let π₀ : X ⟶ nerve O := correspondenceFamily.proj ω β p
  have : Quasicategory X := quasicategory_of_innerFibration π₀
  obtain ⟨σ, s, hs⟩ := e
  obtain ⟨F, hFp, hFM, hF₀⟩ := exists_coCartesian_section hW hO hp hpart σ
    (hs.restrict ω β p (SimplexCategory.δ (1 : Fin 2)).toOrderHom)
  let e : X _⦋1⦌ := ⟨σ, s, hs⟩
  let w : X _⦋1⦌ := ⟨σ, F, hFp, fun x _ => hFM x⟩
  have hw : IsCoCartesianEdge π₀ w :=
    isCoCartesianEdge_of_extends hp (extendsFromSpines_of_leftFibration hW hp hpart)
      (extendsFromEdge_of_coCartesian hW hO hp hpart (e := w) hFM)
  obtain ⟨t, ht₂, ht₁, ht⟩ := hw.exists_two_simplex e
    (congrArg (Sigma.mk _) (Subtype.ext hF₀.symm) : X.δ 1 e = X.δ 1 w) ((nerve O).σ 1 σ)
    (δ_comp_σ_succ_apply 1 _) (δ_comp_σ_self_apply 1 _)
  have hd : IsCoCartesianEdge π₀ (X.δ 0 t) :=
    Straightening.isCoCartesianEdge_second hfib t (ht₂.symm ▸ hw) (ht₁.symm ▸ he)
  let σ₀ : ComposableArrows O 0 := (nerve O).δ 0 σ
  have hdeg : π₀.app _ (X.δ 0 t) = (nerve O).σ 0 σ₀ := by
    rw [δ_naturality_apply, ht]
    exact δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _
  let ι := (fibre π₀ (σ₀ : (nerve O) _⦋0⦌)).ι
  have hmem : X.δ 0 t ∈ (fibre π₀ (σ₀ : (nerve O) _⦋0⦌)).obj _ :=
    (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨⦋1⦌.const ⦋0⦌ 0, (ConcreteCategory.congr_hom (congrArg (fun t : ⦋1⦌ ⟶ ⦋0⦌ => (nerve O).map t.op)
      (Subsingleton.elim (⦋1⦌.const ⦋0⦌ 0) (SimplexCategory.σ 0))) σ₀).trans hdeg.symm⟩
  let d : (tupleFibre ω β p σ₀) _⦋1⦌ := ⟨X.δ 0 t, hmem⟩
  obtain ⟨v₀, hv₀⟩ := exists_toFibre_eq ((tupleFibre ω β p σ₀).δ 1 d)
  obtain ⟨v₁, hv₁⟩ := exists_toFibre_eq ((tupleFibre ω β p σ₀).δ 0 d)
  obtain ⟨γ, hγ, hγd⟩ := exists_toFibre_homMk_eq
    (SSet.Edge.mk d hv₀.symm hv₁.symm)
    (IsCoCartesianEdge.invStruct_fibre (p := π₀) _ hd)
  let d' : Edge _ _ := (SSet.Edge.mk d hv₀.symm hv₁.symm).map ι
  let g : Edge _ _ := (γ.map (toFibre ω β p σ₀)).map ι
  have hgd : HomotopyCategory.homMk g.toTruncated = HomotopyCategory.homMk d'.toTruncated :=
    congrArg (Truncated.mapHomotopyCategory ((truncation 2).map ι)).map hγd
  let e₂ : Edge (X.δ 1 w) (ι.app _ ((toFibre ω β p σ₀).app _ v₀)) := Edge.mk w rfl (by
    rw [hv₀, δ_naturality_apply]
    change X.δ 0 w = X.δ 1 (X.δ 0 t)
    rw [← ht₂]
    exact δ_comp_δ_apply (i := 0) (j := 1) (Fin.zero_le _) t)
  let e₁ : Edge (X.δ 1 w) (ι.app _ ((toFibre ω β p σ₀).app _ v₁)) := Edge.mk e
    (congrArg (Sigma.mk _) (Subtype.ext hF₀.symm)) (by
    rw [hv₁, δ_naturality_apply]
    change X.δ 0 e = X.δ 0 (X.δ 0 t)
    rw [← ht₁]
    exact (δ_comp_δ_self_apply (i := 0) t).symm)
  have hc : Edge.CompStruct e₂ d' e₁ := Edge.CompStruct.mk t ht₂ rfl ht₁
  obtain ⟨c⟩ : Nonempty (Edge.CompStruct e₂ g e₁) := by
    rw [TwoCells.nonempty_compStruct_iff, hgd]
    exact (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨hc⟩
  obtain ⟨t', ht'₂, ht'₀, ht'₁⟩ : ∃ t' : X _⦋2⦌, X.δ 2 t' = w ∧ X.δ 0 t' = g.edge ∧ X.δ 1 t' = e :=
    ⟨c.simplex, c.d₂, c.d₀, c.d₁⟩
  obtain ⟨τ, sT, hsT⟩ := t'
  have hτ : τ = idChain σ := by
    refine nerve_ext_two (D := O) ((congrArg Sigma.fst ht'₂).trans ?_)
      ((congrArg Sigma.fst ht'₀).trans ?_)
    · refine Eq.symm ?_
      exact δ_comp_σ_succ_apply (S := nerve O) (1 : Fin 2) σ
    · refine Eq.symm (Eq.trans ?_ (ConcreteCategory.congr_hom (congrArg
        (fun t : ⦋1⦌ ⟶ ⦋0⦌ => (nerve O).map t.op)
        (Subsingleton.elim (SimplexCategory.σ 0) (⦋1⦌.const ⦋0⦌ 0))) σ₀))
      exact δ_comp_σ_of_le_apply (S := nerve O) (n := 0) (i := 0) (j := 0) le_rfl σ
  subst hτ
  have h₂ : ∀ x, IsCoCartesianEdge p
      ((X.δ 2 (⟨idChain σ, sT, hsT⟩ : X _⦋2⦌)).2.1.app _ x) := by
    rw [ht'₂]
    exact hFM
  have h₀ : ∀ x, IsCoCartesianEdge p
      ((X.δ 0 (⟨idChain σ, sT, hsT⟩ : X _⦋2⦌)).2.1.app _ x) := by
    rw [ht'₀]
    exact isCoCartesianEdge_toFamily_of_isInvertibleEdge hp.1 ⟨hγ.some.ofEq rfl⟩
  let δ₁ := (SimplexCategory.δ (1 : Fin 3)).toOrderHom
  let x' : SubOperation π ((idChain σ).whiskerLeft δ₁.monotone.functor) :=
    inputPart ((idChain σ).whiskerLeft δ₁.monotone.functor) r
  let u' : ρ₀ ⟶ (SubOperation.toOperation (idChain σ)).obj
      ((SubOperation.restrict (idChain σ) δ₁).obj x') :=
    { pre := u.pre, post := u.post, fac := u.fac, map_root := u.map_root }
  have h := P.isUniversalArrow_valueHom_restrict hsT δ₁
    (advanceHom ((idChain σ).whiskerLeft δ₁.monotone.functor) r) u'
      (P.isUniversalArrow_valueHom_triangle hq hsT h₂ h₀ (r := r) u'
        ((SubOperation.restrict (idChain σ) δ₁).map
          (advanceHom ((idChain σ).whiskerLeft δ₁.monotone.functor) r)))
  let e' : (correspondenceFamily ω β p).obj (op ⦋1⦌) :=
    ⟨(idChain σ).whiskerLeft δ₁.monotone.functor, partPoints.restrict ω (idChain σ) δ₁ ≫ sT,
      hsT.restrict ω β p δ₁⟩
  exact P.isUniversalArrow_advance_congr (e := ⟨σ, s, hs⟩) (e' := e') ht'₁ r r rfl u u' HEq.rfl
    HEq.rfl h

omit hW hO hpart in
include hq in
/-- **A universal arrow between values gives a coCartesian edge at the points it passes.** -/
theorem isCoCartesianEdge_advancePoints_of_isUniversalArrow {σ : ComposableArrows O 1}
    {s : partPoints ω σ ⟶ E} (hs : IsCorrespondenceSection ω β p σ s)
    (r : Fin (π.obj (σ.obj 1)).card)
    (u : ρ₀ ⟶ (SubOperation.toOperation σ).obj (inputPart σ r))
    (h : Operators.IsUniversalArrow (sectionsIndex p a) (P.valueHom hs u (advanceHom σ r)))
    (v : (partSpace ω (inputPart σ r)) _⦋0⦌) (x : K _⦋0⦌)
    (hx : P.path.app _ (x, nerveEquiv.symm (Under.mk u)) = (pullback.snd _ ω).app _ v) :
    IsCoCartesianEdge p (s.app _ ((advancePoints ω σ r).app _
      ((partSpace ω (inputPart σ r)).σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1])))) := by
  have := quasicategory_tensor_NFin B
  let φ : Under.mk (𝟙 (inputPart σ r)) ⟶ Under.mk (advanceHom σ r) :=
    Under.homMk (advanceHom σ r) (Subsingleton.elim (α := SubOperation.Hom _ _) _ _)
  have hc := (hq.1.isCoCartesianEdge_familiesProj_iff _).1
    (Operators.isCoCartesianEdge_of_isUniversalArrow (C := sectionsCategory hq a)
      ((nerve.edgeMk φ).map (partsValue (nerveMap (Under.forget _)) (P.partPath u)
        (P.partPath_toOperation u) a (P.partPath_base u) hs)) h) x
  have hu := congrArg (fun r => r.app (op ⦋1⦌) ((K.σ 0 x, (nerve.edgeMk φ).edge)))
    (uncurry_partsValue (nerveMap (Under.forget _)) (P.partPath u) (P.partPath_toOperation u) a
      (P.partPath_base u) hs)
  rw [uncurry_eq_familiesMap] at hu
  have hc' := Eq.mp (congrArg (IsCoCartesianEdge p) hu) hc
  refine Eq.mp (congrArg (fun t => IsCoCartesianEdge p (s.app _ t)) ?_) hc'
  refine InfinityCat.app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_
  · rw [fst_advancePoints]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (show
      partsPoints (nerveMap (Under.forget (inputPart σ r))) (P.partPath u)
        (P.partPath_toOperation u) ≫ pullback.fst (nerveMap (SubOperation.toOperation σ)) ω =
          snd _ _ ≫ nerveMap (Under.forget _) from pullback.lift_fst _ _ _) (op ⦋1⦌)) _).trans ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · rw [snd_advancePoints, ← hx]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (show
      partsPoints (nerveMap (Under.forget (inputPart σ r))) (P.partPath u)
        (P.partPath_toOperation u) ≫ pullback.snd (nerveMap (SubOperation.toOperation σ)) ω =
          P.partPath u from pullback.lift_snd _ _ _) (op ⦋1⦌)) _).trans ?_
    refine Eq.trans ?_ (σ_naturality_apply P.path 0
      ((x, nerveEquiv.symm (Under.mk u)) : (K ⊗ nerve (Under ρ₀) : SSet.{w}) _⦋0⦌))
    refine congrArg (fun t => P.path.app (op ⦋1⦌) ((K.σ 0 x, t) :
      (K ⊗ nerve (Under ρ₀) : SSet.{w}) _⦋1⦌)) ?_
    have hid : (SubOperation.toOperation σ).map (advanceHom σ r) = 𝟙 _ :=
      Operation.Hom.ext (σ.map_id _) (σ.map_id _)
    have key : ∀ {A A' C C' : Under ρ₀} (f : A ⟶ C) (g : A' ⟶ C') (_ : A = A') (_ : C = C'),
        HEq f.right g.right → ComposableArrows.mk₁ f = ComposableArrows.mk₁ g := by
      rintro A _ C _ f g rfl rfl h
      exact congrArg ComposableArrows.mk₁ (Under.UnderMorphism.ext (eq_of_heq h))
    refine Eq.trans (Eq.trans ?_ (key
      ((Under.post (SubOperation.toOperation σ) ⋙ Under.map u).map φ) (𝟙 (Under.mk u)) ?_ ?_ ?_)) ?_
    · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    · exact congrArg (StructuredArrow.mk (T := 𝟭 (Operation π)))
        ((congrArg (u ≫ ·) ((SubOperation.toOperation σ).map_id _)).trans (Category.comp_id u))
    · exact congrArg (StructuredArrow.mk (T := 𝟭 (Operation π)))
        ((congrArg (u ≫ ·) hid).trans (Category.comp_id u))
    · exact heq_of_eq hid
    · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

end UnderFamily

/-- **A coCartesian edge has coCartesian values at all edges of points.** -/
theorem isCoCartesianEdge_values_of_isCoCartesianEdge [Quasicategory B]
    (hq : IsCoCartesianFamily p) (hW : leftFibrations (lift ω β)) (hO : LiftsAlongOutputs ω β)
    (hpart : HasPartitionExtensions p) {e : (correspondenceFamily ω β p) _⦋1⦌}
    (he : IsCoCartesianEdge (correspondenceFamily.proj ω β p) e)
    (a : (partPoints ω e.1) _⦋1⦌) : IsCoCartesianEdge p (e.2.1.app _ a) := by
  have := quasicategory_tensor_NFin B
  refine isCoCartesianEdge_values_of_advancePoints hq.1 (fun r v => ?_) a
  obtain ⟨U⟩ := exists_underPoints ω β hW ((SubOperation.toOperation e.1).obj (inputPart e.1 r))
  let P := U.family (𝟙 _) (Category.id_comp _)
  refine P.isCoCartesianEdge_advancePoints_of_isUniversalArrow hq e.2.2 r (𝟙 _)
    (P.isUniversalArrow_valueHom_of_isCoCartesianEdge hq hW hO hpart he r (𝟙 _)) v v ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app U.start (op ⦋0⦌)) v)
  rfl

end LanglandsTheory.Sections

end
