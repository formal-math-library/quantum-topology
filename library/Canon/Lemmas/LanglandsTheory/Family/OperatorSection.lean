import Canon.Lemmas.InfinityCat.MarkedSubcomplexExtension
import Canon.Lemmas.LanglandsTheory.Family.RaisedValues
import Canon.Lemmas.LanglandsSpectral.HK.Family.OutputFibration

/-!
# Sections over an operator from raised values

The points over the parts of one operator are those of level `0` and those with last level `1`.
Values on the first with coCartesian edges and a homotopy on the second, which starts at those
values on the parts at the start and ends coCartesian, give a section over the operator.

## Main results

* `LanglandsTheory.exists_section_of_raisedValues`
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {σ : ComposableArrows O 1} [Quasicategory B]

variable (ω σ) in
/-- The points over the parts of level `0`. -/
abbrev startPoints : (partPoints ω σ).Subcomplex :=
  (levelsIn σ (LowerSet.Iic ({0} : Finset (Fin 2)))).preimage (pullback.fst _ ω) ⊔
    (partsIn σ (lowParts 0)).preimage (pullback.fst _ ω)

omit [Quasicategory B] in
/-- All parts of a point of level `0` have level `0`. -/
theorem level_eq_zero_of_mem_startPoints {d : SimplexCategoryᵒᵖ} {z : (partPoints ω σ).obj d}
    (hz : z ∈ (startPoints ω σ).obj d) (i : Fin (d.unop.len + 1)) :
    (partAt ω σ z i).level = 0 := by
  rcases hz with hz | hz
  · exact Finset.mem_singleton.1 (hz (mem_levels.2 ⟨i, Or.inr (Or.inl rfl)⟩))
  · exact le_antisymm (hz i) (Fin.zero_le _)

omit [Quasicategory B] in
/-- A point outside those of level `0` has last levels `1` and ends at level `1`. -/
theorem of_notMem_startPoints {d : SimplexCategoryᵒᵖ} {z : (partPoints ω σ).obj d}
    (hz : z ∉ (startPoints ω σ).obj d) :
    z ∈ (endingPoints ω σ).obj d ∧ (partAt ω σ z (Fin.last _)).level = 1 := by
  let c := (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d z
  have h : (c.obj (Fin.last _)).level = 1 := Fin.eq_one_of_ne_zero _ fun h =>
    hz (Or.inr fun i => ((c.map (homOfLE (Fin.le_last i))).level_le.trans h.le))
  exact ⟨fun i => (h.ge.trans (c.obj (Fin.last _)).le_last).trans
    (c.map (homOfLE (Fin.le_last i))).last_le, h⟩

variable {H : (pointsOverParts (partsToBase ω β σ) (highParts 1) : SSet.{w}) ⊗ Δ[1] ⟶
    partPoints ω σ}
  (hH : IsMoveLift (partsToBase ω β σ) (isMove_raiseMap (k := 1)) H)

include hH in
/-- **A section from raised values.** -/
theorem exists_section_of_raisedValues (hp : InnerFibration p)
    (G : (startPoints ω σ : SSet.{w}) ⟶ E)
    (hG : G ≫ p = Subfunctor.ι _ ≫ partPoints.base ω β σ)
    (hGe : ∀ e, IsCoCartesianEdge p (G.app (op ⦋1⦌) e))
    (l : Δ[1] ⊗ (pointsOverParts (partsToBase ω β σ) (highParts 1) : SSet.{w}) ⟶ E)
    (hl : l ≫ p = lift (snd _ _) (fst _ _) ≫ H ≫ partPoints.base ω β σ)
    (hl₀ : ∀ (c : _) (d : SimplexCategoryᵒᵖ) (v : (partSpace ω (startPart c)).obj d) (hm : _),
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 _) ≫ l).app d
          ((toEndingPoints ω (x := startPart c) le_rfl ≫ toHighPoints β).app d v) =
        G.app d ⟨(toPoints ω σ (startPart c)).app d v, hm⟩)
    (hl₁ : ∀ e, IsCoCartesianEdge p
      ((lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) ≫ l).app (op ⦋1⦌) e))
    (hlE : ∀ u : (pointsOverParts (partsToBase ω β σ) (highParts 1) : SSet.{w}) _⦋0⦌,
      (((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ u.1).obj 0).level = 1 →
      IsCoCartesianEdge p (l.app _ (stdSimplex.objEquiv.symm (𝟙 _),
        (pointsOverParts (partsToBase ω β σ) (highParts 1) : SSet.{w}).σ 0 u)) ∧
      E.IsInvertibleEdge (l.app _ (stdSimplex.objEquiv.symm (𝟙 _),
        (pointsOverParts (partsToBase ω β σ) (highParts 1) : SSet.{w}).σ 0 u))) :
    ∃ s : partPoints ω σ ⟶ E, IsCorrespondenceSection ω β p σ s ∧
      (∀ (d : SimplexCategoryᵒᵖ) (z : (partPoints ω σ).obj d) (h : z ∈ (startPoints ω σ).obj d),
        s.app d z = G.app d ⟨z, h⟩) ∧
      (pointsOverParts (partsToBase ω β σ) (highParts 1)).ι ≫ s =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 _) ≫ l := by
  have := quasicategory_tensor_NFin B
  let P := pointsOverParts (partsToBase ω β σ) (highParts 1)
  let t₀ : (Δ[1] : SSet.{w}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let F₁ : (P : SSet.{w}) ⟶ E := lift (SSet.const t₀) (𝟙 _) ≫ l
  obtain ⟨F, hFG, hFl⟩ := exists_desc_sup (startPoints ω σ) P G F₁ fun d z hz hz' => by
    obtain ⟨⟨f, lv, la, h₁, h₂, r⟩, hx⟩ :
        ∃ x, ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d z).obj 0 = x :=
      ⟨_, rfl⟩
    obtain rfl : lv = 0 :=
      (congrArg SubOperation.level hx).symm.trans (level_eq_zero_of_mem_startPoints hz 0)
    obtain rfl : f = 0 := le_antisymm h₁ (Fin.zero_le _)
    obtain rfl : la = 1 := le_antisymm (Fin.le_last _)
      ((hz' 0).trans (congrArg SubOperation.last hx).le)
    obtain ⟨v, hv⟩ := exists_toPoints_eq z (x := startPart r) fun i => by
      obtain ⟨⟨f', lv', la', h₁', h₂', r'⟩, hx'⟩ :
          ∃ x, ((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d z).obj i = x :=
        ⟨_, rfl⟩
      obtain rfl : lv' = 0 :=
        (congrArg SubOperation.level hx').symm.trans (level_eq_zero_of_mem_startPoints hz i)
      obtain rfl : f' = 0 := le_antisymm h₁' (Fin.zero_le _)
      obtain rfl : la' = 1 := le_antisymm (Fin.le_last _)
        ((hz' i).trans (congrArg SubOperation.last hx').le)
      exact hx'.trans (congrArg startPart (eq_of_startPart_hom (eqToHom hx.symm ≫
        ((pullback.fst _ ω).app d z).map (homOfLE (Fin.zero_le i)) ≫ eqToHom hx')).symm)
    subst hv
    exact ((hl₀ r d v hz).symm)
  have hcover : ∀ {d : SimplexCategoryᵒᵖ} (z : (partPoints ω σ).obj d),
      z ∈ (startPoints ω σ ⊔ P).obj d := fun {d} z => by
    by_cases hz : z ∈ (startPoints ω σ).obj d
    · exact Or.inl hz
    · exact Or.inr (of_notMem_startPoints hz).1
  let s : partPoints ω σ ⟶ E := Subcomplex.lift (𝟙 _) (fun d z _ => hcover z) ≫ F
  have hsG : ∀ (d : SimplexCategoryᵒᵖ) (z : (partPoints ω σ).obj d)
      (h : z ∈ (startPoints ω σ).obj d), s.app d z = G.app d ⟨z, h⟩ := fun d z h => hFG d z h
  have hsl : P.ι ≫ s = F₁ := by
    ext d z
    exact hFl d z.1 z.2
  refine ⟨s, ⟨?_, fun e he => ?_⟩, hsG, hsl⟩
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
    change p.app d (F.app d ⟨z, hcover z⟩) = _
    rcases hcover z with hz | hz
    · exact (congrArg (p.app d) (hFG d z hz)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hG d) ⟨z, hz⟩)
    · refine (congrArg (p.app d) (hFl d z hz)).trans ?_
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hl d) _).trans ?_
      exact congrArg ((partPoints.base ω β σ).app d) (hH.app_zero (⟨z, hz⟩, _) fun _ => rfl)
  · by_cases hz : e ∈ (startPoints ω σ).obj _
    · rw [hsG _ e hz]
      exact hGe _
    obtain ⟨hP, h₁⟩ := of_notMem_startPoints hz
    have h₀ : (partAt ω σ e 0).level = 1 := he.trans h₁
    let z : (P : SSet.{w}) _⦋1⦌ := ⟨e, hP⟩
    change IsCoCartesianEdge p (F.app _ ⟨e, hcover e⟩)
    refine (congrArg (IsCoCartesianEdge p) (hFl _ e hP)).mpr ?_
    have hlev : ∀ i : Fin 2, (partAt ω σ e i).level = 1 := fun i => by
      fin_cases i
      exacts [h₀, h₁]
    have hδ : ∀ j : Fin 2, (((pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _
        ((P : SSet.{w}).δ j z).1).obj 0).level = 1 := fun j =>
      (congrArg SubOperation.level
        (obj_map (partsToBase ω β σ) (SimplexCategory.δ j).op e 0)).trans (hlev _)
    have h := isCoCartesianEdge_end_zero hp l z (hlE _ (hδ 1)).1 (hlE _ (hδ 0)).2 (by
      have h := hl₁ z
      rw [NatTrans.comp_app_apply] at h
      exact (congrArg (fun t => IsCoCartesianEdge p (l.app _ (t, z)))
        (const_app_one (A := (P : SSet.{w})) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) z)).mp h)
    exact (congrArg (fun t => IsCoCartesianEdge p (l.app _ (t, z)))
      (const_app_one (A := (P : SSet.{w})) t₀ z).symm).mp h

end LanglandsTheory
