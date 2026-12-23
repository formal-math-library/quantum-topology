import Canon.Lemmas.LanglandsSpectral.HK.Family.CoCartesianEdgeCriterion
import Canon.Lemmas.LanglandsSpectral.HK.Family.LowLevelExtension
import Canon.Lemmas.LanglandsSpectral.HK.Family.LoweredParts

/-!
# Edges that are coCartesian at every level, over spaces that depend only on the output

Where the spaces over the operations depend only on the output, an edge of the family on
correspondences whose section sends every edge to a coCartesian one is universal on every chain of
two operators that starts with it: sections extend to the parts of level `0`, and from there along
the lowering of the first two levels.

## Main results

* `LanglandsSpectral.extendsFromEdge_of_coCartesian`
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.MarkedPair

noncomputable section

namespace LanglandsSpectral

/-- Marked sections that are marked for more edges extend as those. -/
theorem ExtendsFixing.of_marking {X S C : SSet.{w}} {p : X ⟶ S} {v : C ⟶ S}
    {M M' : Set (C _⦋1⦌)} {P₀ P Q : C.Subcomplex} {d : (P₀ : SSet.{w}) ⟶ X}
    (h : ExtendsFixing p v M' d P Q) (hM : M ⊆ M')
    (hup : ∀ (T : SSet.{w}) (T' : T.Subcomplex) (f : (rim P Q T' : SSet.{w}) ⟶ X),
      IsMarkedSection p v M f → IsFixedOn d f → IsMarkedSection p v M' f) :
    ExtendsFixing p v M d P Q :=
  ⟨h.base, h.le, fun T T' f hf hfd => by
    obtain ⟨F, hF, hFf⟩ := h.extend T T' f (hup T T' f hf hfd) hfd
    exact ⟨F, ⟨hF.comp, fun e he ht => hF.edge e (hM he) ht⟩, hFf⟩⟩

/-- A marked section is a section over the parts at each parameter in the smaller member. -/
theorem IsMarkedSection.exists_section {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}}
    {B E W T : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
    {n : ℕ} {σ : ComposableArrows O n} {P : (partPoints ω σ).Subcomplex} {T' : T.Subcomplex}
    {f : (rim P ⊤ T' : SSet.{w}) ⟶ E}
    (hf : IsMarkedSection p (partPoints.base ω β σ) (levelEdges ω σ) f)
    {t : T _⦋0⦌} (ht : t ∈ T'.obj _) :
    ∃ s : partPoints ω σ ⟶ E, IsCorrespondenceSection ω β p σ s ∧
      ∀ (e : (partPoints ω σ) _⦋1⦌) (h : (e, T.σ 0 t) ∈ (rim P ⊤ T').obj _),
        s.app _ e = f.app _ ⟨(e, T.σ 0 t), h⟩ := by
  have hmem : ∀ {Δ : SimplexCategoryᵒᵖ} (x : (partPoints ω σ).obj Δ),
      (lift (𝟙 (partPoints ω σ)) (SSet.const t)).app Δ x ∈ (rim P ⊤ T').obj Δ := fun x =>
    mem_rim.2 ⟨trivial, Or.inl (T'.map _ ht)⟩
  let i : partPoints ω σ ⟶ (rim P ⊤ T' : SSet.{w}) := Subcomplex.lift (lift (𝟙 _) (SSet.const t))
    (by rintro Δ _ ⟨x, rfl⟩; exact hmem x)
  have hi : ∀ e : (partPoints ω σ) _⦋1⦌, ((i.app _ e).1.2 : T _⦋1⦌) = T.σ 0 t := fun e =>
    const_app_one (A := partPoints ω σ) t e
  refine ⟨i ≫ f, ⟨by rw [Category.assoc, hf.comp]; rfl, fun e he => hf.edge _ he ⟨t, hi e⟩⟩,
    fun e h => congrArg (f.app _) (Subtype.ext (Prod.ext rfl (hi e)))⟩

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}

/-- The levels lowered on the first two levels of a chain of two operators. -/
def lowerFirst : Fin 3 →o Fin 3 where
  toFun := ![0, 0, 2]
  monotone' := by decide

/-- Lowering the first two levels goes below. -/
theorem lowerFirst_le : ∀ l, lowerFirst l ≤ l := by decide

/-- The classes of levels of the two faces at the first level. -/
abbrev firstFaces : LowerSet (Finset (Fin 3)) :=
  LowerSet.Iic {0, 1} ⊔ LowerSet.Iic {0, 2}

/-- A chain whose parts have their levels in a set has its levels there. -/
theorem levels_subset {n m : ℕ} {σ : ComposableArrows O n}
    {z : ComposableArrows (SubOperation π σ) m} {S : Finset (Fin (n + 1))}
    (h : ∀ i, (z.obj i).first ∈ S ∧ (z.obj i).level ∈ S ∧ (z.obj i).last ∈ S) :
    levels σ z ⊆ S := fun l hl => by
  obtain ⟨i, hi⟩ := mem_levels.1 hl
  rcases hi with rfl | rfl | rfl
  exacts [(h i).1, (h i).2.1, (h i).2.2]

variable [Quasicategory B] (hW : leftFibrations (lift ω β)) (hO : LiftsAlongOutputs ω β)
  (hp : IsCoCartesianFibration p) (hpart : HasPartitionExtensions p)

include hW hO hp hpart

/-- **An edge that is coCartesian at every level is universal on every chain of two operators.** -/
theorem extendsFromEdge_of_coCartesian {e : (correspondenceFamily ω β p) _⦋1⦌}
    (he : ∀ x, IsCoCartesianEdge p (e.2.1.app (op ⦋1⦌) x)) (τ : ComposableArrows O 2) :
    ExtendsFromEdge ω β p e τ := by
  intro s hs d hd
  subst hs
  have := quasicategory_tensor_NFin B
  let A : (nerve (SubOperation π τ)).Subcomplex :=
    levelsIn τ firstFaces ⊔ partsIn τ (lowParts 0)
  have h01 : ((partLevels ω τ).part {0, 1}) ⊔ (partLevels ω τ).part {0, 2} =
      (levelsIn τ firstFaces).preimage (pullback.fst _ ω) := rfl
  rw [h01]
  have hS : IsSplitBelow (0 : Fin 3) firstFaces :=
    ⟨Or.inl (show Finset.Iic (0 : Fin 3) ⊆ {0, 1} by decide), fun S hS => hS.imp
      (fun h => Finset.insert_subset (by decide) h) fun h => Finset.insert_subset (by decide) h⟩
  refine ExtendsFixing.trans (extendsFixing_lowParts ω β τ hW hp hpart hS d
    fun Δ z hz => Or.inl hz) (ExtendsFixing.of_marking
      (extendsFixing_of_lower (g := lowerFirst) lowerFirst_le hp hO (A := A)
        (R := fun x y => x.level = y.level ∨ (x.level ≤ 1 ∧ y.level ≤ 1))
        (fun x => (by decide : ∀ l : Fin 3, lowerFirst l = l ∨ (lowerFirst l ≤ 1 ∧ l ≤ 1)) _)
        (fun x y => (by decide : ∀ a b : Fin 3, (a = b ∨ (a ≤ 1 ∧ b ≤ 1)) →
          (lowerFirst a = lowerFirst b ∨ (lowerFirst a ≤ 1 ∧ lowerFirst b ≤ 1))) _ _)
        (fun Δ z => ?_) (fun Δ z t hz => ?_) fun Δ z hz => Or.inl (Or.inl hz))
      (fun x hx => Or.inl hx) fun T T' f hf hfd => ⟨hf.comp, fun x hx hdeg => ?_⟩)
  · -- the lowered parts have level `0` or end at the last level
    by_cases h : ∀ i, (z.obj i).level ≤ 1
    · exact Or.inr fun i => ((by decide : ∀ l : Fin 3, l ≤ 1 → lowerFirst l ≤ 0) _ (h i))
    obtain ⟨i, hi⟩ := not_forall.1 h
    have hi₂ : ((z.obj i).level : Fin 3) = 2 :=
      (by decide : ∀ l : Fin 3, ¬ l ≤ 1 → l = 2) _ hi
    have hlast : ∀ j, (z.obj j).last = (2 : Fin 3) := fun j => le_antisymm (Fin.le_last _) (by
      rcases le_total j i with hji | hij
      · exact (hi₂ ▸ (z.obj i).le_last).trans (z.map (homOfLE hji)).last_le
      · exact ((hi₂ ▸ le_rfl : (2 : Fin 3) ≤ (z.obj i).level).trans
          (z.map (homOfLE hij)).level_le).trans (z.obj j).le_last)
    refine Or.inl (Or.inr (levels_subset fun j => ⟨Finset.mem_insert_self (0 : Fin 3) _, ?_, ?_⟩))
    · exact (by decide : ∀ l : Fin 3, lowerFirst l ∈ ({0, 2} : Finset (Fin 3))) _
    · change (z.obj j).last ∈ _
      rw [hlast j]
      decide
  · rcases hz with (hz | hz) | hz
    · refine Or.inl (Or.inl (levels_subset fun i => ?_))
      rw [obj_nerveHomotopy_lower]
      have hl : ∀ l, l = (z.obj i).first ∨ l = (z.obj i).level ∨ l = (z.obj i).last →
          l ∈ ({0, 1} : Finset (Fin 3)) := fun l h => hz (mem_levels.2 ⟨i, h⟩)
      split_ifs
      · exact ⟨Finset.mem_insert_self (0 : Fin 3) _,
          (by decide : ∀ l : Fin 3, l ∈ ({0, 1} : Finset (Fin 3)) →
          lowerFirst l ∈ ({0, 1} : Finset (Fin 3))) _ (hl _ (Or.inr (Or.inl rfl))),
          hl _ (Or.inr (Or.inr rfl))⟩
      · exact ⟨hl _ (Or.inl rfl), hl _ (Or.inr (Or.inl rfl)), hl _ (Or.inr (Or.inr rfl))⟩
    · refine Or.inl (Or.inr (levels_subset fun i => ?_))
      rw [obj_nerveHomotopy_lower]
      have hl : ∀ l, l = (z.obj i).first ∨ l = (z.obj i).level ∨ l = (z.obj i).last →
          l ∈ ({0, 2} : Finset (Fin 3)) := fun l h => hz (mem_levels.2 ⟨i, h⟩)
      split_ifs
      · exact ⟨Finset.mem_insert_self (0 : Fin 3) _,
          (by decide : ∀ l : Fin 3, lowerFirst l ∈ ({0, 2} : Finset (Fin 3))) _,
          hl _ (Or.inr (Or.inr rfl))⟩
      · exact ⟨hl _ (Or.inl rfl), hl _ (Or.inr (Or.inl rfl)), hl _ (Or.inr (Or.inr rfl))⟩
    · refine Or.inr fun i => ?_
      rw [obj_nerveHomotopy_lower]
      split_ifs
      · exact (lowerFirst_le _).trans (hz i)
      · exact hz i
  · -- the edges between levels at most `1` go to coCartesian edges
    rcases hx with hx | hx
    · exact hf.edge x hx hdeg
    have hd' : ∀ (a : (partPoints ω τ) _⦋1⦌) (h : a ∈ ((partLevels ω τ).part {0, 1}).obj _),
        IsCoCartesianEdge p (d.app _ ⟨a, h⟩) := fun a h => by
      obtain ⟨b, rfl⟩ := exists_restrict_eq ω τ (τ := (SimplexCategory.δ 2).toOrderHom)
        Fin.succAbove_right_injective (z := a) fun l hl => by
          rcases Finset.mem_insert.1 (h hl) with rfl | h'
          · exact ⟨0, rfl⟩
          · exact ⟨1, (Finset.mem_singleton.1 h').symm⟩
      rw [hd _ b h]
      exact he b
    rcases (mem_rim.1 x.2).2 with hT | ((hA | hA) | hA)
    · obtain ⟨t, ht⟩ := hdeg
      have ht' : t ∈ T'.obj _ := by
        have h : T.map (SimplexCategory.δ 1).op (T.σ 0 t) ∈ T'.obj _ :=
          T'.map (SimplexCategory.δ 1).op (ht ▸ hT)
        rwa [show T.map (SimplexCategory.δ 1).op (T.σ 0 t) = t from
          δ_comp_σ_succ_apply (i := (0 : Fin 1)) t] at h
      obtain ⟨st, hst, hstf⟩ := hf.exists_section ht'
      have hmem : (x.1.1, T.σ 0 t) ∈ (rim (A.preimage (pullback.fst _ ω)) ⊤ T').obj _ :=
        mem_rim.2 ⟨trivial, Or.inl (T'.map _ ht')⟩
      have hxt : x = ⟨(x.1.1, T.σ 0 t), hmem⟩ := Subtype.ext (Prod.ext rfl ht)
      refine (congrArg (fun y => IsCoCartesianEdge p (f.app _ y)) hxt).mpr ?_
      refine (congrArg (IsCoCartesianEdge p) (hstf x.1.1 hmem)).mp ?_
      refine isCoCartesianEdge_of_lowParts ω β τ hW hp hpart hst (k := 1) (fun a ha => ?_) _
        fun i => ?_
      · have ha' : a ∈ ((partLevels ω τ).part {0, 1}).obj _ := fun l hl =>
          (by decide : ∀ l : Fin 3, l ∈ Finset.Iic (1 : Fin 3) → l ∈ ({0, 1} : Finset (Fin 3))) _
            (ha hl)
        have hmem' : (a, T.σ 0 t) ∈ (rim (A.preimage (pullback.fst _ ω)) ⊤ T').obj _ :=
          mem_rim.2 ⟨trivial, Or.inl (T'.map _ ht')⟩
        rw [hstf a hmem', hfd _ ⟨_, hmem'⟩ ha']
        exact hd' a ha'
      · fin_cases i
        exacts [hx.1, hx.2]
    · rw [hfd _ x hA]
      exact hd' _ hA
    · refine hf.edge x ?_ hdeg
      have h : ∀ i, (partAt ω τ x.1.1 i).level ∈ ({0, 2} : Finset (Fin 3)) := fun i =>
        hA (mem_levels.2 ⟨i, Or.inr (Or.inl rfl)⟩)
      exact (by decide : ∀ a b : Fin 3, a ∈ ({0, 2} : Finset (Fin 3)) →
        b ∈ ({0, 2} : Finset (Fin 3)) → a ≤ 1 → b ≤ 1 → a = b) _ _ (h 0) (h 1) hx.1 hx.2
    · refine hf.edge x ?_ hdeg
      exact le_antisymm ((hA 0).trans (Fin.zero_le _)) ((hA 1).trans (Fin.zero_le _))

end LanglandsSpectral
