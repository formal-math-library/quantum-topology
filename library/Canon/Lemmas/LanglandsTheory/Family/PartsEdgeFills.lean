import Canon.Lemmas.LanglandsTheory.Family.LiftsAlongParts
import Canon.Lemmas.LanglandsSpectral.HK.Family.OutputTriangles
import Canon.Lemmas.LanglandsSpectral.HK.Family.SpineExtends

/-!
# Edges over an operator with backward lifts along its parts

The deformation to lowered parts only needs backward lifts along the maps that lower parts.  So an
edge of the family on correspondences that is coCartesian at every level fills the horns over its
image as soon as the spaces lift backwards along the arrows between the parts of its operator.

See more: Lurie, *Higher algebra*, 2.1.2.

## Main results

* `LanglandsTheory.extendsFixing_of_lowering`: sections extend from the lowered parts.
* `LanglandsTheory.extendsFromEdge_of_liftsAlongParts`: the edge is universal on triangles.
* `LanglandsTheory.fillsHornsOverEdge_of_liftsAlongParts`: it fills the horns over its image.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.MarkedPair LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}

section Lowering

variable {n : ℕ} {σ : ComposableArrows O n} {g : Fin (n + 1) →o Fin (n + 1)} (hg : ∀ l, g l ≤ l)
  (hlow : LiftsBackwardsAlong ω β fun a => ∃ x : SubOperation π σ, a = (lowerArrows hg).obj x)

include hlow in
/-- The deformation of the points over the parts to the lowered ones. -/
theorem exists_lowerHomotopy_of_liftsAlong :
    ∃ H : (Δ[1] : SSet.{w}) ⊗ partPoints ω σ ⟶ partPoints ω σ,
      atTime 1 (partPoints ω σ) ≫ H = 𝟙 _ ∧
      ∀ (d : SimplexCategoryᵒᵖ) (z : ((Δ[1] : SSet.{w}) ⊗ partPoints ω σ).obj d)
        (i : Fin (d.unop.len + 1)), partAt ω σ (H.app d z) i =
          if SSet.stdSimplex.asOrderHom z.1 i = 0 then lowerPart hg (partAt ω σ z.2 i)
          else partAt ω σ z.2 i := by
  let C := partPoints ω σ
  let q : C ⟶ nerve (SubOperation π σ) := pullback.fst _ ω
  obtain ⟨l, hl₁, -, hlω, -⟩ := hlow (q ≫ nerveMap (lowerArrows hg))
    (fun c => ⟨(q.app _ c).obj 0, rfl⟩) ⊥ (pullback.snd _ ω)
    (pullback.condition.symm.trans (Category.assoc q (nerveMap (lowerArrows hg))
      (nerveMap Arrow.rightFunc)).symm)
    (by ext d ⟨⟨_, h⟩, _⟩; exact h.elim)
  let H : C ⊗ Δ[1] ⟶ C := pullback.lift (q ▷ Δ[1] ≫ InfinityCat.nerveHomotopy (lowerTrans hg)) l (by
    rw [Category.assoc, hlω, ← nerveArrowCylinder_lowerArrows]
    change q ▷ Δ[1] ≫ nerveMap (lowerArrows hg) ▷ Δ[1] ≫ _ = _
    rw [← comp_whiskerRight_assoc])
  have hfst : H ≫ q = q ▷ Δ[1] ≫ InfinityCat.nerveHomotopy (lowerTrans hg) :=
    pullback.lift_fst _ _ _
  refine ⟨lift (snd _ _) (fst _ _) ≫ H, ?_, fun d z i => ?_⟩
  · have e : atTime 1 C ≫ lift (snd _ _) (fst _ _) = ι₁ := by ext <;> rfl
    rw [← Category.assoc, e]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.id_comp, hfst, ι₁_comp_assoc, ι₁_nerveHomotopy]
      rfl
    · rw [Category.assoc, Category.id_comp, pullback.lift_snd, hl₁]
  · refine (congrArg (fun y => y.obj i)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hfst d)
        ((z.2, z.1) : (C ⊗ Δ[1]).obj d))).trans ?_
    exact obj_nerveHomotopy_lower hg (q.app d z.2) z.1 i

variable [Quasicategory (B ⊗ NFin.{w})]

include hlow in
/-- **Sections extend from the lowered parts**, where the spaces lift along lowering. -/
theorem extendsFixing_of_lowering (hp : IsCoCartesianFibration p)
    {R : SubOperation π σ → SubOperation π σ → Prop} (hR : ∀ x, R (lowerPart hg x) x)
    (hR' : ∀ x y, R x y → R (lowerPart hg x) (lowerPart hg y))
    {A : (nerve (SubOperation π σ)).Subcomplex}
    (h₀ : ∀ (d : SimplexCategoryᵒᵖ) (z : (nerve (SubOperation π σ)).obj d),
      z ⋙ lowerFunctor hg ∈ A.obj d)
    (hA : ∀ (d : SimplexCategoryᵒᵖ) (z : (nerve (SubOperation π σ)).obj d)
      (t : (Δ[1] : SSet.{w}).obj d), z ∈ A.obj d →
        (InfinityCat.nerveHomotopy (lowerTrans hg)).app d (z, t) ∈ A.obj d)
    {P₀ : (partPoints ω σ).Subcomplex} {d : (P₀ : SSet.{w}) ⟶ E}
    (hP₀ : P₀ ≤ A.preimage (pullback.fst _ ω)) :
    ExtendsFixing p (partPoints.base ω β σ)
      {e | R (partAt ω σ e 0) (partAt ω σ e 1)} d (A.preimage (pullback.fst _ ω)) ⊤ := by
  obtain ⟨H, h₁, hobj⟩ := exists_lowerHomotopy_of_liftsAlong hg hlow
  refine ExtendsFixing.of_deformation hp _ hP₀ H h₁ ?_ ?_ (fun c => ?_) fun e he => ?_
  · rintro Δ _ ⟨x, rfl⟩
    refine (congrArg (· ∈ A.obj Δ) (chain_ext fun i => ?_)).mpr
      (h₀ Δ ((pullback.fst _ ω : partPoints ω σ ⟶ _).app Δ x))
    exact (hobj Δ _ i).trans (if_pos rfl)
  · rintro Δ _ ⟨⟨t, x, hx⟩, rfl⟩
    refine (congrArg (· ∈ A.obj Δ) (chain_ext fun i => ?_)).mpr (hA Δ _ t hx)
    exact (hobj Δ (t, x) i).trans (obj_nerveHomotopy_lower hg _ t i).symm
  · change R (partAt ω σ _ 0) (partAt ω σ _ 1)
    refine (congrArg₂ R (hobj _ _ 0) (hobj _ _ 1)).mpr ?_
    have e : ∀ k, partAt ω σ ((partPoints ω σ).σ 0 c) k = partAt ω σ c 0 := fun k =>
      (partAt_map ω σ (SimplexCategory.σ 0).op c k).trans
        (congrArg _ (Subsingleton.elim (α := Fin 1) _ _))
    rw [e, e]
    exact hR _
  · change R (partAt ω σ _ 0) (partAt ω σ _ 1)
    have h := hobj _ ((atTime 0 (partPoints ω σ)).app _ e)
    exact ((h 0).trans (if_pos rfl)).symm ▸ ((h 1).trans (if_pos rfl)).symm ▸ hR' _ _ he

end Lowering

variable [Quasicategory B] (hW : leftFibrations (lift ω β))
  (hp : IsCoCartesianFibration p) (hpart : HasPartitionExtensions p)

include hW hp hpart

/-- **An edge coCartesian at every level is universal on the chains of two operators that start
with it and whose parts have backward lifts.** -/
theorem extendsFromEdge_of_liftsAlongParts {e : (correspondenceFamily ω β p) _⦋1⦌}
    (he : ∀ x, IsCoCartesianEdge p (e.2.1.app (op ⦋1⦌) x)) (τ : ComposableArrows O 2)
    (hlow : LiftsAlongParts ω β τ) : ExtendsFromEdge ω β p e τ := by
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
      (extendsFixing_of_lowering (g := lowerFirst) lowerFirst_le (hlow.lowering lowerFirst_le) hp
        (A := A)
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

/-- **An edge coCartesian at every level fills the horns over its image**, where the spaces lift
backwards along the arrows between the parts of its operator. -/
theorem fillsHornsOverEdge_of_liftsAlongParts {e : (correspondenceFamily ω β p) _⦋1⦌}
    (hlow : LiftsAlongParts ω β e.1)
    (he : ∀ x, IsCoCartesianEdge p (e.2.1.app (op ⦋1⦌) x)) :
    FillsHornsOverEdge (correspondenceFamily.proj ω β p) e :=
  have := quasicategory_tensor_NFin B
  fillsHornsOverEdge_of_extends hp (extendsFromSpines_of_leftFibration hW hp hpart)
    (extendsFromEdge_of_liftsAlongParts hW hp hpart he _ (hlow.restrict _))

end LanglandsTheory

end
