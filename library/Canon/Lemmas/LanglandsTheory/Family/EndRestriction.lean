import Canon.Lemmas.LanglandsTheory.Family.BoxData
import Canon.Lemmas.LanglandsTheory.Family.PartValueFamilies
import Canon.Lemmas.LanglandsTheory.Sections.OperationTransport
import Canon.Lemmas.LanglandsSpectral.HK.Family.SplitMoves

/-!
# The points at level one deform onto those of the end

Over an edge of operators the points over the parts of an output at level one move, along paths
that stay in place in the base, onto the space of the part at the end.  Hence sections on them are
the sections on that space, by restriction.

## Main definitions and results

* `LanglandsTheory.toEnd`: the space of the end among the points at level one.
* `LanglandsTheory.isEquivalence_sectionsFunctor_toEnd`: restriction to it is an equivalence.
-/

universe w

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  InfinityCat LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {σ : ComposableArrows O 1}
  {B E W : SSet.{w}} (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B)
  (c : Fin (π.obj (σ.obj 1)).card)

/-- The space of the part at the end, among the points at level one. -/
def toEnd : partSpace ω (endPart c) ⟶ (outputPoints ω c : SSet.{w}) :=
  Subcomplex.lift (toPoints ω σ (endPart c)) (by
    rintro d _ ⟨v, rfl⟩ i
    exact Or.inr (fst_toPoints_obj (endPart c) v i))

/-- It is the inclusion of the points from the space. -/
@[reassoc]
theorem toEnd_ι : toEnd ω c ≫ (outputPoints ω c).ι = toPoints ω σ (endPart c) :=
  Subcomplex.lift_ι _ _

/-- It keeps the base. -/
theorem toEnd_base : toEnd ω c ≫ outputBase ω β c = partSpace.base ω β (endPart c) := by
  rw [outputBase, toEnd_ι_assoc]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ β) (toPoints_snd (endPart c)))

/-- Moving the parts at level one to the end is a move. -/
theorem isMove_toEnd : IsMove (K := outputOf c) (fun _ => endPart c) where
  unit := by
    rintro ⟨x, rfl | rfl⟩
    · exact ⟨⟨Fin.zero_le _, le_rfl, le_rfl, positionMap_map_self _ _⟩⟩
    · exact ⟨𝟙 _⟩
  monotone _ _ _ := ⟨𝟙 _⟩

variable {ω β}

/-- **Restriction of sections to the space of the end is an equivalence.** -/
theorem isEquivalence_sectionsFunctor_toEnd [Quasicategory (B ⊗ NFin.{w})]
    {p : E ⟶ B ⊗ NFin.{w}} (hp : IsCoCartesianFibration p) (hW : leftFibrations (lift ω β)) :
    (sectionsFunctor p (toEnd ω c) (toEnd_base ω β c)).IsEquivalence := by
  let O₁ : SSet.{w} := (outputPoints ω c : SSet.{w})
  let toK : O₁ ⟶ (partsIn σ (outputOf c) : SSet.{w}) :=
    Subcomplex.lift ((outputPoints ω c).ι ≫ pullback.fst _ ω) (by rintro d _ ⟨z, rfl⟩; exact z.2)
  let M := toK ▷ Δ[1] ≫ moveHomotopy (isMove_toEnd c)
  have hM₀ : ι₀ ≫ M = (outputPoints ω c).ι ≫ pullback.fst _ ω := by
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (ι₀_comp toK))).trans ?_
    rw [Category.assoc, ι₀_moveHomotopy]
    exact Subcomplex.lift_ι _ _
  obtain ⟨H, hH, -, hH₀⟩ := hW.exists_homotopy_lift (⊥ : (outputPoints ω c : SSet.{w}).Subcomplex).ι
    (lift (M ≫ nerveMap (SubOperation.toOperation σ)) (fst _ _ ≫ outputBase ω β c))
    (fst _ _ ≫ Subfunctor.ι _ ≫ (outputPoints ω c).ι ≫ pullback.snd _ _)
    ((outputPoints ω c).ι ≫ pullback.snd _ _)
    (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim)
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, Category.assoc, Category.assoc, lift_fst, lift_fst,
          reassoc_of% hM₀, pullback.condition]
      · rw [Category.assoc, Category.assoc, Category.assoc, lift_snd, lift_snd, ι₀_fst_assoc])
    (by ext d x; exact x.2.elim)
  have hHω : H ≫ ω = M ≫ nerveMap (SubOperation.toOperation σ) := by
    simpa using hH =≫ fst _ _
  have hHβ : H ≫ β = fst _ _ ≫ outputBase ω β c := by simpa using hH =≫ snd _ _
  let Φ₀ : O₁ ⊗ Δ[1] ⟶ partPoints ω σ := pullback.lift M H hHω.symm
  have hmem : Subcomplex.range Φ₀ ≤ outputPoints ω c := by
    rintro d _ ⟨z, rfl⟩
    exact (congrArg (fun F => F ∈ (partsIn σ (outputOf c)).obj d) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.lift_fst M H hHω.symm) d) z)).mpr
      (moveHomotopy_mem_partsIn (isMove_toEnd c) (fun _ _ => Or.inr rfl)
        ((toK ▷ Δ[1]).app d z) z.1.2)
  let Φ : O₁ ⊗ Δ[1] ⟶ O₁ := Subcomplex.lift Φ₀ hmem
  have hΦ : Φ ≫ outputBase ω β c = fst _ _ ≫ outputBase ω β c := by
    rw [outputBase, Subcomplex.lift_ι_assoc, pullback.lift_snd_assoc]
    exact hHβ
  have hΦ₀ : ι₀ ≫ Φ = 𝟙 O₁ := by
    rw [← cancel_mono (outputPoints ω c).ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    exact pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, hM₀])
      (by rw [Category.assoc, pullback.lift_snd, hH₀])
  obtain ⟨r, hr⟩ := exists_factor_toPoints (x := endPart c) (ι₁ ≫ Φ₀) fun d z k => by
    refine (congrArg (fun F => F.obj k) (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_fst M H hHω.symm) d) ((ι₁ : O₁ ⟶ _ ⊗ (Δ[1] : SSet.{w})).app d z))).trans ?_
    exact (moveHomotopy_obj (isMove_toEnd c)
      ((toK ▷ Δ[1]).app d ((ι₁ : O₁ ⟶ _ ⊗ (Δ[1] : SSet.{w})).app d z)) k).trans
        (moveObj_one (μ := fun _ => endPart c) _)
  have hrΦ : r ≫ toEnd ω c = ι₁ ≫ Φ := by
    rw [← cancel_mono (outputPoints ω c).ι, Category.assoc, toEnd_ι, hr, Category.assoc,
      Subcomplex.lift_ι]
  have hrb : r ≫ partSpace.base ω β (endPart c) = outputBase ω β c := by
    rw [← toEnd_base ω β c, ← Category.assoc, hrΦ, Category.assoc, hΦ, ι₁_fst_assoc]
  obtain ⟨Ψ, hΨ'⟩ := exists_factor_toPoints (x := endPart c) (toEnd ω c ▷ Δ[1] ≫ Φ₀) fun d z k => by
    refine (congrArg (fun F => F.obj k) (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_fst M H hHω.symm) d) ((toEnd ω c ▷ Δ[1]).app d z))).trans ?_
    refine (moveHomotopy_obj (isMove_toEnd c)
      ((toK ▷ Δ[1]).app d ((toEnd ω c ▷ Δ[1]).app d z)) k).trans ?_
    rw [moveObj]
    split_ifs
    · exact fst_toPoints_obj (endPart c) z.1 k
    · rfl
  have hΨi : Ψ ≫ toEnd ω c = toEnd ω c ▷ Δ[1] ≫ Φ := by
    rw [← cancel_mono (outputPoints ω c).ι, Category.assoc, toEnd_ι, hΨ', Category.assoc,
      Subcomplex.lift_ι]
  have hΨ : Ψ ≫ partSpace.base ω β (endPart c) = fst _ _ ≫ partSpace.base ω β (endPart c) := by
    rw [← toEnd_base ω β c, ← Category.assoc, hΨi, Category.assoc, hΦ, whiskerRight_fst_assoc]
  have hmono : Mono (toEnd ω c) := by
    have : Mono (toPoints ω σ (endPart c)) := by
      rw [NatTrans.mono_iff_mono_app]
      exact fun d => (mono_iff_injective _).2 (toPoints_app_injective (endPart c) d)
    exact mono_of_mono_fac (toEnd_ι ω c)
  have hΨ₀ : ι₀ ≫ Ψ = 𝟙 _ := by
    rw [← cancel_mono (toEnd ω c), Category.assoc, hΨi, Category.id_comp, ← Category.assoc,
      ι₀_comp, Category.assoc, hΦ₀, Category.comp_id]
  have hΨ₁ : ι₁ ≫ Ψ = toEnd ω c ≫ r := by
    rw [← cancel_mono (toEnd ω c), Category.assoc, hΨi, Category.assoc, hrΦ, ← Category.assoc,
      ← Category.assoc, ι₁_comp]
  obtain ⟨η⟩ := Sections.nonempty_sectionsFunctor_iso (p := p) hp Φ hΦ hΦ₀ hrΦ.symm
    (Category.id_comp (outputBase ω β c)) (by rw [Category.assoc, toEnd_base, hrb])
  obtain ⟨ε⟩ := Sections.nonempty_sectionsFunctor_iso (p := p) hp Ψ hΨ hΨ₀ hΨ₁
    (Category.id_comp (partSpace.base ω β (endPart c))) (by rw [Category.assoc, hrb, toEnd_base])
  exact Functor.IsEquivalence.mk' (sectionsFunctor p r hrb)
    ((eqToIso (Sections.sectionsFunctor_id _).symm) ≪≫ η ≪≫
      eqToIso (sectionsFunctor_comp p (toEnd ω c) (toEnd_base ω β c) r hrb).symm)
    (eqToIso (sectionsFunctor_comp p r hrb (toEnd ω c) (toEnd_base ω β c)) ≪≫ ε.symm ≪≫
      eqToIso (Sections.sectionsFunctor_id _))

end LanglandsTheory

end
