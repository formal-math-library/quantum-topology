import Canon.Lemmas.InfinityCat.CompactObjects.PathModel
import Canon.Lemmas.InfinityCat.Filtered.CommaLeft
import Canon.Lemmas.InfinityCat.UnderVertex.Basic

/-!
# Compactness in terms of the slim arrows out of an object

The arrows out of a vertex `a` of a quasicategory, as edges in the arrow space, are a deformation
retract over their targets of the simplices of one dimension more with first vertex `a`.  Both
are left fibrations, and the two comparisons are read off the contractions: the edge of an arrow
lifts to a path from the degenerate edge, and the contraction of a simplex gives an edge.  So `a`
is compact as soon as, for colimit cocones on small filtered diagrams, the slim arrows to the
values of the diagram are the whole of those to the cocone up to weak equivalence.

## Main results

* `InfinityCat.underVertex.exists_comma_retract`: the retraction.
* `InfinityCat.isCardinalCompact_of_underVertex`: the criterion.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C : SSet.{u}}

open SSet.Eventual (intervalMax)

namespace underVertex

/-- The greater of a point and the initial one is the point. -/
theorem lift_intervalMax_zero {T : SSet.{u}} (f : T ⟶ Δ[1]) :
    lift f (const (stdSimplex.obj₀Equiv.symm 0)) ≫ intervalMax = f ∧
      lift (const (stdSimplex.obj₀Equiv.symm 0)) f ≫ intervalMax = f := by
  constructor <;> refine SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    stdSimplex.objEquiv.injective ?_ <;> ext i : 3
  · exact max_eq_left (Fin.zero_le _)
  · exact max_eq_right (Fin.zero_le _)

/-- The greater of a point and the final one is final. -/
theorem lift_intervalMax_one {T : SSet.{u}} (f : T ⟶ Δ[1]) :
    lift f (const (stdSimplex.obj₀Equiv.symm 1)) ≫ intervalMax =
        const (stdSimplex.obj₀Equiv.symm 1) ∧
      lift (const (stdSimplex.obj₀Equiv.symm 1)) f ≫ intervalMax =
        const (stdSimplex.obj₀Equiv.symm 1) := by
  constructor <;> refine SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    stdSimplex.objEquiv.injective ?_ <;> ext i : 3
  · exact max_eq_right (Fin.le_last _)
  · exact max_eq_left (Fin.le_last _)

variable [Quasicategory C] (a : C _⦋0⦌)

/-- The arrows out of `a` are a deformation retract over their targets of the simplices with
first vertex `a`. -/
theorem exists_comma_retract :
    ∃ (Φ : comma (const (X := (Δ[0] : SSet.{u})) a) (𝟙 C) ⟶ underVertex a)
      (Ψ : underVertex a ⟶ comma (const (X := (Δ[0] : SSet.{u})) a) (𝟙 C))
      (H : comma (const (X := (Δ[0] : SSet.{u})) a) (𝟙 C) ⊗ Δ[1] ⟶
        comma (const (X := (Δ[0] : SSet.{u})) a) (𝟙 C)),
      Φ ≫ forget a = comma.toProd _ _ ≫ snd _ _ ∧
        Ψ ≫ comma.toProd _ _ ≫ snd _ _ = forget a ∧
        ι₀ ≫ H = Φ ≫ Ψ ∧ ι₁ ≫ H = 𝟙 _ ∧
        H ≫ comma.toProd _ _ ≫ snd _ _ = fst _ _ ≫ comma.toProd _ _ ≫ snd _ _ := by
  let M := comma (const (X := (Δ[0] : SSet.{u})) a) (𝟙 C)
  let P : M ⟶ (Δ[0] : SSet.{u}) ⊗ C := comma.toProd _ _
  let μ : M ⟶ C := P ≫ snd _ _
  let c : M ⊗ Δ[1] ⟶ C := commaCylinder (𝟙 M)
  have hc₀ : ι₀ ≫ c = const a := by
    rw [ι₀_commaCylinder, Category.id_comp, comp_const, comp_const]
  have hc₁ : ι₁ ≫ c = μ := by
    rw [ι₁_commaCylinder, Category.id_comp, Category.comp_id]
  have hπ := leftFibrations_forget a
  have hμ : leftFibrations μ := leftFibrations_comma_const_snd a (𝟙 C)
  obtain ⟨L, hL, -, hL₀⟩ := hπ.exists_homotopy_lift (⊥ : M.Subcomplex).ι c
    ((⊥ : M.Subcomplex).ι ▷ _ ≫ const (idVertex a)) (const (idVertex a))
    (by ext n ⟨⟨_, hx⟩, _⟩; exact hx.elim)
    (by rw [const_comp, forget_idVertex, hc₀])
    (by ext n ⟨_, hx⟩; exact hx.elim)
  let Φ : M ⟶ underVertex a := ι₁ ≫ L
  have hΦ : Φ ≫ forget a = μ := by rw [Category.assoc, hL, hc₁]
  let k : underVertex a ⊗ Δ[1] ⟶ C := collapse a ≫ forget a
  have hk₀ : ι₀ ≫ k = const a := by
    rw [← Category.assoc, ι₀_collapse, const_comp, forget_idVertex]
  have hk₁ : ι₁ ≫ k = forget a := by
    rw [← Category.assoc, ι₁_collapse, Category.id_comp]
  obtain ⟨Ψ, hΨc, hΨP⟩ := exists_commaCylinder_eq (p := const (X := (Δ[0] : SSet.{u})) a)
    (q := 𝟙 C) (lift (stdSimplex.isTerminalObj₀.from _) (forget a)) k
    (by rw [hk₀, lift_fst_assoc, comp_const])
    (by rw [hk₁, lift_snd_assoc, Category.comp_id])
  have hΨ : Ψ ≫ μ = forget a := by rw [← Category.assoc, hΨP, lift_snd]
  have hP : ∀ {T : SSet.{u}} {f g : T ⟶ M}, f ≫ μ = g ≫ μ → f ≫ P = g ≫ P := fun {T f g} h ↦
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by rw [Category.assoc, Category.assoc]; exact h)
  -- the square contracting the paths of the lift
  let G : (M ⊗ Δ[1]) ⊗ Δ[1] ⟶ C := L ▷ Δ[1] ≫ k
  have hG₀ : ι₀ ≫ G = const a := by rw [ι₀_comp_assoc, hk₀, comp_const]
  have hG₁ : ι₁ ≫ G = c := by rw [ι₁_comp_assoc, hk₁, hL]
  have hGs₀ : ι₀ ▷ Δ[1] ≫ G = const a := by
    rw [← comp_whiskerRight_assoc, hL₀, ← Category.assoc, const_collapse, const_comp,
      forget_idVertex]
  have hGs₁ : ι₁ ▷ Δ[1] ≫ G = Φ ▷ Δ[1] ≫ k := by rw [← comp_whiskerRight_assoc]
  let η₁ : (M ⊗ Δ[1]) ⊗ Δ[1] ⟶ (M ⊗ Δ[1]) ⊗ Δ[1] :=
    lift (lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ intervalMax)) (snd _ _)
  let η₂ : (M ⊗ Δ[1]) ⊗ Δ[1] ⟶ (M ⊗ Δ[1]) ⊗ Δ[1] :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ intervalMax)
  let δ : M ⊗ Δ[1] ⟶ (M ⊗ Δ[1]) ⊗ Δ[1] := lift (𝟙 _) (snd _ _)
  have ext₃ : ∀ {T : SSet.{u}} {f g : T ⟶ (M ⊗ Δ[1]) ⊗ Δ[1]},
      f ≫ fst _ _ ≫ fst _ _ = g ≫ fst _ _ ≫ fst _ _ →
      f ≫ fst _ _ ≫ snd _ _ = g ≫ fst _ _ ≫ snd _ _ → f ≫ snd _ _ = g ≫ snd _ _ → f = g :=
    fun {T f g} h₁ h₂ h₃ ↦ CartesianMonoidalCategory.hom_ext _ _
      (CartesianMonoidalCategory.hom_ext _ _ (by simpa using h₁) (by simpa using h₂)) h₃
  have hmax := fun {T : SSet.{u}} (f : T ⟶ Δ[1]) ↦ lift_intervalMax_zero f
  have hmax' := fun {T : SSet.{u}} (f : T ⟶ Δ[1]) ↦ lift_intervalMax_one f
  have t₁ : ι₀ ≫ η₁ = ι₀ := ext₃ (by simp [-stdSimplex.obj₀Equiv_symm_apply, comp_lift_assoc, η₁]) (by simp [-stdSimplex.obj₀Equiv_symm_apply, comp_lift_assoc, η₁, (hmax _).1]) (by simp [-stdSimplex.obj₀Equiv_symm_apply, comp_lift_assoc, η₁])
  have t₂ : ι₀ ≫ η₂ = ι₀ ▷ Δ[1] := ext₃ (by simp [-stdSimplex.obj₀Equiv_symm_apply, comp_lift_assoc, η₂]) (by simp [-stdSimplex.obj₀Equiv_symm_apply, comp_lift_assoc, η₂])
    (by simp [-stdSimplex.obj₀Equiv_symm_apply, comp_lift_assoc, η₂, (hmax _).1])
  have t₃ : ∀ η ∈ [η₁, η₂], ι₁ ≫ η = fst _ _ ≫ ι₁ ≫ ι₁ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨ext₃ (by simp [-stdSimplex.obj₀Equiv_symm_apply, comp_lift_assoc, η₁]) (by simp [-stdSimplex.obj₀Equiv_symm_apply, comp_lift_assoc, η₁, (hmax' _).1]) (by simp [-stdSimplex.obj₀Equiv_symm_apply, comp_lift_assoc, η₁]),
      ext₃ (by simp [-stdSimplex.obj₀Equiv_symm_apply, comp_lift_assoc, η₂]) (by simp [-stdSimplex.obj₀Equiv_symm_apply, comp_lift_assoc, η₂]) (by simp [-stdSimplex.obj₀Equiv_symm_apply, comp_lift_assoc, η₂, (hmax' _).1])⟩
  have u₁ : ι₁ ▷ Δ[1] ≫ η₁ = ι₁ ▷ Δ[1] :=
    ext₃ (by simp [-stdSimplex.obj₀Equiv_symm_apply, comp_lift_assoc, η₁]) (by simp [-stdSimplex.obj₀Equiv_symm_apply, comp_lift_assoc, η₁, (hmax' _).2]) (by simp [-stdSimplex.obj₀Equiv_symm_apply, comp_lift_assoc, η₁])
  have u₂ : ι₁ ▷ Δ[1] ≫ η₂ = ι₁ := ext₃ (by simp [-stdSimplex.obj₀Equiv_symm_apply, comp_lift_assoc, η₂]) (by simp [-stdSimplex.obj₀Equiv_symm_apply, comp_lift_assoc, η₂])
    (by simp [-stdSimplex.obj₀Equiv_symm_apply, comp_lift_assoc, η₂, (hmax' _).2])
  have d₁ : ι₀ ▷ Δ[1] ≫ η₁ = δ :=
    ext₃ (by simp [-stdSimplex.obj₀Equiv_symm_apply, comp_lift_assoc, η₁, δ]) (by simp [-stdSimplex.obj₀Equiv_symm_apply, comp_lift_assoc, η₁, δ, (hmax _).2]) (by simp [-stdSimplex.obj₀Equiv_symm_apply, comp_lift_assoc, η₁, δ])
  have d₂ : ι₀ ▷ Δ[1] ≫ η₂ = δ :=
    ext₃ (by simp [-stdSimplex.obj₀Equiv_symm_apply, comp_lift_assoc, η₂, δ]) (by simp [-stdSimplex.obj₀Equiv_symm_apply, comp_lift_assoc, η₂, δ]) (by simp [-stdSimplex.obj₀Equiv_symm_apply, comp_lift_assoc, η₂, δ, (hmax _).2])
  -- the two homotopies from the diagonal
  obtain ⟨H₁, hH₁c, hH₁P⟩ := exists_commaCylinder_eq (p := const (X := (Δ[0] : SSet.{u})) a)
    (q := 𝟙 C) (fst M Δ[1] ≫ P) (η₁ ≫ G)
    (by rw [reassoc_of% t₁, hG₀]; simp)
    (by rw [reassoc_of% (t₃ η₁ (by simp)), hG₁, hc₁, Category.comp_id]; simp [μ])
  obtain ⟨H₂, hH₂c, hH₂P⟩ := exists_commaCylinder_eq (p := const (X := (Δ[0] : SSet.{u})) a)
    (q := 𝟙 C) (fst M Δ[1] ≫ P) (η₂ ≫ G)
    (by rw [reassoc_of% t₂, hGs₀]; simp)
    (by rw [reassoc_of% (t₃ η₂ (by simp)), hG₁, hc₁, Category.comp_id]; simp [μ])
  have h00 : ι₀ ≫ H₁ = ι₀ ≫ H₂ := comma_hom_ext
    (by rw [commaCylinder_comp, commaCylinder_comp, hH₁c, hH₂c, reassoc_of% d₁, reassoc_of% d₂])
    (by rw [Category.assoc, Category.assoc, hH₁P, hH₂P])
  have h11 : ι₁ ≫ H₁ = Φ ≫ Ψ := comma_hom_ext
    (by rw [commaCylinder_comp, commaCylinder_comp, hH₁c, hΨc, reassoc_of% u₁, hGs₁])
    (hP (by rw [Category.assoc, Category.assoc, hΨ, hΦ, ← Category.assoc H₁, hH₁P,
      Category.assoc, ι₁_fst_assoc]))
  have h21 : ι₁ ≫ H₂ = 𝟙 M := comma_hom_ext
    (by rw [commaCylinder_comp, hH₂c, reassoc_of% u₂, hG₁])
    (by rw [Category.assoc, hH₂P, ι₁_fst_assoc, Category.id_comp])
  have hHμ : ∀ H ∈ [H₁, H₂], H ≫ μ = fst _ _ ≫ μ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨by rw [← Category.assoc, hH₁P, Category.assoc],
      by rw [← Category.assoc, hH₂P, Category.assoc]⟩
  -- and their composite
  let E₁₂ : (M ⊗ (∂Δ[1] : SSet.{u})) ⊗ Δ[1] ⟶ M := Eventual.endsDesc H₁ H₂
  let i : M ⊗ (∂Δ[1] : SSet.{u}) ⟶ M ⊗ Δ[1] := M ◁ ∂Δ[1].ι
  let T : (M ⊗ Δ[1]) ⊗ Δ[1] ⟶ C := fst _ _ ≫ fst _ _ ≫ μ
  have hu : E₁₂ ≫ μ = i ▷ Δ[1] ≫ T := Eventual.ends_hom_ext fun ε ↦ by
    fin_cases ε
    · refine Eq.trans (Eventual.endIncl_zero_endsDesc_assoc H₁ H₂ μ) ?_
      rw [hHμ H₁ (by simp), ← comp_whiskerRight_assoc, whiskerRight_fst_assoc]
      simp [i, Eventual.endIncl]
    · refine Eq.trans (Eventual.endIncl_one_endsDesc_assoc H₁ H₂ μ) ?_
      rw [hHμ H₂ (by simp), ← comp_whiskerRight_assoc, whiskerRight_fst_assoc]
      simp [i, Eventual.endIncl]
  have : Mono i := ⟨fun f g h ↦ CartesianMonoidalCategory.hom_ext _ _
    (by simpa [i] using congrArg (· ≫ fst _ _) h)
    ((cancel_mono ∂Δ[1].ι).1 (by simpa [i] using congrArg (· ≫ snd _ _) h))⟩
  have huv : i ≫ fst _ _ ≫ ι₀ ≫ H₁ = ι₀ ≫ E₁₂ := Eventual.ends_hom_ext'
    (Fin.forall_fin_two.2 ⟨by
      rw [← Category.assoc (Eventual.endIncl M 0) ι₀, ← ι₀_comp, Category.assoc,
        show Eventual.endIncl M 0 ▷ Δ[1] ≫ E₁₂ = H₁ from Eventual.endIncl_zero_endsDesc H₁ H₂]
      simp [i, Eventual.endIncl], by
      rw [← Category.assoc (Eventual.endIncl M 1) ι₀, ← ι₀_comp, Category.assoc,
        show Eventual.endIncl M 1 ▷ Δ[1] ≫ E₁₂ = H₂ from Eventual.endIncl_one_endsDesc H₁ H₂,
        ← h00]
      simp [i, Eventual.endIncl]⟩)
  obtain ⟨K, hK, hKu, hK₀⟩ := hμ.exists_homotopy_lift i T E₁₂ (fst _ _ ≫ ι₀ ≫ H₁) hu
    (by rw [Category.assoc, Category.assoc, hHμ H₁ (by simp)]; simp [T]) huv
  refine ⟨Φ, Ψ, ι₁ ≫ K, hΦ, hΨ, ?_, ?_, ?_⟩
  · rw [← (Eventual.endIncl_whiskerLeft M).1, Category.assoc, ← ι₁_comp_assoc, hKu,
      ← Category.assoc, ← ι₁_comp, Category.assoc, Eventual.endIncl_zero_endsDesc, h11]
  · rw [← (Eventual.endIncl_whiskerLeft M).2, Category.assoc, ← ι₁_comp_assoc, hKu,
      ← Category.assoc, ← ι₁_comp, Category.assoc, Eventual.endIncl_one_endsDesc, h21]
  · rw [Category.assoc, hK, ι₁_fst_assoc]

end underVertex

/-- A vertex `a` is compact if, for every colimit cocone on a small filtered diagram, the simplices
with first vertex `a` over the diagram are those over the cocone up to weak equivalence. -/
theorem isCardinalCompact_of_underVertex [Quasicategory C] {κ : Cardinal.{w}} {a : C _⦋0⦌}
    (H : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), SSet.IsCardinalFiltered.{w} κ K →
      ∀ (p : K ⟶ C) (c : (coconeSpace p) _⦋0⦌), SSet.IsColimitCocone c →
        HigherCat.IsWeakEquivalence (pullback.fst
          (pullback.snd (underVertex.forget a) (legMap (coconeCylinder c)))
          (ι₀ : (Δ[0] : SSet.{u}) ⊗ K ⟶ _))) :
    SSet.IsCardinalCompact.{w} κ a := by
  intro K hKs p c hK hc
  have hw := H K hKs hK p c hc
  obtain ⟨Φ, Ψ, G, hΦ, hΨ, hG₀, hG₁, hG⟩ := underVertex.exists_comma_retract a
  let h : K ⊗ Δ[1] ⟶ C := coconeCylinder c
  obtain ⟨r, hr⟩ := exists_isPullback_comma_precomp (const (X := (Δ[0] : SSet.{u})) a) (𝟙 C)
    (legMap h) (Category.comp_id _)
  have : ∀ Y : SSet.{u}, IsIso (snd (Δ[0] : SSet.{u}) Y) := fun Y ↦
    ⟨lift (stdSimplex.isTerminalObj₀.from Y) (𝟙 Y), CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp), lift_snd _ _⟩
  have sq : IsPullback ((Δ[0] : SSet.{u}) ◁ legMap h) (snd _ _) (snd _ _) (legMap h) :=
    IsPullback.of_vert_isIso ⟨whiskerLeft_snd _ _⟩
  have hA : IsPullback r (legProj a h) (comma.toProd _ _ ≫ snd _ _) (legMap h) := hr.paste_vert sq
  have hA' : HigherCat.IsWeakEquivalence (pullback.fst (legProj a h) ι₀) :=
    (Ulift.isWeakEquivalence_iff_higherCat _).1 (isWeakEquivalence_fst_of_retract_over hA
      (IsPullback.of_hasPullback _ _) ι₀ Φ hΦ Ψ hΨ G hG₀ hG₁ hG
      ((Ulift.isWeakEquivalence_iff_higherCat _).2 hw))
  have key : ∀ (g : K ⊗ Δ[1] ⟶ C), ι₀ ≫ g = p → ∀ c : (coconeSpace p) _⦋0⦌,
      coconeCylinder c = g → HigherCat.IsWeakEquivalence (pullback.fst (legProj a g) ι₀) →
        SSet.IsWeakEquivalence (pullback.fst (comma.toProd (const (X := (Δ[0] : SSet.{u})) a)
          (coconeHomotopy c))
          ((Δ[0] : SSet.{u}) ◁ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K))) := by
    rintro g rfl c hc hw
    exact (isWeakEquivalence_legArrows_iff a g c hc).2 hw
  exact key _ (ι₀_coconeCylinder c) c rfl hA'

end InfinityCat
