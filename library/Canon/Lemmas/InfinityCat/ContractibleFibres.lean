import Canon.InfinityCat.CoCartesianSections
import Canon.InfinityCat.StronglyInitial
import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.EquivalencePrecomp
import Canon.Lemmas.InfinityCat.FibrewiseTrivialFibration
import Canon.Lemmas.InfinityCat.Transport.TrivialFibrationPresentable
import Canon.Lemmas.InfinityCat.UnitObjects

/-!
# CoCartesian fibrations with contractible fibres over a part of the base

Let `q : X ⟶ S` be a coCartesian fibration over a quasicategory.  Over vertices with contractible
fibres it lifts against all monomorphisms.  So if these fibres are over a set of vertices that
edges do not leave, all edges over this part are coCartesian and the coCartesian sections over a
map into this part form a trivial fibration over the parameters.

## Main results

* `InfinityCat.trivialFibrations_toUnit_of_forall_isStronglyInitial`: the criterion for a
  contractible quasicategory.
* `InfinityCat.IsCoCartesianFibration.exists_lift_of_contractible`: the lifts.
* `InfinityCat.IsCoCartesianFibration.trivialFibrations_sectionsProj_of_contractible`: the
  sections.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MorphismProperty SSet.modelCategoryQuillen

namespace InfinityCat

/-- A simplicial set with a vertex, all of whose vertices are strongly initial, is contractible. -/
theorem trivialFibrations_toUnit_of_forall_isStronglyInitial {X : SSet.{u}} (x : X _⦋0⦌)
    (h : ∀ y : X _⦋0⦌, IsStronglyInitial y) : trivialFibrations (toUnit X) := by
  rw [trivialFibrations, rlp_monomorphisms]
  rintro A B _ ⟨n⟩
  refine ⟨fun {f g} sq => ?_⟩
  obtain _ | n := n
  · exact ⟨⟨⟨SSet.const x, by ext, CartesianMonoidalCategory.toUnit_unique _ _⟩⟩⟩
  · obtain ⟨l, hl⟩ := h _ n f rfl
    exact ⟨⟨⟨l, hl, CartesianMonoidalCategory.toUnit_unique _ _⟩⟩⟩

variable {X S K T : SSet.{u}} [Quasicategory S] {q : X ⟶ S}

/-- A coCartesian fibration lifts against monomorphisms over vertices with contractible fibres. -/
theorem IsCoCartesianFibration.exists_lift_of_contractible (hq : IsCoCartesianFibration q)
    {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (f : B ⟶ S)
    (hfib : ∀ b : B _⦋0⦌, trivialFibrations (toUnit (fibre q (f.app _ b) : SSet.{u})))
    (a : A ⟶ X) (w : a ≫ q = i ≫ f) : ∃ l : B ⟶ X, i ≫ l = a ∧ l ≫ q = f := by
  have := hq.1
  have hp : trivialFibrations (pullback.snd q f) := by
    rw [trivialFibrations, rlp_monomorphisms]
    intro _ _ _ hi'
    obtain ⟨n⟩ := hi'
    refine ⟨fun {c d} sq => ?_⟩
    have w₀ : (c ≫ pullback.fst q f) ≫ q = ∂Δ[n].ι ≫ d ≫ f := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, sq.w, Category.assoc]
    have key : ∀ σ, ∂Δ[n].ι ≫ σ = c ≫ pullback.fst q f → σ ≫ q = d ≫ f →
        sq.HasLift := fun σ h₁ h₂ => ⟨⟨⟨pullback.lift σ d h₂,
      pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, h₁])
        (by rw [Category.assoc, pullback.lift_snd, sq.w]), pullback.lift_snd _ _ _⟩⟩⟩
    obtain _ | n := n
    · let s := f.app _ (yonedaEquiv d)
      have sq₀ : CommSq (Subcomplex.lift (c ≫ pullback.fst q f)
          (range_le_fibre q s _ (by ext))) ∂Δ[0].ι
          (toUnit _) (toUnit _) := ⟨CartesianMonoidalCategory.toUnit_unique _ _⟩
      have : HasLiftingProperty ∂Δ[0].ι (toUnit (fibre q s : SSet.{u})) :=
        hfib (yonedaEquiv d) ∂Δ[0].ι (monomorphisms.infer_property _)
      refine key (sq₀.lift ≫ (fibre q s).ι) (by ext) ?_
      rw [Category.assoc, fibre_ι_comp, SSet.comp_const]
      exact yonedaEquiv.injective (by rw [yonedaEquiv_const, SSet.yonedaEquiv_comp])
    · have hfib' : (monomorphisms SSet.{u}).rlp (fibreMap q (Category.comp_id q)
          ((((d ≫ f) ≫ 𝟙 S)).app _ (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1))))) := by
        intro C D j hj
        have : HasLiftingProperty j (toUnit (fibre q ((((d ≫ f) ≫ 𝟙 S)).app _
            (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)))) : SSet.{u})) :=
          hfib (d.app _ (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)))) j hj
        refine ⟨fun {u v} sq' => ?_⟩
        have sq'' : CommSq u j (toUnit _) (toUnit D) :=
          ⟨CartesianMonoidalCategory.toUnit_unique _ _⟩
        refine ⟨⟨⟨sq''.lift, sq''.fac_left, ?_⟩⟩⟩
        refine (cancel_mono (fibre (𝟙 S) _).ι).1 ?_
        have hι : ∀ {E : SSet.{u}} (t : E ⟶ (fibre (𝟙 S) ((((d ≫ f) ≫ 𝟙 S)).app _
            (stdSimplex.obj₀Equiv.symm (Fin.last (n + 1)))) : SSet.{u})),
            t ≫ (fibre (𝟙 S) _).ι = SSet.const _ := fun t => by
          rw [← Category.comp_id (fibre (𝟙 S) _).ι, fibre_ι_comp, SSet.comp_const]
        exact (hι _).trans (hι _).symm
      obtain ⟨σ, h₁, h₂⟩ := exists_lift_simplex_of_fibre (Category.comp_id q) hq
        (isCoCartesianFibration_id S) (fun e _ => isCoCartesianEdge_id _)
        (c ≫ pullback.fst q f) (d ≫ f) w₀ hfib'
      exact key σ h₁ h₂
  have sq : CommSq (pullback.lift a i w) i (pullback.snd q f) (𝟙 B) :=
    ⟨by rw [pullback.lift_snd, Category.comp_id]⟩
  have := hp i (monomorphisms.infer_property _)
  refine ⟨sq.lift ≫ pullback.fst q f, ?_, ?_⟩
  · rw [sq.fac_left_assoc, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, ← Category.assoc, sq.fac_right, Category.id_comp]

/-- An edge out of a vertex in a set that edges do not leave and over which all fibres are
contractible is coCartesian. -/
theorem IsCoCartesianFibration.isCoCartesianEdge_of_contractible (hq : IsCoCartesianFibration q)
    {P : S _⦋0⦌ → Prop} (hP : ∀ {s t : S _⦋0⦌}, Edge s t → P s → P t)
    (hfib : ∀ s, P s → trivialFibrations (toUnit (fibre q s : SSet.{u})))
    (e : X _⦋1⦌) (he : P (q.app _ (X.δ 1 e))) : IsCoCartesianEdge q e := by
  intro n σ₀ τ w hd
  have h₀ : P (τ.app _ (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 3)))) := by
    convert he using 1
    rw [← hd, ← δ_naturality_apply, ← NatTrans.comp_app_apply, w, NatTrans.comp_app_apply]
    exact congrArg (τ.app _) (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
  refine hq.exists_lift_of_contractible _ τ (fun v => hfib _ ?_) σ₀ w
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
  let ε : Edge (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 3)))
      (stdSimplex.obj₀Equiv.symm i : (Δ[n + 2] : SSet.{u}) _⦋0⦌) :=
    Edge.mk (stdSimplex.edge (n + 2) 0 i (Fin.zero_le i))
      (SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl)
      (SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl)
  exact hP (ε.map τ) h₀

/-- The coCartesian sections over a map into a set of vertices that edges do not leave and over
which all fibres are contractible form a trivial fibration over the parameters. -/
theorem IsCoCartesianFibration.trivialFibrations_sectionsProj_of_contractible
    (hq : IsCoCartesianFibration q) {P : S _⦋0⦌ → Prop}
    (hP : ∀ {s t : S _⦋0⦌}, Edge s t → P s → P t)
    (hfib : ∀ s, P s → trivialFibrations (toUnit (fibre q s : SSet.{u})))
    (g : K ⊗ T ⟶ S) (hg : ∀ v, P (g.app _ v)) :
    trivialFibrations (coCartesianSectionsProj q g) := by
  intro A B i (hi : Mono i)
  refine ⟨fun {f b} sq => ?_⟩
  let a : K ⊗ A ⟶ X := MonoidalClosed.uncurry (f ≫ (coCartesianSections q g).ι ≫ fst _ _)
  have ha : a ≫ q = (K ◁ i) ≫ (K ◁ b) ≫ g := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← sq.w,
      ← MonoidalClosed.uncurry_natural_right,
      ← MonoidalClosed.uncurry_curry ((K ◁ _) ≫ g), MonoidalClosed.curry_natural_left]
    refine congrArg MonoidalClosed.uncurry ?_
    simp only [Category.assoc]
    exact congrArg (f ≫ ·) (coCartesianSectionsFamily_comp q g)
  have : Mono (K ◁ i) := InfinityCat.mono_whiskerLeft i
  obtain ⟨l, hl₁, hl₂⟩ := hq.exists_lift_of_contractible (K ◁ i) ((K ◁ b) ≫ g)
    (fun v => hfib _ (by rw [NatTrans.comp_app_apply]; exact hg _)) a ha
  let m : B ⟶ (ihom K).obj X ⊗ T := lift (MonoidalClosed.curry l) b
  have hm : Subcomplex.range m ≤ coCartesianSections q g := by
    rintro Δ _ ⟨y, rfl⟩
    refine ⟨?_, fun v e => ?_⟩
    · have h : m ≫ (fst _ _ ≫ (ihom K).map q) =
          m ≫ (snd _ _ ≫ MonoidalClosed.curry g) := by
        rw [lift_fst_assoc, lift_snd_assoc, ← MonoidalClosed.curry_natural_right, hl₂,
          MonoidalClosed.curry_natural_left]
      have h' := ConcreteCategory.congr_hom (NatTrans.congr_app h Δ) y
      rw [NatTrans.comp_app_apply m, NatTrans.comp_app_apply m] at h'
      exact h'
    · refine hq.isCoCartesianEdge_of_contractible hP hfib _ ?_
      let z : B _⦋0⦌ := B.map v.op y
      have hz : ((ihom K).obj X).map v.op ((fst _ _ : _ ⊗ T ⟶ _).app Δ (m.app Δ y)) =
          (MonoidalClosed.curry l).app _ z :=
        (NatTrans.naturality_apply (MonoidalClosed.curry l) v.op y).symm
      rw [hz, ← δ_naturality_apply, ← NatTrans.comp_app_apply,
        homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry,
        Category.assoc, hl₂, ← Category.assoc, NatTrans.comp_app_apply]
      exact hg _
  refine ⟨⟨⟨Subcomplex.lift m hm, (cancel_mono (coCartesianSections q g).ι).1 ?_, ?_⟩⟩⟩
  · rw [Category.assoc, Subcomplex.lift_ι]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, ← MonoidalClosed.curry_natural_left, hl₁,
        MonoidalClosed.curry_uncurry, Category.assoc]
    · rw [Category.assoc, lift_snd, ← sq.w, Category.assoc]
  · rw [Subcomplex.lift_ι_assoc, lift_snd]

end InfinityCat
