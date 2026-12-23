import Canon.Lemmas.InfinityCat.AdjunctionRetract
import Canon.Lemmas.InfinityCat.CompactObjects.AdjointCompact
import Canon.Lemmas.InfinityCat.CompactObjects.PathModel
import Canon.Lemmas.InfinityCat.RightAdjointAccessible.SquareBase

/-!
# Arrows out of an object into two cocones and the comparison of their apexes

Let two cocones on one weakly contractible diagram be related by an edge `e` of their apexes.  If
the arrows out of an object `s` to the values of the diagram are weakly equivalent to those to
each of the cocones, composition with `e` is an equivalence of the mapping spaces out of `s`.
For an adjunction `F ⊣ G` this condition holds at `s` for the image under `G` of a cocone when it
holds at `F s` for the cocone (Lurie, *Higher topos theory*, Proposition 5.4.7.7).

## Main results

* `InfinityCat.solvesBoxes_forget_of_witness`: the equivalence of mapping spaces.
* `InfinityCat.Adjunction.isWeakEquivalence_legProj_map`: transport along an adjunction.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet

namespace InfinityCat

variable {C K : SSet.{u}}

/-- The projection of arrows out of an object commutes with base change. -/
theorem exists_isPullback_commaProj (a : C _⦋0⦌) {F F' : SSet.{u}} (q : F ⟶ C) (j : F' ⟶ F)
    {q' : F' ⟶ C} (h : j ≫ q = q') :
    ∃ r, IsPullback r (comma.toProd (const (X := (Δ[0] : SSet.{u})) a) q' ≫ snd _ _)
      (comma.toProd (const (X := (Δ[0] : SSet.{u})) a) q ≫ snd _ _) j := by
  obtain ⟨r, sq⟩ := exists_isPullback_comma_precomp
    (const (X := (Δ[0] : SSet.{u})) a) q j h
  have : ∀ X : SSet.{u}, IsIso (snd (Δ[0] : SSet.{u}) X) := fun X =>
    ⟨lift (stdSimplex.isTerminalObj₀.from X) (𝟙 X),
      CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp),
      lift_snd _ _⟩
  exact ⟨r, sq.paste_vert (IsPullback.of_vert_isIso ⟨whiskerLeft_snd _ _⟩)⟩

/-- A base change may be replaced by any pullback. -/
theorem isWeakEquivalence_fst_iff_of_isPullback {X X' B B' V : SSet.{u}} {r : X' ⟶ X}
    {p' : X' ⟶ B'} {p : X ⟶ B} {j : B' ⟶ B} (sq : IsPullback r p' p j) (i : V ⟶ B') :
    HigherCat.IsWeakEquivalence (pullback.fst p' i) ↔
      HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p j) i) := by
  have sq₁ : IsPullback sq.isoPullback.hom p' (pullback.snd p j) (𝟙 B') :=
    IsPullback.of_horiz_isIso ⟨by rw [sq.isoPullback_hom_snd, Category.comp_id]⟩
  have sq₂ := (IsPullback.of_hasPullback p' i).paste_horiz sq₁
  rw [Category.comp_id] at sq₂
  have e : pullback.fst p' i =
      sq₂.isoPullback.hom ≫ pullback.fst (pullback.snd p j) i ≫ sq.isoPullback.inv := by
    rw [reassoc_of% sq₂.isoPullback_hom_fst, Iso.hom_inv_id, Category.comp_id]
  constructor
  · intro h
    rw [← sq₂.isoPullback_inv_fst]
    exact (HigherCat.isWeakEquivalence_of_isIso _).comp
      (h.comp (HigherCat.isWeakEquivalence_of_isIso _))
  · intro h
    rw [e]
    exact (HigherCat.isWeakEquivalence_of_isIso _).comp
      (h.comp (HigherCat.isWeakEquivalence_of_isIso _))

/-- The condition of compactness at a cocone, on the arrows out of `a` to its cylinder. -/
theorem isWeakEquivalence_legProj [Quasicategory C] {a : C _⦋0⦌} {q : K ⟶ C}
    (c : (coconeSpace q) _⦋0⦌)
    (hc : SSet.IsWeakEquivalence (pullback.fst (comma.toProd (const (X := (Δ[0] : SSet.{u})) a)
      (coconeHomotopy c)) ((Δ[0] : SSet.{u}) ◁ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)))) :
    HigherCat.IsWeakEquivalence (pullback.fst (legProj a (coconeCylinder c)) ι₀) := by
  have key : ∀ (h : K ⊗ Δ[1] ⟶ C), ι₀ ≫ h = q → ∀ c : (coconeSpace q) _⦋0⦌,
      coconeCylinder c = h → SSet.IsWeakEquivalence (pullback.fst
        (comma.toProd (const (X := (Δ[0] : SSet.{u})) a) (coconeHomotopy c))
        ((Δ[0] : SSet.{u}) ◁ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K))) →
        HigherCat.IsWeakEquivalence (pullback.fst (legProj a h) ι₀) := by
    rintro h rfl c hc hw
    exact (isWeakEquivalence_legArrows_iff a h c hc).1 hw
  exact key _ (ι₀_coconeCylinder c) c rfl hc

/-- For a constant cylinder the start is weakly equivalent to the whole. -/
theorem isWeakEquivalence_legProj_fst [Quasicategory C] (a : C _⦋0⦌) (q : K ⟶ C) :
    HigherCat.IsWeakEquivalence (pullback.fst (legProj a (fst K Δ[1] ≫ q)) ι₀) := by
  obtain ⟨r, sq⟩ := exists_isPullback_commaProj a (snd (Δ[0] : SSet.{u}) K ≫ q)
    (fst ((Δ[0] : SSet.{u}) ⊗ K) Δ[1]) (q' := legMap (fst K Δ[1] ≫ q))
    (whiskerRight_fst_assoc _ _ _).symm
  let z := legProj a (fst K Δ[1] ≫ q)
  have hr : ∀ ι : (Δ[0] : SSet.{u}) ⊗ K ⟶ ((Δ[0] : SSet.{u}) ⊗ K) ⊗ Δ[1],
      ι ≫ fst _ _ = 𝟙 _ → IsIso (pullback.fst z ι ≫ r) := by
    intro ι hι
    have sq' := (IsPullback.of_hasPullback z ι).paste_horiz sq
    rw [hι] at sq'
    exact sq'.isIso_fst_of_isIso
  have := hr ι₀ (ι₀_fst _)
  have := hr ι₁ (ι₁_fst _)
  have hwr : HigherCat.IsWeakEquivalence r :=
    (Eventual.isWeakEquivalence_end (leftFibrations_comma_const_snd a _)
      (IsPullback.of_hasPullback z ι₁)).of_comp_left (HigherCat.isWeakEquivalence_of_isIso _)
  exact hwr.of_comp_right (HigherCat.isWeakEquivalence_of_isIso (pullback.fst z ι₀ ≫ r))

/-- The square onto the triangle that collapses the side at the start of the first direction. -/
noncomputable def collapseSide : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] where
  app n := ↾fun x => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => if stdSimplex.asOrderHom x.1 i = 0 then 0 else (stdSimplex.asOrderHom x.2 i).succ,
      fun i i' hii' => by
        dsimp only
        have h₁ := (stdSimplex.asOrderHom x.1).monotone hii'
        have h₂ := (stdSimplex.asOrderHom x.2).monotone hii'
        split_ifs with hi hi'
        · exact le_refl _
        · exact Fin.zero_le _
        · exact absurd (le_antisymm (h₁.trans (le_of_eq ‹_›)) (Fin.zero_le _)) hi
        · exact Fin.succ_le_succ_iff.2 h₂⟩)
  naturality _ _ _ := rfl

/-- A witness of a composite gives a square with the two cocones and the edge as sides. -/
theorem exists_square_of_witness {σ : K ⊗ Δ[2] ⟶ C} {h' h b : K ⊗ Δ[1] ⟶ C}
    (h₂ : (K ◁ stdSimplex.δ 2) ≫ σ = h') (h₀ : (K ◁ stdSimplex.δ 0) ≫ σ = b)
    (h₁ : (K ◁ stdSimplex.δ 1) ≫ σ = h) :
    ∃ R : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ C, ι₀ ≫ R = h' ∧ ι₁ ≫ R = h ∧
      ((ι₀ : K ⟶ K ⊗ Δ[1]) ▷ Δ[1]) ≫ R = fst K Δ[1] ≫ ι₀ ≫ h' ∧
      ((ι₁ : K ⟶ K ⊗ Δ[1]) ▷ Δ[1]) ≫ R = b := by
  subst h₂ h₀ h₁
  refine ⟨lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ collapseSide) ≫ σ,
    ?_, ?_, ?_, ?_⟩
  all_goals
    ext n ⟨k, t⟩
    refine congrArg (σ.app n) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => ?_))
  · change (if stdSimplex.asOrderHom t i = 0 then 0 else (0 : Fin 2).succ) =
      (2 : Fin 3).succAbove (stdSimplex.asOrderHom t i)
    generalize stdSimplex.asOrderHom t i = y
    fin_cases y <;> rfl
  · change (if stdSimplex.asOrderHom t i = 0 then 0 else (1 : Fin 2).succ) =
      (1 : Fin 3).succAbove (stdSimplex.asOrderHom t i)
    generalize stdSimplex.asOrderHom t i = y
    fin_cases y <;> rfl
  · rfl
  · change (stdSimplex.asOrderHom t i).succ = (0 : Fin 3).succAbove (stdSimplex.asOrderHom t i)
    rw [Fin.succAbove_zero]

/-- Sections of the comma object over an edge give those of the slice. -/
theorem SolvesBoxes.forget_of_comma [Quasicategory C] (a : C _⦋0⦌) {e : Δ[1] ⟶ C}
    (hA : SolvesBoxes (comma.toProd (const (X := (Δ[0] : SSet.{u})) a) (𝟙 C) ≫ snd _ _) e) :
    SolvesBoxes (altSlice.forget (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)) e := by
  let p : (Δ[0] : SSet.{u}) ⟶ C := SSet.const a
  obtain ⟨G₀, v₀, h₀, h₁, hG₀id⟩ := altSlice.exists_lift_eq (𝟙 (altSlice p))
  obtain rfl : v₀ = altSlice.forget p := by
    rw [← altSlice.lift_forget' G₀ v₀ h₀ h₁, hG₀id, Category.id_comp]
  let pr : altSlice p ⟶ (Δ[0] : SSet.{u}) ⊗ altSlice p :=
    lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  obtain ⟨Θ, hΘ, hΘe⟩ := exists_commaCylinder_eq (p := p) (q := 𝟙 C)
    (pr ≫ (Δ[0] : SSet.{u}) ◁ altSlice.forget p) ((pr ▷ Δ[1]) ≫ G₀)
    (by rw [ι₀_comp_assoc, h₀, comp_const, comp_const, comp_const, comp_const])
    (by rw [ι₁_comp_assoc, h₁]; simp [pr])
  have hΘπ : Θ ≫ comma.toProd _ _ ≫ snd _ _ = altSlice.forget p := by
    rw [reassoc_of% hΘe]
    simp [pr]
  let Θ' : comma p (𝟙 C) ⟶ altSlice p := altSlice.lift
    ((snd _ _ ▷ Δ[1]) ≫ commaCylinder (𝟙 _)) (comma.toProd _ _ ≫ snd _ _)
    (by rw [ι₀_comp_assoc, ι₀_commaCylinder, comp_const, comp_const, comp_const, comp_const,
      comp_const])
    (by rw [ι₁_comp_assoc, ι₁_commaCylinder, Category.comp_id, Category.id_comp])
  have hΘΘ' : Θ ≫ Θ' = 𝟙 _ := by
    refine Eq.trans ?_ hG₀id
    rw [altSlice.comp_lift]
    congr 1
    rw [← comp_whiskerRight_assoc, whiskerLeft_snd, comp_whiskerRight_assoc, ← commaCylinder_comp,
      Category.comp_id, hΘ, ← comp_whiskerRight_assoc]
    conv_rhs => rw [← Category.id_comp G₀, ← MonoidalCategory.id_whiskerRight]
    congr 2
    exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by simp [pr])
  exact SolvesBoxes.of_retract (altSlice.leftFibrations_forget _) Θ Θ' (fst _ _) hΘπ
    (altSlice.lift_forget' _ _ _ _) (by rw [ι₀_fst, hΘΘ']) (ι₁_fst _) rfl hA

/-- **Two cocones and an edge of their apexes.**  If the arrows out of `a` to the values of a
diagram with a vertex are weakly equivalent to those to both cocones, and a prism has the cocones
and the constant family at the edge `e` as faces, sections of the slice under `a` over `e`
extend. -/
theorem solvesBoxes_forget_of_witness [Quasicategory C] (a : C _⦋0⦌) (k : K _⦋0⦌)
    {h' h : K ⊗ Δ[1] ⟶ C} {e : Δ[1] ⟶ C} {σ : K ⊗ Δ[2] ⟶ C}
    (h₂ : (K ◁ stdSimplex.δ 2) ≫ σ = h') (h₀ : (K ◁ stdSimplex.δ 0) ≫ σ = snd K Δ[1] ≫ e)
    (h₁ : (K ◁ stdSimplex.δ 1) ≫ σ = h)
    (hw' : HigherCat.IsWeakEquivalence (pullback.fst (legProj a h') ι₀))
    (hw : HigherCat.IsWeakEquivalence (pullback.fst (legProj a h) ι₀)) :
    SolvesBoxes (altSlice.forget (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)) e := by
  refine SolvesBoxes.forget_of_comma a (solvesBoxes_of_isWeakEquivalence
    (leftFibrations_comma_const_snd a _) ?_)
  obtain ⟨R, R₀, R₁, Rs, Re⟩ := exists_square_of_witness h₂ h₀ h₁
  let T : SSet.{u} := Δ[0] ⊗ K
  let Q : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ C := (snd (Δ[0] : SSet.{u}) K ▷ Δ[1]) ▷ Δ[1] ≫ R
  let zQ := comma.toProd (const (X := (Δ[0] : SSet.{u})) a) Q ≫ snd _ _
  have hside : ∀ (ι : T ⟶ T ⊗ Δ[1]) (ι' : K ⟶ K ⊗ Δ[1]),
      ι ≫ snd (Δ[0] : SSet.{u}) K ▷ Δ[1] = snd _ _ ≫ ι' →
        ι ▷ Δ[1] ≫ Q = snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ ι' ▷ Δ[1] ≫ R := fun ι ι' e => by
    rw [← comp_whiskerRight_assoc, e, comp_whiskerRight_assoc]
  obtain ⟨_, sq₀⟩ := exists_isPullback_commaProj a Q (ι₀ : T ⊗ Δ[1] ⟶ _) (q' := legMap h')
    (by rw [ι₀_comp_assoc, R₀])
  obtain ⟨_, sq₁⟩ := exists_isPullback_commaProj a Q (ι₁ : T ⊗ Δ[1] ⟶ _) (q' := legMap h)
    (by rw [ι₁_comp_assoc, R₁])
  obtain ⟨_, sqs⟩ := exists_isPullback_commaProj a Q ((ι₀ : T ⟶ T ⊗ Δ[1]) ▷ Δ[1])
    (q' := legMap (fst K Δ[1] ≫ ι₀ ≫ h')) (by rw [hside _ _ (ι₀_comp _), Rs])
  have hW := Eventual.isWeakEquivalence_side (z := zQ) (leftFibrations_comma_const_snd a Q)
    ((isWeakEquivalence_fst_iff_of_isPullback sq₀ _).1 hw')
    ((isWeakEquivalence_fst_iff_of_isPullback sq₁ _).1 hw)
    ((isWeakEquivalence_fst_iff_of_isPullback sqs _).1 (isWeakEquivalence_legProj_fst a _))
  -- the side over the edge is a base change of the arrows over the edge, and retracts onto them
  let q₁ : T ⊗ Δ[1] ⟶ C := snd T Δ[1] ≫ e
  let z₁ := comma.toProd (const (X := (Δ[0] : SSet.{u})) a) q₁ ≫ snd _ _
  obtain ⟨_, sqe⟩ := exists_isPullback_commaProj a Q ((ι₁ : T ⟶ T ⊗ Δ[1]) ▷ Δ[1]) (q' := q₁)
    (by rw [hside _ _ (ι₁_comp _), Re, whiskerRight_snd_assoc])
  have hW₁ : HigherCat.IsWeakEquivalence (pullback.fst z₁ ι₀) :=
    (isWeakEquivalence_fst_iff_of_isPullback sqe _).2 hW
  let q₀ : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ C := snd _ _ ≫ e
  let z₀ := comma.toProd (const (X := (Δ[0] : SSet.{u})) a) q₀ ≫ snd _ _
  obtain ⟨_, sqv⟩ := exists_isPullback_commaProj a (𝟙 C) q₀ (q' := q₀) (Category.comp_id _)
  refine (isWeakEquivalence_fst_iff_of_isPullback sqv _).1 ?_
  let φ : T ⊗ Δ[1] ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[1] := fst _ _ ▷ Δ[1]
  let c : (Δ[0] : SSet.{u}) ⟶ T := lift (𝟙 _) (const k)
  have hc : c ≫ fst _ _ = 𝟙 _ := lift_fst _ _
  obtain ⟨r, sqφ⟩ := exists_isPullback_commaProj a q₀ φ (q' := q₁)
    (by rw [whiskerRight_snd_assoc])
  let s₀ : _ ⟶ comma (const (X := (Δ[0] : SSet.{u})) a) q₁ :=
    sqφ.lift (𝟙 _) (z₀ ≫ c ▷ Δ[1]) (by
      rw [Category.id_comp, Category.assoc, ← comp_whiskerRight, hc, id_whiskerRight,
        Category.comp_id])
  have hs₀ : s₀ ≫ z₁ = z₀ ≫ c ▷ Δ[1] := sqφ.lift_snd _ _ _
  have hr : r ≫ z₀ = z₁ ≫ φ := sqφ.w
  have hs₀r : s₀ ≫ r = 𝟙 _ := sqφ.lift_fst _ _ _
  let mi := pullback.map z₀ ι₀ z₁ ι₀ s₀ c (c ▷ Δ[1]) hs₀.symm (ι₀_comp c)
  let mr := pullback.map z₁ ι₀ z₀ ι₀ r (fst _ _) φ hr.symm (ι₀_comp _)
  have hi : mi ≫ pullback.fst z₁ ι₀ = pullback.fst z₀ ι₀ ≫ s₀ := pullback.lift_fst _ _ _
  have hm : mr ≫ pullback.fst z₀ ι₀ = pullback.fst z₁ ι₀ ≫ r := pullback.lift_fst _ _ _
  have hmm : mi ≫ mr = 𝟙 _ := by
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, hm, reassoc_of% hi, hs₀r, Category.comp_id, Category.id_comp]
  exact HigherCat.IsWeakEquivalence.of_retractArrow
    { i := Arrow.homMk mi s₀ hi
      r := Arrow.homMk mr r hm
      retract := by
        ext : 1
        exacts [hmm, hs₀r] } hW₁

namespace Adjunction

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

attribute [local instance] quasicategory_obj

/-- If the arrows out of `F x` to the values of a diagram are weakly equivalent to those to a
cocone, the same holds for the arrows out of `x` to the image cocone. -/
theorem isWeakEquivalence_legProj_map (adj : InfinityCat.Adjunction F G) {x : C.obj _⦋0⦌}
    {K : SSet.{u}} {p : K ⟶ D.obj} (c : (coconeSpace p) _⦋0⦌)
    (hw : SSet.IsWeakEquivalence (pullback.fst
      (comma.toProd (const (X := (Δ[0] : SSet.{u})) (F.hom.app _ x)) (coconeHomotopy c))
      ((Δ[0] : SSet.{u}) ◁ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)))) :
    HigherCat.IsWeakEquivalence (pullback.fst
      (legProj x (coconeCylinder ((coconeSpaceMap G.hom p).app _ c))) ι₀) := by
  obtain ⟨Φ, Ψ, -, H', hΦ, hΨ, -, H₀, H₁, hH⟩ := adj.exists_comma_equivalence x
  obtain ⟨rA, hA⟩ := exists_isPullback_comma_precomp
    (SSet.const (X := Δ[0]) (F.hom.app _ x)) (𝟙 D.obj) (coconeHomotopy c) (Category.comp_id _)
  obtain ⟨rM, hM⟩ := exists_isPullback_comma_precomp (SSet.const (X := Δ[0]) x) G.hom
    (coconeHomotopy c) (coconeHomotopy_coconeSpaceMap G.hom c).symm
  exact isWeakEquivalence_legProj _
    (isWeakEquivalence_fst_of_retract_over hM hA _ Ψ hΨ Φ hΦ H' H₀ H₁ hH hw)

end Adjunction

end InfinityCat
