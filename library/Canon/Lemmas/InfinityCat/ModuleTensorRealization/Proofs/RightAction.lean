import Canon.Lemmas.FurtherNotions.ModuleTensor.Proofs.BarFunctor

/-!
# The action of a module from the right

A module over a symmetric monoidal infinity-category `q` is tensored over the monoidal
infinity-category underlying `q` from the left and from the right, by the same action.

## Main results

* `InfinityCat.exists_isActionFunctor_of_right`: the actions from both sides agree.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The position of the step of `[1]` for a vertex: it goes to the marked point if it comes after
the vertex, and to the base point if it comes before. -/
theorem cutPos_δ (i : Fin 2)
    {f : DeltaN.of.{u} (fun _ : Fin 1 => ⦋0⦌) ⟶ DeltaN.of fun _ : Fin 1 => ⦋1⦌}
    (hf : f 0 = SimplexCategory.δ i) (c : DeltaN.Cell fun _ : Fin 1 => ⦋1⦌) :
    MarkedFin.cutPos f c = if i = 1 then MarkedPos.marked () else MarkedPos.base := by
  have hc : (c 0).castSucc = (0 : Fin 2) := by
    rw [show c 0 = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _]
    rfl
  rw [MarkedFin.cutPos]
  split
  · rename_i d _
    exact (d 0).elim0
  · rw [hf]
    refine if_congr ?_ rfl rfl
    rw [hc]
    fin_cases i <;> decide

/-- The edges of the two vertices of an interval of one step, for actions from both sides. -/
theorem cutFirst_app_edgeOf_δ (i : Fin 2) :
    NMarked.cutFirst.{u}.app _ (NDelta.edgeOf (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌)).edge =
      NMarked.cut.{u}.app _ (NDelta.edgeOf (SimplexCategory.δ i.rev : ⦋0⦌ ⟶ ⦋1⦌)).edge := by
  let f : Fin 2 → (DeltaN.of.{u} (fun _ : Fin 1 => ⦋0⦌) ⟶ DeltaN.of fun _ : Fin 1 => ⦋1⦌) :=
    fun i _ => SimplexCategory.δ i
  refine (nerveMap_app_mk₁ (MarkedFin.cut ⋙ MarkedFin.markBase ⋙
    MarkedFin.relabel NMarked.keepFst) (f i).op).trans (Eq.trans (congrArg ComposableArrows.mk₁ ?_)
      (nerveMap_app_mk₁ MarkedFin.cut (f i.rev).op).symm)
  funext j
  change (MarkedPos.markBase (MarkedFin.cutPos (f i) _)).relabel NMarked.keepFst =
    MarkedFin.cutPos (f i.rev) _
  rw [cutPos_δ i rfl, cutPos_δ i.rev rfl]
  fin_cases i <;> rfl

/-- A functor of two variables, read through isomorphisms. -/
theorem areNaturallyEquivalent_conj_lift {R₁ L₁ S₁ R₀ L₀ S₀ A A' R' : SSet.{u}} (l₁ : L₁ ≅ S₁)
    (e₁ : R₁ ≅ S₁) (e₀ : R₀ ≅ S₀) (l₀ : L₀ ≅ S₀) (a : A' ≅ A) (e : R' ≅ R₀) {H : R₁ ⟶ A}
    {F D : R₁ ⟶ R₀} {T : A' ⊗ R' ⟶ R'}
    (h : AreNaturallyEquivalent D (lift H F ≫ (a.inv ⊗ₘ e.inv) ≫ T ≫ e.hom)) {K : L₁ ⟶ A}
    (hK : K = l₁.hom ≫ e₁.inv ≫ H) :
    AreNaturallyEquivalent (l₁.hom ≫ (e₁.inv ≫ D ≫ e₀.hom) ≫ l₀.inv)
      (lift K (l₁.hom ≫ (e₁.inv ≫ F ≫ e₀.hom) ≫ l₀.inv) ≫
        (a.inv ⊗ₘ (e ≪≫ e₀ ≪≫ l₀.symm).inv) ≫ T ≫ (e ≪≫ e₀ ≪≫ l₀.symm).hom) := by
  subst hK
  have hl : lift (l₁.hom ≫ e₁.inv ≫ H) (l₁.hom ≫ (e₁.inv ≫ F ≫ e₀.hom) ≫ l₀.inv) ≫
      (a.inv ⊗ₘ (e ≪≫ e₀ ≪≫ l₀.symm).inv) = l₁.hom ≫ e₁.inv ≫ lift H F ≫ (a.inv ⊗ₘ e.inv) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  have h' := (h.comp_left (l₁.hom ≫ e₁.inv)).comp_right (e₀.hom ≫ l₀.inv)
  rw [← Category.assoc (lift _ _), hl]
  simpa only [Category.assoc, Iso.trans_hom, Iso.symm_hom] using h'

/-- Maps to the fibre of a map out of a fibre product agree if their first components do. -/
theorem hom_ext_fibre_snd {X V B S : SSet.{u}} {q : V ⟶ B} {c : S ⟶ B} {v : S _⦋0⦌}
    {K K' : X ⟶ fibre (pullback.snd q c) v}
    (h : K ≫ (fibre _ v).ι ≫ pullback.fst q c = K' ≫ (fibre _ v).ι ≫ pullback.fst q c) :
    K = K' := by
  refine (cancel_mono (fibre _ v).ι).1 (pullback.hom_ext ?_ ?_)
  · rwa [Category.assoc, Category.assoc]
  · rw [Category.assoc, Category.assoc, fibre_ι_comp, comp_const, comp_const]

/-- The scalars of objects that correspond. -/
theorem scalars_eq {L₁ R₁ S₁ A D V M M' M'' : SSet.{u}} {l₁ : L₁ ≅ S₁} {e₁ : R₁ ≅ S₁}
    {iL : L₁ ⟶ M'} {iR : R₁ ⟶ M''} {iS : S₁ ⟶ M} {tL : M' ⟶ M} {tR : M'' ⟶ M}
    (hl : l₁.hom ≫ iS = iL ≫ tL) (he : e₁.hom ≫ iS = iR ≫ tR) {r : M ⟶ V} {L : M' ⟶ A}
    {R : M'' ⟶ A} {f : A ⟶ V} (hL : L ≫ f = tL ≫ r) (hR : R ≫ f = tR ≫ r) {i : D ⟶ A} {H : R₁ ⟶ D}
    (hH : H ≫ i = iR ≫ R) {K : L₁ ⟶ D} (hK : K ≫ i = iL ≫ L) :
    K ≫ i ≫ f = (l₁.hom ≫ e₁.inv ≫ H) ≫ i ≫ f := by
  have h₁ : e₁.inv ≫ iR ≫ tR = iS := by rw [← he, e₁.inv_hom_id_assoc]
  rw [← Category.assoc K, hK, Category.assoc, hL, ← Category.assoc iL, ← hl]
  simp only [Category.assoc]
  rw [← Category.assoc H, hH, Category.assoc, hR, ← h₁]
  simp only [Category.assoc]

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

/-- The infinity-categories on which a module is acted from the right and from the left. -/
theorem nonempty_tensoredUnderlying_iso (h : r ≫ q = s ≫ NMarked.collapse) :
    Nonempty ((tensoredUnderlying (associativeMonoidal q)
      (rightRestrictionToMonoidal q s r h) : SSet.{u}) ≅ (tensoredUnderlying (associativeMonoidal q)
        (commutativeModuleRestrictionToMonoidal q s r h) : SSet.{u})) := by
  obtain ⟨e, -⟩ := exists_fibre_iso_of_isPullback (FurtherNotions.isPullback_rightAction h)
    (s := NDelta.pt fun _ : Fin 1 => ⦋0⦌) (v := NMarked.pt 0) (ComposableArrows.ext₀ rfl)
  obtain ⟨l, -⟩ := exists_fibre_iso_of_isPullback (FurtherNotions.isPullback_leftAction h)
    (s := NDelta.pt fun _ : Fin 1 => ⦋0⦌) (v := NMarked.pt 0) (ComposableArrows.ext₀ rfl)
  exact ⟨e ≪≫ l.symm⟩

/-- **The action of a module from the right** is the action from the left. -/
theorem exists_isActionFunctor_of_right (h : IsCommutativeModule q s r)
    {T : (deltaUnderlying 1 (reversedMonoidal (associativeMonoidal q)) : SSet.{u}) ⊗
      (tensoredUnderlying (reversedMonoidal (associativeMonoidal q))
        (rightRestrictionToMonoidal q s r h.comp_eq) : SSet.{u}) ⟶
          tensoredUnderlying (reversedMonoidal (associativeMonoidal q))
            (rightRestrictionToMonoidal q s r h.comp_eq)}
    (hT : IsActionFunctor (reversedMonoidal (associativeMonoidal q))
      (rightRestrictionToMonoidal q s r h.comp_eq) T) :
    ∃ (a : (deltaUnderlying 1 (reversedMonoidal (associativeMonoidal q)) : SSet.{u}) ≅
        (deltaUnderlying 1 (associativeMonoidal q) : SSet.{u}))
      (e : (tensoredUnderlying (reversedMonoidal (associativeMonoidal q))
          (rightRestrictionToMonoidal q s r h.comp_eq) : SSet.{u}) ≅
        (tensoredUnderlying (associativeMonoidal q)
          (commutativeModuleRestrictionToMonoidal q s r h.comp_eq) : SSet.{u})),
      IsActionFunctor (associativeMonoidal q)
        (commutativeModuleRestrictionToMonoidal q s r h.comp_eq)
        ((a.inv ⊗ₘ e.inv) ≫ T ≫ e.hom) := by
  obtain ⟨a, e, H, F, D, ha, he, hH, hF, hD, hFD⟩ :=
    FurtherTheory.RightTensored.exists_of_isActionFunctor_reversedMonoidal hT
  have hs := h.isCoCartesianFibration
  have sqR := FurtherNotions.isPullback_rightAction h.comp_eq
  have sqL := FurtherNotions.isPullback_leftAction h.comp_eq
  have hv : ∀ n : ℕ, NMarked.cutFirst.{u}.app _ (NDelta.pt fun _ : Fin 1 => ⦋n⦌) =
      NMarked.cut.{u}.app _ (NDelta.pt fun _ : Fin 1 => ⦋n⦌) := fun n => ComposableArrows.ext₀ rfl
  obtain ⟨e₁, he₁⟩ := exists_fibre_iso_of_isPullback sqR (hv 1)
  obtain ⟨e₀, he₀⟩ := exists_fibre_iso_of_isPullback sqR (hv 0)
  obtain ⟨l₁, hl₁⟩ := exists_fibre_iso_of_isPullback sqL (s := NDelta.pt fun _ : Fin 1 => ⦋1⦌) rfl
  obtain ⟨l₀, hl₀⟩ := exists_fibre_iso_of_isPullback sqL (s := NDelta.pt fun _ : Fin 1 => ⦋0⦌) rfl
  have key : ∀ (i : Fin 2) {G : (fibre (rightRestrictionToMonoidal q s r h.comp_eq ≫
      associativeMonoidal q) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) : SSet.{u}) ⟶ tensoredUnderlying _ _},
      IsAssociatedFunctor _ (NDelta.edgeOf (SimplexCategory.δ i)) G →
        IsAssociatedFunctor (commutativeModuleRestrictionToMonoidal q s r h.comp_eq ≫
          associativeMonoidal q) (NDelta.edgeOf (SimplexCategory.δ i.rev))
            (l₁.hom ≫ (e₁.inv ≫ G ≫ e₀.hom) ≫ l₀.inv) := fun i G hG =>
    IsAssociatedFunctor.of_isPullback_named sqL _ ((NDelta.edgeOf _).map NMarked.cut) rfl rfl rfl
      hl₁ hl₀ (exists_isAssociatedFunctor_app_of_isPullback sqR hs _ _ (cutFirst_app_edgeOf_δ i) e₁
        he₁ e₀ he₀ (hv 1) (hv 0) hG)
  refine ⟨a, e ≪≫ e₀ ≪≫ l₀.symm, _, _, key 1 hF, key 0 hD, ?_⟩
  have hL : fibreMap (commutativeModuleRestrictionToMonoidal q s r h.comp_eq) rfl
      (NDelta.pt fun _ : Fin 1 => ⦋1⦌) = l₁.hom ≫ e₁.inv ≫ H := by
    exact hom_ext_fibre_snd (scalars_eq hl₁ he₁ (pullback.lift_fst _ _ _)
      (FurtherNotions.rightRestrictionToMonoidal_fst q s r h.comp_eq) hH (Subcomplex.lift_ι _ _))
  exact areNaturallyEquivalent_conj_lift l₁ e₁ e₀ l₀ a e hFD hL

end InfinityCat
