import Canon.Lemmas.FurtherTheory.RelativeTensor.UnitAction

/-!
# The functor of the unit law

For a right tensored infinity-category `r : M ⟶ A` there is a functor from the bar construction
`M ×_A A` to the underlying infinity-category of `M` that is the action over `[0]` and localises
the bar construction at its coCartesian edges.  Its section sends `m` to the pair `(m, 1)`.

## Main results

* `FurtherTheory.UnitBar.exists_unitFunctor`: the functor and its section.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory.UnitBar

variable {A M K : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

open StableRelativeTensor in
/-- Families of the unit module whose scalar comes from the unit are essentially constant. -/
theorem isEssentiallyConstant_of_unit (h : IsLeftTensored (reversedMonoidal p) r)
    {U : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶
      fibre (r ≫ p) (NDelta.pt fun _ => ⦋1⦌)}
    (hU : IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) U)
    {c : K ⟶ fibre (r ≫ p) (NDelta.pt fun _ => ⦋0⦌)}
    {b : K ⟶ fibre (r ≫ p) (NDelta.pt fun _ => ⦋1⦌)} (hb : AreNaturallyEquivalent (c ≫ U) b)
    {k : K ⟶ (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra p (𝟙 A)) : SSet.{u})}
    (hk : k ≫ (tensoredUnderlying p _).ι ≫ leftModuleOfFunctor.source p (𝟙 A) =
      b ≫ (fibre (r ≫ p) _).ι ≫ r) : IsEssentiallyConstant k := by
  have hp : IsDeltaMonoidal 1 p := by
    have := h.isDeltaMonoidal.reversedMonoidal
    rwa [reversedMonoidal, reversedMonoidal, Category.assoc, NDelta.reverse_reverse,
      Category.comp_id] at this
  have hpc := hp.isCoCartesianFibration
  have := hpc.1
  have := (RightTensored.isCoCartesianFibration h).1
  have : Quasicategory (fibre p (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) := quasicategory_fibre p _
  have : Quasicategory (fibre (r ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) :=
    quasicategory_fibre (r ≫ p) _
  obtain ⟨S, hS, _, -, S', hS', -⟩ :=
    exists_isEquivalence_tensoredUnderlying_source hp hp (Category.id_comp p)
  obtain ⟨V, hV⟩ : ∃ V : (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶
      fibre p (NDelta.pt fun _ => ⦋1⦌),
      IsAssociatedFunctor p (NDelta.edgeOf (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) V :=
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hpc _
  obtain ⟨x, hx⟩ := isEssentiallyConstant_fibre_zero hp
    (c ≫ fibreMap (p := r ≫ p) (q := p) r rfl (NDelta.pt fun _ => ⦋0⦌))
  have e₁ : k ≫ S = b ≫ fibreMap r rfl _ := by
    refine (cancel_mono (fibre p (NDelta.pt fun _ => ⦋1⦌)).ι).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (k ≫ ·) hS).trans (hk.trans ?_))
    exact ((Category.assoc _ _ _).trans (congrArg (b ≫ ·) (Subcomplex.lift_ι _ _))).symm
  have e₂ : AreNaturallyEquivalent (fibreMap (p := r ≫ p) (q := p) r rfl _ ≫ V)
      (U ≫ fibreMap (p := r ≫ p) (q := p) r rfl _) :=
    IsAssociatedFunctor.areNaturallyEquivalent_fibreMap hpc r rfl
      (RightTensored.isCoCartesianEdge_map h) hU hV
  have e₃ := hb.symm.comp_right (fibreMap (p := r ≫ p) (q := p) r rfl _)
  have e₃' := hx.comp_right V
  rw [Category.assoc] at e₃ e₃'
  replace e₃ := e₃.trans ((e₂.symm.comp_left c).trans e₃')
  rw [← e₁, const_comp] at e₃
  have e₄ := hS'.comp_left k
  rw [Category.comp_id, ← Category.assoc] at e₄
  exact ⟨_, e₄.trans ((congrArg (AreNaturallyEquivalent _) (const_comp (V.app _ x) S')).mp
    (e₃.comp_right S'))⟩

open StableRelativeTensor in
/-- **The functor of the unit law.**  There is a localisation `P` of the bar construction `M ×_A A`
at its coCartesian edges with values in the infinity-category underlying `M`.  It has a section
`σ`, which sends `m` to the pair of `m` and a fixed object of `A`, and over `[0]` it is the
action `(m, a) ↦ m a`. -/
theorem exists_unitFunctor (h : IsLeftTensored (reversedMonoidal p) r) :
    ∃ (P : pullback r (leftModuleOfFunctor.toAlgebra p (𝟙 A)) ⟶ (tensoredUnderlying p r : SSet.{u}))
      (σ : (tensoredUnderlying p r : SSet.{u}) ⟶
        fibre (barToBase p r (leftModuleOfFunctor.toAlgebra p (𝟙 A))) (NDelta.pt fun _ => ⦋0⦌)),
      IsLocalization P
        {e | IsCoCartesianEdge (barToBase p r (leftModuleOfFunctor.toAlgebra p (𝟙 A))) e} ∧
      AreNaturallyEquivalent (σ ≫ (fibre _ _).ι ≫ P) (𝟙 _) ∧
      AreNaturallyEquivalent (σ ≫ barEnds p r _ ≫ fst _ _) (𝟙 _) ∧
      IsEssentiallyConstant (σ ≫ barEnds p r _ ≫ snd _ _) ∧
      ∀ {F D : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶ tensoredUnderlying p r}
        {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p r : SSet.{u}) ⟶
          (tensoredUnderlying p r : SSet.{u})}
        {S : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra p (𝟙 A)) : SSet.{u}) ⟶
          (deltaUnderlying 1 p : SSet.{u})}
        (_ : IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) F)
        (_ : IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) D)
        (_ : AreNaturallyEquivalent D
          (lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) F ≫ T))
        (_ : S ≫ (deltaUnderlying 1 p).ι =
          (tensoredUnderlying p _).ι ≫ leftModuleOfFunctor.source p (𝟙 A)),
        AreNaturallyEquivalent ((fibre _ _).ι ≫ P)
          (barEnds p r _ ≫ lift (snd _ _ ≫ S) (fst _ _) ≫ T) := by
  have hq := RightTensored.isCoCartesianFibration h
  have := hq.1
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) :=
    quasicategory_fibre (r ≫ p) (NDelta.pt fun _ => ⦋0⦌)
  obtain ⟨π, hπ, hπ₁, hπ₂, hπb⟩ := exists_trivialFibration h
  obtain ⟨μ, H, σ, s, ⟨hHp, hHc, hH₀, hH₁⟩, ⟨hsp, hsc, hs₀, hσ, hσb⟩, hμ, hσμ⟩ :
      ∃ (μ : pullback (r ≫ p) NDelta.addMarked.{u} ⟶ fibre (r ≫ p) (NDelta.pt fun _ => ⦋0⦌))
        (H : pullback (r ≫ p) NDelta.addMarked.{u} ⊗ Δ[1] ⟶ M)
        (σ : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶
          pullback (r ≫ p) NDelta.addMarked.{u})
        (s : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⊗ Δ[1] ⟶ M), _ :=
    exists_localization_shift hq DeltaN.lastVertex DeltaN.toPoint DeltaN.toPoint_lastVertex
      (NatTrans.op DeltaN.skipMarked : DeltaN.addMarked.{u}.op ⟶ 𝟭 _) DeltaN.mergeLast
      DeltaN.mergeLast_skipMarked DeltaN.mergeLast_lastVertex
  have hproj : toShift (r ≫ p) ≫ pullback.snd _ _ = coCartesianArrowsOver.proj (r ≫ p) _ :=
    pullback.lift_snd _ _ _
  have hloc : IsLocalization (toShift (r ≫ p) ≫ μ) {e | IsCoCartesianEdge
      (π ≫ barToBase p r (leftModuleOfFunctor.toAlgebra p (𝟙 A))) e} := by
    rw [hπb, ← hproj]
    exact isLocalization_comp (rlp_toShift hq) hμ
  obtain ⟨σ', hσ'⟩ : ∃ σ', σ' ≫ toShift (r ≫ p) = σ :=
    ⟨σ ≫ trivialFibrationSection (rlp_toShift hq), (Category.assoc _ _ _).trans
      ((congrArg (σ ≫ ·) (trivialFibrationSection_comp _)).trans (Category.comp_id _))⟩
  have hσb' : σ' ≫ coCartesianArrowsOver.proj (r ≫ p) _ = SSet.const (NDelta.pt fun _ => ⦋0⦌) := by
    rw [← hproj, ← Category.assoc, hσ']
    exact hσb
  let l := leftModuleOfFunctor.toAlgebra p (𝟙 A)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (tensoredUnderlying p r : SSet.{u}) ⟶
      fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌), ρ ≫ (fibre _ _).ι = σ' ≫ π :=
    ⟨Subcomplex.lift (σ' ≫ π) (range_le_fibre _ _ _ (by rw [Category.assoc, hπb, hσb'])),
      Subcomplex.lift_ι _ _⟩
  obtain ⟨U, hU⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq
    (NDelta.edgeOf.{u} (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
  obtain ⟨b, hb⟩ := exists_start hσb'
  have hUb := areNaturallyEquivalent_toPoint hq hsp hsc hs₀ hσ (a := b) (hb.trans (by
    rw [← hσ', Category.assoc, toShift]
    exact congrArg (σ' ≫ ·) (pullback.lift_fst _ _ _).symm)) hU
  refine ⟨trivialFibrationSection hπ ≫ toShift (r ≫ p) ≫ μ, ρ,
    isLocalization_section hπ hloc, ?_, ?_, ?_, fun {F D T S} hF hD hT hS => ?_⟩
  · rw [← Category.assoc, hρ]
    have e₁ := ((areNaturallyEquivalent_of_comp_eq hπ (f := π ≫ trivialFibrationSection hπ)
      (g := 𝟙 _) (by simp)).comp_left σ').comp_right (toShift (r ≫ p) ≫ μ)
    simp only [Category.assoc, Category.comp_id] at e₁ ⊢
    refine e₁.trans ?_
    rw [← Category.assoc, hσ']
    exact hσμ
  · obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq
      (NDelta.edgeOf.{u} (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))
    have e₁ := areNaturallyEquivalent_finish hq hσb' hb (m := ρ ≫ barEnds p r l ≫ fst _ _) (by
      rw [Category.assoc, barEnds_fst_ι, ← Category.assoc, hρ, Category.assoc, hπ₁]) hF
    have e₂ := FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_id_of_retraction hq hU hF (by
      ext i : 3
      fin_cases i
      rfl)
    exact e₁.symm.trans ((hUb.symm.comp_right F).trans e₂)
  · refine isEssentiallyConstant_of_unit h hU (c := 𝟙 _) (b := b)
      ((congrArg (AreNaturallyEquivalent · _) (Category.id_comp U)).mpr hUb) ?_
    rw [← Category.assoc b, hb, Category.assoc σ', ← hπ₂, ← Category.assoc σ', ← hρ]
    have key := congrArg (ρ ≫ · ≫ leftModuleOfFunctor.source p (𝟙 A)) (barEnds_snd_ι p r l)
    simp only [Category.assoc] at key ⊢
    exact key
  · let k := (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ trivialFibrationSection hπ
    have hkπ : k ≫ π = (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι := by
      rw [Category.assoc, trivialFibrationSection_comp, Category.comp_id]
    have hk : k ≫ coCartesianArrowsOver.proj (r ≫ p) _ = SSet.const (NDelta.pt fun _ => ⦋0⦌) := by
      rw [← hπb, ← Category.assoc, hkπ, fibre_ι_comp]
    obtain ⟨a, ha⟩ := exists_start hk
    have e₁ := areNaturallyEquivalent_finish hq hk ha (m := barEnds p r l ≫ fst _ _) (by
      rw [← hπ₁, ← Category.assoc, hkπ]
      exact barEnds_fst_ι p r l) hF
    have e₂ := areNaturallyEquivalent_lastVertex hq hHp hHc hH₀ hH₁ (d := k ≫ toShift (r ≫ p))
      (by rw [Category.assoc, hproj, hk]) (ha.trans (by
        rw [Category.assoc k, toShift, pullback.lift_fst])) hD
    have ha' : a ≫ fibreMap r rfl _ = (barEnds p r l ≫ snd _ _) ≫ S := by
      refine (cancel_mono (fibre p (NDelta.pt fun _ => ⦋1⦌)).ι).1 ?_
      refine (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg ((barEnds p r l ≫ snd _ _) ≫ ·) hS).symm
      rw [← Category.assoc, ha, Category.assoc, ← hπ₂, ← Category.assoc, hkπ, ← Category.assoc,
        ← barEnds_snd_ι, Category.assoc _ (tensoredUnderlying p l).ι]
    have e₃ := (InfinityCat.Operators.areNaturallyEquivalent_lift
      (areNaturallyEquivalent_refl ((barEnds p r l ≫ snd _ _) ≫ S)) e₁).comp_right T
    have e₄ : a ≫ lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) F ≫ T =
        lift ((barEnds p r l ≫ snd _ _) ≫ S) (a ≫ F) ≫ T := by
      rw [← ha']
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ T) (comp_lift _ _ _))
    have e₅ : barEnds p r l ≫ lift (snd _ _ ≫ S) (fst _ _) ≫ T =
        lift ((barEnds p r l ≫ snd _ _) ≫ S) (barEnds p r l ≫ fst _ _) ≫ T := by
      rw [Category.assoc, ← comp_lift, Category.assoc]
    rw [e₅]
    refine AreNaturallyEquivalent.trans ?_ e₃
    rw [← e₄]
    refine AreNaturallyEquivalent.trans ?_ (hT.comp_left a)
    simpa only [k, Category.assoc] using e₂.symm

end FurtherTheory.UnitBar
