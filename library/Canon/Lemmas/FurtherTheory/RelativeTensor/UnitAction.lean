import Canon.Lemmas.FurtherTheory.RelativeTensor.UnitLocalization
import Canon.Lemmas.FurtherTheory.StableRelativeTensor.LevelComponents
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique
import Canon.Lemmas.LanglandsTheory.RankOne.LeftTensored

/-!
# Families with the last scalar forgotten

Let `r : M ⟶ A` be right tensored over `p : A ⟶ N(Δᵒᵖ)`.  The coCartesian arrows of `M` that forget
the last scalar are trivially fibred over the bar construction `M ×_A A`.  Over `[0]` such an arrow
starts at a pair `(m, a)` and ends at `m`.  The lemmas here say what the transport functors of the
shift do to these pairs: one lets `a` act on `m`, the other adds the unit.

## Main results

* `FurtherTheory.UnitBar.exists_trivialFibration`: the trivial fibration over the bar construction.
* `FurtherTheory.UnitBar.areNaturallyEquivalent_lastVertex`: the scalar acts.
* `FurtherTheory.UnitBar.areNaturallyEquivalent_toPoint`: the unit is added.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory.UnitBar

/-- The end of a coCartesian transformation is its start followed by the associated functor. -/
theorem areNaturallyEquivalent_end {X S K : SSet.{u}} {q : X ⟶ S} (hq : IsCoCartesianFibration q)
    {s t : S _⦋0⦌} {f : Edge s t} {F : (fibre q s : SSet.{u}) ⟶ fibre q t}
    (hF : IsAssociatedFunctor q f F) {a : K ⟶ fibre q s} {m : K ⟶ fibre q t} {G : K ⊗ Δ[1] ⟶ X}
    (hG : IsCoCartesianTransformation q f.edge G) (h₀ : ι₀ ≫ G = a ≫ (fibre q s).ι)
    (h₁ : ι₁ ≫ G = m ≫ (fibre q t).ι) : AreNaturallyEquivalent (a ≫ F) m := by
  obtain ⟨η, hη, η₀, η₁⟩ := hF
  refine Straightening.areNaturallyEquivalent_of_transformations hq f.tgt_eq
    (G := a ▷ Δ[1] ≫ η) ⟨?_, fun k => ?_⟩ hG ?_ ?_ h₁
  · rw [Category.assoc, hη.1, whiskerRight_snd_assoc]
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hη.2 _
  · rw [ι₀_comp_assoc, η₀, h₀]
  · rw [ι₁_comp_assoc, η₁, Category.assoc]

variable {M K : SSet.{u}} {q : M ⟶ NDelta.{u} 1}

/-- Over `[0]` the end of an arrow over a marked edge keeps the marked first entry of its start. -/
theorem areNaturallyEquivalent_finish (hq : IsCoCartesianFibration q)
    {k : K ⟶ coCartesianArrowsOver q NDelta.markedArrow}
    (hk : k ≫ coCartesianArrowsOver.proj q _ = SSet.const (NDelta.pt fun _ => ⦋0⦌))
    {a : K ⟶ fibre q (NDelta.pt fun _ => ⦋1⦌)}
    (ha : a ≫ (fibre q _).ι = k ≫ coCartesianArrowsOver.start q _)
    {m : K ⟶ fibre q (NDelta.pt fun _ => ⦋0⦌)}
    (hm : m ≫ (fibre q _).ι = k ≫ coCartesianArrowsOver.finish q _)
    {F : (fibre q (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶ fibre q (NDelta.pt fun _ => ⦋0⦌)}
    (hF : IsAssociatedFunctor q (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) F) :
    AreNaturallyEquivalent (a ≫ F) m := by
  let κ := k ≫ coCartesianArrowsOver.arrow q NDelta.markedArrow
  have hend : ∀ j : Fin 2, lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
      lift (snd _ _) (fst _ _) ≫ MonoidalClosed.uncurry κ = κ ≫ arrowEnd M j := fun j => by
    rw [comp_lift_assoc, lift_snd, lift_fst, InfinityCat.lift_const_uncurry]
  refine areNaturallyEquivalent_end hq hF (G := lift (snd _ _) (fst _ _) ≫ MonoidalClosed.uncurry κ)
    ⟨?_, fun z => ?_⟩ ?_ ?_
  · have e : κ ≫ (ihom (Δ[1] : SSet.{u})).map q =
        SSet.const (NDelta.markedArrow.{u}.app _ (NDelta.pt fun _ => ⦋0⦌)) := by
      rw [Category.assoc, coCartesianArrowsOver.arrow_map, ← Category.assoc, hk, const_comp]
    rw [Category.assoc, ← MonoidalClosed.uncurry_natural_right, e, uncurry_const, lift_fst_assoc]
    refine congrArg (snd K Δ[1] ≫ SSet.yonedaEquiv.symm ·) ((ihomEdge_markedArrow _).trans ?_)
    exact congrArg Edge.edge RightTensored.edgeOf_δ_one.{u}.symm
  · rw [comp_lift_assoc, lift_snd, lift_fst, ← ihomEdge_app]
    exact coCartesianArrowsOver.isCoCartesianEdge_arrow (k.app _ z)
  · rw [show (ι₀ : K ⟶ K ⊗ Δ[1]) = lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) from
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp), hend, ha, Category.assoc]
  · rw [show (ι₁ : K ⟶ K ⊗ Δ[1]) = lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) from
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp), hend, hm, Category.assoc]

/-- Over `[0]` transport to the last vertex lets the scalar act. -/
theorem areNaturallyEquivalent_lastVertex (hq : IsCoCartesianFibration q)
    {μ : pullback q NDelta.addMarked ⟶ fibre q (NDelta.pt fun _ => ⦋0⦌)}
    {h : pullback q NDelta.addMarked ⊗ Δ[1] ⟶ M}
    (hp : h ≫ q = pullback.snd q NDelta.addMarked ▷ Δ[1] ≫ nerveHomotopy DeltaN.lastVertex)
    (hc : ∀ v, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h)))
    (h₀ : ι₀ ≫ h = pullback.fst _ _) (h₁ : ι₁ ≫ h = μ ≫ (fibre q _).ι)
    {d : K ⟶ pullback q NDelta.addMarked}
    (hd : d ≫ pullback.snd _ _ = SSet.const (NDelta.pt fun _ => ⦋0⦌))
    {a : K ⟶ fibre q (NDelta.pt fun _ => ⦋1⦌)} (ha : a ≫ (fibre q _).ι = d ≫ pullback.fst _ _)
    {D : (fibre q (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶ fibre q (NDelta.pt fun _ => ⦋0⦌)}
    (hD : IsAssociatedFunctor q (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) D) :
    AreNaturallyEquivalent (a ≫ D) (d ≫ μ) := by
  refine areNaturallyEquivalent_end hq hD (G := d ▷ Δ[1] ≫ h) ⟨?_, fun z => ?_⟩ ?_ ?_
  · rw [Category.assoc, hp]
    refine (comp_whiskerRight_assoc _ _ _ _).symm.trans ((congrArg (· ▷ Δ[1] ≫ _) hd).trans ?_)
    exact const_whiskerRight_nerveHomotopy _ DeltaN.opPoint K
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hc _
  · rw [ι₀_comp_assoc, h₀, ha]
  · rw [ι₁_comp_assoc, h₁, Category.assoc]

/-- Over `[0]` transport from a point adds the unit. -/
theorem areNaturallyEquivalent_toPoint (hq : IsCoCartesianFibration q)
    {σ : (fibre q (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶ pullback q NDelta.addMarked}
    {s : (fibre q (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⊗ Δ[1] ⟶ M}
    (hp : s ≫ q = SSet.const (NDelta.pt fun _ => ⦋0⦌) ▷ Δ[1] ≫
      nerveHomotopy ((Functor.const (DeltaN.{u} 1)ᵒᵖ).map DeltaN.toPoint))
    (hc : ∀ v, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ s)))
    (h₀ : ι₀ ≫ s = (fibre q _).ι) (hσ : σ ≫ pullback.fst _ _ = ι₁ ≫ s)
    {a : (fibre q (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶ fibre q (NDelta.pt fun _ => ⦋1⦌)}
    (ha : a ≫ (fibre q _).ι = σ ≫ pullback.fst _ _)
    {U : (fibre q (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶ fibre q (NDelta.pt fun _ => ⦋1⦌)}
    (hU : IsAssociatedFunctor q (NDelta.edgeOf (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) U) :
    AreNaturallyEquivalent U a := by
  have h := areNaturallyEquivalent_end hq hU (a := 𝟙 _) (m := a) (G := s) ⟨?_, hc⟩
    (by rw [h₀, Category.id_comp]) (by rw [ha, hσ])
  · rwa [Category.id_comp] at h
  · rw [hp]
    refine (const_whiskerRight_nerveHomotopy _ DeltaN.opPoint _).trans
      (congrArg (snd _ _ ≫ SSet.yonedaEquiv.symm ·)
        (congrArg ComposableArrows.mk₁ (Quiver.Hom.unop_inj (funext fun k => ?_))))
    ext i : 3
    fin_cases i <;> rfl

variable {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- The families of `M` over `[n + 1]` with the last scalar forgotten are trivially fibred over
the bar construction. -/
theorem exists_trivialFibration (h : IsLeftTensored (reversedMonoidal p) r) :
    ∃ π : coCartesianArrowsOver (r ≫ p) NDelta.markedArrow ⟶
        pullback r (leftModuleOfFunctor.toAlgebra p (𝟙 A)),
      trivialFibrations π ∧
        π ≫ pullback.fst _ _ = coCartesianArrowsOver.finish (r ≫ p) _ ∧
        π ≫ pullback.snd _ _ ≫ leftModuleOfFunctor.source p (𝟙 A) =
          coCartesianArrowsOver.start (r ≫ p) _ ≫ r ∧
        π ≫ barToBase p r _ = coCartesianArrowsOver.proj (r ≫ p) _ := by
  obtain ⟨e, he₁, he₂⟩ := exists_iso_endLifts p r
  have h₁ : (coCartesianArrowsOver.toEndLifts r p NDelta.markedArrow
      (RightTensored.isCoCartesianEdge_map h) ≫ e.hom) ≫ pullback.fst _ _ =
        coCartesianArrowsOver.finish (r ≫ p) NDelta.markedArrow := by
    rw [Category.assoc, he₁, coCartesianArrowsOver.toEndLifts, pullback.lift_snd]
  refine ⟨_, MorphismProperty.comp_mem (MorphismProperty.monomorphisms SSet.{u}).rlp _ _
    (rlp_toEndLifts h) (MorphismProperty.of_isIso _ e.hom), h₁, ?_, ?_⟩
  · rw [Category.assoc, he₂, coCartesianArrowsOver.toEndLifts, pullback.lift_fst_assoc,
      coCartesianArrowsOver.map_start]
  · rw [barToBase, ← Category.assoc, h₁, coCartesianArrowsOver.finish_comp,
      NDelta.markedArrow_arrowEnd_one, Category.comp_id]

open StableRelativeTensor in
/-- Maps to the fibre over `[0]` of a monoidal infinity-category are essentially constant. -/
theorem isEssentiallyConstant_fibre_zero (hp : IsDeltaMonoidal 1 p)
    (x : K ⟶ fibre p (NDelta.pt fun _ => ⦋0⦌)) : IsEssentiallyConstant x := by
  have := hp.isCoCartesianFibration.1
  have : Quasicategory (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) := quasicategory_fibre p _
  have : Quasicategory (Δ[0] : SSet.{u}) :=
    ⟨fun _ _ _ _ _ => ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  obtain ⟨-, -, v, -, -⟩ := hp.isEquivalence_snd_fibre_zero (Δ[0] : SSet.{u})
  let a : (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌ :=
    (v.app _ (stdSimplex.obj₀Equiv.symm 0)).1
  obtain ⟨_, -, w, hw, -⟩ := hp.isEquivalence_snd_fibre_zero
    (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u})
  let c : K ⟶ (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) := SSet.const a
  refine ⟨a, ?_⟩
  have h₁ := hw.comp_left (lift x c)
  have h₂ := hw.comp_left (lift c c)
  simp only [Category.comp_id, lift_snd_assoc] at h₁ h₂
  have h := (h₁.trans h₂.symm).comp_right (fst _ _)
  simpa only [lift_fst] using h

/-- The first end of the bar construction over `[0]`. -/
theorem barEnds_fst_ι {N : SSet.{u}} (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) (l : N ⟶ A) :
    (barEnds p r l ≫ fst _ _) ≫ (tensoredUnderlying p r).ι =
      (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ pullback.fst r l :=
  (congrArg (· ≫ _) (lift_fst _ _)).trans (Subcomplex.lift_ι _ _)

/-- The second end of the bar construction over `[0]`. -/
theorem barEnds_snd_ι {N : SSet.{u}} (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) (l : N ⟶ A) :
    (barEnds p r l ≫ snd _ _) ≫ (tensoredUnderlying p l).ι =
      (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ pullback.snd r l :=
  (congrArg (· ≫ _) (lift_snd _ _)).trans (Subcomplex.lift_ι _ _)

/-- Over `[0]` the start of an arrow over a marked edge is a family over `[1]`. -/
theorem exists_start {k : K ⟶ coCartesianArrowsOver q NDelta.markedArrow}
    (hk : k ≫ coCartesianArrowsOver.proj q _ = SSet.const (NDelta.pt fun _ => ⦋0⦌)) :
    ∃ a : K ⟶ fibre q (NDelta.pt fun _ => ⦋1⦌),
      a ≫ (fibre q _).ι = k ≫ coCartesianArrowsOver.start q _ :=
  ⟨Subcomplex.lift _ (range_le_fibre q (NDelta.pt fun _ => ⦋1⦌)
    (k ≫ coCartesianArrowsOver.start q _) (by
      rw [Category.assoc, coCartesianArrowsOver.start_comp, ← Category.assoc, hk,
        NDelta.markedArrow_arrowEnd_zero, const_comp]
      exact congrArg SSet.const (nerveMap_app_mk₀ _ _))), Subcomplex.lift_ι _ _⟩

end FurtherTheory.UnitBar
