import Canon.InfinityCat.LeftTensored
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Fibre
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.EquivalencePullback
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleFibration
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.CartesianArrows
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.SelfTensored
import Canon.Lemmas.InfinityCat.TensorPairingExistence.ModuleArrows
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# Tensored infinity-categories from monoidal functors

For monoidal infinity-categories `A`, `B` and a monoidal functor `f : A ⟶ B`, the infinity-category
`B`, as tensored over `A` through `f`, is left tensored over `A`: over `[n]` an object is a family
of `n` objects of `A` and one object of the underlying infinity-category.  In particular the marked
source is an equivalence from the objects over the empty family to the underlying infinity-category
of `B`: over `[0]` the coCartesian edges that forget the marked entry are trivially fibred over
their sources, and both fibres over `[0]` are contractible.

See more: Lurie, *Higher algebra*, 4.2.2.

## Main results

* `InfinityCat.exists_isEquivalence_tensoredUnderlying_source`: the objects over the empty family.
* `LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor`: left tensored infinity-categories.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet InfinityCat

noncomputable section

namespace InfinityCat

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1}

/-- The fibre over `[0]` of a monoidal infinity-category is a unit for products. -/
theorem IsDeltaMonoidal.isEquivalence_snd_fibre_zero (hq : IsDeltaMonoidal 1 q) (Y : SSet.{u})
    [Quasicategory Y] :
    IsEquivalence (snd (fibre q (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) Y) := by
  have := hq.isCoCartesianFibration.1
  obtain ⟨F, -, hE⟩ := hq.segal fun _ => ⦋0⦌
  have : IsEmpty (DeltaN.Cell fun _ : Fin 1 => ⦋0⦌) := ⟨fun c => (c 0).elim0⟩
  let E : SSet.{u} := ∏ᶜ fun _ : DeltaN.Cell (fun _ : Fin 1 => ⦋0⦌) =>
    (fibre q (NDelta.corolla 1) : SSet.{u})
  have hu : ∀ {T : SSet.{u}} (a b : T ⟶ E), a = b := fun a b => Pi.hom_ext _ _ isEmptyElim
  have : IsIso (snd E Y) := ⟨CartesianMonoidalCategory.lift (Pi.lift isEmptyElim) (𝟙 Y),
    CartesianMonoidalCategory.hom_ext _ _ (hu _ _) (by simp), lift_snd _ _⟩
  have h₁ := IsEquivalence.whiskerRight hE Y
  obtain ⟨_, hEY, -⟩ := id h₁
  have h₂ := h₁.comp (isEquivalence_of_isIso (snd E Y))
  rwa [whiskerRight_snd] at h₂

/-- Over `[0]` the marked edges of a monoidal infinity-category are trivially fibred over their
sources. -/
theorem exists_isEquivalence_selfTensored_source (hq : IsCoCartesianFibration q) :
    ∃ S : (fibre (selfTensored.toOperad q ≫ q) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶
        (deltaUnderlying 1 q : SSet.{u}),
      S ≫ (deltaUnderlying 1 q).ι = (fibre _ _).ι ≫ selfTensored.source q ∧ IsEquivalence S := by
  have hM : NDelta.addMarked.{u}.app (op ⦋0⦌) (NDelta.pt fun _ => ⦋0⦌) = NDelta.corolla 1 :=
    nerveMap_app_mk₀ _ _
  have hle : Subcomplex.range
      ((fibre (selfTensored.toOperad q ≫ q) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ selfTensored.source q) ≤
      fibre q (NDelta.corolla 1) := range_le_fibre _ _ _ (by
    rw [Category.assoc, selfTensored.source_comp, selfTensored.toBase, ← Category.assoc,
      fibre_ι_comp, SSet.const_comp, hM])
  refine ⟨Subcomplex.lift _ hle, Subcomplex.lift_ι _ _, ?_⟩
  have hq₁ := hq.1
  have hT := (selfTensored.isCoCartesianFibration_toBase hq).1
  have := quasicategory_fibre q (NDelta.corolla.{u} 1)
  have : Quasicategory
      (fibre (selfTensored.toOperad q ≫ q) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) :=
    quasicategory_fibre (selfTensored.toBase q) _
  refine isEquivalence_of_trivialFibration _ fun n => ⟨fun {a b} sq => ?_⟩
  have hw := congrArg (· ≫ (fibre q (NDelta.corolla 1)).ι) sq.w
  simp only [Category.assoc, Subcomplex.lift_ι] at hw
  obtain ⟨σ, h₁, h₂, h₃⟩ := selfTensored.exists_extension hq
      (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
    (a ≫ (fibre (selfTensored.toOperad q ≫ q) (NDelta.pt fun _ => ⦋0⦌)).ι)
    (SSet.const (NDelta.pt fun _ => ⦋0⦌)) (b ≫ (fibre q (NDelta.corolla 1)).ι)
    (by rw [selfTensored.toBase, Category.assoc, fibre_ι_comp, comp_const, comp_const])
    (by rw [Category.assoc, fibre_ι_comp, comp_const, SSet.const_comp, hM])
    (hw.symm.trans (Category.assoc _ _ _).symm)
  refine ⟨⟨⟨Subcomplex.lift σ (range_le_fibre _ _ _ h₂), ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (fibre (selfTensored.toOperad q ≫ q) (NDelta.pt fun _ => ⦋0⦌)).ι,
      Category.assoc, Subcomplex.lift_ι, h₁]
  · rw [← cancel_mono (fibre q (NDelta.corolla 1)).ι, Category.assoc, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc, h₃]

/-- **The marked source is an equivalence**: the objects over the empty family of `B`, as tensored
over `A` through a map over the base, form the underlying infinity-category of `B`. -/
theorem exists_isEquivalence_tensoredUnderlying_source (hp : IsDeltaMonoidal 1 p)
    (hq : IsDeltaMonoidal 1 q) {f : A ⟶ B} (hf : f ≫ q = p) :
    ∃ S : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra q f) : SSet.{u}) ⟶
        (deltaUnderlying 1 q : SSet.{u}),
      S ≫ (deltaUnderlying 1 q).ι = (tensoredUnderlying p _).ι ≫ leftModuleOfFunctor.source q f ∧
        IsEquivalence S := by
  let s : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋0⦌
  have hq₁ := hq.isCoCartesianFibration.1
  have hp₁ := hp.isCoCartesianFibration.1
  have := quasicategory_fibre q (NDelta.corolla.{u} 1)
  have := quasicategory_fibre q s
  have := quasicategory_fibre p s
  obtain ⟨F, hFι, hF⟩ := exists_isEquivalence_selfTensored_source hq.isCoCartesianFibration
  let r := fibreMap (p := selfTensored.toOperad q ≫ q) (q := q) (selfTensored.toOperad q) rfl s
  have hr : IsIsofibration r :=
    isIsofibration_fibreMap _ _ (selfTensored.isIsofibration_toOperad hq.isCoCartesianFibration) s
  have h : IsEquivalence (CartesianMonoidalCategory.lift r F) :=
    (hq.isEquivalence_snd_fibre_zero _).of_comp_right (by rw [lift_snd]; exact hF)
  let y := fibreMap (p := p) (q := q) f hf s
  have hP := h.pullback_lift hr y
  have hS := hP.comp (hp.isEquivalence_snd_fibre_zero _)
  rw [lift_snd] at hS
  obtain ⟨hPq, -⟩ := id hS
  -- the fibre over the empty family is the pullback of the fibres
  have hι₁ : r ≫ (fibre q s).ι = (fibre _ s).ι ≫ selfTensored.toOperad q := Subcomplex.lift_ι _ _
  have hι₂ : y ≫ (fibre q s).ι = (fibre p s).ι ≫ f := Subcomplex.lift_ι _ _
  let ι₀ := (fibre (leftModuleOfFunctor.toAlgebra q f ≫ p) s).ι
  have hc : pullback.fst f (selfTensored.toOperad q) ≫ f =
      pullback.snd _ _ ≫ selfTensored.toOperad q := pullback.condition
  have hle : Subcomplex.range (ι₀ ≫ pullback.snd _ _) ≤
      fibre (selfTensored.toOperad q ≫ q) s := range_le_fibre _ _ _ (by
    rw [Category.assoc, ← Category.assoc (pullback.snd f (selfTensored.toOperad q)), ← hc,
      Category.assoc (pullback.fst f (selfTensored.toOperad q)), hf]
    exact fibre_ι_comp _ _)
  let φ : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra q f) : SSet.{u}) ⟶ pullback y r :=
    pullback.lift (fibreMap (leftModuleOfFunctor.toAlgebra q f) rfl s) (Subcomplex.lift _ hle) (by
      rw [← cancel_mono (fibre q s).ι, Category.assoc, hι₂, Category.assoc, hι₁, fibreMap,
        Subcomplex.lift_ι_assoc, Subcomplex.lift_ι_assoc]
      exact congrArg (ι₀ ≫ ·) hc)
  let μ : pullback y r ⟶ leftModuleOfFunctor q f :=
    pullback.lift (pullback.fst y r ≫ (fibre p s).ι) (pullback.snd y r ≫ (fibre _ s).ι) (by
      rw [Category.assoc, Category.assoc, ← hι₁, ← hι₂, pullback.condition_assoc])
  have hμ : Subcomplex.range μ ≤ fibre (leftModuleOfFunctor.toAlgebra q f ≫ p) s :=
    range_le_fibre _ _ _ (by
      rw [← Category.assoc]
      change (pullback.lift _ _ _ ≫ pullback.fst _ _) ≫ p = _
      rw [pullback.lift_fst, Category.assoc, fibre_ι_comp, comp_const])
  have : IsIso φ := by
    refine ⟨Subcomplex.lift μ hμ, ?_, ?_⟩
    · rw [← cancel_mono ι₀, Category.assoc, Subcomplex.lift_ι, Category.id_comp]
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, fibreMap,
          Subcomplex.lift_ι]
        rfl
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Subcomplex.lift_ι]
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← cancel_mono (fibre p s).ι,
          Category.assoc, fibreMap, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
        exact pullback.lift_fst _ _ _
      · rw [Category.assoc, pullback.lift_snd, Category.id_comp,
          ← cancel_mono (fibre (selfTensored.toOperad q ≫ q) s).ι, Category.assoc,
          Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
        exact pullback.lift_snd _ _ _
  have : InnerFibration (leftModuleOfFunctor.toAlgebra q f ≫ p) := by
    obtain ⟨-, -, hri, -⟩ :=
      leftModuleOfFunctor.isIsofibration_toAlgebra (f := f) hp.isCoCartesianFibration
        hq.isCoCartesianFibration
    exact ⟨innerFibrations.comp_mem _ _ hri.mem InnerFibration.mem⟩
  have : Quasicategory (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra q f) : SSet.{u}) :=
    quasicategory_fibre _ _
  refine ⟨φ ≫ pullback.snd y r ≫ F, ?_, (isEquivalence_of_isIso φ).comp hS⟩
  rw [Category.assoc, Category.assoc, hFι, pullback.lift_snd_assoc, Subcomplex.lift_ι_assoc]
  rfl

end InfinityCat

namespace LanglandsTheory.RankOne

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1}

/-- The edge from `[n + 1]` to `[n]` that forgets the marked vertex. -/
abbrev forgetMarkedEdge (n : ℕ) :
    SSet.Edge (NDelta.pt.{u} fun _ : Fin 1 => ⦋n + 1⦌) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) :=
  nerve.edgeMk (DeltaN.skipMarked.{u}.app (DeltaN.of.{u} fun _ : Fin 1 => ⦋n⦌)).op

/-- Naturally equivalent components give naturally equivalent maps into a product. -/
theorem areNaturallyEquivalent_piLift {ι : Type} {K : SSet.{u}} {Z : ι → SSet.{u}}
    {f g : ∀ i, K ⟶ Z i} (h : ∀ i, AreNaturallyEquivalent (f i) (g i)) :
    AreNaturallyEquivalent (Pi.lift f) (Pi.lift g) := by
  choose H h₀ h₁ hH using h
  refine ⟨Pi.lift H, Pi.hom_ext _ _ fun i => ?_, Pi.hom_ext _ _ fun i => ?_, fun k => ?_⟩
  · rw [Category.assoc, Pi.lift_π, h₀, Pi.lift_π]
  · rw [Category.assoc, Pi.lift_π, h₁, Pi.lift_π]
  · refine isInvertibleEdge_pi _ fun i => isInvertibleEdge_of_edge_eq ?_ (hH i k)
    change _ = (Pi.π Z i).app _ _
    refine Eq.trans ?_ (SSet.yonedaEquiv_comp
      (lift (SSet.const k) (𝟙 Δ[1]) ≫ Pi.lift H) (Pi.π Z i))
    rw [Category.assoc, Pi.lift_π]
    rfl

/-- A product with an equivalence of quasicategories is one. -/
theorem isEquivalence_whiskerLeft {X Y : SSet.{u}} {F : X ⟶ Y} (h : InfinityCat.IsEquivalence F)
    (Z : SSet.{u}) [Quasicategory Z] : InfinityCat.IsEquivalence (Z ◁ F) := by
  let e : ∀ W : SSet.{u}, Z ⊗ W ≅ W ⊗ Z := fun W =>
    ⟨lift (snd _ _) (fst _ _), lift (snd _ _) (fst _ _), by simp, by simp⟩
  have h' := (h.whiskerRight Z).iso_comp_iso (e X) (e Y).symm
  convert h' using 1
  apply CartesianMonoidalCategory.hom_ext <;> simp [e]

/-- **The family and the last entry**: the functors that forget the last entry and keep it alone
form an equivalence from the fibre over `[n + 1]`. -/
theorem isEquivalence_lift_forgetMarked (hq : IsDeltaMonoidal 1 q) (n : ℕ)
    {F : (fibre q (NDelta.pt fun _ : Fin 1 => ⦋n + 1⦌) : SSet.{u}) ⟶
      fibre q (NDelta.pt fun _ : Fin 1 => ⦋n⦌)}
    (hF : IsAssociatedFunctor q (forgetMarkedEdge n) F)
    {G : (fibre q (NDelta.pt fun _ : Fin 1 => ⦋n + 1⦌) : SSet.{u}) ⟶ fibre q (NDelta.corolla 1)}
    (hG : IsAssociatedFunctor q
      (NDelta.cellEdge (fun _ : Fin 1 => ⦋n + 1⦌) fun _ => Fin.last n) G) :
    InfinityCat.IsEquivalence (lift F G) := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  let X : SSet.{u} := fibre q (NDelta.corolla 1)
  have : Quasicategory X := quasicategory_fibre q _
  obtain ⟨Fm, hFm, hEm⟩ := hq.segal fun _ : Fin 1 => ⦋n⦌
  obtain ⟨Fn, hFn, hEn⟩ := hq.segal fun _ : Fin 1 => ⦋n + 1⦌
  let e : ((∏ᶜ fun _ : DeltaN.Cell (fun _ : Fin 1 => ⦋n⦌) => X) ⊗ X) ⟶
      ∏ᶜ fun _ : DeltaN.Cell (fun _ : Fin 1 => ⦋n + 1⦌) => X :=
    Pi.lift fun c => Fin.lastCases (motive := fun _ => _ ⟶ X) (snd _ _)
      (fun j => fst _ _ ≫ Pi.π (fun _ : DeltaN.Cell (fun _ : Fin 1 => ⦋n⦌) => X) fun _ => j) (c 0)
  let e' : (∏ᶜ fun _ : DeltaN.Cell (fun _ : Fin 1 => ⦋n + 1⦌) => X) ⟶
      (∏ᶜ fun _ : DeltaN.Cell (fun _ : Fin 1 => ⦋n⦌) => X) ⊗ X :=
    lift (Pi.lift fun c => Pi.π _ fun _ => Fin.castSucc (c 0)) (Pi.π _ fun _ => Fin.last n)
  have hcell : ∀ {m : ℕ} (c : DeltaN.Cell (fun _ : Fin 1 => ⦋m⦌)), (fun _ => c 0) = c :=
    fun c => funext fun k => congrArg c (Subsingleton.elim 0 k)
  have : IsIso e := by
    refine ⟨e', ?_, ?_⟩
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp [e, e'])
      refine Pi.hom_ext _ _ fun c => ?_
      simp [e, e', hcell c]
    · refine Pi.hom_ext _ _ fun c => ?_
      rw [← hcell c]
      induction c 0 using Fin.lastCases <;> simp [e, e']
  have : Quasicategory (∏ᶜ fun _ : DeltaN.Cell (fun _ : Fin 1 => ⦋n⦌) => X) := hEm.2.1
  have := quasicategory_tensorObj (∏ᶜ fun _ : DeltaN.Cell (fun _ : Fin 1 => ⦋n⦌) => X) X
  have hw : InfinityCat.IsEquivalence (Pi.lift Fm ▷ X ≫ e) :=
    (hEm.whiskerRight X).comp (isEquivalence_of_isIso e)
  refine hw.of_comp_right (hEn.of_areNaturallyEquivalent ?_)
  have hcomp : lift F G ≫ Pi.lift Fm ▷ X ≫ e = Pi.lift fun c =>
      Fin.lastCases (motive := fun _ => _ ⟶ X) G (fun j => F ≫ Fm fun _ => j) (c 0) := by
    refine Pi.hom_ext _ _ fun c => ?_
    simp only [Category.assoc, Pi.lift_π, e]
    induction c 0 using Fin.lastCases <;> simp [X]
  rw [hcomp]
  refine areNaturallyEquivalent_piLift fun c => ?_
  obtain ⟨j, rfl⟩ : ∃ j, (fun _ => j) = c := ⟨c 0, hcell c⟩
  induction j using Fin.lastCases with
  | last =>
    simp only [Fin.lastCases_last]
    exact (hFn _).areNaturallyEquivalent hc rfl hG
  | cast j =>
    simp only [Fin.lastCases_castSucc]
    refine AreNaturallyEquivalent.symm (X := X)
      (IsAssociatedFunctor.areNaturallyEquivalent_comp hc ?_ hF (hFm fun _ => j) (hFn _))
    refine congrArg Quiver.Hom.op (funext fun k => ?_)
    ext i : 3
    change (Fin.last (n + 1)).succAbove ((SimplexCategory.mkOfSucc j).toOrderHom i) =
      (SimplexCategory.mkOfSucc j.castSucc).toOrderHom i
    rw [Fin.succAbove_last]
    fin_cases i <;> rfl

/-- Adding a marked vertex to `[n]` gives `[n + 1]`. -/
theorem addMarked_app_pt (n : ℕ) :
    NDelta.addMarked.{u}.app (op ⦋0⦌) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) =
      NDelta.pt fun _ : Fin 1 => ⦋n + 1⦌ :=
  ComposableArrows.ext₀ rfl

/-- Over `[n]` the marked edges of a coCartesian fibration are trivially fibred over their
sources. -/
theorem exists_isEquivalence_selfTensored_fibreSource (hq : IsCoCartesianFibration q) (n : ℕ) :
    ∃ S : (fibre (selfTensored.toOperad q ≫ q) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶
        fibre q (NDelta.pt fun _ : Fin 1 => ⦋n + 1⦌),
      S ≫ (fibre q _).ι = (fibre _ _).ι ≫ selfTensored.source q ∧
        InfinityCat.IsEquivalence S := by
  let s : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ : Fin 1 => ⦋n⦌
  let t : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ : Fin 1 => ⦋n + 1⦌
  have hM : NDelta.addMarked.{u}.app (op ⦋0⦌) s = t := addMarked_app_pt n
  have hle : Subcomplex.range ((fibre (selfTensored.toOperad q ≫ q) s).ι ≫ selfTensored.source q) ≤
      fibre q t := range_le_fibre _ _ _ (by
    rw [Category.assoc, selfTensored.source_comp, selfTensored.toBase, ← Category.assoc,
      fibre_ι_comp, SSet.const_comp, hM])
  refine ⟨Subcomplex.lift _ hle, Subcomplex.lift_ι _ _, ?_⟩
  have := hq.1
  have hT := (selfTensored.isCoCartesianFibration_toBase hq).1
  have := quasicategory_fibre q t
  have : Quasicategory (fibre (selfTensored.toOperad q ≫ q) s : SSet.{u}) :=
    quasicategory_fibre (selfTensored.toBase q) _
  refine InfinityCat.isEquivalence_of_trivialFibration _ fun m => ⟨fun {a b} sq => ?_⟩
  have hw := congrArg (· ≫ (fibre q t).ι) sq.w
  simp only [Category.assoc] at hw
  obtain ⟨σ, h₁, h₂, h₃⟩ := selfTensored.exists_extension hq
    (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι
    (a ≫ (fibre (selfTensored.toOperad q ≫ q) s).ι)
    (SSet.const s) (b ≫ (fibre q t).ι)
    (by rw [selfTensored.toBase, Category.assoc, fibre_ι_comp, comp_const, comp_const])
    (by rw [Category.assoc, fibre_ι_comp, comp_const, SSet.const_comp, hM])
    (hw.symm.trans (Category.assoc _ _ _).symm)
  refine ⟨⟨⟨Subcomplex.lift σ (range_le_fibre _ _ _ h₂), ?_, ?_⟩⟩⟩
  · rw [← cancel_mono (fibre (selfTensored.toOperad q ≫ q) s).ι, Category.assoc, Subcomplex.lift_ι,
      h₁]
  · rw [← cancel_mono (fibre q t).ι, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, h₃]

/-- A marked edge is the transport of its source along forgetting the marked vertex. -/
theorem areNaturallyEquivalent_fibreMap_toOperad (hq : IsCoCartesianFibration q) (n : ℕ)
    {S : (fibre (selfTensored.toOperad q ≫ q) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶
      fibre q (NDelta.pt fun _ : Fin 1 => ⦋n + 1⦌)}
    (hS : S ≫ (fibre q _).ι = (fibre _ _).ι ≫ selfTensored.source q)
    {F : (fibre q (NDelta.pt fun _ : Fin 1 => ⦋n + 1⦌) : SSet.{u}) ⟶
      fibre q (NDelta.pt fun _ : Fin 1 => ⦋n⦌)}
    (hF : IsAssociatedFunctor q (forgetMarkedEdge n) F) :
    AreNaturallyEquivalent (S ≫ F) (fibreMap (p := selfTensored.toOperad q ≫ q) (q := q)
      (selfTensored.toOperad q) rfl (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) := by
  let s : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ : Fin 1 => ⦋n⦌
  obtain ⟨h, ⟨hh, hhc⟩, h₀, h₁⟩ := hF
  let k := (fibre (selfTensored.toOperad q ≫ q) s).ι ≫ (selfTensored q).ι
  have hk : MonoidalClosed.uncurry k ≫ q =
      fst _ _ ≫ SSet.yonedaEquiv.symm (forgetMarkedEdge.{u} n).edge := by
    rw [← MonoidalClosed.uncurry_natural_right]
    have e : k ≫ (ihom (Δ[1] : SSet.{u})).map q = SSet.const (NDelta.markedArrow.{u}.app _ s) := by
      rw [Category.assoc, selfTensored.ι_map, selfTensored.toBase, ← Category.assoc, fibre_ι_comp,
        SSet.const_comp]
    rw [e, InfinityCat.uncurry_const]
    exact congrArg (fst _ _ ≫ SSet.yonedaEquiv.symm ·) (ihomEdge_markedArrow _)
  have hswap : ∀ i : Fin 2,
      lift (𝟙 (fibre (selfTensored.toOperad q ≫ q) s : SSet.{u}))
          (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
          lift (snd _ _) (fst _ _) ≫ MonoidalClosed.uncurry k = k ≫ arrowEnd B i := fun i => by
    rw [← InfinityCat.lift_const_uncurry, ← Category.assoc, comp_lift, lift_snd, lift_fst]
  refine Straightening.areNaturallyEquivalent_of_transformations hq
    (forgetMarkedEdge.{u} n).tgt_eq (G := S ▷ Δ[1] ≫ h)
    (G' := lift (snd _ _) (fst _ _) ≫ MonoidalClosed.uncurry k)
    ⟨by rw [Category.assoc, hh, whiskerRight_snd_assoc], fun x => ?_⟩
    ⟨by rw [Category.assoc, hk, lift_fst_assoc], fun x => ?_⟩ ?_ ?_ ?_
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hhc _
  · rw [← Category.assoc, comp_lift, lift_snd, lift_fst, ← ihomEdge_app]
    exact selfTensored.isCoCartesianEdge_vertex _
  · rw [ι₀_comp_assoc, h₀, hS]
    exact (hswap 0).symm
  · rw [ι₁_comp_assoc, h₁, Category.assoc]
  · refine (hswap 1).trans ?_
    rw [fibreMap, Subcomplex.lift_ι, Category.assoc]
    rfl

/-- Over `[n]` the family and the last entry of the marked source are an equivalence. -/
theorem exists_fibreSource (hp : IsCoCartesianFibration p) (hq : IsDeltaMonoidal 1 q) {f : A ⟶ B}
    (hf : f ≫ q = p) (n : ℕ)
    {G : (fibre q (NDelta.pt fun _ : Fin 1 => ⦋n + 1⦌) : SSet.{u}) ⟶ fibre q (NDelta.corolla 1)}
    (hG : IsAssociatedFunctor q
      (NDelta.cellEdge (fun _ : Fin 1 => ⦋n + 1⦌) fun _ => Fin.last n) G) :
    ∃ S : (fibre (leftModuleOfFunctor.toAlgebra q f ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) :
        SSet.{u}) ⟶ fibre q (NDelta.pt fun _ : Fin 1 => ⦋n + 1⦌),
      S ≫ (fibre q _).ι = (fibre _ _).ι ≫ leftModuleOfFunctor.source q f ∧
        InfinityCat.IsEquivalence (lift (fibreMap (leftModuleOfFunctor.toAlgebra q f) rfl
          (NDelta.pt fun _ : Fin 1 => ⦋n⦌)) (S ≫ G)) := by
  let s : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ : Fin 1 => ⦋n⦌
  have hc := hq.isCoCartesianFibration
  have := hp.1
  have := hc.1
  have := quasicategory_fibre q s
  have := quasicategory_fibre p s
  have := quasicategory_fibre q (NDelta.corolla.{u} 1)
  obtain ⟨S₁, hS₁ι, hS₁⟩ := exists_isEquivalence_selfTensored_fibreSource hc n
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
    (forgetMarkedEdge.{u} n)
  let r := fibreMap (p := selfTensored.toOperad q ≫ q) (q := q) (selfTensored.toOperad q) rfl s
  have hr : InfinityCat.IsIsofibration r :=
    isIsofibration_fibreMap _ _ (selfTensored.isIsofibration_toOperad hc) s
  have h : InfinityCat.IsEquivalence (lift r (S₁ ≫ G)) := by
    have := hS₁.comp (isEquivalence_lift_forgetMarked hq n hF hG)
    rw [comp_lift] at this
    exact this.of_areNaturallyEquivalent
      ((areNaturallyEquivalent_fibreMap_toOperad hc n hS₁ι hF).lift_left _)
  let y := fibreMap (p := p) (q := q) f hf s
  have hP := h.pullback_lift hr y
  have hι₁ : r ≫ (fibre q s).ι = (fibre _ s).ι ≫ selfTensored.toOperad q := Subcomplex.lift_ι _ _
  have hι₂ : y ≫ (fibre q s).ι = (fibre p s).ι ≫ f := Subcomplex.lift_ι _ _
  let ι₀ := (fibre (leftModuleOfFunctor.toAlgebra q f ≫ p) s).ι
  have hcd : pullback.fst f (selfTensored.toOperad q) ≫ f =
      pullback.snd _ _ ≫ selfTensored.toOperad q := pullback.condition
  have hle : Subcomplex.range (ι₀ ≫ pullback.snd _ _) ≤
      fibre (selfTensored.toOperad q ≫ q) s := range_le_fibre _ _ _ (by
    rw [Category.assoc, ← Category.assoc (pullback.snd f (selfTensored.toOperad q)), ← hcd,
      Category.assoc (pullback.fst f (selfTensored.toOperad q)), hf]
    exact fibre_ι_comp _ _)
  let φ : (fibre (leftModuleOfFunctor.toAlgebra q f ≫ p) s : SSet.{u}) ⟶ pullback y r :=
    pullback.lift (fibreMap (leftModuleOfFunctor.toAlgebra q f) rfl s) (Subcomplex.lift _ hle) (by
      rw [← cancel_mono (fibre q s).ι, Category.assoc, hι₂, Category.assoc, hι₁, fibreMap,
        Subcomplex.lift_ι_assoc, Subcomplex.lift_ι_assoc]
      exact congrArg (ι₀ ≫ ·) hcd)
  let μ : pullback y r ⟶ leftModuleOfFunctor q f :=
    pullback.lift (pullback.fst y r ≫ (fibre p s).ι) (pullback.snd y r ≫ (fibre _ s).ι) (by
      rw [Category.assoc, Category.assoc, ← hι₁, ← hι₂, pullback.condition_assoc])
  have hμ : Subcomplex.range μ ≤ fibre (leftModuleOfFunctor.toAlgebra q f ≫ p) s :=
    range_le_fibre _ _ _ (by
      rw [← Category.assoc]
      change (pullback.lift _ _ _ ≫ pullback.fst _ _) ≫ p = _
      rw [pullback.lift_fst, Category.assoc, fibre_ι_comp, comp_const])
  have : IsIso φ := by
    refine ⟨Subcomplex.lift μ hμ, ?_, ?_⟩
    · rw [← cancel_mono ι₀, Category.assoc, Subcomplex.lift_ι, Category.id_comp]
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, fibreMap,
          Subcomplex.lift_ι]
        rfl
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Subcomplex.lift_ι]
    · refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← cancel_mono (fibre p s).ι,
          Category.assoc, fibreMap, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
        exact pullback.lift_fst _ _ _
      · rw [Category.assoc, pullback.lift_snd, Category.id_comp,
          ← cancel_mono (fibre (selfTensored.toOperad q ≫ q) s).ι, Category.assoc,
          Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
        exact pullback.lift_snd _ _ _
  obtain ⟨hPq, -⟩ := id hP
  have : Quasicategory (fibre (leftModuleOfFunctor.toAlgebra q f ≫ p) s : SSet.{u}) :=
    quasicategory_of_iso (asIso φ).symm
  refine ⟨φ ≫ pullback.snd y r ≫ S₁, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, hS₁ι, pullback.lift_snd_assoc,
      Subcomplex.lift_ι_assoc]
    rfl
  · have h' := (InfinityCat.isEquivalence_of_isIso φ).comp hP
    rw [comp_lift, pullback.lift_fst] at h'
    simp only [Category.assoc]
    exact h'

/-- **`B`, as tensored over `A` through a monoidal functor, is left tensored over `A`.** -/
theorem isLeftTensored_leftModuleOfFunctor (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
    {f : A ⟶ B} (hf : IsMonoidalFunctor p q f) :
    IsLeftTensored p (leftModuleOfFunctor.toAlgebra q f) := by
  have hA := hp.isCoCartesianFibration
  have hB := hq.isCoCartesianFibration
  have hM := hf.isCoCartesianFibration_module hA hB
  refine ⟨hp, leftModuleOfFunctor.isIsofibration_toAlgebra hA hB, hM,
    fun e he => ((hf.isCoCartesianEdge_module_iff hA hB e).1 he).1, fun n => ?_⟩
  have := hA.1
  have := hB.1
  have := quasicategory_fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌)
  have := quasicategory_fibre q (NDelta.corolla.{u} 1)
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hM
    (NDelta.lastVertexEdge n)
  obtain ⟨G, hG⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hB
    (NDelta.cellEdge (fun _ : Fin 1 => ⦋n + 1⦌) fun _ => Fin.last n)
  obtain ⟨S, hSι, hS⟩ := exists_fibreSource hA hq hf.1 n hG
  obtain ⟨S₀, hS₀ι, hS₀⟩ :=
    InfinityCat.exists_isEquivalence_tensoredUnderlying_source hp hq hf.1
  refine ⟨F, hF, (isEquivalence_whiskerLeft hS₀ _).of_comp_right ?_⟩
  rw [lift_whiskerLeft]
  refine hS.of_areNaturallyEquivalent (AreNaturallyEquivalent.lift ?_ _)
  obtain ⟨a, ⟨ha, hac⟩, ha₀, ha₁⟩ := hF
  obtain ⟨b, ⟨hb, hbc⟩, hb₀, hb₁⟩ := hG
  have hbase : leftModuleOfFunctor.source q f ≫ q =
      (leftModuleOfFunctor.toAlgebra q f ≫ p) ≫ NDelta.addMarked := by
    rw [leftModuleOfFunctor.source, Category.assoc, selfTensored.source_comp, selfTensored.toBase,
      leftModuleOfFunctor.toAlgebra, ← hf.1]
    simp only [← Category.assoc]
    rw [pullback.condition]
  have hedge : NDelta.addMarked.{u}.app (op ⦋1⦌) (NDelta.lastVertexEdge n).edge =
      (NDelta.cellEdge (fun _ : Fin 1 => ⦋n + 1⦌) fun _ => Fin.last n).edge := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
    refine congrArg Quiver.Hom.op (funext fun k => ?_)
    ext i : 3
    fin_cases i <;> rfl
  refine Straightening.areNaturallyEquivalent_of_transformations hB
    (NDelta.cellEdge (fun _ : Fin 1 => ⦋n + 1⦌) fun _ => Fin.last n).tgt_eq
    (G := S ▷ Δ[1] ≫ b) (G' := a ≫ leftModuleOfFunctor.source q f)
    ⟨by rw [Category.assoc, hb, whiskerRight_snd_assoc], fun x => ?_⟩
    ⟨?_, fun x => ?_⟩ ?_ ?_ ?_
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hbc _
  · rw [Category.assoc, hbase, ← Category.assoc, ha, Category.assoc, SSet.yonedaEquiv_symm_comp,
      hedge]
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact ((hf.isCoCartesianEdge_module_iff hA hB _).1 (hac x)).2
  · rw [ι₀_comp_assoc, hb₀, hSι, ← Category.assoc ι₀, ha₀]
  · rw [ι₁_comp_assoc, hb₁, Category.assoc]
  · rw [← Category.assoc, ha₁, Category.assoc, Category.assoc]
    exact congrArg (F ≫ ·) hS₀ι.symm

end LanglandsTheory.RankOne

end
