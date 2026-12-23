import Canon.Lemmas.FurtherTheory.LeftTensored.BaseChange
import Canon.Lemmas.FoundationalLemmas.SelfTensoredFibres.Source
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.RelativeLocalization.Transport
import Canon.Lemmas.InfinityCat.TensorPairingExistence.ModuleArrows

/-!
# A monoidal infinity-category as left tensored over itself

Over `[n]` an object of the action of a monoidal infinity-category `B` on itself is a family of `n`
objects and a marked one: its marked source is the family of all `n + 1` of them.  So `B` is left
tensored over itself, and through a monoidal functor `f : A ⟶ B` over `A`.

## Main results

* `FurtherTheory.LeftTensored.areNaturallyEquivalent_of_marked`: forgetting the marked object is
  transport of the marked source.
* `FurtherTheory.LeftTensored.isLeftTensored_selfTensored`
* `FurtherTheory.LeftTensored.isLeftTensored_leftModuleOfFunctor`
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat
open MonoidalClosed (uncurry uncurry_natural_right)

namespace FurtherTheory.LeftTensored

variable {A B K : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1}

/-- The edge from `[n + 1]` to `[n]` that forgets the marked vertex. -/
abbrev forgetMarkedEdge (n : ℕ) :
    SSet.Edge (NDelta.pt.{u} fun _ : Fin 1 => ⦋n + 1⦌) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) :=
  nerve.edgeMk (DeltaN.skipMarked.{u}.app (DeltaN.of.{u} fun _ : Fin 1 => ⦋n⦌)).op

/-- **Forgetting the marked object is transport** of the marked source along the edge that forgets
the marked vertex. -/
theorem areNaturallyEquivalent_of_marked (hq : IsCoCartesianFibration q) {n : ℕ}
    {F : (fibre q (NDelta.pt fun _ : Fin 1 => ⦋n + 1⦌) : SSet.{u}) ⟶
      fibre q (NDelta.pt fun _ : Fin 1 => ⦋n⦌)}
    (hF : IsAssociatedFunctor q (forgetMarkedEdge n) F) (g : K ⟶ (selfTensored q : SSet.{u}))
    {a : K ⟶ (fibre q (NDelta.pt fun _ : Fin 1 => ⦋n + 1⦌) : SSet.{u})}
    {b : K ⟶ (fibre q (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u})}
    (ha : a ≫ (fibre q _).ι = g ≫ selfTensored.source q)
    (hb : b ≫ (fibre q _).ι = g ≫ selfTensored.toOperad q) :
    AreNaturallyEquivalent (a ≫ F) b := by
  have hg : g ≫ selfTensored.toBase q = SSet.const (NDelta.pt fun _ => ⦋n⦌) := by
    rw [selfTensored.toBase, ← Category.assoc, ← hb, Category.assoc, fibre_ι_comp, comp_const]
  have hends : ∀ i : Fin 2, lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
      lift (snd _ _) (fst _ _) ≫ uncurry (g ≫ (selfTensored q).ι) =
        g ≫ (selfTensored q).ι ≫ arrowEnd B i := fun i => by
    rw [← Category.assoc g, ← InfinityCat.lift_const_uncurry, ← Category.assoc, comp_lift, lift_snd,
      lift_fst]
  refine hF.areNaturallyEquivalent_comp_of_transformation hq
    (h := lift (snd _ _) (fst _ _) ≫ uncurry (g ≫ (selfTensored q).ι)) ⟨?_, fun x => ?_⟩
    ((hends 0).trans ha.symm) ((hends 1).trans hb.symm)
  · rw [Category.assoc, ← uncurry_natural_right, Category.assoc, selfTensored.ι_map,
      ← Category.assoc g, hg, SSet.const_comp, InfinityCat.uncurry_const, lift_fst_assoc]
    exact congrArg (snd _ _ ≫ SSet.yonedaEquiv.symm ·) (ihomEdge_markedArrow _)
  · rw [← Category.assoc, comp_lift, lift_snd, lift_fst, ← ihomEdge_app]
    exact selfTensored.isCoCartesianEdge_vertex _

/-- The marked source of an object over `[n]`. -/
noncomputable def fibreSource (q : B ⟶ NDelta.{u} 1) (n : ℕ) :
    (fibre (selfTensored.toBase q) (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}) ⟶
      fibre q (NDelta.pt fun _ : Fin 1 => ⦋n + 1⦌) :=
  Subcomplex.lift ((fibre _ _).ι ≫ selfTensored.source q) (range_le_fibre _ _ _ (by
    rw [Category.assoc, selfTensored.source_comp, selfTensored.toBase, ← Category.assoc,
      fibre_ι_comp, SSet.const_comp, FoundationalLemmas.SelfTensoredFibres.addMarked_pt]))

/-- The marked source as an object of `B`. -/
theorem fibreSource_ι (q : B ⟶ NDelta.{u} 1) (n : ℕ) :
    fibreSource q n ≫ (fibre q _).ι = (fibre _ _).ι ≫ selfTensored.source q :=
  Subcomplex.lift_ι _ _

/-- Over `[n]` an object is determined by its marked source. -/
theorem isEquivalence_fibreSource (hq : IsCoCartesianFibration q) (n : ℕ) :
    IsEquivalence (fibreSource q n) := by
  suffices h : ∀ (v : (NDelta.{u} 1) _⦋0⦌) (_ : NDelta.addMarked.app _ (NDelta.pt fun _ => ⦋n⦌) = v)
      (G : (fibre (selfTensored.toBase q) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶ fibre q v),
      G ≫ (fibre q v).ι = (fibre _ _).ι ≫ selfTensored.source q → IsEquivalence G from
    h _ (FoundationalLemmas.SelfTensoredFibres.addMarked_pt n) _ (fibreSource_ι q n)
  rintro _ rfl G hG
  obtain rfl : G = FoundationalLemmas.SelfTensoredFibres.sourceFibre q _ :=
    (cancel_mono (fibre q _).ι).1 (hG.trans (Subcomplex.lift_ι _ _).symm)
  exact FoundationalLemmas.SelfTensoredFibres.isEquivalence_sourceFibre hq _

/-- The families of `n` objects with one more object are the families of `n + 1` objects. -/
theorem exists_iso_pi_cell (X : SSet.{u}) [Quasicategory X] (n : ℕ) :
    ∃ e : (∏ᶜ fun _ : DeltaN.Cell (fun _ : Fin 1 => ⦋n⦌) => X) ⊗ X ≅
        ∏ᶜ fun _ : DeltaN.Cell (fun _ : Fin 1 => ⦋n + 1⦌) => X,
      ∀ {K : SSet.{u}} (φ : ∀ _ : DeltaN.Cell (fun _ : Fin 1 => ⦋n + 1⦌), K ⟶ X)
        (a : ∀ _ : DeltaN.Cell (fun _ : Fin 1 => ⦋n⦌), K ⟶ X) (b : K ⟶ X),
        (∀ j : Fin n, AreNaturallyEquivalent (φ fun _ => j.castSucc) (a fun _ => j)) →
          AreNaturallyEquivalent (φ fun _ => Fin.last n) b →
            AreNaturallyEquivalent (Pi.lift φ) (lift (Pi.lift a) b ≫ e.hom) := by
  have hc : ∀ {m : ℕ} (c : DeltaN.Cell (fun _ : Fin 1 => ⦋m⦌)), ∃ j, (fun _ => j) = c :=
    fun c => ⟨c 0, funext fun k => congrArg c (Subsingleton.elim 0 k)⟩
  refine ⟨⟨Pi.lift fun c => Fin.lastCases (motive := fun _ => _ ⟶ X) (snd _ _)
      (fun j => fst _ _ ≫ Pi.π (fun _ : DeltaN.Cell (fun _ : Fin 1 => ⦋n⦌) => X) fun _ => j) (c 0),
    lift (Pi.lift fun c => Pi.π _ fun _ => Fin.castSucc (c 0)) (Pi.π _ fun _ => Fin.last n),
      ?_, ?_⟩, fun {K} φ a b h h' => ?_⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ (Pi.hom_ext _ _ fun c => ?_) (by simp)
    obtain ⟨j, rfl⟩ := hc c
    simp
  · refine Pi.hom_ext _ _ fun c => ?_
    obtain ⟨j, rfl⟩ := hc c
    induction j using Fin.lastCases <;> simp
  · have e : lift (Pi.lift a) b ≫ Pi.lift (fun c => Fin.lastCases (motive := fun _ => _ ⟶ X)
        (snd _ _) (fun j => fst _ _ ≫ Pi.π (fun _ : DeltaN.Cell (fun _ : Fin 1 => ⦋n⦌) => X)
          fun _ => j) (c 0)) = Pi.lift fun c : DeltaN.Cell (fun _ : Fin 1 => ⦋n + 1⦌) =>
          Fin.lastCases (motive := fun _ => K ⟶ X) b (fun j => a fun _ => j) (c 0) := by
      refine Pi.hom_ext _ _ fun c => ?_
      obtain ⟨j, rfl⟩ := hc c
      induction j using Fin.lastCases <;> simp
    refine e ▸ AreNaturallyEquivalent.pi_lift fun c => ?_
    obtain ⟨j, rfl⟩ := hc c
    induction j using Fin.lastCases with
    | last => simpa using h'
    | cast j => simpa using h j

/-- **A monoidal infinity-category is left tensored over itself.** -/
theorem isLeftTensored_selfTensored (hq : IsDeltaMonoidal 1 q) :
    IsLeftTensored q (selfTensored.toOperad q) := by
  have hc := hq.isCoCartesianFibration
  have hT := selfTensored.isCoCartesianFibration_toBase hc
  refine ⟨hq, selfTensored.isIsofibration_toOperad hc, hT,
    fun e => selfTensored.isCoCartesianEdge_toOperad_of_toBase hc, fun n => ?_⟩
  have := hc.1
  have : Quasicategory (fibre q (NDelta.corolla 1) : SSet.{u}) := quasicategory_fibre q _
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hT
    (NDelta.lastVertexEdge n)
  obtain ⟨G, hG⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc (forgetMarkedEdge n)
  obtain ⟨Fm, hFm, hEm⟩ := hq.segal fun _ => ⦋n⦌
  obtain ⟨Fn, hFn, hEn⟩ := hq.segal fun _ => ⦋n + 1⦌
  obtain ⟨e, he⟩ := exists_iso_pi_cell (fibre q (NDelta.corolla 1) : SSet.{u}) n
  let S₀ : (fibre (selfTensored.toBase q) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶
    fibre q (NDelta.corolla 1) := fibreSource q 0
  let P : (fibre (selfTensored.toBase q) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶
      fibre q (NDelta.pt fun _ => ⦋n⦌) := fibreMap (selfTensored.toOperad q) rfl _
  have hw : IsEquivalence (Pi.lift Fm ⊗ₘ S₀) :=
    LanglandsTheory.isEquivalence_tensorHom hEm (isEquivalence_fibreSource hc 0)
  obtain ⟨-, _, -⟩ := id hw
  refine ⟨F, hF, (hw.comp (isEquivalence_of_isIso e.hom)).of_comp_right
    (((isEquivalence_fibreSource hc n).comp hEn).of_areNaturallyEquivalent ?_)⟩
  change AreNaturallyEquivalent (fibreSource q n ≫ Pi.lift Fn)
    (lift P F ≫ (Pi.lift Fm ⊗ₘ S₀) ≫ e.hom)
  have hP : P ≫ (fibre q _).ι = (fibre _ _).ι ≫ selfTensored.toOperad q := Subcomplex.lift_ι _ _
  have hS₀ : S₀ ≫ (fibre q _).ι = (fibre _ _).ι ≫ selfTensored.source q := fibreSource_ι q 0
  clear_value P S₀
  have key : lift P F ≫ (Pi.lift Fm ⊗ₘ S₀) ≫ e.hom =
      lift (Pi.lift fun c => P ≫ Fm c) (F ≫ S₀) ≫ e.hom := by
    rw [← Category.assoc, lift_map]
    exact congrArg (fun φ => lift φ (F ≫ S₀) ≫ e.hom) (Pi.hom_ext _ _ fun c => by simp)
  have key' : fibreSource q n ≫ Pi.lift Fn = Pi.lift fun c => fibreSource q n ≫ Fn c :=
    Pi.hom_ext _ _ fun c => by simp
  refine (congrArg₂ AreNaturallyEquivalent key' key).mpr (he _ _ _ (fun j => ?_) ?_)
  · -- the first `n` objects
    have h₁ := areNaturallyEquivalent_of_marked hc hG (fibre (selfTensored.toBase q) _).ι
      (fibreSource_ι q n) hP
    have h₂ : AreNaturallyEquivalent (G ≫ Fm fun _ => j) (Fn fun _ => j.castSucc) :=
      IsAssociatedFunctor.areNaturallyEquivalent_comp hc ?_ hG (hFm fun _ => j) (hFn _)
    · have h₃ := (AreNaturallyEquivalent.symm h₂).comp_left (fibreSource q n)
      have h₄ := h₁.comp_right (Fm fun _ => j)
      rw [Category.assoc] at h₄
      exact h₃.trans h₄
    refine congrArg Quiver.Hom.op (funext fun k => ?_)
    ext i : 3
    change (Fin.last (n + 1)).succAbove ((SimplexCategory.mkOfSucc j).toOrderHom i) =
      (SimplexCategory.mkOfSucc j.castSucc).toOrderHom i
    rw [Fin.succAbove_last]
    fin_cases i <;> rfl
  · -- the marked object
    obtain ⟨h, ⟨hh, hhc⟩, h₀, h₁⟩ := hF
    have hedge : NDelta.addMarked.{u}.app (op ⦋1⦌) (NDelta.lastVertexEdge n).edge =
        (NDelta.cellEdge (fun _ : Fin 1 => ⦋n + 1⦌) fun _ => Fin.last n).edge := by
      refine ComposableArrows.ext₁ rfl rfl ?_
      refine Eq.trans ?_
        ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
      refine congrArg Quiver.Hom.op (funext fun k => ?_)
      ext i : 3
      fin_cases i <;> rfl
    refine (hFn _).areNaturallyEquivalent_comp_of_transformation hc
      (h := h ≫ selfTensored.source q) ⟨?_, fun x => ?_⟩ ?_ ?_
    · rw [Category.assoc, selfTensored.source_comp, reassoc_of% hh, SSet.yonedaEquiv_symm_comp,
        hedge]
    · rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact selfTensored.isCoCartesianEdge_source hc (hhc x)
    · rw [reassoc_of% h₀, fibreSource_ι]
    · rw [reassoc_of% h₁, Category.assoc, hS₀]

/-- **The target of a monoidal functor is left tensored over its source.** -/
theorem isLeftTensored_leftModuleOfFunctor (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
    {f : A ⟶ B} (hf : IsMonoidalFunctor p q f) :
    IsLeftTensored p (leftModuleOfFunctor.toAlgebra q f) :=
  isLeftTensored_of_isPullback hp (isLeftTensored_selfTensored hq) hf
    (IsPullback.of_hasPullback f (selfTensored.toOperad q)).flip

end FurtherTheory.LeftTensored
