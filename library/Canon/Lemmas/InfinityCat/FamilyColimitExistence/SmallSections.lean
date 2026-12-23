import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence
import Canon.Lemmas.InfinityCat.CoherentNerveDiscrete
import Canon.Lemmas.InfinityCat.SectionColimitFull
import Canon.Lemmas.InfinityCat.SectionsSmall.FunctorCategory
import Canon.Lemmas.InfinityCat.SectionsSmall.Invariance
import Canon.Lemmas.InfinityCat.SectionsSmall.TotalSpace

/-!
# Small fillers of sections over an essentially small base

For a coCartesian fibration `p` over the nerve of an essentially small category, whose fibres
have small fillers, the total space and every full simplicial set of sections of `p` have small
fillers: both are seen on a small category equivalent to the base.

## Main results

* `InfinityCat.small_nerve_obj_of_small`: the nerve of a small category is small.
* `InfinityCat.hasSmallFillers_fibre`: fibres of inner fibrations inherit small fillers.
* `InfinityCat.hasSmallFillers_fullSections_of_equivalence`: the statement for sections.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The nerve of a category with a small set of objects and small morphisms is small. -/
theorem small_nerve_obj_of_small (C : Type u) [Category.{0} C] [Small.{w} C]
    (n : SimplexCategoryᵒᵖ) : Small.{w} ((nerve C).obj n) := by
  obtain ⟨⟨m⟩⟩ := n
  let A := Σ f : Fin (m + 1) → C, ∀ i j : Fin (m + 1), PLift (i ≤ j) → (f i ⟶ f j)
  refine small_of_injective (β := A)
    (f := fun F : ComposableArrows C m => (⟨F.obj, fun i j h => F.map (homOfLE h.down)⟩ : A))
    fun F G h => ?_
  have ho : ∀ i, F.obj i = G.obj i := fun i => congrFun (congrArg Sigma.fst h) i
  refine CategoryTheory.Functor.hext ho fun i j f => ?_
  have hf : f = homOfLE f.le := Subsingleton.elim _ _
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 h
  have key : ∀ {a b : Fin (m + 1) → C} (_ : a = b)
      {s : ∀ i j : Fin (m + 1), PLift (i ≤ j) → (a i ⟶ a j)}
      {t : ∀ i j : Fin (m + 1), PLift (i ≤ j) → (b i ⟶ b j)},
      HEq s t → HEq (s i j ⟨f.le⟩) (t i j ⟨f.le⟩) := by
    rintro a _ rfl s t hst
    rw [eq_of_heq hst]
  rw [hf]
  exact key h₁ h₂

/-- A fibre of an inner fibration between quasicategories with small fillers has small
fillers. -/
theorem hasSmallFillers_fibre {E D : SSet.{u}} [Quasicategory E] [Quasicategory D] (p : E ⟶ D)
    [InnerFibration p] (hE : HasSmallFillers.{w} E) (hD : HasSmallFillers.{w} D) (s : D _⦋0⦌) :
    HasSmallFillers.{w} (fibre p s : SSet.{u}) := by
  intro n σ
  let P : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  have hP : ∀ v : (Δ[n + 1] : SSet.{u}) _⦋0⦌, v ∈ P.obj (op ⦋0⦌) := fun v => by
    simp [P, boundary_obj_eq_univ]
  have hB : ∀ d, Small.{w} ((Δ[n + 1] : SSet.{u}).obj d) := fun d => by
    obtain ⟨⟨m⟩⟩ := d
    exact Countable.toSmall _
  obtain ⟨R, hR, hRa, hRcov⟩ :=
    exists_small_lifts (p := p) hE hD hB P hP (σ ≫ (fibre p s).ι) (SSet.const s)
  let mk : R → (Δ[n + 1] ⟶ (fibre p s : SSet.{u})) := fun r =>
    Subcomplex.lift r.1 (range_le_fibre _ _ _ (hRa _ r.2).2)
  refine ⟨Set.range mk, small_range mk, ?_, fun f hf => ?_⟩
  · rintro _ ⟨r, rfl⟩
    rw [← cancel_mono (fibre p s).ι, Category.assoc, Subcomplex.lift_ι]
    exact (hRa _ r.2).1
  obtain ⟨r, hr, L, L₀, L₁, LA, Lp⟩ := hRcov (f ≫ (fibre p s).ι)
    (by rw [← Category.assoc, hf]) (by rw [Category.assoc, fibre_ι_comp, comp_const])
  refine ⟨mk ⟨r, hr⟩, ⟨_, rfl⟩, Subcomplex.lift L
    (range_le_fibre _ _ _ (Lp.trans (comp_const _ _))), ?_, ?_, ?_⟩
  · rw [← cancel_mono (fibre p s).ι, Category.assoc, Subcomplex.lift_ι, L₀]
  · rw [← cancel_mono (fibre p s).ι, Category.assoc, Subcomplex.lift_ι, L₁, Subcomplex.lift_ι]
  · rw [← cancel_mono (fibre p s).ι, Category.assoc, Subcomplex.lift_ι, LA]
    simp only [P, Category.assoc]

variable {B B' : Type u} [Category.{0} B] [Category.{0} B'] [Small.{w} B'] {R : SSet.{u}}
  {p : R ⟶ nerve B}

/-- The total space of a coCartesian fibration over the nerve of an essentially small category
has small fillers when the fibres have. -/
theorem hasSmallFillers_total_of_equivalence (hp : IsCoCartesianFibration p) (e : B' ≌ B)
    (hfib : ∀ s, HasSmallFillers.{w} (fibre p s : SSet.{u})) : HasSmallFillers.{w} R := by
  have := hp.1
  have : Quasicategory R := quasicategory_of_innerFibration p
  let g := nerveMap e.functor
  have sq := IsPullback.of_hasPullback p g
  have hp' : IsCoCartesianFibration (pullback.snd p g) := hp.of_isPullback sq
  have := hp'.1
  have : Quasicategory (pullback p g : SSet.{u}) :=
    quasicategory_of_innerFibration (pullback.snd p g)
  have hR' : HasSmallFillers.{w} (pullback p g : SSet.{u}) :=
    hp'.hasSmallFillers (fun d => small_nerve_obj_of_small B' d) fun s =>
      HasSmallFillers.of_iso (fibreIsoOfIsPullback sq s) (hfib _)
  obtain ⟨-, -, G, hG₁, hG₂⟩ := id (CoherentNerve.isEquivalence_nerveMap e)
  obtain ⟨-, j, -, hj⟩ :=
    hp.exists_isEquivalence_lift_of_isPullback sq (CoherentNerve.isEquivalence_nerveMap e) hG₂.symm
  exact hR'.of_isEquivalence hj

/-- Full simplicial sets of sections over the nerve of an essentially small category have small
fillers when the fibres have. -/
theorem hasSmallFillers_fullSections_of_equivalence (hp : IsCoCartesianFibration p) (e : B' ≌ B)
    (hfib : ∀ s, HasSmallFillers.{w} (fibre p s : SSet.{u}))
    (P : Set (((ihom (nerve B)).obj R) _⦋0⦌)) :
    HasSmallFillers.{w} (fullSections p (𝟙 (nerve B)) P : SSet.{u}) := by
  have := hp.1
  have : Quasicategory R := quasicategory_of_innerFibration p
  have hB' : ∀ d, Small.{w} ((nerve B').obj d) := fun d => small_nerve_obj_of_small B' d
  have hR := hasSmallFillers_total_of_equivalence hp e hfib
  have hBf : HasSmallFillers.{w} (nerve B) := by
    obtain ⟨-, -, G, h₁, h₂⟩ := CoherentNerve.isEquivalence_nerveMap e
    exact (hasSmallFillers_of_small hB').of_isEquivalence
      (F := G) ⟨inferInstance, inferInstance, nerveMap e.functor, h₂.symm, h₁.symm⟩
  have hfun : ∀ {X : SSet.{u}} [Quasicategory X], HasSmallFillers.{w} X →
      HasSmallFillers.{w} ((ihom (nerve B)).obj X) := fun {X} _ hX =>
    (hX.functors hB').of_isEquivalence
      (CatTransfer.isEquivalence_pre (CoherentNerve.isEquivalence_nerveMap e) X)
  refine (hasSmallFillers_fibre ((ihom (nerve B)).map p) (hfun hR) (hfun hBf)
    (homVertexEquiv (nerve B) (nerve B) (𝟙 _))).of_full_mono
      (Subcomplex.homOfLE inf_le_left) fun d x hx => ⟨⟨x.1, x.2, fun v => ?_⟩, rfl⟩
  obtain ⟨y, hy⟩ := hx v
  rw [show ((ihom (nerve B)).obj R).map v.op x.1 = y.1 from (congrArg Subtype.val hy).symm]
  exact (vertex_mem_fullSubcomplex_iff _).1 y.2.2

end InfinityCat
