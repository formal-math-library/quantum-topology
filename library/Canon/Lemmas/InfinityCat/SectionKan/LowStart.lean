import Canon.Lemmas.InfinityCat.CoCartesianIntoFinal
import Canon.Lemmas.InfinityCat.FinalOverFibre
import Canon.Lemmas.InfinityCat.KanExtension.PullbackFibreColimit
import Canon.Lemmas.InfinityCat.SectionKan.LowPart

/-!
# The low part over a contractible fibre

Let `p` be a coCartesian fibration whose fibre over the object under the zero objects has all
extensions along monomorphisms, as the fibre over the object without cells of a monoidal
infinity-category has.  Then its vertices there are final over the base, it has one, and every
section on the low part sends the edges that are identities or end in zero objects to coCartesian
edges (compare Lurie, *Higher algebra*, Proposition 2.1.2.5 and Section 3.1.3).

## Main results

* `InfinityCat.IsCoCartesianFibration.isFinalOver_of_extensions`
* `InfinityCat.exists_vertex_of_extensions`
* `InfinityCat.SectionKan.isCoCartesianEdge_app_low`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

section Extensions

variable {X S : SSet.{u}} {p : X ⟶ S} {s : S _⦋0⦌}
  (hs : ∀ {K L : SSet.{u}} (i : K ⟶ L) [Mono i] (f : K ⟶ (fibre p s : SSet.{u})),
    ∃ g, i ≫ g = f)

include hs

/-- Vertices in a fibre with all extensions are final over the base. -/
theorem IsCoCartesianFibration.isFinalOver_of_extensions [Quasicategory S]
    (hp : IsCoCartesianFibration p) (x : X _⦋0⦌) (hx : p.app _ x = s) : IsFinalOver p x :=
  hp.isFinalOver_of_isStronglyFinal_fibre
    (z := (⟨x, (vertex_mem_fibre_iff p s x).2 hx⟩ : (fibre p s : SSet.{u}) _⦋0⦌))
    fun _ σ _ ↦ hs _ σ

/-- A fibre with all extensions has a vertex. -/
theorem exists_vertex_of_extensions : ∃ x : X _⦋0⦌, p.app _ x = s := by
  obtain ⟨g, -⟩ := hs (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
    { app := fun _ ↦ ↾fun y ↦ y.2.elim
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun y ↦ y.2.elim }
  let y := g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  exact ⟨y.1, (vertex_mem_fibre_iff p s y.1).1 y.2⟩

end Extensions

/-- The fibres of a pullback to a nerve have the extensions of the fibres. -/
theorem exists_extension_fibre_pullback_snd {X S : SSet.{u}} {p : X ⟶ S} {Q : Type u}
    [Category.{0} Q] (w : nerve Q ⟶ S) (y : (nerve Q) _⦋0⦌)
    (hs : ∀ {K L : SSet.{u}} (i : K ⟶ L) [Mono i]
      (f : K ⟶ (fibre p (w.app _ y) : SSet.{u})), ∃ g, i ≫ g = f)
    {K L : SSet.{u}} (i : K ⟶ L) [Mono i]
    (f : K ⟶ (fibre (pullback.snd p w) y : SSet.{u})) : ∃ g, i ≫ g = f := by
  obtain ⟨g, hg⟩ := hs i (f ≫ NerveCone.fibreFromPullback w y)
  refine ⟨g ≫ NerveCone.fibreToPullback w y, ?_⟩
  rw [reassoc_of% hg, NerveCone.fibreFromPullback_toPullback, Category.comp_id]

namespace SectionKan

variable {B : Type u} [Category.{0} B] {W : MorphismProperty B} [W.IsMultiplicative] {o z : B}
  {X : SSet.{u}} {D : Type u} [Category.{0} D] {p : X ⟶ nerve D}
  {v : nerve (Low W o z) ⟶ nerve D}

/-- **Sections on the low part send identities and edges into zero objects to coCartesian
edges.** -/
theorem isCoCartesianEdge_app_low (hp : IsCoCartesianFibration p)
    (hfin : ∀ (a : Low W o z), IsLowZero W a →
      ∀ x : X _⦋0⦌, p.app _ x = v.app (op ⦋0⦌) (nerveEquiv.symm a) → IsFinalOver p x)
    {s : nerve (Low W o z) ⟶ X} (hs : s ≫ p = v) (e : ComposableArrows (Low W o z) 1)
    (he : IsLowZero W e.right ∨ ∃ a, e = ComposableArrows.mk₁ (𝟙 a)) :
    IsCoCartesianEdge p (s.app (op ⦋1⦌) e) := by
  have := hp.1
  rcases he with he | ⟨a, rfl⟩
  · refine hp.isCoCartesianEdge_of_isFinalOver fun x hx ↦ hfin _ he x (hx.trans ?_)
    rw [← hs]
    exact congrArg (p.app (op ⦋0⦌)) ((δ_naturality_apply s 0 e).symm.trans
      (congrArg (s.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)))
  · refine (congrArg (IsCoCartesianEdge p) ?_).mpr
      (isCoCartesianEdge_σ hp.1 (s.app (op ⦋0⦌) (nerveEquiv.symm a)))
    exact (congrArg (s.app (op ⦋1⦌)) (nerve.σ₀_mk₀_eq a).symm).trans
      (σ_naturality_apply s (0 : Fin 1) (nerveEquiv.symm a))

end SectionKan

end InfinityCat
