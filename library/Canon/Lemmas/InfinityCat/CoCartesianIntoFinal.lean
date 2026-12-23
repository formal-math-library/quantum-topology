import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.CoCartesianFactor
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.RestrictedCoCartesian
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# Edges into vertices that are final over the base

If every vertex over an object `d` is final over the base of a coCartesian fibration over the
nerve of a category, then every edge into such a vertex is coCartesian: it differs from a
coCartesian edge by an edge in the fibre over `d`, which is invertible (compare Lurie,
*Higher algebra*, Proposition 2.1.2.5, for the object without cells).

## Main results

* `InfinityCat.IsCoCartesianFibration.isCoCartesianEdge_of_isFinalOver`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

variable {X : SSet.{u}} {D : Type u} [Category.{0} D] {p : X ⟶ nerve D}

/-- A vertex that is final over the base is strongly final in its fibre. -/
theorem IsFinalOver.isStronglyFinal_fibre {s : (nerve D) _⦋0⦌} (y : (fibre p s : SSet.{u}) _⦋0⦌)
    (hy : IsFinalOver p y.1) : IsStronglyFinal y := by
  intro n σ hσ
  obtain ⟨l, hl, hlp⟩ := hy n (σ ≫ (fibre p s).ι) (SSet.const s)
    (by rw [Category.assoc, fibre_ι_comp, comp_const, comp_const]) (congrArg Subtype.val hσ)
  refine ⟨Subcomplex.lift l (range_le_fibre _ _ _ hlp), ?_⟩
  rw [← cancel_mono (fibre p s).ι, Category.assoc, Subcomplex.lift_ι, hl]

/-- **Edges into vertices final over the base are coCartesian.** -/
theorem IsCoCartesianFibration.isCoCartesianEdge_of_isFinalOver (hp : IsCoCartesianFibration p)
    {e : X _⦋1⦌} (hfin : ∀ x : X _⦋0⦌, p.app _ x = p.app _ (X.δ 0 e) → IsFinalOver p x) :
    IsCoCartesianEdge p e := by
  have : InnerFibration p := hp.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  obtain ⟨e₀, he₀, he₀p, hco⟩ := hp.2 (X.δ 1 e) (p.app _ e) (δ_naturality_apply p 1 e).symm
  let f₀ : Edge (X.δ 1 e) (X.δ 0 e₀) := Edge.mk e₀ he₀ rfl
  let f : Edge (X.δ 1 e) (X.δ 0 e) := Edge.mk' e
  obtain ⟨hy, hφ⟩ := homEquiv_comp_eqToHom (f₀.map p) (f.map p) he₀p
  obtain ⟨r, hr, ⟨c⟩⟩ := IsCoCartesianEdge.exists_comp_eq (e := f₀) hco f _ hφ
  have hrσ : p.app _ r.edge = (nerve D).σ 0 (p.app _ (X.δ 0 e₀)) :=
    edge_eq_σ_of_homEquiv_eq_eqToHom (r.map p) hy hr
  let s := p.app _ (X.δ 0 e₀)
  have hmem : r.edge ∈ (fibre p s).obj (op ⦋1⦌) :=
    (Subcomplex.mem_ofSimplex_obj_iff s _).2 ⟨SimplexCategory.σ 0, hrσ.symm⟩
  let r' : (fibre p s : SSet.{u}) _⦋1⦌ := ⟨r.edge, hmem⟩
  have hstrong : ∀ y : (fibre p s : SSet.{u}) _⦋0⦌, IsStronglyFinal y := fun y ↦
    IsFinalOver.isStronglyFinal_fibre y (hfin y.1
      (((vertex_mem_fibre_iff p s y.1).1 y.2).trans hy))
  obtain ⟨I⟩ := (((hstrong _).isInvertibleEdge (hstrong _)
    (Edge.mk' r')).map (fibre p s).ι).nonempty_invStruct
  have hs : IsCoCartesianEdge p r.edge :=
    isCoCartesianEdge_of_invStruct p ⟨I.ofEq rfl⟩
  have := IsCoCartesianEdge.long_of_triangle hp.1 c.simplex
    ((congrArg (IsCoCartesianEdge p) c.d₂).mpr hco) ((congrArg (IsCoCartesianEdge p) c.d₀).mpr hs)
  exact (congrArg (IsCoCartesianEdge p) c.d₁).mp this

end InfinityCat
