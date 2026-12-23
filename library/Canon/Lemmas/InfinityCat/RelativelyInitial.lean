import Canon.InfinityCat.StronglyInitial
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.SSet.EdgeExtension.Basic

/-!
# Vertices that are initial over a map, and initial sections

A vertex `z` of `Z` is initial over `π : Z ⟶ S` when every boundary that starts at `z` fills over
every simplex of `S` that its image bounds (Lurie, *Higher topos theory*, Definition 4.3.1.1 for
the diagram without vertices).  A section of `π` over a map `u : K ⟶ S` whose values are all
initial over `π` is strongly initial among the sections: this is the reason why colimits in
simplicial sets of sections, and of maps, are computed vertex by vertex (Proposition 5.1.2.2).

## Main definitions and results

* `InfinityCat.IsInitialOver`: a vertex is initial over a map.
* `InfinityCat.IsInitialOver.exists_extension`: maps extend over simplices that start at vertices
  initial over the map.
* `InfinityCat.isStronglyInitial_sections`: a pointwise initial section is strongly initial.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {Z S K : SSet.{u}}

/-- A vertex `z` is *initial over* `π : Z ⟶ S` if every map `∂Δ[n] ⟶ Z`, `n ≥ 1`, that sends the
vertex `0` to `z` extends over `Δ[n]`, lifting any given extension of its image in `S`. -/
def IsInitialOver (π : Z ⟶ S) (z : Z _⦋0⦌) : Prop :=
  ∀ (n : ℕ) (σ : (∂Δ[n + 1] : SSet.{u}) ⟶ Z) (τ : Δ[n + 1] ⟶ S),
    σ ≫ π = ∂Δ[n + 1].ι ≫ τ → σ.app _ (boundaryVertex n 0) = z →
      ∃ l : Δ[n + 1] ⟶ Z, ∂Δ[n + 1].ι ≫ l = σ ∧ l ≫ π = τ

/-- A map given on a simplicial subset with all the vertices extends over a given map to the
base, when the first vertex of every nondegenerate simplex outside the subset goes to a vertex
that is initial over the base. -/
theorem IsInitialOver.exists_extension {π : Z ⟶ S} {B : SSet.{u}} (A : B.Subcomplex)
    (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) (f : (A : SSet.{u}) ⟶ Z) (v : B ⟶ S)
    (hfv : f ≫ π = A.ι ≫ v)
    (hf : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∈ B.nonDegenerate (n + 1) → b ∉ A.obj (op ⦋n + 1⦌) →
      IsInitialOver π (f.app _ ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b, hA _⟩)) :
    ∃ F : B ⟶ Z, A.ι ≫ F = f ∧ F ≫ π = v :=
  SSet.EdgeExtension.exists_lift_of_boundaries π hA f v hfv fun n b hb hbA a ha hvert =>
    hf n b hb hbA n a _ ha (hvert 0)

/-- The sections of `π : Z ⟶ S` over `u : K ⟶ S`: the fibre over `u` of composition with `π`
on the simplicial set of maps from `K`. -/
noncomputable abbrev sections (π : Z ⟶ S) (u : K ⟶ S) : ((ihom K).obj Z).Subcomplex :=
  fibre ((ihom K).map π) (homVertexEquiv K S u)

/-- The map that a family of sections gives, of two variables, lies over the base map. -/
theorem uncurry_sections_comp {π : Z ⟶ S} {u : K ⟶ S} {T : SSet.{u}}
    (g : T ⟶ (sections π u : SSet.{u})) :
    MonoidalClosed.uncurry (g ≫ (sections π u).ι) ≫ π = fst K T ≫ u := by
  rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, fibre_ι_comp, comp_const]
  refine MonoidalClosed.curry_injective ?_
  rw [MonoidalClosed.curry_uncurry]
  ext m t
  apply Functor.functorHom_ext
  intro Y f
  rfl

/-- A map of two variables over the base map gives a family of sections. -/
theorem exists_hom_sections {π : Z ⟶ S} {u : K ⟶ S} {T : SSet.{u}} (G : K ⊗ T ⟶ Z)
    (hG : G ≫ π = fst K T ≫ u) :
    ∃ g : T ⟶ (sections π u : SSet.{u}), MonoidalClosed.uncurry (g ≫ (sections π u).ι) = G := by
  have h : MonoidalClosed.curry G ≫ (ihom K).map π = const (homVertexEquiv K S u) := by
    rw [← MonoidalClosed.curry_natural_right, hG]
    ext m t
    apply Functor.functorHom_ext
    intro Y f
    rfl
  exact ⟨Subcomplex.lift _ (range_le_fibre _ _ _ h),
    by rw [Subcomplex.lift_ι, MonoidalClosed.uncurry_curry]⟩

/-- Families of sections are equal when their maps of two variables are. -/
theorem sections_hom_ext {π : Z ⟶ S} {u : K ⟶ S} {T : SSet.{u}}
    {g g' : T ⟶ (sections π u : SSet.{u})}
    (h : MonoidalClosed.uncurry (g ≫ (sections π u).ι) =
      MonoidalClosed.uncurry (g' ≫ (sections π u).ι)) : g = g' :=
  (cancel_mono (sections π u).ι).1 (MonoidalClosed.uncurry_injective h)

/-- A section all of whose values are initial over the base is strongly initial among the
sections. -/
theorem isStronglyInitial_sections {π : Z ⟶ S} {u : K ⟶ S}
    (x : (sections π u : SSet.{u}) _⦋0⦌)
    (hx : ∀ k : K _⦋0⦌, IsInitialOver π (((homVertexEquiv K Z).symm x.1).app _ k)) :
    IsStronglyInitial x := by
  intro n σ hσ
  let A : (K ⊗ Δ[n + 1] : SSet.{u}).Subcomplex :=
    (∂Δ[n + 1] : Subcomplex.{u} _).preimage (snd K Δ[n + 1])
  let e : (A : SSet.{u}) ⟶ K ⊗ (∂Δ[n + 1] : SSet.{u}) :=
    lift (A.ι ≫ fst _ _) (Subcomplex.lift (A.ι ≫ snd _ _) (by
      rintro d _ ⟨q, rfl⟩
      exact q.2))
  let G : K ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ Z := MonoidalClosed.uncurry (σ ≫ (sections π u).ι)
  have hA : ∀ b : (K ⊗ Δ[n + 1] : SSet.{u}) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b => by
    change b.2 ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌)
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  obtain ⟨F, hF, hFπ⟩ := IsInitialOver.exists_extension A hA (e ≫ G) (fst _ _ ≫ u)
    (by
      rw [Category.assoc, uncurry_sections_comp, ← Category.assoc, lift_fst, Category.assoc])
    fun m b hb hbA => by
      -- the first vertex of a simplex outside the boundary projects to the vertex `0`
      have h₀ : ((K ⊗ Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b).2 =
          (boundaryVertex.{u} n 0).1 := by
        have hs : Function.Surjective (stdSimplex.asOrderHom b.2) := by
          by_contra h
          exact hbA h
        obtain ⟨l, hl⟩ := hs 0
        refine stdSimplex.ext _ _ fun i => ?_
        refine le_antisymm ?_ (Fin.zero_le _)
        exact ((stdSimplex.asOrderHom b.2).monotone (Fin.zero_le l)).trans hl.le
      convert hx ((K ⊗ Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b).1
        using 1
      rw [show x.1 = (σ ≫ (sections π u).ι).app _ (boundaryVertex n 0) by rw [← hσ]; rfl,
        homVertexEquiv_symm_app_eq_lift_comp_uncurry]
      exact congrArg (G.app _) (Prod.ext rfl (Subtype.ext h₀))
  obtain ⟨τ, hτ⟩ := exists_hom_sections F hFπ
  refine ⟨τ, sections_hom_ext ?_⟩
  rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hτ]
  ext d ⟨k, z⟩
  exact congrArg (fun φ : (A : SSet.{u}) ⟶ Z => φ.app d ⟨(k, z.1), z.2⟩) hF

end InfinityCat
