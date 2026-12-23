import Canon.Lemmas.InfinityCat.IndPreservation.SphereFilling
import Canon.Lemmas.InfinityCat.IndPreservation.VertexModel

/-!
# Spheres of morphisms to the colimit of a filtered model

Let `q : R ⟶ C` lift homotopies from the end `1`, let `J` be a small filtered simplicial subset on
a set `P` of vertices of `R` whose cocone `σ` with vertex `u` extends to the full subcategory on
`P` and goes to a colimit cocone in `C`.  Then spheres of morphisms to `u` from the vertices in
`P` over compact objects fill: finite families of morphisms to a value of the diagram are
compared with the leg there by the extended cocone.

## Main results

* `InfinityCat.exists_filler_of_model`: the spheres fill.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- **Spheres to the colimit of a filtered model fill.** -/
theorem exists_filler_of_model {R C : SSet.{u}} [Quasicategory C] [Quasicategory R] {q : R ⟶ C}
    (hq : LiftsHomotopiesFromOne q) {κ : Cardinal.{w}} (hκ : Cardinal.aleph0 ≤ κ)
    {P : Set (R _⦋0⦌)} {J : R.Subcomplex} (hJP : J ≤ fullSubcomplex R P)
    [∀ d, Small.{w} ((J : SSet.{u}).obj d)] (hJfilt : SSet.IsCardinalFiltered.{w} κ (J : SSet.{u}))
    {u : R _⦋0⦌} {σ : (J : SSet.{u}) ⊗ Δ[1] ⟶ R} (hσ₀ : ι₀ ≫ σ = J.ι)
    (hσ₁ : ι₁ ≫ σ = SSet.const u) (hσ : IsColimitCocone (σ ≫ q) (q.app _ u))
    {c : (fullSubcomplex R P : SSet.{u}) ⊗ Δ[1] ⟶ R} (hc₀ : ι₀ ≫ c = (fullSubcomplex R P).ι)
    (hc₁ : ι₁ ≫ c = SSet.const u) (hcJ : Subcomplex.homOfLE hJP ▷ Δ[1] ≫ c = σ)
    {g : R _⦋0⦌} (hg : g ∈ P) (hgc : SSet.IsCardinalCompact.{w} κ (q.app _ g)) {m : ℕ}
    (f : (∂Δ[m] : SSet.{u}) ⟶ altSliceOver (SSet.yonedaEquiv.symm u))
    (hf : f ≫ altSliceOver.forget (SSet.yonedaEquiv.symm u) = SSet.const g) :
    ∃ F : Δ[m] ⟶ altSliceOver (SSet.yonedaEquiv.symm u),
      ∂Δ[m].ι ≫ F = f ∧ F ≫ altSliceOver.forget (SSet.yonedaEquiv.symm u) = SSet.const g := by
  let D : SSet.{u} := (fullSubcomplex R P : R.Subcomplex)
  let g' : D _⦋0⦌ := ⟨g, fun v => by
    refine Set.mem_of_eq_of_mem ?_ hg
    refine (congrArg (fun ψ : ⦋0⦌ ⟶ ⦋0⦌ => R.map ψ.op g)
      (Subsingleton.elim _ (𝟙 _))).trans ?_
    exact Functor.map_id_apply R (op ⦋0⦌) g⟩
  let ge : Edge g u := (MapEdge.component c hc₀ hc₁ g').ofEq rfl (const_app_zero _ _)
  refine exists_filler_over_compact hq hκ hJfilt hσ₁ hσ hgc ge (fun N _ a k ha₀ ha₁ => ?_) f hf
  have hak : (ι₀ ≫ σ).app _ k = k.1 := congrArg (fun φ => φ.app _ k) hσ₀
  have haD : Subcomplex.range a ≤ fullSubcomplex R P := by
    rintro d _ ⟨z, rfl⟩ v
    rw [← NatTrans.naturality_apply a v.op z]
    generalize (N ⊗ Δ[1] : SSet.{u}).map v.op z = y
    obtain ⟨y, t⟩ := y
    obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary
      (show t ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) by
        simp [boundary_obj_eq_univ])
    fin_cases i
    · refine Set.mem_of_eq_of_mem ((congrArg (fun φ : N ⟶ R => φ.app _ y) ha₀).trans
        (const_app_zero _ _)) hg
    · refine Set.mem_of_eq_of_mem ((congrArg (fun φ : N ⟶ R => φ.app _ y) ha₁).trans
        (const_app_zero _ _)) ?_
      rw [hak]
      have := hJP _ k.2 (𝟙 _)
      rwa [op_id, Functor.map_id_apply] at this
  let a' : N ⊗ Δ[1] ⟶ D := Subcomplex.lift a haD
  have ha'₀ : ι₀ ≫ a' = SSet.const g' := by
    rw [← cancel_mono (fullSubcomplex R P).ι, Category.assoc,
      Subcomplex.lift_ι, ha₀, const_comp]
    rfl
  have ha'₁ : ι₁ ≫ a' = SSet.const ((Subcomplex.homOfLE hJP).app _ k) := by
    rw [← cancel_mono (fullSubcomplex R P).ι, Category.assoc,
      Subcomplex.lift_ι, ha₁, const_comp, hak]
    rfl
  refine ⟨a' ▷ Δ[1] ≫ c, ?_, ?_, ?_, ?_⟩
  · rw [ι₀_comp_assoc, hc₀, Subcomplex.lift_ι]
  · rw [ι₁_comp_assoc, hc₁, comp_const]
  · rw [← comp_whiskerRight_assoc, ha'₀, constEdge]
    have e₁ : (SSet.const g' : N ⟶ D) ▷ Δ[1] =
        snd N Δ[1] ≫ CartesianMonoidalCategory.lift (SSet.const g') (𝟙 _) := by
      ext : 1 <;> simp
    rw [e₁, Category.assoc]
    exact congrArg (snd N Δ[1] ≫ ·) (SSet.yonedaEquiv.symm_apply_apply _).symm
  · rw [← comp_whiskerRight_assoc, ha'₁, ← hcJ]
    have e₁ : (SSet.const ((Subcomplex.homOfLE hJP).app _ k) : N ⟶ D) ▷ Δ[1] =
        snd N Δ[1] ≫ CartesianMonoidalCategory.lift (SSet.const k) (𝟙 _) ≫
          Subcomplex.homOfLE hJP ▷ Δ[1] := by
      ext n z <;> rfl
    rw [e₁]
    simp only [Category.assoc]

end InfinityCat
