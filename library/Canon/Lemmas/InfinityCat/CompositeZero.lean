import Canon.Lemmas.InfinityCat.CoCartesianCancel
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.InitialDegenerateEdge
import Canon.Lemmas.InfinityCat.NerveZero

/-!
# Composite algebras with no tensor product

For an infinity-category `p : C ⟶ N((Δ⁰)ᵒᵖ)` with no tensor products a composite algebra is an
object at which the degenerate edge is coCartesian (`InfinityCat.isComposite_zero_const`).
Every object is the source of a coCartesian edge to such an object, with an edge back
(`InfinityCat.exists_isCoCartesianEdge_σ_zero`).
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 0}

/-- With no tensor products a vertex has exactly one factorisation. -/
instance DeltaN.ActCell.subsingleton_zero {I : Fin 0 → SimplexCategory}
    (ξ : DeltaN.corolla.{u} 0 ⟶ DeltaN.of I) : Subsingleton (DeltaN.ActCell ξ) :=
  ⟨fun ⟨⟨⟨X⟩, a, b⟩, _⟩ ⟨⟨⟨Y⟩, a', b'⟩, _⟩ => by
    obtain rfl : X = Y := funext fun k => k.elim0
    obtain rfl : a = a' := funext fun k => k.elim0
    obtain rfl : b = b' := funext fun k => k.elim0
    rfl⟩

/-- The nerve of the factorisations of a vertex is a point. -/
theorem nonempty_isTerminal_nerve_actCell_zero {I : Fin 0 → SimplexCategory}
    (ξ : DeltaN.corolla.{u} 0 ⟶ DeltaN.of I) :
    Nonempty (IsTerminal (nerve (DeltaN.ActCell ξ)ᵒᵖ)) := by
  let a₀ : DeltaN.ActCell ξ :=
    ⟨⟨DeltaN.corolla 0, (𝟙 _, ξ)⟩, fun k => k.elim0, fun k => k.elim0, Category.id_comp ξ⟩
  have hh : ∀ {a b : (DeltaN.ActCell ξ)ᵒᵖ} (f g : a ⟶ b), f = g := fun f g =>
    Quiver.Hom.unop_inj (Subtype.ext (funext fun k => k.elim0))
  have : ∀ Δ, Subsingleton ((nerve (DeltaN.ActCell ξ)ᵒᵖ).obj Δ) := fun Δ => ⟨fun x y =>
    CategoryTheory.Functor.ext (fun _ => unop_injective (Subsingleton.elim _ _)) fun _ _ _ =>
      hh _ _⟩
  exact ⟨IsTerminal.ofUniqueHom (fun Z => SSet.const (nerveEquiv.symm (op a₀))) fun Z f => by
    ext Δ z
    exact Subsingleton.elim _ _⟩

/-- With no tensor products the constant algebra at an object whose degenerate edge is
coCartesian is composite. -/
theorem isComposite_zero_const [IsDeltaMonoidal 0 p] (I : Fin 0 → SimplexCategory) (c : C _⦋0⦌)
    (hc : IsCoCartesianEdge p (C.σ 0 c)) :
    DeltaAlg.IsComposite p I (SSet.const c : NDelta.over.{u} I ⟶ C) := by
  refine ⟨inferInstance, fun k => k.elim0,
    ⟨NDelta.hom_zero_ext _ _ _, fun e _ _ => (const_app_edge c e).symm ▸ hc⟩, fun ξ => ?_⟩
  have hx : c ∈ (deltaUnderlying 0 p).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff p _ _).2 (Subsingleton.elim _ _)
  obtain ⟨hK⟩ := nonempty_isTerminal_nerve_actCell_zero ξ
  let cx : (deltaUnderlying 0 p : SSet.{u}) _⦋0⦌ := ⟨c, hx⟩
  refine ⟨SSet.const c, SSet.const cx, cx, (comp_const _ _).trans (comp_const _ _).symm,
    fun k => ⟨?_, fun i => i.elim0⟩, (comp_const _ _).trans (const_comp cx (deltaUnderlying 0 p).ι).symm, ?_⟩
  · rw [comp_const, comp_const]
    exact (const_app_edge c (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) : (Δ[1] : SSet.{u}) _⦋1⦌)).symm ▸ hc
  · have := isIso_ι_of_eq_top (fibre_zero_eq_top p (NDelta.corolla 0))
    refine (isColimitCocone_comp_iso_iff (deltaUnderlying 0 p).ι _ _).1 ?_
    refine (const_comp cx (deltaUnderlying 0 p).ι).symm ▸ ?_
    exact isColimitCocone_const_of_isCoCartesianEdge
      (IsDeltaMonoidal.isCoCartesianFibration (n := 0) (p := p)).1 NDelta.hom_zero_ext hK c hc

/-- With no tensor products every object has a coCartesian edge to an object at which the
degenerate edge is coCartesian, and that object has an edge back. -/
theorem exists_isCoCartesianEdge_σ_zero (hp : IsCoCartesianFibration p) (v : C _⦋0⦌) :
    ∃ (c : C _⦋0⦌) (e g : C _⦋1⦌), C.δ 1 e = v ∧ C.δ 0 e = c ∧ C.δ 1 g = c ∧ C.δ 0 g = v ∧
      IsCoCartesianEdge p (C.σ 0 c) := by
  obtain ⟨e, he₁, -, he⟩ := hp.2 v ((NDelta.{u} 0).σ 0 (p.app _ v)) (δ_comp_σ_succ_apply (i := 0) _)
  obtain ⟨σ, hσ₂, hσ₁, -⟩ := he.exists_two_simplex (C.σ 0 v)
    ((δ_comp_σ_succ_apply (i := 0) v).trans he₁.symm)
    (SSet.yonedaEquiv (SSet.const (p.app _ v))) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have h2 : C.δ 2 (C.σ 1 e) = e := by
    have := δ_comp_σ_succ_apply (i := 1) (S := C) e
    exact this
  have h1 : C.δ 1 (C.σ 1 e) = e := δ_comp_σ_self_apply (i := 1) (S := C) e
  have h0 : C.δ 0 (C.σ 1 e) = C.σ 0 (C.δ 0 e) :=
    δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl e
  refine ⟨C.δ 0 e, e, C.δ 0 σ, he₁, rfl, ?_, ?_, ?_⟩
  · rw [← hσ₂]
    exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) σ).symm
  · refine Eq.trans (δ_comp_δ_self_apply (i := (0 : Fin 2)) σ) ?_
    exact (congrArg (C.δ 0) hσ₁).trans (δ_comp_σ_self_apply (i := 0) v)
  · rw [← h0]
    exact IsCoCartesianEdge.of_triangle hp.1 _ (h2.symm ▸ he) (h1.symm ▸ he)

end InfinityCat
