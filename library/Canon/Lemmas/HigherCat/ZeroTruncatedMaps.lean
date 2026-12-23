import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.KanFibration
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Maps into a space without higher homotopy

Let `E` be a Kan complex in which the boundary of every simplex of dimension at least `2` can be
filled. Then the map from `E` to the discrete simplicial set on its path components has the
right lifting property against all monomorphisms, and two maps into `E` are homotopic as soon as
they send every vertex into the same path component.

## Main results

* `HigherCat.rlp_monomorphisms_toComponents`
* `HigherCat.nonempty_homotopy_of_π₀_mk_eq`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

variable {E : SSet.{u}} [SSet.KanComplex E]

/-- The map to the discrete simplicial set on the path components, of a Kan complex with
fillers in dimensions at least `2`, lifts against every monomorphism. -/
theorem rlp_monomorphisms_toComponents
    (hE : ∀ k : ℕ, 2 ≤ k → ∀ f : (∂Δ[k] : SSet.{u}) ⟶ E, ∃ g : Δ[k] ⟶ E, (∂Δ[k]).ι ≫ g = f) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (discreteHomEquiv.symm (id : SSet.π₀ E → SSet.π₀ E)) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨k⟩
  refine ⟨fun {a b} sq => ?_⟩
  suffices ∃ d : Δ[k] ⟶ E, (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι ≫ d = a ∧
      d ≫ discreteHomEquiv.symm (id : SSet.π₀ E → SSet.π₀ E) = b by
    obtain ⟨d, h₁, h₂⟩ := this
    exact ⟨⟨{ l := d, fac_left := h₁, fac_right := h₂ }⟩⟩
  have hp : ∀ x : E _⦋0⦌,
      (discreteHomEquiv.symm (id : SSet.π₀ E → SSet.π₀ E)).app (op ⦋0⦌) x = SSet.π₀.mk x :=
    fun x => congrFun (discreteHomEquiv.apply_symm_apply id) (SSet.π₀.mk x)
  obtain _ | _ | k := k
  · obtain ⟨x, hx⟩ := SSet.π₀.mk_surjective (X := E)
      (b.app _ (SSet.stdSimplex.obj₀Equiv.symm 0))
    refine ⟨SSet.const x, SSet.boundary.hom_ext₀, discrete_hom_ext fun s => ?_⟩
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective s
    obtain rfl : i = 0 := Fin.eq_zero i
    change (discreteHomEquiv.symm (id : SSet.π₀ E → SSet.π₀ E)).app (op ⦋0⦌)
      ((SSet.const x : Δ[0] ⟶ E).app (op ⦋0⦌) _) = _
    refine (congrArg _ ?_).trans ((hp x).trans hx)
    change E.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
    rw [SimplexCategory.const_eq_id]
    simp
  · have hmem : ∀ s : (Δ[1] : SSet.{u}) _⦋0⦌,
        s ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := fun s =>
      SSet.boundary_obj_eq_univ 0 1 (by omega) ▸ Set.mem_univ s
    let v : Fin 2 → E _⦋0⦌ := fun i =>
      a.app _ ⟨SSet.stdSimplex.obj₀Equiv.symm i, hmem _⟩
    have hv : ∀ i, b.app _ (SSet.stdSimplex.obj₀Equiv.symm i) = SSet.π₀.mk (v i) := fun i =>
      Eq.trans (congrArg (fun t : (∂Δ[1] : SSet.{u}) ⟶ discrete.obj (SSet.π₀ E) =>
        t.app (op ⦋0⦌) ⟨SSet.stdSimplex.obj₀Equiv.symm i, hmem _⟩) sq.w).symm (hp (v i))
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq E (x := v 0) (y := v 1) <| by
      rw [← hv, ← hv]
      exact discrete_app_edge b
        (SSet.Edge.mk (SSet.yonedaEquiv (𝟙 Δ[1]))
          ((SSet.stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (by
            rw [SSet.stdSimplex.δ_one_eq_const, Category.comp_id, SSet.yonedaEquiv_const]))
          ((SSet.stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (by
            rw [SSet.stdSimplex.δ_zero_eq_const, Category.comp_id, SSet.yonedaEquiv_const])))
    let d : Δ[1] ⟶ E := SSet.yonedaEquiv.symm e.edge
    have hd : ∀ i, d.app _ (SSet.stdSimplex.obj₀Equiv.symm i) = v i := by
      intro i
      fin_cases i
      · refine Eq.trans ?_ e.src_eq
        rw [← Equiv.apply_symm_apply SSet.yonedaEquiv e.edge,
          ← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const,
          SSet.const_comp, SSet.yonedaEquiv_const]
        rfl
      · refine Eq.trans ?_ e.tgt_eq
        rw [← Equiv.apply_symm_apply SSet.yonedaEquiv e.edge,
          ← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const,
          SSet.const_comp, SSet.yonedaEquiv_const]
        rfl
    refine ⟨d, ?_, discrete_hom_ext fun s => ?_⟩
    · refine SSet.boundary.hom_ext fun i => SSet.yonedaEquiv.injective ?_
      obtain ⟨⟨s, hs⟩, hs'⟩ : ∃ s, SSet.yonedaEquiv (SSet.boundary.ι i) = s := ⟨_, rfl⟩
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, hs']
      obtain ⟨j, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective s
      exact hd j
    · obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective s
      exact ((congrArg _ (hd i)).trans (hp (v i))).trans (hv i).symm
  · obtain ⟨d, hd⟩ := hE (k + 2) (by omega) a
    refine ⟨d, hd, discrete_hom_ext fun s => ?_⟩
    have hs : s ∈ (∂Δ[k + 2] : (Δ[k + 2] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) :=
      SSet.boundary_obj_eq_univ 0 (k + 2) (by omega) ▸ Set.mem_univ s
    have h₁ := congrArg (fun t => t.app (op ⦋0⦌) ⟨s, hs⟩) hd
    have h₂ := congrArg (fun t => t.app (op ⦋0⦌) ⟨s, hs⟩) sq.w
    exact (congrArg ((discreteHomEquiv.symm (id : SSet.π₀ E → SSet.π₀ E)).app (op ⦋0⦌)) h₁).trans
      h₂

/-- Two maps into a Kan complex with fillers in dimensions at least `2` are homotopic when they
send every vertex into the same path component. -/
theorem nonempty_homotopy_of_π₀_mk_eq
    (hE : ∀ k : ℕ, 2 ≤ k → ∀ f : (∂Δ[k] : SSet.{u}) ⟶ E, ∃ g : Δ[k] ⟶ E, (∂Δ[k]).ι ≫ g = f)
    {A : SSet.{u}} (f g : A ⟶ E)
    (h : ∀ x : A _⦋0⦌, SSet.π₀.mk (f.app _ x) = SSet.π₀.mk (g.app _ x)) :
    Nonempty (SSet.Homotopy f g) := by
  let p := discreteHomEquiv.symm (id : SSet.π₀ E → SSet.π₀ E)
  have hp : ∀ x : E _⦋0⦌, p.app (op ⦋0⦌) x = SSet.π₀.mk x :=
    fun x => congrFun (discreteHomEquiv.apply_symm_apply id) (SSet.π₀.mk x)
  have hfg : f ≫ p = g ≫ p :=
    discrete_hom_ext fun x => (hp _).trans ((h x).trans (hp _).symm)
  have hm : Mono ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ A) :=
    ⟨fun g g' e => by
      apply CartesianMonoidalCategory.hom_ext
      · have e' := congrArg (· ≫ fst _ _) e
        simp only [Category.assoc, whiskerRight_fst] at e'
        exact (cancel_mono _).1 (by simpa only [Category.assoc] using e')
      · have e' := congrArg (· ≫ snd _ _) e
        simpa only [Category.assoc, whiskerRight_snd] using e'⟩
  have sq : CommSq (boundaryOneTensorDesc f g)
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ A) p (snd _ _ ≫ f ≫ p) := by
    refine ⟨?_⟩
    rw [boundary_ι_whiskerRight_comp]
    ext n t
    change p.app n (if SSet.stdSimplex.asOrderHom t.1.1 0 = 0 then f.app n t.2
      else g.app n t.2) = if SSet.stdSimplex.asOrderHom t.1.1 0 = 0 then p.app n (f.app n t.2)
      else p.app n (f.app n t.2)
    split_ifs
    · rfl
    · exact (congrArg (fun φ => φ.app n t.2) hfg).symm
  have := rlp_monomorphisms_toComponents hE _ hm
  obtain ⟨e₀, e₁⟩ := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq sq.fac_left
  have i₀ : (SSet.ι₀ : A ⟶ A ⊗ Δ[1]) ≫ (β_ A Δ[1]).hom = pathSpace.incl A 0 := by
    ext : 1 <;> simp [pathSpace.incl, SSet.ι₀]
  have i₁ : (SSet.ι₁ : A ⟶ A ⊗ Δ[1]) ≫ (β_ A Δ[1]).hom = pathSpace.incl A 1 := by
    ext : 1 <;> simp [pathSpace.incl, SSet.ι₁]
  refine ⟨{
    h := (β_ A Δ[1]).hom ≫ sq.lift
    h₀ := ((reassoc_of% i₀) sq.lift).trans e₀
    h₁ := ((reassoc_of% i₁) sq.lift).trans e₁
    rel := ?_ }⟩
  ext _ ⟨⟨_, hx⟩, _⟩
  simp at hx

end HigherCat
