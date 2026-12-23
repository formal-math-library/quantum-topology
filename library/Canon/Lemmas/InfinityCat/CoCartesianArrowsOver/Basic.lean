import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.FreeLinear.FibrewiseBackwardLift
import Canon.Lemmas.InfinityCat.SelfTensored

/-!
# Families of coCartesian arrows over a map to the arrows of the base

For a coCartesian fibration `p : X ⟶ S` and a map `g : W ⟶ S^Δ[1]` the coCartesian arrows of `X`
over the values of `g` form a coCartesian fibration over `W`.  Such a family is determined by its
starts: it extends along a monomorphism over a given map to `W` as soon as the family of starts
does, and an edge is coCartesian over `W` exactly when the edge of starts is `p`-coCartesian;
then so is the edge of ends (compare Lurie, *Higher topos theory*, Proposition 3.1.2.1).  A
symmetric monoidal infinity-category as a module over itself is of this form.

## Main definitions and results

* `InfinityCat.coCartesianArrowsOver p g`, with `proj`, `start` and `finish`.
* `InfinityCat.coCartesianArrowsOver.exists_extension`: extension from the starts.
* `InfinityCat.coCartesianArrowsOver.isCoCartesianFibration_proj`.
* `InfinityCat.coCartesianArrowsOver.isCoCartesianEdge_proj_iff`.
* `InfinityCat.coCartesianArrowsOver.isCoCartesianEdge_finish`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed

namespace InfinityCat

variable {X S W : SSet.{u}} (p : X ⟶ S) (g : W ⟶ (ihom (Δ[1] : SSet.{u})).obj S)

/-- The coCartesian arrows of `X` over the values of `g`. -/
noncomputable abbrev coCartesianArrowsOver : SSet.{u} :=
  pullback ((coCartesianArrows p).ι ≫ (ihom (Δ[1] : SSet.{u})).map p) g

namespace coCartesianArrowsOver

/-- The map to the parameters. -/
noncomputable abbrev proj : coCartesianArrowsOver p g ⟶ W :=
  pullback.snd _ _

/-- The underlying arrow. -/
noncomputable abbrev arrow : coCartesianArrowsOver p g ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
  pullback.fst _ _ ≫ (coCartesianArrows p).ι

/-- The start of the arrow. -/
noncomputable abbrev start : coCartesianArrowsOver p g ⟶ X :=
  arrow p g ≫ arrowEnd X 0

/-- The end of the arrow. -/
noncomputable abbrev finish : coCartesianArrowsOver p g ⟶ X :=
  arrow p g ≫ arrowEnd X 1

variable {p g}

/-- The arrows lie over the values of `g`. -/
theorem arrow_map : arrow p g ≫ (ihom (Δ[1] : SSet.{u})).map p = proj p g ≫ g := by
  rw [Category.assoc, pullback.condition]

/-- The starts lie over the starts. -/
theorem start_comp : start p g ≫ p = proj p g ≫ g ≫ arrowEnd S 0 := by
  rw [Category.assoc, ← map_arrowEnd, ← Category.assoc, arrow_map, Category.assoc]

/-- The ends lie over the ends. -/
theorem finish_comp : finish p g ≫ p = proj p g ≫ g ≫ arrowEnd S 1 := by
  rw [Category.assoc, ← map_arrowEnd, ← Category.assoc, arrow_map, Category.assoc]

/-- The vertices are coCartesian arrows. -/
theorem isCoCartesianEdge_arrow (x : (coCartesianArrowsOver p g : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge p (ihomEdge ((arrow p g).app _ x)) :=
  (vertex_mem_fullSubcomplex_iff _).1 ((pullback.fst _ _ : coCartesianArrowsOver p g ⟶ _).app _ x).2

/-- A homotopy with coCartesian components over the values of `g` is a family of arrows. -/
theorem exists_lift {K : SSet.{u}} (τ : K ⟶ W) (l : Δ[1] ⊗ K ⟶ X)
    (hl : l ≫ p = uncurry (τ ≫ g))
    (hedge : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ l))) :
    ∃ σ : K ⟶ coCartesianArrowsOver p g, σ ≫ proj p g = τ ∧ σ ≫ arrow p g = curry l := by
  let c : K ⟶ (coCartesianArrows p : SSet.{u}) :=
    Subcomplex.lift (curry l) (range_le_fullSubcomplex _ fun k => by
      change IsCoCartesianEdge p (ihomEdge _)
      rw [ihomEdge_app, uncurry_curry]
      exact hedge k)
  have hc : c ≫ (coCartesianArrows p).ι = curry l := Subcomplex.lift_ι _ _
  refine ⟨pullback.lift c τ ?_, pullback.lift_snd _ _ _, ?_⟩
  · rw [← Category.assoc, hc, ← curry_natural_right, hl, curry_uncurry]
  · rw [pullback.lift_fst_assoc, hc]

/-- A family of arrows extends along a monomorphism as soon as its family of starts does. -/
theorem exists_extension (hp : IsCoCartesianFibration p) {A K : SSet.{u}} (i : A ⟶ K) [Mono i]
    (σ : A ⟶ coCartesianArrowsOver p g) (τ : K ⟶ W) (a : K ⟶ X)
    (hσ : σ ≫ proj p g = i ≫ τ) (ha : a ≫ p = τ ≫ g ≫ arrowEnd S 0)
    (hia : i ≫ a = σ ≫ start p g) :
    ∃ σ' : K ⟶ coCartesianArrowsOver p g,
      i ≫ σ' = σ ∧ σ' ≫ proj p g = τ ∧ σ' ≫ start p g = a := by
  obtain ⟨l, hl₁, hl₂, hl₃, hl₄⟩ := hp.exists_transport_of_mono i a
    (uncurry (τ ≫ g)) (uncurry (σ ≫ arrow p g))
    (by rw [lift_const_uncurry, Category.assoc, ha])
    (by rw [← uncurry_natural_right, Category.assoc, arrow_map, ← Category.assoc, hσ,
      Category.assoc, uncurry_natural_left])
    (by rw [lift_const_uncurry, Category.assoc, hia])
    (fun k => by
      rw [← ihomEdge_app]
      exact isCoCartesianEdge_arrow (σ.app _ k))
  obtain ⟨σ', hσ'τ, hσ'l⟩ := exists_lift τ l hl₁ hl₄
  refine ⟨σ', pullback.hom_ext ?_ ?_, hσ'τ, ?_⟩
  · rw [← cancel_mono (coCartesianArrows p).ι]
    calc ((i ≫ σ') ≫ pullback.fst _ _) ≫ (coCartesianArrows p).ι
        = i ≫ σ' ≫ arrow p g := by simp only [Category.assoc]
      _ = σ ≫ arrow p g := by rw [hσ'l, ← curry_natural_left, hl₂, curry_uncurry]
      _ = (σ ≫ pullback.fst _ _) ≫ (coCartesianArrows p).ι := (Category.assoc _ _ _).symm
  · rw [Category.assoc]
    exact (congrArg (i ≫ ·) hσ'τ).trans hσ.symm
  · rw [← Category.assoc, hσ'l, curry_arrowEnd, hl₃]

/-- An edge with a `p`-coCartesian edge of starts is coCartesian over the parameters. -/
theorem isCoCartesianEdge_proj_of_start (hp : IsCoCartesianFibration p)
    {e : (coCartesianArrowsOver p g : SSet.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge p ((start p g).app _ e)) : IsCoCartesianEdge (proj p g) e :=
  fun n σ₀ τ hσ h01 => by
  obtain ⟨a, ha, ha'⟩ := he n (σ₀ ≫ start p g) (τ ≫ g ≫ arrowEnd S 0)
    (by rw [Category.assoc, start_comp, ← Category.assoc, hσ, Category.assoc])
    (congrArg ((start p g).app _) h01)
  obtain ⟨σ', h₁, h₂, -⟩ := exists_extension hp _ σ₀ τ a hσ ha' ha
  exact ⟨σ', h₁, h₂⟩

/-- An edge of the parameters has a lift from any family over its source whose edge of starts is
`p`-coCartesian. -/
theorem exists_isCoCartesianEdge_start (hp : IsCoCartesianFibration p)
    (x : (coCartesianArrowsOver p g : SSet.{u}) _⦋0⦌) (f : W _⦋1⦌)
    (hf : W.δ 1 f = (proj p g).app _ x) :
    ∃ e, (coCartesianArrowsOver p g : SSet.{u}).δ 1 e = x ∧ (proj p g).app _ e = f ∧
      IsCoCartesianEdge p ((start p g).app _ e) := by
  obtain ⟨a, ha₁, ha₂, ha₃⟩ := hp.2 ((start p g).app _ x) ((g ≫ arrowEnd S 0).app _ f)
    (by rw [← δ_naturality_apply, hf]
        exact (congrArg (fun φ => φ.app _ x) start_comp).symm)
  obtain ⟨σ', h₁, h₂, h₃⟩ := exists_extension hp (stdSimplex.δ (1 : Fin 2))
    (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm f) (SSet.yonedaEquiv.symm a)
    (by rw [yonedaEquiv_symm_comp, stdSimplex.δ_comp_yonedaEquiv_symm, hf])
    (by rw [yonedaEquiv_symm_comp, ha₂]
        exact (yonedaEquiv_symm_comp f (g ≫ arrowEnd S 0)).symm)
    (by rw [yonedaEquiv_symm_comp, stdSimplex.δ_comp_yonedaEquiv_symm, ha₁])
  refine ⟨SSet.yonedaEquiv σ', ?_, ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, h₂, Equiv.apply_symm_apply]
  · rw [← SSet.yonedaEquiv_comp, h₃, Equiv.apply_symm_apply]
    exact ha₃

/-- The arrows over `g` form a coCartesian fibration over the parameters. -/
theorem isCoCartesianFibration_proj (hp : IsCoCartesianFibration p) :
    IsCoCartesianFibration (proj p g) := by
  refine ⟨⟨?_⟩, fun x f hf => ?_⟩
  · rintro _ _ _ ⟨i, h0, hn⟩
    refine ⟨fun {t b} sq => ?_⟩
    have := hp.1
    have hlift : HasLiftingProperty (Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex).ι p :=
      mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions h0 hn)
    have sq' : CommSq (t ≫ start p g) (Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex).ι p
        (b ≫ g ≫ arrowEnd S 0) :=
      ⟨by rw [Category.assoc, start_comp, ← Category.assoc, sq.w, Category.assoc]⟩
    obtain ⟨σ', h₁, h₂, -⟩ := exists_extension hp _ t b sq'.lift sq.w sq'.fac_right sq'.fac_left
    exact ⟨⟨⟨σ', h₁, h₂⟩⟩⟩
  · obtain ⟨e, he₁, he₂, he₃⟩ := exists_isCoCartesianEdge_start hp x f hf
    exact ⟨e, he₁, he₂, isCoCartesianEdge_proj_of_start hp he₃⟩

/-- An edge is coCartesian over the parameters exactly when its edge of starts is
`p`-coCartesian. -/
theorem isCoCartesianEdge_proj_iff [Quasicategory S] [Quasicategory W]
    (hp : IsCoCartesianFibration p) (e : (coCartesianArrowsOver p g : SSet.{u}) _⦋1⦌) :
    IsCoCartesianEdge (proj p g) e ↔ IsCoCartesianEdge p ((start p g).app _ e) := by
  refine ⟨fun he => ?_, isCoCartesianEdge_proj_of_start hp⟩
  have hproj : IsCoCartesianFibration (proj p g) := isCoCartesianFibration_proj hp
  obtain ⟨e', he'₁, he'₂, he'₃⟩ := exists_isCoCartesianEdge_start hp
    ((coCartesianArrowsOver p g : SSet.{u}).δ 1 e) ((proj p g).app _ e)
    (δ_naturality_apply _ _ _).symm
  have he' := isCoCartesianEdge_proj_of_start hp he'₃
  let τ : W _⦋2⦌ := W.σ 1 ((proj p g).app _ e)
  obtain ⟨t, ht₂, ht₁, ht⟩ := he'.exists_two_simplex e he'₁.symm τ
    ((δ_comp_σ_succ_apply (1 : Fin 2) _).trans he'₂.symm) (δ_comp_σ_self_apply (1 : Fin 2) _)
  let γ := (coCartesianArrowsOver p g : SSet.{u}).δ 0 t
  have hγ : IsCoCartesianEdge (proj p g) γ :=
    IsCoCartesianEdge.second_of_triangle hproj.1 t (by rw [ht₂]; exact he') (by rw [ht₁]; exact he)
  have hγp : (proj p g).app _ γ = W.σ 0 (W.δ 0 ((proj p g).app _ e)) := by
    rw [δ_naturality_apply, ht]
    exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _
  have := hproj.1
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_of_degenerate hγ hγp
  have hγs : IsCoCartesianEdge p ((start p g).app _ γ) :=
    isCoCartesianEdge_of_isInvertibleEdge hp.1 ((Edge.mk' γ).map (start p g))
      ⟨(I.map (start p g)).ofEq rfl⟩
  have h := IsCoCartesianEdge.long_of_triangle hp.1 ((start p g).app _ t)
    (by rw [← δ_naturality_apply, ht₂]; exact he'₃)
    (by rw [← δ_naturality_apply]; exact hγs)
  rwa [← δ_naturality_apply, ht₁] at h

/-- If the edge of starts is `p`-coCartesian, so is the edge of ends. -/
theorem isCoCartesianEdge_finish [Quasicategory S] (hp : IsCoCartesianFibration p)
    {e : (coCartesianArrowsOver p g : SSet.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge p ((start p g).app _ e)) :
    IsCoCartesianEdge p ((finish p g).app _ e) := by
  let σ : Δ[1] ⟶ coCartesianArrowsOver p g := SSet.yonedaEquiv.symm e
  have hend : ∀ i : Fin 2, SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm i))
      (𝟙 Δ[1]) ≫ uncurry (σ ≫ arrow p g)) = (arrow p g ≫ arrowEnd X i).app _ e := fun i => by
    rw [lift_const_uncurry, Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have h := isCoCartesianEdge_of_square (r := p) hp.1 (uncurry (σ ≫ arrow p g))
    (by rw [hend 0]; exact he)
    (fun j => by
      rw [← ihomEdge_app]
      exact isCoCartesianEdge_arrow (σ.app _ _))
  rwa [hend 1] at h

end coCartesianArrowsOver

end InfinityCat
