import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.SmallModel
import Canon.Lemmas.IntegralTransform.BaseChange.Colimits

/-!
# Small deformation retracts

A quasicategory with small fillers and a small set of objects has a deformation retract with
small sets of simplices: its small model on all objects.  The inclusion is cofinal, and the
retract has the colimits of the shapes for which the quasicategory has them.

## Main results

* `InfinityCat.HasSmallFillers.exists_smallRetract`: the retract.
* `InfinityCat.isCofinal_of_deformationRetract`: the inclusion is cofinal.
* `InfinityCat.hasColimitsOfShape_of_deformationRetract`: the retract inherits colimits.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {I J K : SSet.{u}}

/-- A quasicategory with small fillers and a small set of objects has a small deformation
retract, by a deformation with invertible edges that is stationary on the retract. -/
theorem HasSmallFillers.exists_smallRetract [Quasicategory I] (hI : HasSmallFillers.{w} I)
    [Small.{w} (I _⦋0⦌)] :
    ∃ (J : SSet.{u}) (_ : ∀ n, Small.{w} (J.obj n)) (j : J ⟶ I) (r : I ⟶ J)
      (H : I ⊗ Δ[1] ⟶ I), j ≫ r = 𝟙 J ∧ ι₀ ≫ H = 𝟙 I ∧ ι₁ ≫ H = r ≫ j ∧
        (j ▷ Δ[1]) ≫ H = fst J Δ[1] ≫ j ∧ IsInvertibleTransformation H := by
  obtain ⟨M, hM, hvert, hmodel⟩ := hI.exists_smallModel_of_vertices Set.univ
  have hv : ∀ b : I _⦋0⦌, b ∈ M.obj (op ⦋0⦌) := fun b => (hvert b).2 trivial
  obtain ⟨g, hg, H, H₀, H₁, HM⟩ := hmodel I M hv (𝟙 I) (by
    rintro d _ ⟨y, rfl⟩
    exact y.2)
  rw [Category.comp_id] at HM
  refine ⟨M, hM, M.ι, Subcomplex.lift g hg, H, ?_, H₀, by rw [H₁, Subcomplex.lift_ι], HM,
    fun b => ?_⟩
  · rw [← cancel_mono M.ι, Category.assoc, Subcomplex.lift_ι, ← H₁, ← ι₁_comp_assoc, HM,
      ι₁_fst_assoc, Category.id_comp]
  · obtain ⟨P⟩ := nonempty_invStruct_of_eq (homotopyTrace_of_rel (f := 𝟙 I) (A := M) (H := H)
      (by rw [Category.comp_id]; exact HM) (hv b))
    exact isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl
      ⟨P.inv, P.inv, ⟨P.homInvId⟩, ⟨P.invHomId⟩⟩

/-- A retract of a quasicategory is a quasicategory. -/
theorem quasicategory_of_retract [Quasicategory I] (j : J ⟶ I) (r : I ⟶ J) (hjr : j ≫ r = 𝟙 J) :
    Quasicategory J where
  hornFilling' n i σ h0 hn := by
    obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling h0 hn (σ ≫ j)
    exact ⟨τ ≫ r, by rw [← Category.assoc, ← hτ, Category.assoc, hjr, Category.comp_id]⟩

/-- The inclusion of a deformation retract is cofinal. -/
theorem isCofinal_of_deformationRetract (j : J ⟶ I) (r : I ⟶ J) (hjr : j ≫ r = 𝟙 J)
    (H : I ⊗ Δ[1] ⟶ I) (H₀ : ι₀ ≫ H = 𝟙 I) (H₁ : ι₁ ≫ H = r ≫ j)
    (Hj : (j ▷ Δ[1]) ≫ H = fst J Δ[1] ≫ j) : IsCofinal j :=
  isCofinal_of_factorization j j (𝟙 I) (Category.comp_id j) r hjr H H₀ H₁ Hj (𝟙 I)
    (Category.comp_id _) (fst I Δ[1]) (by rw [ι₀_fst, Category.comp_id]) (ι₁_fst _) rfl

/-- A cocone that becomes a colimit cocone after a map with a retraction is one. -/
theorem IsColimitCocone.of_comp_section (j : J ⟶ I) (r : I ⟶ J) (hjr : j ≫ r = 𝟙 J)
    {c : K ⊗ Δ[1] ⟶ J} {x : J _⦋0⦌} (hx : ι₁ ≫ c = SSet.const x)
    (hc : IsColimitCocone (c ≫ j) (j.app _ x)) : IsColimitCocone c x := by
  refine ⟨hx, fun n σ hσ => ?_⟩
  obtain ⟨hx', hi⟩ := hc
  obtain ⟨τ, hτ⟩ := hi n (σ ≫ altSlice.postcomp j (Category.assoc ι₀ c j)) (by
    change (altSlice.postcomp j (Category.assoc ι₀ c j)).app _
      (σ.app _ (boundaryVertex n 0)) = _
    rw [hσ]
    exact altSlice.postcomp_app_coconeVertex _ c x hx hx')
  refine ⟨τ ≫ altSlice.postcomp r (p' := ι₀ ≫ c)
    (by rw [Category.assoc, Category.assoc, hjr, Category.comp_id]), ?_⟩
  rw [← Category.assoc, hτ]
  ext m z
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact (Category.assoc (σ.app m z).1.1 j r).trans ((congrArg (_ ≫ ·) hjr).trans (Category.comp_id _))
  · exact (Category.assoc (σ.app m z).1.2 j r).trans ((congrArg (_ ≫ ·) hjr).trans (Category.comp_id _))

/-- A deformation retract has the colimits of every shape of which the ambient quasicategory has
them. -/
theorem hasColimitsOfShape_of_deformationRetract [Quasicategory I] (j : J ⟶ I) (r : I ⟶ J)
    (hjr : j ≫ r = 𝟙 J) (H : I ⊗ Δ[1] ⟶ I) (H₀ : ι₀ ≫ H = 𝟙 I) (H₁ : ι₁ ≫ H = r ≫ j)
    (hH : IsInvertibleTransformation H) (hI : HasColimitsOfShape K I) :
    HasColimitsOfShape K J := fun p => by
  obtain ⟨h, x, hp, hh⟩ := hI (p ≫ j)
  have hx : ι₁ ≫ h = SSet.const x := hh.choose
  have hx' : ι₁ ≫ h ≫ r = SSet.const (r.app _ x) := ι₁_comp_comp_eq_const r hx
  have h' := IsColimitCocone.of_invertibleTransformation hx H hH
    (by rw [H₀, Category.comp_id]; exact hh) hh
    (by rw [H₁, ← Category.assoc, hp, Category.assoc, reassoc_of% hjr])
  rw [H₁, ← Category.assoc] at h'
  exact ⟨h ≫ r, r.app _ x, by rw [← Category.assoc, hp, Category.assoc, hjr, Category.comp_id],
    IsColimitCocone.of_comp_section j r hjr hx' h'⟩

end InfinityCat
