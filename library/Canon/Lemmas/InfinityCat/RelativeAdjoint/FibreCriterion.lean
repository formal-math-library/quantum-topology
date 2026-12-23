import Canon.Lemmas.InfinityCat.CommaFinal
import Canon.Lemmas.InfinityCat.RelativeAdjoint.FibrewiseAdjunction
import Canon.Lemmas.InfinityCat.RelativeAdjoint.VerticalTransport

/-!
# Final vertical arrows from the fibres

A vertical arrow into a value of `g ≫ f₁` is final over its target when the same arrow into the
value of `f₁` is.  For a map of coCartesian fibrations that preserves coCartesian edges, a
vertical arrow is final over its target when it is final among the arrows out of values of the
map of fibres.

## Main results

* `InfinityCat.vertArrows.isFinalOver_of_comp`
* `InfinityCat.vertArrows.isFinalOver_of_fibre`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.vertArrows

variable {X₀ X₁ X₁' N S : SSet.{u}} {q : N ⟶ S} {f₀ : X₀ ⟶ N} {f₁ : X₁ ⟶ N} (g : X₁' ⟶ X₁)

/-- An arrow into a value of a composite, as an arrow into the value of its second map. -/
theorem exists_toComp :
    ∃ φ : vertArrows q f₀ (g ≫ f₁) ⟶ vertArrows q f₀ f₁, φ ≫ π₀ q f₀ f₁ = π₀ q f₀ (g ≫ f₁) ∧
      φ ≫ π₁ q f₀ f₁ = π₁ q f₀ (g ≫ f₁) ≫ g ∧
      arrow φ = arrow (𝟙 (vertArrows q f₀ (g ≫ f₁))) :=
  exists_lift (π₀ q f₀ (g ≫ f₁)) (π₁ q f₀ (g ≫ f₁) ≫ g) (arrow (𝟙 _))
    (by rw [endIncl_zero_arrow, Category.id_comp])
    (by rw [endIncl_one_arrow, Category.id_comp, Category.assoc])
    (by rw [arrow_comp_proj, Category.id_comp])

/-- An arrow into a value of a composite is final over its target when the same arrow into the
value of the second map is. -/
theorem isFinalOver_of_comp (z : (vertArrows q f₀ (g ≫ f₁)) _⦋0⦌)
    (z' : (vertArrows q f₀ f₁) _⦋0⦌) (h₀ : (π₀ q f₀ f₁).app _ z' = (π₀ q f₀ (g ≫ f₁)).app _ z)
    (h₁ : (π₁ q f₀ f₁).app _ z' = g.app _ ((π₁ q f₀ (g ≫ f₁)).app _ z))
    (ha : arrow (SSet.const (X := Δ[0]) z') = arrow (SSet.const (X := Δ[0]) z))
    (hz' : IsFinalOver (π₁ q f₀ f₁) z') : IsFinalOver (π₁ q f₀ (g ≫ f₁)) z := by
  obtain ⟨φ, hφ₀, hφ₁, hφa⟩ := exists_toComp (q := q) (f₀ := f₀) (f₁ := f₁) g
  have hφz : SSet.const (X := Δ[0]) (φ.app _ z) = SSet.const z' := by
    rw [← const_comp]
    refine hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hφ₀, const_comp, const_comp, h₀]
    · rw [Category.assoc, hφ₁, const_comp, const_comp, h₁, NatTrans.comp_app_apply]
    · rw [arrow_comp, hφa, ← arrow_comp, Category.comp_id, ha]
  have hz : φ.app _ z = z' := by
    simpa [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hφz
  intro n σ τ hστ hlast
  obtain ⟨l, hl, hlτ⟩ := hz' n (σ ≫ φ) (τ ≫ g)
    (by rw [Category.assoc, hφ₁, reassoc_of% hστ]) ((congrArg (φ.app _) hlast).trans hz)
  obtain ⟨m, hm₀, hm₁, hma⟩ := exists_lift (q := q) (f₀ := f₀) (f₁ := g ≫ f₁)
    (l ≫ π₀ q f₀ f₁) τ (arrow l) (by rw [endIncl_zero_arrow, Category.assoc])
    (by rw [endIncl_one_arrow, reassoc_of% hlτ])
    (by rw [arrow_comp_proj, Category.assoc])
  refine ⟨m, hom_ext ?_ ?_ ?_, hm₁⟩
  · rw [Category.assoc, hm₀, reassoc_of% hl, hφ₀]
  · rw [Category.assoc, hm₁, hστ]
  · rw [arrow_comp, hma, ← arrow_comp, hl, arrow_comp, hφa, ← arrow_comp, Category.comp_id]

variable {M : SSet.{u}} {F : M ⟶ N}

/-- A vertical arrow is final within its fibre when the arrow of the fibres is final. -/
theorem isFibrewiseFinalOver_of_fibre (z : (vertArrows q F (𝟙 N)) _⦋0⦌) {s : S _⦋0⦌}
    (hs : q.app _ ((π₁ q F (𝟙 N)).app _ z) = s)
    (m : (arrowsFrom (fibreMap F rfl s : (fibre (F ≫ q) s : SSet.{u}) ⟶ fibre q s)) _⦋0⦌)
    (hm₀ : ((arrowsFrom.base _).app _ m).1 = (π₀ q F (𝟙 N)).app _ z)
    (hma : arrowsFrom.homotopy (SSet.const (X := Δ[0]) m) ≫ (fibre q s).ι =
      lift (snd _ _) (fst _ _) ≫ arrow (SSet.const (X := Δ[0]) z))
    (hm : IsFinalOver (arrowsFrom.π (fibreMap F rfl s)) m) :
    IsFibrewiseFinalOver (π₁ q F (𝟙 N)) q z := by
  intro k σ τ hστ hσz hτq
  rw [hs] at hτq
  let B : (Δ[k + 1] : SSet.{u}).Subcomplex := ∂Δ[k + 1]
  let pm : (B : SSet.{u}) _⦋0⦌ := boundaryVertex k (Fin.last (k + 1))
  have hσq : σ ≫ π₀ q F (𝟙 N) ≫ F ≫ q = SSet.const s := by
    rw [← π₁_comp_proj, Category.id_comp, reassoc_of% hστ, hτq, comp_const]
  let swap : (B : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] ⊗ (B : SSet.{u}) := lift (snd _ _) (fst _ _)
  let g : (B : SSet.{u}) ⟶ fibre (F ≫ q) s := Subcomplex.lift (σ ≫ π₀ q F (𝟙 N))
    (range_le_fibre _ _ _ (by rw [Category.assoc, hσq]))
  let e : (B : SSet.{u}) ⊗ Δ[1] ⟶ fibre q s := Subcomplex.lift (swap ≫ arrow σ)
    (range_le_fibre _ _ _ (by rw [Category.assoc, arrow_comp_proj, hσq, comp_const, comp_const]))
  let τ' : (Δ[k + 1] : SSet.{u}) ⟶ fibre q s := Subcomplex.lift τ (range_le_fibre _ _ _ hτq)
  have hF : fibreMap F rfl s ≫ (fibre q s).ι = (fibre (F ≫ q) s).ι ≫ F := Subcomplex.lift_ι _ _
  have he : e ≫ (fibre q s).ι = swap ≫ arrow σ := Subcomplex.lift_ι _ _
  have hg : g ≫ (fibre (F ≫ q) s).ι = σ ≫ π₀ q F (𝟙 N) := Subcomplex.lift_ι _ _
  have hswap₀ : (ι₀ : (B : SSet.{u}) ⟶ _) ≫ swap = endIncl 0 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap]
  have hswap₁ : (ι₁ : (B : SSet.{u}) ⟶ _) ≫ swap = endIncl 1 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap]
  have e₀ : ι₀ ≫ e = g ≫ fibreMap F rfl s := (cancel_mono (fibre q s).ι).1 (by
    rw [Category.assoc, he, reassoc_of% hswap₀, endIncl_zero_arrow, Category.assoc, hF,
      reassoc_of% hg])
  have e₁ : ι₁ ≫ e = B.ι ≫ τ' := (cancel_mono (fibre q s).ι).1 (by
    rw [Category.assoc, he, reassoc_of% hswap₁, endIncl_one_arrow, Category.assoc,
      Subcomplex.lift_ι, Category.comp_id, hστ])
  let σ' := arrowsFrom.mk g e e₀
  have hlast : SSet.const (X := Δ[0]) (σ'.app _ pm) = SSet.const m := by
    rw [← const_comp]
    refine arrowsFrom.hom_ext ?_ ?_
    · rw [Category.assoc, arrowsFrom.mk_base, ← cancel_mono (fibre (F ≫ q) s).ι, Category.assoc,
        Category.assoc, hg, const_comp, const_comp]
      exact congrArg SSet.const ((congrArg ((π₀ q F (𝟙 N)).app _) hσz).trans hm₀.symm)
    · rw [arrowsFrom.homotopy_comp, arrowsFrom.homotopy_mk, ← cancel_mono (fibre q s).ι,
        Category.assoc, he, hma, ← hσz, ← const_comp pm σ, arrow_comp, ← Category.assoc,
        ← Category.assoc]
      refine congrArg (· ≫ arrow σ) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
        simp [swap]
  obtain ⟨l, hl, hlτ⟩ := hm k σ' τ' (by rw [← arrowsFrom.ι₁_homotopy, arrowsFrom.homotopy_mk, e₁])
    (by simpa [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hlast)
  let H : Δ[1] ⊗ (Δ[k + 1] : SSet.{u}) ⟶ N :=
    lift (snd _ _) (fst _ _) ≫ arrowsFrom.homotopy l ≫ (fibre q s).ι
  have hswap : ∀ ε : Fin 2, endIncl ε (Δ[k + 1] : SSet.{u}) ≫ lift (snd _ _) (fst _ _) =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm ε)) := fun ε => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  obtain ⟨l', hl₀, hl₁, hla⟩ := exists_lift (q := q) (f₀ := F) (f₁ := 𝟙 N)
    (l ≫ arrowsFrom.base _ ≫ (fibre (F ≫ q) s).ι) τ H
    (by
      rw [reassoc_of% hswap 0]
      change ι₀ ≫ arrowsFrom.homotopy l ≫ _ = _
      rw [← Category.assoc, arrowsFrom.ι₀_homotopy, Category.assoc, Category.assoc, hF,
        Category.assoc, Category.assoc])
    (by
      rw [reassoc_of% hswap 1]
      change ι₁ ≫ arrowsFrom.homotopy l ≫ _ = _
      rw [← Category.assoc, arrowsFrom.ι₁_homotopy, hlτ, Subcomplex.lift_ι, Category.comp_id])
    (by simp only [H, Category.assoc, fibre_ι_comp, comp_const])
  refine ⟨l', hom_ext ?_ ?_ ?_, hl₁⟩
  · rw [Category.assoc, hl₀, reassoc_of% hl]
    rw [← Category.assoc, arrowsFrom.mk_base, hg]
  · rw [Category.assoc, hl₁, hστ]
  · rw [arrow_comp, hla]
    have hsq : (Δ[1] : SSet.{u}) ◁ B.ι ≫ lift (snd _ _) (fst _ _) =
        lift (snd (Δ[1] : SSet.{u}) _) (fst _ _) ≫ B.ι ▷ Δ[1] := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
    rw [reassoc_of% hsq, ← Category.assoc (B.ι ▷ Δ[1]), ← arrowsFrom.homotopy_comp, hl,
      arrowsFrom.homotopy_mk, he]
    have : lift (snd (Δ[1] : SSet.{u}) (B : SSet.{u})) (fst _ _) ≫ swap = 𝟙 _ := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [swap]
    rw [reassoc_of% this]

/-- **Final arrows from the fibres.** For a map of coCartesian fibrations preserving coCartesian
edges a vertical arrow is final over its target when the arrow of the fibres is final. -/
theorem isFinalOver_of_fibre [Quasicategory S] (hq : IsCoCartesianFibration q)
    (hp : IsCoCartesianFibration (F ≫ q))
    (hF : ∀ e, IsCoCartesianEdge (F ≫ q) e → IsCoCartesianEdge q (F.app _ e))
    (z : (vertArrows q F (𝟙 N)) _⦋0⦌) {s : S _⦋0⦌}
    (hs : q.app _ ((π₁ q F (𝟙 N)).app _ z) = s)
    (m : (arrowsFrom (fibreMap F rfl s : (fibre (F ≫ q) s : SSet.{u}) ⟶ fibre q s)) _⦋0⦌)
    (hm₀ : ((arrowsFrom.base _).app _ m).1 = (π₀ q F (𝟙 N)).app _ z)
    (hma : arrowsFrom.homotopy (SSet.const (X := Δ[0]) m) ≫ (fibre q s).ι =
      lift (snd _ _) (fst _ _) ≫ arrow (SSet.const (X := Δ[0]) z))
    (hm : IsFinalOver (arrowsFrom.π (fibreMap F rfl s)) m) :
    IsFinalOver (π₁ q F (𝟙 N)) z := by
  have := hq.1
  have := hp.1
  have : Quasicategory N := quasicategory_of_innerFibration q
  have := innerFibration_π₁ (q := q) (f₀ := F) (f₁ := 𝟙 N)
  refine isFinalOver_of_isFibrewiseFinalOver
    (𝒵 := IsTransportEdge (IsCoCartesianEdge (F ≫ q)) (IsCoCartesianEdge q)) ?_
    hq.hasForwardTransport
    (fun w => ⟨by rw [σ_naturality_apply]; exact isCoCartesianEdge_σ_zero' hp.1 _,
      by rw [σ_naturality_apply]; exact isCoCartesianEdge_σ_zero' hq.1 _⟩)
    (fun _ h => h.2) (isFibrewiseFinalOver_of_fibre z hs m hm₀ hma hm)
  rw [show π₁ q F (𝟙 N) ≫ q = π₀ q F (𝟙 N) ≫ F ≫ q by
    simpa using π₁_comp_eq (q := q) (f₀ := F) (f₁ := 𝟙 N)]
  exact vertArrows.hasForwardTransport hp.hasForwardTransport
    (by rw [Category.id_comp]; exact hq.hasForwardTransport)
    hq.hasForwardTransport hF fun _ h => h

end InfinityCat.vertArrows
