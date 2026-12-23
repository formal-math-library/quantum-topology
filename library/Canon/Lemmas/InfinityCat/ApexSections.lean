import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.CoCartesianSectionsUniversal

/-!
# CoCartesian sections over a base with a left anodyne point

Evaluation at the point identifies the coCartesian sections over the point with the fibre.  So
when a vertex `k` of `L` is left anodyne, as the apex of a cone is, evaluation at `k` is an
equivalence from the coCartesian sections over `L` to the fibre over the image of `k`.

## Main results

* `InfinityCat.isIso_eval_point`
* `InfinityCat.exists_isEquivalence_eval_of_leftAnodyne`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {S Z : SSet.{u}} {q : Z ⟶ S}

/-- **Evaluation of the coCartesian sections over a point is an isomorphism.** -/
theorem isIso_eval_point [InnerFibration q] [Quasicategory S]
    {g : (Δ[0] : SSet.{u}) ⊗ Δ[0] ⟶ S} {pt : (Δ[0] : SSet.{u}) _⦋0⦌} {s : S _⦋0⦌}
    (hg : g = SSet.const s)
    (ev : (coCartesianSections q g : SSet.{u}) ⟶ (fibre q s : SSet.{u}))
    (hev : ev ≫ (fibre q s).ι = coCartesianSectionsEval q g pt) : IsIso ev := by
  have : Quasicategory Z := quasicategory_of_innerFibration q
  have hpt : ∀ L : SSet.{u}, snd (Δ[0] : SSet.{u}) L ≫ lift (SSet.const pt) (𝟙 L) = 𝟙 _ := fun L =>
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
  have huncurry : ∀ {L : SSet.{u}} (h : L ⟶ (coCartesianSections q g : SSet.{u})),
      snd _ L ≫ h ≫ ev ≫ (fibre q s).ι =
        MonoidalClosed.uncurry (h ≫ (coCartesianSections q g).ι ≫ fst _ _) := fun {L} h => by
    rw [hev, coCartesianSectionsEval, comp_lift_const_assoc,
      ← MonoidalClosed.uncurry_natural_left, reassoc_of% hpt L]
  have : Mono ev := ⟨fun {L} h h' e => by
    have h₁ := congrArg (fun r => snd (Δ[0] : SSet.{u}) L ≫ r ≫ (fibre q s).ι) e
    simp only [Category.assoc, huncurry] at h₁
    refine (cancel_mono (coCartesianSections q g).ι).1 ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    simpa only [Category.assoc] using MonoidalClosed.uncurry_injective h₁⟩
  refine (NatTrans.isIso_iff_isIso_app _).2 fun n => (isIso_iff_bijective _).2
    ⟨(mono_iff_injective (ev.app n)).1 inferInstance, fun σ => ?_⟩
  obtain ⟨⟨n⟩⟩ := n
  let z : Δ[n] ⟶ Z := SSet.yonedaEquiv.symm σ ≫ (fibre q s).ι
  obtain ⟨h, hh, -⟩ := exists_hom_coCartesianSections (q := q) (g := g) (snd _ Δ[n] ≫ z)
    (stdSimplex.isTerminalObj₀.from _)
    (by rw [Category.assoc, Category.assoc, fibre_ι_comp, hg, comp_const, comp_const, comp_const])
    (fun e y => by
      change IsCoCartesianEdge q (z.app _ (Δ[n].σ 0 y))
      rw [σ_naturality_apply]
      exact isCoCartesianEdge_of_isInvertibleEdge (inferInstance : InnerFibration q)
        (Edge.id (z.app _ y)) ⟨(Edge.InvStruct.invStructId (z.app _ y)).ofEq rfl⟩)
  refine ⟨SSet.yonedaEquiv h, ?_⟩
  have hσ : h ≫ ev = SSet.yonedaEquiv.symm σ := by
    refine (cancel_mono (fibre q s).ι).1 ?_
    have h₂ : lift (SSet.const pt) (𝟙 Δ[n]) ≫ snd (Δ[0] : SSet.{u}) Δ[n] = 𝟙 _ := lift_snd _ _
    rw [Category.assoc, ← Category.id_comp (h ≫ ev ≫ (fibre q s).ι), ← h₂, Category.assoc,
      huncurry, hh, reassoc_of% h₂]
  exact (SSet.yonedaEquiv_comp h ev).symm.trans
    ((congrArg SSet.yonedaEquiv hσ).trans (Equiv.apply_symm_apply _ _))

/-- **Evaluation at a left anodyne vertex is an equivalence.** -/
theorem exists_isEquivalence_eval_of_leftAnodyne [Quasicategory S]
    (hq : IsCoCartesianFibration q) {L : SSet.{u}} (c : L ⟶ S) (k : L _⦋0⦌)
    (hk : leftAnodyne (SSet.const k : (Δ[0] : SSet.{u}) ⟶ L)) :
    ∃ ev : (coCartesianSections q (fst L (Δ[0] : SSet.{u}) ≫ c) : SSet.{u}) ⟶
        (fibre q (c.app _ k) : SSet.{u}),
      IsEquivalence ev ∧
        ev ≫ (fibre q (c.app _ k)).ι = coCartesianSectionsEval q (fst L Δ[0] ≫ c) k := by
  have := hq.1
  have : Quasicategory Z := quasicategory_of_innerFibration q
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point.{u}
  let g := fst L (Δ[0] : SSet.{u}) ≫ c
  let a : (Δ[0] : SSet.{u}) ⟶ L := SSet.const k
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hg : a ▷ Δ[0] ≫ g = SSet.const (c.app _ k) := by
    rw [whiskerRight_fst_assoc, const_comp, comp_const]
  let ev₀ : (coCartesianSections q (a ▷ Δ[0] ≫ g) : SSet.{u}) ⟶
      (fibre q (c.app _ k) : SSet.{u}) :=
    Subcomplex.lift (coCartesianSectionsEval q _ pt) (range_le_fibre _ _ _ (by
      rw [coCartesianSectionsEval_comp, hg, comp_const]))
  have : IsIso ev₀ := isIso_eval_point hg ev₀ (Subcomplex.lift_ι _ _)
  have hR := isEquivalence_coCartesianSectionsRestrict_of_leftAnodyne hq g a hk
  have := hR.1
  have := quasicategory_coCartesianSections_of_innerFibration q (a ▷ (Δ[0] : SSet.{u}) ≫ g)
  have := quasicategory_fibre q (c.app _ k)
  refine ⟨coCartesianSectionsRestrict q g a ≫ ev₀, hR.comp (isEquivalence_of_isIso ev₀), ?_⟩
  rw [Category.assoc, Subcomplex.lift_ι, coCartesianSectionsRestrict_comp_eval, const_app_zero]

end InfinityCat
