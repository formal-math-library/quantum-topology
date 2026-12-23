/-
The bar resolution of left modules over an algebra.
-/
import Canon.InfinityCat.LeftModules
import Canon.Lemmas.InfinityCat.BarResolution.Proofs.Colimit
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.FreeLinear.LeftTensoredEdges
import Canon.Lemmas.InfinityCat.FreeLinear.FillSquare

/-!
# The bar resolution of left modules

Let `r : M ⟶ A` be left tensored over `p : A ⟶ N(Δᵒᵖ)` and `a` an algebra in `A`.  The inclusions
of intervals into wedges are inert, so their images under `a` have coCartesian lifts, and the
values of the modules over `a` at the wedges pushed along them form a family, natural in the
module, of augmented simplicial modules over `a`, each of which has the module as colimit
(Lurie, *Higher algebra*, Proposition 4.7.3.14 and Example 4.7.3.5).

## Main results

* `InfinityCat.IsLeftTensored.exists_barResolution`: the bar resolution, with each cone a colimit
  cocone in `LMod_a(M)`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- The inclusion of the modules over an algebra into the maps from `N(Δᵒᵖ)`. -/
abbrev leftModulesOverι (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) (a : (algebraObjects p) _⦋0⦌) :
    leftModulesOver p r a ⟶ (ihom (NDelta.{u} 1)).obj M :=
  (fibre (leftModulesToAlgebras p r) a).ι ≫ (leftModules p r).ι

/-- The modules over an algebra lie over it. -/
theorem uncurry_leftModulesOverι_comp (a : (algebraObjects p) _⦋0⦌) :
    MonoidalClosed.uncurry (leftModulesOverι p r a) ≫ r =
      fst _ _ ≫ (homVertexEquiv (NDelta.{u} 1) A).symm a.1 := by
  rw [← MonoidalClosed.uncurry_natural_right]
  refine MonoidalClosed.curry_injective ?_
  rw [MonoidalClosed.curry_uncurry, curry_fst_comp_const, Equiv.apply_symm_apply]
  refine Eq.trans ?_ ((congrArg (· ≫ (DeltaAlg (𝟙 (NDelta.{u} 1)) p).ι)
    (fibre_ι_comp (leftModulesToAlgebras p r) a)).trans (SSet.const_comp _ _))
  simp only [leftModulesToAlgebras, Category.assoc, Subcomplex.lift_ι]
  rfl

/-- An algebra sends inert edges to coCartesian edges. -/
theorem isCoCartesianEdge_algebra_of_isInertEdge (a : (algebraObjects p) _⦋0⦌)
    {e : (NDelta.{u} 1) _⦋1⦌} (he : NDelta.IsInertEdge e) :
    IsCoCartesianEdge p (((homVertexEquiv (NDelta.{u} 1) A).symm a.1).app _ e) :=
  ((vertex_mem_fullSubcomplex_iff _).1 a.2.2).2 e (isCoCartesianEdge_id e) he

open BarWedge in
/-- The algebra sends each inclusion of an interval into a wedge to a coCartesian edge, whatever
the parameter. -/
theorem isCoCartesianEdge_inclusion (a : (algebraObjects p) _⦋0⦌) {L : SSet.{u}}
    (k : (Shape L) _⦋0⦌) :
    IsCoCartesianEdge p (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ inclusion L ≫
      fst _ _ ≫ (homVertexEquiv (NDelta.{u} 1) A).symm a.1)) := by
  simp only [← Category.assoc]
  rw [SSet.yonedaEquiv_comp]
  refine isCoCartesianEdge_algebra_of_isInertEdge a ?_
  obtain ⟨x, y, ℓ⟩ := k
  have e : (lift (𝟙 Δ[1]) (SSet.const ((x, y, ℓ) : (Shape L) _⦋0⦌)) ≫ inclusion L) ≫ fst _ _ =
      lift (SSet.const (nerveEquiv.symm (nerveEquiv x, nerveEquiv y))) (𝟙 Δ[1]) ≫
        nerveHomotopy toFst := by
    have h : (nervePair _ _).app (op ⦋0⦌) (x, y) =
        nerveEquiv.symm (nerveEquiv x, nerveEquiv y) := ComposableArrows.ext₀ rfl
    ext d t
    exact congrArg (fun z => (nerveHomotopy toFst.{u}).app d
      ((nerve _).map (SimplexCategory.const d.unop ⦋0⦌ 0).op z, t)) h
  rw [e]
  erw [component_nerveHomotopy]
  exact isInert_inlHom _ _

namespace IsLeftTensored

open BarWedge

/-- The modules over an algebra have bar lifts. -/
theorem hasBarLifts (h : IsLeftTensored p r) (a : (algebraObjects p) _⦋0⦌) :
    HasBarLifts r (MonoidalClosed.uncurry (leftModulesOverι p r a)) := fun k => by
  obtain ⟨f, hf₁, hfr, hf, -⟩ := h.exists_isCoCartesianEdge_lift
    ((shift _ ≫ MonoidalClosed.uncurry (leftModulesOverι p r a)).app _ k)
    (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ inclusion _ ≫
      MonoidalClosed.uncurry (leftModulesOverι p r a) ≫ r))
    (by
      rw [← ι_inclusion]
      refine (yonedaEquiv_symm_app_zero _).symm.trans ?_
      rw [Equiv.symm_apply_apply]
      refine congrArg (fun z => r.app (op ⦋0⦌)
        ((MonoidalClosed.uncurry (leftModulesOverι p r a)).app
        _ ((BarWedge.inclusion _).app (op ⦋0⦌) z))) (Prod.ext ?_ ?_)
      · exact (const_app_vertex _ k).symm
      · exact const_app_vertex (X := (Δ[1] : SSet.{u})) k _)
    (by rw [uncurry_leftModulesOverι_comp]; exact isCoCartesianEdge_inclusion a k)
  exact ⟨f, hf₁, hf, hfr⟩

/-- Each value of the end of a bar lift of the modules over an algebra is a module over it. -/
theorem range_barFamily_le [Quasicategory M] (h : IsLeftTensored p r)
    (a : (algebraObjects p) _⦋0⦌) {l : Δ[1] ⊗ Shape (leftModulesOver p r a) ⟶ M}
    (hl : IsBarLift r (MonoidalClosed.uncurry (leftModulesOverι p r a)) l) :
    Subcomplex.range (barFamily l) ≤ leftModules p r := by
  have := h.quasicategory_base
  have := h.innerFibration
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have hq := h.isCoCartesianFibration
  have hB : barFamily l ≫ (ihom (NDelta.{u} 1)).map r =
      SSet.const a.1 := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_right, hl.uncurry_barFamily_comp,
      uncurry_leftModulesOverι_comp, whiskerLeft_fst_assoc]
    refine MonoidalClosed.curry_injective ?_
    rw [MonoidalClosed.curry_uncurry, curry_fst_comp_const, Equiv.apply_symm_apply]
  have hbase : barFamily l ≫ (ihom (NDelta.{u} 1)).map (r ≫ p) =
      SSet.const (homVertexEquiv (NDelta.{u} 1) (NDelta.{u} 1) (𝟙 _)) := by
    rw [Functor.map_comp, reassoc_of% hB, SSet.const_comp]
    exact congrArg SSet.const ((vertex_mem_fibre_iff _ _ _).1 a.2.1)
  refine le_inf (range_le_fibre _ _ _ hbase) (range_le_fullSubcomplex _ fun b => ?_)
  have hF : ∀ e : (NDelta.{u} 1) _⦋1⦌,
      ((homVertexEquiv (NDelta.{u} 1) M).symm ((barFamily l).app _ b)).app _ e =
      SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm e) (SSet.const b) ≫
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l) := fun e => by
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, barFamily, MonoidalClosed.uncurry_curry]
    conv_lhs => rw [← SSet.yonedaEquiv.apply_symm_apply e, ← SSet.yonedaEquiv_comp]
    rw [← Category.assoc (SSet.yonedaEquiv.symm e), comp_lift, Category.comp_id, comp_const]
  refine ⟨?_, fun e he => ?_⟩
  · have hFr : (homVertexEquiv (NDelta.{u} 1) M).symm ((barFamily l).app _ b) ≫ r =
        (homVertexEquiv (NDelta.{u} 1) A).symm a.1 := by
      rw [← homVertexEquiv_symm_map]
      refine congrArg _ ?_
      exact (congrArg (fun φ : nerve AugBotDelta.{u}ᵒᵖ ⊗ leftModulesOver p r a ⟶ _ => φ.app _ b)
        hB).trans (const_app_vertex _ _)
    rw [hFr]
    exact (vertex_mem_fullSubcomplex_iff _).1 a.2.2
  -- the square of the wedge of `e` with the identity
  obtain ⟨Y, ℓ⟩ := b
  obtain ⟨Y, rfl⟩ := (nerveEquiv (C := AugBotDelta.{u}ᵒᵖ)).symm.surjective Y
  let c : (Δ[1] : SSet.{u}) ⟶ Shape (leftModulesOver p r a) :=
    lift (SSet.yonedaEquiv.symm e) (SSet.const ((nerveEquiv.symm Y, ℓ) :
      (nerve AugBotDelta.{u}ᵒᵖ ⊗ leftModulesOver p r a) _⦋0⦌))
  rw [hF]
  have hside : ∀ k, IsCoCartesianEdge (r ≫ p)
      (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ l)) := fun k => by
    refine (h.isCoCartesianEdge_iff _).2 ⟨hl.isCoCartesianEdge k, ?_⟩
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hl.comp_map, uncurry_leftModulesOverι_comp]
    exact isCoCartesianEdge_inclusion a k
  have h₀ : IsCoCartesianEdge (r ≫ p) (SSet.yonedaEquiv
      (c ≫ shift _ ≫ MonoidalClosed.uncurry (leftModulesOverι p r a))) := by
    have hℓ := ((vertex_mem_fullSubcomplex_iff _).1 ℓ.1.2.2).isCoCartesianEdge
      (SSet.yonedaEquiv (c ≫ shift _ ≫ fst _ _)) ⟨fun k => ?_, ?_⟩
    · rw [show ℓ.1.1 = (leftModulesOverι p r a).app _ ℓ from rfl,
        homVertexEquiv_symm_app_eq_lift_comp_uncurry] at hℓ
      exact hℓ
    · obtain rfl := Subsingleton.elim k 0
      exact (isInert_hom_id _ he.1 he.2 _).1 0
    · exact (isInert_hom_id _ he.1 he.2 _).2
  have hsq := isCoCartesianEdge_of_square hq.1 (Δ[1] ◁ c ≫ l)
    (by
      rw [lift_whiskerLeft_assoc, Category.id_comp]
      refine (congrArg (IsCoCartesianEdge (r ≫ p)) (congrArg SSet.yonedaEquiv ?_)).mpr h₀
      rw [← hl.at_zero, ← Category.assoc c, comp_lift, comp_const, Category.comp_id])
    (fun j => by
      rw [lift_whiskerLeft_assoc, SSet.const_comp]
      exact hside _)
  rw [lift_whiskerLeft_assoc, Category.id_comp] at hsq
  refine (congrArg (IsCoCartesianEdge (r ≫ p)) (congrArg SSet.yonedaEquiv ?_)).mpr hsq
  rw [← Category.assoc, comp_lift, comp_const, Category.comp_id]

/-- **The bar resolution of left modules.**  There is a map from augmented simplicial indices and
modules over `a` to modules over `a`, the identity at the augmentation, whose cone at each module
is a colimit cocone; before forgetting that it consists of modules it is the end of a bar lift. -/
theorem exists_barResolution (h : IsLeftTensored p r) (a : (algebraObjects p) _⦋0⦌) :
    ∃ (B : nerve AugBotDelta.{u}ᵒᵖ ⊗ leftModulesOver p r a ⟶ leftModulesOver p r a)
      (l : Δ[1] ⊗ Shape (leftModulesOver p r a) ⟶ M),
      IsBarLift r (MonoidalClosed.uncurry (leftModulesOverι p r a)) l ∧
      B ≫ leftModulesOverι p r a = barFamily l ∧
      lift (SSet.const (nerveEquiv.symm (op AugBotDelta.augmentation))) (𝟙 _) ≫ B = 𝟙 _ ∧
      ∀ ℓ : (leftModulesOver p r a) _⦋0⦌,
        IsColimitCocone (lift AugBotDelta.cocone (SSet.const ℓ) ≫ B) ℓ := by
  have hq := h.isCoCartesianFibration
  have hp := h.isDeltaMonoidal.isCoCartesianFibration
  have := h.quasicategory_base
  have := h.innerFibration
  have : Quasicategory M := quasicategory_of_innerFibration r
  obtain ⟨l, hl⟩ := exists_isBarLift (h.hasBarLifts a)
  let B' : nerve AugBotDelta.{u}ᵒᵖ ⊗ leftModulesOver p r a ⟶ (leftModules p r : SSet.{u}) :=
    Subcomplex.lift (barFamily l) (h.range_barFamily_le a hl)
  have hB' : B' ≫ leftModulesToAlgebras p r = SSet.const a := by
    rw [← cancel_mono (DeltaAlg (𝟙 (NDelta.{u} 1)) p).ι, leftModulesToAlgebras, Category.assoc,
      Subcomplex.lift_ι, SSet.const_comp, Subcomplex.lift_ι_assoc]
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_right, hl.uncurry_barFamily_comp,
      uncurry_leftModulesOverι_comp, whiskerLeft_fst_assoc]
    refine MonoidalClosed.curry_injective ?_
    rw [MonoidalClosed.curry_uncurry, curry_fst_comp_const, Equiv.apply_symm_apply]
    rfl
  let B : nerve AugBotDelta.{u}ᵒᵖ ⊗ leftModulesOver p r a ⟶ leftModulesOver p r a :=
    Subcomplex.lift B' (range_le_fibre _ _ _ hB')
  have hB : B ≫ leftModulesOverι p r a = barFamily l := by
    rw [Subcomplex.lift_ι_assoc, Subcomplex.lift_ι]
  refine ⟨B, l, hl, hB, ?_, fun ℓ => ?_⟩
  · rw [← cancel_mono (fibre (leftModulesToAlgebras p r) a).ι, ← cancel_mono (leftModules p r).ι]
    simp only [Category.assoc, Category.id_comp]
    rw [hB, barFamily, ← MonoidalClosed.curry_natural_left]
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_curry]
    exact hl.atAugmentation_end
  let u₀ : NDelta.{u} 1 ⟶ A :=
    imageAt r (MonoidalClosed.uncurry (leftModulesOverι p r a)) ℓ
  let S : ((ihom (NDelta.{u} 1)).obj M).Subcomplex := sections r u₀
  have hu₀ : u₀ = (homVertexEquiv (NDelta.{u} 1) A).symm a.1 := by
    simp only [u₀, imageAt, uncurry_leftModulesOverι_comp, lift_fst_assoc, Category.id_comp]
  have hι : leftModulesOverι p r a ≫ (ihom (NDelta.{u} 1)).map r =
      SSet.const (homVertexEquiv (NDelta.{u} 1) A u₀) := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_right, uncurry_leftModulesOverι_comp]
    refine MonoidalClosed.curry_injective ?_
    rw [MonoidalClosed.curry_uncurry, hu₀, curry_fst_comp_const]
  let j : leftModulesOver p r a ⟶ (S : SSet.{u}) :=
    Subcomplex.lift (leftModulesOverι p r a) (range_le_fibre _ _ _ hι)
  have hcol : IsColimitCocone (lift AugBotDelta.cocone (SSet.const ℓ) ≫ B ≫ j) (j.app _ ℓ) := by
    refine hl.isColimitCocone hp hq ℓ _ ?_ _ ?_
    · rw [Category.assoc, Category.assoc, Subcomplex.lift_ι, hB]
      rfl
    · refine ((homVertexEquiv (NDelta.{u} 1) M).eq_symm_apply).1 ?_ |>.symm
      ext d y
      rfl
  let P : Set ((S : SSet.{u}) _⦋0⦌) :=
    {x | IsLeftModule p r ((homVertexEquiv (NDelta.{u} 1) M).symm x.1)}
  have hj : ∀ v : (leftModulesOver p r a) _⦋0⦌, j.app _ v ∈ P := fun v =>
    (vertex_mem_fullSubcomplex_iff (P := {x | IsLeftModule p r
      ((homVertexEquiv (NDelta.{u} 1) M).symm x)}) _).1 v.1.2.2
  let k : (fullSubcomplex (S : SSet.{u}) P : SSet.{u}) ⟶ (leftModules p r : SSet.{u}) :=
    Subcomplex.lift ((fullSubcomplex _ P).ι ≫ S.ι) (le_inf
      (range_le_fibre _ _ _ (by
        rw [Functor.map_comp, Category.assoc, reassoc_of% (fibre_ι_comp ((ihom _).map r) _),
          SSet.const_comp, SSet.comp_const, hu₀, Equiv.apply_symm_apply]
        exact congrArg SSet.const ((vertex_mem_fibre_iff _ _ _).1 a.2.1)))
      (range_le_fullSubcomplex _ fun v => (vertex_mem_fullSubcomplex_iff _).1 v.2))
  have hk : k ≫ leftModulesToAlgebras p r = SSet.const a := by
    rw [← cancel_mono (DeltaAlg (𝟙 (NDelta.{u} 1)) p).ι, leftModulesToAlgebras, Category.assoc,
      Subcomplex.lift_ι, SSet.const_comp]
    refine (Subcomplex.lift_ι_assoc _ _ _).trans ?_
    rw [Category.assoc, fibre_ι_comp,
      SSet.comp_const, hu₀, Equiv.apply_symm_apply]
    rfl
  let e : (fullSubcomplex (S : SSet.{u}) P : SSet.{u}) ≅ leftModulesOver p r a :=
    { hom := Subcomplex.lift k (range_le_fibre _ _ _ hk)
      inv := Subcomplex.lift j (range_le_fullSubcomplex _ hj)
      hom_inv_id := by
        rw [← cancel_mono (fullSubcomplex (S : SSet.{u}) P).ι, ← cancel_mono S.ι]
        simp only [j, k, leftModulesOverι, Category.assoc, Category.id_comp, Subcomplex.lift_ι,
          Subcomplex.lift_ι_assoc]
        exact Subcomplex.lift_ι _ _
      inv_hom_id := by
        rw [← cancel_mono (fibre (leftModulesToAlgebras p r) a).ι,
          ← cancel_mono (leftModules p r).ι]
        simp only [j, k, leftModulesOverι, Category.assoc, Category.id_comp, Subcomplex.lift_ι]
        refine (congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_
        exact (Subcomplex.lift_ι_assoc _ _ _).trans (Subcomplex.lift_ι _ _) }
  have hc := (isColimitCocone_of_comp_fullSubcomplex_ι (P := P)
    ((lift AugBotDelta.cocone (SSet.const ℓ) ≫ B) ≫ e.inv) (e.inv.app _ ℓ)
    (by simpa only [e, Category.assoc, Subcomplex.lift_ι] using! hcol)).comp_iso e
  simpa using! hc

end IsLeftTensored

end InfinityCat
