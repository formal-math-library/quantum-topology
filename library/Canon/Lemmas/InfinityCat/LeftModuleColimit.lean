import Canon.InfinityCat.LeftModules
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.SectionColimitFull
import Canon.Lemmas.InfinityCat.TensoredRelativeColimit
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Colimits of left modules over a fixed algebra

Let `r : M ⟶ A` be left tensored over `p : A ⟶ N(Δᵒᵖ)`.  If every diagram of shape `L` over `A`
has a cone that becomes a colimit cocone of underlying objects, and transports keep this property
of cones, then the left modules over each algebra have colimits of shape `L`, computed on the
underlying objects (Lurie, *Higher algebra*, Corollary 4.2.3.5).

## Main results

* `InfinityCat.exists_iso_fullSubcomplex_leftModulesOver`: modules over an algebra
  are the full simplicial subset of sections over it on the modules.
* `InfinityCat.IsLeftTensored.isEquivalence_of_isAssociatedFunctor_zero`: nothing happens along
  the inclusion of the last vertex of `[0]`.
* `InfinityCat.IsLeftTensored.exists_isColimitCocone_leftModulesOver`: the colimit of one diagram.
* `InfinityCat.IsLeftTensored.leftModulesOver_colimits`: the colimits of modules.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {A M L : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- The inclusion of the modules over an algebra in the maps to the total space. -/
noncomputable abbrev leftModulesOverIncl (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A)
    (a : (algebraObjects p) _⦋0⦌) : leftModulesOver p r a ⟶ (ihom (NDelta.{u} 1)).obj M :=
  (fibre (leftModulesToAlgebras p r) a).ι ≫ (leftModules p r).ι

/-- The map underlying an algebra. -/
noncomputable abbrev associativeAlgebraSection (a : (algebraObjects p) _⦋0⦌) : NDelta.{u} 1 ⟶ A :=
  (homVertexEquiv (NDelta.{u} 1) A).symm a.1

/-- The left modules over an algebra, inside the sections over it. -/
noncomputable abbrev leftModuleVerticesOver (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A)
    (a : (algebraObjects p) _⦋0⦌) :
    Set ((sections r (associativeAlgebraSection a) : SSet.{u}) _⦋0⦌) :=
  {x | IsLeftModule p r ((homVertexEquiv (NDelta.{u} 1) M).symm x.1)}

/-- The modules over an algebra are the full simplicial subset of the sections over it on the
modules. -/
theorem exists_iso_fullSubcomplex_leftModulesOver
    (a : (algebraObjects p) _⦋0⦌) :
    ∃ e : (fullSubcomplex (sections r (associativeAlgebraSection a) : SSet.{u})
        (leftModuleVerticesOver p r a) : SSet.{u}) ≅ leftModulesOver p r a,
      e.hom ≫ leftModulesOverIncl p r a =
        (fullSubcomplex _ (leftModuleVerticesOver p r a)).ι ≫
          (sections r (associativeAlgebraSection a)).ι := by
  let S : SSet.{u} := sections r (associativeAlgebraSection a)
  let Q := leftModuleVerticesOver p r a
  let g : (fullSubcomplex S Q : SSet.{u}) ⟶ (ihom (NDelta.{u} 1)).obj M :=
    (fullSubcomplex S Q).ι ≫ (sections r (associativeAlgebraSection a)).ι
  have hg : g ≫ (ihom (NDelta.{u} 1)).map r = SSet.const a.1 := by
    rw [Category.assoc, fibre_ι_comp, comp_const, Equiv.apply_symm_apply]
  have hl : Subcomplex.range g ≤ leftModules p r := by
    refine le_inf (range_le_fibre _ _ _ ?_)
      (range_le_fullSubcomplex g fun b => (vertex_mem_fullSubcomplex_iff _).1 b.2)
    rw [Functor.map_comp, reassoc_of% hg, const_comp]
    exact congrArg SSet.const ((vertex_mem_fibre_iff _ _ _).1 a.2.1)
  have ha : Subcomplex.lift g hl ≫ leftModulesToAlgebras p r = SSet.const a := by
    rw [← cancel_mono (DeltaAlg (𝟙 (NDelta.{u} 1)) p).ι, Category.assoc, leftModulesToAlgebras,
      Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, hg, const_comp]
    rfl
  let j := leftModulesOverIncl p r a
  have hj : j ≫ (ihom (NDelta.{u} 1)).map r =
      SSet.const (homVertexEquiv _ A (associativeAlgebraSection a)) := by
    rw [Category.assoc, ← Subcomplex.lift_ι _ (range_leftModules_le p r), ← leftModulesToAlgebras,
      ← Category.assoc, fibre_ι_comp, const_comp, Equiv.apply_symm_apply]
    rfl
  let k : leftModulesOver p r a ⟶ S := Subcomplex.lift j (range_le_fibre _ _ _ hj)
  refine ⟨
    { hom := Subcomplex.lift (Subcomplex.lift g hl) (range_le_fibre _ _ _ ha)
      inv := Subcomplex.lift k (range_le_fullSubcomplex k fun b =>
        (vertex_mem_fullSubcomplex_iff _).1 b.1.2.2)
      hom_inv_id := ?_
      inv_hom_id := ?_ }, ?_⟩
  · ext m x; rfl
  · ext m x; rfl
  · rfl

/-- A functor associated to the inclusion of the last vertex of `[0]` is an equivalence. -/
theorem IsLeftTensored.isEquivalence_of_isAssociatedFunctor_zero (hr : IsLeftTensored p r)
    {F : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶ tensoredUnderlying p r}
    (hF : IsAssociatedFunctor (r ≫ p) (NDelta.lastVertexEdge 0) F) : IsEquivalence F := by
  let π : M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := r ≫ p
  have : InnerFibration π := hr.isCoCartesianFibration.1
  have : InnerFibration (r ≫ p) := hr.isCoCartesianFibration.1
  have : SSet.Quasicategory (NDelta.{u} 1) := inferInstanceAs (SSet.Quasicategory (nerve _))
  let s : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ : Fin 1 => ⦋0⦌
  let U : SSet.{u} := fibre (r ≫ p) s
  have : SSet.Quasicategory M := quasicategory_of_innerFibration π
  have hU : SSet.Quasicategory (tensoredUnderlying p r : SSet.{u}) := inferInstance
  have he : (NDelta.lastVertexEdge.{u} 0).edge = (NDelta.{u} 1).σ 0 s := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Quiver.Hom.unop_inj (funext fun i => SimplexCategory.Hom.ext _ _ ?_)
    ext j
    exact Nat.lt_one_iff.1 (Fin.isLt _) |>.trans (Nat.lt_one_iff.1 (Fin.isLt _)).symm
  have hσ : ∀ {X : SSet.{u}} (x : X _⦋0⦌),
      SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ X) = X.σ 0 x := fun {X} x => by
    refine Eq.trans ?_ (congrArg (fun ψ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => X.map ψ.op x)
      (SimplexCategory.eq_const_to_zero _).symm)
    rfl
  have hc : SSet.yonedaEquiv.symm ((NDelta.{u} 1).σ 0 s) = SSet.const s :=
    SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans (hσ s).symm)
  obtain ⟨θ, hθ, hθ₀, hθ₁⟩ := hF
  have hid : IsCoCartesianTransformation π (NDelta.lastVertexEdge.{u} 0).edge
      (fst U Δ[1] ≫ (fibre (r ≫ p) s).ι) := by
    refine ⟨?_, fun x => ?_⟩
    · refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (fst U Δ[1] ≫ ·) (fibre_ι_comp (r ≫ p) s)).trans ((comp_const _ _).trans ?_)
      exact ((congrArg (snd U Δ[1] ≫ ·) ((congrArg SSet.yonedaEquiv.symm he).trans hc)).trans
        (comp_const _ _)).symm
    · rw [lift_fst_assoc, const_comp, hσ]
      exact isCoCartesianEdge_σ_zero' (inferInstance : InnerFibration π) _
  have hn : AreNaturallyEquivalent F (𝟙 U) :=
    IsCoCartesianFibration.areNaturallyEquivalent_transport (p := π) hr.isCoCartesianFibration
      (NDelta.lastVertexEdge 0) hθ hid (hθ₀.trans (ι₀_fst_assoc (X := U) _).symm) hθ₁
      ((ι₁_fst_assoc (X := U) _).trans (Category.id_comp _).symm)
  exact ⟨hU, hU, 𝟙 _, (Category.comp_id F).symm ▸ AreNaturallyEquivalent.symm
    (X := (tensoredUnderlying p r : SSet.{u})) hn, (Category.id_comp F).symm ▸ hn⟩

open relativeCones in
/-- **The colimit of one diagram of left modules over an algebra**, computed on underlying
objects, from a class `G` of cones that are colimit cocones of underlying objects, closed under
transport, with a member on the diagram at each vertex. -/
theorem IsLeftTensored.exists_isColimitCocone_leftModulesOver (hr : IsLeftTensored p r)
    {G : (relativeCones r L) _⦋0⦌ → Prop} (hGu : ∀ z, G z → IsUnderlyingColimit p z)
    (hT : ∀ (z z' : (relativeCones r L) _⦋0⦌) (e : Edge z z'),
      IsTransportEdge p e.edge → G z → G z')
    {a : (algebraObjects p) _⦋0⦌} (d : L ⟶ leftModulesOver p r a)
    (hw : ∀ dg : NDelta.{u} 1 ⟶ relativeDiagrams r L,
      relativeDiagrams.diagram dg = lift (snd L (NDelta.{u} 1)) (fst L (NDelta.{u} 1)) ≫
        MonoidalClosed.uncurry (d ≫ leftModulesOverIncl p r a) →
      ∀ k, ∃ z, (toDiagrams r L).app _ z = dg.app _ k ∧ G z) :
    ∃ (h : L ⊗ Δ[1] ⟶ leftModulesOver p r a) (x : (leftModulesOver p r a) _⦋0⦌),
      ι₀ ≫ h = d ∧ IsColimitCocone h x ∧
        IsColimitCocone (h ≫ leftModulesForget p r a) ((leftModulesForget p r a).app _ x) := by
  have := hr.innerFibration
  have := hr.quasicategory_base
  let π : M ⟶ nerve (DeltaN.{u} 1)ᵒᵖ := r ≫ p
  have : InnerFibration π := hr.isCoCartesianFibration.1
  have : SSet.Quasicategory M := quasicategory_of_innerFibration π
  let u₀ := associativeAlgebraSection a
  obtain ⟨iso, hiso⟩ := exists_iso_fullSubcomplex_leftModulesOver (r := r) a
  let Q := leftModuleVerticesOver p r a
  let inc : leftModulesOver p r a ⟶ (sections r u₀ : SSet.{u}) :=
    iso.inv ≫ (fullSubcomplex _ Q).ι
  have hG : ∀ z, G z → IsInitialOver (toDiagrams r L) z := fun z hz =>
    hr.isInitialOver_toDiagrams z fun z' e he => hGu z' (hT z z' e he hz)
  have hinc : inc ≫ (sections r u₀).ι = leftModulesOverIncl p r a := by
    rw [Category.assoc, ← hiso, Iso.inv_hom_id_assoc]
  have halg : IsDeltaAlg (𝟙 (NDelta.{u} 1)) p u₀ := (vertex_mem_fullSubcomplex_iff _).1 a.2.2
  obtain ⟨h, x, c, hd, hh, hdg, hcx, hc⟩ := exists_isColimitCocone_sections_of
    G hG (d ≫ inc) fun d' hd' _ k => hw d' (by rw [hd', Category.assoc, hinc]) k
  have hbase : (homVertexEquiv _ M).symm x.1 ≫ r = u₀ := by
    rw [← homVertexEquiv_symm_map_app, (vertex_mem_fibre_iff _ _ _).1 x.2,
      Equiv.symm_apply_apply]
  have hxQ : x ∈ Q := by
    refine ⟨hbase.symm ▸ halg, fun e he => ?_⟩
    have hue : IsCoCartesianEdge p (u₀.app _ e) :=
      halg.2 e (isCoCartesianEdge_id _) he.1
    let c' : Δ[1] ⟶ relativeCones r L := SSet.yonedaEquiv.symm e ≫ c
    have hbe : SSet.yonedaEquiv (relativeDiagrams.base (c' ≫ toDiagrams r L)) = u₀.app _ e := by
      rw [base_comp_toDiagrams, apex, Category.assoc, Category.assoc]
      change SSet.yonedaEquiv (SSet.yonedaEquiv.symm e ≫ apex c ≫ r) = _
      rw [hcx, hbase, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    obtain ⟨c₁, hc₁, hc₁d, hc₁p⟩ := exists_isCoCartesianPath_of_lifts (c' ≫ toDiagrams r L)
      (fun y hy => by
        obtain ⟨f, hf₁, hfr, hf, -⟩ := hr.exists_isCoCartesianEdge_lift y _ (by
          rw [hy, ← yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply]) (hbe.symm ▸ hue)
        exact ⟨f, hf₁, hf, hfr⟩)
      (c'.app _ (stdSimplex.obj₀Equiv.symm 0)) rfl (fun l => by
        have hl : IsLeftModule p r ((homVertexEquiv _ M).symm ((d ≫ inc).app _ l).1) :=
          (vertex_mem_fullSubcomplex_iff _).1 ((d ≫ iso.inv).app _ l).2
        have hm := ((hr.isCoCartesianEdge_iff _).1 (hl.isCoCartesianEdge e he)).1
        rw [show ((d ≫ inc).app _ l).1 = ((d ≫ inc) ≫ (sections r u₀).ι).app _ l from rfl,
          homVertexEquiv_symm_app_eq_lift_comp_uncurry, ← SSet.yonedaEquiv.apply_symm_apply e,
          ← SSet.yonedaEquiv_comp] at hm
        convert hm using 2
        rw [Category.assoc, relativeDiagrams.diagram_natural, hdg]
        ext m t
        rfl)
    have ht : IsTransportEdge p (SSet.yonedaEquiv c₁) := by
      refine ⟨by rwa [Equiv.symm_apply_apply], ?_⟩
      rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc]
      change IsCoCartesianEdge p (SSet.yonedaEquiv (apex c₁ ≫ r))
      rwa [← base_comp_toDiagrams, hc₁d, hbe]
    have hgood₀ : G (c'.app _ (stdSimplex.obj₀Equiv.symm 0)) := (hc _).2
    have hgood₁ : G (c₁.app _ (stdSimplex.obj₀Equiv.symm 1)) := by
      refine hT _ _ (Edge.mk (SSet.yonedaEquiv c₁) ?_ ?_) ht (hc₁.symm ▸ hgood₀)
      · rw [← yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply]
      · rw [← yonedaEquiv_symm_app_one, Equiv.symm_apply_apply]
    have hx := isCoCartesianEdge_apex_of_isInitialOver c₁ c' hc₁ hc₁d hc₁p.1 (hG _ hgood₀)
      (hG _ hgood₁) (hG _ (hc _).2)
    refine (hr.isCoCartesianEdge_iff _).2 ⟨?_, ?_⟩
    · rw [← hcx, ← SSet.yonedaEquiv.apply_symm_apply e, ← SSet.yonedaEquiv_comp]
      rwa [apex, Category.assoc] at hx
    · exact (congrArg (fun φ : NDelta.{u} 1 ⟶ A => φ.app _ e) hbase).symm ▸ hue
  obtain ⟨hx₁, -⟩ := id hh
  have hhQ : ∀ b, h.app _ b ∈ Q := by
    rintro ⟨l, t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact (congrArg (fun φ : L ⟶ (sections r u₀ : SSet.{u}) => φ.app _ l ∈ Q) hd).mpr
        ((vertex_mem_fullSubcomplex_iff _).1 ((d ≫ iso.inv).app _ l).2)
    · refine (congrArg (fun φ : L ⟶ (sections r u₀ : SSet.{u}) => φ.app _ l ∈ Q) hx₁).mpr ?_
      rw [const_app_vertex]
      exact hxQ
  let hQ : L ⊗ Δ[1] ⟶ (fullSubcomplex (sections r u₀ : SSet.{u}) Q : SSet.{u}) :=
    Subcomplex.lift h (range_le_fullSubcomplex h hhQ)
  let xQ : (fullSubcomplex (sections r u₀ : SSet.{u}) Q : SSet.{u}) _⦋0⦌ :=
    ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hxQ⟩
  refine ⟨hQ ≫ iso.hom, iso.hom.app _ xQ, ?_,
    (isColimitCocone_of_comp_fullSubcomplex_ι hQ xQ hh).comp_iso iso, ?_⟩
  · rw [← cancel_mono iso.inv, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      ← cancel_mono (fullSubcomplex _ Q).ι, Category.assoc, Subcomplex.lift_ι, hd, Category.assoc]
  · obtain ⟨F, hF, -⟩ := hr.segal 0
    have hval : (hQ ≫ iso.hom) ≫ leftModulesForget p r a ≫ (tensoredUnderlying p r).ι =
        coneAt (c.app _ (NDelta.pt fun _ => ⦋0⦌)) := by
      rw [(hc _).1]
      change ((hQ ≫ iso.hom) ≫ leftModulesOverIncl p r a) ≫ evalVertex M _ = _
      rw [Category.assoc hQ, hiso, Subcomplex.lift_ι_assoc, evalVertex, comp_lift_assoc,
        comp_const, Category.comp_id]
      ext m t
      rfl
    have hF' := hr.isEquivalence_of_isAssociatedFunctor_zero hF
    refine (hF'.isColimitCocone_comp_iff ?_).1 (hGu _ (hc _).2 0 F hF _ _
      ((Category.assoc _ _ _).trans hval) ?_)
    · refine ι₁_comp_comp_eq_const (leftModulesForget p r a) (x := iso.hom.app _ xQ) ?_
      refine ι₁_comp_comp_eq_const iso.hom (x := xQ) ?_
      rw [← cancel_mono (fullSubcomplex _ Q).ι, Category.assoc, Subcomplex.lift_ι, hx₁,
        const_comp]
      rfl
    · change (evalVertex M _).app _ ((iso.hom ≫ leftModulesOverIncl p r a).app _ xQ) = _
      rw [hiso]
      change (evalVertex M _).app _ x.1 = _
      refine ((congrArg ((evalVertex M _).app _)
        ((homVertexEquiv _ M).apply_symm_apply x.1).symm).trans
          (evalVertex_homVertexEquiv _ _)).trans ?_
      rw [← hcx]
      rfl

open relativeCones in
/-- **Colimits of left modules over an algebra**, computed on underlying objects, from cones
that become colimit cocones of underlying objects and keep this property under transport. -/
theorem IsLeftTensored.leftModulesOver_colimits (hr : IsLeftTensored p r)
    (hT : ∀ (z z' : (relativeCones r L) _⦋0⦌) (e : Edge z z'),
      IsTransportEdge p e.edge → IsUnderlyingColimit p z → IsUnderlyingColimit p z')
    (hw : ∀ w : (relativeDiagrams r L) _⦋0⦌,
      ∃ z, (toDiagrams r L).app _ z = w ∧ IsUnderlyingColimit p z)
    (a : (algebraObjects p) _⦋0⦌) :
    HasColimitsOfShape L (leftModulesOver p r a) ∧
      PreservesColimitsOfShape L (leftModulesForget p r a) := by
  have key := fun d : L ⟶ leftModulesOver p r a =>
    hr.exists_isColimitCocone_leftModulesOver (fun _ => id) hT d fun dg _ k => hw (dg.app _ k)
  have : InnerFibration (r ≫ p) := hr.isCoCartesianFibration.1
  have : SSet.Quasicategory (NDelta.{u} 1) := inferInstanceAs (SSet.Quasicategory (nerve _))
  have hU : SSet.Quasicategory (tensoredUnderlying p r : SSet.{u}) := inferInstance
  refine ⟨fun d => ?_, preservesColimitsOfShape_of_exists _ key⟩
  obtain ⟨h, x, hd, hh, -⟩ := key d
  exact ⟨h, x, hd, hh⟩

end InfinityCat
