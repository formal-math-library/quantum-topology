import Canon.Lemmas.InfinityCat.Filtered.PullbackColimit
import Canon.Lemmas.InfinityCat.Monadicity.GoodVertices
import Canon.Lemmas.InfinityCat.UnderVertex.Initial
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.FilteredTail

/-!
# Colimits of points of composites of left fibrations

A composite of left fibrations `Y ⟶ T ⟶ S` takes a cocone on a filtered diagram `K` to a colimit
when the second one does and the first one does so on every lift to `T` of the cocone on a tail of
`K`.  A family of paths in `T` over the cocone contracts inside its fibre to one path, and that
path spreads over the tail at its vertex to a cocone in `T`, where the problems of `Y` are solved.

See more: Lurie, *Higher topos theory*, Proposition 5.3.3.3.

## Main results

* `LanglandsSpectral.exists_reverse_contraction`: contraction inside a fibre.
* `LanglandsSpectral.isWeakEquivalence_start_comp_of_lifts`: composites.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet SSet.Eventual InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {C K Y T S : SSet.{u}}

/-- A simplex in a fibre of a left fibration is homotopic, inside the fibre, to its first
vertex. -/
theorem exists_reverse_contraction {π : C ⟶ K} (hπ : leftFibrations π) {n : ℕ} (v : Δ[n] ⟶ C)
    {k : K _⦋0⦌} (hv : v ≫ π = SSet.const k) :
    ∃ G : Δ[n] ⊗ Δ[1] ⟶ C, G ≫ π = SSet.const k ∧ ι₀ ≫ G = v ∧
      ι₁ ≫ G = SSet.const (v.app _ (stdSimplex.obj₀Equiv.symm 0)) := by
  let v₀ := v.app _ (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 1)))
  have hv₀ : π.app _ v₀ = k := by
    have := ConcreteCategory.congr_hom (NatTrans.congr_app hv (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 1)))
    exact this.trans (SSet.const_app_vertex _ _)
  let z : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have : Mono z := stdSimplex.isTerminalObj₀.mono_from _
  obtain ⟨L, hL, hLu, -⟩ := hπ.exists_lift_pushoutProduct
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι z
    (leftAnodyne_pushoutObjObjι _ (leftAnodyne_vertexZero n))
    (SSet.const k) (HigherCat.boundaryOneTensorDesc v (SSet.const v₀)) (SSet.const v₀)
    (by
      rw [comp_const]
      ext m s
      change π.app m (ite _ _ _) = _
      split_ifs
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app hv m) s.2
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app
          (show SSet.const v₀ ≫ π = SSet.const k by rw [const_comp, hv₀]) m) s.2)
    (by rw [const_comp, hv₀, comp_const])
    (by
      rw [comp_const, HigherCat.whiskerLeft_boundaryOneTensorDesc,
        show z ≫ SSet.const v₀ = SSet.const v₀ from comp_const _ _,
        show z ≫ v = SSet.const v₀ from const_comp _ _]
      ext m s
      change _ = ite _ _ _
      split_ifs <;> rfl)
  obtain ⟨h₀, h₁⟩ := HigherCat.incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq hLu
  refine ⟨(β_ _ _).hom ≫ L, by rw [Category.assoc, hL, comp_const], ?_, ?_⟩
  · refine Eq.trans ?_ h₀
    rw [← Category.assoc]
    exact congrArg (· ≫ L) (CartesianMonoidalCategory.hom_ext _ _ (by simp; rfl) (by simp; rfl))
  · refine Eq.trans ?_ h₁
    rw [← Category.assoc]
    exact congrArg (· ≫ L) (CartesianMonoidalCategory.hom_ext _ _ (by simp; rfl) (by simp; rfl))

/-- **Composites.**  A composite of left fibrations takes a cocone on a filtered diagram to a
colimit when the second does and the first does on the lifts of the cocone on tails. -/
theorem isWeakEquivalence_start_comp_of_lifts {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    [Quasicategory K] (hK : SSet.IsCardinalFiltered.{w} κ K) {p₁ : Y ⟶ T} {p₂ : T ⟶ S}
    (hp₁ : leftFibrations p₁) (hp₂ : leftFibrations p₂) {h : K ⊗ Δ[1] ⟶ S} {x : S _⦋0⦌}
    (hx : ι₁ ≫ h = SSet.const x)
    (h₂ : HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd p₂ (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀))
    (h₁ : ∀ (k : K _⦋0⦌) (h' : underVertex k ⊗ Δ[1] ⟶ T) (t : T _⦋0⦌),
      h' ≫ p₂ = underVertex.forget k ▷ Δ[1] ≫ h → ι₁ ≫ h' = SSet.const t →
        HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p₁
          (snd (Δ[0] : SSet.{u}) (underVertex k) ▷ Δ[1] ≫ h')) ι₀)) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd (p₁ ≫ p₂)
      (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀) := by
  have hKf : ∀ (A : SSet.{u}) [A.Finite] (s : A ⟶ K), ∃ (v : K _⦋0⦌) (H : A ⊗ Δ[1] ⟶ K),
      ι₀ ≫ H = s ∧ ι₁ ≫ H = SSet.const v := fun A _ s => hK.exists_homotopy_const hκ.aleph0_le A s
  refine isWeakEquivalence_start_of_eventuallyTrivial (hp₁.comp hp₂) hx hKf fun y hy => ?_
  let t := p₁.app _ y
  have hend : ι₁ ≫ h = SSet.const (p₂.app _ t) := by
    rw [hx, ← hy]
    rfl
  let A := conePointsMap (h := h) p₁ (p' := p₂) rfl (y := y) (z := t) rfl
  have hA : leftFibrations A := leftFibrations_conePointsMap p₁ rfl _ hp₁
  have hπ := leftFibrations_conePointsBase (h := h) hp₂ hend
  suffices hAt : EventuallyTrivial A (conePointsBase p₂ h t) by
    rw [← conePointsMap_base p₁ rfl (y := y) (z := t) rfl]
    exact EventuallyTrivial.comp hA hπ ((leftHornInclusions.{u}.rlp).id_mem K)
      (by rwa [Category.comp_id]) (eventuallyTrivial_conePointsBase hp₂ hKf h₂ _ hend)
  intro n k u v hu hv
  obtain ⟨G, hG, hG₀, hG₁⟩ := exists_reverse_contraction hπ v hv
  obtain ⟨U, hU, hU₀⟩ := hA.exists_homotopy_lift₀ (∂Δ[n].ι ▷ Δ[1] ≫ G) u
    (by rw [hu, ι₀_comp_assoc, hG₀])
  refine EventuallySolvable.step hA hπ hu hv (Edge.id k) (H := G) (U := U)
    (by rw [hG, Edge.toMap_id, comp_const]) hG₀ hU hU₀ ?_
  rw [hG₁]
  let c₀ := v.app _ (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 1)))
  let φ := underVertex.forget k
  have hφ := underVertex.leftFibrations_forget k
  have hc₀ : (conePointsBase p₂ h t).app _ c₀ = k :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hv _) _).trans (SSet.const_app_vertex _ _)
  -- the path at the vertex spreads over the tail
  have : Mono (SSet.const (underVertex.idVertex k) : (Δ[0] : SSet.{u}) ⟶ underVertex k) :=
    stdSimplex.isTerminalObj₀.mono_from _
  have := leftAnodyne_of_deformation (SSet.const (underVertex.idVertex k) :
      (Δ[0] : SSet.{u}) ⟶ underVertex k) (stdSimplex.isTerminalObj₀.from _)
    (underVertex.collapse k) (stdSimplex.isTerminalObj₀.from _)
    (by rw [underVertex.ι₀_collapse, comp_const]) (underVertex.ι₁_collapse k)
    (by rw [comp_const]; exact (underVertex.const_collapse k _).symm) _ hπ
  have sqs : CommSq (SSet.const c₀) (SSet.const (underVertex.idVertex k) :
      (Δ[0] : SSet.{u}) ⟶ underVertex k) (conePointsBase p₂ h t) φ :=
    ⟨by rw [const_comp, const_comp, hc₀, underVertex.forget_idVertex]⟩
  let σ := sqs.lift
  let h' := conePointsEval σ
  have hh' : h' ≫ p₂ = φ ▷ Δ[1] ≫ h := by rw [conePointsEval_comp, sqs.fac_right]
  have hh'₁ : ι₁ ≫ h' = SSet.const t := ι₁_conePointsEval _
  have hF := LanglandsSpectral.isCardinalFiltered_of_contraction hφ (underVertex.collapse k)
    (underVertex.ι₀_collapse k) (underVertex.ι₁_collapse k) hκ hK
  have : Quasicategory (underVertex k) := hF.1
  have het := eventuallyTrivial_conePointsBase hp₁
    (fun A _ s => hF.exists_homotopy_const hκ.aleph0_le A s) (h₁ k h' t hh' hh'₁) y hh'₁
  -- the paths over the lifted cocone are the paths over the first, pulled back
  let g : conePoints p₁ h' y ⟶ conePoints (p₁ ≫ p₂) h y :=
    conePointsMk (conePointsEval (𝟙 _)) (conePointsBase p₁ h' y ≫ φ)
      (by rw [← Category.assoc, conePointsEval_comp, Category.id_comp, Category.assoc, hh',
        comp_whiskerRight_assoc])
      (ι₁_conePointsEval _)
  have hg : ∀ {B : SSet.{u}} (f : B ⟶ conePoints p₁ h' y),
      conePointsEval (f ≫ g) = conePointsEval f := fun f => by
    rw [← conePointsEval_naturality, conePointsEval_mk, conePointsEval_naturality,
      Category.comp_id]
  have hgA : g ≫ A = conePointsBase p₁ h' y ≫ σ := by
    refine conePoints_hom_ext ?_ ?_
    · rw [conePointsEval_map, ← Category.id_comp g, hg, ← conePointsEval_naturality,
        conePointsEval_comp, Category.id_comp]
    · rw [Category.assoc, conePointsMap_base, Category.assoc, sqs.fac_right]
      exact conePointsMk_base _ _ _ _
  have hu₁ : (ι₁ ≫ U) ≫ A = SSet.const c₀ := by
    rw [Category.assoc, hU, ι₁_comp_assoc, hG₁, comp_const]
  have hub : (ι₁ ≫ U) ≫ conePointsBase (p₁ ≫ p₂) h y = SSet.const k := by
    rw [← conePointsMap_base p₁ rfl (y := y) (z := t) rfl, ← Category.assoc, hu₁, const_comp, hc₀]
  let u' : (∂Δ[n] : SSet.{u}) ⟶ conePoints p₁ h' y :=
    conePointsMk (conePointsEval (ι₁ ≫ U)) (SSet.const (underVertex.idVertex k))
      (by
        rw [← conePointsEval_map p₁ rfl (z := t) rfl, hu₁]
        change conePointsEval (SSet.const c₀) = SSet.const (underVertex.idVertex k) ▷ Δ[1] ≫ h'
        rw [conePointsEval_naturality]
        refine congrArg conePointsEval ?_
        rw [← comp_const (stdSimplex.isTerminalObj₀.from _) (underVertex.idVertex k),
          Category.assoc, sqs.fac_left, comp_const])
      (ι₁_conePointsEval _)
  have hu' : u' ≫ g = ι₁ ≫ U := conePoints_hom_ext (by rw [hg, conePointsEval_mk]) (by
    rw [Category.assoc, conePointsMk_base, ← Category.assoc, conePointsMk_base, const_comp,
      underVertex.forget_idVertex, hub])
  obtain ⟨m, e, H', U', hH', hH'₀, hU', hU'₀, w, hwi, hw⟩ :=
    het n (underVertex.idVertex k) u' (SSet.const (underVertex.idVertex k))
      (by rw [conePointsMk_base, comp_const]) (Category.comp_id _)
  rw [Category.comp_id] at hH'
  have he : (e.map φ).toMap = e.toMap ≫ φ := by
    rw [Edge.toMap, Edge.toMap, Edge.map_edge, SSet.yonedaEquiv_symm_comp]
  refine ⟨φ.app _ m, (e.map φ).ofEq (underVertex.forget_idVertex k) rfl, H' ≫ σ, U' ≫ g,
    ?_, ?_, ?_, ?_, w ≫ g, ?_, ?_⟩
  · rw [Category.assoc, sqs.fac_right, hH', Category.assoc, ← he]
    rfl
  · rw [reassoc_of% hH'₀, ← comp_const (stdSimplex.isTerminalObj₀.from _) (underVertex.idVertex k),
      Category.assoc, sqs.fac_left, comp_const]
  · rw [Category.assoc, hgA, reassoc_of% hU']
  · rw [reassoc_of% hU'₀, hu']
  · rw [reassoc_of% hwi]
  · rw [Category.assoc, hgA, reassoc_of% hw]

end LanglandsSpectral

end
