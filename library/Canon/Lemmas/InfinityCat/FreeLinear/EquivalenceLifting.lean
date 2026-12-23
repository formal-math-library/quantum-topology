import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.SegalConservative
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Isofibrations that are equivalences lift boundaries

An inner fibration of quasicategories that lifts invertible edges and is an equivalence of
infinity-categories has the right lifting property against the boundary inclusions (Lurie,
*Higher topos theory*, 2.2.5 and 2.4.6.5; Kerodon, Tag 01FZ).  A boundary problem is first solved
up to a homotopy by a homotopy inverse; on the boundary the homotopy lifts exactly, the functor
of homotopy categories of maps being full, and then it lifts on the whole simplex.

## Main results

* `InfinityCat.IsEquivalence.ihom_map`: postcomposition with an equivalence is an equivalence.
* `InfinityCat.IsEquivalence.exists_lift_boundary`: the lifting property.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- Postcomposition preserves natural equivalences. -/
theorem AreNaturallyEquivalent.ihom_map [Quasicategory Y] {f g : X ⟶ Y}
    (h : AreNaturallyEquivalent f g) (A : SSet.{u}) :
    AreNaturallyEquivalent ((ihom A).map f) ((ihom A).map g) := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  let P : SSet.{u} := (ihom A).obj X
  let G : A ⊗ (P ⊗ Δ[1]) ⟶ Y := (α_ A P Δ[1]).inv ≫ (ihom.ev A).app X ▷ Δ[1] ≫ H
  have hG₀ : A ◁ (ι₀ : P ⟶ _) ≫ G = (ihom.ev A).app X ≫ f := by
    rw [← h₀, ← ι₀_comp_assoc, ← Category.assoc, show A ◁ (ι₀ : P ⟶ _) ≫ (α_ A P Δ[1]).inv = ι₀
      from CartesianMonoidalCategory.hom_ext _ _ (by cat_disch) (by cat_disch)]
  have hG₁ : A ◁ (ι₁ : P ⟶ _) ≫ G = (ihom.ev A).app X ≫ g := by
    rw [← h₁, ← ι₁_comp_assoc, ← Category.assoc, show A ◁ (ι₁ : P ⟶ _) ≫ (α_ A P Δ[1]).inv = ι₁
      from CartesianMonoidalCategory.hom_ext _ _ (by cat_disch) (by cat_disch)]
  refine ⟨curry G, ?_, ?_, fun v => ?_⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, hG₀, uncurry_eq, ihom.ev_naturality]
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, hG₁, uncurry_eq, ihom.ev_naturality]
  · refine (isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_of_components _ fun k => ?_)
    refine (congrArg Y.IsInvertibleEdge ?_).mpr
      ((isInvertibleEdge_iff_edge _).1 (hH ((evalAt X k).app _ v)))
    change (evalAt Y k).app _ (SSet.yonedaEquiv _) = SSet.yonedaEquiv _
    rw [← SSet.yonedaEquiv_comp]
    congr 1
    simp only [evalAt, Category.assoc, comp_lift_assoc, comp_const, Category.comp_id]
    rw [← Category.id_comp (lift (SSet.const v) (𝟙 Δ[1]) ≫ curry _)]
    rw [← lift_whiskerLeft_assoc, whiskerLeft_comp_assoc, whiskerLeft_curry_ihom_ev_app]
    rw [lift_whiskerLeft_assoc, Category.id_comp]
    have e : lift (SSet.const k) (lift (SSet.const v) (𝟙 Δ[1])) ≫ (α_ A P Δ[1]).inv =
        lift (SSet.const ((k, v) : (A ⊗ P : SSet.{u}) _⦋0⦌)) (𝟙 Δ[1]) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by
        rw [Category.assoc, associator_inv_snd, lift_snd_assoc, lift_snd, lift_snd])
      rw [lift_fst, Category.assoc]
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp; rfl) (by simp; rfl)
    refine (reassoc_of% e) _ |>.trans ?_
    rw [lift_whiskerRight_assoc]
    refine congrArg (fun z => lift z (𝟙 Δ[1]) ≫ H) ((const_comp _ _).trans
      (congrArg SSet.const ?_))
    exact congrArg (fun z : (A ⊗ P : SSet.{u}) _⦋0⦌ => ((ihom.ev A).app X).app _ z)
      (Prod.ext (const_app_zero (Y := A) k v).symm rfl :
        ((k, v) : (A ⊗ P : SSet.{u}) _⦋0⦌) = ((SSet.const k : P ⟶ A).app _ v, v))

/-- Postcomposition with an equivalence is an equivalence. -/
theorem IsEquivalence.ihom_map {F : X ⟶ Y} (h : IsEquivalence F) (A : SSet.{u}) :
    IsEquivalence ((ihom A).map F) := by
  obtain ⟨hX, hY, G, h₁, h₂⟩ := h
  refine ⟨inferInstance, inferInstance, (ihom A).map G, ?_, ?_⟩
  · have := h₁.ihom_map A
    rwa [(ihom A).map_id, (ihom A).map_comp] at this
  · have := h₂.ihom_map A
    rwa [(ihom A).map_id, (ihom A).map_comp] at this

/-- The ends of the edge of maps given by a homotopy. -/
theorem δ_rev_yonedaEquiv_curry {A : SSet.{u}} (ε : A ⊗ Δ[1] ⟶ Y) (j : Fin 2) :
    ((ihom A).obj Y).δ j.rev (SSet.yonedaEquiv (curry ε)) = SSet.yonedaEquiv (curry
      (fst A Δ[0] ≫ lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ ε)) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← curry_natural_left, ← Category.assoc (fst A Δ[0])]
  congr 3
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  rw [whiskerLeft_snd, Category.assoc, lift_snd, comp_const]
  ext ⟨⟨d⟩⟩ x i
  fin_cases j
  · exact congrArg (fun k => ((1 : Fin 2).succAbove k).val) (Subsingleton.elim (α := Fin 1) _ 0)
  · exact congrArg (fun k => ((0 : Fin 2).succAbove k).val) (Subsingleton.elim (α := Fin 1) _ 0)

/-- For an equivalence, a homotopy between composites with it of two maps lifts to a homotopy
between them. -/
theorem IsEquivalence.exists_lift_homotopy {φ : X ⟶ Y} [InnerFibration φ] (h : IsEquivalence φ)
    {A : SSet.{u}} (f₀ f₁ : A ⟶ X) (ε : A ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ ε = f₀ ≫ φ)
    (h₁ : ι₁ ≫ ε = f₁ ≫ φ) :
    ∃ g : A ⊗ Δ[1] ⟶ X, ι₀ ≫ g = f₀ ∧ ι₁ ≫ g = f₁ ∧ g ≫ φ = ε := by
  obtain ⟨hX, hY, -⟩ := id h
  let ψ := (ihom A).map φ
  let pt : ∀ f : A ⟶ X, ((ihom A).obj X) _⦋0⦌ := fun f =>
    SSet.yonedaEquiv (curry (fst A Δ[0] ≫ f))
  have hpt : ∀ f, ψ.app _ (pt f) = SSet.yonedaEquiv (curry (fst A Δ[0] ≫ f ≫ φ)) := fun f => by
    rw [← SSet.yonedaEquiv_comp, ← curry_natural_right, Category.assoc]
  let E : Edge (ψ.app _ (pt f₀)) (ψ.app _ (pt f₁)) := Edge.mk (SSet.yonedaEquiv (curry ε))
    ((δ_rev_yonedaEquiv_curry ε 0).trans ((congrArg
      (fun q => SSet.yonedaEquiv (curry (fst A Δ[0] ≫ q))) h₀).trans (hpt f₀).symm))
    ((δ_rev_yonedaEquiv_curry ε 1).trans ((congrArg
      (fun q => SSet.yonedaEquiv (curry (fst A Δ[0] ≫ q))) h₁).trans (hpt f₁).symm))
  have := isEquivalence_hoFunctor_map (h.ihom_map A)
  obtain ⟨m, hm⟩ := this.full.map_surjective
    (X := Truncated.HomotopyCategory.mk (V := (truncation 2).obj ((ihom A).obj X)) (pt f₀))
    (Y := Truncated.HomotopyCategory.mk (V := (truncation 2).obj ((ihom A).obj X)) (pt f₁))
    (Truncated.HomotopyCategory.homMk E.toTruncated)
  obtain ⟨b, hb⟩ := TwoCells.exists_homMk_eq (E := (ihom A).obj X) (x := pt f₀) (y := pt f₁) m
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff (b.map ψ) (Edge.id _) E).2 (by
    refine ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
      ((Category.comp_id _).trans ?_))
    exact (congrArg (hoFunctor.map ψ).toFunctor.map hb).trans hm)
  obtain ⟨σ, hσ₂, hσ₀, hσ⟩ := exists_triangle_over ψ b.edge (Edge.id (pt f₁)).edge
    (b.tgt_eq.trans (Edge.id _).src_eq.symm) t.simplex t.d₂
    (t.d₀.trans (σ_naturality_apply ψ 0 _).symm)
  let e : ((ihom A).obj X) _⦋1⦌ := ((ihom A).obj X).δ 1 σ
  let g : A ⊗ Δ[1] ⟶ X := uncurry (SSet.yonedaEquiv.symm e)
  have hge : SSet.yonedaEquiv (curry g) = e := by
    rw [curry_uncurry, Equiv.apply_symm_apply]
  have hend : ∀ (j : Fin 2) (f : A ⟶ X), ((ihom A).obj X).δ j.rev e = pt f →
      lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ g = f := fun j f hf => by
    rw [← hge, δ_rev_yonedaEquiv_curry] at hf
    have h' := congrArg (lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ ·)
      (curry_injective (SSet.yonedaEquiv.injective hf))
    simpa only [lift_fst_assoc, Category.id_comp] using h'
  have he : ψ.app _ e = SSet.yonedaEquiv (curry ε) :=
    (δ_naturality_apply ψ 1 σ).trans ((congrArg _ hσ).trans t.d₁)
  refine ⟨g, hend 0 _ ?_, hend 1 _ ?_, ?_⟩
  · change ((ihom A).obj X).δ 1 (((ihom A).obj X).δ 1 σ) = _
    rw [← b.src_eq, ← hσ₂]
    exact δ_comp_δ_self_apply (i := (1 : Fin 2)) σ
  · change ((ihom A).obj X).δ 0 (((ihom A).obj X).δ 1 σ) = _
    rw [← (Edge.id (pt f₁)).tgt_eq, ← hσ₀]
    exact (δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).symm
  · rw [← hge, ← SSet.yonedaEquiv_comp, ← curry_natural_right] at he
    exact curry_injective (SSet.yonedaEquiv.injective he)

/-- An inner fibration of quasicategories that lifts invertible edges and is an equivalence lifts
against the boundary inclusions. -/
theorem IsEquivalence.exists_lift_boundary {φ : X ⟶ Y} [InnerFibration φ] (h : IsEquivalence φ)
    (hlift : ∀ (x : X _⦋0⦌) (e : Y _⦋1⦌), Y.δ 1 e = φ.app _ x → Y.IsInvertibleEdge e →
      ∃ e' : X _⦋1⦌, X.δ 1 e' = x ∧ φ.app _ e' = e)
    {n : ℕ} (a : (∂Δ[n] : SSet.{u}) ⟶ X) (τ : Δ[n] ⟶ Y) (w : a ≫ φ = ∂Δ[n].ι ≫ τ) :
    ∃ σ : Δ[n] ⟶ X, ∂Δ[n].ι ≫ σ = a ∧ σ ≫ φ = τ := by
  obtain ⟨hX, hY, G, h₁, h₂⟩ := id h
  rcases n with _ | n
  · obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := h₂
    let y : Y _⦋0⦌ := SSet.yonedaEquiv τ
    let e : Y _⦋1⦌ := SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ θ)
    have hend : ∀ j : Fin 2, (lift (SSet.const y) (𝟙 Δ[1]) ≫ θ).app _
        (stdSimplex.obj₀Equiv.symm j) =
        (lift (𝟙 Y) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ θ).app _ y := fun j => by
      rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply]
      exact congrArg (θ.app _) (Prod.ext (const_app_zero (Y := Y) y (stdSimplex.obj₀Equiv.symm j))
        (const_app_zero (Y := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm j) y).symm)
    have he₁ : Y.δ 1 e = φ.app _ (G.app _ y) := by
      rw [δ_one_yonedaEquiv, hend 0]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hθ₀ _) y
    have he₀ : Y.δ 0 e = y := by
      rw [δ_zero_yonedaEquiv, hend 1]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hθ₁ _) y
    obtain ⟨e', -, he'⟩ := hlift _ e he₁ ((isInvertibleEdge_iff_edge _).1 (hθ y))
    exact ⟨SSet.yonedaEquiv.symm (X.δ 0 e'), boundary.hom_ext₀, by
      rw [yonedaEquiv_symm_comp, δ_naturality_apply, he', he₀]
      exact SSet.yonedaEquiv.symm_apply_apply τ⟩
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := h₂.symm
  let A : SSet.{u} := ∂Δ[n + 1]
  let i : A ⟶ Δ[n + 1] := ∂Δ[n + 1].ι
  let α : Δ[n + 1] ⊗ Δ[1] ⟶ Y := τ ▷ Δ[1] ≫ θ
  -- the homotopy on the boundary lifts, as postcomposition is full on homotopy categories
  obtain ⟨g, hg₀, hg₁, hgφ⟩ := h.exists_lift_homotopy a (i ≫ τ ≫ G) (i ▷ Δ[1] ≫ α)
    (by rw [ι₀_comp_assoc, ι₀_comp_assoc, hθ₀, Category.comp_id, w])
    (by rw [ι₁_comp_assoc, ι₁_comp_assoc, hθ₁]; simp only [Category.assoc])
  -- lift on the whole simplex
  let sw : ∀ T : SSet.{u}, Δ[1] ⊗ T ⟶ T ⊗ Δ[1] := fun T => lift (snd _ _) (fst _ _)
  have hsw : ∀ (T : SSet.{u}) (j : Fin 2),
      lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 T) ≫ sw T =
        lift (𝟙 T) (SSet.const (stdSimplex.obj₀Equiv.symm j)) := fun T j => by
    rw [comp_lift, lift_snd, lift_fst]
  have hsw' : Δ[1] ◁ i ≫ sw _ = sw _ ≫ i ▷ Δ[1] :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [sw]) (by simp [sw])
  obtain ⟨l, hlA, -, hlφ⟩ := exists_lift_homotopy_one (p := φ) ∂Δ[n + 1]
    (fun b => by simp [boundary_obj_eq_univ]) (sw A ≫ g) (τ ≫ G) (sw _ ≫ α)
    (by rw [← Category.assoc, hsw]; exact hg₁)
    (by rw [Category.assoc, hgφ, ← Category.assoc, ← hsw', Category.assoc])
    (by
      rw [← Category.assoc (lift _ _), hsw, show lift (𝟙 Δ[n + 1]) _ =
        (ι₁ : (Δ[n + 1] : SSet.{u}) ⟶ _) from rfl, ι₁_comp_assoc, hθ₁, Category.assoc])
    fun m c _ _ => by
      let k : A _⦋0⦌ := ⟨(Δ[n + 1] : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op c, by simp [boundary_obj_eq_univ]⟩
      have hk : lift (𝟙 Δ[1]) (SSet.const k) ≫ sw A ≫ g = lift (SSet.const k) (𝟙 Δ[1]) ≫ g := by
        rw [comp_lift_assoc, lift_snd, lift_fst]
      change X.IsInvertibleEdge (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ sw A ≫ g))
      rw [hk]
      let ek := Edge.mk' (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g))
      refine (isInvertibleEdge_iff_edge ek).1 (h.isInvertibleEdge_of_map ek
        ((isInvertibleEdge_iff_edge _).2 ((congrArg Y.IsInvertibleEdge ?_).mpr
          ((isInvertibleEdge_iff_edge _).1 (hθ (τ.app _ (i.app _ k)))))))
      change φ.app _ (SSet.yonedaEquiv _) = SSet.yonedaEquiv _
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hgφ, lift_whiskerRight_assoc, const_comp,
        lift_whiskerRight_assoc, const_comp]
  refine ⟨lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ l, ?_, ?_⟩
  · have h' := congrArg (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) ≫ ·) hlA
    rw [← Category.assoc (lift _ _) (sw A), hsw,
      show lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ g = a from hg₀, lift_whiskerLeft_assoc,
      Category.id_comp] at h'
    rw [← h', ← Category.assoc, comp_lift, comp_const, Category.comp_id]
  · rw [Category.assoc, hlφ, ← Category.assoc, hsw, show lift (𝟙 Δ[n + 1]) _ =
      (ι₀ : (Δ[n + 1] : SSet.{u}) ⟶ _) from rfl, ι₀_comp_assoc, hθ₀, Category.comp_id]

end InfinityCat
