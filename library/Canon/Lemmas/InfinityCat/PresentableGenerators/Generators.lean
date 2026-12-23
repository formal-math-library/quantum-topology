import Canon.InfinityCat.PresentableCategory
import Canon.Lemmas.InfinityCat.CompactObjects.CompactColimits
import Canon.Lemmas.InfinityCat.IndPreservation.ModelSpheres
import Canon.Lemmas.InfinityCat.IndPreservation.RightExact
import Canon.Lemmas.InfinityCat.PresentableGenerators.ColimitClosure
import Canon.Lemmas.InfinityCat.PresentableGenerators.Detection
import Canon.Lemmas.InfinityCat.PresentableGenerators.SphereBoxes
import Canon.Lemmas.InfinityCat.SmallModelMappingSpaces

/-!
# Compact objects that detect invertible edges generate

Let `C` be a cocomplete locally small quasicategory and `G₀` a small set of `κ`-compact objects
that detects invertible edges.  Enlarge `G₀` to a small set of compact objects closed under
colimits of diagrams with fewer than `κ` cells.  For an object `x` a small model of the objects
over `x` from this set is `κ`-filtered, and the edge from its colimit to `x` induces equivalences
on the maps out of each of them, so is invertible: every object is a small `κ`-filtered colimit
of objects of the enlarged set.

## Main results

* `InfinityCat.exists_model_of_detecting`: the model and its colimit with vertex `x`.
* `InfinityCat.exists_isColimitCocone_of_detecting`: the colimit with vertex `x`.
* `InfinityCat.exists_filteredGenerators`: the small set of generators.
* `InfinityCat.isPresentable_of_detecting`: `C` is presentable.
* `InfinityCat.isPresentableCategory_of_detecting`: the same, with filtered generation.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C] {κ : Cardinal.{w}}

omit [Quasicategory C] in
/-- The homotopy of an object of the slice over `x` is that of an edge. -/
theorem overObjects.homotopy_eq_snd_comp {x : C _⦋0⦌} (u : (overObjects (𝟙 C) x) _⦋0⦌) :
    snd _ _ ≫ CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
      (𝟙 _) ≫ overObjects.homotopy (SSet.yonedaEquiv.symm u) =
      overObjects.homotopy (SSet.yonedaEquiv.symm u) := by
  rw [← Category.assoc, comp_lift, Category.comp_id]
  refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
  exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)

/-- **Every object is the colimit of a small filtered model of the objects over it in a closed
detecting set.**  The model reaches each of them up to equivalence and has an edge wherever
the slice has one. -/
theorem exists_model_of_detecting (hκ : κ.IsRegular) (hfill : HasSmallFillers.{w} C)
    (hcolim : ∀ K : SSet.{u}, (∀ d, Small.{w} (K.obj d)) → HasColimitsOfShape K C)
    (S : Set (C _⦋0⦌)) [Small.{w} S] (hS : ∀ s ∈ S, SSet.IsCardinalCompact.{w} κ s)
    (hclosed : ∀ (N : SSet.{u}), HasCardinalLT (Σ n, N.nonDegenerate n) κ →
      ∀ p : N ⟶ C, (∀ k, p.app _ k ∈ S) →
        ∃ (h : N ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌), ι₀ ≫ h = p ∧ IsColimitCocone h x ∧ x ∈ S)
    (hdet : DetectsInvertible S) (x : C _⦋0⦌) :
    ∃ (J : (overObjects (𝟙 C) x).Subcomplex) (h : (J : SSet.{u}) ⊗ Δ[1] ⟶ C),
      (∀ d, Small.{w} (J.obj d)) ∧ SSet.IsCardinalFiltered.{w} κ (J : SSet.{u}) ∧
      (∀ j : (J : SSet.{u}) _⦋0⦌, (overObjects.base (𝟙 C) x).app _ j.1 ∈ S) ∧
      (∀ v, (overObjects.base (𝟙 C) x).app _ v ∈ S →
        ∃ (v' : (J : SSet.{u}) _⦋0⦌) (ε : Edge v v'.1), Nonempty ε.InvStruct) ∧
      (∀ i j : (J : SSet.{u}) _⦋0⦌, Edge i.1 j.1 → Nonempty (Edge i j)) ∧
      ι₀ ≫ h = J.ι ≫ overObjects.base (𝟙 C) x ∧ IsColimitCocone h x := by
  have hq := overObjects.liftsHomotopiesFromOne_base (𝟙 C) x
  have := overObjects.quasicategory (𝟙 C) x
  let R := overObjects (𝟙 C) x
  let q : R ⟶ C := overObjects.base (𝟙 C) x
  have sq : IsPullback q (pullback.snd (𝟙 C) (altSliceOver.forget (SSet.yonedaEquiv.symm x))) (𝟙 C)
      (altSliceOver.forget (SSet.yonedaEquiv.symm x)) := IsPullback.of_hasPullback _ _
  let P : Set (R _⦋0⦌) := {v | q.app _ v ∈ S}
  obtain ⟨S', _, hS'P, hrep⟩ := exists_small_representatives (F := 𝟙 C) hfill S x
  obtain ⟨J, hJP, hJ, hJfilt, hJS, hJedge, hext⟩ := exists_cardinalFiltered_model_vertices κ
    (hfill.overObjects hfill (𝟙 C) x) P S' hS'P hrep fun N hN p hp => by
      obtain ⟨h₀, x₀, hp₀, hh₀, hx₀⟩ := hclosed N hN (p ≫ q) hp
      obtain ⟨h, y, h0, hh, -, hy⟩ := exists_isColimitCocone_of_isPullback sq p hp₀ hh₀
        (by rw [Category.comp_id]; exact hh₀)
      exact ⟨h, y, h0, hh.1, (congrArg (· ∈ S) hy).mpr hx₀⟩
  have : ∀ d, Small.{w} ((J : SSet.{u}).obj d) := hJ
  obtain ⟨h₀, x₀, hp₀, hh₀⟩ := hcolim (J : SSet.{u}) hJ (J.ι ≫ q)
  obtain ⟨σ, u, hσ₀, hσ, hσq, hu⟩ := exists_isColimitCocone_of_isPullback sq J.ι hp₀ hh₀
    (by rw [Category.comp_id]; exact hh₀)
  obtain ⟨c, hc₀, hc₁, hcJ⟩ := hext u σ hσ₀ hσ.1
  -- the edge to `x` and its invertibility
  let e : Δ[1] ⟶ C := CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
    overObjects.homotopy (SSet.yonedaEquiv.symm u)
  have he : overObjects.homotopy (SSet.yonedaEquiv.symm u) = snd _ _ ≫ e :=
    (overObjects.homotopy_eq_snd_comp u).symm
  have he₀ : e.app _ (stdSimplex.obj₀Equiv.symm 0) = q.app _ u := by
    have h := congrArg (ι₀ ≫ ·) he
    simp only [overObjects.ι₀_homotopy, Category.comp_id, ι₀_snd_assoc, const_comp,
      yonedaEquiv_symm_zero] at h
    exact ((SSet.yonedaEquiv_const _).symm.trans
      ((congrArg SSet.yonedaEquiv h).symm.trans (SSet.yonedaEquiv_const _)))
  have he₁ : e.app _ (stdSimplex.obj₀Equiv.symm 1) = x := by
    have h := congrArg (ι₁ ≫ ·) he
    simp only [overObjects.ι₁_homotopy, ι₁_snd_assoc, const_comp] at h
    exact (SSet.yonedaEquiv_const _).symm.trans
      ((congrArg SSet.yonedaEquiv h).symm.trans (SSet.yonedaEquiv_const _))
  let E₀ := SSet.Edge.mk' (SSet.yonedaEquiv e)
  have hE₀ : SSet.yonedaEquiv.symm E₀.edge = e := Equiv.symm_apply_apply _ _
  have hsrc := SSet.Edge.yonedaEquiv_symm_app_zero E₀
  have htgt := SSet.Edge.yonedaEquiv_symm_app_one E₀
  rw [hE₀] at hsrc htgt
  let E : Edge x₀ x := E₀.ofEq (hsrc.symm.trans (he₀.trans hu)) (htgt.symm.trans he₁)
  have hE : IsInvertibleEdge E := hdet E fun s hs => by
    have hfill' : ∀ w, q.app _ w = s → ∀ (m : ℕ)
        (f : (∂Δ[m] : SSet.{u}) ⟶ altSliceOver (SSet.yonedaEquiv.symm u)),
        f ≫ altSliceOver.forget (SSet.yonedaEquiv.symm u) = SSet.const w →
          ∃ F : Δ[m] ⟶ altSliceOver (SSet.yonedaEquiv.symm u),
            ∂Δ[m].ι ≫ F = f ∧ F ≫ altSliceOver.forget (SSet.yonedaEquiv.symm u) = SSet.const w :=
      fun w hw m f hf => exists_filler_of_model hq hκ.aleph0_le hJP hJfilt hσ₀ hσ.1
        (by rw [hσq, hu]; exact hh₀) hc₀ hc₁ hcJ (show q.app _ w ∈ S from hw ▸ hs)
        (hS _ (hw ▸ hs)) f hf
    exact hE₀.symm ▸ solvesBoxes_of_spheres he₁ he hfill'
  obtain ⟨k, hk₀, hk₁, hk⟩ :=
    MapEdge.exists_cls_eq (MapEdge.cls h₀ hp₀ hh₀.choose ≫ constCls (J : SSet.{u}) E)
  refine ⟨J, k, hJ, hJfilt,
    fun j => ((vertex_mem_fullSubcomplex_iff (P := P) j.1).1 (hJP _ j.2) :), fun v hv => ?_, hJedge,
    hk₀, hh₀.of_cls_comp_constCls_eq hp₀ hh₀.choose hk₀ hk₁ E hE hk.symm⟩
  obtain ⟨v', ε, hv', hε⟩ := hrep v hv
  exact ⟨⟨v', hJS v' hv'⟩, ε, hε⟩

/-- **Every object is a filtered colimit of objects of a closed detecting set.** -/
theorem exists_isColimitCocone_of_detecting (hκ : κ.IsRegular) (hfill : HasSmallFillers.{w} C)
    (hcolim : ∀ K : SSet.{u}, (∀ d, Small.{w} (K.obj d)) → HasColimitsOfShape K C)
    (S : Set (C _⦋0⦌)) [Small.{w} S] (hS : ∀ s ∈ S, SSet.IsCardinalCompact.{w} κ s)
    (hclosed : ∀ (N : SSet.{u}), HasCardinalLT (Σ n, N.nonDegenerate n) κ →
      ∀ p : N ⟶ C, (∀ k, p.app _ k ∈ S) →
        ∃ (h : N ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌), ι₀ ≫ h = p ∧ IsColimitCocone h x ∧ x ∈ S)
    (hdet : DetectsInvertible S) (x : C _⦋0⦌) :
    ∃ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (h : K ⊗ Δ[1] ⟶ C),
      SSet.IsCardinalFiltered.{w} κ K ∧ IsColimitCocone h x ∧
        ∀ k : K _⦋0⦌, (ι₀ ≫ h).app _ k ∈ S := by
  obtain ⟨J, h, hJ, hJfilt, hJS, -, -, h₀, hh⟩ :=
    exists_model_of_detecting hκ hfill hcolim S hS hclosed hdet x
  exact ⟨(J : SSet.{u}), hJ, h, hJfilt, hh, fun j => h₀.symm ▸ hJS j⟩

/-- **Compact objects that detect invertible edges give filtered generators.**  A small set of
compact objects that detects invertible edges lies in a small set of compact objects, closed
under colimits of diagrams with fewer than `κ` cells, of which every object is a small
`κ`-filtered colimit. -/
theorem exists_filteredGenerators (hC : SSet.IsCocomplete.{w} C)
    (hloc : ∀ a b : C _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ homSpace C a b), SSet.IsWeakEquivalence f)
    (hκ : κ.IsRegular) (G₀ : Set (C _⦋0⦌)) [Small.{w} G₀]
    (hG₀ : ∀ g ∈ G₀, SSet.IsCardinalCompact.{w} κ g) (hdet : DetectsInvertible G₀) :
    ∃ G : Set (C _⦋0⦌), Small.{w} G ∧ G₀ ⊆ G ∧ (∀ g ∈ G, SSet.IsCardinalCompact.{w} κ g) ∧
      (∀ (N : SSet.{u}), HasCardinalLT (Σ n, N.nonDegenerate n) κ →
        ∀ p : N ⟶ C, (∀ k, p.app _ k ∈ G) →
          ∃ (h : N ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌), ι₀ ≫ h = p ∧ IsColimitCocone h x ∧ x ∈ G) ∧
      ∀ x : C _⦋0⦌, ∃ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (h : K ⊗ Δ[1] ⟶ C),
        SSet.IsCardinalFiltered.{w} κ K ∧ IsColimitCocone h x ∧
          ∀ k : K _⦋0⦌, (ι₀ ≫ h).app _ k ∈ G := by
  have hfill : HasSmallFillers.{w} C := hasSmallFillers_of_locallySmall hloc
  have hcolim : ∀ K : SSet.{u}, (∀ d, Small.{w} (K.obj d)) → HasColimitsOfShape K C :=
    fun K hK => hasColimitsOfShape_of_isCocomplete hC hK
  obtain ⟨G, hGsmall, hG, hGP, hclosed⟩ := exists_small_colimitClosed hκ hfill hcolim
    {g | SSet.IsCardinalCompact.{w} κ g} (fun N hN h x hh hk => hh.isCardinalCompact hκ hN hk)
    G₀ hG₀
  exact ⟨G, hGsmall, hG, hGP, hclosed, fun x => exists_isColimitCocone_of_detecting hκ hfill
    hcolim G hGP hclosed (fun a b e he => hdet e fun s hs => he s (hG hs)) x⟩

/-- **Detection gives presentability.**  A cocomplete, locally small quasicategory with a small
set of `κ`-compact objects that detects invertible edges is presentable. -/
theorem isPresentable_of_detecting (hC : SSet.IsCocomplete.{w} C)
    (hloc : ∀ a b : C _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ homSpace C a b), SSet.IsWeakEquivalence f)
    (hκ : κ.IsRegular) (G₀ : Set (C _⦋0⦌)) [Small.{w} G₀]
    (hG₀ : ∀ g ∈ G₀, SSet.IsCardinalCompact.{w} κ g) (hdet : DetectsInvertible G₀) :
    SSet.IsPresentable.{w} C := by
  obtain ⟨G, hGsmall, -, hG, -, hgen⟩ := exists_filteredGenerators hC hloc hκ G₀ hG₀ hdet
  refine ⟨inferInstance, hC, hloc, κ, G, hκ, hGsmall, hG, fun x => ?_⟩
  obtain ⟨K, hK, h, -, hh, hk⟩ := hgen x
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
  rw [← hc, ← ha] at hh
  exact ⟨K, hK, ι₀ ≫ h, c, hk, hh.sset, ha⟩

/-- **Detection gives filtered generation.**  A quasicategory with small colimits, small mapping
spaces and a small set of `κ`-compact objects that detects invertible edges is cocomplete and
accessible. -/
theorem isPresentableCategory_of_detecting (hC : HasSmallColimits.{w} C)
    (hloc : ∀ a b : C _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ homSpace C a b), SSet.IsWeakEquivalence f)
    (hκ : κ.IsRegular) (G₀ : Set (C _⦋0⦌)) [Small.{w} G₀]
    (hG₀ : ∀ g ∈ G₀, SSet.IsCardinalCompact.{w} κ g) (hdet : DetectsInvertible G₀) :
    IsPresentable.{w} C := by
  obtain ⟨G, hGsmall, -, hG, -, hgen⟩ :=
    exists_filteredGenerators hC hloc hκ G₀ hG₀ hdet
  refine ⟨hC, hloc, κ, G, hκ, hGsmall, hG, fun x => ?_⟩
  obtain ⟨K, hK, h, hf, hh, hk⟩ := hgen x
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
  rw [← hc, ← ha] at hh
  exact ⟨K, hK, ι₀ ≫ h, c, hf, hk, hh.sset, ha⟩

end InfinityCat
