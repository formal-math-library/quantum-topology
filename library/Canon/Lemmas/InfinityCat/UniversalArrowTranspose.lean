import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.FinalObjectsBijective
import Canon.Lemmas.InfinityCat.RelativeAdjoint.PrismExtension
import Canon.Lemmas.InfinityCat.UniversalArrowProducts

/-!
# Universal arrows and their transposes

Let `h : X ⟶ E` be a functor and `h (Γ y) ⟶ r y` a family of arrows that are final among the objects
over their targets.  Then families of arrows `h V ⟶ r y` come from families of arrows `V ⟶ Γ y`,
uniquely up to homotopy.  So an arrow `V ⟶ Γ d` is universal exactly when its transpose
`h V ⟶ r d` is.

## Main results

* `InfinityCat.arrowsFrom.exists_cls_comp_eq`, `InfinityCat.arrowsFrom.cls_eq_of_cls_comp_eq`:
  families of arrows factor through final arrows, uniquely.
* `InfinityCat.isUniversalArrow_iff_transpose`: universal arrows and their transposes.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

namespace arrowsFrom

variable {C D K : SSet.{u}} {F : C ⟶ D} {s : K ⟶ arrowsFrom F} {V R : K ⟶ C} {v r t : K ⟶ D}
  {ε : K ⊗ Δ[1] ⟶ D}

/-- A composite of two homotopies as a family of arrows out of the first one. -/
theorem exists_of_prism {e : K ⊗ Δ[1] ⟶ C} {σ : K ⊗ Δ[2] ⟶ D}
    (h₂ : K ◁ SSet.stdSimplex.δ 2 ≫ σ = e ≫ F) (h₀ : K ◁ SSet.stdSimplex.δ 0 ≫ σ = homotopy s)
    (e₁ : ι₁ ≫ e = s ≫ base F) :
    ∃ L : K ⊗ Δ[1] ⟶ arrowsFrom F, L ≫ base F = e ∧ L ≫ π F = fst _ _ ≫ s ≫ π F ∧
      homotopy (ι₀ ≫ L) = K ◁ SSet.stdSimplex.δ 1 ≫ σ ∧ ι₁ ≫ L = s := by
  let H : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ D := (α_ K Δ[1] Δ[1]).hom ≫ K ◁ overObjects.collapse ≫ σ
  have H₀ : ι₀ ≫ H = e ≫ F := by
    rw [← h₂]
    ext ⟨⟨q⟩⟩ ⟨x, t⟩
    refine congrArg (fun z => σ.app _ (x, z)) (SSet.stdSimplex.ext _ _ fun l => ?_)
    exact (by decide : ∀ t : Fin 2, (if (0 : Fin 2) = 0 then (if t = 0 then (0 : Fin 3) else 1)
      else 2) = (2 : Fin 3).succAbove t) (t l)
  have H₁ : (ι₁ ▷ Δ[1]) ≫ H = homotopy s := by
    rw [← h₀]
    ext ⟨⟨q⟩⟩ ⟨x, t⟩
    refine congrArg (fun z => σ.app _ (x, z)) (SSet.stdSimplex.ext _ _ fun l => ?_)
    exact (by decide : ∀ t : Fin 2, (if t = 0 then (if (1 : Fin 2) = 0 then (0 : Fin 3) else 1)
      else 2) = (0 : Fin 3).succAbove t) (t l)
  refine ⟨mk e H H₀, mk_base _ _ _, ?_, ?_, hom_ext ?_ ?_⟩
  · rw [← ι₁_homotopy, homotopy_mk, ← ι₁_homotopy, ← h₀]
    ext ⟨⟨q⟩⟩ ⟨x, t⟩
    refine congrArg (fun z => σ.app _ (x, z)) (SSet.stdSimplex.ext _ _ fun l => ?_)
    rfl
  · rw [homotopy_comp, homotopy_mk]
    ext ⟨⟨q⟩⟩ ⟨x, t⟩
    refine congrArg (fun z => σ.app _ (x, z)) (SSet.stdSimplex.ext _ _ fun l => ?_)
    exact (by decide : ∀ t : Fin 2, (if t = 0 then (if (0 : Fin 2) = 0 then (0 : Fin 3) else 1)
      else 2) = (1 : Fin 3).succAbove t) (t l)
  · rw [Category.assoc, mk_base, e₁]
  · rw [homotopy_comp, homotopy_mk, H₁]

variable [Quasicategory D] (hs : ∀ x, IsFinalOver (π F) (s.app _ x)) (hv : V ≫ F = v)
  (hR : s ≫ base F = R) (hr : R ≫ F = r) (ht : s ≫ π F = t) (hε : homotopy s = ε)

include hs hv hR hr ht hε

/-- Families of arrows to the targets of final arrows factor through them. -/
theorem exists_cls_comp_eq (ε₀ : ι₀ ≫ ε = r) (ε₁ : ι₁ ≫ ε = t) {w : K ⊗ Δ[1] ⟶ D}
    (w₀ : ι₀ ≫ w = v) (w₁ : ι₁ ≫ w = t) :
    ∃ (g : K ⊗ Δ[1] ⟶ C) (_ : ι₀ ≫ g = V) (_ : ι₁ ≫ g = R) (g₀ : ι₀ ≫ g ≫ F = v)
      (g₁ : ι₁ ≫ g ≫ F = r), MapEdge.cls (g ≫ F) g₀ g₁ ≫ MapEdge.cls ε ε₀ ε₁ =
        MapEdge.cls w w₀ w₁ := by
  subst hv hR hr ht hε
  obtain ⟨l, l₀, l₁, hl⟩ := exists_homotopy_of_isFinalOver (mk V w w₀) s (fst K Δ[1] ≫ s ≫ π F)
    ((ι₀_fst_assoc _ _).trans (w₁.symm.trans ((congrArg (ι₁ ≫ ·) (homotopy_mk V w w₀).symm).trans
      (ι₁_homotopy _)))) (ι₁_fst_assoc _ _) hs
  have g₀ : ι₀ ≫ l ≫ base F = V := by rw [← Category.assoc, l₀, mk_base]
  have g₁ : ι₁ ≫ l ≫ base F = s ≫ base F := by rw [← Category.assoc, l₁]
  have g₀' : ι₀ ≫ (l ≫ base F) ≫ F = V ≫ F := by rw [← Category.assoc, g₀]
  have g₁' : ι₁ ≫ (l ≫ base F) ≫ F = (s ≫ base F) ≫ F := by rw [← Category.assoc, g₁]
  refine ⟨l ≫ base F, g₀, g₁, g₀', g₁', ?_⟩
  have h := MapEdge.cls_square (homotopy l) ((l ≫ base F) ≫ F) (homotopy s) w
    (fst K Δ[1] ≫ s ≫ π F) g₀' g₁' ε₀ ε₁ w₀ w₁ (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _)
    (ι₀_homotopy l) (by rw [← homotopy_comp, l₁]) (by rw [← homotopy_comp, l₀, homotopy_mk])
    ((ι₁_homotopy l).trans hl)
  rw [MapEdge.cls_fst, Category.comp_id] at h
  exact h

/-- Factorisations through final arrows are unique. -/
theorem cls_eq_of_cls_comp_eq [Quasicategory C] (ε₀ : ι₀ ≫ ε = r) (ε₁ : ι₁ ≫ ε = t)
    {g g' : K ⊗ Δ[1] ⟶ C} (g₀ : ι₀ ≫ g = V) (g₁ : ι₁ ≫ g = R) (g₀' : ι₀ ≫ g' = V)
    (g₁' : ι₁ ≫ g' = R) (a₀ : ι₀ ≫ g ≫ F = v) (a₁ : ι₁ ≫ g ≫ F = r) (a₀' : ι₀ ≫ g' ≫ F = v)
    (a₁' : ι₁ ≫ g' ≫ F = r) (h : MapEdge.cls (g ≫ F) a₀ a₁ ≫ MapEdge.cls ε ε₀ ε₁ =
      MapEdge.cls (g' ≫ F) a₀' a₁' ≫ MapEdge.cls ε ε₀ ε₁) :
    MapEdge.cls g g₀ g₁ = MapEdge.cls g' g₀' g₁' := by
  subst hv hR hr ht hε
  obtain ⟨w, w₀, w₁, hw⟩ := MapEdge.exists_cls_eq
    (MapEdge.cls (g ≫ F) a₀ a₁ ≫ MapEdge.cls (homotopy s) ε₀ ε₁)
  obtain ⟨σ, σ₂, σ₀, σ₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hw.symm
  obtain ⟨σ', σ₂', σ₀', σ₁'⟩ :=
    (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 (h.symm.trans hw.symm)
  obtain ⟨L, hL, hLπ, hL₀, hL₁⟩ := exists_of_prism σ₂ σ₀ g₁
  obtain ⟨L', hL', hLπ', hL₀', hL₁'⟩ := exists_of_prism σ₂' σ₀' g₁'
  obtain ⟨T, T₂, T₀, T₁, -⟩ := exists_prism_of_isFinalOver (fst _ _ ≫ s) L' L
    (fst _ _ ≫ s ≫ π F) (by rw [ι₁_fst_assoc, hL₁']) (by rw [ι₀_fst_assoc, hL₁])
    (hom_ext (by rw [Category.assoc, Category.assoc, hL, hL', g₀, g₀'])
      (by rw [hL₀, hL₀', σ₁, σ₁']))
    (by rw [whiskerLeft_fst_assoc, Category.assoc]) (by rw [whiskerLeft_fst_assoc, hLπ'])
    (by rw [whiskerLeft_fst_assoc, hLπ]) fun k => by rw [ι₁_fst_assoc]; exact hs k
  have := (MapEdge.cls_comp_cls_iff g (fst _ _ ≫ s ≫ base F) g' g₀ g₁ (ι₀_fst_assoc _ _)
    (ι₁_fst_assoc _ _) g₀' g₁').2 ⟨T ≫ base F, by rw [← Category.assoc, T₂, hL],
      by rw [← Category.assoc, T₀, Category.assoc], by rw [← Category.assoc, T₁, hL']⟩
  rwa [MapEdge.cls_fst, Category.comp_id] at this

end arrowsFrom

open MapSpace

/-- An arrow is universal when families of arrows to values of `G` factor through it, uniquely. -/
theorem isUniversalArrow_of_families {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    {G : D ⟶ C} {c : C _⦋0⦌} {d : D _⦋0⦌} {e : Edge c (G.app _ d)}
    (h : ∀ (y : D _⦋0⦌) (M : SSet.{u}) (b : M ⟶ SSet.mapSpace C c (G.app _ y)),
      ∃ a : M ⟶ SSet.mapSpace D d y, edgeCls e M ≫ imageCls G a = MapSpace.cls b)
    (h' : ∀ (y : D _⦋0⦌) (M : SSet.{u}) (a a' : M ⟶ SSet.mapSpace D d y),
      edgeCls e M ≫ imageCls G a = edgeCls e M ≫ imageCls G a' →
        MapSpace.cls a = MapSpace.cls a') : IsUniversalArrow G e := by
  intro y
  obtain ⟨φ, hφ⟩ := exists_isComparisonMap (G := G) e y
  have key : ∀ {M : SSet.{u}} (a : M ⟶ SSet.mapSpace D d y),
      edgeCls e M ≫ imageCls G a = MapSpace.cls (a ≫ φ) := fun a =>
    MapEdge.cls_comp_cls_restrict ((isComparisonMap_iff φ).1 hφ) a
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (whiskerRight_snd _ _)))
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
        ((MapSpace.family_comp a (𝟙 _)).symm.trans
          (congrArg MapSpace.family (Category.comp_id a)))))
      (MapSpace.family_comp a φ).symm _ _ _ _ _ _
  obtain ⟨g, hg⟩ := h y _ (𝟙 _)
  rw [key] at hg
  refine ⟨φ, hφ, (isHomotopyEquivalence_iff φ).2 ⟨g, h' y _ _ _ ?_, hg⟩⟩
  rw [key, key, Category.assoc]
  exact (comp_cls_eq hg φ).trans (by rw [Category.comp_id, Category.id_comp])

section

variable {X C E : SSet.{u}} [Quasicategory X] [Quasicategory C] [Quasicategory E] {h : X ⟶ E}
  {r : C ⟶ E} {Γ : C ⟶ X} {s : C ⟶ arrowsFrom h} {ε : C ⊗ Δ[1] ⟶ E}
  (hs : ∀ y, IsFinalOver (arrowsFrom.π h) (s.app _ y)) (hΓ : s ≫ arrowsFrom.base h = Γ)
  (hr : s ≫ arrowsFrom.π h = r) (hε : arrowsFrom.homotopy s = ε) (ε₀ : ι₀ ≫ ε = Γ ≫ h)
  (ε₁ : ι₁ ≫ ε = r)

include hs hΓ hr hε

/-- **Universal arrows of values of a right adjoint.**  Let `Γ y` with `h (Γ y) ⟶ r y` be final
among the objects over `r y`.  An arrow `V ⟶ Γ d` is universal exactly when its transpose
`h V ⟶ r d` is. -/
theorem isUniversalArrow_iff_transpose {V : X _⦋0⦌} {d : C _⦋0⦌} {u : Edge V (Γ.app _ d)}
    {e : Edge (h.app _ V) (r.app _ d)}
    (st : Edge.CompStruct (u.map h) (MapEdge.component ε ε₀ ε₁ d) e) :
    IsUniversalArrow Γ u ↔ IsUniversalArrow r e := by
  let a (y : C _⦋0⦌) : Edge (h.app _ (Γ.app _ y)) (r.app _ y) := MapEdge.component ε ε₀ ε₁ y
  -- transposition of families of arrows
  have surj (y : C _⦋0⦌) (M : SSet.{u}) (b : M ⟶ SSet.mapSpace E (h.app _ V) (r.app _ y)) :
      ∃ γ : M ⟶ SSet.mapSpace X V (Γ.app _ y),
        imageCls h γ ≫ edgeCls (a y) M = MapSpace.cls b := by
    obtain ⟨g, g₀, g₁, g₀', g₁', hg⟩ := arrowsFrom.exists_cls_comp_eq (s := SSet.const y ≫ s)
      (V := SSet.const V) (R := SSet.const (Γ.app _ y)) (v := SSet.const (h.app _ V))
      (r := SSet.const (h.app _ (Γ.app _ y))) (t := SSet.const (r.app _ y))
      (ε := snd M Δ[1] ≫ SSet.yonedaEquiv.symm (a y).edge) (fun _ => hs _) (const_comp _ _)
      (by rw [Category.assoc, hΓ, const_comp]) (const_comp _ _)
      (by rw [Category.assoc, hr, const_comp])
      (by rw [arrowsFrom.homotopy_comp, hε]; exact (Adjunction.snd_component M ε y).symm)
      (ι₀_snd_edge _ _) (ι₁_snd_edge _ _) (MapSpace.ι₀_family b) (MapSpace.ι₁_family b)
    obtain ⟨γ, rfl⟩ := exists_family_eq g g₀ g₁
    exact ⟨γ, hg⟩
  have inj (y : C _⦋0⦌) (M : SSet.{u}) (γ γ' : M ⟶ SSet.mapSpace X V (Γ.app _ y))
      (hγ : imageCls h γ ≫ edgeCls (a y) M = imageCls h γ' ≫ edgeCls (a y) M) :
      MapSpace.cls γ = MapSpace.cls γ' :=
    arrowsFrom.cls_eq_of_cls_comp_eq (s := SSet.const y ≫ s)
      (V := SSet.const V) (R := SSet.const (Γ.app _ y)) (v := SSet.const (h.app _ V))
      (r := SSet.const (h.app _ (Γ.app _ y))) (t := SSet.const (r.app _ y))
      (ε := snd M Δ[1] ≫ SSet.yonedaEquiv.symm (a y).edge) (fun _ => hs _) (const_comp _ _)
      (by rw [Category.assoc, hΓ, const_comp]) (const_comp _ _)
      (by rw [Category.assoc, hr, const_comp])
      (by rw [arrowsFrom.homotopy_comp, hε]; exact (Adjunction.snd_component M ε y).symm)
      _ _ _ _ _ _ _ _ _ _ hγ
  -- the transpose of a composite
  have key (y : C _⦋0⦌) (M : SSet.{u}) (α : M ⟶ SSet.mapSpace C d y)
      (γ : M ⟶ SSet.mapSpace X V (Γ.app _ y))
      (hγ : edgeCls u M ≫ imageCls Γ α = MapSpace.cls γ) :
      edgeCls e M ≫ imageCls r α = imageCls h γ ≫ edgeCls (a y) M := by
    have k₁ : edgeCls (u.map h) M ≫ edgeCls (a d) M = edgeCls e M := constCls_comp st
    have k₂ : imageCls (Γ ≫ h) α ≫ edgeCls (a y) M = edgeCls (a d) M ≫ imageCls r α :=
      MapEdge.cls_square ((family α ▷ Δ[1]) ≫ ε) _ _ _ _ _ _ _ _ _ _ _ _
        (by rw [ι₀_comp_assoc, ε₀])
        (by
          rw [← comp_whiskerRight_assoc, ι₁_family]
          exact (Adjunction.snd_component M ε y).symm)
        (by
          rw [← comp_whiskerRight_assoc, ι₀_family]
          exact (Adjunction.snd_component M ε d).symm)
        (by rw [ι₁_comp_assoc, ε₁])
    have k₃ : edgeCls (u.map h) M ≫ imageCls (Γ ≫ h) α = imageCls h γ :=
      MapEdge.cls_comp_cls_map hγ h
        (by rw [Category.assoc, SSet.yonedaEquiv_symm_comp]; rfl)
        (Category.assoc _ _ _) rfl _ _ _ _ _ _
    exact (congrArg (· ≫ imageCls r α) k₁.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (edgeCls (u.map h) M ≫ ·) k₂.symm).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ edgeCls (a y) M) k₃))))
  have family_of (y : C _⦋0⦌) (M : SSet.{u}) (α : M ⟶ SSet.mapSpace C d y) :
      ∃ γ : M ⟶ SSet.mapSpace X V (Γ.app _ y), edgeCls u M ≫ imageCls Γ α = MapSpace.cls γ := by
    obtain ⟨g, g₀, g₁, hg⟩ := MapEdge.exists_cls_eq (edgeCls u M ≫ imageCls Γ α)
    obtain ⟨γ, rfl⟩ := exists_family_eq g g₀ g₁
    exact ⟨γ, hg.symm⟩
  refine ⟨fun hu => isUniversalArrow_of_families (fun y M b => ?_) fun y M α α' hα => ?_,
    fun he => isUniversalArrow_of_families (fun y M b => ?_) fun y M α α' hα => ?_⟩
  · obtain ⟨γ, hγ⟩ := surj y M b
    obtain ⟨α, hα⟩ := (hu.exists_transport M y).2 (MapSpace.cls γ)
    exact ⟨α, (key y M α γ hα).trans hγ⟩
  · obtain ⟨γ, hγ⟩ := family_of y M α
    obtain ⟨γ', hγ'⟩ := family_of y M α'
    have := inj y M γ γ' ((key y M α γ hγ).symm.trans (hα.trans (key y M α' γ' hγ')))
    exact ((hu.exists_transport M y).1 α α').1 (hγ.trans (this.trans hγ'.symm))
  · obtain ⟨α, hα⟩ := (he.exists_transport M y).2 (imageCls h b ≫ edgeCls (a y) M)
    obtain ⟨γ, hγ⟩ := family_of y M α
    exact ⟨α, hγ.trans (inj y M γ b ((key y M α γ hγ).symm.trans hα))⟩
  · obtain ⟨γ, hγ⟩ := family_of y M α
    exact ((he.exists_transport M y).1 α α').1
      ((key y M α γ hγ).trans (key y M α' γ (hα.symm.trans hγ)).symm)

end

end InfinityCat

end
