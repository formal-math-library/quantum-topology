import Canon.Lemmas.FurtherTheory.FunctorBar.Cylinder
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.RelativeNerveConeAdjoint
import Canon.Lemmas.InfinityCat.SelfTensored

/-!
# CoCartesian edges of a mapping cylinder

Over the edge of the interval, the coCartesian edges of the mapping cylinder of `r : M ⟶ A` are the
invertible edges of `M`, with their end replaced by its image in `A`.  So the families of such edges
that end in `A` are trivially fibred over `M`, whatever `r` is.

## Main results

* `FurtherTheory.MappingCylinder.isCoCartesianEdge_top_iff`: an edge of `M × Δ[1]` is coCartesian in
  the mapping cylinder if and only if it is so in `M × Δ[1]`.
* `FurtherTheory.MappingCylinder.exists_trivialFibration`: the families of coCartesian edges that
  end in `A` are trivially fibred over `M`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat MonoidalClosed

namespace FurtherTheory.MappingCylinder

variable {A M X : SSet.{u}} (r : M ⟶ A)

/-- The edge of the interval. -/
abbrev unit : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

section Edges

/-- If the first edge of a horn over the interval lies over the edge of the interval, then the first
vertex of the horn lies over `0`. -/
theorem map_zero_of_edge {n : ℕ} {ρ : ⦋n + 2⦌ ⟶ ⦋1⦌} {Y : SSet.{u}} {p : Y ⟶ Δ[1]}
    {σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ Y} (h : σ₀ ≫ p = Λ[n + 2, 0].ι ≫ SSet.stdSimplex.map ρ)
    (he : p.app _ (σ₀.app _ (hornInitialEdge n)) = unit) : ρ.toOrderHom 0 = 0 := by
  have h₁ : p.app _ (σ₀.app _ (hornInitialEdge n)) =
      (SSet.stdSimplex.map ρ).app _ (hornInitialEdge.{u} n).1 :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h _) (hornInitialEdge n)
  rw [he] at h₁
  exact (congrArg (fun y : (Δ[1] : SSet.{u}) _⦋1⦌ => y 0) h₁).symm

/-- An edge of `M × Δ[1]` over the edge of the interval is coCartesian in the mapping cylinder if
and only if it is so in `M × Δ[1]`. -/
theorem isCoCartesianEdge_top_iff {e : (M ⊗ Δ[1] : SSet.{u}) _⦋1⦌} (he : e.2 = unit) :
    IsCoCartesianEdge (toInterval r) ((top r).app _ e) ↔ IsCoCartesianEdge (snd M Δ[1]) e := by
  constructor
  · intro h n σ₀ τ hσ h01
    obtain ⟨ρ, rfl⟩ := SSet.stdSimplex.map_surjective τ
    have hρ := map_zero_of_edge (p := snd M Δ[1]) hσ ((congrArg _ h01).trans he)
    obtain ⟨σ, hσ₁, hσ₂⟩ := h n (σ₀ ≫ top r) (SSet.stdSimplex.map ρ)
      (by rw [Category.assoc, top_toInterval, hσ]) (congrArg ((top r).app _) h01)
    obtain ⟨H, hH⟩ := exists_lift r (apexSimplex ρ hρ) σ hσ₂
    refine ⟨lift H (SSet.stdSimplex.map ρ), ?_, lift_snd _ _⟩
    apply CartesianMonoidalCategory.hom_ext
    · refine hom_ext r (apexHorn ρ hρ) ?_
      rw [Category.assoc, lift_fst, ← comp_lift_assoc, hH, hσ₁]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst]
      · rw [lift_snd, hσ]
    · rw [Category.assoc, lift_snd, hσ]
  · intro h n σ₀ τ hσ h01
    obtain ⟨ρ, rfl⟩ := SSet.stdSimplex.map_surjective τ
    have hρ := map_zero_of_edge hσ
      ((congrArg _ h01).trans ((toInterval_ofProd r e).trans he))
    obtain ⟨H, hH⟩ := exists_lift r (apexHorn ρ hρ) σ₀ hσ
    let κ : (Λ[n + 2, 0] : SSet.{u}) ⟶ Δ[1] := Λ[n + 2, 0].ι ≫ SSet.stdSimplex.map ρ
    have h₁ : first ((lift H κ).app _ (hornInitialEdge n)).2 = 0 := hρ
    have h₂ : ofProd r ((lift H κ).app _ (hornInitialEdge n)) = ofProd r e := by
      change (lift H κ ≫ top r).app _ (hornInitialEdge n) = _
      rw [hH, h01]
      rfl
    obtain ⟨σ, hσ₁, hσ₂⟩ := h n (lift H κ) (SSet.stdSimplex.map ρ) (lift_snd _ _)
      (ofProd_injective r h₁ (by rw [he]; rfl) h₂)
    exact ⟨σ ≫ top r, by rw [reassoc_of% hσ₁, hH], by rw [Category.assoc, top_toInterval, hσ₂]⟩

/-- If the edge of the interval is coCartesian over `X`, then the coCartesian edges over it are the
same over the interval and over `X`. -/
theorem isCoCartesianEdge_comp_iff {Y : SSet.{u}} {p : Y ⟶ Δ[1]} {d : Y _⦋1⦌}
    (hd : p.app _ d = unit) (ε : Δ[1] ⟶ X) [Mono ε] (hε : IsCoCartesianEdge ε unit) :
    IsCoCartesianEdge (p ≫ ε) d ↔ IsCoCartesianEdge p d := by
  constructor
  · intro h n σ₀ τ hσ h01
    obtain ⟨σ, h₁, h₂⟩ := h n σ₀ (τ ≫ ε) (by rw [reassoc_of% hσ]) h01
    exact ⟨σ, h₁, (cancel_mono ε).1 ((Category.assoc _ _ _).trans h₂)⟩
  · intro h n σ₀ τ hσ h01
    obtain ⟨τ', h₁, rfl⟩ := hε n (σ₀ ≫ p) τ ((Category.assoc _ _ _).trans hσ)
      ((congrArg (p.app _) h01).trans hd)
    obtain ⟨σ, h₂, h₃⟩ := h n σ₀ τ' h₁.symm h01
    exact ⟨σ, h₂, by rw [← Category.assoc, h₃]⟩

/-- A map out of the interval with distinct ends is a monomorphism. -/
theorem mono_of_ends (f : X _⦋1⦌) (h : X.δ 1 f ≠ X.δ 0 f) :
    Mono (yonedaEquiv.symm f : Δ[1] ⟶ X) := by
  have hv (i : Fin 2) : X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op f =
      if i = 0 then X.δ 1 f else X.δ 0 f := by
    fin_cases i
    · exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => X.map φ.op f)
        (by ext i : 3; fin_cases i; rfl : _ = SimplexCategory.δ (1 : Fin 2))
    · exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => X.map φ.op f)
        (by ext i : 3; fin_cases i; rfl : _ = SimplexCategory.δ (0 : Fin 2))
  refine (NatTrans.mono_iff_mono_app _).2 fun ⟨n⟩ => (mono_iff_injective _).2 fun φ ψ e => ?_
  refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun i => ?_)))
  have hφ (φ : (Δ[1] : SSet.{u}).obj (op n)) :
      X.map (SimplexCategory.const ⦋0⦌ n i).op ((yonedaEquiv.symm f).app _ φ) =
        if (stdSimplex.objEquiv φ).toOrderHom i = 0 then X.δ 1 f else X.δ 0 f :=
    (Functor.map_comp_apply X _ _ f).symm.trans
      (hv ((stdSimplex.objEquiv φ).toOrderHom i))
  have h' := (hφ φ).symm.trans ((congrArg _ e).trans (hφ ψ))
  split_ifs at h' with h₁ h₂ h₂
  · exact h₁.trans h₂.symm
  · exact absurd h' h
  · exact absurd h'.symm h
  · exact (Fin.eq_one_of_ne_zero _ h₁).trans (Fin.eq_one_of_ne_zero _ h₂).symm

end Edges

section Families

/-- The families of invertible edges of `M`, as families of edges of the mapping cylinder. -/
noncomputable def edges :
    (invertibleArrows M : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj (cylinder r) :=
  curry (lift (uncurry (invertibleArrows M).ι) (fst _ _) ≫ top r)

/-- The ends of these edges are the images in `A` of the ends of the invertible edges. -/
theorem edges_arrowEnd_one :
    edges r ≫ arrowEnd _ 1 = invertibleArrows.ev M 1 ≫ r ≫ bottom r := by
  rw [edges, curry_arrowEnd, comp_lift_assoc, InfinityCat.lift_const_uncurry, lift_fst, ← ι₁_top]
  change _ = ((invertibleArrows M).ι ≫ arrowEnd M 1) ≫ lift (𝟙 _) (SSet.const _) ≫ top r
  rw [comp_lift_assoc, Category.comp_id, comp_const]

/-- The edge of the mapping cylinder of an invertible edge of `M`. -/
theorem ihomEdge_edges (j : (invertibleArrows M : SSet.{u}) _⦋0⦌) :
    ihomEdge ((edges r).app _ j) = (top r).app _ (ihomEdge j.1, unit) := by
  rw [ihomEdge_app, edges, uncurry_curry, ← Category.assoc, SSet.yonedaEquiv_comp, comp_lift,
    lift_fst]
  refine congrArg ((top r).app _) (Prod.ext ?_ rfl)
  exact (ihomEdge_app (invertibleArrows M).ι j).symm

/-- The family of edges of the mapping cylinder of a family of invertible edges, as a map out of a
cylinder. -/
theorem uncurry_comp_edges {K : SSet.{u}} (y : K ⟶ (invertibleArrows M : SSet.{u})) :
    (β_ K Δ[1]).hom ≫ uncurry (y ≫ edges r) =
      lift ((β_ K Δ[1]).hom ≫ uncurry (y ≫ (invertibleArrows M).ι)) (snd _ _) ≫ top r := by
  rw [uncurry_natural_left, edges, uncurry_curry, uncurry_natural_left, ← Category.assoc,
    ← Category.assoc]
  congr 1

/-- Families of invertible edges are determined by their images in the mapping cylinder. -/
theorem edges_injective {n : ℕ} {y y' : Δ[n] ⟶ (invertibleArrows M : SSet.{u})}
    (h : y ≫ edges r = y' ≫ edges r) : y = y' := by
  have h' := hom_ext r (apexProd n) ((uncurry_comp_edges r y).symm.trans
    ((congrArg (fun g => (β_ _ _).hom ≫ uncurry g) h).trans (uncurry_comp_edges r y')))
  exact (cancel_mono (invertibleArrows M).ι).1 (uncurry_injective ((cancel_epi _).1 h'))

/-- A family of coCartesian edges of the mapping cylinder over the edge of the interval comes from
invertible edges of `M`. -/
theorem exists_comp_edges [Quasicategory M] {n : ℕ}
    (g : Δ[n] ⟶ (ihom (Δ[1] : SSet.{u})).obj (cylinder r))
    (h : uncurry g ≫ toInterval r = fst _ _)
    (hc : ∀ k : (Δ[n] : SSet.{u}) _⦋0⦌, IsCoCartesianEdge (toInterval r) (ihomEdge (g.app _ k))) :
    ∃ y : Δ[n] ⟶ (invertibleArrows M : SSet.{u}), y ≫ edges r = g := by
  obtain ⟨H, hH⟩ := exists_lift r (apexProd n) ((β_ _ _).hom ≫ uncurry g)
    (by rw [Category.assoc, h, CartesianMonoidalCategory.braiding_hom_fst])
  have hi : IsInvertibleTransformation H := fun k => by
    have e : ihomEdge (g.app _ k) =
        (top r).app _ (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H), unit) := by
      have e' : lift (𝟙 Δ[1]) (SSet.const k) ≫ uncurry g =
          lift (SSet.const k) (𝟙 Δ[1]) ≫ lift H (snd _ _) ≫ top r := by
        rw [hH, ← Category.assoc]
        congr 1
      rw [ihomEdge_app, e', ← Category.assoc, SSet.yonedaEquiv_comp, comp_lift, lift_snd]
      rfl
    obtain ⟨I⟩ := isInvertibleEdge_fst_of_isCoCartesianEdge ((isCoCartesianEdge_top_iff r
      (e := (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H), unit)) rfl).1 (e ▸ hc k))
    let J : (Edge.mk' (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H))).InvStruct := I.ofEq rfl
    exact ⟨J.inv, J.inv, ⟨J.homInvId⟩, ⟨J.invHomId⟩⟩
  refine ⟨invertibleArrows.ofCylinder H hi, uncurry_injective ((cancel_epi (β_ _ _).hom).1 ?_)⟩
  rw [uncurry_comp_edges, invertibleArrows.uncurry_ofCylinder, hH]

/-- A map of simplicial sets through which every simplex factors in exactly one way is an
isomorphism. -/
theorem isIso_of_existsUnique {Y Z : SSet.{u}} (s : Y ⟶ Z)
    (h : ∀ (n : ℕ) (x : Δ[n] ⟶ Z), ∃! y : Δ[n] ⟶ Y, y ≫ s = x) : IsIso s := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨n⟩
  rw [isIso_iff_bijective]
  constructor
  · intro a b hab
    obtain ⟨y, -, hy⟩ := h n.len (yonedaEquiv.symm (s.app _ a))
    refine yonedaEquiv.symm.injective ((hy _ ?_).trans (hy _ ?_).symm)
    · exact yonedaEquiv_symm_comp a s
    · exact (yonedaEquiv_symm_comp b s).trans (congrArg yonedaEquiv.symm hab.symm)
  · intro b
    obtain ⟨y, hy, -⟩ := h n.len (yonedaEquiv.symm b)
    exact ⟨yonedaEquiv y, (SSet.yonedaEquiv_comp y s).symm.trans
      ((congrArg yonedaEquiv hy).trans (Equiv.apply_symm_apply _ _))⟩

/-- A constant family of edges, as a map out of a product with the interval. -/
theorem uncurry_const {K : SSet.{u}} (v : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) :
    uncurry (SSet.const v : K ⟶ _) = fst _ _ ≫ yonedaEquiv.symm (ihomEdge v) := by
  rw [ihomEdge, Equiv.symm_apply_apply, uncurry_eq, ← Category.assoc]
  congr 1

/-- Let the interval, and so the mapping cylinder of `r : M ⟶ A`, lie over an edge of `X` for which
the edge of the interval is coCartesian.  Let `T` be the coCartesian edges of the mapping cylinder
over the edges `μ` of `X`, one for each end, where `μ` has the given edge at its end.  Then the
edges in `T` that end in `A` are trivially fibred over `M`, with `r` as their end. -/
theorem exists_trivialFibration [Quasicategory M] {f : X _⦋1⦌} (hf : X.δ 1 f ≠ X.δ 0 f)
    (hε : IsCoCartesianEdge (yonedaEquiv.symm f) unit)
    {μ : X ⟶ (ihom (Δ[1] : SSet.{u})).obj X} (hμ : ihomEdge (μ.app _ (X.δ 0 f)) = f)
    {q : cylinder r ⟶ X} (hq : toInterval r ≫ yonedaEquiv.symm f = q)
    {T : ((ihom (Δ[1] : SSet.{u})).obj (cylinder r)).Subcomplex}
    (hT : ∀ {Y : SSet.{u}} (k : Y ⟶ (ihom (Δ[1] : SSet.{u})).obj (cylinder r)),
      Subcomplex.range k ≤ T ↔
        k ≫ (ihom (Δ[1] : SSet.{u})).map q = (k ≫ arrowEnd _ 1 ≫ q) ≫ μ ∧
          ∀ y : Y _⦋0⦌, IsCoCartesianEdge q (ihomEdge (k.app _ y))) :
    ∃ w : pullback (bottom r) (T.ι ≫ arrowEnd _ 1) ⟶ M,
      trivialFibrations w ∧ w ≫ r = pullback.fst _ _ := by
  have := mono_of_ends f hf
  have hbq : bottom r ≫ q = SSet.const (X.δ 0 f) := by
    rw [← hq, ← Category.assoc, bottom_toInterval, const_comp]
    congr 1
    exact congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => X.map φ.op f)
      (by ext i : 3; fin_cases i; rfl : _ = SimplexCategory.δ (0 : Fin 2))
  have hbase {Y : SSet.{u}} (k : Y ⟶ (ihom (Δ[1] : SSet.{u})).obj (cylinder r)) (a : Y ⟶ A)
      (ha : a ≫ bottom r = k ≫ arrowEnd _ 1) :
      k ≫ (ihom (Δ[1] : SSet.{u})).map q = (k ≫ arrowEnd _ 1 ≫ q) ≫ μ ↔
        uncurry k ≫ toInterval r = fst _ _ := by
    have e : k ≫ arrowEnd _ 1 ≫ q = SSet.const (X.δ 0 f) := by
      rw [← Category.assoc, ← ha, Category.assoc, hbq, comp_const]
    rw [e, const_comp, ← uncurry_injective.eq_iff, uncurry_natural_right, uncurry_const, hμ, ← hq,
      ← Category.assoc, cancel_mono]
  have hcc {d : (cylinder r) _⦋1⦌} (hd : (toInterval r).app _ d = unit) :
      IsCoCartesianEdge q d ↔ IsCoCartesianEdge (toInterval r) d := by
    rw [← hq]
    exact isCoCartesianEdge_comp_iff hd _ hε
  have hedges : Subcomplex.range (edges r) ≤ T := by
    refine (hT _).2 ⟨(hbase _ (invertibleArrows.ev M 1 ≫ r) ?_).2 ?_, fun j => ?_⟩
    · rw [edges_arrowEnd_one, Category.assoc]
    · rw [edges, uncurry_curry, Category.assoc, top_toInterval, lift_snd]
    · rw [ihomEdge_edges]
      refine (hcc (toInterval_ofProd r (ihomEdge j.1, unit))).2 ((isCoCartesianEdge_top_iff r
        (e := (ihomEdge j.1, unit)) rfl).2 (isCoCartesianEdge_snd_of_invertible ?_))
      have h : M.IsInvertibleEdge (yonedaEquiv (homOfVertex ((invertibleArrows M).ι.app _ j))) :=
        (vertex_mem_fullSubcomplex_iff _).1 j.2
      have e : homOfVertex ((invertibleArrows M).ι.app _ j) =
          lift (𝟙 Δ[1]) (SSet.const j) ≫ uncurry (invertibleArrows M).ι := by
        rw [invertibleArrows.homOfVertex_app, ← Category.assoc]
        congr 1
      rw [e, ← ihomEdge_app] at h
      exact h
  let s : (invertibleArrows M : SSet.{u}) ⟶ pullback (bottom r) (T.ι ≫ arrowEnd _ 1) :=
    pullback.lift (invertibleArrows.ev M 1 ≫ r) (Subcomplex.lift (edges r) hedges) (by
      rw [← Category.assoc (Subcomplex.lift _ _), Subcomplex.lift_ι, edges_arrowEnd_one,
        Category.assoc])
  have hsf : s ≫ pullback.fst _ _ = invertibleArrows.ev M 1 ≫ r := pullback.lift_fst _ _ _
  have hsT : s ≫ pullback.snd _ _ ≫ T.ι = edges r := by
    rw [pullback.lift_snd_assoc, Subcomplex.lift_ι]
  have hs : IsIso s := isIso_of_existsUnique s fun n x => by
    let g := x ≫ pullback.snd _ _ ≫ T.ι
    have hg : (x ≫ pullback.fst _ _) ≫ bottom r = g ≫ arrowEnd _ 1 := by
      simp only [g, Category.assoc]
      rw [pullback.condition]
    have hgT := (hT g).1 (by
      rintro _ _ ⟨z, rfl⟩
      exact ((pullback.snd (bottom r) (T.ι ≫ arrowEnd _ 1)).app _ (x.app _ z)).2)
    have hgi := (hbase g _ hg).1 hgT.1
    obtain ⟨y, hy⟩ := exists_comp_edges r g hgi fun k => (hcc (by
      rw [ihomEdge_app, ← SSet.yonedaEquiv_comp, Category.assoc, hgi, lift_fst]
      rfl)).1 (hgT.2 k)
    refine ⟨y, pullback.hom_ext ((cancel_mono (bottom r)).1 ?_) ((cancel_mono T.ι).1 ?_),
      fun y' hy' => edges_injective r ?_⟩
    · rw [hg, ← hy, Category.assoc y (edges r), edges_arrowEnd_one, Category.assoc y s, hsf]
      simp only [Category.assoc]
    · rw [Category.assoc, Category.assoc, hsT, hy, Category.assoc]
    · rw [hy, ← hsT, ← Category.assoc, hy']
  refine ⟨inv s ≫ invertibleArrows.ev M 1, ?_, ?_⟩
  · exact MorphismProperty.comp_mem (MorphismProperty.monomorphisms SSet.{u}).rlp _ _
      (MorphismProperty.of_isIso _ _) (invertibleArrows.trivialFibrations_ev 1)
  · rw [Category.assoc, IsIso.inv_comp_eq, hsf]

end Families

end FurtherTheory.MappingCylinder
