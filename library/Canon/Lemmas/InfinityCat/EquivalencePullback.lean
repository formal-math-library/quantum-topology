import Canon.InfinityCat.OperadFibration
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.InfinityCat.Monadicity.Deformation
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Base change of a map that is equivalent to a projection

Let `(r, F) : M ⟶ A ⊗ N` be an equivalence of quasicategories whose first component `r` is an
isofibration.  Two maps to `M` with the same image in `A` and naturally equivalent images in `N`
are then naturally equivalent over `A`, and for every map `y : Y ⟶ A` of quasicategories the
base change of `r` along `y` is, with the second component, equivalent to the product `Y ⊗ N`.

## Main results

* `InfinityCat.IsEquivalence.exists_vertical_homotopy`: the homotopy over `A`.
* `InfinityCat.IsEquivalence.exists_map_over`: a map over `y` with second component the
  projection.
* `InfinityCat.IsEquivalence.pullback_lift`: the base change.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {A K M N Y : SSet.{u}}

/-- A pair of a constant and an invertible transformation is invertible. -/
theorem IsInvertibleTransformation.lift {H : K ⊗ Δ[1] ⟶ N} (hH : IsInvertibleTransformation H)
    (f : K ⟶ A) :
    IsInvertibleTransformation (CartesianMonoidalCategory.lift (fst _ _ ≫ f) H) := fun k => by
  obtain ⟨g, l, ⟨σ⟩, ⟨τ⟩⟩ := hH k
  let a := f.app _ k
  let e := SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫ H)
  have he : SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫
      CartesianMonoidalCategory.lift (fst _ _ ≫ f) H) = ((Edge.id a).edge, e) :=
    Prod.ext (component_fst_comp f k) rfl
  let s := Edge.CompStruct.idComp (Edge.id a)
  refine isInvertibleEdge_of_edge_eq (f := Edge.mk (X := A ⊗ N) ((Edge.id a).edge, e)
    (x₀ := (a, N.δ 1 e)) (x₁ := (a, N.δ 0 e)) (Prod.ext (Edge.id a).src_eq rfl)
    (Prod.ext (Edge.id a).tgt_eq rfl)) he.symm ⟨Edge.mk ((Edge.id a).edge, g.edge)
      (Prod.ext (Edge.id a).src_eq g.src_eq) (Prod.ext (Edge.id a).tgt_eq g.tgt_eq),
    Edge.mk ((Edge.id a).edge, l.edge)
      (Prod.ext (Edge.id a).src_eq l.src_eq) (Prod.ext (Edge.id a).tgt_eq l.tgt_eq),
    ⟨Edge.CompStruct.mk (s.simplex, σ.simplex) (Prod.ext s.d₂ σ.d₂) (Prod.ext s.d₀ σ.d₀)
      (Prod.ext s.d₁ σ.d₁)⟩,
    ⟨Edge.CompStruct.mk (s.simplex, τ.simplex) (Prod.ext s.d₂ τ.d₂) (Prod.ext s.d₀ τ.d₀)
      (Prod.ext s.d₁ τ.d₁)⟩⟩

/-- Natural equivalence in the second component gives natural equivalence of pairs. -/
theorem AreNaturallyEquivalent.lift {g g' : K ⟶ N} (h : AreNaturallyEquivalent g g')
    (f : K ⟶ A) :
    AreNaturallyEquivalent (CartesianMonoidalCategory.lift f g)
      (CartesianMonoidalCategory.lift f g') := by
  obtain ⟨H, H₀, H₁, hH⟩ := h
  exact ⟨_, by simp [H₀], by simp [H₁], hH.lift f⟩

variable {r : M ⟶ A} {F : M ⟶ N}

/-- Two maps with the same first and naturally equivalent second components are joined by an
invertible homotopy over `A`. -/
theorem IsEquivalence.exists_vertical_homotopy [InnerFibration r] [Quasicategory A]
    (h : IsEquivalence (CartesianMonoidalCategory.lift r F)) (a b : K ⟶ M)
    (hr : a ≫ r = b ≫ r) (hF : AreNaturallyEquivalent (a ≫ F) (b ≫ F)) :
    ∃ θ : K ⊗ Δ[1] ⟶ M, ι₀ ≫ θ = a ∧ ι₁ ≫ θ = b ∧ θ ≫ r = fst _ _ ≫ a ≫ r ∧
      IsInvertibleTransformation θ := by
  obtain ⟨hM, hAN, -⟩ := id h
  let E := CartesianMonoidalCategory.lift r F
  let ψ := (ihom K).map E
  let π := (ihom K).map (fst A N)
  let ρ := (ihom K).map r
  let pt : ∀ f : K ⟶ M, ((ihom K).obj M) _⦋0⦌ := fun f =>
    SSet.yonedaEquiv (curry (fst K Δ[0] ≫ f))
  obtain ⟨H, H₀, H₁, hH⟩ := hF
  let ε : K ⊗ Δ[1] ⟶ A ⊗ N := CartesianMonoidalCategory.lift (fst _ _ ≫ a ≫ r) H
  have ε₀ : ι₀ ≫ ε = a ≫ E := by simp [ε, E, H₀]
  have ε₁ : ι₁ ≫ ε = b ≫ E := by simp [ε, E, H₁, hr]
  have hε : IsInvertibleTransformation ε := hH.lift (a ≫ r)
  have hpt : ∀ f, ψ.app _ (pt f) = SSet.yonedaEquiv (curry (fst K Δ[0] ≫ f ≫ E)) := fun f => by
    rw [← SSet.yonedaEquiv_comp, ← curry_natural_right, Category.assoc]
  let e₀ : Edge (ψ.app _ (pt a)) (ψ.app _ (pt b)) := Edge.mk (SSet.yonedaEquiv (curry ε))
    ((δ_rev_yonedaEquiv_curry ε 0).trans ((congrArg
      (fun q => SSet.yonedaEquiv (curry (fst K Δ[0] ≫ q))) ε₀).trans (hpt a).symm))
    ((δ_rev_yonedaEquiv_curry ε 1).trans ((congrArg
      (fun q => SSet.yonedaEquiv (curry (fst K Δ[0] ≫ q))) ε₁).trans (hpt b).symm))
  have hiso : IsIso (HomotopyCategory.homMk e₀.toTruncated) :=
    (SSet.isInvertibleEdge_iff_isIso_homMk e₀).1 hε.isInvertibleEdge_curry
  -- the class of the edge has a preimage, which is invertible and has trivial image in `A`
  have := isEquivalence_hoFunctor_map (h.ihom_map K)
  obtain ⟨m, hm⟩ := this.full.map_surjective
    (X := HomotopyCategory.mk (V := (truncation 2).obj ((ihom K).obj M)) (pt a))
    (Y := HomotopyCategory.mk (V := (truncation 2).obj ((ihom K).obj M)) (pt b))
    (HomotopyCategory.homMk e₀.toTruncated)
  have hmi : IsIso m := by
    have : IsIso ((hoFunctor.map ψ).toFunctor.map m) := hm ▸ hiso
    exact isIso_of_reflects_iso m (hoFunctor.map ψ).toFunctor
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (E := (ihom K).obj M) (x := pt a) (y := pt b) m
  have hπ : π.app _ e₀.edge = ((ihom K).obj A).σ 0 (ρ.app _ (pt a)) := by
    change π.app _ (SSet.yonedaEquiv (curry ε)) =
      ((ihom K).obj A).map (SimplexCategory.σ 0).op _
    rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, ← curry_natural_right,
      ← curry_natural_right, SSet.yonedaEquiv_naturality, ← curry_natural_left]
    refine congrArg (fun f => SSet.yonedaEquiv (curry f)) ?_
    simp [ε]
  let e₁ : Edge (ρ.app _ (pt a)) (ρ.app _ (pt b)) := Edge.mk (((ihom K).obj A).σ 0 (ρ.app _ (pt a)))
    (δ_comp_σ_succ_apply (0 : Fin 1) _) ((δ_comp_σ_self_apply (0 : Fin 1) _).trans (by
      rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, ← curry_natural_right,
        ← curry_natural_right, Category.assoc, Category.assoc, hr]))
  have hcls : HomotopyCategory.homMk (c.map ρ).toTruncated =
      HomotopyCategory.homMk e₁.toTruncated :=
    (congrArg (hoFunctor.map π).toFunctor.map
      ((congrArg (hoFunctor.map ψ).toFunctor.map hc).trans hm)).trans
      (congrArg (fun d => HomotopyCategory.homMk d) (Truncated.Edge.ext hπ))
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff (c.map ρ) (Edge.id _) e₁).2
    (((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).trans hcls)
  obtain ⟨σ, hσ₂, hσ₀, hσ⟩ := exists_triangle_over ρ c.edge (Edge.id (pt b)).edge
    (c.tgt_eq.trans (Edge.id _).src_eq.symm) t.simplex t.d₂
    (t.d₀.trans (σ_naturality_apply ρ 0 _).symm)
  let e : Edge (pt a) (pt b) := Edge.mk (((ihom K).obj M).δ 1 σ)
    ((δ_comp_δ_self_apply (i := (1 : Fin 2)) σ).trans
      ((congrArg (((ihom K).obj M).δ 1) hσ₂).trans c.src_eq))
    ((δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).symm.trans
      ((congrArg (((ihom K).obj M).δ 0) hσ₀).trans (Edge.id _).tgt_eq))
  have he : HomotopyCategory.homMk e.toTruncated = m :=
    ((TwoCells.nonempty_compStruct_iff c (Edge.id _) e).1
      ⟨Edge.CompStruct.mk σ hσ₂ hσ₀ rfl⟩).symm.trans
      (((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).trans hc)
  have hei : ((ihom K).obj M).IsInvertibleEdge e.edge :=
    (SSet.isInvertibleEdge_iff_isIso_homMk e).2 (he ▸ hmi)
  let θ : K ⊗ Δ[1] ⟶ M := uncurry (SSet.yonedaEquiv.symm e.edge)
  have hθ : SSet.yonedaEquiv (curry θ) = e.edge := by rw [curry_uncurry, Equiv.apply_symm_apply]
  have hend : ∀ (j : Fin 2) (f : K ⟶ M), ((ihom K).obj M).δ j.rev e.edge = pt f →
      lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ θ = f := fun j f hf => by
    rw [← hθ, δ_rev_yonedaEquiv_curry] at hf
    have h' := congrArg (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ ·)
      (curry_injective (SSet.yonedaEquiv.injective hf))
    simpa only [lift_fst_assoc, Category.id_comp] using h'
  refine ⟨θ, hend 0 _ e.src_eq, hend 1 _ e.tgt_eq, ?_, fun k => ?_⟩
  · have he₁ : ρ.app _ e.edge = π.app _ e₀.edge :=
      (δ_naturality_apply ρ 1 σ).trans ((congrArg _ hσ).trans (t.d₁.trans hπ.symm))
    refine curry_injective (SSet.yonedaEquiv.injective ?_)
    rw [curry_natural_right, SSet.yonedaEquiv_comp, hθ, he₁]
    change π.app _ (SSet.yonedaEquiv (curry ε)) = _
    rw [← SSet.yonedaEquiv_comp, ← curry_natural_right]
    simp [ε]
  · refine (isInvertibleEdge_iff_edge _).2 ?_
    obtain ⟨I⟩ := hei
    have hk : SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ θ) =
        (evalAt M k).app _ e.edge := by
      rw [← hθ, ← SSet.yonedaEquiv_comp]
      refine congrArg SSet.yonedaEquiv ?_
      conv_lhs => rw [← uncurry_curry θ, uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp]
      rw [evalAt, ← Category.assoc (curry θ), comp_lift, comp_const, Category.comp_id]
    rw [hk]
    exact ⟨(I.map (evalAt M k)).ofEq rfl⟩

/-- An edge of a base change over a degenerate edge is invertible if its image is. -/
theorem isInvertibleEdge_of_isPullback {X' X S' S : SSet.{u}} {t : X' ⟶ X} {p' : X' ⟶ S'}
    {p : X ⟶ S} {g : S' ⟶ S} (sq : IsPullback t p' p g) [InnerFibration p] {x y : X' _⦋0⦌}
    (e : Edge x y) (he : IsInvertibleEdge (e.map t)) {s : S' _⦋0⦌}
    (hs : p'.app _ e.edge = S'.σ 0 s) : IsInvertibleEdge e := by
  have hx : p'.app _ x = s := by
    rw [← e.src_eq, δ_naturality_apply, hs]
    exact δ_comp_σ_succ_apply (0 : Fin 1) _
  have hy : p'.app _ y = s := by
    rw [← e.tgt_eq, δ_naturality_apply, hs]
    exact δ_comp_σ_self_apply (0 : Fin 1) _
  have hte : p.app _ (t.app _ e.edge) = S.σ 0 (g.app _ s) :=
    ((congrArg (fun f => f.app _ e.edge) sq.w).trans (congrArg (g.app _) hs)).trans
      (σ_naturality_apply g 0 s)
  obtain ⟨g₁, l₁, σ, τ, hσ, hτ⟩ := exists_inverses_over p he hte
  have hss : g.app _ (S'.σ 0 (S'.σ 0 s)) = S.σ 0 (S.σ 0 (g.app _ s)) :=
    (σ_naturality_apply g 0 _).trans (congrArg _ (σ_naturality_apply g 0 s))
  have hd : ∀ i : Fin 3, S'.δ i (S'.σ 0 (S'.σ 0 s)) = S'.σ 0 s := fun i => by
    fin_cases i
    · exact δ_comp_σ_self_apply (0 : Fin 2) _
    · exact δ_comp_σ_succ_apply (0 : Fin 2) _
    · exact (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _).trans
        (congrArg (S'.σ 0) (δ_comp_σ_succ_apply (0 : Fin 1) s))
  obtain ⟨U₂, hU, hU'⟩ := exists_app_of_isPullback sq σ.simplex (S'.σ 0 (S'.σ 0 s))
    (hσ.trans hss.symm)
  obtain ⟨V₂, hV, hV'⟩ := exists_app_of_isPullback sq τ.simplex (S'.σ 0 (S'.σ 0 s))
    (hτ.trans hss.symm)
  have hUd : ∀ i : Fin 3, p'.app _ (X'.δ i U₂) = S'.σ 0 s := fun i => by
    rw [δ_naturality_apply, hU', hd]
  have hVd : ∀ i : Fin 3, p'.app _ (X'.δ i V₂) = S'.σ 0 s := fun i => by
    rw [δ_naturality_apply, hV', hd]
  have hid : ∀ z : X' _⦋0⦌, p'.app _ (Edge.id z).edge = S'.σ 0 (p'.app _ z) := fun z =>
    σ_naturality_apply p' 0 z
  refine ⟨Edge.mk (X'.δ 0 U₂) ?_ ?_, Edge.mk (X'.δ 2 V₂) ?_ ?_,
    ⟨Edge.CompStruct.mk U₂ ?_ rfl ?_⟩, ⟨Edge.CompStruct.mk V₂ rfl ?_ ?_⟩⟩
  · refine app_ext_of_isPullback sq ?_ ?_
    · rw [δ_naturality_apply, δ_naturality_apply, hU, σ.d₀, g₁.src_eq]
    · rw [δ_naturality_apply, hUd, hy]
      exact δ_comp_σ_succ_apply (0 : Fin 1) _
  · refine app_ext_of_isPullback sq ?_ ?_
    · rw [δ_naturality_apply, δ_naturality_apply, hU, σ.d₀, g₁.tgt_eq]
    · rw [δ_naturality_apply, hUd, hx]
      exact δ_comp_σ_self_apply (0 : Fin 1) _
  · refine app_ext_of_isPullback sq ?_ ?_
    · rw [δ_naturality_apply, δ_naturality_apply, hV, τ.d₂, l₁.src_eq]
    · rw [δ_naturality_apply, hVd, hy]
      exact δ_comp_σ_succ_apply (0 : Fin 1) _
  · refine app_ext_of_isPullback sq ?_ ?_
    · rw [δ_naturality_apply, δ_naturality_apply, hV, τ.d₂, l₁.tgt_eq]
    · rw [δ_naturality_apply, hVd, hx]
      exact δ_comp_σ_self_apply (0 : Fin 1) _
  · refine app_ext_of_isPullback sq ?_ ((hUd 2).trans hs.symm)
    rw [δ_naturality_apply, hU]
    exact σ.d₂
  · refine app_ext_of_isPullback sq ?_ ((hUd 1).trans ((hid x).trans (congrArg _ hx)).symm)
    rw [δ_naturality_apply, hU]
    exact σ.d₁.trans (σ_naturality_apply t 0 x).symm
  · refine app_ext_of_isPullback sq ?_ ((hVd 0).trans hs.symm)
    rw [δ_naturality_apply, hV]
    exact τ.d₀
  · refine app_ext_of_isPullback sq ?_ ((hVd 1).trans ((hid y).trans (congrArg _ hy)).symm)
    rw [δ_naturality_apply, hV]
    exact τ.d₁.trans (σ_naturality_apply t 0 y).symm

/-- Over a map to `A` there is a map from the product whose second component is naturally
equivalent to the projection. -/
theorem IsEquivalence.exists_map_over (hr : IsIsofibration r)
    (h : IsEquivalence (CartesianMonoidalCategory.lift r F)) [Quasicategory N] (y : Y ⟶ A) :
    ∃ G : Y ⊗ N ⟶ M, G ≫ r = fst Y N ≫ y ∧ AreNaturallyEquivalent (G ≫ F) (snd Y N) := by
  obtain ⟨hM, hA, hri, hlift⟩ := id hr
  obtain ⟨-, hAN, G₀, -, c, c₀, c₁, hc⟩ := id h
  let a : Y ⊗ N ⟶ M := (y ▷ N) ≫ G₀
  let v : Δ[1] ⊗ (Y ⊗ N) ⟶ A :=
    CartesianMonoidalCategory.lift (snd Δ[1] (Y ⊗ N)) (fst Δ[1] (Y ⊗ N)) ≫
      ((y ▷ N) ▷ Δ[1]) ≫ c ≫ fst A N
  have hend : ∀ j : Fin 2, CartesianMonoidalCategory.lift
      (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 (Y ⊗ N)) ≫
        CartesianMonoidalCategory.lift (snd Δ[1] (Y ⊗ N)) (fst Δ[1] (Y ⊗ N)) =
        CartesianMonoidalCategory.lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) :=
    fun j => by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp
  have hv : a ≫ r = CartesianMonoidalCategory.lift
      (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ v := by
    rw [reassoc_of% hend 0]
    change _ = ι₀ ≫ _
    rw [ι₀_comp_assoc, reassoc_of% c₀, lift_fst, Category.assoc]
  let p : (Y ⊗ N : SSet.{u}) _⦋0⦌ → (A ⊗ N : SSet.{u}) _⦋0⦌ := fun k => (y ▷ N).app _ k
  have hvk : ∀ k, SSet.yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 Δ[1]) (SSet.const k) ≫ v) =
      (fst A N).app _ (SSet.yonedaEquiv
        (CartesianMonoidalCategory.lift (SSet.const (p k)) (𝟙 Δ[1]) ≫ c)) := fun k => by
    rw [← SSet.yonedaEquiv_comp]
    refine congrArg SSet.yonedaEquiv ?_
    simp only [v, comp_lift_assoc, lift_snd, lift_fst]
    rw [lift_whiskerRight_assoc, const_comp, Category.assoc]
  have he : ∀ k, ∃ e : M _⦋1⦌, M.δ 1 e = a.app _ k ∧
      r.app _ e = SSet.yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 Δ[1]) (SSet.const k) ≫ v) ∧
      M.IsInvertibleEdge e := fun k => by
    obtain ⟨I⟩ := (isInvertibleEdge_iff_edge _).1 (hc (p k))
    let f : Edge (r.app _ (a.app _ k)) _ := Edge.mk _
      (by rw [hvk, ← δ_naturality_apply, δ_one_component, c₀]; rfl)
      (rfl : A.δ 0 (SSet.yonedaEquiv
        (CartesianMonoidalCategory.lift (𝟙 Δ[1]) (SSet.const k) ≫ v)) = _)
    obtain ⟨x', e, ⟨J⟩, he⟩ := hlift _ _ f ⟨(I.map (fst A N)).ofEq (hvk k).symm⟩
    exact ⟨e.edge, e.src_eq, he, ⟨J.ofEq rfl⟩⟩
  choose e he₁ he₂ he₃ using he
  obtain ⟨l, hlr, hl₀, hle⟩ := Monadicity.exists_lift_homotopy_of_components a v hv e he₁ he₂
    fun k => isCoCartesianEdge_of_isInvertibleEdge hri (Edge.mk' (e k)) (he₃ k)
  let L : (Y ⊗ N) ⊗ Δ[1] ⟶ M :=
    CartesianMonoidalCategory.lift (snd (Y ⊗ N) Δ[1]) (fst (Y ⊗ N) Δ[1]) ≫ l
  have hL : IsInvertibleTransformation L := fun k => by
    refine (isInvertibleEdge_iff_edge _).2 ((congrArg M.IsInvertibleEdge ?_).mp (he₃ k))
    rw [← hle k]
    refine congrArg SSet.yonedaEquiv ?_
    rw [comp_lift_assoc, lift_snd, lift_fst]
  have hL₀ : ι₀ ≫ L = a := by
    rw [← hl₀, ← Category.assoc]
    exact congrArg (· ≫ l) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  refine ⟨ι₁ ≫ L, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, hlr]
    simp only [v, comp_lift_assoc, lift_snd, lift_fst, lift_fst_snd, Category.id_comp]
    rw [ι₁_comp_assoc, reassoc_of% c₁, whiskerRight_fst]
  · have h₁ : AreNaturallyEquivalent (a ≫ F) ((ι₁ ≫ L) ≫ F) :=
      AreNaturallyEquivalent.comp_right (⟨L, hL₀, rfl, hL⟩ : AreNaturallyEquivalent a (ι₁ ≫ L)) F
    have h₂ : AreNaturallyEquivalent (a ≫ F) (snd Y N) := by
      have := (AreNaturallyEquivalent.comp_left
        (⟨c, c₀, c₁, hc⟩ : AreNaturallyEquivalent _ _) (y ▷ N)).comp_right (snd A N)
      simpa [a] using this
    exact h₁.symm.trans h₂

/-- The base change of `r` is, with the second component, equivalent to the product. -/
theorem IsEquivalence.pullback_lift (hr : IsIsofibration r)
    (h : IsEquivalence (CartesianMonoidalCategory.lift r F)) [Quasicategory N] [Quasicategory Y]
    (y : Y ⟶ A) :
    IsEquivalence (CartesianMonoidalCategory.lift (pullback.fst y r) (pullback.snd y r ≫ F)) := by
  obtain ⟨hM, hA, hri, -⟩ := id hr
  have sq : IsPullback (pullback.snd y r) (pullback.fst y r) r y :=
    (IsPullback.of_hasPullback y r).flip
  have : InnerFibration (pullback.fst y r) := Straightening.innerFibration_of_isPullback sq hri
  have hP : Quasicategory (pullback y r : SSet.{u}) :=
    quasicategory_of_innerFibration (pullback.fst y r)
  have hYN : Quasicategory (Y ⊗ N) := quasicategory_tensorObj Y N
  obtain ⟨G, hGr, hGF⟩ := h.exists_map_over hr y
  let E : (pullback y r : SSet.{u}) ⟶ Y ⊗ N :=
    CartesianMonoidalCategory.lift (pullback.fst y r) (pullback.snd y r ≫ F)
  let s : Y ⊗ N ⟶ pullback y r := pullback.lift (fst Y N) G hGr.symm
  refine ⟨hP, hYN, s, ?_, ?_⟩
  · have hb : pullback.snd y r ≫ r = (E ≫ G) ≫ r := by
      rw [Category.assoc, hGr, lift_fst_assoc, pullback.condition]
    have hF : AreNaturallyEquivalent (pullback.snd y r ≫ F) ((E ≫ G) ≫ F) := by
      have := (hGF.comp_left E).symm
      simpa [E] using this
    obtain ⟨θ, θ₀, θ₁, θr, hθ⟩ := h.exists_vertical_homotopy _ _ hb hF
    let H : (pullback y r : SSet.{u}) ⊗ Δ[1] ⟶ pullback y r :=
      pullback.lift (fst _ _ ≫ pullback.fst y r) θ
        (by rw [θr, Category.assoc, pullback.condition])
    have hH₁ : H ≫ pullback.fst y r = fst _ _ ≫ pullback.fst y r := pullback.lift_fst _ _ _
    have hH₂ : H ≫ pullback.snd y r = θ := pullback.lift_snd _ _ _
    refine ⟨H, pullback.hom_ext ?_ ?_, pullback.hom_ext ?_ ?_, fun k => ?_⟩
    · rw [Category.assoc, hH₁, ι₀_fst_assoc, Category.id_comp]
    · rw [Category.assoc, hH₂, θ₀, Category.id_comp]
    · rw [Category.assoc, hH₁, ι₁_fst_assoc, Category.assoc, pullback.lift_fst, lift_fst]
    · rw [Category.assoc, hH₂, θ₁, Category.assoc, pullback.lift_snd]
    · refine isInvertibleEdge_of_isPullback sq _ (isInvertibleEdge_of_edge_eq ?_ (hθ k))
        (s := (pullback.fst y r).app _ k) ?_
      · refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _)
        rw [Category.assoc, hH₂]
        rfl
      · change (pullback.fst y r).app _ (SSet.yonedaEquiv _) = _
        rw [← SSet.yonedaEquiv_comp, Category.assoc, hH₁]
        exact component_fst_comp _ k
  · have : AreNaturallyEquivalent (CartesianMonoidalCategory.lift (fst Y N) (G ≫ F))
        (𝟙 (Y ⊗ N)) := by
      simpa using hGF.lift (fst Y N)
    have e : s ≫ E = CartesianMonoidalCategory.lift (fst Y N) (G ≫ F) := by
      rw [comp_lift, pullback.lift_fst, pullback.lift_snd_assoc]
    exact e ▸ this

end InfinityCat
