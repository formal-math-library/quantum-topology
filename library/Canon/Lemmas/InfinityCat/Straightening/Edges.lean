import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.Quasicategory.ChainColimit

/-!
# CoCartesian edges over an arbitrary base

For a coCartesian fibration over an arbitrary simplicial set, being coCartesian is tested after
any base change that the edge lives over, so in particular over the simplices of the base, which
are quasicategories.  From this we get the composites and the cancellations of coCartesian edges
without any hypothesis on the base, the fact that vertical invertible edges are coCartesian, and
the fact that coCartesian fibrations are recognised over simplices.

## Main results

* `InfinityCat.Straightening.isCoCartesianEdge_app_iff_of_isPullback`: an edge of a base change
  is coCartesian exactly when its image is.
* `InfinityCat.Straightening.isCoCartesianEdge_long`,
  `InfinityCat.Straightening.isCoCartesianEdge_second`,
  `InfinityCat.Straightening.isCoCartesianEdge_first`: triangles of coCartesian edges.
* `InfinityCat.Straightening.isCoCartesianEdge_of_vertical_invertible`.
* `InfinityCat.Straightening.isCoCartesianEdge_iff_of_verticalHomotopy`: maps that differ by a
  vertical invertible homotopy carry the same edges to coCartesian edges.
* `InfinityCat.Straightening.isCoCartesianFibration_of_forall_pullback`.
* `InfinityCat.Straightening.isCoCartesianFibration_of_retract`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.Straightening

variable {X X' X'' S S' S'' : SSet.{u}} {p : X ⟶ S}

/-- The edge from the first to the second vertex of a simplex, as a map of simplices. -/
noncomputable def initialEdgeMap (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ Δ[n + 2] :=
  SSet.yonedaEquiv.symm (hornInitialEdge n).1

/-- A simplex restricted to its initial edge is the value of the simplex on that edge. -/
theorem initialEdgeMap_comp {n : ℕ} (τ : (Δ[n + 2] : SSet.{u}) ⟶ S) :
    initialEdgeMap n ≫ τ = SSet.yonedaEquiv.symm (τ.app _ (hornInitialEdge n).1) :=
  SSet.yonedaEquiv_symm_comp _ _

/-- An inner fibration stays one after base change. -/
theorem innerFibration_of_isPullback {t : X' ⟶ X} {p' : X' ⟶ S'} {g : S' ⟶ S}
    (sq : IsPullback t p' p g) (hp : InnerFibration p) : InnerFibration p' :=
  ⟨MorphismProperty.of_isPullback sq hp.mem⟩

/-- A horn over a simplex is filled in the base change to that simplex. -/
theorem exists_fill_of_isPullback {n : ℕ} {τ : (Δ[n + 2] : SSet.{u}) ⟶ S}
    {t : X' ⟶ X} {p' : X' ⟶ Δ[n + 2]} (sq : IsPullback t p' p τ)
    (σ₀ : (Λ[n + 2, 0] : SSet.{u}) ⟶ X) (w : σ₀ ≫ p = Λ[n + 2, 0].ι ≫ τ)
    {e : X' _⦋1⦌} (he : IsCoCartesianEdge p' e) (hp' : p'.app _ e = (hornInitialEdge n).1)
    (hd : σ₀.app _ (hornInitialEdge n) = t.app _ e) :
    ∃ σ : Δ[n + 2] ⟶ X, Λ[n + 2, 0].ι ≫ σ = σ₀ ∧ σ ≫ p = τ := by
  obtain ⟨σ, hσ, hσp⟩ := he n (sq.lift σ₀ Λ[n + 2, 0].ι w) (𝟙 _)
    (by rw [sq.lift_snd, Category.comp_id]) (by
      refine app_ext_of_isPullback sq ?_ ?_
      · refine Eq.trans ?_ hd
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (sq.lift_fst σ₀ _ w) _) _
      · refine Eq.trans ?_ hp'.symm
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (sq.lift_snd σ₀ _ w) _) _)
  exact ⟨σ ≫ t, by rw [reassoc_of% hσ, sq.lift_fst],
    by rw [Category.assoc, sq.w, reassoc_of% hσp]⟩

/-! ### Edges that are coCartesian over their own image -/

/-- An edge that is coCartesian in the base change to its image is coCartesian, as soon as some
coCartesian edge has the same source and the same image. -/
theorem isCoCartesianEdge_of_edge_pullback (hp : InnerFibration p) {f : S _⦋1⦌}
    {t : X' ⟶ X} {p' : X' ⟶ Δ[1]} (sq : IsPullback t p' p (SSet.yonedaEquiv.symm f))
    {a : X' _⦋1⦌} (ha₀ : p'.app _ a = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
    (ha : IsCoCartesianEdge p' a) {e' : X _⦋1⦌} (he' : IsCoCartesianEdge p e')
    (hpe' : p.app _ e' = f) (hsrc : X.δ 1 e' = X.δ 1 (t.app _ a)) :
    IsCoCartesianEdge p (t.app _ a) := by
  have hq1 := SSet.ChainColimit.quasicategory_stdSimplex.{u} 1
  have hf : p.app _ (t.app _ a) = f := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) a).trans ?_
    change (SSet.yonedaEquiv.symm f).app _ (p'.app _ a) = f
    rw [ha₀, ← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have hp' : InnerFibration p' := innerFibration_of_isPullback sq hp
  -- the comparison of `a` with the lift of `e'`
  obtain ⟨b, hbt, hbp⟩ := exists_app_of_isPullback sq e' (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
    (by rw [hpe', ← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply])
  have hb : IsCoCartesianEdge p' b := IsCoCartesianEdge.of_isPullback sq (hbt ▸ he')
  obtain ⟨T, hT₂, hT₁, hTp⟩ := hb.exists_two_simplex a (app_ext_of_isPullback sq
      (by rw [δ_naturality_apply, δ_naturality_apply, hbt, hsrc])
      (by rw [δ_naturality_apply, δ_naturality_apply, hbp, ha₀]))
    ((Δ[1] : SSet.{u}).σ 1 (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))
    ((δ_comp_σ_succ_apply (n := 1) 1 _).trans hbp.symm)
    ((δ_comp_σ_self_apply (n := 1) 1 _).trans ha₀.symm)
  have hc : IsCoCartesianEdge p' (X'.δ 0 T) :=
    IsCoCartesianEdge.second_of_triangle hp' T (hT₂ ▸ hb) (hT₁ ▸ ha)
  obtain ⟨I⟩ := hc.invStruct_of_degenerate
    (s := (Δ[1] : SSet.{u}).δ 0 (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))
    (by
      rw [δ_naturality_apply, hTp]
      exact δ_comp_σ_of_le_apply (n := 0) (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _)
  -- the same comparison over a simplex
  intro n σ₀ τ w hd
  have hτ : τ.app _ (hornInitialEdge n).1 = f := by
    refine Eq.trans ?_ ((congrArg (p.app _) hd).trans hf)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app w.symm _) (hornInitialEdge n)
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} (n + 2)
  let sq' := IsPullback.of_hasPullback p τ
  have hp'' : InnerFibration (pullback.snd p τ) := innerFibration_of_isPullback sq' hp
  let Φ : X' ⟶ pullback p τ := pullback.lift t (p' ≫ initialEdgeMap n)
    (by rw [Category.assoc, initialEdgeMap_comp, hτ, sq.w])
  have hΦ₁ : ∀ {d} (x : X'.obj d), (pullback.fst p τ).app d (Φ.app d x) = t.app d x := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_fst _ _ _ : Φ ≫ pullback.fst p τ = t) _) x
  have hΦc : IsCoCartesianEdge (pullback.snd p τ) (Φ.app _ (X'.δ 0 T)) :=
    isCoCartesianEdge_of_isInvertibleEdge hp'' ((Edge.mk' (X'.δ 0 T)).map Φ)
      ⟨(I.map Φ).ofEq rfl⟩
  have hΦb : IsCoCartesianEdge (pullback.snd p τ) (Φ.app _ b) :=
    IsCoCartesianEdge.of_isPullback sq' (by rw [hΦ₁, hbt]; exact he')
  have hΦa : IsCoCartesianEdge (pullback.snd p τ) (Φ.app _ a) := by
    have := IsCoCartesianEdge.long_of_triangle hp'' (Φ.app _ T)
      (by rw [← δ_naturality_apply, hT₂]; exact hΦb) (by rw [← δ_naturality_apply]; exact hΦc)
    rwa [← δ_naturality_apply, hT₁] at this
  refine exists_fill_of_isPullback sq' σ₀ w hΦa ?_ (hd.trans (hΦ₁ a).symm)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.lift_snd _ _ _ : Φ ≫ pullback.snd p τ = p' ≫ initialEdgeMap n) _) a).trans ?_
  change (initialEdgeMap n).app _ (p'.app _ a) = _
  rw [ha₀, ← SSet.yonedaEquiv_comp, Category.id_comp, initialEdgeMap, Equiv.apply_symm_apply]

/-- **Being coCartesian is tested in any base change**: an edge of a base change of a coCartesian
fibration is coCartesian exactly when its image is. -/
theorem isCoCartesianEdge_app_iff_of_isPullback (hp : IsCoCartesianFibration p) {t : X' ⟶ X}
    {p' : X' ⟶ S'} {g : S' ⟶ S} (sq : IsPullback t p' p g) (a : X' _⦋1⦌) :
    IsCoCartesianEdge p (t.app _ a) ↔ IsCoCartesianEdge p' a := by
  refine ⟨IsCoCartesianEdge.of_isPullback sq, fun ha => ?_⟩
  let f := SSet.yonedaEquiv.symm (p'.app _ a)
  let sq₁ := IsPullback.of_hasPullback p' f
  obtain ⟨a₁, ha₁t, ha₁p⟩ := exists_app_of_isPullback sq₁ a
    (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
    (by rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply])
  obtain ⟨e', he'₁, he'p, he'⟩ := hp.2 (X.δ 1 (t.app _ a)) (g.app _ (p'.app _ a)) (by
    rw [← δ_naturality_apply, ← δ_naturality_apply, ← δ_naturality_apply]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) _).symm)
  have sq₂ : IsPullback (pullback.fst p' f ≫ t) (pullback.snd p' f) p
      (SSet.yonedaEquiv.symm (g.app _ (p'.app _ a))) := by
    rw [← SSet.yonedaEquiv_symm_comp]
    exact sq₁.paste_horiz sq
  have h := isCoCartesianEdge_of_edge_pullback hp.1 sq₂ ha₁p
    (IsCoCartesianEdge.of_isPullback sq₁ (ha₁t.symm ▸ ha)) he' he'p (by
      rw [he'₁]
      exact congrArg (fun z => X.δ 1 (t.app _ z)) ha₁t.symm)
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, ha₁t] using h

/-! ### Triangles -/

/-- The lift of a simplex to the base change along its image in the base. -/
theorem exists_app_pullback_self (p : X ⟶ S) {n : ℕ} (x : X _⦋n⦌) :
    ∃ y, (pullback.fst p (SSet.yonedaEquiv.symm (p.app _ x))).app _ y = x ∧
      (pullback.snd p (SSet.yonedaEquiv.symm (p.app _ x))).app _ y =
        SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})) :=
  exists_app_of_isPullback (IsPullback.of_hasPullback p _) x _
    (by rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply])

/-- The long side of a triangle is coCartesian when the other two sides are. -/
theorem isCoCartesianEdge_long (hp : IsCoCartesianFibration p) (t : X _⦋2⦌)
    (h₂ : IsCoCartesianEdge p (X.δ 2 t)) (h₀ : IsCoCartesianEdge p (X.δ 0 t)) :
    IsCoCartesianEdge p (X.δ 1 t) := by
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} 2
  obtain ⟨y, hy, -⟩ := exists_app_pullback_self p t
  have sq := IsPullback.of_hasPullback p (SSet.yonedaEquiv.symm (p.app _ t))
  rw [← hy, ← δ_naturality_apply] at h₂ h₀ ⊢
  rw [isCoCartesianEdge_app_iff_of_isPullback hp sq] at h₂ h₀ ⊢
  exact IsCoCartesianEdge.long_of_triangle (innerFibration_of_isPullback sq hp.1) y h₂ h₀

/-- The last side of a triangle is coCartesian when the two sides out of its first vertex are. -/
theorem isCoCartesianEdge_second (hp : IsCoCartesianFibration p) (t : X _⦋2⦌)
    (h₂ : IsCoCartesianEdge p (X.δ 2 t)) (h₁ : IsCoCartesianEdge p (X.δ 1 t)) :
    IsCoCartesianEdge p (X.δ 0 t) := by
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} 2
  obtain ⟨y, hy, -⟩ := exists_app_pullback_self p t
  have sq := IsPullback.of_hasPullback p (SSet.yonedaEquiv.symm (p.app _ t))
  rw [← hy, ← δ_naturality_apply] at h₂ h₁ ⊢
  rw [isCoCartesianEdge_app_iff_of_isPullback hp sq] at h₂ h₁ ⊢
  exact IsCoCartesianEdge.second_of_triangle (innerFibration_of_isPullback sq hp.1) y h₂ h₁

/-! ### Vertical edges -/

/-- An edge over a degenerate edge is coCartesian as soon as it is invertible. -/
theorem isCoCartesianEdge_of_vertical_invertible (hp : IsCoCartesianFibration p)
    {x y : X _⦋0⦌} (c : Edge x y) (hc : IsInvertibleEdge c) {s : S _⦋0⦌}
    (hs : p.app _ c.edge = S.σ 0 s) : IsCoCartesianEdge p c.edge := by
  have := hp.1
  have hq0 := SSet.ChainColimit.quasicategory_stdSimplex.{u} 0
  obtain ⟨g, l, σ, τ, hσ, hτ⟩ := exists_inverses_over (q := p) hc hs
  -- everything takes place in the fibre
  have hfib : ∀ {n : ℕ} (z : X _⦋n⦌) (φ : ⦋n⦌ ⟶ ⦋0⦌), p.app _ z = S.map φ.op s →
      z ∈ (fibre p s).obj (op ⦋n⦌) := fun z φ h =>
    (Subcomplex.mem_ofSimplex_obj_iff s _).2 ⟨φ, h.symm⟩
  have hx : x ∈ (fibre p s).obj (op ⦋0⦌) := (vertex_mem_fibre_iff p s x).2 (by
    rw [← c.src_eq, δ_naturality_apply, hs]
    exact δ_comp_σ_succ_apply 0 s)
  have hy : y ∈ (fibre p s).obj (op ⦋0⦌) := (vertex_mem_fibre_iff p s y).2 (by
    rw [← c.tgt_eq, δ_naturality_apply, hs]
    exact δ_comp_σ_self_apply 0 s)
  have hσm : σ.simplex ∈ (fibre p s).obj (op ⦋2⦌) := hfib _
    (SimplexCategory.σ 0 ≫ SimplexCategory.σ 0)
    (hσ.trans (by rw [op_comp, Functor.map_comp_apply]; rfl))
  have hτm : τ.simplex ∈ (fibre p s).obj (op ⦋2⦌) := hfib _
    (SimplexCategory.σ 0 ≫ SimplexCategory.σ 0)
    (hτ.trans (by rw [op_comp, Functor.map_comp_apply]; rfl))
  let x' : (fibre p s : SSet.{u}) _⦋0⦌ := ⟨x, hx⟩
  let y' : (fibre p s : SSet.{u}) _⦋0⦌ := ⟨y, hy⟩
  have hcm : c.edge ∈ (fibre p s).obj (op ⦋1⦌) := hfib _ (SimplexCategory.σ 0) hs
  have hgm : g.edge ∈ (fibre p s).obj (op ⦋1⦌) := by
    rw [← σ.d₀]
    exact (fibre p s).map _ hσm
  have hlm : l.edge ∈ (fibre p s).obj (op ⦋1⦌) := by
    rw [← τ.d₂]
    exact (fibre p s).map _ hτm
  let c' : Edge x' y' := Edge.mk ⟨c.edge, hcm⟩ (Subtype.ext c.src_eq) (Subtype.ext c.tgt_eq)
  let g' : Edge y' x' := Edge.mk ⟨g.edge, hgm⟩ (Subtype.ext g.src_eq) (Subtype.ext g.tgt_eq)
  let l' : Edge y' x' := Edge.mk ⟨l.edge, hlm⟩ (Subtype.ext l.src_eq) (Subtype.ext l.tgt_eq)
  obtain ⟨I⟩ := SSet.isInvertibleEdge_of_left_right c' (g := g') (h := l')
    (Edge.CompStruct.mk ⟨σ.simplex, hσm⟩ (Subtype.ext σ.d₂) (Subtype.ext σ.d₀)
      (Subtype.ext σ.d₁))
    (Edge.CompStruct.mk ⟨τ.simplex, hτm⟩ (Subtype.ext τ.d₂) (Subtype.ext τ.d₀)
      (Subtype.ext τ.d₁))
  -- read in the base change to the point
  let pt : Δ[0] ⟶ S := SSet.yonedaEquiv.symm s
  have sq := IsPullback.of_hasPullback p pt
  let ζ : (fibre p s : SSet.{u}) ⟶ pullback p pt :=
    pullback.lift (fibre p s).ι (SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))) (by
      rw [fibre_ι_comp, const_comp, ← SSet.yonedaEquiv_comp, Category.id_comp,
        Equiv.apply_symm_apply])
  have h := (isCoCartesianEdge_app_iff_of_isPullback hp sq (ζ.app _ c'.edge)).2
    (isCoCartesianEdge_of_isInvertibleEdge (innerFibration_of_isPullback sq hp.1) (c'.map ζ)
      ⟨(I.map ζ).ofEq rfl⟩)
  have e : (pullback.fst p pt).app _ (ζ.app _ c'.edge) = c.edge :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst (fibre p s).ι _ _) _) c'.edge
  exact e ▸ h

/-- Degenerate edges of a coCartesian fibration are coCartesian. -/
theorem isCoCartesianEdge_degenerateEdge (hp : IsCoCartesianFibration p) (x : X _⦋0⦌) :
    IsCoCartesianEdge p (X.σ 0 x) :=
  isCoCartesianEdge_of_vertical_invertible hp (Edge.id x) (isInvertibleEdge_id x)
    (σ_naturality_apply p 0 x)

/-- Over a quasicategory, in a triangle whose last side is coCartesian over a degenerate edge the
first side is coCartesian when the long side is. -/
theorem isCoCartesianEdge_first_of_quasicategory {Y B : SSet.{u}} [Quasicategory B] {q : Y ⟶ B}
    (hq : InnerFibration q) (t : Y _⦋2⦌) {s : B _⦋0⦌} (hs : q.app _ (Y.δ 0 t) = B.σ 0 s)
    (h₀ : IsCoCartesianEdge q (Y.δ 0 t)) (h₁ : IsCoCartesianEdge q (Y.δ 1 t)) :
    IsCoCartesianEdge q (Y.δ 2 t) := by
  have := quasicategory_of_innerFibration q
  obtain ⟨I⟩ := h₀.invStruct_of_degenerate hs
  have hg : IsCoCartesianEdge q I.inv.edge :=
    isCoCartesianEdge_of_isInvertibleEdge hq I.inv
      ⟨({ inv := Edge.mk' (Y.δ 0 t), homInvId := I.invHomId, invHomId := I.homInvId } :
        I.inv.InvStruct).ofEq rfl⟩
  have hmid : Y.δ 0 (Y.δ 2 t) = Y.δ 1 (Y.δ 0 t) :=
    δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) t
  obtain ⟨Z, hZ₀, hZ₂, hZ₃⟩ := SSet.exists_tetrahedron₁ (E := Y) I.homInvId.simplex
    (Y.σ 1 (Y.δ 2 t)) t I.homInvId.d₂
    (I.homInvId.d₁.trans ((congrArg (Y.σ 0) hmid).symm.trans
      (δ_comp_σ_of_le_apply (n := 0) (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).symm))
    (δ_comp_σ_succ_apply (n := 1) 1 _)
  -- the face opposite to the second vertex
  have e₂ : Y.δ 2 (Y.δ 1 Z) = Y.δ 1 t :=
    (δ_comp_δ_apply (i := (1 : Fin 3)) (j := 2) (by decide) Z).symm.trans (congrArg (Y.δ 1) hZ₃)
  have e₁ : Y.δ 1 (Y.δ 1 Z) = Y.δ 2 t :=
    (δ_comp_δ_self_apply (i := (1 : Fin 3)) Z).trans
      ((congrArg (Y.δ 1) hZ₂).trans (δ_comp_σ_self_apply (n := 1) 1 _))
  have e₀ : Y.δ 0 (Y.δ 1 Z) = I.inv.edge :=
    (δ_comp_δ_self_apply (i := (0 : Fin 3)) Z).symm.trans
      ((congrArg (Y.δ 0) hZ₀).trans I.homInvId.d₀)
  exact e₁ ▸ IsCoCartesianEdge.long_of_triangle hq (Y.δ 1 Z) (by rw [e₂]; exact h₁)
    (by rw [e₀]; exact hg)

/-- In a triangle over a degenerate triangle of the second kind whose last side is coCartesian,
the first side is coCartesian when the long side is. -/
theorem isCoCartesianEdge_first (hp : IsCoCartesianFibration p) (t : X _⦋2⦌) {f : S _⦋1⦌}
    (hf : p.app _ t = S.σ 1 f) (h₀ : IsCoCartesianEdge p (X.δ 0 t))
    (h₁ : IsCoCartesianEdge p (X.δ 1 t)) : IsCoCartesianEdge p (X.δ 2 t) := by
  have := SSet.ChainColimit.quasicategory_stdSimplex.{u} 1
  have sq := IsPullback.of_hasPullback p (SSet.yonedaEquiv.symm f)
  let i₁ : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
  obtain ⟨t', ht'₁, ht'₂⟩ := exists_app_of_isPullback sq t ((Δ[1] : SSet.{u}).σ 1 i₁) (by
    rw [σ_naturality_apply, ← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply, hf])
  rw [← ht'₁, ← δ_naturality_apply] at h₀ h₁ ⊢
  rw [isCoCartesianEdge_app_iff_of_isPullback hp sq] at h₀ h₁ ⊢
  refine isCoCartesianEdge_first_of_quasicategory (innerFibration_of_isPullback sq hp.1) t'
    (s := (Δ[1] : SSet.{u}).δ 0 i₁) ?_ h₀ h₁
  rw [δ_naturality_apply, ht'₂]
  exact δ_comp_σ_of_le_apply (n := 0) (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _

/-! ### Vertical homotopies -/

/-- A homotopy over the constant homotopy of a map to the base with coCartesian components: it
connects maps that carry the same edges to coCartesian edges. -/
theorem isCoCartesianEdge_iff_of_verticalHomotopy (hp : IsCoCartesianFibration p) {K : SSet.{u}}
    (H : K ⊗ Δ[1] ⟶ X) (b : K ⟶ S) (hH : H ≫ p = fst _ _ ≫ b)
    (hc : ∀ k : K _⦋0⦌, IsCoCartesianEdge p
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H))) (e : K _⦋1⦌) :
    IsCoCartesianEdge p ((ι₀ ≫ H).app _ e) ↔ IsCoCartesianEdge p ((ι₁ ≫ H).app _ e) := by
  let i₁ : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
  let t₁ : X _⦋2⦌ := H.app _ ((K.σ 1 e, (Δ[1] : SSet.{u}).σ 0 i₁) : (K ⊗ Δ[1]).obj _)
  let t₂ : X _⦋2⦌ := H.app _ ((K.σ 0 e, (Δ[1] : SSet.{u}).σ 1 i₁) : (K ⊗ Δ[1]).obj _)
  -- values of `H` on edges, through their two coordinates
  have key : ∀ (k : K _⦋1⦌) (j : (Δ[1] : SSet.{u}) _⦋1⦌) (k' : K _⦋1⦌)
      (j' : (Δ[1] : SSet.{u}) _⦋1⦌), k = k' → j = j' →
      H.app _ ((k, j) : (K ⊗ Δ[1]).obj _) = H.app _ ((k', j') : (K ⊗ Δ[1]).obj _) := by
    rintro k j _ _ rfl rfl
    rfl
  have hconst : ∀ (k : K _⦋0⦌), SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H) =
      H.app _ ((K.σ 0 k, i₁) : (K ⊗ Δ[1]).obj _) := fun k => by
    rw [component_eq]
    refine key _ _ _ _ ?_ rfl
    change K.map _ k = K.map _ k
    rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 from Subsingleton.elim _ _]
  have hend₀ : (ι₀ ≫ H).app _ e = H.app _ ((e, (Δ[1] : SSet.{u}).σ 0
      (stdSimplex.obj₀Equiv.symm 0)) : (K ⊗ Δ[1]).obj _) := by
    refine key _ _ _ _ rfl ?_
    exact stdSimplex.ext _ _ fun i => rfl
  have hend₁ : (ι₁ ≫ H).app _ e = H.app _ ((e, (Δ[1] : SSet.{u}).σ 0
      (stdSimplex.obj₀Equiv.symm 1)) : (K ⊗ Δ[1]).obj _) := by
    refine key _ _ _ _ rfl ?_
    exact stdSimplex.ext _ _ fun i => rfl
  have ht : ∀ (k : K _⦋2⦌) (j : (Δ[1] : SSet.{u}) _⦋2⦌) (i : Fin 3),
      X.δ i (H.app _ ((k, j) : (K ⊗ Δ[1]).obj _)) =
        H.app _ ((K.δ i k, (Δ[1] : SSet.{u}).δ i j) : (K ⊗ Δ[1]).obj _) := fun k j i =>
    (δ_naturality_apply H i _).symm
  have hd₁ : X.δ 1 t₁ = X.δ 1 t₂ := by
    rw [ht, ht]
    refine key _ _ _ _ ?_ ?_
    · exact (δ_comp_σ_self_apply (n := 1) 1 e).trans (δ_comp_σ_succ_apply (n := 1) 0 e).symm
    · exact (δ_comp_σ_succ_apply (n := 1) 0 i₁).trans (δ_comp_σ_self_apply (n := 1) 1 i₁).symm
  have hb : p.app _ t₁ = S.σ 1 (b.app _ e) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hH _) _).trans ?_
    exact σ_naturality_apply b 1 e
  have a₂ : X.δ 2 t₁ = (ι₀ ≫ H).app _ e := by
    rw [hend₀, ht]
    refine key _ _ _ _ (δ_comp_σ_succ_apply (n := 1) 1 e) ?_
    refine (δ_comp_σ_of_gt_apply (n := 0) (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) i₁).trans
      (congrArg _ stdSimplex_δ_one_id)
  have a₀ : X.δ 0 t₁ = SSet.yonedaEquiv (lift (SSet.const (K.δ 0 e)) (𝟙 Δ[1]) ≫ H) := by
    rw [hconst, ht]
    exact key _ _ _ _
      (δ_comp_σ_of_le_apply (n := 0) (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl e)
      (δ_comp_σ_self_apply (n := 1) 0 i₁)
  have b₂ : X.δ 2 t₂ = SSet.yonedaEquiv (lift (SSet.const (K.δ 1 e)) (𝟙 Δ[1]) ≫ H) := by
    rw [hconst, ht]
    exact key _ _ _ _
      (δ_comp_σ_of_gt_apply (n := 0) (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) e)
      (δ_comp_σ_succ_apply (n := 1) 1 i₁)
  have b₀ : X.δ 0 t₂ = (ι₁ ≫ H).app _ e := by
    rw [hend₁, ht]
    refine key _ _ _ _ (δ_comp_σ_self_apply (n := 1) 0 e) ?_
    exact (δ_comp_σ_of_le_apply (n := 0) (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl i₁).trans
      (congrArg _ stdSimplex_δ_zero_id)
  constructor
  · intro h
    have hd : IsCoCartesianEdge p (X.δ 1 t₁) :=
      isCoCartesianEdge_long hp t₁ (by rw [a₂]; exact h) (by rw [a₀]; exact hc _)
    exact b₀ ▸ isCoCartesianEdge_second hp t₂ (by rw [b₂]; exact hc _) (hd₁ ▸ hd)
  · intro h
    have hd : IsCoCartesianEdge p (X.δ 1 t₂) :=
      isCoCartesianEdge_long hp t₂ (by rw [b₂]; exact hc _) (by rw [b₀]; exact h)
    exact a₂ ▸ isCoCartesianEdge_first hp t₁ hb (by rw [a₀]; exact hc _) (hd₁.symm ▸ hd)

/-! ### Recognising coCartesian fibrations -/

/-- A map whose base changes to all simplices are coCartesian fibrations is one. -/
theorem isCoCartesianFibration_of_forall_pullback (p : X ⟶ S)
    (h : ∀ (n : ℕ) (τ : Δ[n] ⟶ S), IsCoCartesianFibration (pullback.snd p τ)) :
    IsCoCartesianFibration p := by
  have hinner : InnerFibration p := by
    refine ⟨fun _ _ _ hi => ?_⟩
    induction hi with | @intro n i h0 hn => ?_
    refine ⟨fun {σ₀ τ} sq => ?_⟩
    have := (h (n + 2) τ).1
    have : HasLiftingProperty Λ[n + 2, i].ι (pullback.snd p τ) :=
      (mem_innerFibrations _) _ (innerHornInclusions.intro i h0 hn)
    have sq' : CommSq (pullback.lift σ₀ Λ[n + 2, i].ι sq.w) Λ[n + 2, i].ι (pullback.snd p τ)
        (𝟙 _) := ⟨by rw [pullback.lift_snd, Category.comp_id]⟩
    exact ⟨⟨⟨sq'.lift ≫ pullback.fst p τ, by rw [sq'.fac_left_assoc, pullback.lift_fst],
      by rw [Category.assoc, pullback.condition, sq'.fac_right_assoc, Category.id_comp]⟩⟩⟩
  refine ⟨hinner, fun x f hxf => ?_⟩
  let φ := SSet.yonedaEquiv.symm f
  have sq := IsPullback.of_hasPullback p φ
  obtain ⟨x₁, hx₁, hx₁'⟩ := exists_app_of_isPullback sq x
    ((Δ[1] : SSet.{u}).δ 1 (SSet.yonedaEquiv (𝟙 _)))
    (by rw [δ_naturality_apply, ← SSet.yonedaEquiv_comp, Category.id_comp,
      Equiv.apply_symm_apply, hxf])
  obtain ⟨a, ha₁, hap, ha⟩ := (h 1 φ).2 x₁ (SSet.yonedaEquiv (𝟙 _)) hx₁'.symm
  refine ⟨(pullback.fst p φ).app _ a, by rw [← δ_naturality_apply, ha₁, hx₁], ?_,
    fun n σ₀ τ w hd => ?_⟩
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) a).trans ?_
    change φ.app _ ((pullback.snd p φ).app _ a) = f
    rw [hap, ← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have hτ : initialEdgeMap n ≫ τ = φ := by
    rw [initialEdgeMap_comp]
    refine congrArg SSet.yonedaEquiv.symm ?_
    refine ((ConcreteCategory.congr_hom (NatTrans.congr_app w.symm _) (hornInitialEdge n)).trans
      (congrArg (p.app _) hd)).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) a).trans ?_
    change φ.app _ ((pullback.snd p φ).app _ a) = f
    rw [hap, ← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have sq' := IsPullback.of_hasPullback p τ
  let Φ : pullback p φ ⟶ pullback p τ := pullback.lift (pullback.fst p φ)
    (pullback.snd p φ ≫ initialEdgeMap n) (by rw [Category.assoc, hτ, pullback.condition])
  have sqΦ : IsPullback Φ (pullback.snd p φ) (pullback.snd p τ) (initialEdgeMap n) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) sq'
    rw [pullback.lift_fst, hτ]
    exact sq
  refine exists_fill_of_isPullback sq' σ₀ w
    ((isCoCartesianEdge_app_iff_of_isPullback (h (n + 2) τ) sqΦ a).2 ha) ?_ (hd.trans ?_)
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app sqΦ.w _) a).trans ?_
    change (initialEdgeMap n).app _ ((pullback.snd p φ).app _ a) = _
    rw [hap, ← SSet.yonedaEquiv_comp, Category.id_comp, initialEdgeMap, Equiv.apply_symm_apply]
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst (pullback.fst p φ)
      (pullback.snd p φ ≫ initialEdgeMap n) _ : Φ ≫ pullback.fst p τ = _) _) a).symm

/-- An edge of a retract over the base is coCartesian when its image is. -/
theorem isCoCartesianEdge_of_retract {E : SSet.{u}} {q : E ⟶ S} (i : X ⟶ E) (r : E ⟶ X)
    (hi : i ≫ q = p) (hr : r ≫ p = q) (hir : i ≫ r = 𝟙 X) {e : X _⦋1⦌}
    (he : IsCoCartesianEdge q (i.app _ e)) : IsCoCartesianEdge p e := by
  intro n σ₀ τ w hd
  obtain ⟨σ, hσ, hσp⟩ := he n (σ₀ ≫ i) τ (by rw [Category.assoc, hi, w]) (congrArg (i.app _) hd)
  exact ⟨σ ≫ r, by rw [reassoc_of% hσ, hir, Category.comp_id],
    by rw [Category.assoc, hr, hσp]⟩

/-- A retract of a coCartesian fibration over the base, through an idempotent that preserves
coCartesian edges, is a coCartesian fibration, whose coCartesian edges are those with a
coCartesian image. -/
theorem isCoCartesianFibration_of_retract {E : SSet.{u}} {q : E ⟶ S}
    (hq : IsCoCartesianFibration q) (i : X ⟶ E) (r : E ⟶ X) (hi : i ≫ q = p) (hr : r ≫ p = q)
    (hir : i ≫ r = 𝟙 X)
    (hpres : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge q (i.app _ (r.app _ e))) :
    IsCoCartesianFibration p := by
  refine ⟨⟨fun _ _ f hf => ⟨fun {σ₀ τ} sq => ?_⟩⟩, fun x f hxf => ?_⟩
  · have := hq.1.mem f hf
    have sq' : CommSq (σ₀ ≫ i) f q τ := ⟨by rw [Category.assoc, hi, sq.w]⟩
    exact ⟨⟨⟨sq'.lift ≫ r, by
        rw [sq'.fac_left_assoc, Category.assoc, hir, Category.comp_id],
      by rw [Category.assoc, hr, sq'.fac_right]⟩⟩⟩
  · have hri : ∀ {d} (x : X.obj d), r.app d (i.app d x) = x := fun x =>
      ConcreteCategory.congr_hom (NatTrans.congr_app hir _) x
    obtain ⟨e, he₁, hep, he⟩ := hq.2 (i.app _ x) f (by
      rw [hxf, ← hi]
      rfl)
    refine ⟨r.app _ e, by rw [← δ_naturality_apply, he₁, hri], ?_,
      isCoCartesianEdge_of_retract i r hi hr hir (hpres e he)⟩
    rw [← hep, ← hr]
    rfl

/-- The coCartesian edges of such a retract are those with a coCartesian image. -/
theorem isCoCartesianEdge_iff_of_retract {E : SSet.{u}} {q : E ⟶ S}
    (hq : IsCoCartesianFibration q) (i : X ⟶ E) (r : E ⟶ X) (hi : i ≫ q = p) (hr : r ≫ p = q)
    (hir : i ≫ r = 𝟙 X)
    (hpres : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge q (i.app _ (r.app _ e)))
    (a : X _⦋1⦌) : IsCoCartesianEdge p a ↔ IsCoCartesianEdge q (i.app _ a) := by
  refine ⟨fun ha => ?_, isCoCartesianEdge_of_retract i r hi hr hir⟩
  have hp : IsCoCartesianFibration p :=
    isCoCartesianFibration_of_retract hq i r hi hr hir hpres
  have hri : ∀ {d} (x : X.obj d), r.app d (i.app d x) = x := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hir _) x
  have hpq : ∀ {d} (x : X.obj d), q.app d (i.app d x) = p.app d x := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hi _) x
  obtain ⟨e, he₁, hep, he⟩ := hq.2 (i.app _ (X.δ 1 a)) (p.app _ a) (by
    rw [hpq, δ_naturality_apply])
  have hc : IsCoCartesianEdge q (i.app _ (r.app _ e)) := hpres e he
  have hra : IsCoCartesianEdge p (r.app _ e) := isCoCartesianEdge_of_retract i r hi hr hir hc
  obtain ⟨t, ht₂, ht₁, htp⟩ := hra.exists_two_simplex a
    (by rw [← δ_naturality_apply, he₁, hri]) (S.σ 1 (p.app _ a))
    ((δ_comp_σ_succ_apply (n := 1) 1 _).trans (by rw [← hep, ← hr]; rfl))
    (δ_comp_σ_self_apply (n := 1) 1 _)
  have hd : IsCoCartesianEdge p (X.δ 0 t) :=
    isCoCartesianEdge_second hp t (ht₂ ▸ hra) (ht₁ ▸ ha)
  -- the comparison edge is vertical and invertible, so its image is coCartesian
  have := hp.1
  obtain ⟨I⟩ := hd.invStruct_of_degenerate (s := S.δ 0 (p.app _ a)) (by
    rw [δ_naturality_apply, htp]
    exact δ_comp_σ_of_le_apply (n := 0) (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _)
  have hid : IsCoCartesianEdge q (i.app _ (X.δ 0 t)) :=
    isCoCartesianEdge_of_vertical_invertible hq ((Edge.mk' (X.δ 0 t)).map i)
      ⟨(I.map i).inv, (I.map i).inv, ⟨(I.map i).homInvId⟩, ⟨(I.map i).invHomId⟩⟩
      (s := S.δ 0 (p.app _ a)) (by
        change q.app _ (i.app _ (X.δ 0 t)) = _
        rw [hpq, δ_naturality_apply, htp]
        exact δ_comp_σ_of_le_apply (n := 0) (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _)
  have := isCoCartesianEdge_long hq (i.app _ t)
    (by rw [← δ_naturality_apply, ht₂]; exact hc) (by rw [← δ_naturality_apply]; exact hid)
  rwa [← δ_naturality_apply, ht₁] at this

end InfinityCat.Straightening
