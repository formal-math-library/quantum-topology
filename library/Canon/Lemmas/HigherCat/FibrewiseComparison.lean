import Canon.Lemmas.HigherCat.LoopClasses
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# Homotopy fibres of a comparison, fibre by fibre

Let `φ₁ ≫ rL = rW ≫ φ₀` be a square of Kan complexes in which `rW` and `rL` are Kan fibrations.
Over a point `w` of the base it restricts to a map from the fibre of `rW` at `w` to the fibre of
`rL` at its image. When the homotopy fibres of these maps are nonempty, or connected, so are those
of the comparison `W₁ ⟶ hoPullback φ₀ rL`: every path to a point of a fibre moves into the fibre
along a lift of its projection.

## Main definitions and results

* `HigherCat.surjective_mapπ₀_fibre`: fibres of a map of fibrations meet all components.
* `HigherCat.squareFibreMap`: the map of fibres of a square.
* `HigherCat.nonempty_hoPullback_lift_of_fibres`: nonempty homotopy fibres.
* `HigherCat.subsingleton_π₀_hoPullback_lift_of_fibres`: connected homotopy fibres.
* `HigherCat.subsingleton_π₀_hoPullback_lift_of_injective`: the criterion on components and loops.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace HigherCat

variable {X Y : SSet.{u}}

/-- Homotopy fibres over one component have the same components. -/
theorem nonempty_π₀_hoPullback_equiv [SSet.KanComplex X] [SSet.KanComplex Y] (f : X ⟶ Y)
    {b b' : Δ[0] ⟶ Y}
    (h : SSet.π₀.mk (SSet.yonedaEquiv b) = SSet.π₀.mk (SSet.yonedaEquiv b')) :
    Nonempty (SSet.π₀ (hoPullback f b) ≃ SSet.π₀ (hoPullback f b')) := by
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq Y h
  exact ⟨hoPullback.pathEquiv f (SSet.yonedaEquiv.symm e.edge)
    (by rw [Category.comp_id, intervalVertex_zero_comp_edge, const_yonedaEquiv])
    (by rw [Category.comp_id, intervalVertex_one_comp_edge, const_yonedaEquiv])⟩

/-- A map that is injective on components and surjective on components of loops at every point
has connected homotopy fibres. -/
theorem subsingleton_π₀_hoPullback_of_injective [SSet.KanComplex X] [SSet.KanComplex Y]
    (f : X ⟶ Y) (b : Δ[0] ⟶ Y) (hinj : Function.Injective (SSet.mapπ₀ f))
    (hsurj : ∀ x : Δ[0] ⟶ X, Function.Surjective (SSet.mapπ₀ (pathsMap f x x))) :
    Subsingleton (SSet.π₀ (hoPullback f b)) := by
  rcases isEmpty_or_nonempty ((hoPullback f b) _⦋0⦌) with hf | ⟨⟨v⟩⟩
  · exact ⟨fun s => hf.elim (SSet.π₀.mk_surjective s).choose⟩
  let x : Δ[0] ⟶ X := SSet.const ((hoPullback.fst f b).app _ v)
  have hb : SSet.π₀.mk (SSet.yonedaEquiv (x ≫ f)) = SSet.π₀.mk (SSet.yonedaEquiv b) := by
    rw [SSet.const_comp, SSet.yonedaEquiv_const]
    exact SSet.π₀.sound ((pathEdge f b v).ofEq rfl (congrArg _ (eq_of_point _ _)))
  have := subsingleton_π₀_hoPullback_self f x (fun y hy => hinj (by
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hy, ← SSet.yonedaEquiv_comp])) (hsurj x)
  obtain ⟨e⟩ := nonempty_π₀_hoPullback_equiv f hb
  exact e.symm.injective.subsingleton

/-- Edges with equal classes still have equal classes with their ends renamed. -/
theorem edgeHom_ofEq_congr {x y x' y' : X _⦋0⦌} {e e' : SSet.Edge x y}
    (h : edgeHom e = edgeHom e') (hx : x = x') (hy : y = y') :
    edgeHom (e.ofEq hx hy) = edgeHom (e'.ofEq hx hy) := by
  subst hx hy
  exact h

/-- Two edges with one start and one image under a fibration differ by an edge over the image of
their end. -/
theorem exists_edgeHom_comp_over (p : X ⟶ Y) [Fibration p] {x₀ x₁ x₂ : X _⦋0⦌}
    (d : SSet.Edge x₀ x₁) (d' : SSet.Edge x₀ x₂) (h : p.app _ d.edge = p.app _ d'.edge) :
    ∃ d'' : SSet.Edge x₁ x₂, p.app _ d''.edge = Y.σ 0 (p.app _ x₁) ∧
      edgeHom d ≫ edgeHom d'' = edgeHom d' := by
  let τ := Y.σ 1 (p.app _ d.edge)
  have hτ₂ : Y.δ 2 τ = p.app _ d.edge := Y.δ_comp_σ_succ_apply (i := (1 : Fin 2)) _
  have hτ₁ : Y.δ 1 τ = p.app _ d'.edge :=
    (Y.δ_comp_σ_self_apply (i := (1 : Fin 2)) _).trans h
  have hτ₀ : Y.δ 0 τ = Y.σ 0 (p.app _ x₁) := by
    refine (Y.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans ?_
    rw [← SSet.δ_naturality_apply, d.tgt_eq]
  obtain ⟨t, ht₂, ht₁, ht⟩ := (leftFibrations_of_fibration p).exists_triangle d.edge d'.edge τ
    (d.src_eq.trans d'.src_eq.symm) hτ₂ hτ₁
  let d'' : SSet.Edge x₁ x₂ := SSet.Edge.mk (X.δ 0 t)
    ((SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) t).symm.trans
      ((congrArg (X.δ 0) ht₂).trans d.tgt_eq))
    ((SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl t).symm.trans
      ((congrArg (X.δ 0) ht₁).trans d'.tgt_eq))
  refine ⟨d'', ?_, edgeHom_comp_of_triangle t d d'' d' ht₂ rfl ht₁⟩
  change p.app _ (X.δ 0 t) = _
  rw [SSet.δ_naturality_apply, ht, hτ₀]

section Fibres

variable {W P B F G : SSet.{u}} [SSet.KanComplex W] [SSet.KanComplex P] {σ : W ⟶ P} {p : W ⟶ B}
  {q : P ⟶ B} [Fibration p] [Fibration q] (h : σ ≫ q = p) {w : Δ[0] ⟶ B} {k : F ⟶ W}
  {tF : F ⟶ Δ[0]} (sqF : IsPullback k tF p w) {k' : G ⟶ P} {tG : G ⟶ Δ[0]}
  (sqG : IsPullback k' tG q w) (g : F ⟶ G) (hg : g ≫ k' = k ≫ σ)

include h sqF sqG in
/-- **A map of fibrations over one base, fibre by fibre.** The homotopy fibre of the map of fibres
at a point meets every component of the homotopy fibre of the map at the image of the point. -/
theorem surjective_mapπ₀_fibre (l : Δ[0] ⟶ G) :
    Function.Surjective (SSet.mapπ₀ (hoPullback.map (f := g) (g := l) (f' := σ) (g' := l ≫ k')
      k (𝟙 _) k' hg (Category.id_comp _).symm)) := by
  have := kanComplex_stdSimplex_zero.{u}
  have : Fibration tG := fibration_of_isPullback sqG
  have : SSet.KanComplex G := CobordismProgram.kanComplex_of_fibration tG
  intro s
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective s
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 Δ[0])
  let x := (hoPullback.fst σ (l ≫ k')).app _ v
  let e : SSet.Edge (σ.app _ x) ((l ≫ k').app _ o) :=
    (pathEdge σ (l ≫ k') v).ofEq rfl (congrArg _ (eq_of_point _ _))
  have hq : ∀ z, q.app _ (σ.app _ z) = p.app (op ⦋0⦌) z := fun z =>
    congrArg (fun m => m.app _ z) h
  have hG : ∀ y, q.app (op ⦋0⦌) (k'.app _ y) = w.app _ o := fun y =>
    (congrArg (fun m => m.app _ y) sqG.w).trans
      (congrArg (fun z => w.app _ z) (eq_of_point (tG.app _ y) o))
  -- lift the projection of the path, and take the rest of it
  obtain ⟨a, ha, hpa⟩ := FusionFieldTheory.exists_edge_lift p (q.app _ e.edge) x
    (by rw [← hq, ← SSet.δ_naturality_apply, e.src_eq])
  let d : SSet.Edge x (W.δ 0 a) := SSet.Edge.mk a ha rfl
  have hd : q.app _ (d.map σ).edge = q.app _ e.edge :=
    (congrArg (fun m => m.app _ a) h).trans hpa
  have hx : p.app _ (W.δ 0 a) = w.app _ o := by
    rw [SSet.δ_naturality_apply, hpa, ← SSet.δ_naturality_apply, e.tgt_eq]
    exact hG _
  have hw : SSet.const (w.app _ o) = w := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, const_yonedaEquiv]
  obtain ⟨d'', hd'', hcomp⟩ := exists_edgeHom_comp_over q (d.map σ) e hd
  -- the end in the fibre of the first fibration
  let X' : Δ[0] ⟶ F := sqF.lift (SSet.const (W.δ 0 a)) (𝟙 _)
    (by rw [SSet.const_comp, hx, hw, Category.id_comp])
  let x' := SSet.yonedaEquiv X'
  have hx' : k.app _ x' = W.δ 0 a := by
    rw [← SSet.yonedaEquiv_comp, sqF.lift_fst, SSet.yonedaEquiv_const]
  -- the rest of the path in the fibre of the second
  let D : Δ[1] ⟶ G := sqG.lift (SSet.yonedaEquiv.symm d''.edge)
    (SSet.stdSimplex.isTerminalObj₀.from _) (by
      rw [SSet.yonedaEquiv_symm_comp, hd'', FusionFieldTheory.yonedaEquiv_symm_σ, hq, hx]
      conv_rhs => rw [← hw, SSet.comp_const])
  have hD : k'.app _ (SSet.yonedaEquiv D) = d''.edge := by
    rw [← SSet.yonedaEquiv_comp, sqG.lift_fst, Equiv.apply_symm_apply]
  have hinj : ∀ y y' : G _⦋0⦌, k'.app _ y = k'.app _ y' → y = y' := fun y y' hy => by
    apply SSet.yonedaEquiv.symm.injective
    refine sqG.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hy]
  have hgk : k'.app _ (g.app _ x') = σ.app _ (W.δ 0 a) :=
    (congrArg (fun m => m.app _ x') hg).trans (congrArg (fun z => σ.app _ z) hx')
  let ε : SSet.Edge (g.app _ x') (l.app _ o) := SSet.Edge.mk (SSet.yonedaEquiv D)
    (hinj _ _ (by rw [SSet.δ_naturality_apply, hD, d''.src_eq, hgk]))
    (hinj _ _ (by rw [SSet.δ_naturality_apply, hD, d''.tgt_eq]; rfl))
  obtain ⟨t, ht₁, ht₂, ht⟩ := exists_pathClass_eq (a := g) (b := l) (x := x') (y := o) (edgeHom ε)
  let m : hoPullback g l ⟶ hoPullback σ (l ≫ k') :=
    hoPullback.map k (𝟙 _) k' hg (Category.id_comp _).symm
  have hm₁ : (hoPullback.fst σ (l ≫ k')).app _ (m.app _ t) = W.δ 0 a :=
    (congrArg (fun μ => μ.app (op ⦋0⦌) t) (hoPullback.map_fst .. :
      m ≫ hoPullback.fst σ (l ≫ k') = hoPullback.fst g l ≫ k)).trans
      ((congrArg (fun z => k.app _ z) ht₁).trans hx')
  have hm : pathClass (m.app _ t) hm₁ (eq_of_point _ o) = edgeHom d'' := by
    have key := edgeHom_ofEq_congr (congrArg ((hoMap k').map ·) ht) hgk rfl
    refine (congrArg edgeHom (SSet.Edge.ext ?_)).trans (key.trans
      (congrArg edgeHom (SSet.Edge.ext hD)))
    change SSet.yonedaEquiv (pathSpace.toHom (SSet.yonedaEquiv.symm (m.app _ t) ≫
        hoPullback.path σ (l ≫ k'))) =
      k'.app _ (SSet.yonedaEquiv (pathSpace.toHom (SSet.yonedaEquiv.symm t ≫ hoPullback.path g l)))
    rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, hoPullback.map_path, ← Category.assoc,
      pathSpace.toHom_comp_map, SSet.yonedaEquiv_comp]
  refine ⟨SSet.π₀.mk t, ((π₀_mk_eq_iff_pathClass (x := x) rfl (eq_of_point _ o) hm₁
    (eq_of_point _ o)).2 ⟨edgeHom d, 𝟙 _, ?_⟩).symm⟩
  rw [hoMap_id]
  exact (Category.comp_id (edgeHom e)).trans
    (hcomp.symm.trans (congrArg (edgeHom (d.map σ) ≫ ·) hm.symm))

end Fibres

variable {W₁ W₀ L₁ L₀ : SSet.{u}} [SSet.KanComplex W₁] [SSet.KanComplex W₀] [SSet.KanComplex L₁]
  [SSet.KanComplex L₀] {φ₁ : W₁ ⟶ L₁} {φ₀ : W₀ ⟶ L₀} {rW : W₁ ⟶ W₀} {rL : L₁ ⟶ L₀}
  [Fibration rL] (hφ : φ₁ ≫ rL = rW ≫ φ₀)

/-- The map from the fibre at a point of the base to the fibre at its image. -/
abbrev squareFibreMap (w : Δ[0] ⟶ W₀) : pullback rW w ⟶ pullback rL (w ≫ φ₀) :=
  pullback.map rW w rL (w ≫ φ₀) φ₁ (𝟙 _) φ₀ hφ.symm (Category.id_comp _).symm

/-- The fibre at the image of a point as points of the homotopy fibre product. -/
abbrev fibreIncl (φ₀ : W₀ ⟶ L₀) (rL : L₁ ⟶ L₀) (w : Δ[0] ⟶ W₀) :
    pullback rL (w ≫ φ₀) ⟶ hoPullback φ₀ rL :=
  hoPullback.lift (a := pullback.snd rL (w ≫ φ₀) ≫ w) (b := pullback.fst rL (w ≫ φ₀))
    ((Category.assoc _ _ _).trans pullback.condition.symm)

omit [SSet.KanComplex W₁] [SSet.KanComplex W₀] [SSet.KanComplex L₁] [SSet.KanComplex L₀]
  [Fibration rL] in
/-- The maps of fibres restrict the comparison. -/
theorem squareFibreMap_fibreIncl (w : Δ[0] ⟶ W₀) :
    squareFibreMap hφ w ≫ fibreIncl φ₀ rL w = pullback.fst rW w ≫ hoPullback.lift hφ.symm := by
  rw [hoPullback.comp_lift, hoPullback.comp_lift]
  refine hoPullback.lift_congr _ ?_ (pullback.lift_fst _ _ _)
  rw [pullback.lift_snd_assoc, Category.comp_id, pullback.condition]

omit [SSet.KanComplex W₀] [SSet.KanComplex L₁] [SSet.KanComplex L₀] in
/-- Every component of the homotopy fibre product meets a fibre. -/
theorem exists_π₀_mk_fibreIncl_eq (u : Δ[0] ⟶ hoPullback φ₀ rL) :
    ∃ (w : Δ[0] ⟶ W₀) (l : Δ[0] ⟶ pullback rL (w ≫ φ₀)),
      SSet.π₀.mk (SSet.yonedaEquiv (l ≫ fibreIncl φ₀ rL w)) =
        SSet.π₀.mk (SSet.yonedaEquiv u) := by
  have hj := isWeakEquivalence_hoPullback_lift_of_isPullback (IsPullback.of_hasPullback rL φ₀)
  obtain ⟨s, hs⟩ := hj.bijective_mapπ₀.2 (SSet.π₀.mk (SSet.yonedaEquiv u))
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective s
  let T : Δ[0] ⟶ pullback rL φ₀ := SSet.const t
  refine ⟨T ≫ pullback.snd rL φ₀, pullback.lift (T ≫ pullback.fst rL φ₀) (𝟙 _)
    (by simp [pullback.condition]), ?_⟩
  rw [← hs, SSet.mapπ₀_mk, ← const_yonedaEquiv T, SSet.yonedaEquiv_const,
    ← SSet.yonedaEquiv_const ((hoPullback.lift _).app _ t), ← SSet.const_comp]
  refine congrArg (fun m => SSet.π₀.mk (SSet.yonedaEquiv m)) ?_
  rw [hoPullback.comp_lift, hoPullback.comp_lift]
  exact hoPullback.lift_congr _ (by rw [pullback.lift_snd_assoc, Category.id_comp])
    (pullback.lift_fst _ _ _)

/-- **Nonempty homotopy fibres of the comparison.** -/
theorem nonempty_hoPullback_lift_of_fibres (u : Δ[0] ⟶ hoPullback φ₀ rL)
    (h : ∀ (w : Δ[0] ⟶ W₀) (l : Δ[0] ⟶ pullback rL (w ≫ φ₀)),
      SSet.π₀.mk (SSet.yonedaEquiv (l ≫ fibreIncl φ₀ rL w)) =
        SSet.π₀.mk (SSet.yonedaEquiv u) →
      Nonempty ((hoPullback (squareFibreMap hφ w) l) _⦋0⦌)) :
    Nonempty ((hoPullback (hoPullback.lift hφ.symm) u) _⦋0⦌) := by
  have := kanComplex_hoPullback φ₀ rL
  obtain ⟨w, l, hwl⟩ := exists_π₀_mk_fibreIncl_eq u
  obtain ⟨v⟩ := h w l hwl
  obtain ⟨e⟩ := nonempty_π₀_hoPullback_equiv (hoPullback.lift hφ.symm) hwl
  obtain ⟨t, -⟩ := SSet.π₀.mk_surjective (e (SSet.π₀.mk ((hoPullback.map (pullback.fst rW w)
    (𝟙 _) (fibreIncl φ₀ rL w) (squareFibreMap_fibreIncl hφ w)
    (Category.id_comp _).symm).app _ v)))
  exact ⟨t⟩

/-- **Connected homotopy fibres of the comparison.** -/
theorem subsingleton_π₀_hoPullback_lift_of_fibres [Fibration rW] (u : Δ[0] ⟶ hoPullback φ₀ rL)
    (h : ∀ (w : Δ[0] ⟶ W₀) (l : Δ[0] ⟶ pullback rL (w ≫ φ₀)),
      SSet.π₀.mk (SSet.yonedaEquiv (l ≫ fibreIncl φ₀ rL w)) =
        SSet.π₀.mk (SSet.yonedaEquiv u) →
      Subsingleton (SSet.π₀ (hoPullback (squareFibreMap hφ w) l))) :
    Subsingleton (SSet.π₀ (hoPullback (hoPullback.lift hφ.symm) u)) := by
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_hoPullback φ₀ rL
  obtain ⟨w, l, hwl⟩ := exists_π₀_mk_fibreIncl_eq u
  have := h w l hwl
  let P := pullback φ₀ rL
  let j : P ⟶ hoPullback φ₀ rL := hoPullback.lift pullback.condition
  have hj : IsWeakEquivalence j :=
    isWeakEquivalence_hoPullback_lift_of_isPullback (IsPullback.of_hasPullback φ₀ rL).flip
  have : Fibration (pullback.fst φ₀ rL) :=
    fibration_of_isPullback (IsPullback.of_hasPullback φ₀ rL).flip
  have : SSet.KanComplex P := CobordismProgram.kanComplex_of_fibration (pullback.fst φ₀ rL)
  let σ : W₁ ⟶ P := pullback.lift rW φ₁ hφ.symm
  let κ : pullback rL (w ≫ φ₀) ⟶ P := pullback.lift (pullback.snd _ _ ≫ w) (pullback.fst _ _)
    ((Category.assoc _ _ _).trans pullback.condition.symm)
  have hg : squareFibreMap hφ w ≫ κ = pullback.fst rW w ≫ σ := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst,
        pullback.lift_snd_assoc, Category.comp_id, pullback.condition]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd]
      exact pullback.lift_fst _ _ _
  have sqG : IsPullback κ (pullback.snd rL (w ≫ φ₀)) (pullback.fst φ₀ rL) w :=
    IsPullback.of_right
      (by rw [pullback.lift_snd]; exact IsPullback.of_hasPullback rL (w ≫ φ₀))
      (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback φ₀ rL).flip
  have hsur := surjective_mapπ₀_fibre (pullback.lift_fst _ _ hφ.symm)
    (IsPullback.of_hasPullback rW w) sqG (squareFibreMap hφ w) hg l
  have hσ : Subsingleton (SSet.π₀ (hoPullback σ (l ≫ κ))) := hsur.subsingleton
  have hm := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id W₁)
    (isWeakEquivalence_id Δ[0]) hj (f := σ) (g := l ≫ κ) (f' := hoPullback.lift hφ.symm)
    (g' := l ≫ fibreIncl φ₀ rL w)
    (by rw [Category.id_comp, hoPullback.comp_lift]
        exact hoPullback.lift_congr _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _))
    (by rw [Category.id_comp, Category.assoc, hoPullback.comp_lift]
        exact congrArg (l ≫ ·)
          (hoPullback.lift_congr _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)))
  have := hm.bijective_mapπ₀.2.subsingleton
  obtain ⟨e⟩ := nonempty_π₀_hoPullback_equiv (hoPullback.lift hφ.symm) hwl
  exact e.symm.injective.subsingleton

/-- **The criterion on components and loops.** When the maps of fibres are injective on components
and surjective on components of loops, the homotopy fibres of the comparison are connected. -/
theorem subsingleton_π₀_hoPullback_lift_of_injective [Fibration rW]
    (hinj : ∀ w : Δ[0] ⟶ W₀, Function.Injective (SSet.mapπ₀ (squareFibreMap hφ w)))
    (hsurj : ∀ (w : Δ[0] ⟶ W₀) (x : Δ[0] ⟶ pullback rW w),
      Function.Surjective (SSet.mapπ₀ (pathsMap (squareFibreMap hφ w) x x)))
    (u : Δ[0] ⟶ hoPullback φ₀ rL) :
    Subsingleton (SSet.π₀ (hoPullback (hoPullback.lift hφ.symm) u)) := by
  have := kanComplex_stdSimplex_zero.{u}
  refine subsingleton_π₀_hoPullback_lift_of_fibres hφ u fun w l _ => ?_
  have : Fibration (pullback.snd rW w) :=
    fibration_of_isPullback (IsPullback.of_hasPullback rW w)
  have : Fibration (pullback.snd rL (w ≫ φ₀)) :=
    fibration_of_isPullback (IsPullback.of_hasPullback rL (w ≫ φ₀))
  have := CobordismProgram.kanComplex_of_fibration (pullback.snd rW w)
  have := CobordismProgram.kanComplex_of_fibration (pullback.snd rL (w ≫ φ₀))
  exact subsingleton_π₀_hoPullback_of_injective _ l (hinj w) (hsurj w)

end HigherCat
