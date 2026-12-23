/-
The terms of the bar resolutions over a monad are free.
-/
import Canon.Lemmas.InfinityCat.BarResolution.Proofs.LeftModules
import Canon.Lemmas.InfinityCat.Monadicity.EvaluationTensored
import Canon.Lemmas.InfinityCat.Monadicity.ModuleSections
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# The terms of bar resolutions over monads

Let `m` be a module over a monad `T`.  A term of its bar resolution is the push of the values of
`m` at longer intervals along the inclusions of intervals.  Pushing the value at `[k]` along
`[1] → [k]` instead gives an object `x`, which the degeneracy of `[k + 1]` onto `[k]` maps to the
value at `[1]` of the term; as that degeneracy is inverse to a face, the image of this map under
`T` followed by the action is the coCartesian component from `T x`, so invertible: the term is
free on `x` (compare Lurie, *Higher algebra*, Proposition 4.7.3.14).

## Main results

* `InfinityCat.Monadicity.exists_free_barTerm`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.LocalizationExistence (pairEdge)

noncomputable section

namespace InfinityCat.Monadicity

open BarWedge

variable {C : SSet.{u}} {T : (monads C) _⦋0⦌}

/-- The last face of the marked entry of an edge over a monad. -/
theorem δ_zero_markedOf (a : (monadAction T) _⦋1⦌) :
    C.δ 0 (markedOf a) = markedOf ((monadAction T).δ 0 a) :=
  map_markedEntry_app_of_full pullback.condition (monadSection_comp T) a
    (SimplexCategory.δ (0 : Fin 2)) fun c _ =>
      congrArg (fun g => ((g.unop 0).toOrderHom (Fin.last _) : ℕ)) (c.map_id (1 : Fin 2))

/-- The first face of the marked entry of an edge that keeps the last vertex. -/
theorem δ_one_markedOf (a : (monadAction T) _⦋1⦌)
    (h : KeepsLast ((pullback.snd (evaluationAction C) (monadSection T)).app (op ⦋1⦌) a)) :
    C.δ 1 (markedOf a) = markedOf ((monadAction T).δ 1 a) := by
  refine map_markedEntry_app_of_full pullback.condition (monadSection_comp T) a
    (SimplexCategory.δ (1 : Fin 2)) ?_
  rintro c rfl
  exact congrArg Fin.val h

/-- An edge over a degenerate edge keeps the last vertex. -/
theorem keepsLast_σ (z : (NDelta.{u} 1) _⦋0⦌) : KeepsLast ((NDelta.{u} 1).σ 0 z) :=
  show _ = _ from congrArg
    (fun g : (show ComposableArrows (DeltaN.{u} 1)ᵒᵖ 0 from z).obj 0 ⟶ _ =>
      (g.unop 0).toOrderHom (Fin.last _))
    ((show ComposableArrows (DeltaN.{u} 1)ᵒᵖ 0 from z).map_id 0)

/-- The inclusion of `[1]` as the first interval, through the degeneracy of `[1 + k]` onto
`[0 + k]`. -/
def dropSecond (k : ℕ) : (⦋1 + k⦌ : SimplexCategory) ⟶ ⦋0 + k⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨min (if (i : ℕ) ≤ 1 then (i : ℕ) else (i : ℕ) - 1) (0 + k),
      Nat.lt_succ_of_le (min_le_right _ _)⟩, fun i j h => Fin.mk_le_mk.2 (by
        have h' : (i : ℕ) ≤ j := h
        split_ifs <;> omega)⟩

theorem dropSecond_apply {k : ℕ} (hk : 1 ≤ k) (i : Fin (1 + k + 1)) :
    ((dropSecond k).toOrderHom i : ℕ) = if (i : ℕ) ≤ 1 then (i : ℕ) else (i : ℕ) - 1 := by
  change min (if (i : ℕ) ≤ 1 then (i : ℕ) else (i : ℕ) - 1) (0 + k) = _
  have := i.isLt
  split_ifs <;> omega

/-- Simplices over a monad are determined by their values and their projections. -/
theorem monadAction_ext {n : ℕ} {s t : (monadAction T) _⦋n⦌}
    (h₁ : (pullback.fst (evaluationAction C) (monadSection T)).app _ s =
      (pullback.fst (evaluationAction C) (monadSection T)).app _ t)
    (h₂ : (pullback.snd (evaluationAction C) (monadSection T)).app _ s =
      (pullback.snd (evaluationAction C) (monadSection T)).app _ t) : s = t := by
  refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_) <;>
    refine SSet.yonedaEquiv.injective ?_ <;>
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  exacts [h₁, h₂]

/-- The long edge of a triangle in a nerve is the composite of the other two. -/
theorem edge_eq_mk₁_comp {J : Type u} [Category.{0} J] {a b c : (nerve J) _⦋0⦌}
    {e₀ : Edge a b} {e₁ : Edge b c} {e₂ : Edge a c} (s : Edge.CompStruct e₀ e₁ e₂) {x y z : J}
    {f : x ⟶ y} {g : y ⟶ z} (h₀ : e₀.edge = ComposableArrows.mk₁ f)
    (h₁ : e₁.edge = ComposableArrows.mk₁ g) :
    e₂.edge = ComposableArrows.mk₁ (f ≫ g) := by
  have e : s.simplex = ComposableArrows.mk₂ f g :=
    nerve_ext_two (s.d₂.trans (h₀.trans ((nerve.δ₂_two (ComposableArrows.mk₂ f g)).trans rfl).symm))
      (s.d₀.trans (h₁.trans ((nerve.δ₂_zero (ComposableArrows.mk₂ f g)).trans rfl).symm))
  rw [← s.d₁, e]
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

variable (T) [Quasicategory C]

/-- **The terms of a bar resolution are free.** -/
theorem exists_free_barTerm {B : nerve AugBotDelta.{u}ᵒᵖ ⊗ monadModules C T ⟶ monadModules C T}
    {l : Δ[1] ⊗ Shape (monadModules C T) ⟶ evaluationTotal C}
    (hl : IsBarLift (evaluationAction C) (MonoidalClosed.uncurry (monadModulesι T)) l)
    (hB : B ≫ monadModulesι T = barFamily l)
    (m : (monadModules C T) _⦋0⦌) (Y : AugBotDelta.{u}) (hY : 1 ≤ (Y.obj.toDeltaN.shape 0).len) :
    ∃ (x : C _⦋0⦌)
      (η : Edge x ((monadModulesForget C T).app _ (B.app _ (nerveEquiv.symm (op Y), m))))
      (η₁ : Edge x (moduleInnerObject T (B.app _ (nerveEquiv.symm (op Y), m)))),
      Nonempty (Edge.CompStruct η₁ (moduleLast T _) η) ∧
      IsIso (Truncated.HomotopyCategory.homMk (η₁.map (monadEndofunctor C T)).toTruncated ≫
        Truncated.HomotopyCategory.homMk
          (moduleAction T (B.app _ (nerveEquiv.symm (op Y), m))).toTruncated) := by
  have hT := isLeftTensored_evaluationAction C
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  let q := pullback.snd (evaluationAction C) (monadSection T)
  let p₁ := pullback.fst (evaluationAction C) (monadSection T)
  let y : (nerve AugBotDelta.{u}ᵒᵖ ⊗ monadModules C T : SSet.{u}) _⦋0⦌ :=
    (nerveEquiv.symm (op Y), m)
  let m' := B.app _ y
  let M : NDelta.{u} 1 ⟶ monadAction T := lift (𝟙 _) (SSet.const m) ≫ modulesSection T
  let M' : NDelta.{u} 1 ⟶ monadAction T := lift (𝟙 _) (SSet.const m') ≫ modulesSection T
  have hMq : M ≫ q = 𝟙 _ := by rw [Category.assoc, modulesSection_snd, lift_fst]
  have hM'q : M' ≫ q = 𝟙 _ := by rw [Category.assoc, modulesSection_snd, lift_fst]
  -- the bar lift over the monad, at the index
  let c : NDelta.{u} 1 ⟶ Shape (monadModules C T) := lift (𝟙 _) (SSet.const y)
  let W : NDelta.{u} 1 ⟶ NDelta.{u} 1 := c ≫ shift _ ≫ fst _ _
  let L : Δ[1] ⊗ NDelta.{u} 1 ⟶ monadAction T := Δ[1] ◁ c ≫
    pullback.lift l (inclusion _ ≫ fst _ _) (by
      rw [hl.comp_map, Category.assoc, uncurry_monadModulesι_comp])
  let z (i : Fin 2) : NDelta.{u} 1 ⟶ Δ[1] ⊗ NDelta.{u} 1 :=
    lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _)
  have hz : ∀ i, z i ≫ Δ[1] ◁ c =
      c ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) := fun i => by
    rw [lift_whiskerLeft, Category.id_comp, comp_lift, comp_const, Category.comp_id]
  have hcs : c ≫ shift _ = W ≫ lift (𝟙 _) (SSet.const m) := by
    ext d v <;> rfl
  have hM0 : z 0 ≫ L = W ≫ M := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, reassoc_of% hz 0, hl.at_zero,
        reassoc_of% hcs]
      simp only [W, M, Category.assoc, modulesSection_fst]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, reassoc_of% hz 0, Category.assoc,
        hMq, Category.comp_id, reassoc_of% ι_inclusion]
  have hM1 : z 1 ≫ L = M' := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, reassoc_of% hz 1, modulesSection_app]
      refine Eq.trans ?_ (congrArg (homVertexEquiv _ _).symm
        (congrArg (fun φ : _ ⟶ (ihom (NDelta.{u} 1)).obj (evaluationTotal C) => φ.app _ y)
          hB).symm)
      rw [barFamily, homVertexEquiv_symm_curry_app]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, reassoc_of% hz 1, hM'q,
        reassoc_of% end_inclusion, whiskerLeft_fst, lift_fst]
  -- the indices
  let k := (Y.obj.toDeltaN.shape 0).len
  let o (j : ℕ) : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋j⦌
  let a : Edge (o 1) (o 0) := NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))
  let wb : Edge (W.app _ (o 1)) (W.app _ (o 0)) := a.map W
  let sh : op (BarWedge.obj (DeltaN.of fun _ => ⦋0⦌) Y.obj) ⟶
      op (BarWedge.obj (DeltaN.of fun _ => ⦋1⦌) Y.obj) :=
    (show DeltaN.of.{u} _ ⟶ DeltaN.of _ from fun _ => dropSecond _).op
  let sb : Edge (W.app _ (o 0)) (W.app _ (o 1)) :=
    (nerve.edgeMk sh).ofEq (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl)
  let wh : op (BarWedge.obj (DeltaN.of fun _ => ⦋1⦌) Y.obj) ⟶
      op (BarWedge.obj (DeltaN.of fun _ => ⦋0⦌) Y.obj) :=
    (BarWedge.hom (show DeltaN.of.{u} (fun _ : Fin 1 => ⦋0⦌) ⟶ DeltaN.of fun _ => ⦋1⦌ from
      fun _ => SimplexCategory.δ (1 : Fin 2)) (𝟙 Y.obj)).op
  have hwb : wb.edge = ComposableArrows.mk₁ wh :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hsw : sh ≫ wh = 𝟙 _ := by
    refine Quiver.Hom.unop_inj (funext fun i => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun j => Fin.ext ?_)))
    obtain rfl := Subsingleton.elim i 0
    change ((dropSecond k).toOrderHom
      ((BarWedge.map (SimplexCategory.δ (1 : Fin 2)) (𝟙 (Y.obj.toDeltaN.shape 0))).toOrderHom j) : ℕ)
        = (j : ℕ)
    rw [dropSecond_apply hY]
    by_cases hj : (j : ℕ) ≤ 0
    · rw [BarWedge.map_of_le _ _ j hj]
      have : ∀ x : Fin 1, ((SimplexCategory.δ (1 : Fin 2)).toOrderHom x : ℕ) = 0 := by decide
      erw [this]
      exact (if_pos (by omega)).trans (Nat.le_zero.1 hj).symm
    · rw [BarWedge.map_of_lt _ _ j (Nat.not_le.1 hj)]
      simp only [SimplexCategory.id_toOrderHom, OrderHom.id_coe, id_eq]
      split_ifs <;> omega
  have hid : Truncated.HomotopyCategory.homMk (sb.map M).toTruncated ≫
      Truncated.HomotopyCategory.homMk (wb.map M).toTruncated = 𝟙 _ := by
    have e : Nonempty (Edge.CompStruct sb wb (Edge.id _)) := by
      obtain ⟨e⟩ := (nerve.nonempty_compStruct_iff sh wh _).2 hsw
      refine ⟨e.ofEq rfl hwb.symm ?_⟩
      rw [nerve.edgeMk_id]
      exact congrArg (fun v => (Edge.id v).edge) (ComposableArrows.ext₀ rfl)
    exact (Truncated.HomotopyCategory.homMk_comp_homMk (e.some.map M).toTruncated).trans
      ((congrArg (fun w : Edge _ _ => Truncated.HomotopyCategory.homMk w.toTruncated)
        (Edge.map_id _ _)).trans (Truncated.HomotopyCategory.homMk_id _))
  -- the components and the square
  let pt (i : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
  let τ : Edge (pt 0) (pt 1) :=
    (edgeOfHom (𝟙 (Δ[1] : SSet.{u}))).ofEq rfl rfl
  have hz0 : ∀ v, L.app _ (pt 0, v) = M.app _ (W.app _ v) := fun v =>
    congrArg (fun φ : NDelta.{u} 1 ⟶ monadAction T => φ.app (op ⦋0⦌) v) hM0
  have hz1 : ∀ v, L.app _ (pt 1, v) = M'.app _ v := fun v =>
    congrArg (fun φ : NDelta.{u} 1 ⟶ monadAction T => φ.app (op ⦋0⦌) v) hM1
  let lc (j : ℕ) : Edge (M.app _ (W.app _ (o j))) (M'.app _ (o j)) :=
    ((pairEdge τ (Edge.id (o j))).map L).ofEq (hz0 _) (hz1 _)
  let f : Edge (M'.app _ (o 1)) (M'.app _ (o 0)) := a.map M'
  have hend : ∀ i, ((pairEdge (Edge.id (pt i)) a).map L).edge = (z i ≫ L).app _ a.edge := fun i =>
    congrArg (fun v => L.app (op ⦋1⦌) (v, a.edge))
      (congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => (Δ[1] : SSet.{u}).map g.op (pt i))
        (Subsingleton.elim (SimplexCategory.σ (0 : Fin 1)) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)))
  have hsq := homMk_square_congr (e₁ := lc 1) (r₁ := f) (l₁ := wb.map M) (e₁' := lc 0)
    (e := (pairEdge τ (Edge.id (o 1))).map L) (r := (pairEdge (Edge.id (pt 1)) a).map L)
    (l := (pairEdge (Edge.id (pt 0)) a).map L) (e' := (pairEdge τ (Edge.id (o 0))).map L)
    rfl ((hend 1).trans (congrArg (fun φ : NDelta.{u} 1 ⟶ monadAction T => φ.app _ a.edge) hM1))
    ((hend 0).trans (congrArg (fun φ : NDelta.{u} 1 ⟶ monadAction T => φ.app _ a.edge) hM0))
    rfl (InfinityCat.LocalizationExistence.homMk_square L τ a)
  -- the value at `[1]` of the push
  let inl₁ : op (BarWedge.obj (DeltaN.of fun _ => ⦋1⦌) Y.obj) ⟶
      op (DeltaN.of.{u} fun _ : Fin 1 => ⦋1⦌) :=
    (BarWedge.inlHom (DeltaN.of fun _ => ⦋1⦌) Y.obj).op
  let jb : Edge (W.app _ (o 0)) (o 1) :=
    (nerve.edgeMk (sh ≫ inl₁)).ofEq (ComposableArrows.ext₀ rfl) rfl
  have hjb : NDelta.IsInertEdge jb.edge := by
    intro i
    obtain rfl := Subsingleton.elim i 0
    intro v
    change ((dropSecond k).toOrderHom _ : ℕ) = ((dropSecond k).toOrderHom _ : ℕ) + (v : ℕ)
    refine (dropSecond_apply hY _).trans (Eq.trans ?_
      (congrArg (· + (v : ℕ)) (dropSecond_apply hY _).symm))
    have hv : (v : ℕ) ≤ 1 := Nat.le_of_lt_succ v.isLt
    change (if (v : ℕ) ≤ 1 then (v : ℕ) else _) = (if (0 : ℕ) ≤ 1 then 0 else _) + (v : ℕ)
    rw [if_pos hv, if_pos (Nat.zero_le 1), Nat.zero_add]
  let y₀ := M.app _ (W.app _ (o 0))
  have hy₀ : q.app _ y₀ = W.app _ (o 0) :=
    congrArg (fun φ : NDelta.{u} 1 ⟶ NDelta.{u} 1 => φ.app (op ⦋0⦌) (W.app _ (o 0))) hMq
  obtain ⟨f₀, hf₀, hf₀α, hf₀r, hf₀π⟩ := hT.exists_isCoCartesianEdge_lift (p₁.app _ y₀)
    ((monadSection T).app _ jb.edge)
    (by
      rw [← δ_naturality_apply, jb.src_eq]
      exact (congrArg ((monadSection T).app _) hy₀).symm.trans
        (congrArg (fun φ : monadAction T ⟶ compositionTotal C => φ.app (op ⦋0⦌) y₀)
          pullback.condition).symm)
    (isCoCartesianEdge_algebra_of_isInertEdge T hjb)
  let jN : (monadAction T) _⦋1⦌ := SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm f₀)
    (SSet.yonedaEquiv.symm jb.edge) (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      exact hf₀α)))
  have hj₁ : p₁.app _ jN = f₀ := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hj₂ : q.app _ jN = jb.edge := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  let J : Edge y₀ ((monadAction T).δ 0 jN) := Edge.mk jN (monadAction_ext
    ((δ_naturality_apply p₁ 1 jN).trans ((congrArg ((evaluationTotal C).δ 1) hj₁).trans hf₀))
    ((δ_naturality_apply q 1 jN).trans ((congrArg ((NDelta.{u} 1).δ 1) hj₂).trans
      (jb.src_eq.trans hy₀.symm))))
    rfl
  have hJ : IsCoCartesianEdge q jN :=
    IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) (hj₁ ▸ hf₀r)
  -- the map to the value at `[1]` of the term
  obtain ⟨h, hh⟩ := TwoCells.exists_homMk_eq (Truncated.HomotopyCategory.homMk
    (sb.map M).toTruncated ≫ Truncated.HomotopyCategory.homMk (lc 1).toTruncated)
  obtain ⟨sh'⟩ := (TwoCells.nonempty_compStruct_iff (sb.map M) (lc 1) h).2 hh.symm
  have hqh : q.app _ h.edge = q.app _ jN := by
    refine (edge_eq_mk₁_comp (sh'.map q) (f := sh) (g := inl₁) ?_ ?_).trans hj₂.symm
    · exact congrArg (fun φ : NDelta.{u} 1 ⟶ NDelta.{u} 1 => φ.app (op ⦋1⦌) sb.edge) hMq
    · change (L ≫ q).app (op ⦋1⦌) (τ.edge, (Edge.id (o 1)).edge) = _
      rw [Category.assoc, pullback.lift_snd]
      exact ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain ⟨t, ht₂, ht₁, ht⟩ := hJ.exists_two_simplex h.edge (h.src_eq.trans J.src_eq.symm)
    ((NDelta.{u} 1).σ 1 (q.app _ jN)) (δ_comp_σ_succ_apply 1 _)
    ((δ_comp_σ_self_apply 1 _).trans hqh.symm)
  have hd : q.app _ ((monadAction T).δ 0 t) = (NDelta.{u} 1).σ 0 (o 1) := by
    rw [δ_naturality_apply, ht]
    refine (δ_comp_σ_of_le_apply (n := 0) (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans ?_
    exact congrArg _ (((congrArg ((NDelta.{u} 1).δ 0) hj₂)).trans jb.tgt_eq)
  let g : Edge ((monadAction T).δ 0 jN) (M'.app _ (o 1)) := Edge.mk ((monadAction T).δ 0 t)
    (by
      rw [← ht₂]
      exact (δ_comp_δ_apply (i := 0) (j := 1) (by decide) t).symm)
    (by
      rw [← h.tgt_eq, ← ht₁]
      exact (δ_comp_δ_apply (i := 0) (j := 0) le_rfl t).symm)
  have hJg : Truncated.HomotopyCategory.homMk J.toTruncated ≫
      Truncated.HomotopyCategory.homMk g.toTruncated =
        Truncated.HomotopyCategory.homMk h.toTruncated :=
    (TwoCells.nonempty_compStruct_iff J g h).1 ⟨Edge.CompStruct.mk t ht₂ rfl ht₁⟩
  -- after it, the action of the term is the coCartesian component
  obtain ⟨kk, hkk⟩ := TwoCells.exists_homMk_eq (Truncated.HomotopyCategory.homMk g.toTruncated ≫
    Truncated.HomotopyCategory.homMk f.toTruncated)
  obtain ⟨t'⟩ := (TwoCells.nonempty_compStruct_iff g f kk).2 hkk.symm
  obtain ⟨s₀⟩ := (TwoCells.nonempty_compStruct_iff J kk (lc 0)).2 (by
    rw [hkk, reassoc_of% hJg, hh, Category.assoc, hsq, reassoc_of% hid])
  have hlπ : IsCoCartesianEdge (evaluationAction C ≫ compositionMonoidal C)
      (p₁.app _ (lc 0).edge) := by
    have e : p₁.app _ (lc 0).edge =
        SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (c.app _ (o 0))) ≫ l) := by
      change (L ≫ p₁).app (op ⦋1⦌) (τ.edge, (Edge.id (o 0)).edge) = _
      rw [Category.assoc, pullback.lift_fst]
      refine congrArg (l.app _) (Prod.ext rfl ?_)
      exact (NatTrans.naturality_apply c _ _).trans (congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ =>
        (Shape (monadModules C T)).map g.op (c.app _ (o 0)))
        (Subsingleton.elim _ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)))
    rw [e]
    refine (hT.isCoCartesianEdge_iff _).2 ⟨hl.isCoCartesianEdge _, ?_⟩
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hl.comp_map, uncurry_monadModulesι_comp]
    exact isCoCartesianEdge_inclusion T _
  have hkπ : IsCoCartesianEdge (evaluationAction C ≫ compositionMonoidal C)
      (p₁.app _ kk.edge) := by
    have := IsCoCartesianEdge.second_of_triangle hT.isCoCartesianFibration.1 (s₀.map p₁).simplex
      (by rw [Edge.CompStruct.d₂]; exact (congrArg (IsCoCartesianEdge _) hj₁).mpr hf₀π) (by rw [Edge.CompStruct.d₁]; exact hlπ)
    rwa [Edge.CompStruct.d₀] at this
  have hk := isInvertibleEdge_markedOf_of_fst kk.edge hkπ
  -- read in `C`
  let ω := t'.simplex
  have hg' : q.app _ g.edge = (NDelta.{u} 1).σ 0 (o 1) := hd
  have hgk : KeepsLast (q.app _ g.edge) := hg' ▸ keepsLast_σ _
  have hfa : q.app _ f.edge = a.edge :=
    congrArg (fun φ : NDelta.{u} 1 ⟶ NDelta.{u} 1 => φ.app (op ⦋1⦌) a.edge) hM'q
  have hω₂ : C.δ 2 (markedOf ω) = (monadEndofunctor C T).app _ (markedOf g.edge) := by
    have e := δ_two_markedOf_of_first ω ((congrArg (q.app _) t'.d₂).trans hg') (by
      rw [show q.app _ ((monadAction T).δ 0 ω) = a.edge from (congrArg (q.app _) t'.d₀).trans hfa]
      rfl)
    rwa [t'.d₂] at e
  have hω₀ : C.δ 0 (markedOf ω) = markedOf f.edge := (δ_markedOf ω 0 rfl).trans (by rw [t'.d₀])
  have hω₁ : C.δ 1 (markedOf ω) = markedOf kk.edge := (δ_markedOf ω 1 rfl).trans (by rw [t'.d₁])
  have hv : ∀ {n : ℕ} (v : (NDelta.{u} 1) _⦋n⦌), markedOf (M'.app _ v) =
      markedEntry (((homVertexEquiv (NDelta.{u} 1) (evaluationTotal C)).symm m'.1.1).app _ v) :=
    fun v => congrArg (fun φ : NDelta.{u} 1 ⟶ evaluationTotal C => markedEntry (φ.app _ v))
      (modulesSection_app m')
  let x : C _⦋0⦌ := markedOf ((monadAction T).δ 0 jN)
  let η₁ : Edge x (moduleInnerObject T m') := Edge.mk (markedOf g.edge)
    ((δ_one_markedOf _ hgk).trans (congrArg markedOf g.src_eq))
    ((δ_zero_markedOf _).trans ((congrArg markedOf g.tgt_eq).trans (hv _)))
  obtain ⟨η, hη⟩ := TwoCells.exists_homMk_eq (Truncated.HomotopyCategory.homMk η₁.toTruncated ≫
    Truncated.HomotopyCategory.homMk (moduleLast T m').toTruncated)
  refine ⟨x, η, η₁, (TwoCells.nonempty_compStruct_iff _ _ η).2 hη.symm, ?_⟩
  have hf : markedOf f.edge = moduleActionSimplex T m' := hv a.edge
  let kC : Edge ((monadEndofunctor C T).app _ x) ((monadModulesForget C T).app _ m') :=
    Edge.mk (markedOf kk.edge)
      (((congrArg (C.δ 1) hω₁.symm).trans (δ_comp_δ_apply (i := 1) (j := 1) le_rfl _).symm).trans
        ((congrArg (C.δ 1) hω₂).trans (η₁.map (monadEndofunctor C T)).src_eq))
      (((congrArg (C.δ 0) hω₁.symm).trans (δ_comp_δ_apply (i := 0) (j := 0) le_rfl _)).trans
        ((congrArg (C.δ 0) (hω₀.trans hf)).trans (moduleAction T m').tgt_eq))
  have e := Truncated.HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (markedOf ω)
    (e₀₁ := η₁.map (monadEndofunctor C T)) (e₁₂ := moduleAction T m') (e₀₂ := kC)
    hω₂ (hω₀.trans hf) hω₁).toTruncated
  rw [e]
  exact (SSet.isInvertibleEdge_iff_isIso_homMk kC).1 hk

end InfinityCat.Monadicity
