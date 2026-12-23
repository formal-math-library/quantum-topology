/-
The forgetful functor from left modules over a fixed algebra is conservative.
-/
import Canon.InfinityCat.LeftModuleObject
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.InfinityCat.SelfTensored
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase

/-!
# Conservativity of the forgetful functor of left modules

A transformation of left modules over a fixed algebra in a monoidal infinity-category is
invertible as soon as it is invertible on the underlying objects.  Over `[n]` the first `n` cells
of the marked source see the algebra alone and the last cell sees the underlying object, so the
criterion on cells applies.

See more: Lurie, *Higher algebra*, Corollary 4.2.3.3 for the forgetful functor of left modules.

## Main results

* `InfinityCat.selfTensored.isCoCartesianEdge_source`: the marked source preserves coCartesian
  edges.
* `InfinityCat.IsLeftModuleObject.isInvertibleTransformation`: the conservativity.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open InfinityCat.LocalizationExistence (pairEdge homMk_square)
open InfinityCat.MapEdge (component isInvertibleTransformation_iff_at)

namespace InfinityCat

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1}

/-- The nerve of the opposite of `Δ¹` is a quasicategory. -/
theorem quasicategory_nDelta_one : Quasicategory (NDelta.{u} 1) :=
  inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))

namespace selfTensored

/-- The marked source carries edges that are coCartesian over `N(Δᵒᵖ)` to coCartesian edges. -/
theorem isCoCartesianEdge_source (hp : IsCoCartesianFibration p)
    {e : (selfTensored p : SSet.{u}) _⦋1⦌} (he : IsCoCartesianEdge (toBase p) e) :
    IsCoCartesianEdge p ((source p).app _ e) := by
  have := quasicategory_nDelta_one.{u}
  have hX := (selfTensored.isCoCartesianFibration_toBase hp).1
  have : Quasicategory (selfTensored p : SSet.{u}) :=
    quasicategory_of_innerFibration (toBase p)
  have := hp.1
  have : Quasicategory C := quasicategory_of_innerFibration p
  obtain ⟨e₀, h₁, h₂, h₃⟩ := exists_isCoCartesianEdge_source hp _ ((toBase p).app _ e)
    (δ_naturality_apply (toBase p) 1 e).symm
  obtain ⟨-, s, -, hs, hsi⟩ := IsCoCartesianEdge.exists_comparison (p := toBase p)
    (e := Edge.mk e₀ h₁ rfl) (isCoCartesianEdge_toBase hp h₃)
    (e₁ := Edge.mk' e) he h₂
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 hs
  have hsi' := LocalizationExistence.isInvertibleEdge_app (source p)
    ((SSet.isInvertibleEdge_iff_isIso_homMk s).2 hsi)
  rw [show (source p).app _ e = C.δ 1 (c.map (source p)).simplex from
    (c.map (source p)).d₁.symm]
  refine IsCoCartesianEdge.long_of_triangle hp.1 _ ?_ ?_
  · rw [(c.map (source p)).d₂]
    exact h₃
  · rw [(c.map (source p)).d₀]
    exact isCoCartesianEdge_of_isInvertibleEdge hp.1 _ hsi'

end selfTensored

section Arrows

/-- The edge classified by the image of a map into the edges is the image of the edge. -/
theorem ihomEdge_ihomMap {X Y : SSet.{u}} (g : X ⟶ Y)
    (v : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) :
    ihomEdge (((ihom (Δ[1] : SSet.{u})).map g).app _ v) = g.app _ (ihomEdge v) := by
  rw [ihomEdge, ihomEdge, ← SSet.yonedaEquiv_comp, Category.assoc, ← ihom.ev_naturality,
    lift_whiskerLeft_assoc, const_comp]

/-- The evaluation of the edges of a simplicial set. -/
noncomputable abbrev arrowEval (C : SSet.{u}) :
    (Δ[1] : SSet.{u}) ⊗ (ihom (Δ[1] : SSet.{u})).obj C ⟶ C :=
  (ihom.ev (Δ[1] : SSet.{u})).app C

/-- The edge classified by a vertex of the edges, between the values of the two ends. -/
noncomputable def arrowOf (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    Edge ((arrowEnd C 0).app _ v) ((arrowEnd C 1).app _ v) :=
  (pairEdge (Edge.mk (SSet.yonedaEquiv (𝟙 Δ[1])) (by ext i; fin_cases i; rfl)
      (by ext i; fin_cases i; rfl) : Edge (X := (Δ[1] : SSet.{u}))
        (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 1))
    (Edge.id v)).map (arrowEval C)

/-- The edge between the ends is the classified edge. -/
theorem arrowOf_edge (v : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    (arrowOf v).edge = ihomEdge v := by
  rw [ihomEdge, SSet.yonedaEquiv_comp]
  refine congrArg ((arrowEval C).app (op ⦋1⦌)) (Prod.ext rfl ?_)
  exact (const_app_one (A := (Δ[1] : SSet.{u})) v (SSet.yonedaEquiv (𝟙 _))).symm

/-- An edge of the edges gives a commutative square in the homotopy category. -/
theorem homMk_arrowOf_square [Quasicategory C]
    {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (ε : Edge v w) :
    HomotopyCategory.homMk (arrowOf v).toTruncated ≫
        HomotopyCategory.homMk (ε.map (arrowEnd C 1)).toTruncated =
      HomotopyCategory.homMk (ε.map (arrowEnd C 0)).toTruncated ≫
        HomotopyCategory.homMk (arrowOf w).toTruncated := by
  have key := homMk_square (arrowEval C)
    (Edge.mk (SSet.yonedaEquiv (𝟙 Δ[1])) (by ext i; fin_cases i; rfl)
      (by ext i; fin_cases i; rfl) : Edge (X := (Δ[1] : SSet.{u}))
        (stdSimplex.obj₀Equiv.symm 0) (stdSimplex.obj₀Equiv.symm 1)) ε
  have h : ∀ i : Fin 2, ε.map (arrowEnd C i) =
      (pairEdge (Edge.id (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌)) ε).map
        (arrowEval C) := fun i => by
    refine Edge.ext ?_
    change (arrowEval C).app (op ⦋1⦌)
      (((SSet.const (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌) :
        (ihom (Δ[1] : SSet.{u})).obj C ⟶ Δ[1]).app (op ⦋1⦌) ε.edge), ε.edge) = _
    refine congrArg ((arrowEval C).app (op ⦋1⦌)) (Prod.ext ?_ rfl)
    exact const_app_one (stdSimplex.obj₀Equiv.symm i : (Δ[1] : SSet.{u}) _⦋0⦌) ε.edge
  rw [h, h]
  exact key

/-- A square whose bottom is degenerate factors the first edge through the second. -/
theorem homMk_eq_of_degenerate_square [Quasicategory C] {s s' t t' u : C _⦋0⦌} {a : Edge s t}
    {l : Edge s s'} {a' : Edge s' t'} {r : Edge t t'} (hr : r.edge = C.σ 0 u)
    (hsq : HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk r.toTruncated =
      HomotopyCategory.homMk l.toTruncated ≫ HomotopyCategory.homMk a'.toTruncated)
    (b : Edge s u) (hb : b.edge = a.edge) (b' : Edge s' u) (hb' : b'.edge = a'.edge) :
    HomotopyCategory.homMk b.toTruncated =
      HomotopyCategory.homMk l.toTruncated ≫ HomotopyCategory.homMk b'.toTruncated := by
  obtain rfl : t = u := by rw [← r.src_eq, hr]; exact δ_comp_σ_succ_apply (0 : Fin 1) u
  obtain rfl : t' = t := by
    rw [← r.tgt_eq, hr]; exact δ_comp_σ_self'_apply (i := (0 : Fin 1)) rfl t
  obtain rfl : b = a := Edge.ext hb
  obtain rfl : b' = a' := Edge.ext hb'
  obtain rfl : r = Edge.id t' := Edge.ext hr
  rw [← hsq, show HomotopyCategory.homMk (Edge.id t').toTruncated = 𝟙 _ from
    HomotopyCategory.homMk_id _, Category.comp_id]

end Arrows

/-- The edge of `N(Δᵒᵖ)` given by the forgetting of the marked vertex. -/
theorem ihomEdge_markedArrow (x : (DeltaN.{u} 1)ᵒᵖ) :
    ihomEdge ((NDelta.markedArrow.{u}).app _ (nerveEquiv.symm x)) =
      ComposableArrows.mk₁
        ((NatTrans.op DeltaN.skipMarked.{u} : DeltaN.addMarked.op ⟶ 𝟭 _).app x) := by
  refine (ihomEdge_app NDelta.markedArrow _).trans ?_
  rw [NDelta.markedArrow, MonoidalClosed.uncurry_curry]
  refine (congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).symm.trans ?_)).trans
    (component_nerveHomotopy _ x)
  rw [comp_lift, lift_snd, lift_fst]
  rfl

variable [hp : IsDeltaMonoidal 1 p] {A : NDelta.{u} 1 ⟶ C}
  {M N : NDelta.{u} 1 ⟶ (selfTensored p : SSet.{u})}

/-- The marked edge of a module followed by a lift of a cell lies over the same cell one vertex
further. -/
theorem IsLeftModuleObject.exists_cell_lift [Quasicategory C] {m : ℕ}
    {K : NDelta.{u} 1 ⟶ (selfTensored p : SSet.{u})} (hK : IsLeftModuleObject p A K)
    (c : DeltaN.Cell (fun _ : Fin 1 => ⦋m + 1⦌)) (j : DeltaN.Cell (fun _ : Fin 1 => ⦋m⦌))
    (hj : (j 0).val = (c 0).val) {b : C _⦋0⦌}
    (F : Edge (A.app _ (NDelta.pt.{u} fun _ : Fin 1 => ⦋m⦌)) b)
    (hf₂ : p.app _ F.edge = (NDelta.cellEdge.{u} (fun _ : Fin 1 => ⦋m⦌) j).edge)
    (hf₃ : IsCoCartesianEdge p F.edge) :
    ∃ (a : Edge ((selfTensored.source p).app _ (K.app _ (NDelta.pt.{u} fun _ : Fin 1 => ⦋m⦌)))
          (A.app _ (NDelta.pt.{u} fun _ : Fin 1 => ⦋m⦌)))
      (e : Edge ((selfTensored.source p).app _ (K.app _ (NDelta.pt.{u} fun _ : Fin 1 => ⦋m⦌))) b),
      a.edge = ihomEdge (K.app _ (NDelta.pt.{u} fun _ : Fin 1 => ⦋m⦌)).1 ∧
      IsCoCartesianEdge p e.edge ∧
      p.app _ e.edge = (NDelta.cellEdge.{u} (fun _ : Fin 1 => ⦋m + 1⦌) c).edge ∧
      HomotopyCategory.homMk e.toTruncated =
        HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk F.toTruncated := by
  have := quasicategory_nDelta_one.{u}
  have hpi := hp.isCoCartesianFibration.1
  let y : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋m⦌
  have hy : (selfTensored.toOperad p).app _ (K.app _ y) = A.app _ y := by
    rw [← NatTrans.comp_app_apply, hK.comp_toOperad]
  let a : Edge ((selfTensored.source p).app _ (K.app _ y)) (A.app _ y) :=
    Edge.mk (arrowOf (K.app _ y).1).edge (arrowOf _).src_eq ((arrowOf _).tgt_eq.trans hy)
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk F.toTruncated)
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff a F e).2 he.symm
  have ha : IsCoCartesianEdge p a.edge := by
    change IsCoCartesianEdge p (arrowOf (K.app _ y).1).edge
    rw [arrowOf_edge]
    exact selfTensored.isCoCartesianEdge_vertex _
  have hay : (selfTensored.toBase p).app _ (K.app _ y) = y := by
    rw [← NatTrans.comp_app_apply, selfTensored.toBase, ← Category.assoc, hK.comp_toOperad,
      hK.isAlgebra.1]
    rfl
  let s₁ := (NatTrans.op DeltaN.skipMarked.{u} : DeltaN.addMarked.op ⟶ 𝟭 _).app
    (op (DeltaN.of.{u} fun _ : Fin 1 => ⦋m⦌))
  have hι : ((ihom (Δ[1] : SSet.{u})).map p).app _ (K.app _ y).1 =
      (NDelta.markedArrow.{u}).app _ ((selfTensored.toBase p).app _ (K.app _ y)) :=
    (K.app _ y).2.2
  have hpa : p.app _ a.edge = ComposableArrows.mk₁ s₁ := by
    change p.app _ (arrowOf (K.app _ y).1).edge = _
    rw [arrowOf_edge, ← ihomEdge_ihomMap, hι, hay]
    exact ihomEdge_markedArrow _
  refine ⟨a, e, arrowOf_edge _, ?_, ?_, he⟩
  · rw [← t.d₁]
    exact IsCoCartesianEdge.long_of_triangle hpi _ (by rw [t.d₂]; exact ha)
      (by rw [t.d₀]; exact hf₃)
  · have ht : p.app _ t.simplex = ComposableArrows.mk₂ s₁
        (DeltaN.cellHom.{u} (fun _ : Fin 1 => ⦋m⦌) j).op := by
      refine nerve_ext_two ?_ ?_
      · exact ((δ_naturality_apply p 2 t.simplex).symm.trans
          (congrArg (p.app _) t.d₂)).trans <| hpa.trans (nerve.δ₂_mk₂_eq _ _).symm
      · exact ((δ_naturality_apply p 0 t.simplex).symm.trans
          (congrArg (p.app _) t.d₀)).trans <| hf₂.trans (nerve.δ₀_mk₂_eq _ _).symm
    rw [← t.d₁, δ_naturality_apply, ht]
    refine (nerve.δ₁_mk₂_eq _ _).trans ?_
    refine congrArg ComposableArrows.mk₁ (Quiver.Hom.unop_inj (funext fun k => ?_))
    obtain rfl : k = 0 := Subsingleton.elim _ _
    change SimplexCategory.mkOfSucc (j 0) ≫ SimplexCategory.δ (Fin.last (m + 1)) =
      SimplexCategory.mkOfSucc (c 0)
    ext i : 3
    fin_cases i
    · apply Fin.ext
      change ((Fin.last (m + 1)).succAbove (j 0).castSucc : ℕ) = ((c 0).castSucc : ℕ)
      rw [Fin.succAbove_last_apply]
      simpa using hj
    · apply Fin.ext
      change ((Fin.last (m + 1)).succAbove (j 0).succ : ℕ) = ((c 0).succ : ℕ)
      rw [Fin.succAbove_last_apply]
      simpa using hj

/-- **Conservativity of the forgetful functor of left modules.**  A transformation of left
modules over one algebra is invertible if its component on the underlying objects is. -/
theorem IsLeftModuleObject.isInvertibleTransformation (hM : IsLeftModuleObject p A M)
    (hN : IsLeftModuleObject p A N) (H : NDelta.{u} 1 ⊗ Δ[1] ⟶ (selfTensored p : SSet.{u}))
    (h₀ : ι₀ ≫ H = M) (h₁ : ι₁ ≫ H = N)
    (hA : H ≫ selfTensored.toOperad p = fst _ _ ≫ A)
    (h : IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const (NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌)) (𝟙 Δ[1]) ≫ H ≫
        selfTensored.source p)))) :
    IsInvertibleTransformation H := by
  have := quasicategory_nDelta_one.{u}
  have hX := (selfTensored.isCoCartesianFibration_toBase hp.isCoCartesianFibration).1
  have : Quasicategory (selfTensored p : SSet.{u}) :=
    quasicategory_of_innerFibration (selfTensored.toBase p)
  have hpi := hp.isCoCartesianFibration.1
  have : Quasicategory C := quasicategory_of_innerFibration p
  have hbase : H ≫ selfTensored.toBase p = fst _ _ := by
    rw [selfTensored.toBase, reassoc_of% hA, hM.isAlgebra.1, Category.comp_id]
  have hs₀ : ι₀ ≫ H ≫ selfTensored.source p = M ≫ selfTensored.source p := by
    rw [reassoc_of% h₀]
  have hs₁ : ι₁ ≫ H ≫ selfTensored.source p = N ≫ selfTensored.source p := by
    rw [reassoc_of% h₁]
  let L := component (H ≫ selfTensored.source p) hs₀ hs₁
  have hL : ∀ y, p.app _ (L y).edge =
      (NDelta 1).σ 0 ((NDelta.addMarked.{u}).app _ y) := fun y => by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, Category.assoc, selfTensored.source_comp, reassoc_of% hbase]
    exact component_fst_comp NDelta.addMarked.{u} y
  have hr : IsIso (HomotopyCategory.homMk (L (NDelta.pt fun _ => ⦋0⦌)).toTruncated) :=
    (isInvertibleTransformation_iff_at _ hs₀ hs₁ _).1 h
  intro y
  obtain ⟨⟨⟨I⟩⟩, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, I = fun _ => ⦋m⦌ :=
    ⟨(I 0).len, funext fun k => by rw [Subsingleton.elim k 0]⟩
  let y : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋m⦌
  have hy : ∀ (K : NDelta.{u} 1 ⟶ (selfTensored p : SSet.{u})), IsLeftModuleObject p A K →
      (selfTensored.toOperad p).app _ (K.app _ y) = A.app _ y := fun K hK => by
    rw [← NatTrans.comp_app_apply, hK.comp_toOperad]
  have hAy : p.app _ (A.app _ y) = y := by
    rw [← NatTrans.comp_app_apply, hM.isAlgebra.1]; rfl
  have hmy : (NDelta.addMarked.{u}).app _ y = NDelta.pt fun _ => ⦋m + 1⦌ :=
    ComposableArrows.ext₀ rfl
  let α : Edge y (NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌) :=
    nerve.edgeMk (Quiver.Hom.op (X := DeltaN.of.{u} fun _ : Fin 1 => ⦋0⦌)
      (Y := DeltaN.of.{u} fun _ : Fin 1 => ⦋m⦌)
      (fun _ => SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)))
  have hαl : NDelta.IsLastVertexEdge α.edge :=
    ⟨fun k i => by fin_cases i; rfl, rfl⟩
  have hiso : IsIso (HomotopyCategory.homMk (L y).toTruncated) := by
    refine IsDeltaMonoidal.isIso_homMk_of_cells p (I := fun _ => ⦋m + 1⦌) (L y)
      ((hL y).trans (congrArg ((NDelta 1).σ 0) hmy)) fun c => ?_
    by_cases hc : c 0 = Fin.last m
    · -- the marked cell
      have hcell : (NDelta.addMarked.{u}).app _ α.edge =
          (NDelta.cellEdge.{u} (fun _ : Fin 1 => ⦋m + 1⦌) c).edge := by
        refine (nerveMap_app_mk₁ DeltaN.addMarked.{u}.op _).trans ?_
        refine congrArg ComposableArrows.mk₁ (Quiver.Hom.unop_inj (funext fun k => ?_))
        obtain rfl : k = 0 := Subsingleton.elim _ _
        change SimplexCategory.addTop.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)) =
          SimplexCategory.mkOfSucc (c 0)
        rw [hc]
        ext i : 3
        fin_cases i <;> rfl
      have hover : ∀ K, IsLeftModuleObject p A K →
          p.app _ ((selfTensored.source p).app _ (K.app _ α.edge)) =
            (NDelta.cellEdge.{u} (fun _ : Fin 1 => ⦋m + 1⦌) c).edge := fun K hK => by
        have hb : K ≫ selfTensored.source p ≫ p = NDelta.addMarked.{u} := by
          rw [selfTensored.source_comp, selfTensored.toBase, Category.assoc, reassoc_of% hK.comp_toOperad,
            reassoc_of% hK.isAlgebra.1]
        rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, hb]
        exact hcell
      exact ⟨_, _, α.map (M ≫ selfTensored.source p), α.map (N ≫ selfTensored.source p),
        L (NDelta.pt fun _ => ⦋0⦌),
        selfTensored.isCoCartesianEdge_source hp.isCoCartesianFibration
          (hM.isCoCartesianEdge _ hαl),
        selfTensored.isCoCartesianEdge_source hp.isCoCartesianFibration
          (hN.isCoCartesianEdge _ hαl),
        hover M hM, hover N hN, (hL _).trans (congrArg ((NDelta 1).σ 0) (ComposableArrows.ext₀ rfl)),
        (homMk_component_square _ hs₀ hs₁ α).symm, hr⟩
    · -- a cell of the algebra
      let j : DeltaN.Cell (fun _ : Fin 1 => ⦋m⦌) :=
        fun _ => ⟨(c 0).val, Fin.val_lt_last hc⟩
      obtain ⟨f, hf₁, hf₂, hf₃⟩ := hp.isCoCartesianFibration.2 (A.app _ y)
        (NDelta.cellEdge (fun _ : Fin 1 => ⦋m⦌) j).edge
        ((NDelta.cellEdge (fun _ : Fin 1 => ⦋m⦌) j).src_eq.trans hAy.symm)
      let F : Edge (A.app _ y) (C.δ 0 f) := Edge.mk f hf₁ rfl
      have hj : (j 0).val = (c 0).val := rfl
      obtain ⟨a, e, ha, he₁, he₂, he⟩ := IsLeftModuleObject.exists_cell_lift (m := m) hM c j hj F hf₂ hf₃
      obtain ⟨a', e', ha', he₁', he₂', he'⟩ := IsLeftModuleObject.exists_cell_lift (m := m) hN c j hj F hf₂ hf₃
      let ε : Edge (M.app _ y).1 (N.app _ y).1 :=
        (component H h₀ h₁ y).map (selfTensored p).ι
      have htgt : (ε.map (arrowEnd C 1)).edge = C.σ 0 (A.app _ y) := by
        change SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ H ≫ selfTensored.toOperad p) = _
        rw [hA]
        exact component_fst_comp A y
      have key := homMk_eq_of_degenerate_square (l := L y) htgt (homMk_arrowOf_square ε) a
        (ha.trans (arrowOf_edge _).symm) a' (ha'.trans (arrowOf_edge _).symm)
      refine ⟨_, _, e, e', Edge.id _, he₁, he₁', he₂, he₂', ?_, ?_, ?_⟩
      · rw [show (Edge.id (C.δ 0 f)).edge = C.σ 0 (C.δ 0 f) from rfl, σ_naturality_apply,
          δ_naturality_apply, hf₂]
        exact congrArg ((NDelta 1).σ 0) (NDelta.cellEdge _ j).tgt_eq
      · refine ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans
          (Category.comp_id _)).trans ?_
        refine he.trans ((congrArg (· ≫ _) key).trans ?_)
        exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) he'.symm)
      · rw [show HomotopyCategory.homMk (Edge.id (C.δ 0 f)).toTruncated = 𝟙 _ from
          HomotopyCategory.homMk_id _]
        infer_instance
  have hco : IsCoCartesianEdge (selfTensored.toBase p) (component H h₀ h₁ y).edge := by
    refine selfTensored.isCoCartesianEdge_toBase hp.isCoCartesianFibration ?_
    exact isCoCartesianEdge_of_isInvertibleEdge hpi (L y)
      ((SSet.isInvertibleEdge_iff_isIso_homMk _).2 hiso)
  have hover : (selfTensored.toBase p).app _ (component H h₀ h₁ y).edge = (NDelta 1).σ 0 y := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, hbase, ← Category.comp_id (fst _ _)]
    exact component_fst_comp (𝟙 _) y
  exact (isInvertibleTransformation_iff_at H h₀ h₁ _).2
    ((SSet.isInvertibleEdge_iff_isIso_homMk _).1 (hco.invStruct_of_degenerate hover))

end InfinityCat
