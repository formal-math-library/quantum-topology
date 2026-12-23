import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.LocalObjects.ColimitComparison
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.PrLDuality.OppositeArrows

/-!
# A generator detects limits

Let every object of `S` be the vertex of a colimit cocone on a constant diagram at `g`.  An edge
of `Sᵒᵖ` orthogonal to the fat slice over `g` is invertible: maps out of `g` lift along the edge
it reverses, so this edge is split at its target, and the splitting is split as well.  Hence a
cocone in `Sᵒᵖ` under a diagram with a colimit is a colimit cocone exactly when the base of its
cone is orthogonal to the fat slice over `g`.

## Main results

* `InfinityCat.isInvertibleEdge_of_isOrth_generator`
* `InfinityCat.isColimitCocone_iff_isOrth_generator`
-/

universe u v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

variable {S : SSet.{u}}

attribute [local instance] SSet.opFunctor_isEquivalence

/-- The opposite of the map of an edge is the map of the opposite edge on the reversed interval. -/
theorem opFunctor_map_yonedaEquiv_symm {x y : S _⦋0⦌} (e : Edge x y) :
    opFunctor.map (SSet.yonedaEquiv.symm e.edge) =
      (stdSimplex.opIso ⦋1⦌).hom ≫ SSet.yonedaEquiv.symm (opEdge e).edge := by
  rw [← Iso.inv_comp_eq]
  refine SSet.yonedaEquiv.injective ?_
  rw [Equiv.apply_symm_apply]
  change opObjEquiv.symm ((SSet.yonedaEquiv.symm e.edge).app _
    (opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app _
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))) = opObjEquiv.symm e.edge
  rw [show opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app _
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) from
    SSet.stdSimplex.ext _ _ fun i => Fin.rev_rev i]
  exact congrArg opObjEquiv.symm (SSet.yonedaEquiv.apply_symm_apply e.edge)

/-- **Maps out of `g` lift along an edge whose opposite is orthogonal to the slice over `g`.** -/
theorem exists_cls_comp_constCls_eq_of_isOrth [Quasicategory S] {g x c : S _⦋0⦌} (e : Edge x c)
    (he : IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm
        (opObjEquiv.symm g : S.op _⦋0⦌) : Δ[0] ⟶ S.op))
      (SSet.yonedaEquiv.symm (opEdge e).edge)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]))
    {L : SSet.{u}} (a : L ⊗ Δ[1] ⟶ S) (a₀ : ι₀ ≫ a = SSet.const g)
    (a₁ : ι₁ ≫ a = SSet.const c) :
    ∃ (b : L ⊗ Δ[1] ⟶ S) (b₀ : ι₀ ≫ b = SSet.const g) (b₁ : ι₁ ≫ b = SSet.const x),
      MapEdge.cls b b₀ b₁ ≫ constCls L e = MapEdge.cls a a₀ a₁ := by
  have : Quasicategory S.op := JoyalHorn.quasicategory_op
  let g' : S.op _⦋0⦌ := opObjEquiv.symm g
  let v : Δ[1] ⟶ S.op := SSet.yonedaEquiv.symm (opEdge e).edge
  obtain ⟨f, hf, hfπ⟩ := exists_lift_of_cocone (z := g')
    (SSet.const (opObjEquiv.symm c) : L.op ⟶ S.op) (opCylinder L ≫ opFunctor.map a)
    (by rw [reassoc_of% ι₀_opCylinder, ← Functor.map_comp, a₁, opFunctor_map_const])
    (by rw [reassoc_of% ι₁_opCylinder, ← Functor.map_comp, a₀, opFunctor_map_const])
  obtain ⟨m⟩ := exists_hom_bot_tensor L.op (Δ[1] : SSet.{u})
    (altSliceOver (SSet.yonedaEquiv.symm g' : Δ[0] ⟶ S.op))
  obtain ⟨G, hG, -, hGπ⟩ := he (⊥ : L.op.Subcomplex) (fst _ _ ≫ f) m
    (by rw [Category.assoc, hfπ, const_comp, yonedaEquiv_symm_app_zero, comp_const, comp_const,
      (opEdge e).src_eq])
    (bot_tensor_hom_ext _ _) (bot_tensor_hom_ext _ _)
  have hG₀ : ι₀ ≫ G = f := by
    have := congrArg (CartesianMonoidalCategory.lift (𝟙 L.op)
      (stdSimplex.isTerminalObj₀.from L.op) ≫ ·) hG
    simp only [← Category.assoc, lift_whiskerLeft, comp_const, lift_fst, Category.id_comp] at this
    exact this
  let Q : (L.op ⊗ Δ[1]) ⊗ Δ[1] ⟶ S.op := G ▷ Δ[1] ≫ altSliceOver.cocone g'
  let φ : (L ⊗ Δ[1]) ⊗ Δ[1] ⟶ S := unopCylinder (opCylinderInv L ▷ Δ[1] ≫ Q)
  have hφ₀ : ι₀ ≫ φ = SSet.const g := by
    refine opFunctor.map_injective ?_
    rw [map_ι₀_unopCylinder, opFunctor_map_const, ι₁_comp_assoc, ι₁_comp_assoc,
      altSliceOver.ι₁_cocone, comp_const, comp_const]
  have hφ₁ : ι₁ ≫ φ = constEdge L e := by
    refine opFunctor.map_injective ?_
    rw [map_ι₁_unopCylinder, ι₀_comp_assoc, ι₀_comp_assoc, altSliceOver.ι₀_cocone, hGπ,
      constEdge, Functor.map_comp, opFunctor_map_yonedaEquiv_symm]
    rfl
  have hι : opFunctor.map (ι₁ : L ⟶ L ⊗ Δ[1]) ≫ opCylinderInv L = ι₀ := by
    rw [← ι₀_opCylinder, Category.assoc, opCylinder_opCylinderInv, Category.comp_id]
  have hφa : ι₁ ▷ Δ[1] ≫ φ = a := by
    refine unopCylinder_injective ?_
    rw [Functor.map_comp, ← Category.assoc, ← whiskerRight_opCylinder, Category.assoc,
      opCylinder_map_unopCylinder, ← comp_whiskerRight_assoc, hι, ← comp_whiskerRight_assoc, hG₀,
      hf]
  let b : L ⊗ Δ[1] ⟶ S := ι₀ ▷ Δ[1] ≫ φ
  have b₀ : ι₀ ≫ b = SSet.const g := by
    rw [ι₀_comp_assoc, hφ₀, comp_const]
  have b₁ : ι₁ ≫ b = SSet.const x := by
    rw [ι₁_comp_assoc, hφ₁, ι₀_constEdge]
  have hsq := MapEdge.cls_square φ (fst _ _ ≫ SSet.const g) a b (constEdge L e)
    (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) a₀ a₁ b₀ b₁ (ι₀_constEdge e) (ι₁_constEdge e)
    (by rw [hφ₀, comp_const]) hφa rfl hφ₁
  rw [MapEdge.cls_fst, Category.id_comp] at hsq
  exact ⟨b, b₀, b₁, hsq.symm⟩

/-- **An edge orthogonal to the slice over a generator is invertible.** -/
theorem isInvertibleEdge_of_isOrth_generator [Quasicategory S] {g : S _⦋0⦌}
    (hgen : ∀ x : S _⦋0⦌, ∃ (L : SSet.{u}) (h : L ⊗ Δ[1] ⟶ S),
      ι₀ ≫ h = SSet.const g ∧ IsColimitCocone h x)
    {x c : S _⦋0⦌} (e : Edge x c)
    (he : IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm
        (opObjEquiv.symm g : S.op _⦋0⦌) : Δ[0] ⟶ S.op))
      (SSet.yonedaEquiv.symm (opEdge e).edge)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1])) :
    IsInvertibleEdge e := by
  have : Quasicategory S.op := JoyalHorn.quasicategory_op
  let g' : S.op _⦋0⦌ := opObjEquiv.symm g
  let π := altSliceOver.forget (SSet.yonedaEquiv.symm g' : Δ[0] ⟶ S.op)
  have hπ : LiftsHomotopiesFromOne π := LiftsHomotopiesFromOne.altSliceOver_forget g'
  -- such an edge splits at its target
  have split : ∀ {x c : S _⦋0⦌} (e : Edge x c),
      IsOrth π (SSet.yonedaEquiv.symm (opEdge e).edge)
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) →
      ∃ u : Edge c x, Nonempty (Edge.CompStruct u e (Edge.id c)) := fun {x c} e he => by
    obtain ⟨L, hc, hc₀, hhc⟩ := hgen c
    obtain ⟨b, b₀, b₁, hb⟩ := exists_cls_comp_constCls_eq_of_isOrth e he hc hc₀ hhc.1
    obtain ⟨u, hu⟩ := hhc.exists_cls_comp_constCls_eq hc₀ hhc.1 (MapEdge.cls b b₀ b₁)
    obtain ⟨w, hw⟩ := TwoCells.exists_homMk_eq
      (HomotopyCategory.homMk u.toTruncated ≫ HomotopyCategory.homMk e.toTruncated)
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff u e w).2 hw.symm
    refine ⟨u, (TwoCells.nonempty_compStruct_iff u e _).2 (hw.symm.trans ?_)⟩
    refine hhc.homMk_eq_of_cls_comp_eq hc₀ hhc.1 w (Edge.id c) ?_
    rw [constCls_id, Category.comp_id, ← constCls_comp s, ← Category.assoc, hu, hb]
  obtain ⟨u, ⟨s⟩⟩ := split e he
  -- the splitting is orthogonal as well
  have hu : IsOrth π (SSet.yonedaEquiv.symm (opEdge u).edge)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) := by
    obtain ⟨t⟩ := nonempty_compStruct_opEdge s
    let β : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] := mapOfPair
      ⟨fun p : Fin 2 × Fin 2 => if p.1 = 0 then p.2.castSucc else 2, by
        decide +revert⟩
    have hid : (SSet.yonedaEquiv.symm (Edge.id (opObjEquiv.symm c : S.op _⦋0⦌)).edge :
        Δ[1] ⟶ S.op) = SSet.const (opObjEquiv.symm c) := by
      rw [Equiv.symm_apply_eq]
      exact congrArg (fun q : ⦋1⦌ ⟶ ⦋0⦌ => S.op.map q.op _) (Subsingleton.elim _ _)
    have edge : ∀ (j : Fin 3) (δ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]),
        δ ≫ β = stdSimplex.δ j →
          δ ≫ β ≫ SSet.yonedaEquiv.symm t.simplex = SSet.yonedaEquiv.symm (S.op.δ j t.simplex) :=
      fun j δ h => by rw [reassoc_of% h, SSet.δ_comp_yonedaEquiv_symm]
    have key : ∀ (j : Fin 3) (i : Fin 2) (δ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]),
        (∀ d s, δ.app d s = (endSimplex d i, s)) →
        (∀ r : Fin 2, (if i = 0 then r.castSucc else 2) = j.succAbove r) → δ ≫ β = stdSimplex.δ j :=
      fun j i δ hδ hr => by
        ext d s
        refine (congrArg (β.app d) (hδ d s)).trans ?_
        exact SSet.stdSimplex.ext _ _ fun l => hr _
    have := hπ.isOrth_of_square (β ≫ SSet.yonedaEquiv.symm t.simplex) ?_ ?_
    · have h₁ : (ι₁ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) ≫ β = stdSimplex.δ 0 := by
        ext d s
        exact SSet.stdSimplex.ext _ _ fun l =>
          (by decide : ∀ r : Fin 2, (if r = 0 then (1 : Fin 2).castSucc else (2 : Fin 3)) =
            (0 : Fin 3).succAbove r) _
      rwa [edge 0 _ h₁, t.d₀] at this
    · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · rw [edge 2 _ (key 2 0 _ (fun _ _ => rfl) (by decide)), t.d₂]
        exact he
      · have hconst : (CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 1))
            (𝟙 (Δ[1] : SSet.{u}))) ≫ β = SSet.const (stdSimplex.obj₀Equiv.symm 2) := by
          ext d s
          exact SSet.stdSimplex.ext _ _ fun l => rfl
        rw [reassoc_of% hconst, const_comp]
        exact hπ.isOrth_const_zero_const _
    · have h₀ : (ι₀ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) ≫ β = stdSimplex.δ 1 := by
        ext d s
        exact SSet.stdSimplex.ext _ _ fun l =>
          (by decide : ∀ r : Fin 2, (if r = 0 then (0 : Fin 2).castSucc else (2 : Fin 3)) =
            (1 : Fin 3).succAbove r) _
      rw [edge 1 _ h₀, t.d₁, opEdge_id, hid]
      exact hπ.isOrth_const_zero_const _
  obtain ⟨w, ⟨r⟩⟩ := split u hu
  have hue : HomotopyCategory.homMk u.toTruncated ≫ HomotopyCategory.homMk e.toTruncated = 𝟙 _ :=
    (HomotopyCategory.homMk_comp_homMk s.toTruncated).trans (HomotopyCategory.homMk_id _)
  have hwu : HomotopyCategory.homMk w.toTruncated ≫ HomotopyCategory.homMk u.toTruncated = 𝟙 _ :=
    (HomotopyCategory.homMk_comp_homMk r.toTruncated).trans (HomotopyCategory.homMk_id _)
  have hwe : HomotopyCategory.homMk w.toTruncated = HomotopyCategory.homMk e.toTruncated :=
    (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) hue.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hwu).trans (Category.id_comp _))))
  exact ⟨u, u, (TwoCells.nonempty_compStruct_iff e u _).2 (by
    rw [← hwe, hwu]
    exact (HomotopyCategory.homMk_id _).symm), ⟨s⟩⟩

/-- **A generator detects limits.**  A cocone in the opposite under a diagram with a colimit is a
colimit cocone exactly when the base of its cone is orthogonal to the fat slice over the
generator. -/
theorem isColimitCocone_iff_isOrth_generator [Quasicategory S] {g : S _⦋0⦌}
    (hgen : ∀ x : S _⦋0⦌, ∃ (L : SSet.{u}) (h : L ⊗ Δ[1] ⟶ S),
      ι₀ ≫ h = SSet.const g ∧ IsColimitCocone h x)
    {U : SSet.{u}} {h : U ⊗ Δ[1] ⟶ S.op} {x : S.op _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x)
    {hc : U ⊗ Δ[1] ⟶ S.op} {c : S.op _⦋0⦌} (hhc : IsColimitCocone hc c)
    (hp : ι₀ ≫ h = ι₀ ≫ hc) :
    IsColimitCocone h x ↔
      IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm
          (opObjEquiv.symm g : S.op _⦋0⦌) : Δ[0] ⟶ S.op))
        (coneDesc h x hx) (coneBase U) := by
  have : Quasicategory S.op := JoyalHorn.quasicategory_op
  refine ⟨fun hh => isOrth_coneBase h x hh hx _, fun ho => ?_⟩
  obtain ⟨x, rfl⟩ := opObjEquiv.symm.surjective x
  obtain ⟨c, rfl⟩ := opObjEquiv.symm.surjective c
  obtain ⟨P, v, hP₀, hP₁, hPb, hPv, hinv⟩ := exists_comparison hhc hhc.1 hx hp
  obtain ⟨e, rfl⟩ : ∃ e : Edge (X := S) x c, opEdge e = v :=
    ⟨Edge.mk (opObjEquiv v.edge)
      ((congrArg opObjEquiv (op_δ S 0 v.edge)).symm.trans (congrArg opObjEquiv v.tgt_eq))
      ((congrArg opObjEquiv (op_δ S 1 v.edge)).symm.trans (congrArg opObjEquiv v.src_eq)),
      Edge.ext rfl⟩
  have he := ((LiftsHomotopiesFromOne.altSliceOver_forget
    (opObjEquiv.symm g : S.op _⦋0⦌)).isOrth_coneBase_iff P _ hPb
      (hP₀ ▸ isOrth_coneBase hc _ hhc hhc.1 _)).1 (hP₁ ▸ ho)
  obtain ⟨g', l', ⟨s⟩, ⟨t⟩⟩ :=
    (isInvertibleEdge_of_isOrth_generator hgen e (hPv ▸ he)).opEdge
  exact hinv (SSet.isInvertibleEdge_of_left_right _ s t)

end InfinityCat
