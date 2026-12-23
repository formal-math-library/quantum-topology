import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.LocalObjects.Calculus
import Canon.Lemmas.InfinityCat.LocalObjects.Cone
import Canon.Lemmas.InfinityCat.PrRLimits.ArrowNaturality
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Orthogonal edges in the homotopy category

An edge that is orthogonal to the fat slice over an object `z` induces by precomposition a
bijection of the morphisms of the homotopy category to `z`: this is the statement on components
of the equivalence of mapping spaces.

## Main results

* `InfinityCat.IsOrth.bijective_homMk_comp`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {C : SSet.{u}}

/-- A degenerate edge of the interval is an end. -/
theorem edge_id_eq_endSimplex (i : Fin 2) :
    (Edge.id (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm i)).edge =
      endSimplex (op ⦋1⦌) i :=
  SSet.stdSimplex.ext _ _ fun _ => rfl

/-- A square with the bottom `b` and a constant top at `z` has sides whose composites agree with
`b`. -/
theorem exists_sides_of_cocone_square [Quasicategory C] {x y z : C _⦋0⦌}
    (G : Δ[1] ⊗ Δ[1] ⟶ C) (b : Edge x y) (hG₀ : ι₀ ≫ G = SSet.yonedaEquiv.symm b.edge)
    (hG₁ : ι₁ ≫ G = SSet.const z) :
    ∃ (l : Edge x z) (r : Edge y z),
      l.edge = G.app _ (endSimplex (op ⦋1⦌) 0, intervalEdge.edge) ∧
        r.edge = G.app _ (endSimplex (op ⦋1⦌) 1, intervalEdge.edge) ∧
        HomotopyCategory.homMk b.toTruncated ≫ HomotopyCategory.homMk r.toTruncated =
          HomotopyCategory.homMk l.toTruncated := by
  have e₀ : ∀ {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj d),
      G.app d (t, endSimplex d 0) = (SSet.yonedaEquiv.symm b.edge).app d t := fun {d} t =>
    congrArg (fun φ : Δ[1] ⟶ C => φ.app d t) hG₀
  have e₁ : ∀ {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj d),
      G.app d (t, endSimplex d 1) = (SSet.const z : Δ[1] ⟶ C).app d t := fun {d} t =>
    congrArg (fun φ : Δ[1] ⟶ C => φ.app d t) hG₁
  let v : Fin 2 → (Δ[1] : SSet.{u}) _⦋0⦌ := fun i => stdSimplex.obj₀Equiv.symm i
  have hv : ∀ i, v i = endSimplex (op ⦋0⦌) i := fun i => SSet.stdSimplex.ext _ _ fun _ => rfl
  have h00 : G.app _ (v 0, v 0) = x :=
    ((congrArg (fun w => G.app _ (v 0, w)) (hv 0)).trans (e₀ _)).trans
      ((yonedaEquiv_symm_app_zero _).trans b.src_eq)
  have h10 : G.app _ (v 1, v 0) = y :=
    ((congrArg (fun w => G.app _ (v 1, w)) (hv 0)).trans (e₀ _)).trans
      ((yonedaEquiv_symm_app_one _).trans b.tgt_eq)
  have hv1 : ∀ i, G.app _ (v i, v 1) = z := fun i =>
    ((congrArg (fun w => G.app _ (v i, w)) (hv 1)).trans (e₁ _)).trans (const_app_vertex z _)
  let side : ∀ i, Edge (v i) (v i) → Edge (G.app _ (v i, v 0)) (G.app _ (v i, v 1)) := fun i p =>
    (LocalizationExistence.pairEdge p intervalEdge).map G
  refine ⟨(side 0 (Edge.id _)).ofEq h00 (hv1 0), (side 1 (Edge.id _)).ofEq h10 (hv1 1),
    congrArg (fun w => G.app _ (w, intervalEdge.edge)) (edge_id_eq_endSimplex 0),
    congrArg (fun w => G.app _ (w, intervalEdge.edge)) (edge_id_eq_endSimplex 1), ?_⟩
  refine Eq.trans (HoCat.square_congr (LocalizationExistence.homMk_square G intervalEdge
      intervalEdge) (a' := b) ?_ rfl (c' := (side 0 (Edge.id _)).ofEq h00 (hv1 0)) rfl
    (d' := Edge.id z) ?_)
    ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _))
  · refine ((congrArg (fun w => G.app _ (intervalEdge.edge, w)) (edge_id_eq_endSimplex 0)).trans
      (e₀ _)).trans ?_
    change (SSet.yonedaEquiv.symm b.edge).app _ (SSet.yonedaEquiv (𝟙 Δ[1])) = b.edge
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  · refine ((congrArg (fun w => G.app _ (intervalEdge.edge, w)) (edge_id_eq_endSimplex 1)).trans
      (e₁ _)).trans ?_
    exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => C.map φ.op z) (Subsingleton.elim _ _)

/-- The square `(i, j) ↦ i` for `j = 0` and `2` for `j = 1` in the triangle. -/
noncomputable def triangleSquare : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] :=
  mapOfPair ⟨fun x => if x.2 = 0 then x.1.castSucc else Fin.last 2, fun x y h => by
    have h₁ := h.1
    have h₂ := h.2
    revert h₁ h₂
    revert x y
    decide⟩

/-- A triangle gives a square with the first side at the bottom, a constant top and the other two
sides upright. -/
theorem exists_cocone_square_of_compStruct {x y z : C _⦋0⦌} {b : Edge x y} {r : Edge y z}
    {l : Edge x z} (t : Edge.CompStruct b r l) :
    ∃ G : Δ[1] ⊗ Δ[1] ⟶ C, ι₀ ≫ G = SSet.yonedaEquiv.symm b.edge ∧ ι₁ ≫ G = SSet.const z ∧
      (∀ d (s : (Δ[1] : SSet.{u}).obj d),
        G.app d (endSimplex d 0, s) = (SSet.yonedaEquiv.symm l.edge).app d s) ∧
      ∀ d (s : (Δ[1] : SSet.{u}).obj d),
        G.app d (endSimplex d 1, s) = (SSet.yonedaEquiv.symm r.edge).app d s := by
  have key : ∀ (i : Fin 3) (d : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj d),
      (SSet.yonedaEquiv.symm t.simplex).app d ((stdSimplex.δ i).app d s) =
        (SSet.yonedaEquiv.symm (C.δ i t.simplex)).app d s := fun i d s =>
    congrArg (fun φ : Δ[1] ⟶ C => φ.app d s) (stdSimplex.δ_comp_yonedaEquiv_symm _ _)
  refine ⟨triangleSquare ≫ SSet.yonedaEquiv.symm t.simplex, ?_, ?_, fun d s => ?_, fun d s => ?_⟩
  · ext d s
    refine Eq.trans ?_ ((key 2 d s).trans
      (congrArg (fun w => (SSet.yonedaEquiv.symm w).app d s) t.d₂))
    exact congrArg ((SSet.yonedaEquiv.symm t.simplex).app d) (SSet.stdSimplex.ext _ _ fun i =>
      (by decide : ∀ r : Fin 2, r.castSucc = (2 : Fin 3).succAbove r) _)
  · ext d s
    refine Eq.trans ?_ ((key 0 d (endSimplex d 1)).trans ((congrArg
      (fun w => (SSet.yonedaEquiv.symm w).app d (endSimplex d 1)) t.d₀).trans ?_))
    · exact congrArg ((SSet.yonedaEquiv.symm t.simplex).app d)
        (SSet.stdSimplex.ext _ _ fun i => rfl)
    · have e : (endSimplex d 1 : (Δ[1] : SSet.{u}).obj d) = (Δ[1] : SSet.{u}).map
          (SimplexCategory.const d.unop ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 1) :=
        SSet.stdSimplex.ext _ _ fun _ => rfl
      rw [e, NatTrans.naturality_apply, yonedaEquiv_symm_app_one, r.tgt_eq]
      rfl
  · refine Eq.trans ?_ ((key 1 d s).trans
      (congrArg (fun w => (SSet.yonedaEquiv.symm w).app d s) t.d₁))
    exact congrArg ((SSet.yonedaEquiv.symm t.simplex).app d) (SSet.stdSimplex.ext _ _ fun i =>
      (by decide : ∀ r : Fin 2, (if r = 0 then (0 : Fin 2).castSucc else Fin.last 2) =
        (1 : Fin 3).succAbove r) _)
  · refine Eq.trans ?_ ((key 0 d s).trans
      (congrArg (fun w => (SSet.yonedaEquiv.symm w).app d s) t.d₀))
    exact congrArg ((SSet.yonedaEquiv.symm t.simplex).app d) (SSet.stdSimplex.ext _ _ fun i =>
      (by decide : ∀ r : Fin 2, (if r = 0 then (1 : Fin 2).castSucc else Fin.last 2) =
        (0 : Fin 3).succAbove r) _)

/-- **Orthogonal edges induce bijections** of the morphisms to the object of the slice. -/
theorem IsOrth.bijective_homMk_comp [Quasicategory C] {n m z : C _⦋0⦌} (s : Edge n m)
    (h : IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C))
      (SSet.yonedaEquiv.symm s.edge)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1])) :
    Function.Bijective fun k : HomotopyCategory.mk (V := (truncation 2).obj C) m ⟶
        HomotopyCategory.mk z => HomotopyCategory.homMk s.toTruncated ≫ k := by
  have hself : ∀ w : C _⦋1⦌,
      (SSet.yonedaEquiv.symm w).app _ intervalEdge.edge = w := fun w => by
    change (SSet.yonedaEquiv.symm w).app _ (SSet.yonedaEquiv (𝟙 Δ[1])) = w
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  -- lifts of the source of `s`
  have hpt : ∀ e : Edge n z, ∃ a : Δ[0] ⟶ altSliceOver (SSet.yonedaEquiv.symm z),
      a ▷ Δ[1] ≫ altSliceOver.cocone z = snd _ _ ≫ SSet.yonedaEquiv.symm e.edge ∧
        a ≫ altSliceOver.forget _ = (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫
          SSet.yonedaEquiv.symm s.edge := fun e => by
    refine exists_lift_of_cocone _ _ ?_ ?_
    · rw [← Category.assoc, ι₀_snd, const_comp, const_comp, yonedaEquiv_symm_app_zero,
        yonedaEquiv_symm_app_zero]
      exact congrArg SSet.const (e.src_eq.trans s.src_eq.symm)
    · rw [← Category.assoc, ι₁_snd, const_comp, yonedaEquiv_symm_app_one]
      exact congrArg SSet.const e.tgt_eq
  refine ⟨fun k k' hkk' => ?_, fun k => ?_⟩
  · obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq k
    obtain ⟨e'', rfl⟩ := TwoCells.exists_homMk_eq k'
    obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq
      (HomotopyCategory.homMk s.toTruncated ≫ HomotopyCategory.homMk e'.toTruncated)
    obtain ⟨a, ha, haf⟩ := hpt e
    -- a triangle on `s` gives a lift of `s` at `a`
    have hlift : ∀ e₁ : Edge m z, Edge.CompStruct s e₁ e →
        ∃ l : Δ[1] ⟶ altSliceOver (SSet.yonedaEquiv.symm z),
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ l = a ∧
          l ≫ altSliceOver.forget _ = SSet.yonedaEquiv.symm s.edge ∧
          (l ▷ Δ[1] ≫ altSliceOver.cocone z).app _ (endSimplex (op ⦋1⦌) 1, intervalEdge.edge) =
            e₁.edge := fun e₁ t => by
      obtain ⟨G, hG₀, hG₁, hGl, hGr⟩ := exists_cocone_square_of_compStruct t
      obtain ⟨l, hl, hlf⟩ := exists_lift_of_cocone (SSet.yonedaEquiv.symm s.edge) G hG₀ hG₁
      refine ⟨l, altSliceOver.hom_ext_cocone ?_, hlf, ?_⟩
      · rw [comp_whiskerRight_assoc, hl, ha]
        ext d ⟨o, r⟩
        refine Eq.trans (congrArg (fun w => G.app d (w, r)) ?_) (hGl d r)
        exact SSet.stdSimplex.ext _ _ fun _ => rfl
      · rw [hl]
        exact (hGr _ _).trans (hself _)
    obtain ⟨t'⟩ := (TwoCells.nonempty_compStruct_iff s e' e).2 he.symm
    obtain ⟨t''⟩ := (TwoCells.nonempty_compStruct_iff s e'' e).2 (hkk'.symm.trans he.symm)
    obtain ⟨l', hl'a, hl'f, hl'⟩ := hlift e' t'
    obtain ⟨l'', hl''a, hl''f, hl''⟩ := hlift e'' t''
    obtain ⟨K, hK₀, hK₁, -, hKf⟩ := h.exists_homotopy l' l'' hl'f hl''f (fst _ _ ≫ a)
      (by rw [Category.assoc, haf]) (by rw [ι₀_fst_assoc, hl'a]) (by rw [ι₁_fst_assoc, hl''a])
    -- the square at the end `1`
    let p : Δ[1] ⟶ (Δ[1] ⊗ Δ[1] : SSet.{u}) :=
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)
    let Q : Δ[1] ⊗ Δ[1] ⟶ C := p ▷ Δ[1] ≫ K ▷ Δ[1] ≫ altSliceOver.cocone z
    have hidm : SSet.yonedaEquiv.symm (Edge.id m).edge = (SSet.const m : Δ[1] ⟶ C) := by
      rw [Equiv.symm_apply_eq]
      exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => C.map φ.op m) (Subsingleton.elim _ _)
    obtain ⟨q', q'', hq', hq'', hq⟩ := exists_sides_of_cocone_square Q (Edge.id m)
      (by
        simp only [Q]
        rw [ι₀_comp_assoc, ι₀_comp_assoc, altSliceOver.ι₀_cocone, hKf, lift_fst_assoc, hidm,
          const_comp, yonedaEquiv_symm_app_one]
        exact congrArg SSet.const s.tgt_eq)
      (by
        simp only [Q]
        rw [ι₁_comp_assoc, ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const, comp_const])
    have hside : ∀ (i : Fin 2) (l : Δ[1] ⟶ altSliceOver (SSet.yonedaEquiv.symm z)),
        (∀ d (t : (Δ[1] : SSet.{u}).obj d), K.app d (t, endSimplex d i) = l.app d t) →
        Q.app _ (endSimplex (op ⦋1⦌) i, intervalEdge.edge) =
          (l ▷ Δ[1] ≫ altSliceOver.cocone z).app _
            (endSimplex (op ⦋1⦌) 1, intervalEdge.edge) := fun i l hl => by
      refine Eq.trans ?_ (congrArg (fun w => (altSliceOver.cocone z).app _ (w, intervalEdge.edge))
        (hl (op ⦋1⦌) (endSimplex (op ⦋1⦌) 1)))
      exact congrArg (fun w => (altSliceOver.cocone z).app _ (K.app _ w, intervalEdge.edge))
        (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) rfl)
    obtain rfl : q' = e' := Edge.ext (hq'.trans ((hside 0 l'
      fun d t => congrArg (fun φ : Δ[1] ⟶ _ => φ.app d t) hK₀).trans hl'))
    obtain rfl : q'' = e'' := Edge.ext (hq''.trans ((hside 1 l''
      fun d t => congrArg (fun φ : Δ[1] ⟶ _ => φ.app d t) hK₁).trans hl''))
    exact hq.symm.trans ((congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans
      (Category.id_comp _))
  · obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq k
    obtain ⟨a, ha, haf⟩ := hpt e
    obtain ⟨l, hla, hlf⟩ := h.exists_lift a haf
    obtain ⟨e', r, he', hr, hsr⟩ := exists_sides_of_cocone_square
      (l ▷ Δ[1] ≫ altSliceOver.cocone z) s
      (by rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone, hlf])
      (by rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const])
    refine ⟨HomotopyCategory.homMk r.toTruncated, hsr.trans ?_⟩
    refine congrArg (fun d => HomotopyCategory.homMk d) (Truncated.Edge.ext ?_)
    refine he'.trans (Eq.trans ?_ (hself e.edge))
    refine Eq.trans ?_ (congrArg (fun φ : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ C =>
      φ.app _ ((Δ[0] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (stdSimplex.obj₀Equiv.symm 0), intervalEdge.edge)) ha)
    rw [← hla]
    exact congrArg (fun w => (altSliceOver.cocone z).app _ (l.app _ w, intervalEdge.edge))
      (SSet.stdSimplex.ext _ _ fun _ => rfl)

end InfinityCat
