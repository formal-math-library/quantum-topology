import Canon.Lemmas.InfinityCat.AltSliceQuasicategory
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.SSet.HomSpaceEdge
import Canon.Lemmas.SSet.JoyalHorn.Basic

/-!
# A vertex with contractible mapping spaces is strongly initial

In a quasicategory `X` a vertex `x` all of whose mapping spaces `Map(x, y)` are contractible is
strongly initial (Lurie, *Higher topos theory*, Corollary 1.2.12.5).  The projection to `X` of the
slice under `x` is a trivial fibration: a boundary over a simplex is moved to the fibre over the
last vertex of the simplex, filled there and moved back.  The slice has the degenerate edge at
`x` as a strongly initial vertex, and trivial fibrations preserve these.

## Main results

* `InfinityCat.isStronglyInitial_of_isHomInitial`: such a vertex is strongly initial.
* `InfinityCat.isColimitCocone_of_sset`: so a colimit cocone in the sense of mapping spaces is
  one in the sense of strongly initial vertices.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace HomInitial

variable {X : SSet.{u}}

/-- The point is a quasicategory. -/
theorem quasicategory_point : Quasicategory (Δ[0] : SSet.{u}) where
  hornFilling' _ _ _ _ _ :=
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- A degenerate edge of a quasicategory is coCartesian over the point. -/
theorem isCoCartesianEdge_degenerate [Quasicategory X] {e : X _⦋1⦌} {z : X _⦋0⦌}
    (he : e = X.σ 0 z) : IsCoCartesianEdge (stdSimplex.isTerminalObj₀.from X) e :=
  fun n σ₀ τ w hd => by
    have := (quasicategory_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from X)
      stdSimplex.isTerminalObj₀).1 inferInstance
    have := quasicategory_point.{u}
    exact SSet.JoyalHorn.exists_lift_horn_zero_of_isEquivalenceEdge σ₀ τ w (hornInitialEdge n)
      rfl rfl ⟨(Edge.InvStruct.invStructId z).ofEq (he.symm.trans hd.symm)⟩

/-- A map given on a simplicial subset `A` with all the vertices, as a homotopy from the
restriction of `w`, extends when its edges over first vertices of new simplices are
degenerate. -/
theorem exists_extension_zero [Quasicategory X] {B : SSet.{u}} (A : B.Subcomplex)
    (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) (g : Δ[1] ⊗ (A : SSet.{u}) ⟶ X) (w : B ⟶ X)
    (hgw : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (A : SSet.{u})) ≫ g = A.ι ≫ w)
    (hedge : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∈ B.nonDegenerate (n + 1) →
      b ∉ A.obj (op ⦋n + 1⦌) → ∃ z, SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const (Y := (A : SSet.{u}))
        ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op b, hA _⟩) ≫ g) = X.σ 0 z) :
    ∃ l : Δ[1] ⊗ B ⟶ X, Δ[1] ◁ A.ι ≫ l = g ∧
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) ≫ l = w := by
  have := (quasicategory_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from X)
    stdSimplex.isTerminalObj₀).1 inferInstance
  obtain ⟨l, h₁, h₂, -⟩ := exists_lift_homotopy_zero (p := stdSimplex.isTerminalObj₀.from X) A hA
    g w (stdSimplex.isTerminalObj₀.from _) hgw (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) fun n b hb hbA =>
      isCoCartesianEdge_degenerate (hedge n b hb hbA).choose_spec
  exact ⟨l, h₁, h₂⟩

/-- A map given on a simplicial subset `A` with all the vertices, as a homotopy to the
restriction of `w`, extends when its edges over last vertices of new simplices are
degenerate. -/
theorem exists_extension_one [Quasicategory X] {B : SSet.{u}} (A : B.Subcomplex)
    (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) (g : Δ[1] ⊗ (A : SSet.{u}) ⟶ X) (w : B ⟶ X)
    (hgw : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (A : SSet.{u})) ≫ g = A.ι ≫ w)
    (hedge : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∈ B.nonDegenerate (n + 1) →
      b ∉ A.obj (op ⦋n + 1⦌) → ∃ z, SSet.yonedaEquiv (lift (𝟙 Δ[1]) (const (Y := (A : SSet.{u}))
        ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last _)).op b, hA _⟩) ≫ g) = X.σ 0 z) :
    ∃ l : Δ[1] ⊗ B ⟶ X, Δ[1] ◁ A.ι ≫ l = g ∧
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 B) ≫ l = w := by
  have := (quasicategory_iff_of_isTerminal (stdSimplex.isTerminalObj₀.from X)
    stdSimplex.isTerminalObj₀).1 inferInstance
  have := quasicategory_point.{u}
  obtain ⟨l, h₁, h₂, -⟩ := exists_lift_homotopy_one (p := stdSimplex.isTerminalObj₀.from X) A hA
    g w (stdSimplex.isTerminalObj₀.from _) hgw (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) fun n b hb hbA =>
      ⟨(Edge.InvStruct.invStructId _).ofEq (hedge n b hb hbA).choose_spec.symm⟩
  exact ⟨l, h₁, h₂⟩

/-- The endpoint `i` of the interval, crossed with `T`. -/
noncomputable abbrev endMap (i : Fin 2) (T : SSet.{u}) : T ⟶ Δ[1] ⊗ T :=
  lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 T)

/-- The two ends of a map on the cylinder on the boundary are glued to it. -/
theorem exists_glue_ends {T : SSet.{u}} (S : T.Subcomplex) (G : Δ[1] ⊗ (S : SSet.{u}) ⟶ X)
    (g₀ g₁ : T ⟶ X) (h₀ : endMap 0 (S : SSet.{u}) ≫ G = S.ι ≫ g₀)
    (h₁ : endMap 1 (S : SSet.{u}) ≫ G = S.ι ≫ g₁) :
    ∃ f : ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd S : SSet.{u}) ⟶ X,
      (∀ d y, y.1.1 = endSimplex d 0 → f.app d y = g₀.app d y.1.2) ∧
      (∀ d y, y.1.1 = endSimplex d 1 → f.app d y = g₁.app d y.1.2) ∧
      ∀ d y (hy : y.1.2 ∈ S.obj d), f.app d y = G.app d (y.1.1, ⟨y.1.2, hy⟩) := by
  obtain ⟨f, hf₀, hf₁, hfG⟩ := exists_glueEnds S
    (CartesianMonoidalCategory.lift (snd _ _) (fst _ _) ≫ G) g₀ g₁ h₀ h₁
  let s : ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd S : SSet.{u}) ⟶
      (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) :=
    Subcomplex.lift (Subcomplex.ι _ ≫ CartesianMonoidalCategory.lift (snd _ _) (fst _ _)) (by
      rintro d _ ⟨y, rfl⟩
      exact (Subcomplex.mem_unionProd_iff _ _ _).2
        ((Subcomplex.mem_unionProd_iff _ _ _).1 y.2).symm)
  exact ⟨s ≫ f, fun d y hy => hf₀ d (s.app d y) hy, fun d y hy => hf₁ d (s.app d y) hy,
    fun d y hy => hfG d (s.app d y) hy⟩

variable [Quasicategory X] {x : X _⦋0⦌}

/-- The projection of the slice under `x` lifts a boundary over a simplex, on cylinders: a family
of edges out of `x` to the values of `w` given on the boundary extends to the simplex. -/
theorem exists_cone (hx : IsHomInitial X x) : ∀ (m : ℕ) (w : Δ[m] ⟶ X)
    (a : Δ[1] ⊗ (∂Δ[m] : SSet.{u}) ⟶ X),
    endMap 0 _ ≫ a = const x → endMap 1 _ ≫ a = ∂Δ[m].ι ≫ w →
      ∃ l : Δ[1] ⊗ Δ[m] ⟶ X, Δ[1] ◁ ∂Δ[m].ι ≫ l = a ∧
        endMap 0 _ ≫ l = const x ∧ endMap 1 _ ≫ l = w := by
  intro m w a ha₀ ha₁
  obtain _ | m := m
  · obtain ⟨d, -⟩ := (trivialFibrations_toUnit_iff_boundary _).1
      (hx (w.app _ (stdSimplex.obj₀Equiv.symm 0))) 0
      (show (∂Δ[0] : SSet.{u}) ⟶ homSpace X x (w.app _ (stdSimplex.obj₀Equiv.symm 0)) from
        { app := fun d => ↾fun z => absurd z.2 (by simp [boundary_zero])
          naturality := fun d d' φ => by ext z; exact absurd z.2 (by simp [boundary_zero]) })
    refine ⟨homSpaceCylinder d, ?_, lift_const_zero_homSpaceCylinder d, ?_⟩
    · ext d' ⟨s, z⟩
      exact absurd z.2 (by simp [boundary_zero])
    · refine (lift_const_one_homSpaceCylinder d).trans ?_
      have e : SSet.yonedaEquiv.symm (w.app _ (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) = w := by
        rw [SSet.yonedaEquiv_symm_zero, ← const_comp]
        conv_rhs => rw [← Category.id_comp w]
        exact congrArg (· ≫ w) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      exact (SSet.yonedaEquiv_symm_zero _).symm.trans e
  -- the contraction of the simplex to its last vertex
  let h : Δ[1] ⊗ (Δ[m + 1] : SSet.{u}) ⟶ Δ[m + 1] :=
    { app := fun d => ↾fun q => stdSimplex.objMk
        ⟨fun l => if stdSimplex.asOrderHom q.1 l = 0 then stdSimplex.asOrderHom q.2 l
          else Fin.last (m + 1), fun i j hij => by
            have h₁ := (stdSimplex.asOrderHom q.1).monotone hij
            have h₂ := (stdSimplex.asOrderHom q.2).monotone hij
            dsimp only
            split_ifs with hi hj hj
            · exact h₂
            · exact Fin.le_last _
            · rw [hj] at h₁
              exact absurd (le_antisymm h₁ (Fin.zero_le _)) hi
            · exact le_rfl⟩
      naturality := fun _ _ _ => rfl }
  have hzero : ∀ (d : SimplexCategoryᵒᵖ) (j : (Δ[m + 1] : SSet.{u}).obj d),
      h.app d (endSimplex d 0, j) = j := fun d j => stdSimplex.ext _ _ fun l =>
    (if_pos rfl : (if stdSimplex.asOrderHom (endSimplex.{u} d 0) l = 0 then
      stdSimplex.asOrderHom j l else Fin.last (m + 1)) = stdSimplex.asOrderHom j l)
  have hone : ∀ (d : SimplexCategoryᵒᵖ) (j : (Δ[m + 1] : SSet.{u}).obj d),
      h.app d (endSimplex d 1, j) = (Δ[m + 1] : SSet.{u}).map
        (SimplexCategory.const d.unop ⦋0⦌ 0).op
          (stdSimplex.obj₀Equiv.symm (Fin.last (m + 1))) := fun d j => stdSimplex.ext _ _ fun l =>
    (if_neg (by decide : (1 : Fin 2) ≠ 0) :
      (if stdSimplex.asOrderHom (endSimplex.{u} d 1) l = 0 then
        stdSimplex.asOrderHom j l else Fin.last (m + 1)) = Fin.last (m + 1))
  let D : (Δ[m + 1] : SSet.{u}).Subcomplex := ∂Δ[m + 1]
  let E₁ : (Δ[1] : SSet.{u}).Subcomplex := ∂Δ[1]
  have hvD : ∀ b : (Δ[m + 1] : SSet.{u}) _⦋0⦌, b ∈ D.obj (op ⦋0⦌) := fun b => by
    simp [D, boundary_obj_eq_univ]
  have hvE : ∀ b : (Δ[1] : SSet.{u}) _⦋0⦌, b ∈ E₁.obj (op ⦋0⦌) := fun b => by
    simp [E₁, boundary_obj_eq_univ]
  -- the push to the last vertex on the boundary
  let T : SSet.{u} := Δ[1] ⊗ (D : SSet.{u})
  let A : T.Subcomplex := E₁.preimage (fst _ _)
  have hAT : ∀ {d} (q : T.obj d), q ∈ A.obj d → ∃ i, q.1 = endSimplex d i := fun q hq =>
    exists_eq_endSimplex_of_mem_boundary hq
  let g : Δ[1] ⊗ (A : SSet.{u}) ⟶ X :=
    { app := fun d => ↾fun q => if q.2.1.1 = endSimplex d 0 then X.map (SimplexCategory.const
          d.unop ⦋0⦌ 0).op x
        else w.app d (h.app d (q.1, q.2.1.2.1))
      naturality := fun d d' φ => by
        ext ⟨s, ⟨⟨t, j⟩, hA⟩⟩
        obtain ⟨i, rfl⟩ := hAT (t, j) hA
        change (if (Δ[1] : SSet.{u}).map φ (endSimplex d i) = endSimplex d' 0 then _ else _) =
          X.map φ (if endSimplex d i = endSimplex d 0 then _ else _)
        rw [map_endSimplex]
        obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
        · rw [if_pos rfl, if_pos rfl, ← Functor.map_comp_apply]
          rfl
        · rw [if_neg fun e => endSimplex_zero_ne_one _ e.symm,
            if_neg fun e => endSimplex_zero_ne_one _ e.symm]
          refine Eq.trans ?_ (NatTrans.naturality_apply w φ _)
          exact congrArg (w.app d') (NatTrans.naturality_apply h φ ((s, j.1) :
            (Δ[1] : SSet.{u}).obj d × (Δ[m + 1] : SSet.{u}).obj d)) }
  obtain ⟨G, hG, hGs⟩ := exists_extension_zero A (fun b => hvE b.1) g a (by
    ext d ⟨⟨t, j⟩, hA⟩
    obtain ⟨i, rfl⟩ := hAT (t, j) hA
    change (if endSimplex d i = endSimplex d 0 then _ else _) = a.app d (endSimplex d i, j)
    obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
    · rw [if_pos rfl]
      exact (congrArg (fun φ : (D : SSet.{u}) ⟶ X => φ.app d j) ha₀).symm
    · rw [if_neg fun e => endSimplex_zero_ne_one _ e.symm]
      refine Eq.trans ?_ (congrArg (fun φ : (D : SSet.{u}) ⟶ X => φ.app d j) ha₁).symm
      exact congrArg (w.app d) (hzero d _)) (fun n b hb hbA => by
    refine ⟨x, (if_pos ?_).trans ?_⟩
    · refine stdSimplex.ext _ _ fun l => ?_
      by_contra h0
      refine hbA ?_
      change b.1 ∈ E₁.obj _
      have hall : ∀ i, stdSimplex.asOrderHom b.1 i = 1 := fun i => by
        have h1 : stdSimplex.asOrderHom b.1 0 = 1 :=
          (by decide : ∀ v : Fin 2, v ≠ 0 → v = 1) _ h0
        have := (stdSimplex.asOrderHom b.1).monotone (Fin.zero_le i)
        rw [h1] at this
        exact le_antisymm (Fin.le_last _) this
      rw [show b.1 = endSimplex _ 1 from stdSimplex.ext _ _ hall]
      exact E₁.map _ (hvE _)
    · rw [Subsingleton.elim (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ 0)]
      rfl)
  have hGA : ∀ d (s : (Δ[1] : SSet.{u}).obj d) (q : T.obj d) (hq : q ∈ A.obj d),
      G.app d (s, q) = g.app d (s, ⟨q, hq⟩) :=
    fun d s q hq => congrArg (fun φ => φ.app d (s, ⟨q, hq⟩)) hG
  -- filling in the fibre over the last vertex
  let wl : X _⦋0⦌ := w.app _ (stdSimplex.obj₀Equiv.symm (Fin.last (m + 1)))
  obtain ⟨k, hk⟩ := exists_homSpaceCylinder_eq (x := x) (y := wl) (endMap 1 T ≫ G)
    (by
      ext d j
      refine (hGA d _ (endSimplex d 0, j) (E₁.map _ (hvE _))).trans ?_
      exact if_pos rfl)
    (by
      ext d j
      refine (hGA d _ (endSimplex d 1, j) (E₁.map _ (hvE _))).trans ?_
      refine (if_neg fun e => endSimplex_zero_ne_one _ e.symm).trans ?_
      refine Eq.trans ?_ (NatTrans.naturality_apply w (SimplexCategory.const d.unop ⦋0⦌ 0).op _)
      exact congrArg (w.app d) (hone d _))
  obtain ⟨K, hK⟩ := (trivialFibrations_toUnit_iff_boundary _).1 (hx wl) _ k
  have hKb : Δ[1] ◁ D.ι ≫ homSpaceCylinder K = endMap 1 T ≫ G := by
    rw [← homSpaceCylinder_comp, hK, hk]
  -- and moving back
  let T' : SSet.{u} := Δ[1] ⊗ Δ[m + 1]
  let A' : T'.Subcomplex := E₁.unionProd D
  obtain ⟨g', hg'₀, hg'₁, hg'G⟩ := exists_glue_ends (T := Δ[1] ⊗ Δ[m + 1])
    (D.preimage (snd Δ[1] Δ[m + 1]))
    (lift (snd _ _ ≫ Subcomplex.ι _ ≫ fst _ _) (lift (fst _ _)
      (snd _ _ ≫ Subcomplex.lift (Subcomplex.ι _ ≫ snd _ _) (by
        rintro d _ ⟨z, rfl⟩
        exact z.2))) ≫ G)
    (const x) (h ≫ w) (by
      ext d z
      refine (hGA d _ (endSimplex d 0, _) (E₁.map _ (hvE _))).trans ?_
      exact if_pos rfl) (by
      ext d z
      refine (hGA d _ (endSimplex d 1, _) (E₁.map _ (hvE _))).trans ?_
      exact if_neg fun e => endSimplex_zero_ne_one _ e.symm)
  let sw : Δ[1] ⊗ T' ⟶ Δ[1] ⊗ (Δ[1] ⊗ Δ[m + 1]) :=
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))
  let g'' : Δ[1] ⊗ (A' : SSet.{u}) ⟶ X :=
    Subcomplex.lift (Δ[1] ◁ A'.ι ≫ sw) (by
      rintro d _ ⟨⟨s, z⟩, rfl⟩
      refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
      exact (Subcomplex.mem_unionProd_iff _ _ _).1 z.2) ≫ g'
  obtain ⟨L, hL, -⟩ := exists_extension_one A'
    (fun b => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (hvD _))) g'' (homSpaceCylinder K)
    (by
      ext d ⟨⟨t, j⟩, hA⟩
      change g'.app d ⟨(t, (endSimplex d 1, j)), _⟩ = (homSpaceCylinder K).app d (t, j)
      rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hA with hj | ht
      · refine Eq.trans (hg'G d _ ?_) ?_
        · exact hj
        exact (congrArg (fun φ : Δ[1] ⊗ (D : SSet.{u}) ⟶ X => φ.app d (t, ⟨j, hj⟩)) hKb).symm
      · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary ht
        obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
        · exact (hg'₀ d _ rfl).trans
            (congrArg (fun φ : (Δ[m + 1] : SSet.{u}) ⟶ X => φ.app d j)
              (lift_const_zero_homSpaceCylinder K)).symm
        · refine (hg'₁ d _ rfl).trans (Eq.trans ?_
            (congrArg (fun φ : (Δ[m + 1] : SSet.{u}) ⟶ X => φ.app d j)
              (lift_const_one_homSpaceCylinder K)).symm)
          refine Eq.trans ?_ (NatTrans.naturality_apply w (SimplexCategory.const d.unop ⦋0⦌ 0).op _)
          exact congrArg (w.app d) (hone d _))
    (fun n b hb hbA => by
      have hb' := not_or.1 fun e => hbA ((Subcomplex.mem_unionProd_iff E₁ D b).2 e)
      have hlast : ∀ i, stdSimplex.asOrderHom b.2 (Fin.last _) = i ↔ i = Fin.last (m + 1) := by
        intro i
        obtain ⟨j, hj⟩ := not_not.1 hb'.1 (Fin.last (m + 1))
        have hle : stdSimplex.asOrderHom b.2 j ≤ stdSimplex.asOrderHom b.2 (Fin.last _) :=
          (stdSimplex.asOrderHom b.2).monotone (Fin.le_last j)
        rw [hj] at hle
        have := le_antisymm (Fin.le_last _) hle
        exact ⟨fun e => e.symm.trans this, fun e => this.trans e.symm⟩
      have ht : stdSimplex.asOrderHom b.1 (Fin.last _) = 1 := by
        obtain ⟨j, hj⟩ := not_not.1 hb'.2 1
        have hle : stdSimplex.asOrderHom b.1 j ≤ stdSimplex.asOrderHom b.1 (Fin.last _) :=
          (stdSimplex.asOrderHom b.1).monotone (Fin.le_last j)
        rw [hj] at hle
        exact le_antisymm (Fin.le_last _) hle
      refine ⟨wl, (hg'₁ _ _ (stdSimplex.ext _ _ fun _ => ht)).trans ?_⟩
      refine Eq.trans ?_ (NatTrans.naturality_apply w (SimplexCategory.σ (0 : Fin 1)).op _)
      refine congrArg (w.app _) (stdSimplex.ext _ _ fun l => ?_)
      change (if _ = 0 then stdSimplex.asOrderHom b.2 (Fin.last _) else Fin.last (m + 1)) =
        Fin.last (m + 1)
      split_ifs
      exacts [(hlast _).2 rfl, rfl])
  have hLA : ∀ d (s : (Δ[1] : SSet.{u}).obj d) (q : T'.obj d) (hq : q ∈ A'.obj d),
      L.app d (s, q) = g''.app d (s, ⟨q, hq⟩) :=
    fun d s q hq => congrArg (fun φ => φ.app d (s, ⟨q, hq⟩)) hL
  have hmem : ∀ d (i : Fin 2) (j : (Δ[m + 1] : SSet.{u}).obj d),
      ((endSimplex d i, j) : T'.obj d) ∈ A'.obj d := fun d i j =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (E₁.map _ (hvE _)))
  refine ⟨endMap 0 T' ≫ L, ?_, ?_, ?_⟩
  · ext d ⟨t, j⟩
    refine (hLA d _ (t, j.1) ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl j.2))).trans ?_
    refine Eq.trans (hg'G d _ ?_) ?_
    · exact j.2
    exact congrArg (fun φ : T ⟶ X => φ.app d (t, j)) hGs
  · ext d j
    refine (hLA d _ _ (hmem d 0 j)).trans ?_
    exact hg'₀ d _ rfl
  · ext d j
    refine (hLA d _ _ (hmem d 1 j)).trans ((hg'₁ d _ rfl).trans ?_)
    exact congrArg (w.app d) (hzero d _)

/-- Passing between the two orders of the factors of the cylinder of the slice under a point. -/
noncomputable def sliceCylinder (Z : SSet.{u}) : (Δ[0] ⊗ Z) ⊗ Δ[1] ⟶ Δ[1] ⊗ Z :=
  lift (snd _ _) (fst _ _ ≫ snd _ _)

/-- The inverse of `InfinityCat.HomInitial.sliceCylinder`. -/
noncomputable def cylinderSlice (Z : SSet.{u}) : Δ[1] ⊗ Z ⟶ (Δ[0] ⊗ Z) ⊗ Δ[1] :=
  lift (lift (stdSimplex.isTerminalObj₀.from _) (snd _ _)) (fst _ _)

/-- A cylinder is determined by its restriction along `InfinityCat.HomInitial.cylinderSlice`. -/
theorem cylinderSlice_cancel {Z W : SSet.{u}} (G : (Δ[0] ⊗ Z) ⊗ Δ[1] ⟶ W) :
    sliceCylinder Z ≫ cylinderSlice Z ≫ G = G := by
  rw [← Category.assoc]
  refine Eq.trans (congrArg (· ≫ G) ?_) (Category.id_comp G)
  refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _
    (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_) ?_
  · simp [sliceCylinder, cylinderSlice]
  · simp [sliceCylinder, cylinderSlice]

/-- An end of the cylinder, read in the slice, is the corresponding end there. -/
theorem endMap_cylinderSlice (i : Fin 2) (Z : SSet.{u}) :
    endMap i Z ≫ cylinderSlice Z =
      lift (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 Z))
        (const (stdSimplex.obj₀Equiv.symm i)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _
    (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_) ?_ <;> simp [cylinderSlice]

/-- The first end of a cylinder of the slice, read on the cylinder. -/
theorem endMap_zero_cylinderSlice_comp {Z W : SSet.{u}} {G : (Δ[0] ⊗ Z) ⊗ Δ[1] ⟶ W}
    {e : (Δ[0] ⊗ Z : SSet.{u}) ⟶ W} (h : ι₀ ≫ G = e) :
    endMap 0 Z ≫ cylinderSlice Z ≫ G = lift (stdSimplex.isTerminalObj₀.from _) (𝟙 Z) ≫ e := by
  rw [← h, ← Category.assoc, ← Category.assoc, endMap_cylinderSlice]
  rfl

/-- The second end of a cylinder of the slice, read on the cylinder. -/
theorem endMap_one_cylinderSlice_comp {Z W : SSet.{u}} {G : (Δ[0] ⊗ Z) ⊗ Δ[1] ⟶ W}
    {e : (Δ[0] ⊗ Z : SSet.{u}) ⟶ W} (h : ι₁ ≫ G = e) :
    endMap 1 Z ≫ cylinderSlice Z ≫ G = lift (stdSimplex.isTerminalObj₀.from _) (𝟙 Z) ≫ e := by
  rw [← h, ← Category.assoc, ← Category.assoc, endMap_cylinderSlice]
  rfl

/-- The projection to `X` of the slice under a vertex with contractible mapping spaces is a
trivial fibration. -/
theorem trivialFibrations_forget (hx : IsHomInitial X x) :
    trivialFibrations (altSlice.forget (const x : (Δ[0] : SSet.{u}) ⟶ X)) := by
  unfold SSet.trivialFibrations
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {s w} sq => ?_⟩
  obtain ⟨G, v, hG₀, hG₁, rfl⟩ := altSlice.exists_lift_eq s
  have hv : v = ∂Δ[m].ι ≫ w := by
    rw [← sq.w]
    ext d y
    exact (congrArg (v.app d) ((SSet.yonedaEquiv (n := d.unop)).apply_symm_apply y)).symm.trans
      (SSet.yonedaEquiv_comp ((SSet.yonedaEquiv (n := d.unop)).symm y) v).symm
  obtain ⟨l, hl, hl₀, hl₁⟩ := exists_cone hx m w (cylinderSlice _ ≫ G)
    (by rw [endMap_zero_cylinderSlice_comp hG₀, lift_fst_assoc, comp_const])
    (by rw [endMap_one_cylinderSlice_comp hG₁, lift_snd_assoc, Category.id_comp, hv])
  refine ⟨⟨⟨altSlice.lift (sliceCylinder _ ≫ l) w (by
      ext d ⟨o, y⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hl₀ d) y) (by
      ext d ⟨o, y⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hl₁ d) y), ?_, ?_⟩⟩⟩
  · rw [altSlice.comp_lift]
    congr 1
    · rw [← cylinderSlice_cancel G, ← hl]
      rfl
    · exact hv.symm
  · ext d y
    exact (SSet.yonedaEquiv_comp ((SSet.yonedaEquiv (n := d.unop)).symm y) w).trans
      (congrArg (w.app d) ((SSet.yonedaEquiv (n := d.unop)).apply_symm_apply y))

/-- The degenerate edge at `x` is a strongly initial vertex of the slice under `x`. -/
theorem isStronglyInitial_identity (x : X _⦋0⦌) :
    IsStronglyInitial (altSlice.coconeVertexOf (p := (const x : (Δ[0] : SSet.{u}) ⟶ X))
      (const x) x (comp_const _ _) (comp_const _ _)) := by
  intro n σ hσ
  obtain ⟨G, v, hG₀, hG₁, rfl⟩ := altSlice.exists_lift_eq σ
  obtain ⟨l, hl, hl₀⟩ := exists_extension_zero (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)
    (fun b => by simp [boundary_obj_eq_univ]) (cylinderSlice _ ≫ G) (const x)
    (by rw [endMap_zero_cylinderSlice_comp hG₀, lift_fst_assoc, comp_const, comp_const])
    (fun k b hb hbA => by
      refine ⟨x, Eq.trans ?_ (congrArg (fun φ => X.map φ x) (congrArg Quiver.Hom.op
        (Subsingleton.elim (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ 0))))⟩
      have hb0 : (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0).op b =
          stdSimplex.obj₀Equiv.symm 0 := by
        obtain ⟨i, hi⟩ := not_not.1 hbA 0
        exact stdSimplex.ext _ _ fun o => le_antisymm
          (hi ▸ (stdSimplex.asOrderHom b).monotone (Fin.zero_le i)) (Fin.zero_le _)
      have h := congrArg (fun t : (altSlice (const x : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌ =>
        t.1.1.app (op ⦋1⦌) (((Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0),
          (Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0)),
            SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) hσ
      refine Eq.trans ?_ h
      exact congrArg (G.app (op ⦋1⦌)) (Prod.ext (Prod.ext
        (stdSimplex.ext _ _ fun o => Subsingleton.elim (α := Fin 1) _ _)
        (Subtype.ext (stdSimplex.ext _ _ fun o => congrArg (fun t => t 0) hb0))) rfl))
  refine ⟨altSlice.lift (sliceCylinder _ ≫ l) (endMap 1 _ ≫ l) (by
      ext d ⟨o, y⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hl₀ d) y) (by
      ext d ⟨o, y⟩
      rfl), ?_⟩
  rw [altSlice.comp_lift]
  congr 1
  · rw [← cylinderSlice_cancel G, ← hl]
    rfl
  · have h := endMap_one_cylinderSlice_comp hG₁
    rw [lift_snd_assoc, Category.id_comp] at h
    rw [← h, ← hl, lift_whiskerLeft_assoc, Category.id_comp, ← Category.assoc, comp_lift,
      comp_const, Category.comp_id]

end HomInitial

variable {X : SSet.{u}} [Quasicategory X]

/-- In a quasicategory a vertex with contractible mapping spaces is strongly initial. -/
theorem isStronglyInitial_of_isHomInitial {x : X _⦋0⦌} (hx : IsHomInitial X x) :
    IsStronglyInitial x := by
  have h := (isStronglyInitial_app_iff_of_trivialFibration
    (HomInitial.trivialFibrations_forget hx) _).2 (HomInitial.isStronglyInitial_identity x)
  rwa [show (altSlice.forget (const x : (Δ[0] : SSet.{u}) ⟶ X)).app (op ⦋0⦌)
    (altSlice.coconeVertexOf (p := (const x : (Δ[0] : SSet.{u}) ⟶ X)) (const x) x
      (comp_const _ _) (comp_const _ _)) = x from SSet.yonedaEquiv_const x] at h

/-- In a quasicategory a colimit cocone in the sense of mapping spaces is a colimit cocone in the
sense of strongly initial vertices. -/
theorem isColimitCocone_of_sset {K : SSet.{u}} {p : K ⟶ X} {c : (coconeSpace p) _⦋0⦌}
    (hc : SSet.IsColimitCocone c) : IsColimitCocone (coconeCylinder c) (coconeApex c) := by
  have : Quasicategory (coconeSpace p) := by
    constructor
    intro n i σ h0 hn
    have := altSlice.quasicategory p
    obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling h0 hn (σ ≫ coconeSpaceToAltSlice p)
    exact ⟨τ ≫ inv (coconeSpaceToAltSlice p), by
      rw [← Category.assoc, ← hτ, Category.assoc, IsIso.hom_inv_id, Category.comp_id]⟩
  rw [InfinityCat.isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ (ι₀_coconeCylinder c)
    (ι₁_coconeCylinder c), ← coconeSpaceToAltSlice_app_zero, isStronglyInitial_app_iff_of_isIso]
  exact isStronglyInitial_of_isHomInitial hc

end InfinityCat
