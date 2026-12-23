import Canon.Lemmas.InfinityCat.LocalObjects.LocalEquivalence
import Canon.Lemmas.InfinityCat.SmallModelHomotopy

/-!
# Solving one extension problem by a local equivalence

An extension problem for an edge `s` at an object `y` is a cocone with vertex `y` on the rim of a
prism over `s`.  An edge out of `y` solves it if for all `z` its restriction along every lift of
the edge to the fat slice over `z` extends to the prism.  The colimit of the problem glued with
the prism gives such an edge, a local equivalence when `s` is one (Lurie, *Higher topos theory*,
proof of Proposition 5.5.4.15), and solving depends only on the homotopy class of the problem
relative to its ends.

## Main definitions and results

* `InfinityCat.SolvesProblem`: the property.
* `InfinityCat.exists_localEquiv_solvesProblem`: the solution.
* `InfinityCat.SolvesProblem.of_extension`: a problem that extends is solved by every edge.
* `InfinityCat.SolvesProblem.of_relHomotopic`: homotopic problems.
* `InfinityCat.exists_edge_altSliceUnder`: local equivalences compose.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C : SSet.{u}}

/-- The edge `e` solves the problem `c`, a cocone with vertex `y` on the simplicial subset `Q` of
the diagram `p`: for every `z`, a lift of the cone of `c` to the fat slice over `z` whose value at
the cone point is the beginning of a lift of `e` has a base that extends to a lift of `p`. -/
def SolvesProblem {W : SSet.{u}} (Q : W.Subcomplex) (p : W ⟶ C) {y : C _⦋0⦌}
    (c : (Q : SSet.{u}) ⊗ Δ[1] ⟶ C) (hc : ι₁ ≫ c = SSet.const y) (e : Δ[1] ⟶ C) : Prop :=
  ∀ (z : C _⦋0⦌) (l : Δ[1] ⟶ altSliceOver (SSet.yonedaEquiv.symm z))
    (G : cone (Q : SSet.{u}) ⟶ altSliceOver (SSet.yonedaEquiv.symm z)),
    l ≫ altSliceOver.forget _ = e → G ≫ altSliceOver.forget _ = coneDesc c y hc →
    conePoint _ ≫ G = (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ l →
      ∃ g : W ⟶ altSliceOver (SSet.yonedaEquiv.symm z),
        Q.ι ≫ g = coneBase _ ≫ G ∧ g ≫ altSliceOver.forget _ = p

/-- A map out of the point is constant. -/
theorem eq_const_app {X : SSet.{u}} (f : Δ[0] ⟶ X) :
    f = SSet.const (f.app _ (stdSimplex.obj₀Equiv.symm 0)) :=
  (SSet.yonedaEquiv.symm_apply_apply f).symm.trans ((congrArg SSet.yonedaEquiv.symm
    (congrArg (f.app _) (stdSimplex.obj₀Equiv.injective
      (Subsingleton.elim (α := Fin 1) _ _)))).trans (yonedaEquiv_symm_zero _))

variable {R : SSet.{u}} {π : R ⟶ C}

/-- A lift of a cone on `Q` extends on its base to `W` if, up to a homotopy at the cone point, the
cone and `W` are part of one lifted diagram. -/
theorem LiftsHomotopiesFromOne.exists_extension_of_coneLift (hπ : LiftsHomotopiesFromOne π)
    {W K : SSet.{u}} (Q : W.Subcomplex) (P : K ⟶ C) (iW : W ⟶ K)
    (iC : cone (Q : SSet.{u}) ⟶ K) (hw : coneBase _ ≫ iC = Q.ι ≫ iW) (L : K ⟶ R)
    (hL : L ≫ π = P) (G : cone (Q : SSet.{u}) ⟶ R) (hG : G ≫ π = iC ≫ P)
    (H₀ : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ R) (hH₀ : H₀ ≫ π = fst _ _ ≫ conePoint _ ≫ iC ≫ P)
    (h₀ : ι₀ ≫ H₀ = conePoint _ ≫ G) (h₁ : ι₁ ≫ H₀ = conePoint _ ≫ iC ≫ L) :
    ∃ g : W ⟶ R, Q.ι ≫ g = coneBase _ ≫ G ∧ g ≫ π = iW ≫ P := by
  obtain ⟨K₁, hK₀, hK₁, -, hKπ⟩ := (hπ.isOrth_conePoint (iC ≫ P)).exists_homotopy G (iC ≫ L) hG
    (by rw [Category.assoc, hL]) H₀ hH₀ h₀ h₁
  obtain ⟨e₀⟩ := exists_hom_bot_tensor (Δ[0] : SSet.{u}) W R
  let toB : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] := snd _ _
  let H : ((Δ[0] : SSet.{u}) ⊗ Δ[1]) ⊗ (Q : SSet.{u}) ⟶ R :=
    lift (snd _ _) (fst _ _ ≫ toB) ≫ coneBase _ ▷ Δ[1] ≫ K₁
  obtain ⟨g, hg, -, hgπ⟩ := hπ.exists_replace (⊥ : (Δ[0] : SSet.{u}).Subcomplex) Q
    (p := iW ≫ P) e₀ (snd _ _ ≫ iW ≫ L) H (bot_tensor_hom_ext _ _)
    (by rw [Category.assoc, Category.assoc, hL])
    (bot_tensor_hom_ext _ _)
    (by
      simp only [H]
      rw [Category.assoc, Category.assoc, hKπ, whiskerRight_fst_assoc, lift_fst_assoc,
        reassoc_of% hw])
    (by
      simp only [H]
      rw [whiskerLeft_snd_assoc, ← reassoc_of% hw]
      have : (ι₁ : Δ[0] ⟶ Δ[0] ⊗ Δ[1]) ▷ (Q : SSet.{u}) ≫ lift (snd _ _) (fst _ _ ≫ toB) =
          snd _ _ ≫ ι₁ := rfl
      rw [← Category.assoc, this, Category.assoc, ι₁_comp_assoc, hK₁])
    (by ext d ⟨⟨⟨x, hx⟩, -⟩, -⟩; exact hx.elim)
  let sW : W ⟶ Δ[0] ⊗ W := lift (stdSimplex.isTerminalObj₀.from W) (𝟙 W)
  refine ⟨sW ≫ g, ?_, by rw [Category.assoc, hgπ, lift_snd_assoc, Category.id_comp]⟩
  have e₁ : Q.ι ≫ sW = lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ Δ[0] ◁ Q.ι :=
    CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) rfl
  rw [reassoc_of% e₁, hg]
  simp only [H]
  have e₂ : lift (stdSimplex.isTerminalObj₀.from (Q : SSet.{u})) (𝟙 _) ≫
      (ι₀ : Δ[0] ⟶ Δ[0] ⊗ Δ[1]) ▷ (Q : SSet.{u}) ≫ lift (snd _ _) (fst _ _ ≫ toB) = ι₀ := rfl
  rw [reassoc_of% e₂, ι₀_comp_assoc, hK₀]

/-- A problem that extends to the whole diagram is solved by every edge out of its vertex. -/
theorem SolvesProblem.of_extension [Quasicategory C] {W : SSet.{u}} {Q : W.Subcomplex}
    {p : W ⟶ C} {y : C _⦋0⦌} {c : (Q : SSet.{u}) ⊗ Δ[1] ⟶ C} {hc : ι₁ ≫ c = SSet.const y}
    (c' : W ⊗ Δ[1] ⟶ C) (h₀ : ι₀ ≫ c' = p) (h₁ : ι₁ ≫ c' = SSet.const y)
    (hcc' : Q.ι ▷ Δ[1] ≫ c' = c) (e : Δ[1] ⟶ C) : SolvesProblem Q p c hc e := by
  intro z l G _ hG _
  have hπ : LiftsHomotopiesFromOne (altSliceOver.forget
      (SSet.yonedaEquiv.symm z) : altSliceOver (SSet.yonedaEquiv.symm z) ⟶ C) :=
    .altSliceOver_forget z
  let iC : cone (Q : SSet.{u}) ⟶ cone W := pushout.desc (Q.ι ▷ Δ[1] ≫ pushout.inl _ _)
    (conePoint W) (by
      rw [ι₁_comp_assoc, pushout.condition, ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
        (Q.ι ≫ stdSimplex.isTerminalObj₀.from W) (stdSimplex.isTerminalObj₀.from _)]
      rfl)
  have hpt : conePoint _ ≫ iC = conePoint W := pushout.inr_desc _ _ _
  have hiC : iC ≫ coneDesc c' y h₁ = coneDesc c y hc := by
    refine pushout.hom_ext ?_ ?_
    · rw [pushout.inl_desc_assoc, Category.assoc, coneDesc, pushout.inl_desc, hcc', coneDesc,
        pushout.inl_desc]
    · rw [pushout.inr_desc_assoc, conePoint, coneDesc, pushout.inr_desc, coneDesc, pushout.inr_desc]
  obtain ⟨L, hLpt, hL⟩ := (hπ.isOrth_conePoint (coneDesc c' y h₁)).exists_lift
    (conePoint _ ≫ G) (by rw [Category.assoc, hG, ← hiC, reassoc_of% hpt])
  obtain ⟨g, hg, hgπ⟩ := hπ.exists_extension_of_coneLift Q (coneDesc c' y h₁) (coneBase W) iC
    (by rw [coneBase, coneBase, Category.assoc, pushout.inl_desc, ι₀_comp_assoc]) L hL G
    (hiC.symm ▸ hG) (fst _ _ ≫ conePoint _ ≫ G)
    (by rw [Category.assoc, Category.assoc, hG, ← hiC])
    (ι₀_fst_assoc _ _) (by rw [ι₁_fst_assoc, reassoc_of% hpt, hLpt])
  exact ⟨g, hg, hgπ.trans ((coneBase_coneDesc c' y h₁).trans h₀)⟩

/-- The colimit of a problem over an edge `s` glued with its prism gives a local equivalence that
solves the problem. -/
theorem exists_localEquiv_solvesProblem [Quasicategory C] {S : Set (C _⦋1⦌)}
    (hC : ∀ U : SSet.{u}, (∀ d, Small.{w} (U.obj d)) → HasColimitsOfShape U C)
    {s : C _⦋1⦌} (hs : s ∈ S) (n : ℕ) {y : C _⦋0⦌}
    (c : (prismRim n : SSet.{u}) ⊗ Δ[1] ⟶ C) (hc₁ : ι₁ ≫ c = SSet.const y)
    (hc₀ : ι₀ ≫ c = (prismRim n).ι ≫ snd _ _ ≫ SSet.yonedaEquiv.symm s) :
    ∃ e : Δ[1] ⟶ C, e.app _ (stdSimplex.obj₀Equiv.symm 0) = y ∧ IsLocalEquiv.{w} S e ∧
      SolvesProblem (prismRim n) (snd _ _ ≫ SSet.yonedaEquiv.symm s) c hc₁ e := by
  let Q : SSet.{u} := (prismRim n : SSet.{u})
  let W : SSet.{u} := Δ[n] ⊗ Δ[1]
  let p : W ⟶ C := snd _ _ ≫ SSet.yonedaEquiv.symm s
  let U : SSet.{u} := pushout (coneBase Q) (prismRim n).ι
  let q : U ⟶ C := pushout.desc (coneDesc c y hc₁) p (by rw [coneBase_coneDesc, hc₀])
  let inC : cone Q ⟶ U := pushout.inl _ _
  let inW : W ⟶ U := pushout.inr _ _
  let k : U _⦋0⦌ := (conePoint Q ≫ inC).app _ (stdSimplex.obj₀Equiv.symm 0)
  have hk : conePoint Q ≫ inC = SSet.const k := eq_const_app _
  have hW : ∀ d, Small.{w} (W.obj d) :=
    small_obj_tensor (small_obj_stdSimplex n) (small_obj_stdSimplex 1)
  have hQ : ∀ d, Small.{w} (Q.obj d) := fun d =>
    have := hW d
    small_subset (Set.subset_univ _)
  have hU : ∀ d, Small.{w} (U.obj d) := fun d => small_obj_pushout _ _
    (small_obj_pushout _ _ (small_obj_tensor hQ (small_obj_stdSimplex 1)) (small_obj_stdSimplex 0))
    hW d
  obtain ⟨h, y', hh₀, hh⟩ := hC U hU q
  refine ⟨coneEdge k ≫ coneDesc h y' hh.1, ?_, fun R π hπ => ?_, ?_⟩
  · have h₀ : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ coneEdge k ≫
        coneDesc h y' hh.1 = SSet.const y := by
      rw [reassoc_of% (const_zero_coneEdge k), coneBase_coneDesc, hh₀, ← hk, Category.assoc,
        pushout.inl_desc]
      exact pushout.inr_desc _ _ _
    exact (congrArg (fun φ : Δ[0] ⟶ C => φ.app _ (stdSimplex.obj₀Equiv.symm 0)) h₀).trans
      (const_app_vertex y _)
  · refine IsOrth.leg hπ.lifts k _ ?_ (hπ.base U hU h y' hh)
    rw [coneBase_coneDesc, hh₀, ← hk]
    refine IsOrth.comp (hπ.lifts.isOrth_conePoint _) ?_
    refine IsOrth.of_isPushout (IsPushout.of_hasPushout (coneBase Q) (prismRim n).ι) ?_
    rw [pushout.inr_desc]
    refine hπ.lifts.isOrth_prismRim n p fun j => ?_
    rw [lift_snd_assoc, Category.id_comp]
    exact hπ.edge s hs
  intro z l G hl hG hpt
  let R := altSliceOver (SSet.yonedaEquiv.symm z)
  let π : R ⟶ C := altSliceOver.forget _
  have hπ : LiftsHomotopiesFromOne π := .altSliceOver_forget z
  let P := coneDesc h y' hh.1
  have hend : ((SSet.const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫ l) ≫ π =
      conePoint U ≫ P := by
    rw [Category.assoc, hl, reassoc_of% (const_one_coneEdge k)]
  obtain ⟨L, hLpt, hLπ⟩ := (hπ.isOrth_conePoint P).exists_lift _ hend
  -- the beginnings of the two lifts of the edge
  obtain ⟨K₀, hK₀₀, hK₀₁, -, hK₀π⟩ := (hπ.isOrth_const_one (coneEdge k ≫ P)).exists_homotopy
    l (coneEdge k ≫ L) hl (by rw [Category.assoc, hLπ])
    (fst _ _ ≫ (SSet.const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≫ l)
    (by rw [Category.assoc, Category.assoc]; exact congrArg (fun φ => fst _ _ ≫ _ ≫ φ) hl)
    (ι₀_fst_assoc _ _)
    (by rw [ι₁_fst_assoc, reassoc_of% (const_one_coneEdge k), hLpt])
  let incl : cone Q ⟶ cone U := inC ≫ coneBase U
  have hincl : incl ≫ P = coneDesc c y hc₁ := by
    rw [Category.assoc, coneBase_coneDesc, hh₀, pushout.inl_desc]
  have hk₀ : conePoint Q ≫ incl =
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≫ coneEdge k := by
    rw [const_zero_coneEdge, ← hk, Category.assoc]
  obtain ⟨g, hg, hgπ⟩ := hπ.exists_extension_of_coneLift (prismRim n) P (inW ≫ coneBase U) incl
    (by simp only [incl, inC, inW]; rw [pushout.condition_assoc]) L hLπ G (hincl.symm ▸ hG)
    ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ▷ Δ[1] ≫ K₀)
    (by rw [Category.assoc, hK₀π, whiskerRight_fst_assoc, reassoc_of% hk₀])
    (by rw [ι₀_comp_assoc, hK₀₀, hpt])
    (by rw [ι₁_comp_assoc, hK₀₁, reassoc_of% hk₀])
  exact ⟨g, hg, hgπ.trans (by
    rw [Category.assoc, coneBase_coneDesc, hh₀, pushout.inr_desc])⟩

/-- A problem homotopic to a solved one relative to its ends is solved. -/
theorem SolvesProblem.of_relHomotopic [Quasicategory C] {W : SSet.{u}} {Q : W.Subcomplex}
    {p : W ⟶ C} {y : C _⦋0⦌}
    {c c' : (Q : SSet.{u}) ⊗ Δ[1] ⟶ C} {hc : ι₁ ≫ c = SSet.const y} {hc' : ι₁ ≫ c' = SSet.const y}
    {e : Δ[1] ⟶ C} (h : SolvesProblem Q p c' hc' e)
    (hcc' : RelHomotopic ((⊥ : (Q : SSet.{u}).Subcomplex).unionProd
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)) c c') : SolvesProblem Q p c hc e := by
  obtain ⟨H, hH₀, hH₁, hHA⟩ := hcc'
  intro z l G hl hG hpt
  let R := altSliceOver (SSet.yonedaEquiv.symm z)
  have hπ : LiftsHomotopiesFromOne (altSliceOver.forget (SSet.yonedaEquiv.symm z) : R ⟶ C) :=
    .altSliceOver_forget z
  have hHend : ∀ d (q : (Q : SSet.{u}).obj d) (i : Fin 2) (t : (Δ[1] : SSet.{u}).obj d),
      H.app d ((q, endSimplex d i), t) = c.app d (q, endSimplex d i) := fun d q i t =>
    congrArg (fun φ : (((⊥ : (Q : SSet.{u}).Subcomplex).unionProd
        (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)) : SSet.{u}) ⊗ Δ[1] ⟶ C =>
      φ.app d (⟨(q, endSimplex d i), (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
        ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))⟩, t)) hHA
  have sq := (IsPushout.of_hasPushout (ι₁ : (Q : SSet.{u}) ⟶ Q ⊗ Δ[1])
    (stdSimplex.isTerminalObj₀.from _)).map (tensorRight (Δ[1] : SSet.{u}))
  obtain ⟨H', hH'c, hH'p⟩ : ∃ H' : cone (Q : SSet.{u}) ⊗ Δ[1] ⟶ C,
      pushout.inl _ _ ▷ Δ[1] ≫ H' = H ∧ conePoint _ ▷ Δ[1] ≫ H' = SSet.const y := by
    refine ⟨sq.desc H (SSet.const y) ?_, sq.inl_desc _ _ _, sq.inr_desc _ _ _⟩
    ext d ⟨q, t⟩
    exact (hHend d q 1 t).trans (congrArg (fun φ : (Q : SSet.{u}) ⟶ C => φ.app d q) hc)
  let S₀ : (cone (Q : SSet.{u})).Subcomplex :=
    Subcomplex.range (coneBase _) ⊔ Subcomplex.range (conePoint _)
  have hS₀ : ∀ d (w : (cone (Q : SSet.{u})).obj d) (t : (Δ[1] : SSet.{u}).obj d),
      w ∈ S₀.obj d → H'.app d (w, t) = (coneDesc c y hc).app d w := fun d w t hw => by
    obtain ⟨q, rfl⟩ | ⟨q, rfl⟩ := hw
    · refine (congrArg (fun φ : ((Q : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C =>
        φ.app d ((q, endSimplex d 0), t)) hH'c).trans ((hHend d q 0 t).trans ?_)
      exact (congrArg (fun φ : (Q : SSet.{u}) ⟶ C => φ.app d q) (coneBase_coneDesc c y hc)).symm
    · refine (congrArg (fun φ : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app d (q, t)) hH'p).trans ?_
      exact (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ C => φ.app d q)
        (pushout.inr_desc c (SSet.const y) _)).symm
  have hvert : ∀ b : (cone (Q : SSet.{u})) _⦋0⦌, b ∈ S₀.obj (op ⦋0⦌) := fun b => by
    obtain ⟨⟨q, t⟩, rfl⟩ | ⟨q, rfl⟩ := Types.eq_or_eq_of_isPushout
      ((IsPushout.of_hasPushout (ι₁ : (Q : SSet.{u}) ⟶ Q ⊗ Δ[1])
        (stdSimplex.isTerminalObj₀.from _)).map ((CategoryTheory.evaluation _ _).obj (op ⦋0⦌))) b
    · obtain ⟨i, rfl⟩ : ∃ i, t = endSimplex (op ⦋0⦌) i :=
        ⟨stdSimplex.obj₀Equiv t, stdSimplex.ext _ _ fun l =>
          congrArg (stdSimplex.asOrderHom t) (Subsingleton.elim (α := Fin 1) l 0)⟩
      fin_cases i
      · exact Or.inl ⟨q, rfl⟩
      · exact Or.inr ⟨_, (congrArg (fun φ : (Q : SSet.{u}) ⟶ cone (Q : SSet.{u}) =>
          φ.app (op ⦋0⦌) q) pushout.condition).symm⟩
    · exact Or.inr ⟨q, rfl⟩
  have horth := hπ.isOrth_unionProd_zero S₀ H' fun b => by
    have hb : lift (SSet.const b) (𝟙 Δ[1]) ≫ H' = SSet.const ((coneDesc c y hc).app _ b) := by
      ext d t
      refine (hS₀ d _ t (S₀.map _ (hvert b))).trans ?_
      exact NatTrans.naturality_apply (coneDesc c y hc) _ b
    rw [hb]
    exact hπ.isOrth_const_zero_const _
  let A₀ := S₀.unionProd (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex)
  have hH'₀ : ∀ d (w : (cone (Q : SSet.{u})).obj d),
      H'.app d (w, endSimplex d 0) = (coneDesc c y hc).app d w := fun d w => by
    have : ι₀ ≫ H' = coneDesc c y hc := by
      refine pushout.hom_ext ?_ ?_
      · rw [← ι₀_comp_assoc, hH'c, hH₀, coneDesc, pushout.inl_desc]
      · change conePoint _ ≫ _ = _
        rw [← ι₀_comp_assoc, hH'p, comp_const, coneDesc, pushout.inr_desc]
    exact congrArg (fun φ : cone (Q : SSet.{u}) ⟶ C => φ.app d w) this
  obtain ⟨L, hLA, hLπ⟩ := horth.exists_lift (A₀.ι ≫ fst _ _ ≫ G) (by
    rw [Category.assoc, Category.assoc, hG]
    ext d ⟨⟨w, t⟩, hy⟩
    change (coneDesc c y hc).app d w = H'.app d (w, t)
    obtain h' | h' := (Subcomplex.mem_unionProd_iff _ _ _).1 hy
    · rw [show t = endSimplex d 0 from congrArg
        (fun φ : (Λ[1, 0] : SSet.{u}) ⟶ Δ[1] => φ.app d ⟨t, h'⟩) horn_one_zero_ι, hH'₀]
    · exact (hS₀ d w t h').symm)
  have hLS : ∀ d (w : (cone (Q : SSet.{u})).obj d), w ∈ S₀.obj d →
      L.app d (w, endSimplex d 1) = G.app d w := fun d w hw =>
    congrArg (fun φ : (A₀ : SSet.{u}) ⟶ R => φ.app d ⟨(w, endSimplex d 1),
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hw)⟩) hLA
  obtain ⟨g, hg, hgπ⟩ := h z l (ι₁ ≫ L) hl
    (by
      rw [Category.assoc, hLπ]
      refine pushout.hom_ext ?_ ?_
      · rw [← ι₁_comp_assoc, hH'c, hH₁, coneDesc, pushout.inl_desc]
      · change conePoint _ ≫ _ = _
        rw [← ι₁_comp_assoc, hH'p, comp_const, coneDesc, pushout.inr_desc])
    (by
      rw [← hpt]
      ext d q
      exact hLS d _ (Or.inr ⟨q, rfl⟩))
  refine ⟨g, hg.trans ?_, hgπ⟩
  ext d q
  exact hLS d _ (Or.inl ⟨q, rfl⟩)

/-- A local equivalence out of the object of a local equivalence out of `x` extends it. -/
theorem exists_edge_altSliceUnder [Quasicategory C] {S : Set (C _⦋1⦌)} {x : C _⦋0⦌}
    (v : (altSliceUnder x) _⦋0⦌) (hv : IsLocalEquiv.{w} S (altSliceUnder.edge v)) (e : Δ[1] ⟶ C)
    (he : IsLocalEquiv.{w} S e)
    (he₀ : e.app _ (stdSimplex.obj₀Equiv.symm 0) = (altSlice.forget _).app _ v) :
    ∃ ε : Δ[1] ⟶ altSliceUnder x, ε.app _ (stdSimplex.obj₀Equiv.symm 0) = v ∧
      ε ≫ altSlice.forget _ = e ∧
        IsLocalEquiv.{w} S (altSliceUnder.edge (ε.app _ (stdSimplex.obj₀Equiv.symm 1))) := by
  have hlf := altSlice.leftFibrations_forget (SSet.const x : Δ[0] ⟶ C)
  let F : altSliceUnder x ⟶ C := altSlice.forget _
  have : HasLiftingProperty (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι F :=
    hlf _ ⟨0, by decide⟩
  have sq : CommSq ((Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι ≫
      (SSet.const v : Δ[1] ⟶ altSliceUnder x))
      (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι F e := ⟨by
    rw [comp_const, const_comp, horn_one_zero_ι, const_comp]
    exact congrArg SSet.const he₀.symm⟩
  have hε₀ : sq.lift.app _ (stdSimplex.obj₀Equiv.symm 0) = v := by
    have h := congrArg (fun φ : (Λ[1, 0] : SSet.{u}) ⟶ altSliceUnder x =>
      φ.app _ hornZeroVertex) sq.fac_left
    refine Eq.trans ?_ (h.trans (const_app_vertex v _))
    rfl
  refine ⟨sq.lift, hε₀, sq.fac_right, fun R π hπ => ?_⟩
  obtain ⟨G, hG₀, hG⟩ := altSliceUnder.exists_mk_eq sq.lift
  have hedge : ∀ j, altSliceUnder.edge (sq.lift.app _ j) = lift (SSet.const j) (𝟙 Δ[1]) ≫ G :=
    fun j => by rw [← hG, altSliceUnder.edge_mk]
  rw [hedge]
  have hswap : ∀ i : Fin 2, lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
      (β_ _ _).hom ≫ G = lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫ G :=
    fun i => by rw [lift_braiding_hom_assoc]
  have h₁ := hπ.lifts.isOrth_of_square ((β_ _ _).hom ≫ G) (fun i => by
    rw [lift_braiding_hom_assoc]
    fin_cases i
    · refine (congrArg (fun φ => IsOrth π φ _) ?_).mpr (hπ.lifts.isOrth_const_zero_const x)
      exact hG₀
    · refine (congrArg (fun φ => IsOrth π φ _) ?_).mpr (he π hπ)
      rw [← sq.fac_right, ← hG, altSliceUnder.mk_forget]
      rfl) (by
    refine (congrArg (fun φ => IsOrth π φ _) ?_).mpr (hv π hπ)
    rw [← hε₀, hedge]
    exact hswap 0)
  refine (congrArg (fun φ => IsOrth π φ _) ?_).mp h₁
  exact hswap 1

end InfinityCat
