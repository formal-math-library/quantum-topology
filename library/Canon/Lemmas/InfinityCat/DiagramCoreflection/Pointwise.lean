import Canon.Lemmas.InfinityCat.DiagramCoreflection.Extension
import Canon.Lemmas.InfinityCat.SectionsTStructure
import Canon.Lemmas.Quasicategory.CurryEvaluation

/-!
# Coreflections of diagrams are computed vertex by vertex

Let `P k` be sets of vertices of a quasicategory, one for each vertex `k` of a simplicial set `K`,
that grow along the edges of `K`.  An arrow of diagrams on `K` is a coreflection onto the diagrams
with values in the `P k` as soon as its value at each `k` is one onto `P k`, and if every object has
a coreflection onto each `P k`, so has every diagram.

## Main results

* `InfinityCat.isCoreflectionArrow_of_evalAt`: the criterion.
* `InfinityCat.exists_isCoreflectionArrow_diagram`: existence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {K C : SSet.{u}}

/-- The diagrams whose value at each vertex `k` lies in `P k`. -/
abbrev diagramMembers (P : K _⦋0⦌ → Set (C _⦋0⦌)) : Set (((ihom K).obj C) _⦋0⦌) :=
  {G | ∀ k, (SSet.evalAt C k).app _ G ∈ P k}

/-- A coreflection starts in `P`. -/
theorem IsCoreflectionArrow.start_mem {P : Set (C _⦋0⦌)} {η : (Δ[1] : SSet.{u}) ⟶ C}
    (hη : IsCoreflectionArrow P η) : η.app _ (stdSimplex.obj₀Equiv.symm 0) ∈ P := by
  obtain ⟨x, e, -, rfl⟩ := hη
  let g := SSet.yonedaEquiv.symm e ≫ overObjects.base _ _
  have hmem := (vertex_mem_fullSubcomplex_iff _).1
    (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).2
  refine (congrArg (· ∈ P) (Eq.trans ?_ (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ C =>
    φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
      (overObjects.ι₀_homotopy (SSet.yonedaEquiv.symm e))))).mpr hmem
  exact congrArg ((overObjects.homotopy (SSet.yonedaEquiv.symm e)).app (op ⦋0⦌))
    (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
      (SSet.stdSimplex.ext _ _ fun _ => rfl))

/-- A vertex of a simplex has an edge to its last vertex. -/
theorem nonempty_edge_last {m : ℕ} (b : K _⦋m⦌) (i : Fin (m + 1)) :
    Nonempty (Edge (K.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op b)
      (K.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op b)) := by
  refine ⟨Edge.mk (K.map (SimplexCategory.mkOfLe i (Fin.last m) (Fin.le_last i)).op b) ?_ ?_⟩
  all_goals
    refine (Functor.map_comp_apply K _ _ b).symm.trans (congrArg (fun f => K.map f b) ?_)
    exact Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => by
      fin_cases l; rfl)))

/-- The arrow of a value of a family of objects over `d` is the component of its homotopy. -/
theorem overObjects.arrow_app {A D Z : SSet.{u}} {F : A ⟶ D} {d : D _⦋0⦌}
    (f : Z ⟶ overObjects F d) (z : Z _⦋0⦌) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
        overObjects.homotopy (SSet.yonedaEquiv.symm (f.app _ z)) =
      lift (SSet.const z) (𝟙 Δ[1]) ≫ overObjects.homotopy f := by
  rw [← SSet.yonedaEquiv_symm_comp, overObjects.homotopy_comp, lift_whiskerRight_assoc,
    SSet.yonedaEquiv_symm_zero, comp_const]

variable {P : K _⦋0⦌ → Set (C _⦋0⦌)}

/-- **Coreflections of diagrams are computed vertex by vertex.** -/
theorem isCoreflectionArrow_of_evalAt [Quasicategory C]
    (hP : ∀ {k l : K _⦋0⦌}, Edge k l → P k ⊆ P l) {η : (Δ[1] : SSet.{u}) ⟶ (ihom K).obj C}
    (hη : ∀ k, IsCoreflectionArrow (P k) (η ≫ SSet.evalAt C k)) :
    IsCoreflectionArrow (diagramMembers P) η := by
  have hmem : η.app _ (stdSimplex.obj₀Equiv.symm 0) ∈ diagramMembers P := fun k => (hη k).start_mem
  refine ⟨_, edgeOverObject η hmem rfl, ?_, (homotopy_edgeOverObject _ _ _).symm⟩
  intro n σ hσ
  let Y : SSet.{u} := (∂Δ[n + 1] : SSet.{u})
  let A : (K ⊗ Δ[n + 1] : SSet.{u}).Subcomplex :=
    (∂Δ[n + 1] : Subcomplex.{u} _).preimage (snd K Δ[n + 1])
  let sh : (A : SSet.{u}) ⊗ Δ[1] ⟶ K ⊗ (Y ⊗ Δ[1]) :=
    lift (fst _ _ ≫ A.ι ≫ fst _ _) (lift (fst _ _ ≫ Subcomplex.lift (A.ι ≫ snd _ _) (by
      rintro d _ ⟨q, rfl⟩
      exact q.2)) (snd _ _))
  let R : Y ⊗ Δ[1] ⟶ (ihom K).obj C := overObjects.homotopy σ
  let G : K ⊗ (Y ⊗ Δ[1]) ⟶ C := MonoidalClosed.uncurry R
  let xB : (K ⊗ Δ[n + 1] : SSet.{u}) ⟶ C :=
    MonoidalClosed.uncurry (SSet.const (η.app _ (stdSimplex.obj₀Equiv.symm 1)))
  have hA : ∀ b : (K ⊗ Δ[n + 1] : SSet.{u}) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b => by
    change b.2 ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌)
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  have hG₁ : K ◁ ι₁ ≫ G = K ◁ ∂Δ[n + 1].ι ≫ xB := by
    rw [← MonoidalClosed.uncurry_natural_left, overObjects.ι₁_homotopy,
      ← MonoidalClosed.uncurry_natural_left, comp_const]
  have hG₀ : ∀ (k : K _⦋0⦌) (a : Y _⦋0⦌), G.app _ (k, (a, endSimplex (op ⦋0⦌) 0)) ∈ P k :=
    fun k a => by
      have h := (vertex_mem_fullSubcomplex_iff _).1 ((σ ≫ overObjects.base _ _).app _ a).2 k
      refine (congrArg (· ∈ P k) ?_).mpr h
      have e₀ : ((σ ≫ overObjects.base _ _).app _ a).1 = (ι₀ ≫ R).app _ a :=
        (congrArg (fun φ : Y ⟶ (ihom K).obj C => φ.app _ a) (overObjects.ι₀_homotopy σ)).symm
      rw [e₀]
      refine Eq.trans ?_ (congrArg (fun φ : Y ⟶ C => φ.app _ a) (comp_evalAt (ι₀ ≫ R) k)).symm
      rw [MonoidalClosed.uncurry_natural_left]
      exact congrArg (fun w => G.app (op ⦋0⦌) (w, (a, endSimplex (op ⦋0⦌) 0)))
        (SSet.const_app_vertex k a).symm
  obtain ⟨H, hHh, hH₁⟩ := exists_homotopy_of_coreflections A hA xB (sh ≫ G)
    (by
      ext d ⟨⟨k, z⟩, hz⟩
      exact congrArg (fun φ : K ⊗ Y ⟶ C => φ.app d (k, ⟨z, hz⟩)) hG₁) fun m b _ hb => by
    refine ⟨P (K.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b.1),
      fun i => ?_, ?_⟩
    · obtain ⟨e⟩ := nonempty_edge_last b.1 i
      exact hP e (hG₀ _ ⟨_, hA (((K ⊗ Δ[n + 1] : SSet.{u})).map
        (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ i).op b)⟩)
    · let k := K.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b.1
      let L := boundaryVertex.{u} n (Fin.last (n + 1))
      have hη' : lift (SSet.const L) (𝟙 Δ[1]) ≫ R = η := by
        rw [← overObjects.arrow_app, hσ, homotopy_edgeOverObject]
      refine (congrArg (IsCoreflectionArrow (P k)) ?_).mpr (hη k)
      rw [comp_evalAt, ← hη', MonoidalClosed.uncurry_natural_left]
      have h₀ : (Δ[n + 1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b.2 = L.1 := by
        have hs : Function.Surjective (stdSimplex.asOrderHom b.2) := by
          by_contra h
          exact hb h
        obtain ⟨l, hl⟩ := hs (Fin.last (n + 1))
        exact SSet.stdSimplex.ext _ _ fun i => le_antisymm (Fin.le_last _)
          (hl.ge.trans ((stdSimplex.asOrderHom b.2).monotone (Fin.le_last l)))
      ext d t
      exact congrArg (fun z => G.app d (K.map (SimplexCategory.const d.unop ⦋0⦌ 0).op k, (z, t)))
        (Subtype.ext (congrArg ((Δ[n + 1] : SSet.{u}).map
          (SimplexCategory.const d.unop ⦋0⦌ 0).op) h₀))
  let sh' : K ⊗ ((Δ[n + 1] : SSet.{u}) ⊗ Δ[1]) ⟶ (K ⊗ Δ[n + 1]) ⊗ Δ[1] :=
    lift (lift (fst _ _) (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _)
  let R' : (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom K).obj C := MonoidalClosed.curry (sh' ≫ H)
  have hA' : (∂Δ[n + 1].ι ▷ Δ[1]) ≫ R' = R := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    ext d ⟨k, ⟨z, t⟩⟩
    exact congrArg (fun φ : (A : SSet.{u}) ⊗ Δ[1] ⟶ C => φ.app d (⟨(k, z.1), z.2⟩, t)) hHh
  have hR₀ : ∂Δ[n + 1].ι ≫ ι₀ ≫ R' = (σ ≫ overObjects.base _ _) ≫ (fullSubcomplex _ _).ι := by
    rw [← ι₀_comp_assoc, hA', overObjects.ι₀_homotopy]
  have hmem' : ∀ y : (Δ[n + 1] : SSet.{u}) _⦋0⦌, (ι₀ ≫ R').app _ y ∈ diagramMembers P := fun y => by
    have hy : y ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌) := by simp [boundary_obj_eq_univ]
    exact (congrArg (· ∈ diagramMembers P) (congrArg (fun φ : Y ⟶ (ihom K).obj C =>
      φ.app (op ⦋0⦌) ⟨y, hy⟩) hR₀)).mpr
        ((vertex_mem_fullSubcomplex_iff _).1 ((σ ≫ overObjects.base _ _).app _ ⟨y, hy⟩).2)
  refine ⟨overObjects.mk (Subcomplex.lift (ι₀ ≫ R') (range_le_fullSubcomplex _ hmem')) R'
    (Subcomplex.lift_ι _ _).symm ?_, overObjects.hom_ext ?_ ?_⟩
  · refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    ext d ⟨k, y⟩
    exact congrArg (fun φ : (K ⊗ Δ[n + 1] : SSet.{u}) ⟶ C => φ.app d (k, y)) hH₁
  · rw [Category.assoc, overObjects.mk_base, ← cancel_mono (fullSubcomplex _ _).ι,
      Category.assoc, Subcomplex.lift_ι, hR₀]
  · rw [overObjects.homotopy_comp, overObjects.homotopy_mk, hA']

/-- **Coreflections of the values of a diagram come from one of the diagram.** -/
theorem exists_isCoreflectionArrow_diagram [Quasicategory C]
    (hP : ∀ {k l : K _⦋0⦌}, Edge k l → P k ⊆ P l) (X : ((ihom K).obj C) _⦋0⦌)
    (η : K _⦋0⦌ → ((Δ[1] : SSet.{u}) ⟶ C)) (hη : ∀ k, IsCoreflectionArrow (P k) (η k))
    (hη₁ : ∀ k, (η k).app _ (stdSimplex.obj₀Equiv.symm 1) = (SSet.evalAt C k).app _ X) :
    ∃ θ : (Δ[1] : SSet.{u}) ⟶ (ihom K).obj C, θ.app _ (stdSimplex.obj₀Equiv.symm 1) = X ∧
      (∀ k, θ ≫ SSet.evalAt C k = η k) ∧ IsCoreflectionArrow (diagramMembers P) θ := by
  obtain ⟨x, rfl⟩ := (homVertexEquiv K C).surjective X
  obtain ⟨h, hk⟩ := exists_homotopy_vertexSubcomplex η
  have hx : ∀ k, (SSet.evalAt C k).app _ (homVertexEquiv K C x) = x.app _ k := fun k =>
    (evalAt_app_eq_homOfVertex_app _ k).trans
      (congrArg (fun φ : K ⟶ C => φ.app _ k) ((homVertexEquiv K C).symm_apply_apply x))
  have hend : ∀ (i : Fin 2) (v : K _⦋0⦌), h.app (op ⦋0⦌) ((⟨v, mem_vertexSubcomplex v⟩ :
      (vertexSubcomplex K : SSet.{u}) _⦋0⦌), endSimplex (op ⦋0⦌) i) =
        (η v).app _ (stdSimplex.obj₀Equiv.symm i) := fun i v =>
    (app_endSimplex_of_component _ h i).symm.trans ((congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ C =>
      φ.app (op ⦋0⦌) (endSimplex _ i)) (hk v)).trans
        (congrArg ((η v).app _) (SSet.stdSimplex.ext _ _ fun _ => rfl)))
  obtain ⟨H, hHh, hH₁⟩ := exists_homotopy_of_coreflections (vertexSubcomplex K)
    mem_vertexSubcomplex x h (by
      ext d a
      obtain ⟨v, rfl⟩ := exists_eq_map_const a
      refine (NatTrans.naturality_apply (ι₁ ≫ h) _ _).trans
        ((congrArg _ ?_).trans (NatTrans.naturality_apply ((vertexSubcomplex K).ι ≫ x) _ _).symm)
      exact (hend 1 v).trans ((hη₁ v).trans (hx v))) fun n b _ _ =>
    ⟨P _, fun i => by
      obtain ⟨e⟩ := nonempty_edge_last b i
      exact hP e ((congrArg (· ∈ P _) (hend 0 _)).mpr (hη _).start_mem),
      (congrArg (IsCoreflectionArrow (P _)) (hk _)).mpr (hη _)⟩
  have hθ : ∀ k, MonoidalClosed.curry H ≫ SSet.evalAt C k = η k := fun k => by
    rw [SSet.curry_comp_evalAt, ← hk k, ← hHh]
    ext d t
    rfl
  refine ⟨MonoidalClosed.curry H, ?_, hθ, isCoreflectionArrow_of_evalAt hP fun k => ?_⟩
  · refine (homVertexEquiv K C).symm.injective ?_
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry,
      Equiv.symm_apply_apply, ← hH₁]
    rfl
  · rw [hθ]
    exact hη k

end InfinityCat
