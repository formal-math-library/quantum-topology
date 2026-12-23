import Canon.HigherCat.SegalSpace
import Canon.Lemmas.HigherCat.DiscreteSegal
import Canon.Lemmas.HigherCat.VertexPower

/-!
# Powers by the vertices of a simplex and the Segal condition

Two facts on the power `(vertexPower.obj a).obj B` of a simplicial set `B` by the set of
vertices of a simplex.

For a Kan complex `B` the simplicial space of all powers of `B` is a Segal space: the power by
the vertices of an `(m + n)`-simplex is the strict fibre product of the powers by the vertices
of its front and back faces over the factor of their common vertex, the projection to that
factor is a Kan fibration, and strict pullbacks along Kan fibrations are homotopy pullbacks.

For a Segal space `S` and a fixed simplex, the simplicial space of the powers of the levels of
`S` is a Segal space: powers commute with path spaces and with homotopy fibre products up to
isomorphism, and powers of weak homotopy equivalences between Kan complexes are weak homotopy
equivalences.

## Main statements

* `HigherCat.isSegalSpace_vertexPower_flip_obj`: the simplicial space of powers of a Kan
  complex is a Segal space.
* `HigherCat.vertexPower.isIso_ofHoPullback`: powers commute with homotopy fibre products.
* `HigherCat.isSegalSpace_comp_vertexPower_obj`: levelwise powers of a Segal space form a
  Segal space.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat

variable {K A B : SSet.{u}}

/-! ### The simplicial space of powers of a Kan complex -/

/-- The structure maps of the simplicial space of powers of `B` reindex the projections. -/
theorem vertexPower.flip_obj_map_π (B : SSet.{u}) {a a' : SimplexCategoryᵒᵖ} (φ : a ⟶ a')
    (v : Fin (a'.unop.len + 1)) :
    (vertexPower.flip.obj B).map φ ≫ vertexPower.π a' B v =
      vertexPower.π a B (φ.unop.toOrderHom v) :=
  rfl

/-- For a Kan complex `B`, the projection of a power of `B` by the vertices of a simplex to the
factor of a vertex is a Kan fibration. -/
theorem fibration_vertexPower_flip_obj_map (B : SSet.{u}) [SSet.KanComplex B] {n : ℕ}
    (c : ⦋0⦌ ⟶ ⦋n⦌) : Fibration ((vertexPower.flip.obj B).map c.op) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨k, ⟨i⟩⟩ := hj
  constructor
  intro t b sq
  choose φ hφ using fun w : Fin (n + 1) =>
    SSet.KanComplex.hornFilling (t ≫ vertexPower.π (op ⦋n⦌) B w)
  refine ⟨⟨{ l := vertexPower.lift (op ⦋n⦌) (fun w => if w = c.toOrderHom 0 then
      b ≫ vertexPower.π (op ⦋0⦌) B 0 else φ w), fac_left := ?_, fac_right := ?_ }⟩⟩
  · refine vertexPower.hom_ext fun w => ?_
    rw [Category.assoc, vertexPower.lift_π]
    split_ifs with h
    · subst h
      have := congrArg (· ≫ vertexPower.π (op ⦋0⦌) B 0) sq.w
      simp only [Category.assoc] at this
      rw [← this]
      rfl
    · exact (hφ w).symm
  · refine vertexPower.hom_ext fun v => ?_
    obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [Category.assoc, vertexPower.flip_obj_map_π, vertexPower.lift_π]
    exact if_pos rfl

/-- The power of `B` by the vertices of an `(m + n)`-simplex is the fibre product of the powers
by the vertices of its front `m`-face and of its back `n`-face over the factor of their common
vertex. -/
theorem isPullback_vertexPower_flip_obj_map (B : SSet.{u}) (m n : ℕ) :
    IsPullback
      ((vertexPower.flip.obj B).map (SimplexCategory.subinterval (n := m + n) m n le_rfl).op)
      ((vertexPower.flip.obj B).map (SimplexCategory.subinterval (n := m + n) 0 m (by omega)).op)
      ((vertexPower.flip.obj B).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op)
      ((vertexPower.flip.obj B).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op) := by
  have w := (map_subinterval_comp_map_const (vertexPower.flip.obj B) m n).symm
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w
    (fun s => vertexPower.lift (op ⦋m + n⦌) fun x : Fin (m + n + 1) =>
      if x.val ≤ m then s.snd ≫ vertexPower.π (op ⦋m⦌) B (⟨min x.val m, by omega⟩ : Fin (m + 1))
      else s.fst ≫ vertexPower.π (op ⦋n⦌) B (⟨x.val - m, by omega⟩ : Fin (n + 1))) ?_ ?_ ?_⟩⟩
  · intro s
    refine vertexPower.hom_ext fun v => ?_
    rw [Category.assoc, vertexPower.flip_obj_map_π, vertexPower.lift_π]
    split_ifs with h
    · have h' : (v : ℕ) + m ≤ m := h
      have hc := congrArg (· ≫ vertexPower.π (op ⦋0⦌) B (0 : Fin 1)) s.condition
      have e₁ : (⟨min (v.val + m) m, by omega⟩ : Fin (m + 1)) = Fin.last m :=
        Fin.ext (by simp)
      obtain rfl : v = (0 : Fin (n + 1)) := Fin.ext (by show (v : ℕ) = 0; omega)
      exact (congrArg (fun y => s.snd ≫ vertexPower.π (op ⦋m⦌) B y) e₁).trans hc.symm
    · exact congrArg (fun y => s.fst ≫ vertexPower.π (op ⦋n⦌) B y)
        (Fin.ext (Nat.add_sub_cancel (v : ℕ) m))
  · intro s
    refine vertexPower.hom_ext fun v => ?_
    rw [Category.assoc, vertexPower.flip_obj_map_π, vertexPower.lift_π]
    have hv : (v : ℕ) ≤ m := Nat.lt_succ_iff.1 v.isLt
    split_ifs with h
    · exact congrArg (fun y => s.snd ≫ vertexPower.π (op ⦋m⦌) B y)
        (Fin.ext (Nat.min_eq_left hv : min ((v : ℕ) + 0) m = v))
    · exact absurd (show (v : ℕ) + 0 ≤ m from hv) h
  · intro s l h₁ h₂
    refine vertexPower.hom_ext fun x => ?_
    rw [vertexPower.lift_π]
    split_ifs with h
    · rw [← h₂, Category.assoc, vertexPower.flip_obj_map_π]
      exact congrArg (fun y => l ≫ vertexPower.π (op ⦋m + n⦌) B y)
        (Fin.ext (by show (x : ℕ) = min (x : ℕ) m + 0; omega))
    · rw [← h₁, Category.assoc, vertexPower.flip_obj_map_π]
      exact congrArg (fun y => l ≫ vertexPower.π (op ⦋m + n⦌) B y)
        (Fin.ext (by show (x : ℕ) = (x : ℕ) - m + m; omega))

/-- The simplicial space of powers of a Kan complex `B`, whose level `a` is the power of `B` by
the vertices of the `a`-simplex, is a Segal space. -/
theorem isSegalSpace_vertexPower_flip_obj (B : SSet.{u}) [SSet.KanComplex B] :
    IsSegalSpace (vertexPower.flip.obj B) := by
  have hK : ∀ k : ℕ, SSet.KanComplex ((vertexPower.flip.obj B) _⦋k⦌) :=
    fun k => kanComplex_vertexPower (op ⦋k⦌) B
  refine ⟨hK, fun m n => ?_⟩
  have := fibration_vertexPower_flip_obj_map B (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)
  have sq := isPullback_vertexPower_flip_obj_map B m n
  have := hK m
  have := hK n
  have := hK 0
  exact .of_isWeakEquivalence_lift sq.w.symm (isWeakEquivalence_hoPullback_lift_of_isPullback sq)

/-! ### Powers of path spaces and of homotopy fibre products -/

section Power

variable (a : SimplexCategoryᵒᵖ)

/-- The map from the power of the path space of `Z` to the path space of the power of `Z`: a
family of paths is a path of families. -/
noncomputable def vertexPower.toPathSpace (Z : SSet.{u}) :
    (vertexPower.obj a).obj (pathSpace Z) ⟶ pathSpace ((vertexPower.obj a).obj Z) :=
  MonoidalClosed.curry (vertexPower.lift a fun v =>
    (Δ[1] ◁ vertexPower.π a (pathSpace Z) v) ≫ MonoidalClosed.uncurry (𝟙 (pathSpace Z)))

/-- The map from the path space of the power of `Z` to the power of the path space of `Z`: a
path of families is a family of paths. -/
noncomputable def vertexPower.ofPathSpace (Z : SSet.{u}) :
    pathSpace ((vertexPower.obj a).obj Z) ⟶ (vertexPower.obj a).obj (pathSpace Z) :=
  vertexPower.lift a fun v => (ihom Δ[1]).map (vertexPower.π a Z v)

variable {a}

/-- The component at `v` of the path of families given by a family of paths is the path at
`v`. -/
@[reassoc (attr := simp)]
theorem vertexPower.toPathSpace_map_π (Z : SSet.{u}) (v : Fin (a.unop.len + 1)) :
    vertexPower.toPathSpace a Z ≫ (ihom Δ[1]).map (vertexPower.π a Z v) =
      vertexPower.π a (pathSpace Z) v := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_right, vertexPower.toPathSpace,
    MonoidalClosed.uncurry_curry, vertexPower.lift_π, ← MonoidalClosed.uncurry_natural_left,
    Category.comp_id]

/-- A family of paths, regarded as a path of families and then again as a family of paths, is
unchanged. -/
@[reassoc (attr := simp)]
theorem vertexPower.toPathSpace_ofPathSpace (Z : SSet.{u}) :
    vertexPower.toPathSpace a Z ≫ vertexPower.ofPathSpace a Z = 𝟙 _ := by
  refine vertexPower.hom_ext fun v => ?_
  rw [Category.assoc, vertexPower.ofPathSpace, vertexPower.lift_π,
    vertexPower.toPathSpace_map_π, Category.id_comp]

/-- A path of families, regarded as a family of paths and then again as a path of families, is
unchanged. -/
@[reassoc (attr := simp)]
theorem vertexPower.ofPathSpace_toPathSpace (Z : SSet.{u}) :
    vertexPower.ofPathSpace a Z ≫ vertexPower.toPathSpace a Z = 𝟙 _ := by
  apply MonoidalClosed.uncurry_injective
  refine vertexPower.hom_ext fun v => ?_
  rw [MonoidalClosed.uncurry_natural_left, vertexPower.toPathSpace,
    MonoidalClosed.uncurry_curry, Category.assoc, vertexPower.lift_π,
    ← MonoidalClosed.uncurry_natural_left, ← MonoidalClosed.uncurry_natural_left,
    Category.comp_id, vertexPower.ofPathSpace, vertexPower.lift_π,
    ← MonoidalClosed.uncurry_natural_right, Category.id_comp]

/-- The end points of the path of families given by a family of paths are the families of end
points. -/
@[reassoc]
theorem vertexPower.toPathSpace_ev (Z : SSet.{u}) (i : Fin 2) :
    vertexPower.toPathSpace a Z ≫ pathSpace.ev ((vertexPower.obj a).obj Z) i =
      (vertexPower.obj a).map (pathSpace.ev Z i) := by
  refine vertexPower.hom_ext fun v => ?_
  rw [Category.assoc, ← pathSpace.map_ev, vertexPower.toPathSpace_map_π_assoc,
    vertexPower.map_π]

variable {X Y Z : SSet.{u}} (a) (f : X ⟶ Z) (g : Y ⟶ Z)

/-- The map from the homotopy fibre product of the powers of `f` and `g` to the power of the
homotopy fibre product of `f` and `g`, with components induced by the projections. -/
noncomputable def vertexPower.ofHoPullback :
    hoPullback ((vertexPower.obj a).map f) ((vertexPower.obj a).map g) ⟶
      (vertexPower.obj a).obj (hoPullback f g) :=
  vertexPower.lift a fun v => hoPullback.map (vertexPower.π a X v) (vertexPower.π a Y v)
    (vertexPower.π a Z v) (vertexPower.map_π f v) (vertexPower.map_π g v)

/-- The map from the power of the homotopy fibre product of `f` and `g` to the homotopy fibre
product of the powers of `f` and `g`: a family of triples is a triple of families. -/
noncomputable def vertexPower.toHoPullback :
    (vertexPower.obj a).obj (hoPullback f g) ⟶
      hoPullback ((vertexPower.obj a).map f) ((vertexPower.obj a).map g) :=
  hoPullback.mk ((vertexPower.obj a).map (hoPullback.fst f g))
    ((vertexPower.obj a).map (hoPullback.snd f g))
    ((vertexPower.obj a).map (hoPullback.path f g) ≫ vertexPower.toPathSpace a Z)
    (by rw [Category.assoc, vertexPower.toPathSpace_ev, ← Functor.map_comp, ← Functor.map_comp,
      hoPullback.condition₀])
    (by rw [Category.assoc, vertexPower.toPathSpace_ev, ← Functor.map_comp, ← Functor.map_comp,
      hoPullback.condition₁])

/-- A family of triples, regarded as a triple of families and then again as a family of triples,
is unchanged. -/
@[reassoc (attr := simp)]
theorem vertexPower.toHoPullback_ofHoPullback :
    vertexPower.toHoPullback a f g ≫ vertexPower.ofHoPullback a f g = 𝟙 _ := by
  refine vertexPower.hom_ext fun v => ?_
  rw [Category.assoc, vertexPower.ofHoPullback, vertexPower.lift_π, Category.id_comp]
  refine hoPullback.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, hoPullback.map_fst, vertexPower.toHoPullback, hoPullback.mk_fst_assoc,
      vertexPower.map_π]
  · rw [Category.assoc, hoPullback.map_snd, vertexPower.toHoPullback, hoPullback.mk_snd_assoc,
      vertexPower.map_π]
  · rw [Category.assoc, hoPullback.map_path, vertexPower.toHoPullback,
      hoPullback.mk_path_assoc, Category.assoc, vertexPower.toPathSpace_map_π,
      vertexPower.map_π]

/-- A triple of families, regarded as a family of triples and then again as a triple of
families, is unchanged. -/
@[reassoc (attr := simp)]
theorem vertexPower.ofHoPullback_toHoPullback :
    vertexPower.ofHoPullback a f g ≫ vertexPower.toHoPullback a f g = 𝟙 _ := by
  have h : vertexPower.ofHoPullback a f g ≫ (vertexPower.obj a).map (hoPullback.path f g) =
      hoPullback.path _ _ ≫ vertexPower.ofPathSpace a Z := by
    refine vertexPower.hom_ext fun v => ?_
    rw [Category.assoc, vertexPower.map_π, ← Category.assoc, vertexPower.ofHoPullback,
      vertexPower.lift_π, hoPullback.map_path, Category.assoc, vertexPower.ofPathSpace,
      vertexPower.lift_π]
  refine hoPullback.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, vertexPower.toHoPullback, hoPullback.mk_fst, Category.id_comp]
    refine vertexPower.hom_ext fun v => ?_
    rw [Category.assoc, vertexPower.map_π, ← Category.assoc, vertexPower.ofHoPullback,
      vertexPower.lift_π, hoPullback.map_fst]
  · rw [Category.assoc, vertexPower.toHoPullback, hoPullback.mk_snd, Category.id_comp]
    refine vertexPower.hom_ext fun v => ?_
    rw [Category.assoc, vertexPower.map_π, ← Category.assoc, vertexPower.ofHoPullback,
      vertexPower.lift_π, hoPullback.map_snd]
  · rw [Category.assoc, vertexPower.toHoPullback, hoPullback.mk_path, reassoc_of% h,
      vertexPower.ofPathSpace_toPathSpace, Category.comp_id, Category.id_comp]

/-- The map from the homotopy fibre product of the powers to the power of the homotopy fibre
product is an isomorphism. -/
instance vertexPower.isIso_ofHoPullback : IsIso (vertexPower.ofHoPullback a f g) :=
  ⟨vertexPower.toHoPullback a f g, vertexPower.ofHoPullback_toHoPullback a f g,
    vertexPower.toHoPullback_ofHoPullback a f g⟩

end Power

/-- If `S` is a Segal space, then so is the simplicial space of the powers of the levels of `S`
by the vertices of a simplex. -/
theorem isSegalSpace_comp_vertexPower_obj {S : SimplicialObject SSet.{u}} (sS : IsSegalSpace S)
    (a : SimplexCategoryᵒᵖ) : IsSegalSpace (S ⋙ vertexPower.obj a) := by
  have hS := sS.1
  have hK : ∀ k : ℕ, SSet.KanComplex ((S ⋙ vertexPower.obj a) _⦋k⦌) :=
    fun k => kanComplex_vertexPower a (S _⦋k⦌)
  refine ⟨hK, fun m n => ?_⟩
  have w := map_subinterval_comp_map_const (S ⋙ vertexPower.obj a) m n
  have := hK m
  have := hK n
  have := hK 0
  have := hS m
  have := hS n
  have := hS 0
  refine .of_isWeakEquivalence_lift w ?_
  have : SSet.KanComplex (hoPullback
      (S.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (S.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op)) := kanComplex_hoPullback _ _
  have hP := (sS.2 m n).isWeakEquivalence_lift.vertexPower_map a
  have e : hoPullback.lift w ≫ vertexPower.ofHoPullback a _ _ =
      (vertexPower.obj a).map (hoPullback.lift (sS.2 m n).w) := by
    refine vertexPower.hom_ext fun v => ?_
    rw [Category.assoc, vertexPower.ofHoPullback, vertexPower.lift_π, hoPullback.lift_map,
      vertexPower.map_π, hoPullback.comp_lift]
    exact hoPullback.lift_congr _ (vertexPower.map_π _ v) (vertexPower.map_π _ v)
  rw [← e] at hP
  exact IsWeakEquivalence.of_comp_right
    (@isWeakEquivalence_of_isIso _ _ _ (vertexPower.isIso_ofHoPullback a _ _)) hP

end HigherCat
