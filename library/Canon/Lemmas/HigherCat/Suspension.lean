import Canon.HigherCat.HomSpace
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.EmptyLevels

/-!
# The suspension of an n-uple simplicial space

The suspension of an n-uple simplicial space `Z` is the (n+1)-uple simplicial space with two
objects `0` and `1` in which the arrows from `0` to `1` form `Z` and the only other arrows are
the identities of the two objects: there is no arrow from `1` to `0`. Its level `(m, k)` is the
disjoint union, over the monotone maps `c` from `⦋m⦌` to `⦋1⦌`, of `Z_k` when `c` is not
constant and of a point when `c` is constant; a simplicial operator in the first direction acts
on `c` by composition and collapses `Z_k` to the point when the composite becomes constant.

## Main definitions

* `HigherCat.NUpleSimplicialSpace.suspension`: the suspension functor.
* `HigherCat.NUpleSimplicialSpace.suspensionPt`: the two objects.
* `HigherCat.NUpleSimplicialSpace.suspensionEdge`: the inclusion of `Z` into the level `1`, and
  `HigherCat.NUpleSimplicialSpace.suspensionRetract`: a retraction of it, for an object of `Z`.
* `HigherCat.NUpleSimplicialSpace.suspensionToHom`: the comparison map from `Z` to the space of
  arrows from `0` to `1`.
* `HigherCat.NUpleSimplicialSpace.idHomMap`: the identity arrows of an object of any
  (n+1)-uple simplicial space, in all levels.

## Main results

* `HigherCat.NUpleSimplicialSpace.exists_eq_suspensionPt`: the suspension has exactly two
  objects.
* `HigherCat.NUpleSimplicialSpace.isIso_suspensionToHom`: the space of arrows from `0` to `1`
  is `Z`.
* `HigherCat.NUpleSimplicialSpace.isIso_idHomMap_suspension`: the space of arrows from an
  object to itself is the point.
* `HigherCat.NUpleSimplicialSpace.isEmpty_homSpace_suspension_one_zero`: the space of arrows
  from `1` to `0` is empty.

The spaces of arrows are homotopy fibres over the levels `(0, k)`, which are two points and
have only constant paths; so they are the strict fibres, computed degree by degree.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

/-! ### Comparison maps into homotopy fibre products -/

section Levelwise

variable {J : Type*} [Category J] {W F G H : J ⥤ SSet.{u}}

/-- The comparison map of a commuting square of diagrams of simplicial sets into the levelwise
homotopy fibre product, by constant paths. -/
noncomputable def hoPullbackFunctor.lift {a : W ⟶ F} {b : W ⟶ G} {f : F ⟶ H} {g : G ⟶ H}
    (w : a ≫ f = b ≫ g) : W ⟶ hoPullbackFunctor f g where
  app j := hoPullback.lift (a := a.app j) (b := b.app j)
    (by rw [← NatTrans.comp_app, w, NatTrans.comp_app])
  naturality j j' φ := by
    dsimp only [hoPullbackFunctor]
    rw [hoPullback.comp_lift, hoPullback.lift_map]
    exact hoPullback.lift_congr _ (a.naturality φ) (b.naturality φ)

end Levelwise

section Squares

variable {W X Y Z : SSet.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- A commuting square of simplicial sets is a pullback square when, in every degree, a simplex
of `W` is determined by its two images and every compatible pair of simplices of `X` and `Y`
comes from a simplex of `W`. -/
theorem isPullback_of_forall_app (w : a ≫ f = b ≫ g)
    (inj : ∀ (j : SimplexCategoryᵒᵖ) (s t : W.obj j),
      a.app j s = a.app j t → b.app j s = b.app j t → s = t)
    (surj : ∀ (j : SimplexCategoryᵒᵖ) (x : X.obj j) (y : Y.obj j),
      f.app j x = g.app j y → ∃ t : W.obj j, a.app j t = x ∧ b.app j t = y) :
    IsPullback a b f g :=
  IsPullback.of_forall_isPullback_app fun j =>
    (Types.isPullback_iff _ _ _ _).2
      ⟨congrArg (fun t => t.app j) w, fun s t h => inj j s t h.1 h.2, surj j⟩

/-- Over a base with only constant paths, the comparison map of a pullback square into the
homotopy fibre product is an isomorphism. -/
theorem isIso_hoPullback_lift_of_isPullback (hZ : HasConstantPaths Z) (h : IsPullback a b f g) :
    IsIso (hoPullback.lift h.w) := by
  have e : h.isoPullback.hom = pullback.lift a b h.w := by
    apply pullback.hom_ext
    · rw [IsPullback.isoPullback_hom_fst, pullback.lift_fst]
    · rw [IsPullback.isoPullback_hom_snd, pullback.lift_snd]
  have : IsIso (pullback.lift a b h.w) := e ▸ inferInstance
  rw [← pullback_lift_comp_pullbackIsoHoPullback hZ f g h.w]
  infer_instance

/-- A simplicial set with a monomorphism into one with only constant paths has only constant
paths. -/
theorem HasConstantPaths.of_mono {Z D : SSet.{u}} (m : Z ⟶ D) [Mono m]
    (hD : HasConstantPaths D) : HasConstantPaths Z := by
  intro K Φ
  rw [← cancel_mono m]
  simpa only [Category.assoc] using hD K (Φ ≫ m)

/-- Two simplices of the point of the same degree are equal. -/
theorem point_obj_ext {j : SimplexCategoryᵒᵖ} (s t : (Δ[0] : SSet.{u}).obj j) : s = t :=
  SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)

end Squares

namespace NUpleSimplicialSpace

variable {n : ℕ}

/-! ### Multi-indices and maps to `⦋1⦌` -/

/-- The multi-index of the entries after the first one. -/
def restIndex (K : Fin (n + 1) → SimplexCategory) : Fin n → SimplexCategory :=
  fun j => K j.succ

/-- The morphism of multi-indices formed by the entries after the first one. -/
def restHom {K K' : Fin (n + 1) → SimplexCategory} (f : K ⟶ K') : restIndex K ⟶ restIndex K' :=
  fun j => f j.succ

/-- A monotone map to `⦋1⦌` is constant when its values at the first and at the last vertex
agree. -/
def IsConstantMap {a : SimplexCategory} (c : a ⟶ ⦋1⦌) : Prop :=
  c.toOrderHom 0 = c.toOrderHom (Fin.last _)

instance {a : SimplexCategory} (c : a ⟶ ⦋1⦌) : Decidable (IsConstantMap c) :=
  inferInstanceAs (Decidable (_ = _))

/-- A constant map precomposed with any map is constant. -/
theorem IsConstantMap.comp {a b : SimplexCategory} {c : a ⟶ ⦋1⦌} (h : IsConstantMap c)
    (θ : b ⟶ a) : IsConstantMap (θ ≫ c) := by
  have key : ∀ x, c.toOrderHom x = c.toOrderHom 0 := fun x =>
    le_antisymm (h ▸ c.toOrderHom.monotone (Fin.le_last x))
      (c.toOrderHom.monotone (Fin.zero_le x))
  show c.toOrderHom (θ.toOrderHom 0) = c.toOrderHom (θ.toOrderHom (Fin.last _))
  rw [key, key (θ.toOrderHom (Fin.last _))]

/-- The identity map of `⦋1⦌` is not constant. -/
theorem not_isConstantMap_id : ¬ IsConstantMap (𝟙 ⦋1⦌) := by decide

/-- A map from `⦋1⦌` to `⦋1⦌` that is not constant is the identity. -/
theorem eq_id_of_not_isConstantMap {c : ⦋1⦌ ⟶ ⦋1⦌} (h : ¬ IsConstantMap c) : c = 𝟙 ⦋1⦌ := by
  have hm := c.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  have h' : c.toOrderHom 0 ≠ c.toOrderHom 1 := h
  have key : ∀ a b : Fin 2, a ≤ b → a ≠ b → a = 0 ∧ b = 1 := by decide
  obtain ⟨h₀, h₁⟩ := key _ _ hm h'
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext v
  match v with
  | 0 => exact h₀
  | 1 => exact h₁

/-- A map from `⦋1⦌` is determined by its restrictions to the two vertices. -/
theorem hom_one_ext {b : SimplexCategory} {c c' : ⦋1⦌ ⟶ b}
    (h₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ c = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ c')
    (h₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ c = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ c') : c = c' := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext v
  match v with
  | 0 => exact congrArg (fun t : ⦋0⦌ ⟶ b => t.toOrderHom 0) h₀
  | 1 => exact congrArg (fun t : ⦋0⦌ ⟶ b => t.toOrderHom 0) h₁

/-- The map from `⦋1⦌` to `⦋1⦌` fixing both vertices is the identity. -/
theorem hom_one_eq_id {c : ⦋1⦌ ⟶ ⦋1⦌}
    (h₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ c = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    (h₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ c = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) : c = 𝟙 ⦋1⦌ :=
  hom_one_ext (h₀.trans (Category.comp_id _).symm) (h₁.trans (Category.comp_id _).symm)

/-- A map from `⦋1⦌` to `⦋1⦌` sending both vertices to the same vertex is constant. -/
theorem isConstantMap_of_const_comp {c : ⦋1⦌ ⟶ ⦋1⦌} {i : Fin 2}
    (h₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ c = SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
    (h₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ c = SimplexCategory.const ⦋0⦌ ⦋1⦌ i) :
    IsConstantMap c :=
  (congrArg (fun t : ⦋0⦌ ⟶ ⦋1⦌ => t.toOrderHom 0) h₀).trans
    (congrArg (fun t : ⦋0⦌ ⟶ ⦋1⦌ => t.toOrderHom 0) h₁).symm

/-- No monotone map from `⦋1⦌` to `⦋1⦌` exchanges the two vertices. -/
theorem not_const_comp_swap {c : ⦋1⦌ ⟶ ⦋1⦌}
    (h₀ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ c = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
    (h₁ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ c = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) : False := by
  have e₀ : c.toOrderHom 0 = 1 := congrArg (fun t : ⦋0⦌ ⟶ ⦋1⦌ => t.toOrderHom 0) h₀
  have e₁ : c.toOrderHom 1 = 0 := congrArg (fun t : ⦋0⦌ ⟶ ⦋1⦌ => t.toOrderHom 0) h₁
  have h := c.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  rw [e₀, e₁] at h
  exact absurd h (by decide)

/-! ### The simplices of the suspension -/

variable (Z : NUpleSimplicialSpace.{u} n)

/-- The simplices of degree `j` of the level `K` of the suspension of `Z`: pairs of a monotone
map `c` from the first entry of `K` to `⦋1⦌` and either a simplex of the level of `Z` at the
remaining entries, when `c` is not constant, or nothing, when `c` is constant. -/
def SuspensionSimplex (K : Fin (n + 1) → SimplexCategory) (j : SimplexCategoryᵒᵖ) : Type u :=
  { p : ULift.{u} (K 0 ⟶ ⦋1⦌) × Option ((Z.obj (op (restIndex K))).obj j) //
    p.2 = none ↔ IsConstantMap p.1.down }

namespace SuspensionSimplex

variable {Z} {K K' K'' : Fin (n + 1) → SimplexCategory} {j j' : SimplexCategoryᵒᵖ}

/-- Two simplices of a level of the suspension with the same map to `⦋1⦌` and the same simplex
of `Z` are equal. -/
theorem ext {p q : SuspensionSimplex Z K j} (h₁ : p.1.1.down = q.1.1.down) (h₂ : p.1.2 = q.1.2) :
    p = q :=
  Subtype.ext (Prod.ext (ULift.ext _ _ h₁) h₂)

/-- The action of a simplicial operator on the simplices of a level: it acts on the simplex
of `Z`. -/
def mapSimplex (θ : j ⟶ j') (p : SuspensionSimplex Z K j) : SuspensionSimplex Z K j' :=
  ⟨(p.1.1, p.1.2.map ((Z.obj (op (restIndex K))).map θ)), by
    rw [Option.map_eq_none_iff]; exact p.2⟩

/-- The structure map of the suspension along a morphism `f` of multi-indices: the map to `⦋1⦌`
is composed with the first entry of `f`; the simplex of `Z` is moved along the remaining
entries, and forgotten when the composite map to `⦋1⦌` is constant. -/
def mapIndex (f : K' ⟶ K) (p : SuspensionSimplex Z K j) : SuspensionSimplex Z K' j :=
  ⟨(⟨f 0 ≫ p.1.1.down⟩, if IsConstantMap (f 0 ≫ p.1.1.down) then none
      else p.1.2.map ((Z.map (restHom f).op).app j)), by
    by_cases h : IsConstantMap (f 0 ≫ p.1.1.down)
    · simp [h]
    · have h' : ¬ IsConstantMap p.1.1.down := fun hc => h (hc.comp _)
      have h'' : p.1.2 ≠ none := fun hn => h' (p.2.1 hn)
      simp [h, h'']⟩

/-- The map induced on the simplices of a level by a map of n-uple simplicial spaces. -/
def mapSpace {Z' : NUpleSimplicialSpace.{u} n} (φ : Z ⟶ Z') (p : SuspensionSimplex Z K j) :
    SuspensionSimplex Z' K j :=
  ⟨(p.1.1, p.1.2.map ((φ.app (op (restIndex K))).app j)), by
    rw [Option.map_eq_none_iff]; exact p.2⟩

/-- The identity operator acts as the identity on the simplices of a level. -/
theorem mapSimplex_id (p : SuspensionSimplex Z K j) : mapSimplex (𝟙 j) p = p := by
  obtain ⟨⟨⟨c⟩, z⟩, hp⟩ := p
  refine SuspensionSimplex.ext rfl ?_
  show z.map ((Z.obj (op (restIndex K))).map (𝟙 j)) = z
  rw [CategoryTheory.Functor.map_id]
  cases z <;> rfl

/-- The action of simplicial operators on the simplices of a level is compatible with
composition. -/
theorem mapSimplex_comp {j'' : SimplexCategoryᵒᵖ} (θ : j ⟶ j') (θ' : j' ⟶ j'')
    (p : SuspensionSimplex Z K j) : mapSimplex (θ ≫ θ') p = mapSimplex θ' (mapSimplex θ p) := by
  obtain ⟨⟨⟨c⟩, z⟩, hp⟩ := p
  refine SuspensionSimplex.ext rfl ?_
  show z.map ((Z.obj (op (restIndex K))).map (θ ≫ θ')) =
    (z.map ((Z.obj (op (restIndex K))).map θ)).map ((Z.obj (op (restIndex K))).map θ')
  rw [CategoryTheory.Functor.map_comp]
  cases z <;> rfl

/-- The structure maps between levels commute with the simplicial operators. -/
theorem mapIndex_mapSimplex (f : K' ⟶ K) (θ : j ⟶ j') (p : SuspensionSimplex Z K j) :
    mapIndex f (mapSimplex θ p) = mapSimplex θ (mapIndex f p) := by
  obtain ⟨⟨⟨c⟩, z⟩, hp⟩ := p
  refine SuspensionSimplex.ext ?_ ?_
  · rfl
  · show (if IsConstantMap (f 0 ≫ c) then none
        else (z.map ((Z.obj (op (restIndex K))).map θ)).map ((Z.map (restHom f).op).app j')) =
      (if IsConstantMap (f 0 ≫ c) then none
        else z.map ((Z.map (restHom f).op).app j)).map ((Z.obj (op (restIndex K'))).map θ)
    split_ifs
    · rfl
    · cases z with
      | none => rfl
      | some a =>
        exact congrArg some (NatTrans.naturality_apply (Z.map (restHom f).op) θ a)

/-- A morphism of multi-indices whose entries are identities acts as the identity. -/
theorem mapIndex_of_eq (f : K ⟶ K) (h₀ : f 0 = 𝟙 (K 0)) (ht : restHom f = 𝟙 (restIndex K))
    (p : SuspensionSimplex Z K j) : mapIndex f p = p := by
  obtain ⟨⟨⟨c⟩, z⟩, hp⟩ := p
  have e : f 0 ≫ c = c := by rw [h₀]; exact Category.id_comp c
  refine SuspensionSimplex.ext ?_ ?_
  · exact e
  · show (if IsConstantMap (f 0 ≫ c) then none
        else z.map ((Z.map (restHom f).op).app j)) = z
    rw [e, ht]
    split_ifs with h
    · exact (hp.2 h).symm
    · cases z with
      | none => rfl
      | some a => simp

/-- The identity of a multi-index acts as the identity. -/
theorem mapIndex_id (p : SuspensionSimplex Z K j) : mapIndex (𝟙 K) p = p :=
  mapIndex_of_eq _ rfl rfl p

/-- The structure maps between levels are compatible with composition. -/
theorem mapIndex_comp (g : K'' ⟶ K') (f : K' ⟶ K) (p : SuspensionSimplex Z K j) :
    mapIndex (g ≫ f) p = mapIndex g (mapIndex f p) := by
  obtain ⟨⟨⟨c⟩, z⟩, hp⟩ := p
  have e : (g ≫ f) 0 ≫ c = g 0 ≫ f 0 ≫ c := Category.assoc (g 0) (f 0) c
  refine SuspensionSimplex.ext ?_ ?_
  · exact e
  · show (if IsConstantMap ((g ≫ f) 0 ≫ c) then none
        else z.map ((Z.map (restHom (g ≫ f)).op).app j)) =
      (if IsConstantMap (g 0 ≫ f 0 ≫ c) then none
        else (if IsConstantMap (f 0 ≫ c) then none
          else z.map ((Z.map (restHom f).op).app j)).map ((Z.map (restHom g).op).app j))
    rw [e]
    split_ifs with h h'
    · rfl
    · exact absurd (h'.comp (g 0)) h
    · cases z with
      | none => rfl
      | some a =>
        have e' : restHom (g ≫ f) = restHom g ≫ restHom f := rfl
        rw [e', op_comp, Z.map_comp]
        rfl

variable {Z' Z'' : NUpleSimplicialSpace.{u} n}

/-- The map induced by a map of n-uple simplicial spaces commutes with the simplicial
operators. -/
theorem mapSpace_mapSimplex (φ : Z ⟶ Z') (θ : j ⟶ j') (p : SuspensionSimplex Z K j) :
    mapSpace φ (mapSimplex θ p) = mapSimplex θ (mapSpace φ p) := by
  obtain ⟨⟨⟨c⟩, z⟩, hp⟩ := p
  refine SuspensionSimplex.ext ?_ ?_
  · rfl
  · cases z with
    | none => rfl
    | some a =>
      exact congrArg some (NatTrans.naturality_apply (φ.app (op (restIndex K))) θ a)

/-- The map induced by a map of n-uple simplicial spaces commutes with the structure maps
between levels. -/
theorem mapSpace_mapIndex (φ : Z ⟶ Z') (f : K' ⟶ K) (p : SuspensionSimplex Z K j) :
    mapSpace φ (mapIndex f p) = mapIndex f (mapSpace φ p) := by
  obtain ⟨⟨⟨c⟩, z⟩, hp⟩ := p
  refine SuspensionSimplex.ext ?_ ?_
  · rfl
  · show (if IsConstantMap (f 0 ≫ c) then none
        else z.map ((Z.map (restHom f).op).app j)).map ((φ.app (op (restIndex K'))).app j) =
      (if IsConstantMap (f 0 ≫ c) then none
        else (z.map ((φ.app (op (restIndex K))).app j)).map ((Z'.map (restHom f).op).app j))
    split_ifs
    · rfl
    · cases z with
      | none => rfl
      | some a =>
        exact congrArg some (congrArg (fun t => t.app j a) (φ.naturality (restHom f).op))

/-- The identity map induces the identity. -/
theorem mapSpace_id (p : SuspensionSimplex Z K j) : mapSpace (𝟙 Z) p = p := by
  obtain ⟨⟨⟨c⟩, z⟩, hp⟩ := p
  refine SuspensionSimplex.ext ?_ ?_
  · rfl
  · cases z <;> rfl

/-- The induced maps are compatible with composition. -/
theorem mapSpace_comp (φ : Z ⟶ Z') (ψ : Z' ⟶ Z'') (p : SuspensionSimplex Z K j) :
    mapSpace (φ ≫ ψ) p = mapSpace ψ (mapSpace φ p) := by
  obtain ⟨⟨⟨c⟩, z⟩, hp⟩ := p
  refine SuspensionSimplex.ext ?_ ?_
  · rfl
  · cases z <;> rfl

end SuspensionSimplex

/-! ### The suspension functor -/

/-- The level `K` of the suspension, as a simplicial set. -/
def suspensionLevel (K : Fin (n + 1) → SimplexCategory) : SSet.{u} where
  obj j := SuspensionSimplex Z K j
  map θ := ↾(SuspensionSimplex.mapSimplex θ)
  map_id _ := by
    ext p
    exact SuspensionSimplex.mapSimplex_id p
  map_comp θ θ' := by
    ext p
    exact SuspensionSimplex.mapSimplex_comp θ θ' p

/-- The suspension of an n-uple simplicial space `Z`, as an (n+1)-uple simplicial space. -/
def suspensionObj : NUpleSimplicialSpace.{u} (n + 1) where
  obj K := suspensionLevel Z K.unop
  map f :=
    { app := fun _ => ↾(SuspensionSimplex.mapIndex f.unop)
      naturality := fun _ _ θ => by
        ext p
        exact SuspensionSimplex.mapIndex_mapSimplex f.unop θ p }
  map_id K := by
    ext j p
    exact SuspensionSimplex.mapIndex_id p
  map_comp f g := by
    ext j p
    exact SuspensionSimplex.mapIndex_comp g.unop f.unop p

/-- The suspension functor from n-uple to (n+1)-uple simplicial spaces: the suspension of `Z`
has two objects `0` and `1`, the arrows from `0` to `1` form `Z`, and the only other arrows are
the identities of the two objects. -/
def suspension : NUpleSimplicialSpace.{u} n ⥤ NUpleSimplicialSpace.{u} (n + 1) where
  obj Z := suspensionObj Z
  map φ :=
    { app := fun K =>
        { app := fun _ => ↾(SuspensionSimplex.mapSpace φ)
          naturality := fun _ _ θ => by
            ext p
            exact SuspensionSimplex.mapSpace_mapSimplex φ θ p }
      naturality := fun _ _ f => by
        ext j p
        exact SuspensionSimplex.mapSpace_mapIndex φ f.unop p }
  map_id Z := by
    ext K j p
    exact SuspensionSimplex.mapSpace_id p
  map_comp φ ψ := by
    ext K j p
    exact SuspensionSimplex.mapSpace_comp φ ψ p

/-! ### Objects and levels -/

/-- The object `i` of the suspension, for `i = 0` and `i = 1`. -/
def suspensionPt (i : Fin 2) : (suspension.obj Z).Obj :=
  ⟨(⟨SimplexCategory.const ⦋0⦌ ⦋1⦌ i⟩, none), iff_of_true rfl rfl⟩

/-- The suspension has exactly the two objects `0` and `1`. -/
theorem exists_eq_suspensionPt (x : (suspension.obj Z).Obj) : ∃ i, x = suspensionPt Z i := by
  obtain ⟨⟨⟨c⟩, z⟩, hp⟩ := x
  have hc : IsConstantMap c := rfl
  exact ⟨c.toOrderHom 0, SuspensionSimplex.ext (SimplexCategory.eq_const_of_zero c) (hp.2 hc)⟩

variable {Z} in
/-- Two simplices of a level of the suspension with the same constant map to `⦋1⦌` are equal. -/
theorem SuspensionSimplex.ext_of_isConstantMap {K : Fin (n + 1) → SimplexCategory}
    {j : SimplexCategoryᵒᵖ} {p q : SuspensionSimplex Z K j} (h : p.1.1.down = q.1.1.down)
    (hc : IsConstantMap p.1.1.down) : p = q :=
  SuspensionSimplex.ext h ((p.2.2 hc).trans (q.2.2 (h ▸ hc)).symm)

/-- A level of the suspension all of whose maps to `⦋1⦌` are constant has only constant
paths. -/
theorem hasConstantPaths_suspensionLevel (K : Fin (n + 1) → SimplexCategory)
    (hK : ∀ c : K 0 ⟶ ⦋1⦌, IsConstantMap c) : HasConstantPaths (suspensionLevel Z K) := by
  let m : suspensionLevel Z K ⟶ discrete.obj (ULift.{u} (K 0 ⟶ ⦋1⦌)) :=
    { app := fun j => ↾(fun p : SuspensionSimplex Z K j => p.1.1)
      naturality := fun _ _ _ => rfl }
  have : ∀ j, Mono (m.app j) := fun j => (mono_iff_injective _).2 fun p q h =>
    SuspensionSimplex.ext_of_isConstantMap (congrArg ULift.down h) (hK _)
  have : Mono m := NatTrans.mono_of_mono_app m
  exact HasConstantPaths.of_mono m (hasConstantPaths_discrete _)

/-- The levels `(0, k)` of the suspension have only constant paths. -/
theorem hasConstantPaths_suspension_zero (k : (Fin n → SimplexCategory)ᵒᵖ) :
    HasConstantPaths (((suspension.obj Z).curry _⦋0⦌).obj k) :=
  hasConstantPaths_suspensionLevel Z _ fun _ => rfl

/-! ### The level `1` -/

/-- The inclusion of an n-uple simplicial space into the level `1` of its suspension, as the
arrows from the object `0` to the object `1`. -/
def suspensionEdge : Z ⟶ (suspension.obj Z).curry _⦋1⦌ where
  app k :=
    { app := fun j => ↾(fun z =>
        ⟨(⟨𝟙 ⦋1⦌⟩, some z), iff_of_false (Option.some_ne_none z) not_isConstantMap_id⟩)
      naturality := fun _ _ θ => rfl }
  naturality k k' f := by
    ext j z
    refine SuspensionSimplex.ext ?_ ?_
    · rfl
    · rfl

/-- The maps between the levels `(1, k)` of the suspension do not change the map to `⦋1⦌` of a
simplex. -/
theorem suspension_curry_one_map_fst {k k' : (Fin n → SimplexCategory)ᵒᵖ} (g : k ⟶ k')
    (j : SimplexCategoryᵒᵖ) (p : (((suspension.obj Z).curry _⦋1⦌).obj k).obj j) :
    ((((suspension.obj Z).curry _⦋1⦌).map g).app j p).1.1.down = p.1.1.down :=
  Category.id_comp _

/-- A retraction of the level `1` of the suspension of `Z` onto `Z`, for an object `x` of `Z`:
it is the identity on the arrows from `0` to `1` and sends the identity arrows of the objects
`0` and `1` to the degenerate images of `x`. -/
def suspensionRetract (x : Z.Obj) : (suspension.obj Z).curry _⦋1⦌ ⟶ Z where
  app k :=
    { app := fun j => ↾(fun p : (((suspension.obj Z).curry _⦋1⦌).obj k).obj j =>
        p.1.2.getD ((SSet.const (X := ((suspension.obj Z).curry _⦋1⦌).obj k)
          ((Z.map (toZero k.unop).op).app (op ⦋0⦌) x)).app j p))
      naturality := fun j j' θ => by
        ext p
        obtain ⟨⟨⟨c⟩, z⟩, hp⟩ := p
        cases z with
        | none =>
          exact NatTrans.naturality_apply (SSet.const (X := ((suspension.obj Z).curry _⦋1⦌).obj k)
            ((Z.map (toZero k.unop).op).app (op ⦋0⦌) x)) θ ⟨(⟨c⟩, none), hp⟩
        | some z' => rfl }
  naturality k k' f := by
    refine NatTrans.ext (funext fun j => ?_)
    ext p
    obtain ⟨⟨⟨c⟩, z⟩, hp⟩ := p
    cases z with
    | none =>
      have h : (toZero k.unop).op ≫ f = (toZero k'.unop).op :=
        congrArg Quiver.Hom.op (hom_zeroIndex_ext (f.unop ≫ toZero k.unop) (toZero k'.unop))
      have e₁ : ((((suspension.obj Z).curry _⦋1⦌).map f).app j ⟨(⟨c⟩, none), hp⟩).1.2 = none := by
        show (if IsConstantMap _ then none else Option.map _ none) = none
        split_ifs <;> rfl
      show Option.getD ((((suspension.obj Z).curry _⦋1⦌).map f).app j ⟨(⟨c⟩, none), hp⟩).1.2 _ =
        (Z.map f).app j _
      rw [e₁]
      show (Z.obj k').map _ ((Z.map (toZero k'.unop).op).app (op ⦋0⦌) x) =
        (Z.map f).app j ((Z.obj k).map _ ((Z.map (toZero k.unop).op).app (op ⦋0⦌) x))
      rw [← h, Z.map_comp]
      exact (NatTrans.naturality_apply (Z.map f) _ _).symm
    | some z' =>
      have hc : ¬ IsConstantMap (𝟙 ⦋1⦌ ≫ c) := fun h => Option.some_ne_none z' (hp.2 h)
      show Option.getD (if IsConstantMap (𝟙 ⦋1⦌ ≫ c) then none else some ((Z.map f).app j z')) _ =
        (Z.map f).app j z'
      rw [if_neg hc]
      rfl

/-- A simplex of the level `(1, k)` of the suspension whose map to `⦋1⦌` is not constant is
an arrow from `0` to `1`: it comes from a simplex of `Z`. -/
theorem exists_suspensionEdge_app_eq {k : (Fin n → SimplexCategory)ᵒᵖ} {j : SimplexCategoryᵒᵖ}
    (p : (((suspension.obj Z).curry _⦋1⦌).obj k).obj j) (hp : ¬ IsConstantMap p.1.1.down) :
    ∃ z : (Z.obj k).obj j, ((suspensionEdge Z).app k).app j z = p := by
  obtain ⟨⟨⟨c⟩, z⟩, h⟩ := p
  obtain rfl : c = 𝟙 ⦋1⦌ := eq_id_of_not_isConstantMap hp
  cases z with
  | none => exact absurd (h.1 rfl) hp
  | some z' => exact ⟨z', rfl⟩

/-- A simplex of the level `(1, k)` of the suspension whose map to `⦋1⦌` is constant, an
identity arrow of `0` or of `1`, is fixed by every endomorphism of the multi-index `k`. -/
theorem suspension_curry_one_map_eq_self {k : (Fin n → SimplexCategory)ᵒᵖ} (g : k ⟶ k)
    {j : SimplexCategoryᵒᵖ} (p : (((suspension.obj Z).curry _⦋1⦌).obj k).obj j)
    (hp : IsConstantMap p.1.1.down) :
    (((suspension.obj Z).curry _⦋1⦌).map g).app j p = p :=
  SuspensionSimplex.ext_of_isConstantMap (suspension_curry_one_map_fst Z g j p)
    ((suspension_curry_one_map_fst Z g j p).symm ▸ hp)

/-! ### The arrows from `0` to `1` -/

/-- A simplex of the level `(1, k)` of the suspension lies over the pair of objects `(i, i')`
exactly when its map to `⦋1⦌` sends the vertex `0` to `i` and the vertex `1` to `i'`. -/
theorem suspension_ends_app_eq_iff (i i' : Fin 2) (k : (Fin n → SimplexCategory)ᵒᵖ)
    (j : SimplexCategoryᵒᵖ) (x : (((suspension.obj Z).curry _⦋1⦌).obj k).obj j)
    (y : (Δ[0] : SSet.{u}).obj j) :
    ((lift ((suspension.obj Z).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        ((suspension.obj Z).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k).app j x =
      ((lift ((suspension.obj Z).objPoint (suspensionPt Z i))
        ((suspension.obj Z).objPoint (suspensionPt Z i'))).app k).app j y ↔
    SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ x.1.1.down = SimplexCategory.const ⦋0⦌ ⦋1⦌ i ∧
      SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ x.1.1.down = SimplexCategory.const ⦋0⦌ ⦋1⦌ i' := by
  constructor
  · intro h
    have h' : ((((suspension.obj Z).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app k).app j x,
        (((suspension.obj Z).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app k).app j x) =
        ((((suspension.obj Z).objPoint (suspensionPt Z i)).app k).app j y,
          (((suspension.obj Z).objPoint (suspensionPt Z i')).app k).app j y) := h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h'
    exact ⟨congrArg (fun t => t.1.1.down) h₁, congrArg (fun t => t.1.1.down) h₂⟩
  · rintro ⟨h₁, h₂⟩
    show ((((suspension.obj Z).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app k).app j x,
        (((suspension.obj Z).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app k).app j x) =
        ((((suspension.obj Z).objPoint (suspensionPt Z i)).app k).app j y,
          (((suspension.obj Z).objPoint (suspensionPt Z i')).app k).app j y)
    exact Prod.ext (SuspensionSimplex.ext_of_isConstantMap h₁ rfl)
      (SuspensionSimplex.ext_of_isConstantMap h₂ rfl)

/-- The map from an n-uple simplicial space to the point. -/
def toTerminal : Z ⟶ (Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u}) where
  app _ := SSet.stdSimplex.isTerminalObj₀.from _
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The arrows of the suspension that come from `Z` go from the object `0` to the object `1`. -/
theorem suspensionEdge_ends :
    suspensionEdge Z ≫ lift ((suspension.obj Z).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        ((suspension.obj Z).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
      toTerminal Z ≫ lift ((suspension.obj Z).objPoint (suspensionPt Z 0))
        ((suspension.obj Z).objPoint (suspensionPt Z 1)) := by
  refine NatTrans.ext (funext fun k => NatTrans.ext (funext fun j => ?_))
  ext z
  exact (suspension_ends_app_eq_iff Z 0 1 k j (((suspensionEdge Z).app k).app j z) _).2
    ⟨Category.comp_id _, Category.comp_id _⟩

/-- The comparison map from `Z` to the space of arrows from `0` to `1` of its suspension. -/
noncomputable def suspensionToHom :
    Z ⟶ (suspension.obj Z).homSpace (suspensionPt Z 0) (suspensionPt Z 1) :=
  hoPullbackFunctor.lift (suspensionEdge_ends Z)

/-- In every level, `Z` is the fibre of the level `1` of its suspension over the pair of
objects `(0, 1)`. -/
theorem isPullback_suspensionEdge (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsPullback ((suspensionEdge Z).app k) ((toTerminal Z).app k)
      ((lift ((suspension.obj Z).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        ((suspension.obj Z).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k)
      ((lift ((suspension.obj Z).objPoint (suspensionPt Z 0))
        ((suspension.obj Z).objPoint (suspensionPt Z 1))).app k) :=
  isPullback_of_forall_app (congrArg (fun t => t.app k) (suspensionEdge_ends Z))
    (fun j s t h _ => Option.some.inj (congrArg (fun p => p.1.2) h))
    (fun j x y h => by
      obtain ⟨h₀, h₁⟩ := (suspension_ends_app_eq_iff Z 0 1 k j x y).1 h
      obtain ⟨⟨⟨c⟩, z⟩, hp⟩ := x
      obtain rfl : c = 𝟙 ⦋1⦌ := hom_one_eq_id h₀ h₁
      cases z with
      | none => exact absurd (hp.1 rfl) not_isConstantMap_id
      | some z' => exact ⟨z', rfl, point_obj_ext _ _⟩)

/-- The comparison map from `Z` to the space of arrows from `0` to `1` of its suspension is an
isomorphism. -/
theorem isIso_suspensionToHom : IsIso (suspensionToHom Z) := by
  have : ∀ k, IsIso ((suspensionToHom Z).app k) := fun k =>
    isIso_hoPullback_lift_of_isPullback
      ((hasConstantPaths_suspension_zero Z k).tensor (hasConstantPaths_suspension_zero Z k))
      (isPullback_suspensionEdge Z k)
  exact NatIso.isIso_of_isIso_app _

/-! ### The arrows from an object to itself and from `1` to `0` -/

section Identity

variable (X : NUpleSimplicialSpace.{u} (n + 1)) (x : X.Obj)

/-- The degenerate arrows on the degenerate images of an object go from the object to
itself. -/
theorem objPoint_σ_ends :
    (X.objPoint x ≫ X.curry.σ 0) ≫ lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
      𝟙 _ ≫ lift (X.objPoint x) (X.objPoint x) := by
  have h : ∀ j : Fin 2, SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ SimplexCategory.σ 0 = 𝟙 ⦋0⦌ :=
    fun j => Subsingleton.elim _ _
  ext : 1 <;> simp [SimplicialObject.σ, ← Functor.map_comp, ← op_comp, h]

/-- The identity arrows of an object in all levels, as a map from the point to the space of
arrows from the object to itself. -/
noncomputable def idHomMap :
    (Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u}) ⟶ X.homSpace x x :=
  hoPullbackFunctor.lift (objPoint_σ_ends X x)

end Identity

/-- In every level, the point is the fibre of the level `1` of the suspension over the pair of
objects `(i, i)`. -/
theorem isPullback_suspension_objPoint_σ (i : Fin 2) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsPullback (((suspension.obj Z).objPoint (suspensionPt Z i) ≫
        (suspension.obj Z).curry.σ 0).app k)
      (NatTrans.app (𝟙 ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u}))) k)
      ((lift ((suspension.obj Z).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        ((suspension.obj Z).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k)
      ((lift ((suspension.obj Z).objPoint (suspensionPt Z i))
        ((suspension.obj Z).objPoint (suspensionPt Z i))).app k) :=
  isPullback_of_forall_app
    (congrArg (fun t => t.app k) (objPoint_σ_ends (suspension.obj Z) (suspensionPt Z i)))
    (fun j s t _ _ => point_obj_ext s t)
    (fun j x y h => by
      refine ⟨y, ?_, rfl⟩
      have hw := congrArg (fun t => (t.app k).app j y)
        (objPoint_σ_ends (suspension.obj Z) (suspensionPt Z i))
      obtain ⟨a₀, a₁⟩ := (suspension_ends_app_eq_iff Z i i k j _ y).1 hw
      obtain ⟨h₀, h₁⟩ := (suspension_ends_app_eq_iff Z i i k j x y).1 h
      exact SuspensionSimplex.ext_of_isConstantMap
        (hom_one_ext (a₀.trans h₀.symm) (a₁.trans h₁.symm)) (isConstantMap_of_const_comp a₀ a₁))

/-- In the suspension, the space of arrows from an object to itself is the point: the map
from the point given by the identity arrows is an isomorphism. -/
theorem isIso_idHomMap_suspension (i : Fin 2) :
    IsIso (idHomMap (suspension.obj Z) (suspensionPt Z i)) := by
  have : ∀ k, IsIso ((idHomMap (suspension.obj Z) (suspensionPt Z i)).app k) := fun k =>
    isIso_hoPullback_lift_of_isPullback
      ((hasConstantPaths_suspension_zero Z k).tensor (hasConstantPaths_suspension_zero Z k))
      (isPullback_suspension_objPoint_σ Z i k)
  exact NatIso.isIso_of_isIso_app _

/-- In the suspension there are no arrows from the object `1` to the object `0`: every level
of that space of arrows is empty. -/
theorem isEmpty_homSpace_suspension_one_zero (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsEmpty ((((suspension.obj Z).homSpace (suspensionPt Z 1) (suspensionPt Z 0)).obj k) _⦋0⦌) := by
  refine ⟨fun t => ?_⟩
  have h := congrArg (fun φ => φ.app (op ⦋0⦌) t)
    (((hasConstantPaths_suspension_zero Z k).tensor
      (hasConstantPaths_suspension_zero Z k)).hoPullback_condition
        ((lift ((suspension.obj Z).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          ((suspension.obj Z).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k)
        ((lift ((suspension.obj Z).objPoint (suspensionPt Z 1))
          ((suspension.obj Z).objPoint (suspensionPt Z 0))).app k))
  obtain ⟨h₀, h₁⟩ := (suspension_ends_app_eq_iff Z 1 0 k (op ⦋0⦌) _ _).1 h
  exact not_const_comp_swap h₀ h₁

end NUpleSimplicialSpace

end HigherCat
