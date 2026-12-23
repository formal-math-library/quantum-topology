import Canon.Lemmas.ComparisonTheorems.TCPresentation.FirstPower.Points
import Canon.Lemmas.HigherCat.RowsAmbientValues
import Canon.Lemmas.InfinityCat.SectionKan.PointSections

/-!
# Values of chains of maps of algebras

A point, at `⟨1⟩`, of the `Γ`-object of all maps into the powers of a family of rows is a chain of
maps to the first power of a row.  At one object they have values in the row, joined by a chain of
maps.  If the chain is one of maps between composite algebras, then these maps lie over the identity
of a pointed finite set.

## Main definitions and results

* `HigherCat.rowsAmbient.values p x`: the chain of the values at `p`.
* `HigherCat.rowsAmbient.values_map`: its naturality.
* `HigherCat.rowsAmbient.values_comp_proj`, `HigherCat.rowsAmbient.comp_firstValue_comp_proj`: the
  values at one object lie over one pointed finite set.
-/

universe v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {O O' G V W N : SSet.{v}}

/-- The value at two vertices of a map to maps. -/
noncomputable def member (i : G _⦋0⦌) (p : O _⦋0⦌) : (ihom O).obj ((ihom G).obj V ⊗ N) ⟶ V :=
  evalVertex _ p ≫ fst _ _ ≫ evalVertex _ i

/-- The value at two vertices is natural. -/
theorem map_member (φ : V ⟶ W) (i : G _⦋0⦌) (p : O _⦋0⦌) :
    (ihom O).map ((ihom G).map φ ▷ N) ≫ member i p = member i p ≫ φ := by
  unfold member
  rw [← Category.assoc, map_evalVertex, Category.assoc, whiskerRight_fst_assoc, map_evalVertex]
  simp only [Category.assoc]

/-- The value of a restricted map. -/
theorem pre_member (θ : O ⟶ O') (i : G _⦋0⦌) (p : O _⦋0⦌) :
    (MonoidalClosed.pre θ).app ((ihom G).obj V ⊗ N) ≫ member i p = member i (θ.app _ p) := by
  unfold member
  rw [← Category.assoc, SectionKan.pre_evalVertex]

/-- The value of a map that is restricted on both sides. -/
theorem comp_map_pre_member {A B : SSet.{v}} (f : A ⟶ B)
    (x : B ⟶ (ihom O').obj ((ihom G).obj V ⊗ N)) (φ : V ⟶ W) (θ : O ⟶ O') (i : G _⦋0⦌)
    (p : O _⦋0⦌) :
    (f ≫ x ≫ (ihom O').map ((ihom G).map φ ▷ N) ≫ (MonoidalClosed.pre θ).app _) ≫ member i p =
      f ≫ (x ≫ member i (θ.app _ p)) ≫ φ := by
  simp only [Category.assoc]
  rw [pre_member, map_member]

/-- The value of a vertex at a vertex. -/
theorem evalVertex_comp_app_eq (v : O _⦋0⦌) (φ : V ⟶ W) (f : ((ihom O).obj V) _⦋0⦌) :
    (evalVertex V v ≫ φ).app _ f = ((homVertexEquiv O V).symm f ≫ φ).app _ v := by
  obtain ⟨g, rfl⟩ := (homVertexEquiv O V).surjective f
  rw [Equiv.symm_apply_apply]
  exact congrArg (φ.app _) (evalVertex_homVertexEquiv g v)

/-- If the values of a family of maps lie over one vertex, so do those of chains of them. -/
theorem map_evalVertex_eq_const {J S : SSet.{v}} (v : J _⦋0⦌)
    {ρ : S ⟶ (ihom O).obj ((ihom G).obj V ⊗ N)} {φ : V ⟶ W} {i : G _⦋0⦌} {p : O _⦋0⦌} {c : W _⦋0⦌}
    (hρ : ρ ≫ evalVertex _ p ≫ fst _ _ ≫ evalVertex _ i ≫ φ = SSet.const c)
    (T : ((ihom J).obj S).Subcomplex) :
    (T.ι ≫ (ihom J).map ρ) ≫ (evalVertex _ v ≫ evalVertex _ p ≫ fst _ _ ≫ evalVertex _ i) ≫ φ =
      SSet.const c := by
  have h := map_evalVertex ρ v
  simp only [Category.assoc]
  rw [reassoc_of% h, hρ, comp_const, comp_const]

end InfinityCat

namespace HigherCat.rowsAmbient

open InfinityCat ComparisonTheorems.TCPresentation ComparisonTheorems.TCPresentation.StrongArrows

variable {m n : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{v}}

/-- At the identity of `⟨1⟩` the algebras in the first power lie over the pointed sets of cells. -/
theorem curry_gammaBase_comp_evalVertex (I : Fin n → SimplexCategory) :
    MonoidalClosed.curry (gammaUnder.{v}.obj (op ((1 : ℕ) : SegalGamma)) ◁ NDelta.overProj.{v} I ≫
      InfinityCat.gammaBase.{v} n (1 : ℕ)) ≫ evalVertex _ (gammaVertex (𝟙 _)) =
        NDelta.overProj.{v} I ≫ NDelta.cut.{v} n := by
  refine Eq.trans ?_ (congrArg (NDelta.overProj.{v} I ≫ ·) (lift_const_comp_gammaBase.{v} n))
  refine (curry_comp_evalVertex _ _).trans ?_
  rw [lift_whiskerLeft_assoc, Category.id_comp]
  refine Eq.trans (congrArg (· ≫ InfinityCat.gammaBase.{v} n (1 : ℕ)) ?_) (Category.assoc _ _ _)
  refine Eq.trans ?_ (comp_lift _ _ _).symm
  exact congrArg₂ lift (comp_const _ _).symm (Category.comp_id _).symm

/-- The values of the algebras of a row at one object lie over one pointed finite set. -/
theorem rowMaps_evalVertex (π : 𝒱 ⟶ (Functor.const _).obj NFin.{v}) (I : Fin n → SimplexCategory)
    (l : Fin m → SimplexCategory) (p : (NDelta.over.{v} I) _⦋0⦌) :
    rowMaps π n (1 : ℕ) I l ≫ evalVertex _ p ≫ fst _ _ ≫ evalVertex _ (gammaVertex (𝟙 _)) ≫
      π.app (op l) = SSet.const ((NDelta.cut.{v} n).app _ ((NDelta.overProj I).app _ p)) := by
  have h := uncurry_comp_powerMaps_fst_map
    (rowAlg_le (π := π) (n := n) (k := (1 : ℕ)) (I := I) (l := l)) (𝟙 _)
  rw [Category.id_comp] at h
  have e : rowMaps π n (1 : ℕ) I l ≫ evalVertex _ p = lift (SSet.const p) (𝟙 _) ≫
      MonoidalClosed.uncurry (rowMaps π n (1 : ℕ) I l) := comp_evalVertex _ _
  have e' : evalVertex (𝒱.obj (op l)) (gammaVertex (𝟙 (FinPtd.ofGamma.{v}.obj (1 : ℕ)))) ≫
      π.app (op l) = (ihom _).map (π.app (op l)) ≫ evalVertex NFin.{v} _ :=
    (map_evalVertex _ _).symm
  rw [← Category.assoc, e, e', Category.assoc, reassoc_of% h, curry_gammaBase_comp_evalVertex,
    lift_fst_assoc, SSet.const_comp]
  rfl

variable {K K' : Fin (n + 1 + m) → SimplexCategory}

/-- The values at `p` of the maps of a chain. -/
noncomputable def values
    (p : (NDelta.over.{v} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))) _⦋0⦌)
    (x : (((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    stdSimplex.{v}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n)) ⟶
      𝒱.obj (op ((dropFunctor (n + 1) m).obj K)) :=
  chainMap x ≫ member (gammaVertex (𝟙 _)) p

/-- The values of a chain are natural. -/
theorem values_map (g : K ⟶ K')
    (p : (NDelta.over.{v} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))) _⦋0⦌)
    (x : (((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op K')) _⦋0⦌) :
    values p ((((rowsAmbient 𝒱 n).obj (1 : ℕ)).map g.op).app _ x) =
      stdSimplex.{v}.map ((takeFunctor (n + 1) m).map g (Fin.last n)) ≫
        values (((NDelta.overFunctor.{v} n).map ((initFunctor n).map
          ((takeFunctor (n + 1) m).map g))).app _ p) x ≫
            𝒱.map ((dropFunctor (n + 1) m).map g).op := by
  exact (congrArg (· ≫ member _ p) (chainMap_map g x)).trans (comp_map_pre_member _ _ _ _ _ _)

variable (p : (NDelta.over.{v} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))) _⦋0⦌)

/-- The first value of a chain is the value at the vertex `0`. -/
theorem firstValue_app (x : (((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    (firstValue p).app _ x =
      (values p x).app _ (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)) :=
  evalVertex_comp_app_eq _ (member (gammaVertex (𝟙 _)) p) x

variable {π : 𝒱 ⟶ (Functor.const _).obj NFin.{v}}
  {Y : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 1 + m)} {ι : Y ⟶ rowsAmbient 𝒱 n}
  (h : IsAlgRowsEmbedding π ι)

include h

/-- The values at one object of a chain of maps of algebras lie over one pointed finite set. -/
theorem values_comp_proj (y : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    values p (((ι.app (1 : ℕ)).app (op K)).app _ y) ≫ π.app _ =
      SSet.const ((NDelta.cut.{v} n).app _ ((NDelta.overProj _).app _ p)) := by
  obtain ⟨G, hG⟩ := (exists_cell_iff h _).1 ⟨y, rfl⟩
  rw [values, ← hG]
  refine Eq.trans ?_ ((congrArg (G ≫ ·) (rowMaps_evalVertex π _ _ p)).trans (comp_const _ _))
  simp only [member, Category.assoc]

/-- The first values at one object of the chains of maps of algebras lie over one pointed finite
set. -/
theorem comp_firstValue_comp_proj :
    (ι.app (1 : ℕ)).app (op K) ≫ firstValue p ≫ π.app _ =
      SSet.const ((NDelta.cut.{v} n).app _ ((NDelta.overProj _).app _ p)) := by
  have key := map_evalVertex_eq_const (V := 𝒱.obj (op ((dropFunctor (n + 1) m).obj K)))
    (N := NDelta.{v} n) (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0))
    (rowMaps_evalVertex π ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
      ((dropFunctor (n + 1) m).obj K) p)
    (core ((ihom (stdSimplex.{v}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n)))).obj _))
  ext Δ a
  have ha : ((ι.app (1 : ℕ)).app (op K)).app Δ a ∈
      (Subcomplex.range ((ι.app (1 : ℕ)).app (op K))).obj Δ := ⟨a, rfl⟩
  rw [(h _ K).2] at ha
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := ha
  refine (congrArg ((firstValue p ≫ π.app _).app Δ) hb.symm).trans ?_
  exact congrArg (fun φ => φ.app Δ b) key

end HigherCat.rowsAmbient
