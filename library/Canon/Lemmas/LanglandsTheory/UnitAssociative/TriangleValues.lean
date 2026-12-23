import Canon.DerivedGeometry.DG.EdgeMap
import Canon.InfinityCat.CoherentNerve
import Canon.Lemmas.DerivedGeometry.DG.TupleElements

/-!
# Values of the edges of a triangle of the family of modules

At level zero of the forms the long edge of a triangle of the family of modules and the composite
of the two short ones agree on tuples of cycles up to boundaries: the two are the ends of a
one-simplex of maps, whose value at a tuple of cycles is a cycle of the first level, and the faces
of such a cycle differ by a boundary.

## Main results

* `DerivedGeometry.SemifreeTuple.faces_sub_mem_boundaries`: the faces of a cycle of the first
  level differ by a boundary;
* `DerivedGeometry.SemifreeTuple.edge_sub_mem_boundaries`: the ends of an edge of maps on tuples
  of cycles;
* `DerivedGeometry.value_sub_mem_boundaries_of_edge`: maps of tuples joined by an edge, as those
  of a triangle are.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialObject SimplicialCategory SSet InfinityCat
  DerivedGeometry.Koszul

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace SemifreeTuple

/-- The two faces of a cycle of the first level differ by a boundary. -/
theorem faces_sub_mem_boundaries [Algebra ℚ k] (T : SemifreeTuple k) (a : Fin T.index.card)
    {e : ℤ} (z : (T.degreePart a e) _⦋1⦌) (hz : ((T.level (op ⦋1⦌)).obj a).d z.1 = 0) :
    ((T.degreePart a e).δ 0 z).1 - ((T.degreePart a e).δ 1 z).1 ∈
      ((T.level (op ⦋0⦌)).obj a).boundaries e := by
  let Q := T.degreePart a e
  let c : Q _⦋0⦌ := Q.δ 1 z
  let z' : Q _⦋1⦌ := z - Q.σ 0 c
  have hσ : ∀ i : Fin 2, Q.δ i (Q.σ 0 c) = c := fun i => by
    match i with
    | 0 => exact ConcreteCategory.congr_hom (Q.δ_comp_σ_self (i := (0 : Fin 1))) c
    | 1 => exact ConcreteCategory.congr_hom (Q.δ_comp_σ_succ (i := (0 : Fin 1))) c
  have hc : ((T.level (op ⦋0⦌)).obj a).d c.1 = 0 :=
    (T.restrict_d (SimplexCategory.δ (1 : Fin 2)).op a z.1).symm.trans
      ((congrArg _ hz).trans (_root_.map_zero _))
  have hzd : ((T.level (op ⦋1⦌)).obj a).d z'.1 = 0 := by
    refine (map_sub _ z.1 (Q.σ 0 c).1).trans ?_
    rw [hz, zero_sub, neg_eq_zero]
    exact (T.restrict_d (SimplexCategory.σ (0 : Fin 1)).op a c.1).symm.trans
      ((congrArg _ hc).trans (_root_.map_zero _))
  obtain ⟨p, -, hp⟩ := T.exists_degreeD_eq (j := a) (e := e + 1) (e' := e) rfl 0 z'
    (fun i hi => by
      obtain rfl : i = 1 := Fin.eq_one_of_ne_zero i hi
      refine (map_sub (Q.δ (1 : Fin 2)).hom z _).trans (sub_eq_zero.2 ?_)
      exact (hσ 1).symm)
    hzd
  refine AddSubgroup.mem_map.2 ⟨((T.degreePart a (e + 1)).δ 0 p).1,
    ((T.degreePart a (e + 1)).δ 0 p).2, ?_⟩
  refine ((T.restrict_d (SimplexCategory.δ (0 : Fin 2)).op a p.1).symm.trans ?_)
  refine (congrArg (T.restrict _ a)
    ((T.degreeD_apply (e := e + 1) (e' := e) rfl p).symm.trans (congrArg Subtype.val hp))).trans ?_
  exact (congrArg Subtype.val (map_sub (Q.δ (0 : Fin 2)).hom z (Q.σ 0 c))).trans
    (congrArg (fun w : Q _⦋0⦌ => ((Q.δ 0 z).1 - w.1)) (hσ 0))

variable {X Y : SemifreeTuple k}

/-- A value of a simplex of maps restricts to the value of the restricted simplex. -/
theorem restrict_value {d d' : SimplexCategoryᵒᵖ}
    (F : (SimplicialCategory.sHom X.forms Y.forms).obj d) (θ : d ⟶ d') (j : Fin Y.index.card)
    (x : ∀ c, ((X.level d).obj c).Homog) :
    Y.restrict θ j (((F.app d (𝟙 d)).maps j).toFun x) =
      ((((SimplicialCategory.sHom X.forms Y.forms).map θ F).app d' (𝟙 d')).maps j).toFun
        (X.restrictTuple θ x) := by
  have hsq : X.levelMap θ ≫ F.app d' θ = F.app d (𝟙 d) ≫ Y.levelMap θ := by
    have := F.naturality θ (𝟙 d)
    change X.levelMap θ ≫ F.app d' (𝟙 d ≫ θ) = F.app d (𝟙 d) ≫ Y.levelMap θ at this
    rwa [Category.id_comp] at this
  have hG : ((SimplicialCategory.sHom X.forms Y.forms).map θ F).app d' (𝟙 d') = F.app d' θ :=
    congrArg (F.app d') (Category.comp_id θ)
  rw [hG]
  exact ((comp_levelMap_maps θ (F.app d (𝟙 d)) j x).symm.trans
    (congrArg (fun H : X.level d ⟶ Y.level d' => (H.maps j).toFun x) hsq).symm).trans
      (levelMap_comp_maps θ (F.app d' θ) j x)

/-- The ends of an edge of maps differ by a boundary at each tuple of cycles of level zero. -/
theorem edge_sub_mem_boundaries [Algebra ℚ k]
    (F : (SimplicialCategory.sHom X.forms Y.forms).obj (op ⦋1⦌)) (j : Fin Y.index.card)
    (x : ∀ c, ((X.level (op ⦋0⦌)).obj c).Homog)
    (hx : ∀ c, ((X.level (op ⦋0⦌)).obj c).d (x c).val = 0) :
    ((((SimplicialCategory.sHom X.forms Y.forms).δ 0 F).app (op ⦋0⦌) (𝟙 _)).maps j).toFun x -
        ((((SimplicialCategory.sHom X.forms Y.forms).δ 1 F).app (op ⦋0⦌) (𝟙 _)).maps j).toFun x ∈
      ((Y.level (op ⦋0⦌)).obj j).boundaries
        (∑ c ∈ fibre (F.app (op ⦋1⦌) (𝟙 _)).indexHom j, (x c).degree) := by
  let σ : op ⦋0⦌ ⟶ op ⦋1⦌ := (SimplexCategory.σ (0 : Fin 1)).op
  let x' : ∀ c, ((X.level (op ⦋1⦌)).obj c).Homog := X.restrictTuple σ x
  let G := (F.app (op ⦋1⦌) (𝟙 _)).maps j
  have hx' : ∀ c, ((X.level (op ⦋1⦌)).obj c).d (x' c).val = 0 := fun c =>
    (X.restrict_d σ c (x c).val).symm.trans
      ((congrArg (X.restrict σ c) (hx c)).trans (_root_.map_zero _))
  let z : (Y.degreePart j (∑ c ∈ fibre (F.app (op ⦋1⦌) (𝟙 _)).indexHom j, (x c).degree)) _⦋1⦌ :=
    ⟨G.toFun x', G.mem' x'⟩
  have hz : ((Y.level (op ⦋1⦌)).obj j).d z.1 = 0 := by
    refine (G.d_apply' x').trans (Finset.sum_eq_zero fun c hc => ?_)
    have hb : G.toFun (DGModule.slot x' c (x' c).boundary) = 0 := by
      rw [show (x' c).boundary = ⟨(x' c).degree - 1, 0, zero_mem _⟩ from
        DGModule.Homog.ext rfl (hx' c)]
      exact (G.inSlot hc x' _).map_zero
    exact (congrArg _ hb).trans (smul_zero _)
  have hface : ∀ i : Fin 2, ((Y.degreePart j _).δ i z).1 =
      ((((SimplicialCategory.sHom X.forms Y.forms).δ i F).app (op ⦋0⦌) (𝟙 _)).maps j).toFun x :=
    fun i => by
      refine (restrict_value F (SimplexCategory.δ i).op j x').trans (congrArg _ (funext fun c => ?_))
      refine DGModule.Homog.ext rfl ?_
      have hid : σ ≫ (SimplexCategory.δ i).op = 𝟙 _ := by
        rw [← op_comp]; exact congrArg Quiver.Hom.op (Subsingleton.elim _ _)
      have h := ConcreteCategory.congr_hom
        ((X.degreePart c (x c).degree).map_comp σ (SimplexCategory.δ i).op) ⟨(x c).val, (x c).mem⟩
      rw [hid, CategoryTheory.Functor.map_id] at h
      exact (congrArg Subtype.val h).symm
  rw [← hface 0, ← hface 1]
  exact Y.faces_sub_mem_boundaries j z hz

end SemifreeTuple

variable [Algebra ℚ k]

/-- Two maps of tuples that are the ends of an edge of maps differ by a boundary at each tuple of
cycles of level zero. -/
theorem value_sub_mem_boundaries_of_edge {P Q : SemifreeTuple k}
    {f g : @Quiver.Hom (moduleTuples k).Obj _ P Q}
    (e : (@sHom (moduleTuples k).Obj _ _ P Q) _⦋1⦌)
    (h₁ : (@sHom (moduleTuples k).Obj _ _ P Q).δ 1 e = homEquiv' _ _ f)
    (h₀ : (@sHom (moduleTuples k).Obj _ _ P Q).δ 0 e = homEquiv' _ _ g)
    (j : Fin Q.index.card) (x : ∀ c, ((P.level (op ⦋0⦌)).obj c).Homog)
    (hx : ∀ c, ((P.level (op ⦋0⦌)).obj c).d (x c).val = 0) :
    ((g.1.app (op ⦋0⦌)).maps j).toFun x - ((f.1.app (op ⦋0⦌)).maps j).toFun x ∈
      ((Q.level (op ⦋0⦌)).obj j).boundaries
        (∑ c ∈ fibre (f.1.app (op ⦋0⦌)).indexHom j, (x c).degree) := by
  have hg : ((SimplicialCategory.sHom P.forms Q.forms).δ 0 e.1).app (op ⦋0⦌) (𝟙 _) =
      g.1.app (op ⦋0⦌) :=
    congrArg (fun v : (@sHom (moduleTuples k).Obj _ _ P Q) _⦋0⦌ => v.1.app (op ⦋0⦌) (𝟙 _)) h₀
  have hf : ((SimplicialCategory.sHom P.forms Q.forms).δ 1 e.1).app (op ⦋0⦌) (𝟙 _) =
      f.1.app (op ⦋0⦌) :=
    congrArg (fun v : (@sHom (moduleTuples k).Obj _ _ P Q) _⦋0⦌ => v.1.app (op ⦋0⦌) (𝟙 _)) h₁
  rw [← hg, ← hf]
  have hi : (((SimplicialCategory.sHom P.forms Q.forms).δ 1 e.1).app (op ⦋0⦌) (𝟙 _)).indexHom =
      (e.1.app (op ⦋1⦌) (𝟙 _)).indexHom :=
    (congrArg (fun η => (e.1.app (op ⦋0⦌) η).indexHom)
      ((Category.comp_id _).trans (Category.id_comp _).symm)).trans
      (indexHom_restrict k e.1 (𝟙 (op ⦋1⦌)) (SimplexCategory.δ (1 : Fin 2)).op)
  exact (congrArg (fun β => _ ∈ ((Q.level (op ⦋0⦌)).obj j).boundaries
    (∑ c ∈ fibre β j, (x c).degree)) hi).mpr (SemifreeTuple.edge_sub_mem_boundaries e.1 j x hx)

end DerivedGeometry
