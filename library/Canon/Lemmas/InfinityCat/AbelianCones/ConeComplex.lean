import Canon.Lemmas.DerivedGeometry.FlatDescent.SimplicialComplexLifting
import Canon.Lemmas.InfinityCat.AbelianCones.Lifting
import Mathlib.Algebra.Category.Grp.Zero

/-!
# The complex of cones into a complex of coherent diagrams

Cones into a coherent diagram of simplicial abelian groups, with parameters in the simplices,
form a simplicial abelian group, and maps into it from a simplicial set are the cones with
parameters there.  A complex of diagrams gives a complex of cones; if the values at all objects
are fillable, so is the complex of cones on the whole nerve.

## Main definitions and results

* `CoherentNerve.AbDiagram.coneObj`, `CoherentNerve.AbDiagram.coneObj.toMap`,
  `CoherentNerve.AbDiagram.coneObj.ofMap`;
* `CoherentNerve.AbComplex P`, its `valueComplex` at an object and its `coneComplex`;
* `CoherentNerve.AbComplex.isFillable_coneComplex`.
-/

universe v

open CategoryTheory SSet Simplicial Opposite MorphismProperty HomotopicalAlgebra
open SSet.modelCategoryQuillen DerivedGeometry

namespace DerivedGeometry

variable {A : SimplicialObject AddCommGrpCat.{v}}

/-- A simplex without faces gives a map on the boundary of the next simplex that is zero off
its last face. -/
theorem exists_boundary_map_last {n : ℕ} {z : A _⦋n⦌} (hz : HasNoFaces z) :
    ∃ t : (∂Δ[n + 1] : SSet.{v}) ⟶ setOf A,
      yonedaEquiv (boundary.ι (Fin.last (n + 1)) ≫ t) = z ∧
        ∀ j, j ≠ Fin.last (n + 1) → yonedaEquiv (boundary.ι j ≫ t) = (0 : A _⦋n⦌) := by
  classical
  let val : ∀ m : SimplexCategoryᵒᵖ, (m.unop ⟶ ⦋n + 1⦌) → A.obj m := fun m g =>
    if h : ∃ q : m.unop ⟶ ⦋n⦌, q ≫ SimplexCategory.δ (Fin.last (n + 1)) = g then
      A.map h.choose.op z else 0
  have hpos : ∀ {m : SimplexCategoryᵒᵖ} (q : m.unop ⟶ ⦋n⦌),
      val m (q ≫ SimplexCategory.δ (Fin.last (n + 1))) = A.map q.op z := by
    intro m q
    have h : ∃ q' : m.unop ⟶ ⦋n⦌, q' ≫ SimplexCategory.δ (Fin.last (n + 1)) =
        q ≫ SimplexCategory.δ (Fin.last (n + 1)) := ⟨q, rfl⟩
    refine (dif_pos h).trans ?_
    rw [(cancel_mono _).1 h.choose_spec]
  have hzero : ∀ {m : SimplexCategoryᵒᵖ} (g : m.unop ⟶ ⦋n + 1⦌) (c : Fin (n + 2)),
      c ≠ Fin.last (n + 1) → (∀ i, g.toOrderHom i ≠ c) → val m g = 0 := by
    intro m g c hc hg
    by_cases h : ∃ q : m.unop ⟶ ⦋n⦌, q ≫ SimplexCategory.δ (Fin.last (n + 1)) = g
    · obtain ⟨q, rfl⟩ := h
      rw [hpos q]
      obtain ⟨c', rfl⟩ : ∃ c' : Fin (n + 1), c'.castSucc = c :=
        ⟨c.castPred hc, Fin.castSucc_castPred _ _⟩
      have hq : ∀ i, q.toOrderHom i ≠ c' := fun i hi => hg i (by
        change Fin.succAbove (Fin.last (n + 1)) (q.toOrderHom i) = c'.castSucc
        rw [Fin.succAbove_last, hi])
      obtain _ | n := n
      · exact absurd (Subsingleton.elim (α := Fin 1) _ _) (hq 0)
      · obtain ⟨i, r, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective q
          (fun hs => let ⟨i, hi⟩ := hs c'; hq i hi)
        have hzi : A.map (SimplexCategory.δ i).op z = 0 := hz i
        rw [op_comp, A.map_comp, ConcreteCategory.comp_apply, hzi, map_zero]
    · exact dif_neg h
  let t : (∂Δ[n + 1] : SSet.{v}) ⟶ setOf A :=
    { app := fun m => ↾fun x => val m (stdSimplex.objEquiv x.1)
      naturality := fun m m' θ => by
        ext ⟨x, hx⟩
        obtain ⟨g, rfl⟩ := stdSimplex.objEquiv.symm.surjective x
        change val m' (θ.unop ≫ stdSimplex.objEquiv.{v} (stdSimplex.objEquiv.symm g)) =
          A.map θ (val m (stdSimplex.objEquiv.{v} (stdSimplex.objEquiv.symm g)))
        rw [Equiv.apply_symm_apply]
        by_cases h : ∃ q : m.unop ⟶ ⦋n⦌, q ≫ SimplexCategory.δ (Fin.last (n + 1)) = g
        · obtain ⟨q, rfl⟩ := h
          rw [← Category.assoc, hpos, hpos, op_comp, A.map_comp, ConcreteCategory.comp_apply,
            Quiver.Hom.op_unop]
        · obtain ⟨c, hc⟩ : ∃ c, ∀ i, g.toOrderHom i ≠ c := by
            have := (mem_boundary_iff_notMem_range _).1 hx
            obtain ⟨c, hc⟩ := this
            exact ⟨c, fun i hi => hc ⟨i, hi⟩⟩
          have hcl : c ≠ Fin.last (n + 1) := by
            rintro rfl
            obtain ⟨q, hq⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' g (Fin.last (n + 1)) hc
            exact h ⟨_, hq.symm⟩
          rw [hzero g c hcl hc, map_zero]
          exact hzero (θ.unop ≫ g) c hcl fun i => hc _ }
  refine ⟨t, ?_, fun j hj => ?_⟩
  · change val (op ⦋n⦌) (stdSimplex.objEquiv.{v} (stdSimplex.objEquiv.symm
      (𝟙 ⦋n⦌ ≫ SimplexCategory.δ (Fin.last (n + 1))))) = z
    rw [Equiv.apply_symm_apply, hpos]
    exact ConcreteCategory.congr_hom (A.map_id (op ⦋n⦌)) z
  · change val (op ⦋n⦌) (stdSimplex.objEquiv.{v} (stdSimplex.objEquiv.symm
      (𝟙 ⦋n⦌ ≫ SimplexCategory.δ j))) = 0
    rw [Equiv.apply_symm_apply, Category.id_comp]
    exact hzero (SimplexCategory.δ j) j hj fun i => Fin.succAbove_ne j i

/-- An additive map that keeps cycles, between the cycles. -/
noncomputable def cyclesRestrict {C C' : SimplicialComplexes.{v}} (e : ℤ) {d : SimplexCategoryᵒᵖ}
    (φ : (C.X e).obj d →+ (C'.X e).obj d)
    (hφ : ∀ x, (∀ e'', (C.d e e'').app d x = 0) → ∀ e'', (C'.d e e'').app d (φ x) = 0) :
    (cyclesObj C e).obj d →+ (cyclesObj C' e).obj d :=
  AddMonoidHom.codRestrict (φ.comp (AddSubgroup.subtype _)) _ fun x => by
    simp only [AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]
    exact hφ x.1 fun e'' => AddSubgroup.mem_iInf.1 x.2 e''

/-- If maps from simplicial subsets extend, spheres fill. -/
theorem exists_faces_eq_of_extension
    (h : ∀ (n : ℕ) (t : (∂Δ[n + 1] : SSet.{v}) ⟶ setOf A),
      ∃ s : Δ[n + 1] ⟶ setOf A, ∂Δ[n + 1].ι ≫ s = t)
    (n : ℕ) (x : Fin (n + 2) → A _⦋n⦌) (hx : IsSphere x) : ∃ y, ∀ j, A.δ j y = x j := by
  obtain ⟨y, hy⟩ := exists_horn_eq (hx.isHorn (Fin.last (n + 1)))
  let w : Fin (n + 2) → A _⦋n⦌ := fun j => x j - A.δ j y
  have hw : HasNoFaces (w (Fin.last (n + 1))) := by
    cases n with
    | zero => trivial
    | succ m =>
      intro l
      have h₁ := hx l (Fin.last (m + 1)) (Fin.le_last l)
      have h₂ := isSphere_faces y l (Fin.last (m + 1)) (Fin.le_last l)
      simp only [Fin.succ_last] at h₁ h₂
      change A.δ l (x _ - A.δ _ y) = 0
      rw [map_sub, h₁, h₂, hy _ (Fin.castSucc_lt_last l).ne, sub_self]
  obtain ⟨t, ht₁, ht₂⟩ := exists_boundary_map_last hw
  obtain ⟨s, hs⟩ := h n t
  have hsj : ∀ j, A.δ j (yonedaEquiv s) = yonedaEquiv (boundary.ι j ≫ t) := fun j => by
    rw [← hs, boundary.ι_ι_assoc]
    exact (stdSimplex.yonedaEquiv_δ_comp s j).symm
  let y' : A _⦋n + 1⦌ := yonedaEquiv s
  refine ⟨y + y', fun j => (map_add (A.δ j).hom _ _).trans ?_⟩
  change A.δ j y + A.δ j y' = x j
  by_cases hj : j = Fin.last (n + 1)
  · subst hj
    rw [hsj, ht₁]
    exact add_sub_cancel _ _
  · rw [hsj, ht₂ j hj, hy j hj]
    exact add_zero _

end DerivedGeometry

namespace CoherentNerve

variable {P : Type v} [Category.{v} P]

namespace AbDiagram

/-- Cones with parameters in the simplices, as a simplicial abelian group. -/
def coneObj (D : AbDiagram P) (A : (nerve P).Subcomplex) :
    SimplexCategoryᵒᵖ ⥤ AddCommGrpCat.{v} where
  obj d := AddCommGrpCat.of (D.cones A (stdSimplex.obj d.unop))
  map θ := AddCommGrpCat.ofHom (cones.restrict D le_rfl (stdSimplex.map θ.unop))
  map_id _ := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun h => Subtype.ext ?_)
    funext n σ j d x s
    exact congrArg (fun y => h.1 n σ j d y s)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (stdSimplex.map_id _) d) x)
  map_comp θ θ' := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun h => Subtype.ext ?_)
    funext n σ j d x s
    exact congrArg (fun y => h.1 n σ j d y s)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (stdSimplex.map_comp θ'.unop θ.unop) d) x)

namespace coneObj

variable {D D' : AbDiagram P} {A : (nerve P).Subcomplex} {B : SSet.{v}}

/-- The map to cones given by a cone with parameters. -/
def toMap (h : D.cones A B) : B ⟶ setOf (D.coneObj A) where
  app _ := ↾fun x => cones.restrict D le_rfl (SSet.yonedaEquiv.symm x) h
  naturality d d' θ := by
    ext x
    refine Subtype.ext ?_
    funext n σ j e y s
    refine congrArg (fun w => h.1 n σ j e w s) ?_
    obtain ⟨g, rfl⟩ := stdSimplex.objEquiv.symm.surjective y
    change B.map g.op (B.map θ x) = B.map (g ≫ θ.unop).op x
    rw [op_comp, B.map_comp, Quiver.Hom.op_unop]
    rfl

/-- The cone given by a map to cones. -/
def ofMap (g : B ⟶ setOf (D.coneObj A)) : D.cones A B := by
  refine ⟨fun n σ j d x s => (g.app d x).1 n σ j d (stdSimplex.objEquiv.symm (𝟙 d.unop)) s,
    fun n σ j d d' θ x s => ?_, fun m n f σ j d x s => ?_, fun n σ i j d x s t => ?_⟩
  · refine Eq.trans ?_ (cones.val_map (g.app d x) σ j θ _ s)
    have e : g.app d' (B.map θ x) = (setOf (D.coneObj A)).map θ (g.app d x) :=
      NatTrans.naturality_apply g θ x
    refine (congrArg (fun z : D.cones A (stdSimplex.obj d'.unop) =>
      z.1 n σ j d' _ ((Chains _ _).map θ s)) e).trans ?_
    refine congrArg (fun y => (g.app d x).1 n σ j d' y ((Chains _ _).map θ s)) ?_
    refine stdSimplex.objEquiv.injective ?_
    change 𝟙 _ ≫ θ.unop = θ.unop ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  · exact cones.val_comap (g.app d x) f σ j _ s
  · exact cones.val_comp (g.app d x) σ i j _ s t

/-- The cone of the map of a cone is the cone. -/
theorem ofMap_toMap (h : D.cones A B) : ofMap (toMap h) = h := by
  refine Subtype.ext ?_
  funext n σ j d x s
  refine congrArg (fun w => h.1 n σ j d w s) ?_
  exact SSet.yonedaEquiv.apply_symm_apply x

/-- The map of the cone of a map is the map. -/
theorem toMap_ofMap (g : B ⟶ setOf (D.coneObj A)) : toMap (ofMap g) = g := by
  ext d x
  refine Subtype.ext ?_
  funext n σ j e y s
  obtain ⟨θ, rfl⟩ := stdSimplex.objEquiv.symm.surjective y
  have e' : (SSet.yonedaEquiv.symm x).app e (stdSimplex.objEquiv.symm θ) = B.map θ.op x := rfl
  refine (congrArg (fun w => (ofMap g).1 n σ j e w s) e').trans ?_
  refine (congrArg (fun z : D.cones A (stdSimplex.obj e.unop) => z.1 n σ j e _ s)
    (NatTrans.naturality_apply g θ.op x)).trans ?_
  refine congrArg (fun w => (g.app d x).1 n σ j e w s) (stdSimplex.objEquiv.injective ?_)
  change 𝟙 _ ≫ θ = stdSimplex.objEquiv.{v} (stdSimplex.objEquiv.symm θ)
  rw [Category.id_comp, Equiv.apply_symm_apply]

/-- The cone of a restricted map is the restricted cone. -/
theorem ofMap_comp {B' : SSet.{v}} (i : B' ⟶ B) (g : B ⟶ setOf (D.coneObj A)) :
    ofMap (i ≫ g) = cones.restrict D le_rfl i (ofMap g) := rfl

/-- The map of cones given by a map of diagrams. -/
def map (f : Hom D D') : D.coneObj A ⟶ D'.coneObj A where
  app _ := AddCommGrpCat.ofHom (cones.map f)

/-- The value of the map of cones given by a map of diagrams. -/
theorem ofMap_map (f : Hom D D') (g : B ⟶ setOf (D.coneObj A)) :
    ofMap (g ≫ Functor.whiskerRight (map f) (forget AddCommGrpCat.{v})) =
      cones.map f (ofMap g) := rfl

end coneObj

variable (P) in
/-- The zero diagram. -/
def zero : AbDiagram P where
  obj _ := (Functor.const _).obj (AddCommGrpCat.of PUnit.{v + 1})
  act _ _ _ _ _ := 0
  act_map _ _ _ _ _ _ _ _ := rfl
  act_comap _ _ _ _ _ _ := rfl
  act_id _ _ _ := AddMonoidHom.ext fun _ => rfl
  act_comp _ _ _ _ _ _ _ := AddMonoidHom.ext fun _ => rfl

/-- The map to the zero diagram. -/
def toZero (D : AbDiagram P) : Hom D (zero P) where
  app _ := 0
  act_app _ _ _ _ _ _ := rfl

/-- Cones with parameters in a simplicial subset extend to all parameters if the groups are
trivially fibrant. -/
theorem cones.exists_extension_of_spheres {D : AbDiagram P}
    (hD : ∀ (p : P) (n : ℕ) (x : Fin (n + 2) → (D.obj p).obj (op ⦋n⦌)), IsSphere x →
      ∃ y, ∀ j, (D.obj p).δ j y = x j)
    {B : SSet.{v}} (K : B.Subcomplex) (a : D.cones ⊤ K) :
    ∃ H : D.cones ⊤ B, cones.restrict D le_rfl K.ι H = a := by
  obtain ⟨H, -, hH, -⟩ := cones.exists_extension_of_trivialFibration D.toZero K a 0 bot_le
    (0 : D.cones ⊥ B)
    (Subtype.ext (funext fun n => funext fun σ => (False.elim σ.2)))
    (Subtype.ext (funext fun n => funext fun σ => (False.elim σ.2)))
    (Subtype.ext (funext fun n => funext fun σ => funext fun j => funext fun d =>
      funext fun x => funext fun s => rfl))
    fun p => rlp_monomorphisms_addCommGrp _ (hD p) (fun _ => ⟨0, rfl⟩)
      (fun _ _ _ => ⟨0, fun _ => map_zero _, rfl⟩)
  exact ⟨H, hH⟩

end AbDiagram

open AbDiagram

/-- A complex of coherent diagrams of simplicial abelian groups. -/
structure AbComplex (P : Type v) [Category.{v} P] where
  /-- The diagrams. -/
  obj : ℤ → AbDiagram P
  /-- The differential. -/
  d : ∀ e e', Hom (obj e) (obj e')
  /-- The differential lowers degrees by one. -/
  shape : ∀ e e', e' + 1 ≠ e → ∀ p, (d e e').app p = 0
  /-- The differential squares to zero. -/
  d_comp_d : ∀ e e' e'' p, (d e e').app p ≫ (d e' e'').app p = 0

namespace AbComplex

variable (V : AbComplex P)

/-- The complex of values at an object. -/
def valueComplex (p : P) : SimplicialComplexes.{v} where
  X e := (V.obj e).obj p
  d e e' := (V.d e e').app p
  shape e e' h := V.shape e e' h p
  d_comp_d' e e' e'' _ _ := V.d_comp_d e e' e'' p

/-- The complex of cones. -/
def coneComplex (A : (nerve P).Subcomplex) : SimplicialComplexes.{v} where
  X e := (V.obj e).coneObj A
  d e e' := coneObj.map (V.d e e')
  shape e e' h := by
    ext d x
    refine Subtype.ext ?_
    funext n σ j d' b s
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (V.shape e e' h _) d') (x.1 n σ j d' b s)
  d_comp_d' e e' e'' _ _ := by
    ext d x
    refine Subtype.ext ?_
    funext n σ j d' b s
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (V.d_comp_d e e' e'' _) d')
      (x.1 n σ j d' b s)

/-- The diagram of cycles of one degree. -/
noncomputable def cyclesDiagram (e : ℤ) : AbDiagram P where
  obj p := cyclesObj (V.valueComplex p) e
  act σ i j d t := cyclesRestrict (C := V.valueComplex (σ.obj i.down))
    (C' := V.valueComplex (σ.obj j.down)) e ((V.obj e).act σ i j d t) fun x hx e'' =>
      ((V.d e e'').act_app σ i j d t x).trans
        ((congrArg ((V.obj e'').act σ i j d t) (hx e'')).trans (map_zero _))
  act_map σ i j _ _ θ t x := Subtype.ext ((V.obj e).act_map σ i j θ t x.1)
  act_comap f σ i j d t := AddMonoidHom.ext fun x => Subtype.ext
    (DFunLike.congr_fun ((V.obj e).act_comap f σ i j d t) x.1)
  act_id σ i d := AddMonoidHom.ext fun x => Subtype.ext
    (DFunLike.congr_fun ((V.obj e).act_id σ i d) x.1)
  act_comp σ i j l d s t := AddMonoidHom.ext fun x => Subtype.ext
    (DFunLike.congr_fun ((V.obj e).act_comp σ i j l d s t) x.1)

/-- The differential, onto cycles. -/
noncomputable def toCyclesHom (e e' : ℤ) : Hom (V.obj e) (V.cyclesDiagram e') where
  app p := toCycles (V.valueComplex p) e e'
  act_app σ i j d s x := Subtype.ext ((V.d e e').act_app σ i j d s x)

variable {V}

/-- The complex of cones of a complex with fillable values is fillable. -/
theorem isFillable_coneComplex (hV : ∀ p, IsFillable (V.valueComplex p)) :
    IsFillable (V.coneComplex ⊤) where
  sphere e n x hx := exists_faces_eq_of_extension (A := (V.obj e).coneObj ⊤) (fun m t => by
    obtain ⟨H, hH⟩ := cones.exists_extension_of_spheres (fun p => (hV p).sphere e) _
      (coneObj.ofMap t)
    refine ⟨coneObj.toMap H, ?_⟩
    rw [← coneObj.toMap_ofMap t, ← hH]
    rfl) n x hx
  horn e e' h n v z hz hzF := by
    have hz' : ∀ e'' m σ j d b s,
        ((V.d e' e'').app _).app d (z.1 m σ j d b s) = 0 := fun e'' m σ j d b s =>
      congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
        (congrArg Subtype.val (hz e'')) m) σ) j) d) b) s
    let b : (V.cyclesDiagram e').cones ⊤ (Δ[n + 1] : SSet.{v}) :=
      ⟨fun m σ j d b s => ⟨z.1 m σ j d b s,
        AddSubgroup.mem_iInf.2 fun e'' => AddMonoidHom.mem_ker.2 (hz' e'' m σ j d b s)⟩,
        fun m σ j d d' θ b s => Subtype.ext (cones.val_map z σ j θ b s),
        fun m l f σ j d b s => Subtype.ext (cones.val_comap z f σ j b s),
        fun m σ i j d b s t => Subtype.ext (cones.val_comp z σ i j b s t)⟩
    have hzΛ : ∀ m σ j d (b : (Λ[n + 1, v] : SSet.{v}).obj d) s, z.1 m σ j d b.1 s = 0 := by
      rintro m σ j d ⟨b, hb⟩ s
      obtain ⟨c, hcv, hc⟩ := (mem_horn_iff_notMem_range b v).1 hb
      obtain ⟨g, rfl⟩ := stdSimplex.objEquiv.symm.surjective b
      obtain ⟨_, q, rfl⟩ : ∃ (_ : Unit) (q : d.unop ⟶ ⦋n⦌), g = q ≫ SimplexCategory.δ c :=
        ⟨(), _, (SimplexCategory.eq_comp_δ_of_not_surjective' g c fun i hi => hc ⟨i, hi⟩).choose_spec⟩
      exact congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
        (congrArg Subtype.val (hzF c hcv)) m) σ) j) d) (stdSimplex.objEquiv.symm q)) s
    obtain ⟨w, -, hw₀, hw⟩ := cones.exists_extension_of_anodyne (V.toCyclesHom e e')
      (Λ[n + 1, v] : (Δ[n + 1] : SSet.{v}).Subcomplex) 0 b bot_le
      (0 : (V.obj e).cones ⊥ _)
      (Subtype.ext (funext fun m => funext fun σ => (False.elim σ.2)))
      (Subtype.ext (funext fun m => funext fun σ => (False.elim σ.2)))
      (Subtype.ext (funext fun m => funext fun σ => funext fun j => funext fun d =>
        funext fun x => funext fun s => Subtype.ext
          ((map_zero _).trans (hzΛ m σ j d x s).symm)))
      (anodyneExtensions.horn_ι v) fun p => (hV p).fibration_d h
    refine ⟨w, fun c hc => Subtype.ext ?_, Subtype.ext ?_⟩
    · funext m σ j d x s
      exact congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
        (congrArg Subtype.val hw₀) m) σ) j) d) ((horn.ι v c hc).app d x)) s
    · funext m σ j d x s
      exact congrArg Subtype.val (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
        (congrArg Subtype.val hw) m) σ) j) d) x) s)

end AbComplex

end CoherentNerve
