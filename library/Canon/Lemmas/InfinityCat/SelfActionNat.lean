import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.SelfAction
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# The natural numbers as endomorphisms, acting on themselves

One object with the natural numbers under addition as endomorphisms, with addition also as their
tensor product, acts on itself.  It has parallel arrows, the object that acts has endomorphisms,
and only identities are isomorphisms.  An arrow to `[m]` of the category acted on carries `m + 1`
numbers; the sum of those from the vertex `i` on is its label at `i`.

## Main definitions

* `InfinityCat.SelfActionNat.label`: the labels of an edge.
* `InfinityCat.SelfActionNat.object`, `InfinityCat.SelfActionNat.arrow k`: the object over `[0]`
  and its endomorphisms.
* `InfinityCat.SelfActionNat.leg i 1`: the coCartesian edges over the maps `[0] → [1]`.
* `InfinityCat.SelfActionNat.shift m`: the transformation of the identity functor with label `m`.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace ActionBar

open MonoidBar

universe u

variable {K : Type u} [CommMonoid K] {m k : ℕ}

/-- The product of the entries from `i` on, with the entry acted on. -/
def tail (x : (Fin k → K) × K) (i : ℕ) : K :=
  segProd x.1 i k * x.2

theorem tail_mul (x y : (Fin k → K) × K) (i : ℕ) : tail (x * y) i = tail x i * tail y i := by
  show segProd (x.1 * y.1) _ _ * (x.2 * y.2) = _
  rw [segProd_mul_family]
  exact mul_mul_mul_comm _ _ _ _

/-- The product of all entries of the image under `φ` is that of the entries from `φ 0` on. -/
theorem tail_actMap (φ : Fin (m + 1) →o Fin (k + 1)) (x : (Fin k → K) × K) :
    tail (actMap φ x) 0 = tail x (φ 0) := by
  show segProd (barMap φ x.1) 0 m * (segProd x.1 (φ (Fin.last m)) k * x.2) = _
  rw [segProd_barMap φ x.1 0 m (Nat.zero_le m) le_rfl, ← mul_assoc]
  exact congrArg (· * x.2) (segProd_mul x.1 (Fin.le_def.1 (φ.monotone (Fin.zero_le _)))
    (Fin.is_le _))

theorem tail_zero (x : (Fin k → K) × K) : tail x 0 = segProd x.1 0 1 * tail x 1 := by
  rw [tail, tail, ← mul_assoc]
  congr 1
  cases k with
  | zero => simp [segProd]
  | succ k => exact (segProd_mul x.1 (Nat.zero_le 1) (Nat.succ_le_succ (Nat.zero_le k))).symm

end ActionBar

namespace SelfActionNat

open MonoidBar ActionBar MonoidElements

/-- The acting category. -/
abbrev Acting : Type :=
  MonoidElements (SelfAction.barMonoid (Multiplicative ℕ))

/-- The category acted on. -/
abbrev Acted : Type :=
  MonoidElements (SelfAction.actMonoid (Multiplicative ℕ))

/-- The acting category over the opposite of the simplex category. -/
abbrev proj : nerve Acting ⟶ NDelta.{0} 1 :=
  SelfAction.proj (Multiplicative ℕ)

/-- The category acted on over the acting category. -/
abbrev toActing : nerve Acted ⟶ nerve Acting :=
  SelfAction.toActing (Multiplicative ℕ)

/-! ### Labels -/

/-- The label of an edge at `i`: the sum of its numbers from `i` on. -/
def label (e : (nerve Acted) _⦋1⦌) (i : ℕ) : Multiplicative ℕ :=
  tail ((e : ComposableArrows Acted 1).map' 0 1).2 i

/-- The value at `0` of a map of the base. -/
def start (e : (NDelta.{0} 1) _⦋1⦌) : ℕ :=
  (((e : ComposableArrows (DeltaN.{0} 1)ᵒᵖ 1).map' 0 1).unop 0).toOrderHom 0

/-- The labels of the sides of a triangle. -/
theorem label_comp {x y z : (nerve Acted) _⦋0⦌} {f : Edge x y} {g : Edge y z} {d : Edge x z}
    (h : Nonempty (Edge.CompStruct f g d)) :
    label d.edge 0 = label g.edge 0 * label f.edge (start ((toActing ≫ proj).app _ g.edge)) := by
  obtain ⟨h⟩ := h
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective z
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective f
  obtain ⟨g, rfl⟩ := nerve.edgeMk_surjective g
  obtain ⟨d, rfl⟩ := nerve.edgeMk_surjective d
  obtain rfl := (nerve.nonempty_compStruct_iff f g d).1 ⟨h⟩
  exact (tail_mul g.2 _ 0).trans (congrArg _ (tail_actMap _ f.2))

/-- The labels of an edge that is coCartesian over the base are `0`. -/
theorem label_eq_one_of_isCoCartesianEdge {e : (nerve Acted) _⦋1⦌}
    (he : IsCoCartesianEdge (toActing ≫ proj) e) (i : ℕ) : label e i = 1 := by
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨m, hm⟩ := exists_mul_eq_one f he
  have h : tail m i * tail f.2 i = 1 := (tail_mul m f.2 i).symm.trans
    ((congrArg (tail · i) hm).trans ((mul_one _).trans (segProd_one _ _)))
  exact Multiplicative.toAdd.injective (Nat.add_eq_zero_iff.1 (congrArg Multiplicative.toAdd h)).2

/-! ### The objects over `[0]` and `[1]` and their endomorphisms -/

/-- The object over `[0]`. -/
noncomputable def object : (tensoredUnderlying proj toActing : SSet.{0}) _⦋0⦌ :=
  ⟨nerveEquiv.symm (⟨op (DeltaN.of fun _ => ⦋0⦌)⟩ : Acted), by
    refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨𝟙 _, ?_⟩
    exact ComposableArrows.ext₀ rfl⟩

/-- The object that acts. -/
noncomputable def unit : (deltaUnderlying 1 proj : SSet.{0}) _⦋0⦌ :=
  ⟨nerveEquiv.symm ⟨op (DeltaN.of fun _ => ⦋1⦌)⟩, by
    refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨𝟙 _, ?_⟩
    exact ComposableArrows.ext₀ rfl⟩

/-- The endomorphism with label `k` of the object over `[0]`. -/
noncomputable def arrow (k : Multiplicative ℕ) : Edge object object := by
  refine Edge.mk ⟨(nerve.edgeMk (x := nerveEquiv object.1) (y := nerveEquiv object.1)
    (𝟙 _, (1, k))).edge, ?_⟩ (Subtype.ext ?_) (Subtype.ext ?_)
  · refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2
      ⟨SimplexCategory.const ⦋1⦌ ⦋0⦌ 0, ?_⟩
    exact ComposableArrows.ext₁ rfl rfl rfl
  · exact (nerve.edgeMk _).src_eq.trans (nerveEquiv.symm_apply_apply _)
  · exact (nerve.edgeMk _).tgt_eq.trans (nerveEquiv.symm_apply_apply _)

theorem label_arrow (k : Multiplicative ℕ) : label (arrow k).edge.1 0 = k :=
  (congrArg (· * k) (segProd_self _ _)).trans (one_mul k)

/-- The endomorphism with label `0` is the identity. -/
theorem arrow_one : arrow 1 = Edge.id object :=
  Edge.ext (Subtype.ext (congrArg Edge.edge (nerve.edgeMk_id (nerveEquiv object.1))))

/-- The vertex over `[1]`. -/
abbrev top : (nerve Acted) _⦋0⦌ :=
  nerveEquiv.symm (⟨op (DeltaN.of fun _ => ⦋1⦌)⟩ : Acted)

/-- It lies over the object that acts. -/
theorem top_over : toActing.app _ top = unit.1 :=
  ComposableArrows.ext₀ rfl

/-- The endomorphism of the vertex over `[1]` with `k` on the object that acts and `m` on the one
acted on. -/
noncomputable def topArrow (k m : Multiplicative ℕ) : Edge top top :=
  nerve.edgeMk ((𝟙 _, (fun _ => k, m)) : (⟨op (DeltaN.of fun _ => ⦋1⦌)⟩ : Acted) ⟶ _)

/-- With `0` on the object that acts it lies over the identity of that object. -/
theorem topArrow_over (m : Multiplicative ℕ) :
    toActing.app _ (topArrow 1 m).edge = (Edge.id unit.1).edge :=
  (nerveMap_app_mk₁ (mapFunctor _) _).trans (congrArg Edge.edge (nerve.edgeMk_id _))

/-- The first number of an edge of the acting category. -/
def first (e : (nerve Acting) _⦋1⦌) : Multiplicative ℕ :=
  segProd ((e : ComposableArrows _ 1).map' 0 1).2 0 1

/-- An edge over the identity of the object that acts has the same label at `0` and at `1`. -/
theorem label_zero_eq_one {x y : (nerve Acted) _⦋0⦌} {v : Edge x y}
    (hv : toActing.app _ v.edge = (Edge.id unit.1).edge) : label v.edge 0 = label v.edge 1 := by
  have h₁ : label v.edge 0 = first (toActing.app _ v.edge) * label v.edge 1 := tail_zero _
  have h₂ : first (Edge.id unit.1).edge = 1 :=
    (congrArg (first <| Edge.edge ·) (nerve.edgeMk_id _).symm).trans (segProd_one 0 1)
  rw [h₁, hv, h₂, one_mul]

/-! ### The maps to the object over `[0]` -/

/-- The edge with label `m` over the map `[0] → [1]` that leaves out `i`. -/
noncomputable def leg (i : Fin 2) (m : Multiplicative ℕ) : Edge top object.1 :=
  (nerve.edgeMk ((Quiver.Hom.op
    (show DeltaN.of.{0} (fun _ : Fin 1 => ⦋0⦌) ⟶ DeltaN.of fun _ => ⦋1⦌ from
      fun _ => SimplexCategory.δ i), (1, m)) : (⟨op (DeltaN.of fun _ => ⦋1⦌)⟩ : Acted) ⟶
      ⟨op (DeltaN.of fun _ => ⦋0⦌)⟩)).ofEq rfl rfl

/-- With label `0` it is coCartesian over that map. -/
theorem leg_spec (i : Fin 2) :
    (toActing ≫ proj).app _ (leg i 1).edge =
        (NDelta.edgeOf.{0} (SimplexCategory.δ (n := 0) i)).edge ∧
      IsCoCartesianEdge (toActing ≫ proj) (leg i 1).edge :=
  ⟨ComposableArrows.ext₁ rfl rfl rfl, isCoCartesianEdge_mk₁ _⟩

/-- An endomorphism of the object over `[0]` after a leg, -/
theorem nonempty_leg_arrow (i : Fin 2) (m : Multiplicative ℕ) : Nonempty (Edge.CompStruct (leg i 1)
    ((arrow m).map (tensoredUnderlying proj toActing).ι) (leg i m)) :=
  (nerve.nonempty_compStruct_iff _ _ _).2 (Prod.ext (Category.comp_id _)
    ((congrArg ((1, m) * ·) (actMap_pair _ 1)).trans (mul_one _)))

/-- one of the vertex over `[1]` before the leg that keeps the number acted on, -/
theorem nonempty_topArrow_leg_zero (k m : Multiplicative ℕ) :
    Nonempty (Edge.CompStruct (topArrow k m) (leg 0 1) (leg 0 m)) :=
  (nerve.nonempty_compStruct_iff _ _ _).2 (Prod.ext (Category.id_comp _)
    (Prod.ext (Subsingleton.elim _ _) ((one_mul _).trans
      ((congrArg (· * m) (segProd_self _ _)).trans (one_mul m)))))

/-- and before the one that adds up both numbers. -/
theorem nonempty_topArrow_leg_one {k m n : Multiplicative ℕ} (h : k * m = n) :
    Nonempty (Edge.CompStruct (topArrow k m) (leg 1 1) (leg 1 n)) :=
  (nerve.nonempty_compStruct_iff _ _ _).2 (Prod.ext (Category.id_comp _)
    (Prod.ext (Subsingleton.elim _ _) ((one_mul _).trans
      ((congrArg (· * m) (segProd_succ _ 0 Nat.one_pos)).trans h))))

/-- Labels add up when an edge over `[0]` follows. -/
theorem label_comp_underlying {x : (nerve Acted) _⦋0⦌}
    {y z : (tensoredUnderlying proj toActing : SSet.{0}) _⦋0⦌} {f : Edge x y.1} {g : Edge y z}
    {d : Edge x z.1}
    (h : Nonempty (Edge.CompStruct f (g.map (tensoredUnderlying proj toActing).ι) d)) :
    label d.edge 0 = label g.edge.1 0 * label f.edge 0 := by
  obtain ⟨s, hs⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 g.edge.2
  have h₁ : start ((toActing ≫ proj).app _ g.edge.1) = 0 := (congrArg start hs.symm).trans rfl
  exact (label_comp h).trans (congrArg (label g.edge.1 0 * label f.edge ·) h₁)

/-- A coCartesian edge over the map `[0] → [1]` that leaves out `i` picks out the label at its
value. -/
theorem label_comp_leg {x y z : (nerve Acted) _⦋0⦌} {f : Edge x y} {g : Edge y z} {d : Edge x z}
    (h : Nonempty (Edge.CompStruct f g d)) {i : Fin 2}
    (hg : (toActing ≫ proj).app _ g.edge =
        (NDelta.edgeOf.{0} (SimplexCategory.δ (n := 0) i)).edge ∧
      IsCoCartesianEdge (toActing ≫ proj) g.edge) :
    label d.edge 0 = label f.edge ((SimplexCategory.δ (n := 0) i).toOrderHom 0) := by
  rw [label_comp h, label_eq_one_of_isCoCartesianEdge hg.2, one_mul, hg.1]
  rfl

/-! ### Transformations of the identity functor -/

/-- The endomorphism with label `m` of each object, as a transformation of the identity functor. -/
def central (m : Multiplicative ℕ) : 𝟭 Acted ⟶ 𝟭 Acted where
  app X := (𝟙 _, (1, m))
  naturality X Y f := by
    have h (x : (Fin (Y.base.unop.shape 0).len → Multiplicative ℕ) × Multiplicative ℕ) :
        (1, m) * actMap OrderHom.id x = x * actMap (f.1.unop 0).toOrderHom (1, m) := by
      rw [actMap_id, actMap_pair, mul_comm]
    exact Prod.ext ((Category.comp_id f.1).trans (Category.id_comp f.1).symm) (h f.2)

/-- The transformation with label `m` of the identity functor of the category over `[0]`. -/
noncomputable def shift (m : Multiplicative ℕ) :
    (tensoredUnderlying proj toActing : SSet.{0}) ⊗ Δ[1] ⟶ tensoredUnderlying proj toActing :=
  Subcomplex.lift ((tensoredUnderlying proj toActing).ι ▷ Δ[1] ≫ nerveHomotopy (central m)) <|
    range_le_fibre _ _ _ <| by
      have h : nerveHomotopy (central m) ≫ toActing ≫ proj = fst _ _ ≫ toActing ≫ proj :=
        (nerveHomotopy_comp_nerveMap_eq_whiskerRight (central m) (π _)).trans
          (nerveHomotopy_id (π _))
      rw [Category.assoc, h, whiskerRight_fst_assoc, fibre_ι_comp, comp_const]

/-- With label `0` it is the identity. -/
theorem shift_one : shift 1 = fst _ _ := by
  rw [← cancel_mono (tensoredUnderlying proj toActing).ι, shift, Subcomplex.lift_ι]
  exact (congrArg (_ ≫ ·) (nerveHomotopy_id (𝟭 Acted))).trans (whiskerRight_fst _ _)

/-- Its components have label `m`. -/
theorem label_shift (m : Multiplicative ℕ)
    (z : (tensoredUnderlying proj toActing : SSet.{0}) _⦋0⦌) :
    label (yonedaEquiv (lift (const z) (𝟙 Δ[1]) ≫ shift m)).1 0 = m := by
  obtain ⟨x, hz⟩ := nerveEquiv.symm.surjective z.1
  have h := component_nerveHomotopy (central m) x
  rw [hz] at h
  exact (congrArg (label · 0) h).trans ((congrArg (· * m) (segProd_one _ _)).trans (one_mul m))

/-- Its component at the object over `[0]` is the endomorphism with label `m`. -/
theorem arrow_edge (m : Multiplicative ℕ) : (arrow m).edge =
    yonedaEquiv (lift (const object) (𝟙 Δ[1]) ≫ shift m) :=
  Subtype.ext (component_nerveHomotopy (central m) (nerveEquiv object.1)).symm

end SelfActionNat

end InfinityCat
