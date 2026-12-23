/-
The complex of finitely many singular simplices of a space.
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Order.Fin.Basic
import Mathlib.Topology.ContinuousMap.Basic

/-!
# The complex of finitely many singular simplices

Singular simplices of a space are glued along their common faces.  The result is a subspace of a
product of vector spaces, one for each singular simplex: the point with barycentric coordinates `t`
of the simplex `σ` has, at each face `σ ∘ φ` of `σ`, the coordinates of `t` on this face, multiplied
by their product.  So coordinates at a simplex are non-zero exactly in its interior and in the
interiors of the simplices of which it is a face.

## Main definitions

* `FurtherTheorems.StableTheory.Cell`: a singular simplex of any dimension.
* `FurtherTheorems.StableTheory.coord`: the coordinates of a point of a cell.
* `FurtherTheorems.StableTheory.realize`: the space of a finite set of cells.
* `FurtherTheorems.StableTheory.evaluate`: its map given by the cells.

## Main results

* `FurtherTheorems.StableTheory.coord_map`: the coordinates of a point of a face.
* `FurtherTheorems.StableTheory.apply_eq_of_coord_eq`: points with the same coordinates have the same
  image in the space.
* `FurtherTheorems.StableTheory.continuous_of_cells`: functions on the space of a finite set of cells
  are continuous if they are so on the cells.
-/

open Set Function Topology

noncomputable section

namespace FurtherTheorems.StableTheory

variable {X : Type} [TopologicalSpace X]

/-- A singular simplex of any dimension. -/
abbrev Cell (X : Type) [TopologicalSpace X] :=
  Σ k : ℕ, C(stdSimplex ℝ (Fin (k + 1)), X)

/-- The singular simplex `σ` after a map of the vertices. -/
def face {j k : ℕ} (σ : C(stdSimplex ℝ (Fin (k + 1)), X)) (φ : Fin (j + 1) → Fin (k + 1)) :
    C(stdSimplex ℝ (Fin (j + 1)), X) :=
  σ.comp ⟨stdSimplex.map φ, stdSimplex.continuous_map φ⟩

/-- The product of the spaces of coordinates of all singular simplices. -/
abbrev CoordSpace (X : Type) [TopologicalSpace X] :=
  (τ : Cell X) → Fin (τ.1 + 1) → ℝ

open Classical in
/-- The coordinates of the point `t` of the cell `σ`. -/
def coord {k : ℕ} (σ : C(stdSimplex ℝ (Fin (k + 1)), X)) (t : stdSimplex ℝ (Fin (k + 1))) :
    CoordSpace X := fun τ i =>
  ∑ φ : Fin (τ.1 + 1) → Fin (k + 1),
    if StrictMono φ ∧ face σ φ = τ.2 then (∏ l, t (φ l)) * t (φ i) else 0

/-- The coordinates depend continuously on the point. -/
theorem continuous_coord {k : ℕ} (σ : C(stdSimplex ℝ (Fin (k + 1)), X)) :
    Continuous (coord σ) := by
  classical
  have h : ∀ i : Fin (k + 1), Continuous fun t : stdSimplex ℝ (Fin (k + 1)) => t i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  refine continuous_pi fun τ => continuous_pi fun i => continuous_finsetSum _ fun φ _ => ?_
  by_cases hφ : StrictMono φ ∧ face σ φ = τ.2
  · simp only [if_pos hφ]
    exact (continuous_finsetProd _ fun l _ => h (φ l)).mul (h (φ i))
  · simp only [if_neg hφ]
    exact continuous_const

/-- The coordinates of the image of a point under an injective map of the vertices. -/
theorem map_apply_of_injective {j k : ℕ} {φ : Fin (j + 1) → Fin (k + 1)} (hφ : Injective φ)
    (t : stdSimplex ℝ (Fin (j + 1))) (i : Fin (j + 1)) : stdSimplex.map φ t (φ i) = t i := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    Finset.sum_eq_single i (fun l hl hli => absurd (hφ (Finset.mem_filter.1 hl).2) hli)
      fun h => (h (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)).elim]

/-- The coordinates of the image of a point vanish off the image of the vertices. -/
theorem map_apply_of_notMem {j k : ℕ} {φ : Fin (j + 1) → Fin (k + 1)}
    (t : stdSimplex ℝ (Fin (j + 1))) {i : Fin (k + 1)} (hi : i ∉ range φ) :
    stdSimplex.map φ t i = 0 := by
  classical
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun l hl => absurd ⟨l, (Finset.mem_filter.1 hl).2⟩ hi

/-- A face of a face is a face. -/
theorem face_face {i j k : ℕ} (σ : C(stdSimplex ℝ (Fin (k + 1)), X)) (φ : Fin (j + 1) → Fin (k + 1))
    (ψ : Fin (i + 1) → Fin (j + 1)) : face (face σ φ) ψ = face σ (φ ∘ ψ) :=
  ContinuousMap.ext fun t => congrArg σ (stdSimplex.map_comp_apply ψ φ t)

/-- **The coordinates of a point of a face.** -/
theorem coord_map {j k : ℕ} (σ : C(stdSimplex ℝ (Fin (k + 1)), X)) {φ : Fin (j + 1) → Fin (k + 1)}
    (hφ : StrictMono φ) (t : stdSimplex ℝ (Fin (j + 1))) :
    coord σ (stdSimplex.map φ t) = coord (face σ φ) t := by
  classical
  funext τ i
  refine (Finset.sum_of_injOn (fun ψ => φ ∘ ψ) (fun ψ _ ψ' _ h => funext fun l =>
    hφ.injective (congrFun h l)) (fun _ _ => Finset.mem_univ _) (fun ψ _ hψ => ?_)
    fun ψ _ => ?_).symm
  · by_cases h : StrictMono ψ ∧ face σ ψ = τ.2
    swap
    · exact if_neg h
    obtain ⟨l, hl⟩ : ∃ l, ψ l ∉ range φ := by
      by_contra! hall
      choose χ hχ using hall
      exact hψ ⟨χ, Finset.mem_coe.2 (Finset.mem_univ χ), funext hχ⟩
    rw [if_pos h, Finset.prod_eq_zero (f := fun l => stdSimplex.map φ t (ψ l)) (Finset.mem_univ l)
      (map_apply_of_notMem t hl), zero_mul]
  · have h1 : StrictMono (φ ∘ ψ) ↔ StrictMono ψ :=
      ⟨fun h a b hab => hφ.lt_iff_lt.1 (h hab), fun h => hφ.comp h⟩
    simp only [h1, face_face, comp_apply, map_apply_of_injective hφ.injective]

/-- A strictly increasing map of the vertices of a simplex to themselves is the identity. -/
theorem eq_id_of_strictMono {k : ℕ} {φ : Fin (k + 1) → Fin (k + 1)} (hφ : StrictMono φ) :
    φ = id := by
  have h := Subsingleton.elim (hφ.orderIsoOfSurjective φ (Finite.injective_iff_surjective.1
    hφ.injective)) (OrderIso.refl _)
  exact congrArg (fun e : Fin (k + 1) ≃o Fin (k + 1) => (e : Fin (k + 1) → Fin (k + 1))) h

/-- The identity of the vertices gives the simplex itself. -/
theorem face_id {k : ℕ} (σ : C(stdSimplex ℝ (Fin (k + 1)), X)) : face σ id = σ :=
  ContinuousMap.ext fun t => congrArg σ (stdSimplex.map_id_apply t)

/-- The coordinates of a point of a cell at this cell. -/
theorem coord_self {k : ℕ} (σ : C(stdSimplex ℝ (Fin (k + 1)), X)) (t : stdSimplex ℝ (Fin (k + 1)))
    (i : Fin (k + 1)) : coord σ t ⟨k, σ⟩ i = (∏ l, t l) * t i := by
  classical
  refine (Finset.sum_eq_single id (fun φ _ hφ => if_neg fun h => hφ (eq_id_of_strictMono h.1))
    fun h => (h (Finset.mem_univ _)).elim).trans ?_
  exact if_pos ⟨strictMono_id, face_id σ⟩

/-- A simplex at which a point of a cell has non-zero coordinates is a face of the cell. -/
theorem exists_face_of_coord_ne_zero {k : ℕ} {σ : C(stdSimplex ℝ (Fin (k + 1)), X)}
    {t : stdSimplex ℝ (Fin (k + 1))} {τ : Cell X} (h : coord σ t τ ≠ 0) :
    ∃ φ : Fin (τ.1 + 1) → Fin (k + 1), StrictMono φ ∧ face σ φ = τ.2 := by
  classical
  by_contra! hall
  exact h (funext fun i => Finset.sum_eq_zero fun φ _ => if_neg fun h => hall φ h.1 h.2)

/-- Every point of a simplex is in the interior of a face. -/
theorem exists_map_eq {k : ℕ} (t : stdSimplex ℝ (Fin (k + 1))) :
    ∃ (j : ℕ) (φ : Fin (j + 1) → Fin (k + 1)) (s : stdSimplex ℝ (Fin (j + 1))),
      StrictMono φ ∧ (∀ i, s i ≠ 0) ∧ stdSimplex.map φ s = t := by
  classical
  let S : Finset (Fin (k + 1)) := Finset.univ.filter fun i => t i ≠ 0
  have hS : ∀ i, i ∈ S ↔ t i ≠ 0 := by simp [S]
  have hne : S.Nonempty := by
    by_contra hS0
    have h0 : ∑ i, t i = 0 := Finset.sum_eq_zero fun i _ =>
      not_not.1 fun h => hS0 ⟨i, (hS i).2 h⟩
    rw [stdSimplex.sum_eq_one] at h0
    exact one_ne_zero h0
  obtain ⟨j, hj⟩ : ∃ j, S.card = j + 1 := ⟨S.card - 1, (Nat.sub_add_cancel hne.card_pos).symm⟩
  let φ : Fin (j + 1) ↪o Fin (k + 1) := S.orderEmbOfFin hj
  have hφ : range φ = S := S.range_orderEmbOfFin hj
  have hsum : ∑ i, t (φ i) = 1 := by
    rw [← stdSimplex.sum_eq_one t]
    exact Finset.sum_of_injOn φ φ.injective.injOn (fun _ _ => Finset.mem_univ _)
      (fun i _ hi => not_not.1 fun h => hi (by
        rw [Finset.coe_univ, image_univ, hφ]
        exact (hS i).2 h)) fun _ _ => rfl
  refine ⟨j, φ, ⟨fun i => t (φ i), fun i => t.2.1 _, hsum⟩, φ.strictMono, fun i =>
    (hS _).1 (S.orderEmbOfFin_mem hj i), ?_⟩
  ext i
  by_cases hi : i ∈ range φ
  · obtain ⟨l, rfl⟩ := hi
    exact map_apply_of_injective φ.injective _ l
  · rw [map_apply_of_notMem _ hi]
    exact (not_not.1 fun h => hi (hφ ▸ (hS i).2 (Ne.symm h)))

/-- The coordinates at the cell itself of an interior point do not vanish. -/
theorem coord_self_ne_zero {k : ℕ} (σ : C(stdSimplex ℝ (Fin (k + 1)), X))
    {t : stdSimplex ℝ (Fin (k + 1))} (ht : ∀ i, t i ≠ 0) : coord σ t ⟨k, σ⟩ ≠ 0 := fun h =>
  mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ht i) (ht 0)
    ((coord_self σ t 0).symm.trans (congrFun h 0))

/-- A point of a cell with coordinate zero at the cell itself is in the boundary. -/
theorem exists_eq_zero_of_coord_self {k : ℕ} {σ : C(stdSimplex ℝ (Fin (k + 1)), X)}
    {t : stdSimplex ℝ (Fin (k + 1))} (h : coord σ t ⟨k, σ⟩ = 0) : ∃ i, t i = 0 := by
  by_contra! h0
  exact coord_self_ne_zero σ h0 h

/-- The sum of the coordinates at the cell itself is the product of the barycentric coordinates. -/
theorem sum_coord_self {k : ℕ} (σ : C(stdSimplex ℝ (Fin (k + 1)), X))
    (t : stdSimplex ℝ (Fin (k + 1))) : ∑ i : Fin (k + 1), coord σ t ⟨k, σ⟩ i = ∏ l, t l := by
  simp_rw [coord_self, ← Finset.mul_sum]
  rw [stdSimplex.sum_eq_one, mul_one]

/-- A point of the boundary of a cell has coordinate zero at the cell itself. -/
theorem coord_self_eq_zero {k : ℕ} {σ : C(stdSimplex ℝ (Fin (k + 1)), X)}
    {t : stdSimplex ℝ (Fin (k + 1))} {i : Fin (k + 1)} (h : t i = 0) : coord σ t ⟨k, σ⟩ = 0 :=
  funext fun l => (coord_self σ t l).trans (by
    rw [Finset.prod_eq_zero (Finset.mem_univ i) h, zero_mul]
    rfl)

/-- An interior point of a cell is determined by its coordinates. -/
theorem eq_of_coord_eq {k : ℕ} {σ : C(stdSimplex ℝ (Fin (k + 1)), X)}
    {t t' : stdSimplex ℝ (Fin (k + 1))} (ht : ∀ i, t i ≠ 0) (h : coord σ t = coord σ t') :
    t = t' := by
  have h1 : ∏ l, t l = ∏ l, t' l := by rw [← sum_coord_self σ t, h, sum_coord_self]
  ext i
  have h2 := congrFun (congrFun h ⟨k, σ⟩) i
  rw [coord_self, coord_self, ← h1] at h2
  exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ => ht i) h2

/-- Interior points of cells of the same dimension with the same coordinates are equal. -/
theorem eq_and_eq_of_coord_eq {k : ℕ} {σ σ' : C(stdSimplex ℝ (Fin (k + 1)), X)}
    {t t' : stdSimplex ℝ (Fin (k + 1))} (ht : ∀ i, t i ≠ 0) (h : coord σ t = coord σ' t') :
    σ = σ' ∧ t = t' := by
  obtain ⟨ψ, hψ, hψ'⟩ := exists_face_of_coord_ne_zero (h ▸ coord_self_ne_zero σ ht)
  rw [eq_id_of_strictMono hψ, face_id] at hψ'
  obtain rfl : σ' = σ := hψ'
  exact ⟨rfl, eq_of_coord_eq ht h⟩

/-- **Points of cells with the same coordinates have the same image.** -/
theorem apply_eq_of_coord_eq {k k' : ℕ} {σ : C(stdSimplex ℝ (Fin (k + 1)), X)}
    {σ' : C(stdSimplex ℝ (Fin (k' + 1)), X)} {t : stdSimplex ℝ (Fin (k + 1))}
    {t' : stdSimplex ℝ (Fin (k' + 1))} (h : coord σ t = coord σ' t') : σ t = σ' t' := by
  obtain ⟨j, φ, s, hφ, hs, rfl⟩ := exists_map_eq t
  obtain ⟨j', φ', s', hφ', hs', rfl⟩ := exists_map_eq t'
  rw [coord_map σ hφ, coord_map σ' hφ'] at h
  obtain ⟨ψ, hψ, -⟩ := exists_face_of_coord_ne_zero (h ▸ coord_self_ne_zero (face σ φ) hs)
  obtain ⟨χ, hχ, -⟩ := exists_face_of_coord_ne_zero
    (h.symm ▸ coord_self_ne_zero (face σ' φ') hs')
  have h1 := Fintype.card_le_of_injective ψ hψ.injective
  have h2 := Fintype.card_le_of_injective χ hχ.injective
  simp only [Fintype.card_fin] at h1 h2
  obtain rfl : j = j' := by omega
  obtain ⟨h3, h4⟩ := eq_and_eq_of_coord_eq hs h
  show face σ φ s = face σ' φ' s'
  rw [h3, h4]

/-- The space of a finite set of cells. -/
def realize (S : Finset (Cell X)) : Set (CoordSpace X) :=
  ⋃ τ ∈ S, range (coord τ.2)

/-- The points of the cells are in the space. -/
theorem coord_mem_realize {S : Finset (Cell X)} {k : ℕ} {σ : C(stdSimplex ℝ (Fin (k + 1)), X)}
    (h : (⟨k, σ⟩ : Cell X) ∈ S) (t : stdSimplex ℝ (Fin (k + 1))) : coord σ t ∈ realize S :=
  mem_iUnion₂.2 ⟨⟨k, σ⟩, h, t, rfl⟩

/-- The points of the space are points of cells. -/
theorem mem_realize {S : Finset (Cell X)} {y : CoordSpace X} :
    y ∈ realize S ↔ ∃ τ ∈ S, ∃ t, coord τ.2 t = y := by
  simp [realize]

/-- The space of a finite set of cells is compact. -/
theorem isCompact_realize (S : Finset (Cell X)) : IsCompact (realize S) :=
  S.isCompact_biUnion fun τ _ => isCompact_range (continuous_coord τ.2)

/-- **Functions on the space of a finite set of cells are continuous if they are so on the cells**,
also with parameters in a compact space. -/
theorem continuous_of_cells {Z A : Type*} [TopologicalSpace Z] [TopologicalSpace A]
    [CompactSpace A] [T2Space A] {S : Finset (Cell X)} {F : A × realize S → Z}
    (hF : ∀ (τ : Cell X) (hτ : τ ∈ S), Continuous fun p : A × stdSimplex ℝ (Fin (τ.1 + 1)) =>
      F (p.1, ⟨coord τ.2 p.2, coord_mem_realize hτ p.2⟩)) : Continuous F := by
  refine continuous_iff_isClosed.2 fun K hK => ?_
  let e : ∀ τ : S, A × stdSimplex ℝ (Fin (τ.1.1 + 1)) → A × realize S := fun τ p =>
    (p.1, ⟨coord τ.1.2 p.2, coord_mem_realize τ.2 p.2⟩)
  have he : ∀ τ, Continuous (e τ) := fun τ =>
    continuous_fst.prodMk (((continuous_coord τ.1.2).comp continuous_snd).subtype_mk _)
  have h : F ⁻¹' K = ⋃ τ, e τ '' (F ∘ e τ ⁻¹' K) := by
    ext ⟨a, y, hy⟩
    constructor
    · intro h
      obtain ⟨τ, hτ, t, rfl⟩ := mem_realize.1 hy
      exact mem_iUnion.2 ⟨⟨τ, hτ⟩, (a, t), h, rfl⟩
    · intro h
      obtain ⟨τ, p, hp, hpe⟩ := mem_iUnion.1 h
      exact hpe ▸ hp
  rw [h]
  exact isClosed_iUnion_of_finite fun τ =>
    ((hK.preimage (hF τ.1 τ.2)).isCompact.image (he τ)).isClosed

/-- The map of the space of a finite set of cells given by the cells. -/
def evaluate (S : Finset (Cell X)) : C(realize S, X) where
  toFun y := (mem_realize.1 y.2).choose.2 (mem_realize.1 y.2).choose_spec.2.choose
  continuous_toFun := by
    have h : Continuous fun p : Unit × realize S =>
        (mem_realize.1 p.2.2).choose.2 (mem_realize.1 p.2.2).choose_spec.2.choose :=
      continuous_of_cells fun τ hτ => (τ.2.continuous.comp continuous_snd).congr fun p =>
        (apply_eq_of_coord_eq
          (mem_realize.1 (coord_mem_realize hτ p.2)).choose_spec.2.choose_spec).symm
    exact h.comp (Continuous.prodMk_right ())

/-- The map is that of the cells. -/
theorem evaluate_eq {S : Finset (Cell X)} {k : ℕ} {σ : C(stdSimplex ℝ (Fin (k + 1)), X)}
    {t : stdSimplex ℝ (Fin (k + 1))} {y : realize S} (h : coord σ t = y) :
    evaluate S y = σ t :=
  apply_eq_of_coord_eq ((mem_realize.1 y.2).choose_spec.2.choose_spec.trans h.symm)

end FurtherTheorems.StableTheory
