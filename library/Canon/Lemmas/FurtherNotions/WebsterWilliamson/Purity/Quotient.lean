import Canon.Lemmas.FurtherNotions.WebsterWilliamson.DiagramRetract

/-!
# The coordinates of the points of the space of a diagram

The coordinates of a point of the space of a diagram are determined by the point and by their
vectors: these choose a vector on the line of each edge. So the space of coordinates is a fibrewise
retract over the space of the diagram, and inverse images of sheaves along the quotient map commute
with sections supported in closed subsets.

## Main statements

* `FurtherNotions.WebsterWilliamson.isFibrewiseRetract_mk`
* `FurtherNotions.WebsterWilliamson.preservesLocal_mk`
-/

universe v v'

open scoped lp InnerProductSpace
open CategoryTheory Soergel Topology WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

variable (w) in
/-- The first level of the edge of a strand that meets a given level. -/
def edgeStart (q : Fin n) : Fin (w.length + 1) → Fin (w.length + 1) :=
  Fin.induction 0 fun a b ↦ if q = lo n (w.get a).1 ∨ q = hi n (w.get a).1 then a.succ else b

/-- After a letter new edges begin on its two strands, and the other edges go on. -/
theorem edgeStart_succ (a : Fin w.length) (q : Fin n) : edgeStart w q a.succ =
    if q = lo n (w.get a).1 ∨ q = hi n (w.get a).1 then a.succ else edgeStart w q a.castSucc :=
  Fin.induction_succ ..

/-- The number of an edge is that on its first level. -/
theorem apply_edgeStart (t : edgeGroup w) (a : Fin (w.length + 1)) (q : Fin n) :
    t.1 (edgeStart w q a) q = t.1 a q := by
  induction a using Fin.induction with
  | zero => rfl
  | succ a ih =>
    rw [edgeStart_succ]
    split_ifs with h
    · rfl
    · rw [not_or] at h
      exact ih.trans (t.2 a q h.1 h.2)

/-- Numbers on the strands of all levels give numbers on the edges, by their first levels. -/
def edgeNumbers (s : Fin (w.length + 1) → Fin n → ℂˣ) : edgeGroup w :=
  ⟨fun a q ↦ s (edgeStart w q a) q, fun a q h h' ↦
    congrArg (s · q) ((edgeStart_succ a q).trans (if_neg (not_or.2 ⟨h, h'⟩))).symm⟩

/-- The number that takes a vector to the projection of another one to its line, if this is not
zero. -/
def ratio (u v : ℓ²(ℕ, ℂ)) : ℂˣ :=
  if h : ⟪u, v⟫_ℂ = 0 then 1 else
    Units.mk0 (⟪u, v⟫_ℂ / (‖u‖ : ℂ) ^ 2) (div_ne_zero h (pow_ne_zero 2 (by
      rw [Complex.ofReal_ne_zero, norm_ne_zero_iff]
      rintro rfl
      exact h (inner_zero_left v))))

/-- If two vectors are not orthogonal, their ratio is the inner product divided by the square of the
norm of the first one. -/
theorem coe_ratio {u v : ℓ²(ℕ, ℂ)} (h : ⟪u, v⟫_ℂ ≠ 0) :
    (ratio u v : ℂ) = ⟪u, v⟫_ℂ / (‖u‖ : ℂ) ^ 2 := by
  rw [ratio, dif_neg h, Units.val_mk0]

/-- The ratio of a vector that is not zero to itself is one. -/
theorem ratio_self {u : ℓ²(ℕ, ℂ)} (hu : u ≠ 0) : ratio u u = 1 := by
  refine Units.ext ((coe_ratio (inner_self_ne_zero.2 hu)).trans ?_)
  rw [inner_self_eq_norm_sq_to_K]
  exact div_self (pow_ne_zero 2 (by simpa using hu))

/-- Multiplying the first vector by a number divides the ratio by this number. -/
theorem ratio_smul (c : ℂˣ) {u v : ℓ²(ℕ, ℂ)} (h : ⟪u, v⟫_ℂ ≠ 0) :
    ratio ((c : ℂ) • u) v = ratio u v / c := by
  have hc : (starRingEnd ℂ) (c : ℂ) ≠ 0 := by simp
  have h' : ⟪(c : ℂ) • u, v⟫_ℂ ≠ 0 := by
    rw [inner_smul_left]
    exact mul_ne_zero hc h
  refine Units.ext ?_
  rw [Units.val_div_eq_div_val, coe_ratio h, coe_ratio h', inner_smul_left, norm_smul,
    Complex.ofReal_mul, mul_pow, ← Complex.mul_conj']
  field_simp

/-- The point of the orbit whose vectors are the projections of given vectors. -/
def project (p : DiagramPoint w × (Fin (w.length + 1) → Fin n → ℓ²(ℕ, ℂ))) : DiagramPoint w :=
  edgeNumbers (fun a q ↦ ratio (p.1.2 a q).1 (p.2 a q)) • p.1

variable (w) in
/-- The coordinates and vectors for which no projection is zero. -/
def visible : Set (DiagramPoint w × (Fin (w.length + 1) → Fin n → ℓ²(ℕ, ℂ))) :=
  {p | ∀ a q, ⟪(p.1.2 a q).1, p.2 a q⟫_ℂ ≠ 0}

/-- The projected point depends on the orbit of the coordinates alone. -/
theorem project_smul (t : edgeGroup w) {x : DiagramPoint w}
    {v : Fin (w.length + 1) → Fin n → ℓ²(ℕ, ℂ)} (h : (x, v) ∈ visible w) :
    project (t • x, v) = project (x, v) := by
  have ht : edgeNumbers (fun a q ↦ ratio ((t • x).2 a q).1 (v a q)) * t =
      edgeNumbers fun a q ↦ ratio (x.2 a q).1 (v a q) := by
    refine Subtype.ext (funext fun a ↦ funext fun q ↦ ?_)
    change ratio ((t.1 _ q : ℂ) • (x.2 _ q).1) (v _ q) * t.1 a q = ratio (x.2 _ q).1 (v _ q)
    rw [ratio_smul _ (h _ q), apply_edgeStart, div_mul_cancel]
  exact (smul_smul ..).trans (congrArg (· • x) ht)

/-- The inner products of the vectors of a point with given vectors are continuous. -/
theorem continuous_inner_vector (a : Fin (w.length + 1)) (q : Fin n) :
    Continuous fun p : DiagramPoint w × (Fin (w.length + 1) → Fin n → ℓ²(ℕ, ℂ)) ↦
      ⟪(p.1.2 a q).1, p.2 a q⟫_ℂ :=
  ((DiagramPoint.continuous_vector a q).comp continuous_fst).inner (by fun_prop)

/-- The set where no projection is zero is open. -/
theorem isOpen_visible : IsOpen (visible w) := by
  simp_rw [visible, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun a ↦ isOpen_iInter_of_finite fun q ↦
    isOpen_ne_fun (continuous_inner_vector a q) continuous_const

/-- Where no projection is zero, the projected point depends continuously on coordinates and
vectors. -/
theorem continuousOn_project : ContinuousOn project (visible w) := by
  have h : ContinuousOn (fun p : DiagramPoint w × (Fin (w.length + 1) → Fin n → ℓ²(ℕ, ℂ)) ↦
      edgeNumbers fun a q ↦ ratio (p.1.2 a q).1 (p.2 a q)) (visible w) := by
    refine IsInducing.subtypeVal.continuousOn_iff.2 (continuousOn_pi.2 fun a ↦
      continuousOn_pi.2 fun q ↦ Units.isEmbedding_val₀.isInducing.continuousOn_iff.2 ?_)
    refine ContinuousOn.congr ?_ fun p hp ↦ coe_ratio (hp (edgeStart w q a) q)
    exact ((continuous_inner_vector _ q).div ((Complex.continuous_ofReal.comp
      ((DiagramPoint.continuous_vector _ q).comp continuous_fst).norm).pow 2) fun p ↦
        pow_ne_zero 2 (by simpa using (p.1.2 _ q).2)).continuousOn
  exact h.smul continuous_fst.continuousOn

variable (w) in
/-- The space of coordinates is a fibrewise retract over the space of the diagram. -/
theorem isFibrewiseRetract_mk :
    IsFibrewiseRetract (DiagramSpace.mk : C(DiagramPoint w, DiagramSpace w)) := by
  refine .of_quotient (p := DiagramSpace.mk) (q := .id _) DiagramSpace.isOpenQuotientMap_mk
    .id DiagramSpace.mk (r := project) (i := ⟨fun x a q ↦ (x.2 a q).1, continuous_pi fun a ↦
      continuous_pi fun q ↦ DiagramPoint.continuous_vector a q⟩) isOpen_visible
      continuousOn_project (fun _ _ h ↦ congrArg _ h) ?_ ?_ ?_
  · intro x y v h hx
    obtain ⟨t, rfl⟩ := MulAction.orbitRel_apply.1 (Quotient.exact h)
    have hy : (y, v) ∈ visible w := fun a q hy ↦ hx a q ((inner_smul_left ..).trans
      ((congrArg _ hy).trans (mul_zero _)))
    exact ⟨hy, project_smul t hy⟩
  · exact fun _ _ ↦ DiagramSpace.mk_smul _ _
  · refine fun x ↦ ⟨x, rfl, fun a q ↦ inner_self_ne_zero.2 (x.2 a q).2, ?_⟩
    refine (congrArg (· • x) (Subtype.ext (funext fun a ↦ funext fun q ↦ ?_))).trans (one_smul _ x)
    exact ratio_self (x.2 _ q).2

/-- Inverse images along the map from the coordinates to the space of the diagram commute with
sections supported in closed subsets. -/
theorem preservesLocal_mk {R : Type} [Ring R]
    [∀ X : TopCat.{0}, HasDerivedCategory.{v} (TopCat.Sheaf (ModuleCat.{0} R) X)]
    [HasDerivedCategory.{v'} (ModuleCat.{0} R)] :
    PreservesLocal R (TopCat.ofHom (DiagramSpace.mk (w := w))) :=
  (isFibrewiseRetract_mk w).preservesLocal

end FurtherNotions.WebsterWilliamson
