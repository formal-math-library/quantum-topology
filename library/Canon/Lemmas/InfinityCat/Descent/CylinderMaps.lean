import Canon.AlgebraicTopology.Quasicategory.MappingSpace
import Canon.Lemmas.InfinityCat.Descent.IntervalCylinder
import Canon.Lemmas.InfinityCat.Descent.IntervalExtension

/-!
# The maps of the cylinders of right ends

The cylinders of the right ends of intervals are functorial in the simplex, by extending a map
with the new bottom vertex.  Each contains the subdivided simplex, at the intervals away from the
new vertex, and the simplex, at the intervals from it, and a homotopy joins an interval to the
one from the new vertex with the same right end.

A simplex of a cylinder is given by a map `f` with nonzero last values.  It is the image, under
the map of the nonzero values of `f`, of a simplex that depends only on the zeros of `f`; so a
family of maps on cylinders that is natural in the simplices is determined by the nonzero values.

## Main definitions and results

* `SimplexCategory.squash`, `SimplexCategory.generic`, `SimplexCategory.generic_comp_squash`.
* `SSet.Intervals.cylinderMap`, `SSet.Intervals.cylinderEnd`.
* `SSet.Intervals.bandIncl`, `SSet.Intervals.targetIncl`, `SSet.Intervals.cylinderHomotopy`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SimplexCategory

variable {m m' n : SimplexCategory} {k : ℕ}

/-- A map to `⦋k + 1⦌` is not zero at the last vertex. -/
def EndsNonzero (f : m ⟶ ⦋k + 1⦌) : Prop := f.toOrderHom (Fin.last m.len) ≠ 0

/-- The first vertex with a nonzero value. -/
def firstNonzero (f : m ⟶ ⦋k + 1⦌) (hf : EndsNonzero f) : Fin (m.len + 1) :=
  (Finset.univ.filter fun p => f.toOrderHom p ≠ 0).min'
    ⟨Fin.last m.len, Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩⟩

theorem apply_max_firstNonzero_ne_zero (f : m ⟶ ⦋k + 1⦌) (hf : EndsNonzero f) (p) :
    f.toOrderHom (max p (firstNonzero f hf)) ≠ 0 := fun h =>
  (Finset.mem_filter.1 (Finset.min'_mem _ _ : firstNonzero f hf ∈ _)).2
    (le_antisymm ((f.toOrderHom.monotone (le_max_right p _)).trans h.le) (Fin.zero_le _))

theorem firstNonzero_le {f : m ⟶ ⦋k + 1⦌} (hf : EndsNonzero f) {p : Fin (m.len + 1)}
    (hp : f.toOrderHom p ≠ 0) : firstNonzero f hf ≤ p :=
  Finset.min'_le _ p (by simpa using hp)

/-- The nonzero values of a map to `⦋k + 1⦌`, continued constantly downwards. -/
def squash (f : m ⟶ ⦋k + 1⦌) (hf : EndsNonzero f) : m ⟶ ⦋k⦌ :=
  Hom.mk ⟨fun p => (f.toOrderHom (max p (firstNonzero f hf))).pred
      (apply_max_firstNonzero_ne_zero f hf p),
    fun _ _ h => Fin.pred_le_pred_iff.2 (f.toOrderHom.monotone (max_le_max_right _ h))⟩

theorem squash_apply (f : m ⟶ ⦋k + 1⦌) (hf : EndsNonzero f) (p : Fin (m.len + 1)) :
    ((squash f hf).toOrderHom p).succ = f.toOrderHom (max p (firstNonzero f hf)) :=
  Fin.succ_pred _ (apply_max_firstNonzero_ne_zero f hf p)

/-- The simplex that has the zeros of `f` and no other identifications. -/
def generic (f : m ⟶ ⦋k + 1⦌) : m ⟶ addBottom.obj m :=
  Hom.mk ⟨fun p => if f.toOrderHom p = 0 then 0 else p.succ, fun p q h => by
    change (if f.toOrderHom p = 0 then 0 else p.succ) ≤ if f.toOrderHom q = 0 then 0 else q.succ
    by_cases hp : f.toOrderHom p = 0
    · rw [if_pos hp]
      exact Fin.zero_le _
    · rw [if_neg hp, if_neg fun hq =>
        hp (le_antisymm ((f.toOrderHom.monotone h).trans hq.le) (Fin.zero_le _))]
      exact Fin.succ_le_succ_iff.2 h⟩

theorem generic_apply (f : m ⟶ ⦋k + 1⦌) (p : Fin (m.len + 1)) :
    (generic f).toOrderHom p = if f.toOrderHom p = 0 then 0 else p.succ :=
  rfl

theorem generic_eq_zero_iff (f : m ⟶ ⦋k + 1⦌) (p : Fin (m.len + 1)) :
    (generic f).toOrderHom p = 0 ↔ f.toOrderHom p = 0 := by
  rw [generic_apply]
  by_cases h : f.toOrderHom p = 0
  · rw [if_pos h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [if_neg h]
    exact ⟨fun h' => absurd h' (Fin.succ_ne_zero _), fun h' => absurd h' h⟩

/-- A map is the image of its generic simplex under its nonzero values. -/
theorem generic_comp_squash (f : m ⟶ ⦋k + 1⦌) (hf : EndsNonzero f) :
    generic f ≫ addBottom.map (squash f hf) = f := by
  ext p : 3
  change (addBottom.map (squash f hf)).toOrderHom ((generic f).toOrderHom p) = f.toOrderHom p
  rw [generic_apply]
  split_ifs with h
  · exact (addBottom_map_apply_zero _).trans h.symm
  · rw [addBottom_map_apply_succ]
    exact (squash_apply f hf p).trans
      (congrArg f.toOrderHom (max_eq_left (firstNonzero_le hf h)))

theorem addBottom_map_eq_zero_iff {l : ℕ} (θ : ⦋l⦌ ⟶ ⦋k⦌) (i : Fin (l + 2)) :
    (addBottom.map θ).toOrderHom i = 0 ↔ i = 0 := by
  induction i using Fin.cases with
  | zero => exact ⟨fun _ => rfl, fun _ => addBottom_map_apply_zero θ⟩
  | succ i =>
    rw [addBottom_map_apply_succ]
    exact ⟨fun h => absurd h (Fin.succ_ne_zero _), fun h => absurd h (Fin.succ_ne_zero _)⟩

theorem generic_comp_addBottom {l : ℕ} (f : m ⟶ ⦋l + 1⦌) (θ : ⦋l⦌ ⟶ ⦋k⦌) :
    generic (k := k) (f ≫ addBottom.map θ) = generic f := by
  ext p : 3
  rw [generic_apply, generic_apply]
  exact if_congr (addBottom_map_eq_zero_iff θ _) rfl rfl

theorem EndsNonzero.comp {l : ℕ} {f : m ⟶ ⦋l + 1⦌} (hf : EndsNonzero f) (θ : ⦋l⦌ ⟶ ⦋k⦌) :
    EndsNonzero (k := k) (f ≫ addBottom.map θ) :=
  fun h => hf ((addBottom_map_eq_zero_iff θ _).1 h)

theorem squash_comp {l : ℕ} (f : m ⟶ ⦋l + 1⦌) (hf : EndsNonzero f) (θ : ⦋l⦌ ⟶ ⦋k⦌) :
    squash (f ≫ addBottom.map θ) (hf.comp θ) = squash f hf ≫ θ := by
  have hc : firstNonzero (f ≫ addBottom.map θ) (hf.comp θ) = firstNonzero f hf := by
    refine le_antisymm (firstNonzero_le _ fun h => ?_) (firstNonzero_le _ fun h => ?_)
    · exact apply_max_firstNonzero_ne_zero f hf (firstNonzero f hf)
        (by rw [max_self]; exact (addBottom_map_eq_zero_iff θ _).1 h)
    · exact apply_max_firstNonzero_ne_zero (f ≫ addBottom.map θ) (hf.comp θ)
        (firstNonzero (f ≫ addBottom.map θ) (hf.comp θ))
        (by rw [max_self]; exact (addBottom_map_eq_zero_iff θ _).2 h)
  ext p : 3
  refine Fin.succ_injective _ ?_
  refine (squash_apply (f ≫ addBottom.map θ) (hf.comp θ) p).trans ?_
  rw [hc]
  change (addBottom.map θ).toOrderHom (f.toOrderHom (max p (firstNonzero f hf))) = _
  rw [← squash_apply f hf p, addBottom_map_apply_succ]
  rfl

end SimplexCategory

namespace SSet.Intervals

open SimplexCategory (leftCopy rightCopy edgewise addBottom)

variable {k l : ℕ}

/-- The map underlying a simplex of the subdivided simplex. -/
abbrev homOf {d : SimplexCategory}
    (z : (edgewiseSubdivision.obj (Δ[k] : SSet.{u})).obj (op d)) : edgewise.obj d ⟶ ⦋k⦌ :=
  SSet.stdSimplex.objEquiv (show (Δ[k] : SSet.{u}).obj (op (edgewise.obj d)) from z)

theorem rightCopy_last (d : SimplexCategory) :
    rightCopy (Fin.last d.len) = Fin.last (edgewise.obj d).len :=
  le_antisymm (Fin.le_last _) (Fin.le_def.2 (by
    rw [SimplexCategory.rightCopy_val]
    rcases SimplexCategory.exists_copy (m := d) (Fin.last (edgewise.obj d).len) with
      ⟨c, hc⟩ | ⟨c, hc⟩
    · rw [← hc, SimplexCategory.leftCopy_val]
      simp only [Fin.val_last]
      omega
    · rw [← hc, SimplexCategory.rightCopy_val]
      have := c.isLt
      simp only [Fin.val_last]
      omega))

theorem endsNonzero_homOf {d : SimplexCategory}
    {z : (edgewiseSubdivision.obj (Δ[k + 1] : SSet.{u})).obj (op d)}
    (hz : z ∈ (cylinder k).obj (op d)) : SimplexCategory.EndsNonzero (homOf z) := fun h => by
  refine hz (Fin.last d.len) ?_
  change (homOf z).toOrderHom (rightCopy (Fin.last d.len)) = 0
  rwa [rightCopy_last]

/-- The cylinder map of a map of simplices keeps the bottom vertex. -/
def cylinderMap (θ : ⦋l⦌ ⟶ ⦋k⦌) : (cylinder.{u} l : SSet.{u}) ⟶ (cylinder k : SSet.{u}) :=
  Subcomplex.lift
      ((cylinder l).ι ≫ edgewiseSubdivision.map (SSet.stdSimplex.map (addBottom.map θ))) (by
    rintro ⟨d⟩ _ ⟨⟨z, hz⟩, rfl⟩ i
    exact fun h => hz i ((SimplexCategory.addBottom_map_eq_zero_iff θ _).1 h))

theorem cylinderMap_id (k : ℕ) : cylinderMap.{u} (𝟙 ⦋k⦌) = 𝟙 _ := by
  ext ⟨d⟩ z
  refine Subtype.ext (SSet.stdSimplex.objEquiv.injective ?_)
  exact (congrArg (homOf z.1 ≫ ·) (addBottom.map_id _)).trans (Category.comp_id _)

theorem cylinderMap_comp {j : ℕ} (φ : ⦋j⦌ ⟶ ⦋l⦌) (θ : ⦋l⦌ ⟶ ⦋k⦌) :
    cylinderMap.{u} (φ ≫ θ) = cylinderMap φ ≫ cylinderMap θ := by
  ext ⟨d⟩ z
  refine Subtype.ext (SSet.stdSimplex.objEquiv.injective ?_)
  exact (congrArg (homOf z.1 ≫ ·) (addBottom.map_comp φ θ)).trans (Category.assoc _ _ _).symm

/-- The right ends of the cylinder, lowered to the simplex. -/
def cylinderEnd (k : ℕ) : (cylinder.{u} k : SSet.{u}) ⟶ Δ[k] where
  app d := ↾fun z => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => (high (d := d.unop.len) z.1 i).pred (z.2 i),
      fun _ _ h => Fin.pred_le_pred_iff.2 (high_monotone z.1 h)⟩)
  naturality {d e} θ := by
    ext z
    refine SSet.stdSimplex.ext _ _ fun i => Fin.succ_injective _ ?_
    exact (Fin.succ_pred _ (((cylinder k : SSet.{u}).map θ z).2 i)).trans
      ((high_map θ.unop z.1 i).trans (Fin.succ_pred _ (z.2 (θ.unop.toOrderHom i))).symm)

theorem cylinderEnd_apply {d : ℕ} (z : (cylinder.{u} k : SSet.{u}) _⦋d⦌) (i : Fin (d + 1)) :
    ((cylinderEnd k).app _ z i).succ = high z.1 i :=
  Fin.succ_pred _ (z.2 i)

theorem cylinderMap_cylinderEnd (θ : ⦋l⦌ ⟶ ⦋k⦌) :
    cylinderMap θ ≫ cylinderEnd k = cylinderEnd.{u} l ≫ SSet.stdSimplex.map θ := by
  refine NatTrans.ext (funext fun ⟨⟨d⟩⟩ => ConcreteCategory.hom_ext _ _ fun z =>
    SSet.stdSimplex.ext _ _ fun i => Fin.succ_injective _ ?_)
  refine (cylinderEnd_apply ((cylinderMap θ).app _ z) i).trans ?_
  change (addBottom.map θ).toOrderHom (high z.1 i) = _
  exact (congrArg (addBottom.map θ).toOrderHom (cylinderEnd_apply z i)).symm.trans
    (SimplexCategory.addBottom_map_apply_succ θ _)

/-- The intervals away from the new vertex. -/
def bandIncl (k : ℕ) : edgewiseSubdivision.obj (Δ[k] : SSet.{u}) ⟶ (cylinder k : SSet.{u}) :=
  Subcomplex.lift (edgewiseSubdivision.map (SSet.stdSimplex.δ 0)) (by
    rintro ⟨d⟩ _ ⟨z, rfl⟩ i
    exact Fin.succ_ne_zero _)

theorem bandIncl_cylinderMap (θ : ⦋l⦌ ⟶ ⦋k⦌) :
    bandIncl l ≫ cylinderMap θ =
      edgewiseSubdivision.map (SSet.stdSimplex.map θ) ≫ bandIncl.{u} k := by
  ext ⟨d⟩ z
  refine Subtype.ext (SSet.stdSimplex.objEquiv.injective ?_)
  ext p : 3
  exact SimplexCategory.addBottom_map_apply_succ θ _

/-- The interval from the new vertex to each vertex. -/
def targetSimplex {d : SimplexCategory} (x : (Δ[k] : SSet.{u}).obj (op d)) :
    edgewise.obj d ⟶ ⦋k + 1⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun p => if h : (p : ℕ) ≤ d.len then 0
      else (SSet.stdSimplex.asOrderHom x ⟨p - (d.len + 1), by
        change _ < d.len + 1
        have := p.isLt
        rcases SimplexCategory.exists_copy (m := d) p with ⟨c, rfl⟩ | ⟨c, rfl⟩
        · rw [SimplexCategory.leftCopy_val] at h
          omega
        · rw [SimplexCategory.rightCopy_val]
          omega⟩).succ,
      fun p q hpq => by
        have hpq' : (p : ℕ) ≤ q := hpq
        dsimp only
        split_ifs with h₁ h₂ h₂
        · exact le_rfl
        · exact Fin.zero_le _
        · omega
        · exact Fin.succ_le_succ_iff.2 ((SSet.stdSimplex.asOrderHom x).monotone
            (Fin.le_def.2 (by dsimp only; omega)))⟩

theorem targetSimplex_leftCopy {d : SimplexCategory} (x : (Δ[k] : SSet.{u}).obj (op d))
    (i : Fin (d.len + 1)) : (targetSimplex x).toOrderHom (leftCopy i) = 0 := by
  change dite _ _ _ = _
  rw [dif_pos (by rw [SimplexCategory.leftCopy_val]; omega)]

theorem targetSimplex_rightCopy {d : SimplexCategory} (x : (Δ[k] : SSet.{u}).obj (op d))
    (i : Fin (d.len + 1)) :
    (targetSimplex x).toOrderHom (rightCopy i) = (SSet.stdSimplex.asOrderHom x i).succ := by
  change dite _ _ _ = _
  rw [dif_neg (by rw [SimplexCategory.rightCopy_val]; omega)]
  exact congrArg (fun j => (SSet.stdSimplex.asOrderHom x j).succ)
    (Fin.ext (by simp only [SimplexCategory.rightCopy_val]; omega))

/-- The simplex as the intervals from the new vertex. -/
def targetIncl (k : ℕ) : (Δ[k] : SSet.{u}) ⟶ (cylinder k : SSet.{u}) where
  app d := ↾fun x => ⟨SSet.stdSimplex.objEquiv.symm (targetSimplex (d := d.unop) x), fun i => by
    change (targetSimplex (d := d.unop) x).toOrderHom (rightCopy i) ≠ 0
    rw [targetSimplex_rightCopy]
    exact Fin.succ_ne_zero _⟩
  naturality {d e} θ := by
    ext x
    refine Subtype.ext (SSet.stdSimplex.objEquiv.injective ?_)
    change targetSimplex _ = edgewise.map θ.unop ≫ targetSimplex x
    ext p : 3
    change _ = (targetSimplex x).toOrderHom ((edgewise.map θ.unop).toOrderHom p)
    rcases SimplexCategory.exists_copy (m := e.unop) p with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rw [SimplexCategory.edgewise_map_leftCopy, targetSimplex_leftCopy, targetSimplex_leftCopy]
    · rw [SimplexCategory.edgewise_map_rightCopy, targetSimplex_rightCopy, targetSimplex_rightCopy]
      rfl

theorem targetIncl_cylinderEnd (k : ℕ) : targetIncl.{u} k ≫ cylinderEnd k = 𝟙 _ := by
  refine NatTrans.ext (funext fun ⟨⟨d⟩⟩ => ConcreteCategory.hom_ext _ _ fun x =>
    SSet.stdSimplex.ext _ _ fun i => Fin.succ_injective _ ?_)
  exact (cylinderEnd_apply ((targetIncl k).app _ x) i).trans (targetSimplex_rightCopy x i)

theorem targetIncl_cylinderMap (θ : ⦋l⦌ ⟶ ⦋k⦌) :
    targetIncl l ≫ cylinderMap θ = SSet.stdSimplex.map θ ≫ targetIncl.{u} k := by
  ext ⟨d⟩ x
  refine Subtype.ext (SSet.stdSimplex.objEquiv.injective ?_)
  ext p : 3
  change (addBottom.map θ).toOrderHom ((targetSimplex x).toOrderHom p) =
      (targetSimplex _).toOrderHom p
  rcases SimplexCategory.exists_copy (m := d) p with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · rw [targetSimplex_leftCopy, targetSimplex_leftCopy]
    exact SimplexCategory.addBottom_map_apply_zero θ
  · rw [targetSimplex_rightCopy, targetSimplex_rightCopy]
    exact SimplexCategory.addBottom_map_apply_succ θ _

/-- The left end of the homotopy: the left end itself at time `0`, the new vertex at time `1`. -/
def homotopyLow (a : Fin (k + 1)) (e : Fin 2) : Fin (k + 2) := if e = 0 then a.succ else 0

theorem homotopyLow_le {a a' : Fin (k + 1)} {e e' : Fin 2} (ha : a ≤ a') (he : e' ≤ e) :
    homotopyLow a e ≤ homotopyLow a' e' := by
  unfold homotopyLow
  split_ifs with h h' h'
  · exact Fin.succ_le_succ_iff.2 ha
  · exact absurd (le_antisymm (he.trans h.le) (Fin.zero_le _)) h'
  · exact Fin.zero_le _
  · exact le_rfl

/-- The homotopy from an interval to the interval from the new vertex with the same right end. -/
def homotopySimplex {d : SimplexCategory}
    (z : (edgewiseSubdivision.obj (Δ[k] : SSet.{u})).obj (op d))
    (t : (Δ[1] : SSet.{u}).obj (op d)) : edgewise.obj d ⟶ ⦋k + 1⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun p => if h : (p : ℕ) ≤ d.len then
        homotopyLow ((homOf z).toOrderHom p)
            (SSet.stdSimplex.asOrderHom t ⟨d.len - p, by change _ < d.len + 1; omega⟩)
      else ((homOf z).toOrderHom p).succ,
      fun p q hpq => by
        have hpq' : (p : ℕ) ≤ q := hpq
        have hz := (homOf z).toOrderHom.monotone hpq
        dsimp only
        split_ifs with h₁ h₂ h₂
        · exact homotopyLow_le hz
            ((SSet.stdSimplex.asOrderHom t).monotone (Fin.le_def.2 (by dsimp only; omega)))
        · unfold homotopyLow
          split_ifs
          · exact Fin.succ_le_succ_iff.2 hz
          · exact Fin.zero_le _
        · omega
        · exact Fin.succ_le_succ_iff.2 hz⟩

theorem homotopySimplex_leftCopy {d : SimplexCategory}
    (z : (edgewiseSubdivision.obj (Δ[k] : SSet.{u})).obj (op d))
    (t : (Δ[1] : SSet.{u}).obj (op d)) (i : Fin (d.len + 1)) :
    (homotopySimplex z t).toOrderHom (leftCopy i) =
      homotopyLow ((homOf z).toOrderHom (leftCopy i)) (SSet.stdSimplex.asOrderHom t i) := by
  change dite _ _ _ = _
  rw [dif_pos (by rw [SimplexCategory.leftCopy_val]; omega)]
  refine congrArg (fun j => homotopyLow _ (SSet.stdSimplex.asOrderHom t j)) (Fin.ext ?_)
  have := i.isLt
  simp only [SimplexCategory.leftCopy_val]
  omega

theorem homotopySimplex_rightCopy {d : SimplexCategory}
    (z : (edgewiseSubdivision.obj (Δ[k] : SSet.{u})).obj (op d))
    (t : (Δ[1] : SSet.{u}).obj (op d)) (i : Fin (d.len + 1)) :
    (homotopySimplex z t).toOrderHom (rightCopy i) =
      ((homOf z).toOrderHom (rightCopy i)).succ := by
  change dite _ _ _ = _
  rw [dif_neg (by rw [SimplexCategory.rightCopy_val]; omega)]

/-- The homotopy in the cylinder from the intervals away from the new vertex to their right ends,
as intervals from it. -/
def cylinderHomotopy (k : ℕ) :
    Δ[1] ⊗ edgewiseSubdivision.obj (Δ[k] : SSet.{u}) ⟶ (cylinder k : SSet.{u}) where
  app d := ↾fun x => ⟨SSet.stdSimplex.objEquiv.symm (homotopySimplex (d := d.unop) x.2 x.1),
      fun i => by
    change (homotopySimplex (d := d.unop) x.2 x.1).toOrderHom (rightCopy i) ≠ 0
    rw [homotopySimplex_rightCopy]
    exact Fin.succ_ne_zero _⟩
  naturality {d e} θ := by
    ext x
    refine Subtype.ext (SSet.stdSimplex.objEquiv.injective ?_)
    change homotopySimplex _ _ = edgewise.map θ.unop ≫ homotopySimplex x.2 x.1
    ext p : 3
    change _ = (homotopySimplex x.2 x.1).toOrderHom ((edgewise.map θ.unop).toOrderHom p)
    rcases SimplexCategory.exists_copy (m := e.unop) p with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rw [SimplexCategory.edgewise_map_leftCopy, homotopySimplex_leftCopy, homotopySimplex_leftCopy]
      exact congrArg₂ homotopyLow
        (congrArg (homOf x.2).toOrderHom (SimplexCategory.edgewise_map_leftCopy θ.unop c)) rfl
    · rw [SimplexCategory.edgewise_map_rightCopy, homotopySimplex_rightCopy,
        homotopySimplex_rightCopy]
      exact congrArg Fin.succ
        (congrArg (homOf x.2).toOrderHom (SimplexCategory.edgewise_map_rightCopy θ.unop c))

theorem cylinderHomotopy_zero (k : ℕ) :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ cylinderHomotopy.{u} k =
      bandIncl k := by
  ext ⟨d⟩ z
  refine Subtype.ext (SSet.stdSimplex.objEquiv.injective ?_)
  ext p : 3
  change (homotopySimplex z _).toOrderHom p = ((homOf z).toOrderHom p).succ
  rcases SimplexCategory.exists_copy (m := d) p with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · rw [homotopySimplex_leftCopy]
    exact if_pos rfl
  · exact homotopySimplex_rightCopy _ _ _

theorem cylinderHomotopy_one (k : ℕ) :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ cylinderHomotopy.{u} k =
      edgewiseSubdivision.toSelf _ ≫ targetIncl k := by
  ext ⟨d⟩ z
  refine Subtype.ext (SSet.stdSimplex.objEquiv.injective ?_)
  ext p : 3
  change (homotopySimplex z _).toOrderHom p =
    (targetSimplex ((edgewiseSubdivision.toSelf (Δ[k] : SSet.{u})).app _ z)).toOrderHom p
  rcases SimplexCategory.exists_copy (m := d) p with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · rw [homotopySimplex_leftCopy, targetSimplex_leftCopy]
    exact if_neg (by decide : ¬((1 : Fin 2) = 0))
  · rw [homotopySimplex_rightCopy, targetSimplex_rightCopy]
    rfl

theorem cylinderHomotopy_natural (θ : ⦋l⦌ ⟶ ⦋k⦌) :
    (Δ[1] : SSet.{u}) ◁ edgewiseSubdivision.map (SSet.stdSimplex.map θ) ≫ cylinderHomotopy k =
      cylinderHomotopy l ≫ cylinderMap θ := by
  ext ⟨d⟩ ⟨t, z⟩
  refine Subtype.ext (SSet.stdSimplex.objEquiv.injective ?_)
  ext p : 3
  change (homotopySimplex _ t).toOrderHom p =
    (addBottom.map θ).toOrderHom ((homotopySimplex z t).toOrderHom p)
  rcases SimplexCategory.exists_copy (m := d) p with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · rw [homotopySimplex_leftCopy, homotopySimplex_leftCopy]
    unfold homotopyLow
    split_ifs
    · exact (SimplexCategory.addBottom_map_apply_succ θ _).symm
    · exact (SimplexCategory.addBottom_map_apply_zero θ).symm
  · rw [homotopySimplex_rightCopy, homotopySimplex_rightCopy]
    exact (SimplexCategory.addBottom_map_apply_succ θ _).symm

theorem cylinderHomotopy_cylinderEnd (k : ℕ) :
    cylinderHomotopy.{u} k ≫ cylinderEnd k = snd _ _ ≫ edgewiseSubdivision.toSelf _ := by
  refine NatTrans.ext (funext fun ⟨⟨d⟩⟩ => ConcreteCategory.hom_ext _ _ fun ⟨t, z⟩ =>
    SSet.stdSimplex.ext _ _ fun i => Fin.succ_injective _ ?_)
  exact (cylinderEnd_apply ((cylinderHomotopy k).app _ (t, z)) i).trans
    (homotopySimplex_rightCopy z t i)

end SSet.Intervals
