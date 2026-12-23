import Canon.Lemmas.InfinityCat.Descent.CylinderMaps
import Canon.Lemmas.InfinityCat.Descent.IntervalFamilies
import Canon.Lemmas.InfinityCat.RelativeAdjoint.InitialSquare

/-!
# Descent of families on intervals along their right ends

Let `q : E ⟶ B` be a left fibration and `g : K ⊗ T ⟶ B`.  A map `F` from the intervals of `K`,
times `T`, to `E` over `g` at the right ends comes, up to a homotopy over `g`, from a section of
`q` over `g`; the section can be prescribed over a subcomplex of `T` where `F` is given by it.
The maps on the cylinders of right ends that continue `F` form a simplicial set over `K`, and it
has sections as the start of every cylinder is left anodyne.

## Main definitions and results

* `InfinityCat.CylinderFamily`, `InfinityCat.cylinderFamilies`.
* `InfinityCat.exists_descent`: the section and the homotopy.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  SSet.Intervals

namespace InfinityCat

variable {B E K T : SSet.{u}} (q : E ⟶ B) (T₀ : T.Subcomplex) (g : K ⊗ T ⟶ B)
  (F : edgewiseSubdivision.obj K ⊗ T ⟶ E) (s₀ : K ⊗ (T₀ : SSet.{u}) ⟶ E)

/-- A map on the cylinder of a simplex of `K` that continues `F`. -/
@[ext]
structure CylinderFamily (k : ℕ) : Type u where
  /-- The simplex of `K`. -/
  base : (Δ[k] : SSet.{u}) ⟶ K
  /-- The map on the cylinder. -/
  map : (cylinder.{u} k : SSet.{u}) ⊗ T ⟶ E
  /-- It lies over `g` at the right ends. -/
  map_comp : map ≫ q = (cylinderEnd k ≫ base) ▷ T ≫ g
  /-- It continues `F`. -/
  map_band : bandIncl k ▷ T ≫ map = edgewiseSubdivision.map base ▷ T ≫ F
  /-- Over the subcomplex it is the given section. -/
  map_restrict : _ ◁ T₀.ι ≫ map = (cylinderEnd k ≫ base) ▷ _ ≫ s₀

variable {q T₀ g F s₀}

/-- The restriction of a map on a cylinder along a simplicial operator. -/
def CylinderFamily.restrict {d e : ℕ} (θ : ⦋e⦌ ⟶ ⦋d⦌)
    (x : CylinderFamily q T₀ g F s₀ d) : CylinderFamily q T₀ g F s₀ e where
  base := SSet.stdSimplex.map θ ≫ x.base
  map := cylinderMap θ ▷ T ≫ x.map
  map_comp := by
    rw [Category.assoc, x.map_comp, ← comp_whiskerRight_assoc, ← Category.assoc,
      cylinderMap_cylinderEnd, Category.assoc]
  map_band := by
    rw [← comp_whiskerRight_assoc, bandIncl_cylinderMap, comp_whiskerRight_assoc, x.map_band,
      Functor.map_comp, comp_whiskerRight_assoc]
  map_restrict := by
    rw [whisker_exchange_assoc, x.map_restrict, ← comp_whiskerRight_assoc, ← Category.assoc,
      cylinderMap_cylinderEnd, Category.assoc]

variable (q T₀ g F s₀)

/-- The simplicial set of the maps on cylinders that continue `F`. -/
def cylinderFamilies : SSet.{u} where
  obj d := CylinderFamily q T₀ g F s₀ d.unop.len
  map θ := ↾fun x => x.restrict θ.unop
  map_id d := by
    refine ConcreteCategory.hom_ext _ _ fun x => CylinderFamily.ext ?_ ?_
    · exact (congrArg (· ≫ x.base) (SSet.stdSimplex.map_id d.unop)).trans (Category.id_comp _)
    · refine (congrArg (fun t => t ▷ T ≫ x.map) (cylinderMap_id d.unop.len)).trans ?_
      rw [id_whiskerRight]
      exact Category.id_comp _
  map_comp φ ψ := by
    refine ConcreteCategory.hom_ext _ _ fun x => CylinderFamily.ext ?_ ?_
    · exact (congrArg (· ≫ x.base) (SSet.stdSimplex.map_comp ψ.unop φ.unop)).trans
        (Category.assoc _ _ _)
    · refine (congrArg (fun t => t ▷ T ≫ x.map) (cylinderMap_comp ψ.unop φ.unop)).trans ?_
      rw [comp_whiskerRight]
      exact Category.assoc _ _ _

namespace cylinderFamilies

/-- The projection to `K`. -/
def proj : cylinderFamilies q T₀ g F s₀ ⟶ K where
  app d := ↾fun x => SSet.yonedaEquiv x.base
  naturality {d e} θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => SSet.yonedaEquiv.symm.injective ?_
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (SSet.stdSimplex.map θ.unop ≫ x.base)) =
      SSet.yonedaEquiv.symm (K.map θ.unop.op (SSet.yonedaEquiv x.base))
    rw [Equiv.symm_apply_apply]
    exact (congrArg (SSet.stdSimplex.map θ.unop ≫ ·) (Equiv.symm_apply_apply _ _).symm).trans
      (SSet.yonedaEquiv_symm_naturality_left _ _)

variable {q T₀ g F s₀}

theorem base_eq {n : ℕ} (x : (cylinderFamilies q T₀ g F s₀) _⦋n⦌) :
    CylinderFamily.base x = SSet.yonedaEquiv.symm ((proj q T₀ g F s₀).app _ x) :=
  (Equiv.symm_apply_apply _ _).symm

section Start

open SimplexCategory (squash generic edgewise)

variable {k : ℕ} (σ : Δ[k] ⟶ K) (a : (∂Δ[k] : SSet.{u}) ⟶ cylinderFamilies q T₀ g F s₀)

/-- The generic simplex of a simplex of a cylinder. -/
def genericSimplex {d : SimplexCategory} (z : (cylinder.{u} k : SSet.{u}).obj (op d)) :
    (cylinder.{u} (edgewise.obj d).len : SSet.{u}).obj (op d) :=
  ⟨SSet.stdSimplex.objEquiv.symm (generic (homOf z.1)), fun i h =>
    z.2 i ((SimplexCategory.generic_eq_zero_iff _ _).1 h)⟩

/-- The nonzero values of a simplex of a cylinder, as a simplex of the simplex. -/
def squashSimplex {d : SimplexCategory} (z : (cylinder.{u} k : SSet.{u}).obj (op d)) :
    (Δ[k] : SSet.{u}).obj (op (edgewise.obj d)) :=
  SSet.stdSimplex.objEquiv.symm (squash (homOf z.1) (endsNonzero_homOf z.2))

/-- The map of the boundary families and of `F`, at a simplex of the cylinder. -/
noncomputable def startValue {d : SimplexCategory} (z : (cylinder.{u} k : SSet.{u}).obj (op d))
    (t : T.obj (op d)) : E.obj (op d) := by
  classical
  exact if h : squashSimplex z ∈ (∂Δ[k] : Subcomplex.{u} _).obj (op (edgewise.obj d)) then
    (CylinderFamily.map (a.app (op (edgewise.obj d)) ⟨_, h⟩)).app (op d) (genericSimplex z, t)
  else F.app (op d) ((edgewiseSubdivision.map σ).app (op d) (squashSimplex z), t)

/-- The value at the image of a simplex of a cylinder of the boundary. -/
theorem startValue_cylinderMap {d : SimplexCategory} {l : ℕ} (θ : ⦋l⦌ ⟶ ⦋k⦌)
    (hθ : SSet.stdSimplex.objEquiv.symm θ ∈ (∂Δ[k] : Subcomplex.{u} _).obj (op ⦋l⦌))
    (w : (cylinder.{u} l : SSet.{u}).obj (op d)) (t : T.obj (op d)) :
    startValue σ a ((cylinderMap θ).app (op d) w) t =
      (CylinderFamily.map (a.app (op ⦋l⦌) ⟨_, hθ⟩)).app (op d) (w, t) := by
  let ψ : edgewise.obj d ⟶ ⦋l⦌ := squash (homOf w.1) (endsNonzero_homOf w.2)
  have hsq : squashSimplex ((cylinderMap θ).app (op d) w) =
      (Δ[k] : SSet.{u}).map ψ.op (SSet.stdSimplex.objEquiv.symm θ) :=
    SSet.stdSimplex.objEquiv.injective
      (SimplexCategory.squash_comp (homOf w.1) (endsNonzero_homOf w.2) θ)
  have h : squashSimplex ((cylinderMap θ).app (op d) w) ∈
      (∂Δ[k] : Subcomplex.{u} _).obj (op (edgewise.obj d)) :=
    hsq ▸ (∂Δ[k] : Subcomplex.{u} _).map ψ.op hθ
  rw [startValue, dif_pos h]
  have hb : a.app (op (edgewise.obj d)) ⟨_, h⟩ =
      (cylinderFamilies q T₀ g F s₀).map ψ.op (a.app (op ⦋l⦌) ⟨_, hθ⟩) :=
    (congrArg (a.app _) (Subtype.ext hsq)).trans (NatTrans.naturality_apply a ψ.op ⟨_, hθ⟩)
  rw [hb]
  change (CylinderFamily.map (a.app (op ⦋l⦌) ⟨_, hθ⟩)).app (op d)
    ((cylinderMap ψ).app (op d) (genericSimplex ((cylinderMap θ).app (op d) w)), t) = _
  refine congrArg (fun x => (CylinderFamily.map (a.app (op ⦋l⦌) ⟨_, hθ⟩)).app (op d) (x, t))
    (Subtype.ext (SSet.stdSimplex.objEquiv.injective ?_))
  change generic (k := k) (homOf w.1 ≫ SimplexCategory.addBottom.map θ) ≫
    SimplexCategory.addBottom.map ψ = homOf w.1
  rw [SimplexCategory.generic_comp_addBottom]
  exact SimplexCategory.generic_comp_squash _ _

variable (ha : a ≫ proj q T₀ g F s₀ = ∂Δ[k].ι ≫ σ)

include ha in
theorem base_app {l : SimplexCategory} (y : (∂Δ[k] : SSet.{u}).obj (op l)) :
    CylinderFamily.base (a.app (op l) y) = SSet.yonedaEquiv.symm (σ.app (op l) y.1) :=
  (base_eq (n := l.len) (a.app (op l) y)).trans (congrArg SSet.yonedaEquiv.symm
    (ConcreteCategory.congr_hom (NatTrans.congr_app ha (op l)) y))

/-- The simplices away from the new vertex: the band. -/
theorem homOf_ne_zero {d : SimplexCategory} {z : (cylinder.{u} k : SSet.{u}).obj (op d)}
    (h : ∀ i, low (d := d.len) z.1 i ≠ 0) (p : Fin ((edgewise.obj d).len + 1)) :
    (homOf z.1).toOrderHom p ≠ 0 := by
  rcases SimplexCategory.exists_copy (m := d) p with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · exact h c
  · exact z.2 c

include ha in
/-- The value at a simplex of the band is that of `F`. -/
theorem startValue_band {d : SimplexCategory} {z : (cylinder.{u} k : SSet.{u}).obj (op d)}
    (hz : ∀ p, (homOf z.1).toOrderHom p ≠ 0) (t : T.obj (op d)) :
    startValue σ a z t =
      F.app (op d) ((edgewiseSubdivision.map σ).app (op d) (squashSimplex z), t) := by
  by_cases h : squashSimplex z ∈ (∂Δ[k] : Subcomplex.{u} _).obj (op (edgewise.obj d))
  · rw [startValue, dif_pos h]
    let N := (edgewise.obj d).len
    let e : (edgewiseSubdivision.obj (Δ[N] : SSet.{u})).obj (op d) :=
      SSet.stdSimplex.objEquiv.symm (𝟙 (edgewise.obj d))
    have hgen : genericSimplex z = (bandIncl N).app (op d) e := by
      refine Subtype.ext (SSet.stdSimplex.objEquiv.injective ?_)
      ext p : 3
      exact if_neg (hz p)
    let x := a.app (op (edgewise.obj d)) ⟨_, h⟩
    let et : (edgewiseSubdivision.obj (Δ[N] : SSet.{u}) ⊗ T).obj (op d) := (e, t)
    have hband := ConcreteCategory.congr_hom (NatTrans.congr_app x.map_band (op d)) et
    rw [hgen]
    refine hband.trans (congrArg (fun w => F.app (op d) (w, t)) ?_)
    change x.base.app (op (edgewise.obj d)) e = σ.app _ (squashSimplex z)
    rw [show x.base = SSet.yonedaEquiv.symm (σ.app _ (squashSimplex z)) from base_app σ a ha _]
    refine (yonedaEquiv_symm_app_objEquiv_symm _ _).trans ?_
    exact Functor.map_id_apply K _ _
  · rw [startValue, dif_neg h]

theorem squash_apply_of_ne_zero {d : SimplexCategory}
    {z : (cylinder.{u} k : SSet.{u}).obj (op d)} (hz : ∀ p, (homOf z.1).toOrderHom p ≠ 0)
    (p : Fin ((edgewise.obj d).len + 1)) :
    ((squash (homOf z.1) (endsNonzero_homOf z.2)).toOrderHom p).succ =
      (homOf z.1).toOrderHom p :=
  (SimplexCategory.squash_apply _ _ p).trans (congrArg _
    (max_eq_left (SimplexCategory.firstNonzero_le _ (hz p))))

/-- A simplex of the start lies in a boundary cylinder or in the band. -/
theorem mem_start_cases {d : SimplexCategory} {z : (cylinder.{u} k : SSet.{u}).obj (op d)}
    (hz : z ∈ (cylinderStart k).obj (op d)) :
    squashSimplex z ∈ (∂Δ[k] : Subcomplex.{u} _).obj (op (edgewise.obj d)) ∨
      ∀ p, (homOf z.1).toOrderHom p ≠ 0 := by
  rcases hz with h | ⟨j, hj, h⟩
  · exact Or.inr (homOf_ne_zero h)
  refine Or.inl ((mem_boundary_iff_notMem_range (d := (edgewise.obj d).len) _).2
    ⟨j.pred hj, fun ⟨p, hp⟩ => ?_⟩)
  have e := congrArg Fin.succ hp
  rw [Fin.succ_pred] at e
  have e' : (homOf z.1).toOrderHom
      (max p (SimplexCategory.firstNonzero (homOf z.1) (endsNonzero_homOf z.2))) = j :=
    (SimplexCategory.squash_apply _ _ p).symm.trans e
  rcases SimplexCategory.exists_copy (m := d)
    (max p (SimplexCategory.firstNonzero (homOf z.1) (endsNonzero_homOf z.2))) with
    ⟨c, hc⟩ | ⟨c, hc⟩
  · rw [← hc] at e'
    exact (h c).1 e'
  · rw [← hc] at e'
    exact (h c).2 e'

include ha in
theorem startValue_natural {d e : SimplexCategory} (θ : e ⟶ d)
    {z : (cylinder.{u} k : SSet.{u}).obj (op d)} (hz : z ∈ (cylinderStart k).obj (op d))
    (t : T.obj (op d)) :
    startValue σ a ((cylinder.{u} k : SSet.{u}).map θ.op z) (T.map θ.op t) =
      E.map θ.op (startValue σ a z t) := by
  rcases mem_start_cases hz with h | h
  · obtain ⟨N, sq, hsq, w, rfl⟩ : ∃ (N : ℕ) (sq : ⦋N⦌ ⟶ ⦋k⦌)
        (_ : SSet.stdSimplex.objEquiv.symm sq ∈ (∂Δ[k] : Subcomplex.{u} _).obj (op ⦋N⦌))
        (w : (cylinder.{u} N : SSet.{u}).obj (op d)), (cylinderMap sq).app (op d) w = z :=
      ⟨(edgewise.obj d).len, squash (homOf z.1) (endsNonzero_homOf z.2), h, genericSimplex z,
        Subtype.ext (SSet.stdSimplex.objEquiv.injective (SimplexCategory.generic_comp_squash _ _))⟩
    obtain ⟨G, hG⟩ : ∃ G : (cylinder.{u} N : SSet.{u}) ⊗ T ⟶ E,
        ∀ {c : SimplexCategory} (v : (cylinder.{u} N : SSet.{u}).obj (op c)) (s : T.obj (op c)),
          startValue σ a ((cylinderMap sq).app (op c) v) s = G.app (op c) (v, s) :=
      ⟨_, fun {c} v s => startValue_cylinderMap σ a sq hsq v s⟩
    have hnat : (cylinder.{u} k : SSet.{u}).map θ.op ((cylinderMap sq).app (op d) w) =
        (cylinderMap sq).app (op e) ((cylinder.{u} N : SSet.{u}).map θ.op w) :=
      (ConcreteCategory.congr_hom ((cylinderMap sq).naturality θ.op) w).symm
    rw [hnat, hG, hG]
    let wt : ((cylinder.{u} N : SSet.{u}) ⊗ T).obj (op d) := (w, t)
    exact NatTrans.naturality_apply G θ.op wt
  · have h' : ∀ p, (homOf ((cylinder.{u} k : SSet.{u}).map θ.op z).1).toOrderHom p ≠ 0 :=
      fun p => h _
    rw [startValue_band σ a ha h, startValue_band σ a ha h']
    let zt : (edgewiseSubdivision.obj K ⊗ T).obj (op d) :=
      ((edgewiseSubdivision.map σ).app (op d) (squashSimplex z), t)
    refine Eq.trans ?_ (NatTrans.naturality_apply F θ.op zt)
    refine congrArg (fun w => F.app (op e) (w, T.map θ.op t)) ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply (edgewiseSubdivision.map σ) θ.op _)
    refine congrArg ((edgewiseSubdivision.map σ).app (op e))
      (SSet.stdSimplex.objEquiv.injective ?_)
    ext p : 3
    refine Fin.succ_injective _ ((squash_apply_of_ne_zero h' p).trans ?_)
    exact (squash_apply_of_ne_zero h ((edgewise.map θ).toOrderHom p)).symm

include ha in
/-- The map on the start of the cylinder. -/
noncomputable def startMap : (cylinderStart.{u} k : SSet.{u}) ⊗ T ⟶ E where
  app d := ↾fun x => startValue σ a (d := d.unop) x.1.1 x.2
  naturality {d e} θ := by
    ext x
    exact startValue_natural σ a ha θ.unop x.1.2 x.2

theorem cylinderEnd_eq {d : SimplexCategory} (z : (cylinder.{u} k : SSet.{u}).obj (op d)) :
    (cylinderEnd k).app (op d) z =
      (edgewiseSubdivision.toSelf (Δ[k] : SSet.{u})).app (op d) (squashSimplex z) := by
  induction d using SimplexCategory.rec with | _ n => ?_
  refine SSet.stdSimplex.ext _ _ fun i => Fin.succ_injective _ ?_
  refine (cylinderEnd_apply z i).trans ((SimplexCategory.squash_apply _
    (endsNonzero_homOf z.2) (SimplexCategory.rightCopy (m := ⦋n⦌) i)).trans (congrArg _
      (max_eq_left (SimplexCategory.firstNonzero_le _ ?_)))).symm
  exact z.2 i

/-- The right ends of a simplex are those of its generic simplex, moved by its nonzero values. -/
theorem cylinderEnd_generic {d : SimplexCategory} (z : (cylinder.{u} k : SSet.{u}).obj (op d))
    {N : ℕ} (θ : ⦋N⦌ ⟶ ⦋k⦌) (w : (cylinder.{u} N : SSet.{u}).obj (op d))
    (h : (cylinderMap θ).app (op d) w = z) :
    (SSet.stdSimplex.map θ).app (op d) ((cylinderEnd N).app (op d) w) =
      (cylinderEnd k).app (op d) z := by
  subst h
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (cylinderMap_cylinderEnd θ) (op d)) w).symm

include ha in
/-- The values on the start lie over `g` and restrict to the given section. -/
theorem startValue_spec (hFq : F ≫ q = edgewiseSubdivision.toSelf K ▷ T ≫ g)
    (hs₀F : edgewiseSubdivision.toSelf K ▷ _ ≫ s₀ = edgewiseSubdivision.obj K ◁ T₀.ι ≫ F)
    {d : SimplexCategory} {z : (cylinder.{u} k : SSet.{u}).obj (op d)}
    (hz : z ∈ (cylinderStart k).obj (op d)) (t : T.obj (op d)) :
    q.app (op d) (startValue σ a z t) = g.app (op d) ((cylinderEnd k ≫ σ).app (op d) z, t) ∧
      ∀ ht : t ∈ T₀.obj (op d),
        startValue σ a z t = s₀.app (op d) ((cylinderEnd k ≫ σ).app (op d) z, ⟨t, ht⟩) := by
  rcases mem_start_cases hz with h | h
  · let N := (edgewise.obj d).len
    let sq : ⦋N⦌ ⟶ ⦋k⦌ := squash (homOf z.1) (endsNonzero_homOf z.2)
    obtain ⟨x, hx⟩ : ∃ x : CylinderFamily q T₀ g F s₀ N, x = a.app _ ⟨_, h⟩ := ⟨_, rfl⟩
    have hb : x.base = SSet.stdSimplex.map sq ≫ σ := by
      refine (congrArg CylinderFamily.base hx).trans ((base_app σ a ha _).trans ?_)
      refine (SSet.yonedaEquiv_symm_comp _ _).symm.trans ?_
      refine congrArg (· ≫ σ) (SSet.yonedaEquiv.injective ?_)
      refine (SSet.yonedaEquiv.apply_symm_apply _).trans ?_
      exact (yonedaEquiv_map sq).symm
    have hbase : (cylinderEnd N ≫ x.base).app (op d) (genericSimplex z) =
        (cylinderEnd k ≫ σ).app (op d) z := by
      rw [hb]
      exact congrArg (σ.app (op d)) (cylinderEnd_generic z sq (genericSimplex z)
        (Subtype.ext (SSet.stdSimplex.objEquiv.injective
          (SimplexCategory.generic_comp_squash (homOf z.1) (endsNonzero_homOf z.2)))))
    have hv : startValue σ a z t = x.map.app (op d) (genericSimplex z, t) := by
      rw [startValue, dif_pos h, hx]
    rw [hv, ← hbase]
    refine ⟨?_, fun ht => ?_⟩
    · let gt : ((cylinder.{u} N : SSet.{u}) ⊗ T).obj (op d) := (genericSimplex z, t)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app x.map_comp (op d)) gt
    · let gt₀ : ((cylinder.{u} N : SSet.{u}) ⊗ (T₀ : SSet.{u})).obj (op d) :=
        (genericSimplex z, ⟨t, ht⟩)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app x.map_restrict (op d)) gt₀
  · have hend : (cylinderEnd k ≫ σ).app (op d) z =
        (edgewiseSubdivision.toSelf K).app (op d)
          ((edgewiseSubdivision.map σ).app (op d) (squashSimplex z)) :=
      (congrArg (σ.app (op d)) (cylinderEnd_eq z)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (edgewise_map_toSelf σ) (op d))
          (squashSimplex z)).symm
    rw [startValue_band σ a ha h, hend]
    let zt : (edgewiseSubdivision.obj K ⊗ T).obj (op d) :=
      ((edgewiseSubdivision.map σ).app (op d) (squashSimplex z), t)
    refine ⟨ConcreteCategory.congr_hom (NatTrans.congr_app hFq (op d)) zt, fun ht => ?_⟩
    let zt₀ : (edgewiseSubdivision.obj K ⊗ (T₀ : SSet.{u})).obj (op d) :=
      ((edgewiseSubdivision.map σ).app (op d) (squashSimplex z), ⟨t, ht⟩)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hs₀F (op d)) zt₀).symm

end Start

variable (hs₀q : s₀ ≫ q = K ◁ T₀.ι ≫ g)
  (hFq : F ≫ q = edgewiseSubdivision.toSelf K ▷ T ≫ g)
  (hs₀F : edgewiseSubdivision.toSelf K ▷ _ ≫ s₀ = edgewiseSubdivision.obj K ◁ T₀.ι ≫ F)

include hs₀q hFq hs₀F in
/-- A family on the boundary of a simplex extends over it. -/
theorem exists_filler (hq : leftFibrations q) {k : ℕ} (σ : Δ[k] ⟶ K)
    (a : (∂Δ[k] : SSet.{u}) ⟶ cylinderFamilies q T₀ g F s₀)
    (ha : a ≫ proj q T₀ g F s₀ = ∂Δ[k].ι ≫ σ) :
    ∃ τ : Δ[k] ⟶ cylinderFamilies q T₀ g F s₀,
      ∂Δ[k].ι ≫ τ = a ∧ τ ≫ proj q T₀ g F s₀ = σ := by
  let st := cylinderStart.{u} k
  let v : (cylinder.{u} k : SSet.{u}) ⊗ T ⟶ B := (cylinderEnd k ≫ σ) ▷ T ≫ g
  let u₁ : (cylinder.{u} k : SSet.{u}) ⊗ (T₀ : SSet.{u}) ⟶ E := (cylinderEnd k ≫ σ) ▷ _ ≫ s₀
  have hval : ∀ {d : SimplexCategory} (z : (cylinder.{u} k : SSet.{u}).obj (op d))
      (_ : z ∈ st.obj (op d)) (t : T.obj (op d)),
      q.app (op d) (startValue σ a z t) = g.app (op d) ((cylinderEnd k ≫ σ).app (op d) z, t) ∧
        ∀ ht : t ∈ T₀.obj (op d),
          startValue σ a z t = s₀.app (op d) ((cylinderEnd k ≫ σ).app (op d) z, ⟨t, ht⟩) :=
    fun z hz t => startValue_spec σ a ha hFq hs₀F hz t
  let u₂ := startMap σ a ha
  let m : (st.unionProd T₀ : SSet.{u}) ⟶ E :=
    (Subcomplex.unionProd.isPushout st T₀).desc u₁ u₂ (by
      ext d ⟨z, t⟩
      exact ((hval (d := d.unop) z.1 z.2 t.1).2 t.2).symm)
  have hm₁ : Subcomplex.unionProd.ι₁ st T₀ ≫ m = u₁ :=
    (Subcomplex.unionProd.isPushout st T₀).inl_desc _ _ _
  have hm₂ : Subcomplex.unionProd.ι₂ st T₀ ≫ m = u₂ :=
    (Subcomplex.unionProd.isPushout st T₀).inr_desc _ _ _
  have hmq : m ≫ q = (st.unionProd T₀).ι ≫ v := by
    refine (Subcomplex.unionProd.isPushout st T₀).hom_ext ?_ ?_
    · rw [reassoc_of% hm₁]
      simp only [u₁, v, Category.assoc, hs₀q]
      rw [← whisker_exchange_assoc, ← Category.assoc (Subcomplex.unionProd.ι₁ st T₀),
        Subcomplex.unionProd.ι₁_ι]
    · rw [reassoc_of% hm₂]
      ext d ⟨z, t⟩
      exact (hval (d := d.unop) z.1 z.2 t).1
  have hlift : HasLiftingProperty (st.unionProd T₀).ι q :=
    leftAnodyne_pushoutObjObjι' (Subcomplex.unionProd.pushoutObjObj st T₀)
      (leftAnodyne_cylinderStart k) q hq
  have sq : CommSq m (st.unionProd T₀).ι q v := ⟨hmq⟩
  let l : (cylinder.{u} k : SSet.{u}) ⊗ T ⟶ E := sq.lift
  have hl₁ : _ ◁ T₀.ι ≫ l = u₁ := by
    rw [← Subcomplex.unionProd.ι₁_ι st T₀, Category.assoc, sq.fac_left, hm₁]
  have hl₂ : ∀ {d : SimplexCategory} (z : (cylinder.{u} k : SSet.{u}).obj (op d))
      (_ : z ∈ st.obj (op d)) (t : T.obj (op d)), l.app (op d) (z, t) = startValue σ a z t := by
    intro d z hz t
    have e : Subcomplex.unionProd.ι₂ st T₀ ≫ (st.unionProd T₀).ι ≫ l = u₂ := by
      rw [sq.fac_left, hm₂]
    let zt : ((st : SSet.{u}) ⊗ T).obj (op d) := (⟨z, hz⟩, t)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e (op d)) zt
  let x : CylinderFamily q T₀ g F s₀ k :=
    { base := σ
      map := l
      map_comp := sq.fac_right
      map_band := by
        ext ⟨d⟩ ⟨z, t⟩
        have hz : ∀ i, low (d := d.len) ((bandIncl k).app (op d) z).1 i ≠ 0 :=
          fun i => Fin.succ_ne_zero _
        refine (hl₂ ((bandIncl k).app (op d) z) (Or.inl hz) t).trans
          ((startValue_band σ a ha (homOf_ne_zero hz) t).trans ?_)
        refine congrArg (fun w => F.app (op d) ((edgewiseSubdivision.map σ).app (op d) w, t))
          (SSet.stdSimplex.objEquiv.injective ?_)
        ext p : 3
        exact Fin.succ_injective _ (squash_apply_of_ne_zero (homOf_ne_zero hz) p)
      map_restrict := hl₁ }
  let x' : (cylinderFamilies q T₀ g F s₀) _⦋k⦌ := x
  refine ⟨SSet.yonedaEquiv.symm x', ?_, ?_⟩
  · ext ⟨⟨n⟩⟩ y
    let θ : ⦋n⦌ ⟶ ⦋k⦌ := SSet.stdSimplex.objEquiv y.1
    have hmap : (SSet.yonedaEquiv.symm x').app _ y.1 =
        (cylinderFamilies q T₀ g F s₀).map θ.op x' := by
      conv_lhs => rw [← SSet.stdSimplex.objEquiv.symm_apply_apply y.1]
      exact yonedaEquiv_symm_app_objEquiv_symm x' _
    refine hmap.trans (CylinderFamily.ext ?_ ?_)
    · refine Eq.trans ?_ (base_app σ a ha (l := ⦋n⦌) y).symm
      change SSet.stdSimplex.map θ ≫ σ = SSet.yonedaEquiv.symm (σ.app _ y.1)
      rw [← SSet.yonedaEquiv_symm_comp]
      refine congrArg (· ≫ σ) (SSet.yonedaEquiv.injective ?_)
      rw [Equiv.apply_symm_apply, yonedaEquiv_map]
      exact Equiv.symm_apply_apply _ _
    · change cylinderMap θ ▷ T ≫ l = CylinderFamily.map (a.app _ y)
      ext ⟨d⟩ ⟨w, t⟩
      have hθ : SSet.stdSimplex.objEquiv.symm θ ∈ (∂Δ[k] : Subcomplex.{u} _).obj (op ⦋n⦌) :=
        (Equiv.symm_apply_apply SSet.stdSimplex.objEquiv y.1).symm ▸ y.2
      obtain ⟨j, hj⟩ := (mem_boundary_iff_notMem_range _).1 hθ
      have hw : (cylinderMap θ).app (op d) w ∈ st.obj (op d) := by
        have hne : ∀ v, (SimplexCategory.addBottom.map θ).toOrderHom v ≠ j.succ := by
          intro v
          induction v using Fin.cases with
          | zero => exact (Fin.succ_ne_zero j).symm
          | succ v =>
            exact fun e => hj ⟨v, Fin.succ_injective _
              ((SimplexCategory.addBottom_map_apply_succ θ v).symm.trans e)⟩
        exact Or.inr ⟨j.succ, Fin.succ_ne_zero j, fun i => ⟨hne _, hne _⟩⟩
      refine (hl₂ _ hw t).trans ((startValue_cylinderMap σ a θ hθ w t).trans ?_)
      exact congrArg (fun x => (CylinderFamily.map (a.app _ x)).app (op d) (w, t))
        (Subtype.ext (Equiv.symm_apply_apply SSet.stdSimplex.objEquiv y.1))
  · rw [SSet.yonedaEquiv_symm_comp]
    exact (base_eq x').symm

include hs₀q hFq hs₀F in
/-- The maps on cylinders have a section. -/
theorem exists_section (hq : leftFibrations q) :
    ∃ c : K ⟶ cylinderFamilies q T₀ g F s₀, c ≫ proj q T₀ g F s₀ = 𝟙 K := by
  have h : (MorphismProperty.monomorphisms SSet.{u}).rlp (proj q T₀ g F s₀) := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨m⟩
    refine ⟨fun {top bot} sq => ?_⟩
    obtain ⟨τ, hτ₁, hτ₂⟩ := exists_filler hs₀q hFq hs₀F hq bot top sq.w
    exact ⟨⟨⟨τ, hτ₁, hτ₂⟩⟩⟩
  have : HasLiftingProperty (⊥ : K.Subcomplex).ι (proj q T₀ g F s₀) :=
    h _ (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (fromBot K (cylinderFamilies q T₀ g F s₀)) (⊥ : K.Subcomplex).ι
      (proj q T₀ g F s₀) (𝟙 K) := ⟨by ext d z; exact z.2.elim⟩
  exact ⟨sq.lift, sq.fac_right⟩

end cylinderFamilies

open cylinderFamilies in
/-- **Descent along right ends**: a map on the intervals of `K` over `g` at the right ends is
homotopic over `g` to one that comes from a section over `g`, extending a given one. -/
theorem exists_descent (hq : leftFibrations q) (hs₀q : s₀ ≫ q = K ◁ T₀.ι ≫ g)
    (hFq : F ≫ q = edgewiseSubdivision.toSelf K ▷ T ≫ g)
    (hs₀F : edgewiseSubdivision.toSelf K ▷ _ ≫ s₀ = edgewiseSubdivision.obj K ◁ T₀.ι ≫ F) :
    ∃ (s : K ⊗ T ⟶ E) (H : edgewiseSubdivision.obj K ⊗ (Δ[1] ⊗ T) ⟶ E),
      s ≫ q = g ∧ K ◁ T₀.ι ≫ s = s₀ ∧
        H ≫ q = _ ◁ snd _ _ ≫ edgewiseSubdivision.toSelf K ▷ T ≫ g ∧
        _ ◁ endIncl 0 T ≫ H = F ∧ _ ◁ endIncl 1 T ≫ H = edgewiseSubdivision.toSelf K ▷ T ≫ s := by
  obtain ⟨c, hc⟩ := exists_section hs₀q hFq hs₀F hq
  obtain ⟨m, hnat, hbase⟩ : ∃ m : ∀ n : ℕ, K _⦋n⦌ → CylinderFamily q T₀ g F s₀ n,
      (∀ ⦃d e : ℕ⦄ (θ : ⦋e⦌ ⟶ ⦋d⦌) (x : K _⦋d⦌),
        (m e (K.map θ.op x)).map = cylinderMap θ ▷ T ≫ (m d x).map) ∧
        ∀ ⦃n : ℕ⦄ (x : K _⦋n⦌), (m n x).base = SSet.yonedaEquiv.symm x :=
    ⟨fun n x => c.app (op ⦋n⦌) x,
      fun d e θ x => congrArg CylinderFamily.map (NatTrans.naturality_apply c θ.op x),
      fun n x => (base_eq (c.app (op ⦋n⦌) x)).trans (congrArg SSet.yonedaEquiv.symm
        (ConcreteCategory.congr_hom (NatTrans.congr_app hc (op ⦋n⦌)) x))⟩
  let s : K ⊗ T ⟶ E := reindexing.desc (Q := 𝟭 SimplexCategory) (T := K) (Z := T)
    (fun d x => (targetIncl d.len) ▷ T ≫ (m d.len x).map) fun d e θ x => by
      refine (congrArg (targetIncl e.len ▷ T ≫ ·) (hnat θ x)).trans ?_
      rw [← comp_whiskerRight_assoc, targetIncl_cylinderMap, comp_whiskerRight_assoc]
      rfl
  have hs : ∀ ⦃n : ℕ⦄ (x : K _⦋n⦌), SSet.yonedaEquiv.symm x ▷ T ≫ s =
      targetIncl n ▷ T ≫ (m n x).map := fun n x =>
    reindexing.map_yoneda_desc (Q := 𝟭 SimplexCategory) (T := K) _ _ x
  let rot : ∀ n : ℕ, edgewiseSubdivision.obj (Δ[n] : SSet.{u}) ⊗ (Δ[1] ⊗ T) ⟶
      (cylinder.{u} n : SSet.{u}) ⊗ T := fun n =>
    lift (lift (snd _ _ ≫ fst _ _) (fst _ _) ≫ cylinderHomotopy n) (snd _ _ ≫ snd _ _)
  have hrot : ∀ ⦃d e : ℕ⦄ (θ : ⦋e⦌ ⟶ ⦋d⦌), rot e ≫ cylinderMap θ ▷ T =
      edgewiseSubdivision.map (SSet.stdSimplex.map θ) ▷ (Δ[1] ⊗ T) ≫ rot d := fun d e θ => by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [rot, Category.assoc, whiskerRight_fst, lift_fst, lift_fst_assoc,
        ← cylinderHomotopy_natural]
      simp only [← Category.assoc]
      congr 1
    · simp only [rot, Category.assoc, whiskerRight_snd, lift_snd, whiskerRight_snd_assoc]
  let H : edgewiseSubdivision.obj K ⊗ (Δ[1] ⊗ T) ⟶ E :=
    reindexing.desc (Q := SimplexCategory.edgewise)
      (fun d x => rot d.len ≫ (m d.len x).map) fun d e θ x => by
        refine (congrArg (rot e.len ≫ ·) (hnat θ x)).trans ?_
        rw [← Category.assoc, hrot]
        exact Category.assoc _ _ _
  have hH : ∀ ⦃n : ℕ⦄ (x : K _⦋n⦌),
      edgewiseSubdivision.map (SSet.yonedaEquiv.symm x) ▷ _ ≫ H = rot n ≫ (m n x).map := fun n x =>
    reindexing.map_yoneda_desc (Q := SimplexCategory.edgewise) _ _ x
  refine ⟨s, H, ?_, ?_, ?_, ?_, ?_⟩
  · refine reindexing.hom_ext (Q := 𝟭 SimplexCategory) (T := K) fun n x => ?_
    change SSet.yonedaEquiv.symm x ▷ T ≫ s ≫ q = SSet.yonedaEquiv.symm x ▷ T ≫ g
    rw [reassoc_of% (hs x), CylinderFamily.map_comp, hbase, ← comp_whiskerRight_assoc,
      ← Category.assoc, targetIncl_cylinderEnd, Category.id_comp]
  · refine reindexing.hom_ext (Q := 𝟭 SimplexCategory) (T := K) fun n x => ?_
    change SSet.yonedaEquiv.symm x ▷ _ ≫ K ◁ T₀.ι ≫ s = SSet.yonedaEquiv.symm x ▷ _ ≫ s₀
    rw [← whisker_exchange_assoc, hs, whisker_exchange_assoc, CylinderFamily.map_restrict, hbase,
      ← comp_whiskerRight_assoc, ← Category.assoc, targetIncl_cylinderEnd, Category.id_comp]
  · refine reindexing.hom_ext (Q := SimplexCategory.edgewise) fun n x => ?_
    change edgewiseSubdivision.map (SSet.yonedaEquiv.symm x) ▷ _ ≫ _ =
      edgewiseSubdivision.map (SSet.yonedaEquiv.symm x) ▷ _ ≫ _
    rw [reassoc_of% (hH x), CylinderFamily.map_comp, hbase, ← whisker_exchange_assoc,
      ← comp_whiskerRight_assoc, edgewise_map_toSelf]
    simp only [← Category.assoc]
    refine congrArg (· ≫ g) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp [rot, cylinderHomotopy_cylinderEnd]
    · simp [rot]
  · refine reindexing.hom_ext (Q := SimplexCategory.edgewise) fun n x => ?_
    change edgewiseSubdivision.map (SSet.yonedaEquiv.symm x) ▷ _ ≫ _ =
      edgewiseSubdivision.map (SSet.yonedaEquiv.symm x) ▷ _ ≫ F
    rw [← whisker_exchange_assoc, hH, ← hbase x, ← CylinderFamily.map_band, ← Category.assoc]
    refine congrArg (· ≫ (m n x).map)
      (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, lift_fst, whiskerRight_fst, ← cylinderHomotopy_zero, ← Category.assoc,
        ← Category.assoc]
      congr 1
    · simp [rot]
  · refine reindexing.hom_ext (Q := SimplexCategory.edgewise) fun n x => ?_
    change edgewiseSubdivision.map (SSet.yonedaEquiv.symm x) ▷ _ ≫ _ =
      edgewiseSubdivision.map (SSet.yonedaEquiv.symm x) ▷ _ ≫ _
    rw [← whisker_exchange_assoc, hH, ← comp_whiskerRight_assoc, edgewise_map_toSelf,
      comp_whiskerRight_assoc, hs, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ (m n x).map)
      (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, lift_fst, Category.assoc, whiskerRight_fst, whiskerRight_fst_assoc,
        ← cylinderHomotopy_one, ← Category.assoc, ← Category.assoc]
      congr 1
    · simp [rot]

end InfinityCat
