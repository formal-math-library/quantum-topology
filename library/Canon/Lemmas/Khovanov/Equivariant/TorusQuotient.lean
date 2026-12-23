/-
The Borel construction of the projective line and the classifying space of the maximal torus.
-/
import Canon.Khovanov.UniversalFrobenius.Equivariant
import Canon.Lemmas.BorelConstruction.Chart
import Canon.Lemmas.BorelConstruction.UnitaryFrame
import Canon.Lemmas.Khovanov.Equivariant.Bundles
import Canon.Lemmas.MilnorJoin.EquivariantMaps
import Mathlib.Analysis.Complex.Circle
import Mathlib.Data.Nat.Pairing

/-!
# `EU(2) ×_{U(2)} ℂP^1` is `BU(1) × BU(1)` up to homotopy

The stabiliser of the line `[1 : 0]` in `U(2)` is the diagonal torus `T = U(1) × U(1)`, so the
Borel construction of the projective line is the orbit space of `T` on `EU(2)`.  The shares
`|g₀ⱼ|² |g₁ₖ|²` of a unitary matrix `g`, with the phases of the two entries, give a map
`EU(2) → ET` equivariant along `T ⊆ U(2)`, the join of two joins gives one back, and equivariant
maps into a join are equivariantly homotopic.

## Main definitions and results

* `MilnorJoin.prodPoint`: the point of `E(G × H)` of a pair of points of `E G` and `E H`.
* `KhovanovB.nonempty_homotopyEquiv_borelSpace_torus`: the homotopy equivalence.
-/

open Function Set Topology
open scoped unitInterval LinearAlgebra.Projectivization

namespace MilnorJoin

variable {G H : Type*} [Group G] [Group H]

open Classical in
/-- The point of the join of `G × H` with the weight `sᵢ tⱼ` and the coordinate `(gᵢ, hⱼ)` in the
position that pairs `i` and `j`. -/
noncomputable def prodPoint (x : Point G) (y : Point H) : Point (G × H) :=
  Point.mk (fun k => x.weight k.unpair.1 * y.weight k.unpair.2)
    (fun k => if x.weight k.unpair.1 * y.weight k.unpair.2 = 0 then 1
      else (x.coord k.unpair.1, y.coord k.unpair.2))
    (fun _ => mul_nonneg (x.weight_nonneg _) (y.weight_nonneg _))
    (((x.finite_support.prod y.finite_support).image fun p => Nat.pair p.1 p.2).subset
      fun k hk => ⟨k.unpair, ⟨left_ne_zero_of_mul hk, right_ne_zero_of_mul hk⟩,
        Nat.pair_unpair k⟩)
    (by
      rw [← finsum_comp_equiv Nat.pairEquiv, finsum_curry _
        ((x.finite_support.prod y.finite_support).subset fun p hp => ⟨
          left_ne_zero_of_mul (a := x.weight p.1) (b := y.weight p.2) (by
            simpa [Nat.pairEquiv_apply, Function.uncurry_def] using hp),
          right_ne_zero_of_mul (a := x.weight p.1) (b := y.weight p.2) (by
            simpa [Nat.pairEquiv_apply, Function.uncurry_def] using hp)⟩)]
      simp only [Nat.pairEquiv_apply, Function.uncurry_def, Nat.unpair_pair]
      calc ∑ᶠ (i : ℕ) (j : ℕ), x.weight i * y.weight j = ∑ᶠ i, x.weight i :=
            finsum_congr fun i => by
              rw [← mul_finsum', y.sum_weight, mul_one]
              exact y.finite_support
        _ = 1 := x.sum_weight)
    fun _ hk => if_pos hk

/-- The coordinates of the paired point where it has weight. -/
theorem prodPoint_coord {x : Point G} {y : Point H} {k : ℕ}
    (hk : (prodPoint x y).weight k ≠ 0) :
    (prodPoint x y).coord k = (x.coord k.unpair.1, y.coord k.unpair.2) :=
  if_neg hk

/-- The pairing is equivariant. -/
theorem prodPoint_smul (g : G) (h : H) (x : Point G) (y : Point H) :
    prodPoint (g • x) (h • y) = (g, h) • prodPoint x y := by
  ext1
  · rfl
  · funext k
    by_cases hk : (prodPoint x y).weight k = 0
    · rw [Point.coord_eq_one _ _ (show (prodPoint (g • x) (h • y)).weight k = 0 from hk),
        smul_coord, if_pos hk]
    · rw [prodPoint_coord (show (prodPoint (g • x) (h • y)).weight k ≠ 0 from hk),
        smul_coord_of_ne hk, prodPoint_coord hk, smul_coord_of_ne (left_ne_zero_of_mul hk),
        smul_coord_of_ne (right_ne_zero_of_mul hk), Prod.mk_mul_mk]

variable [TopologicalSpace G] [TopologicalSpace H]

/-- The pairing is continuous. -/
theorem continuous_prodPoint :
    Continuous fun p : Point G × Point H => prodPoint p.1 p.2 := by
  refine continuous_iff.2 fun k => ⟨((continuous_weight _).comp continuous_fst).mul
    ((continuous_weight _).comp continuous_snd), ?_⟩
  exact (((continuousOn_coord _).comp continuous_fst.continuousOn
    fun p hp => left_ne_zero_of_mul hp).prodMk ((continuousOn_coord _).comp
      continuous_snd.continuousOn fun p hp => right_ne_zero_of_mul hp)).congr
    fun p hp => prodPoint_coord hp

end MilnorJoin

namespace ContinuousMap

/-- A homotopy that is constant on the fibres of a quotient map descends. -/
theorem homotopic_of_quotient {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {q : A → B}
    (hq : IsQuotientMap fun p : I × A => (p.1, q p.2)) {h : A × I → B} (hc : Continuous h)
    (hwell : ∀ (r : I) a a', q a = q a' → h (a, r) = h (a', r)) {f₀ f₁ : C(B, B)}
    (h₀ : ∀ a, h (a, 0) = f₀ (q a)) (h₁ : ∀ a, h (a, 1) = f₁ (q a)) : f₀.Homotopic f₁ := by
  let k : C(I × A, B) := ⟨fun p => h (p.2, p.1), hc.comp (continuous_snd.prodMk continuous_fst)⟩
  let g : C(I × A, I × B) := ⟨_, hq.continuous⟩
  have hk : Function.FactorsThrough k g := fun p p' e => by
    obtain ⟨r, a⟩ := p
    obtain ⟨r', a'⟩ := p'
    obtain ⟨rfl, e'⟩ : r = r' ∧ q a = q a' := Prod.mk.injEq .. ▸ e
    exact hwell _ _ _ e'
  have key : ∀ r a, IsQuotientMap.lift (f := g) hq k hk (r, q a) = h (a, r) := fun r a =>
    DFunLike.congr_fun (IsQuotientMap.lift_comp (f := g) hq k hk) (r, a)
  have hs : ∀ b, ∃ a, q a = b := fun b => by
    obtain ⟨p, hp⟩ := hq.surjective (0, b)
    exact ⟨p.2, congrArg Prod.snd hp⟩
  refine ⟨⟨IsQuotientMap.lift (f := g) hq k hk, fun b => ?_, fun b => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := hs b
    exact (key 0 a).trans (h₀ a)
  · obtain ⟨a, rfl⟩ := hs b
    exact (key 1 a).trans (h₁ a)

end ContinuousMap

namespace KhovanovB

open MulAction MilnorJoin BorelChart

/-- The diagonal torus of `U(2)`. -/
noncomputable def torusHom : Circle × Circle →* Matrix.unitaryGroup (Fin 2) ℂ where
  toFun t := ⟨!![(t.1 : ℂ), 0; 0, t.2], by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.conj_mul',
        Circle.norm_coe]⟩
  map_one' := Subtype.ext (by simp [Matrix.one_fin_two])
  map_mul' s t := Subtype.ext (by simp)

/-- The diagonal torus is continuous. -/
theorem continuous_torusHom : Continuous torusHom := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j
  exacts [continuous_subtype_val.comp continuous_fst, continuous_const, continuous_const,
    continuous_subtype_val.comp continuous_snd]

/-- The phase of a complex number, `1` at zero. -/
noncomputable def phase (z : ℂ) : Circle :=
  if h : z = 0 then 1 else ⟨z / ‖z‖, mem_sphere_zero_iff_norm.2 (by simp [h])⟩

/-- The phase of a number that is not zero. -/
theorem coe_phase {z : ℂ} (h : z ≠ 0) : (phase z : ℂ) = z / ‖z‖ :=
  congrArg Subtype.val (dif_neg h)

/-- The phase is continuous away from zero. -/
theorem continuousOn_phase : ContinuousOn phase {z | z ≠ 0} := by
  refine (Topology.IsInducing.subtypeVal.continuousOn_iff).2 ?_
  exact (continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
    fun z hz => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)).congr fun z hz => coe_phase hz

/-- The phase of a translate. -/
theorem phase_circle_mul (a : Circle) {z : ℂ} (h : z ≠ 0) : phase (a * z) = a * phase z := by
  refine Subtype.ext ?_
  rw [coe_phase (mul_ne_zero (Circle.coe_ne_zero a) h), Circle.coe_mul, coe_phase h, norm_mul,
    Circle.norm_coe, one_mul, mul_div_assoc]

/-- A unitary matrix has rows of length one. -/
theorem normSq_row (g : Matrix.unitaryGroup (Fin 2) ℂ) (i : Fin 2) :
    Complex.normSq (g.1 i 0) + Complex.normSq (g.1 i 1) = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 g.2) i) i
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.mul_conj] at h
  exact_mod_cast h

/-- An equivariant map from `EU(2)` to the join of the torus. -/
theorem exists_map_torus :
    ∃ R : C(Point (Matrix.unitaryGroup (Fin 2) ℂ), Point (Circle × Circle)),
      ∀ t e, R (torusHom t • e) = t • R e := by
  let col : Fin 4 → Fin 2 × Fin 2 := (finProdFinEquiv (m := 2) (n := 2)).symm
  have hrow : ∀ (t : Circle × Circle) (g : Matrix.unitaryGroup (Fin 2) ℂ) (j : Fin 2),
      (torusHom t * g).1 0 j = t.1 * g.1 0 j ∧ (torusHom t * g).1 1 j = t.2 * g.1 1 j :=
    fun t g j => ⟨by simp [torusHom, Matrix.mul_apply, Fin.sum_univ_two],
      by simp [torusHom, Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hc : ∀ i j, Continuous fun g : Matrix.unitaryGroup (Fin 2) ℂ => g.1 i j := fun i j =>
    continuous_subtype_val.matrix_elem i j
  refine exists_map_of_shares torusHom
    (fun a g => Complex.normSq (g.1 0 (col a).1) * Complex.normSq (g.1 1 (col a).2))
    (fun a g => (phase (g.1 0 (col a).1), phase (g.1 1 (col a).2)))
    (fun a => (Complex.continuous_normSq.comp (hc _ _)).mul
      (Complex.continuous_normSq.comp (hc _ _)))
    (fun a g => mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
    (fun g => ?_) (fun a t g => ?_) (fun a => ?_) fun a t g hg => ?_
  · rw [← (finProdFinEquiv (m := 2) (n := 2)).sum_comp, Fintype.sum_prod_type]
    simp only [col, Equiv.symm_apply_apply, Fin.sum_univ_two, ← mul_add, normSq_row, mul_one]
  · simp [(hrow t g _).1, (hrow t g _).2, Circle.normSq_coe]
  · exact (continuousOn_phase.comp (hc _ _).continuousOn
      fun g hg h => left_ne_zero_of_mul hg (Complex.normSq_eq_zero.2 h)).prodMk
        (continuousOn_phase.comp (hc _ _).continuousOn
          fun g hg h => right_ne_zero_of_mul hg (Complex.normSq_eq_zero.2 h))
  · rw [(hrow t g _).1, (hrow t g _).2,
      phase_circle_mul _ fun h => left_ne_zero_of_mul hg (Complex.normSq_eq_zero.2 h),
      phase_circle_mul _ fun h => right_ne_zero_of_mul hg (Complex.normSq_eq_zero.2 h),
      Prod.mk_mul_mk]

/-- The torus fixes `[1 : 0]`. -/
theorem torusHom_smul_basePoint (t : Circle × Circle) : torusHom t • basePoint = basePoint := by
  rw [basePoint, Projectivization.smul_mk]
  refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨(t.1 : ℂ), ?_⟩
  funext i
  fin_cases i <;> simp [torusHom, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Submonoid.smul_def]

/-- The stabiliser of `[1 : 0]` is the torus. -/
theorem exists_torusHom_eq {g : Matrix.unitaryGroup (Fin 2) ℂ} (h : g • basePoint = basePoint) :
    ∃ t, torusHom t = g := by
  rw [basePoint, Projectivization.smul_mk] at h
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).1 h
  have h10 : g.1 1 0 = 0 := by
    have h1 := congrFun hc 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Submonoid.smul_def] at h1
    exact h1.symm
  have hg := UnitaryFrame.unitary_eq g
  have h01 : g.1 0 1 = 0 := by
    have := congrFun (congrFun hg 0) 1
    simpa [h10] using this
  have h0 := normSq_row g 0
  have h1 := normSq_row g 1
  rw [h01, map_zero, add_zero] at h0
  rw [h10, map_zero, zero_add] at h1
  have hm : ∀ z : ℂ, Complex.normSq z = 1 → z ∈ Submonoid.unitSphere ℂ := fun z hz => by
    rw [Complex.normSq_eq_norm_sq, sq_eq_one_iff] at hz
    simpa [Submonoid.unitSphere] using hz.resolve_right (by linarith [norm_nonneg z])
  refine ⟨(⟨_, hm _ h0⟩, ⟨_, hm _ h1⟩), Subtype.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torusHom, h10, h01]

/-- The class of a point of `EU(2)` with the line `[1 : 0]`. -/
noncomputable def overBasePoint : C(Point (Matrix.unitaryGroup (Fin 2) ℂ),
    borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ))) :=
  ⟨fun e => BorelConstruction.mk e basePoint,
    BorelChart.continuous_mk.comp (continuous_id.prodMk continuous_const)⟩

/-- The point of `EU(2)` over `[1 : 0]` in the class of a pair of a point and a vector. -/
noncomputable def moveToBasePoint : C(Point (Matrix.unitaryGroup (Fin 2) ℂ) ×
    {v : Fin 2 → ℂ // v ≠ 0}, Point (Matrix.unitaryGroup (Fin 2) ℂ)) :=
  ⟨fun p => (UnitaryFrame.frame (p.2, ⟨1, one_ne_zero⟩))⁻¹ • p.1,
    ((UnitaryFrame.continuous_frame.comp (continuous_snd.prodMk continuous_const)).inv).smul
      continuous_fst⟩

/-- The moved point represents the class. -/
theorem overBasePoint_moveToBasePoint (e : Point (Matrix.unitaryGroup (Fin 2) ℂ))
    (v : {v : Fin 2 → ℂ // v ≠ 0}) :
    overBasePoint (moveToBasePoint (e, v)) =
      BorelConstruction.mk e (Projectivization.mk ℂ v.1 v.2) := by
  set g := UnitaryFrame.frame (v, ⟨1, one_ne_zero⟩) with hg
  have h : g • basePoint = Projectivization.mk ℂ v.1 v.2 := by
    rw [basePoint, Projectivization.smul_mk]
    refine (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2 ⟨(UnitaryFrame.length v.1 : ℂ)⁻¹, ?_⟩
    funext i
    fin_cases i <;> simp [hg, UnitaryFrame.frame, UnitaryFrame.frameMatrix, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Submonoid.smul_def, div_eq_inv_mul]
  rw [← h]
  exact (mk_smul_smul g _ basePoint).symm.trans
    (congrArg (fun e => BorelConstruction.mk e (g • basePoint)) (smul_inv_smul g e))

/-- `EU(2) → EU(2) ×_{U(2)} ℂP^1` over `[1 : 0]` is a quotient map, also times an interval. -/
theorem isQuotientMap_overBasePoint :
    IsQuotientMap overBasePoint ∧
      IsQuotientMap fun p : I × Point (Matrix.unitaryGroup (Fin 2) ℂ) =>
        (p.1, overBasePoint p.2) := by
  have hq : IsOpenQuotientMap fun p : Point (Matrix.unitaryGroup (Fin 2) ℂ) ×
      {v : Fin 2 → ℂ // v ≠ 0} => overBasePoint (moveToBasePoint p) := by
    rw [show (fun p => overBasePoint (moveToBasePoint p)) = (fun p : Point
      (Matrix.unitaryGroup (Fin 2) ℂ) × ℙ ℂ (Fin 2 → ℂ) => BorelConstruction.mk p.1 p.2) ∘
        Prod.map id (fun v : {v : Fin 2 → ℂ // v ≠ 0} => Projectivization.mk ℂ v.1 v.2) from
      funext fun p => overBasePoint_moveToBasePoint p.1 p.2]
    exact BorelChart.isOpenQuotientMap_mk.comp
      (IsOpenQuotientMap.id.prodMap GVectorBundle.isOpenQuotientMap_projectivization_mk)
  exact ⟨IsQuotientMap.of_comp moveToBasePoint.continuous overBasePoint.continuous
      hq.isQuotientMap,
    IsQuotientMap.of_comp (continuous_id.prodMap moveToBasePoint.continuous)
      (continuous_fst.prodMk (overBasePoint.continuous.comp continuous_snd))
      (IsOpenQuotientMap.id.prodMap hq).isQuotientMap⟩

/-- Two points over `[1 : 0]` have one class exactly when the torus moves one to the other. -/
theorem exists_torusHom_smul_eq {e e' : Point (Matrix.unitaryGroup (Fin 2) ℂ)}
    (h : overBasePoint e = overBasePoint e') : ∃ t, torusHom t • e = e' := by
  obtain ⟨g, hg, hℓ⟩ := mk_eq_mk_iff.1 h
  obtain ⟨t, rfl⟩ := exists_torusHom_eq hℓ
  exact ⟨t, hg⟩

/-- The torus keeps the classes over `[1 : 0]`. -/
theorem overBasePoint_torusHom_smul (t : Circle × Circle)
    (e : Point (Matrix.unitaryGroup (Fin 2) ℂ)) :
    overBasePoint (torusHom t • e) = overBasePoint e :=
  (mk_eq_mk_iff.2 ⟨torusHom t, rfl, torusHom_smul_basePoint t⟩).symm

/-- **`EU(2) ×_{U(2)} ℂP^1` is homotopy equivalent to `BU(1) × BU(1)`.** -/
theorem nonempty_homotopyEquiv_borelSpace_torus :
    Nonempty (ContinuousMap.HomotopyEquiv
      (borelSpace (Matrix.unitaryGroup (Fin 2) ℂ) (ℙ ℂ (Fin 2 → ℂ)))
      (Base Circle × Base Circle)) := by
  obtain ⟨R, hR⟩ := exists_map_torus
  let pair : C(Point (Matrix.unitaryGroup (Fin 2) ℂ), Point Circle × Point Circle) :=
    ⟨fun e => (mapFun (MonoidHom.fst Circle Circle) (R e),
      mapFun (MonoidHom.snd Circle Circle) (R e)),
      ((continuous_mapFun continuous_fst).comp R.continuous).prodMk
        ((continuous_mapFun continuous_snd).comp R.continuous)⟩
  have hpair : ∀ t e, pair (torusHom t • e) = (t.1 • (pair e).1, t.2 • (pair e).2) := fun t e =>
    Prod.ext ((congrArg _ (hR t e)).trans (mapFun_smul _ t _))
      ((congrArg _ (hR t e)).trans (mapFun_smul _ t _))
  let join : C(Point Circle × Point Circle, Point (Matrix.unitaryGroup (Fin 2) ℂ)) :=
    ⟨fun p => mapFun torusHom (prodPoint p.1 p.2),
      (continuous_mapFun continuous_torusHom).comp continuous_prodPoint⟩
  have hjoin : ∀ (t : Circle × Circle) p,
      join (t.1 • p.1, t.2 • p.2) = torusHom t • join p := fun t p =>
    (congrArg (mapFun torusHom) (prodPoint_smul _ _ _ _)).trans (mapFun_smul _ t _)
  have hπ : IsOpenQuotientMap (Prod.map (MilnorJoin.proj Circle) (MilnorJoin.proj Circle)) :=
    IsOpenQuotientMap.prodMap ⟨surjective_proj, MilnorJoin.continuous_proj, isOpenMap_proj⟩
      ⟨surjective_proj, MilnorJoin.continuous_proj, isOpenMap_proj⟩
  let π : C(Point Circle × Point Circle, Base Circle × Base Circle) := ⟨_, hπ.continuous⟩
  have hπeq : ∀ p p', π p = π p' → ∃ t : Circle × Circle, (t.1 • p'.1, t.2 • p'.2) = p := by
    intro p p' h
    obtain ⟨a, ha⟩ := proj_eq_proj_iff.1 (congrArg Prod.fst h)
    obtain ⟨b, hb⟩ := proj_eq_proj_iff.1 (congrArg Prod.snd h)
    exact ⟨(a, b), Prod.ext ha hb⟩
  have hπsmul : ∀ (t : Circle × Circle) p, π (t.1 • p.1, t.2 • p.2) = π p := fun t p =>
    Prod.ext (proj_eq_proj_iff.2 ⟨t.1, rfl⟩) (proj_eq_proj_iff.2 ⟨t.2, rfl⟩)
  let F := IsQuotientMap.lift (f := overBasePoint) isQuotientMap_overBasePoint.1 (π.comp pair)
    fun e e' h => by
      obtain ⟨t, rfl⟩ := exists_torusHom_smul_eq h
      show π (pair e) = π (pair (torusHom t • e))
      rw [hpair, hπsmul]
  have hF : ∀ e, F (overBasePoint e) = π (pair e) := fun e =>
    show (F.comp overBasePoint) e = (π.comp pair) e by
      rw [show F.comp overBasePoint = π.comp pair from IsQuotientMap.lift_comp ..]
  let K := IsQuotientMap.lift (f := π) hπ.isQuotientMap (overBasePoint.comp join) fun p p' h => by
    obtain ⟨t, rfl⟩ := hπeq p p' h
    show overBasePoint (join _) = overBasePoint (join p')
    rw [hjoin, overBasePoint_torusHom_smul]
  have hK : ∀ p, K (π p) = overBasePoint (join p) := fun p =>
    show (K.comp π) p = (overBasePoint.comp join) p by
      rw [show K.comp π = overBasePoint.comp join from IsQuotientMap.lift_comp ..]
  refine ⟨⟨F, K, ?_, ?_⟩⟩
  · -- both maps of `EU(2)` are equivariant along the torus
    let : MulAction (Circle × Circle) (Point (Matrix.unitaryGroup (Fin 2) ℂ)) :=
      MulAction.compHom _ torusHom
    obtain ⟨h, hc, hh, h0, h1⟩ := exists_equivariant_homotopy torusHom
      (join.continuous.comp pair.continuous) continuous_id
      (fun t e => (congrArg join (hpair t e)).trans (hjoin t _)) fun _ _ => rfl
    refine ContinuousMap.homotopic_of_quotient isQuotientMap_overBasePoint.2
      (h := fun p => overBasePoint (h p)) (overBasePoint.continuous.comp hc)
      (fun r e e' he => ?_) (fun e => ?_) fun e => congrArg overBasePoint (h1 e)
    · obtain ⟨t, rfl⟩ := exists_torusHom_smul_eq he
      show overBasePoint (h (e, r)) = overBasePoint (h (t • e, r))
      rw [hh, overBasePoint_torusHom_smul]
    · show overBasePoint (h (e, 0)) = K (F (overBasePoint e))
      rw [hF, hK, h0]
      rfl
  · let : MulAction (Circle × Circle) (Point Circle × Point Circle) :=
      { smul := fun t p => (t.1 • p.1, t.2 • p.2)
        one_smul := fun p => Prod.ext (one_smul _ p.1) (one_smul _ p.2)
        mul_smul := fun s t p => Prod.ext (mul_smul _ _ p.1) (mul_smul _ _ p.2) }
    have hc' := pair.continuous.comp join.continuous
    obtain ⟨a, hac, ha, ha0, ha1⟩ := exists_equivariant_homotopy (MonoidHom.fst Circle Circle)
      (continuous_fst.comp hc') continuous_fst
      (fun t p => congrArg Prod.fst ((congrArg pair (hjoin t p)).trans (hpair t _)))
      fun _ _ => rfl
    obtain ⟨b, hbc, hb, hb0, hb1⟩ := exists_equivariant_homotopy (MonoidHom.snd Circle Circle)
      (continuous_snd.comp hc') continuous_snd
      (fun t p => congrArg Prod.snd ((congrArg pair (hjoin t p)).trans (hpair t _)))
      fun _ _ => rfl
    refine ContinuousMap.homotopic_of_quotient (IsOpenQuotientMap.id.prodMap hπ).isQuotientMap
      (h := fun p => π (a p, b p)) (π.continuous.comp (hac.prodMk hbc))
      (fun r p p' hp => ?_) (fun p => ?_) fun p => ?_
    · obtain ⟨t, rfl⟩ := hπeq p p' hp
      show π (a (t • p', r), b (t • p', r)) = π (a (p', r), b (p', r))
      rw [ha, hb]
      exact hπsmul t (a (p', r), b (p', r))
    · show π (a (p, 0), b (p, 0)) = F (K (π p))
      rw [hK, hF, ha0, hb0]
      rfl
    · show π (a (p, 1), b (p, 1)) = π p
      rw [ha1, hb1]

end KhovanovB
