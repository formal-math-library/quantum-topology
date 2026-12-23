/-
The branches of the curve of a nodal Riemann surface at its closed points.
-/
import Canon.Lemmas.GromovWitten.PointSurface.AlgebraMaps
import Canon.Lemmas.GromovWitten.PointSurface.Division
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.LocalizationBranches
import Canon.Lemmas.Unicity.Density

/-!
# The branches of the glued curve

The Taylor series at the one or two points of a nodal Riemann surface over a closed point of the
glued curve are the branches there.

## Main definitions

* `GromovWitten.regularTaylor`: the Taylor series of the regular functions.

## Main results

* `GromovWitten.LineCoordinate.hasBranches_localization`: the branches at the points of a part.
* `GromovWitten.LineCoordinate.hasBranches`: the branches at the closed points of the curve.
-/

open AlgebraicGeometry Filter Function Set StableMappingClass.Moduli FurtherNotions.StableMap
open scoped Manifold Topology PowerSeries

noncomputable section

namespace GromovWitten

variable {n : ℕ} {N : NodalCurve n}

section Taylor

variable {U : Set N.carrier}

/-- A regular function is the restriction of a holomorphic one. -/
theorem exists_mem_holomorphicFunctions (F : regularFunctions N U) :
    ∃ G ∈ holomorphicFunctions U, ∀ y : U, F.1 y = G y := by
  obtain ⟨G, h1, h2⟩ := F.2.1
  exact ⟨G, ⟨h1, fun y hy => (h2 ⟨y, hy⟩).1⟩, fun y => (h2 y).2.symm⟩

/-- The Taylor series of a function on an open part. -/
theorem taylorAt_extend (hU : IsOpen U) (x : U) {F : U → ℂ} {G : N.carrier → ℂ}
    (h : ∀ y : U, F y = G y) : taylorAt x.1 (extend Subtype.val F 0) = taylorAt x.1 G :=
  taylorAt_congr (eventually_of_mem (hU.mem_nhds x.2) fun y hy =>
    (Subtype.val_injective.extend_apply F 0 ⟨y, hy⟩).trans (h ⟨y, hy⟩))

/-- The Taylor series of the regular functions on an open part at a point of it. -/
def regularTaylor (hU : IsOpen U) (x : U) : regularFunctions N U →+* ℂ⟦X⟧ where
  toFun F := taylorAt x.1 (extend Subtype.val F.1 0)
  map_one' := (taylorAt_extend hU x fun _ => rfl).trans (taylorAt_const 1)
  map_mul' F F' := by
    obtain ⟨G, hG, h⟩ := exists_mem_holomorphicFunctions F
    obtain ⟨G', hG', h'⟩ := exists_mem_holomorphicFunctions F'
    rw [taylorAt_extend hU x h, taylorAt_extend hU x h', ← taylorAt_mul
      (eventually_mdifferentiableAt hU hG x.2) (eventually_mdifferentiableAt hU hG' x.2)]
    exact taylorAt_extend hU x fun y => congrArg₂ (· * ·) (h y) (h' y)
  map_zero' := (taylorAt_extend hU x fun _ => rfl).trans ((taylorAt_const 0).trans (map_zero _))
  map_add' F F' := by
    obtain ⟨G, hG, h⟩ := exists_mem_holomorphicFunctions F
    obtain ⟨G', hG', h'⟩ := exists_mem_holomorphicFunctions F'
    rw [taylorAt_extend hU x h, taylorAt_extend hU x h', ← taylorAt_add
      (eventually_mdifferentiableAt hU hG x.2) (eventually_mdifferentiableAt hU hG' x.2)]
    exact taylorAt_extend hU x fun y => congrArg₂ (· + ·) (h y) (h' y)

/-- The constant term is the value. -/
theorem constantCoeff_regularTaylor (hU : IsOpen U) (x : U) (F : regularFunctions N U) :
    PowerSeries.constantCoeff (regularTaylor hU x F) = F.1 x :=
  constantCoeff_taylorAt.trans (Subtype.val_injective.extend_apply F.1 0 x)

end Taylor

namespace LineCoordinate

variable {c : LineCoordinate N} {i : Fin 2}

/-- **The branches at the points of the parts**: the local ring at a point that is no node, or at
a node. -/
theorem hasBranches_localization {x : Fin 2 → c.part i}
    (hx : x 0 = x 1 ∨ s((x 0).1, (x 1).1) ∈ N.nodePairs)
    (hx' : ∀ {y z : c.part i}, s(y.1, z.1) ∈ N.nodePairs → y ∈ range x → z ∈ range x)
    {P : Ideal (regularFunctions N (c.part i))} [P.IsPrime]
    (hP : P = RingHom.ker (evalRegular (N := N) (x 0))) : HasBranches (Localization.AtPrime P) := by
  have hval (F : regularFunctions N (c.part i)) (j : Fin 2) : F.1 (x j) = F.1 (x 0) := by
    fin_cases j
    · rfl
    · exact hx.elim (fun h => congrArg F.1 h.symm) fun h => (F.2.2 _ _ h).symm
  let Z (j : Fin 2) : Set N.carrier :=
    {y ∈ c.part i | (y ∈ N.branchSet ∨ ∃ k, y = x k) ∧ y ≠ x j}
  have hZ (j) : (Z j).Finite :=
    ((N.finite_specialSet.subset subset_union_left).union (finite_range fun k => (x k).1)).subset
      fun y hy => hy.2.1.imp_right fun ⟨k, hk⟩ => ⟨k, hk.symm⟩
  have hmem {F : N.carrier → ℂ} (hF : F ∈ holomorphicFunctions (c.part i))
      (h0 : ∀ y ∈ Z 0 ∩ Z 1, F y = 0) (h1 : F (x 0) = F (x 1)) :
      (fun y : c.part i => F y) ∈ regularFunctions N (c.part i) := by
    refine ⟨⟨F, hF.1, fun y => ⟨hF.2 y y.2, rfl⟩⟩, fun y z hyz => ?_⟩
    by_cases hy : y ∈ range x
    · obtain ⟨j, rfl⟩ := hy
      obtain ⟨k, rfl⟩ := hx' hyz ⟨j, rfl⟩
      fin_cases j <;> fin_cases k <;> simp [h1]
    · have hz : z ∉ range x := fun h => hy (hx' (Sym2.eq_swap ▸ hyz) h)
      have h2 {w : c.part i} (h : w.1 ∈ N.branchSet) (hw : w ∉ range x) : F w = 0 :=
        h0 w (by
          have h3 (j) : w.1 ≠ x j := fun h => hw ⟨j, Subtype.ext h.symm⟩
          exact ⟨⟨w.2, .inl h, h3 0⟩, w.2, .inl h, h3 1⟩)
      exact (h2 (mem_branchSet_of_mem_nodePairs hyz).1 hy).trans
        (h2 (mem_branchSet_of_mem_nodePairs hyz).2 hz).symm
  have hmax (f : ℂ⟦X⟧) : f ∈ IsLocalRing.maximalIdeal ℂ⟦X⟧ ↔ PowerSeries.constantCoeff f = 0 := by
    rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  have hT (j) {F : regularFunctions N (c.part i)} {G : N.carrier → ℂ} (h : ∀ y, F.1 y = G y) :
      regularTaylor (c.isOpen_part i) (x j) F = taylorAt (x j).1 G :=
    taylorAt_extend (c.isOpen_part i) (x j) h
  have ht (j) : ∃ t ∈ P, IsLocalRing.maximalIdeal ℂ⟦X⟧ =
      Ideal.span {regularTaylor (c.isOpen_part i) (x j) t} ∧
        ∀ y : c.part i, y.1 ∉ connectedComponent (x j).1 → t.1 y = 0 := by
    obtain ⟨G, hG, h2, h3, h4, hd⟩ := c.exists_meromorphicOn_order_eq (hZ j) (fun y hy => hy.1)
      (x j).2 (fun h => h.2.2 rfl) 1 1
    replace hG : G ∈ holomorphicFunctions (c.part i) := ⟨hG, hd⟩
    have h5 := eventually_mdifferentiableAt (c.isOpen_part i) hG (x j).2
    have h6 {y} (hy : y ∈ Z j) : G y = 0 := apply_eq_zero_of_order_pos (hG.2 y hy.1)
      ((WithTop.coe_lt_coe.2 one_pos).trans_le (h3 y hy))
    have h7 (k) : G (x k) = 0 := by
      by_cases h : (x k).1 = x j
      · rw [h]
        exact apply_eq_zero_of_order_pos (hG.2 _ (x j).2) (h2 ▸ WithTop.coe_lt_coe.2 one_pos)
      · exact h6 ⟨(x k).2, .inr ⟨k, rfl⟩, h⟩
    have h8 (y) (hy : y ∈ Z 0 ∩ Z 1) : G y = 0 := by
      fin_cases j
      exacts [h6 hy.1, h6 hy.2]
    refine ⟨⟨fun y => G y, hmem hG h8 ((h7 0).trans (h7 1).symm)⟩, hP ▸ h7 0, ?_,
      fun y hy => h4 y hy⟩
    rw [hT j fun _ => rfl]
    obtain ⟨v, hv⟩ := (natCast_le_order_iff h5 1).1 h2.ge
    have hv0 : IsUnit v := by
      rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
      intro h
      obtain ⟨v', rfl⟩ := PowerSeries.X_dvd_iff.2 h
      have := (natCast_le_order_iff h5 2).2 ⟨v', by rw [hv]; ring⟩
      rw [h2] at this
      norm_cast at this
    rw [hv, pow_one, Ideal.span_singleton_mul_right_unit hv0, PowerSeries.maximalIdeal_eq_span_X]
  refine hasBranches_of_isLocalization (P := P) (V := fun _ => ℂ⟦X⟧)
    (r := fun j => regularTaylor (c.isOpen_part i) (x j)) (fun j => Ideal.ext fun F => ?_)
    (fun j => (ht j).imp fun t h => ⟨h.1, h.2.1⟩)
    (fun j b => ⟨algebraMap ℂ _ (PowerSeries.constantCoeff b), ?_⟩) (fun j s hs => ?_)
    fun {s a q b} hb hq => ?_
  · rw [Ideal.mem_comap, hmax, constantCoeff_regularTaylor, hval, hP]
    rfl
  · rw [hmax, map_sub, constantCoeff_regularTaylor]
    exact sub_self _
  · obtain ⟨t, -, h1, h2⟩ := ht j
    refine ⟨t, Subtype.ext (funext fun y => ?_), j, fun h => ?_⟩
    · by_cases hy : y.1 ∈ connectedComponent (x j).1
      · obtain ⟨G, hG, h3⟩ := exists_mem_holomorphicFunctions s
        rw [hT j h3, taylorAt_eq_zero_iff
          (eventually_mdifferentiableAt (c.isOpen_part i) hG (x j).2)] at hs
        exact mul_eq_zero_of_left ((h3 y).trans (apply_eq_zero_of_order_eq_top hG hs y.2 hy)) _
      · exact mul_eq_zero_of_right _ (h2 y hy)
    · exact IsDiscreteValuationRing.not_a_field ℂ⟦X⟧
        (h1.trans (Ideal.span_singleton_eq_bot.2 h))
  · obtain ⟨G, hG, h1⟩ := exists_mem_holomorphicFunctions s
    obtain ⟨G', hG', h2⟩ := exists_mem_holomorphicFunctions a
    choose u hu w hw h3 h4 h5 h6 using fun j => exists_mul_eq_mul (x j).2 hG hG' (b := b j)
      (by rw [← hT j h1, ← hT j h2, hb]) (hZ j) (fun y hy => hy.1) (fun h => h.2.2 rfl)
    have hq' (j) : PowerSeries.constantCoeff (b j) = q.1 (x 0) := by
      have := (hmax _).1 (hq j)
      rwa [map_sub, constantCoeff_regularTaylor, hval, sub_eq_zero] at this
    have h7 {F : Fin 2 → N.carrier → ℂ} {k : ℂ} (hF : ∀ j, F j (x j) = k)
        (h0 : ∀ j, ∀ y ∈ Z j, F j y = 0) :
        (F 0 + F 1) (x 0) = (F 0 + F 1) (x 1) ∧ ((F 0 + F 1) (x 0) = 0 → k = 0) := by
      by_cases h : (x 0).1 = x 1
      · have := hF 0
        rw [h] at this ⊢
        simp [this, hF 1]
      · simp [hF, h0 0 _ ⟨(x 1).2, .inr ⟨1, rfl⟩, Ne.symm h⟩, h0 1 _ ⟨(x 0).2, .inr ⟨0, rfl⟩, h⟩]
    have h8 {F : Fin 2 → N.carrier → ℂ} (h0 : ∀ j, ∀ y ∈ Z j, F j y = 0) (y) (hy : y ∈ Z 0 ∩ Z 1) :
        (F 0 + F 1) y = 0 := by simp [h0 0 y hy.1, h0 1 y hy.2]
    have hu0 (j) (y) (hy : y ∈ Z j) := (h5 j y hy).1
    have hw0 (j) (y) (hy : y ∈ Z j) := (h5 j y hy).2
    refine ⟨⟨fun y => (u 0 + u 1) y, hmem (add_mem (hu 0) (hu 1)) (h8 hu0) (h7 h3 hu0).1⟩,
      fun h => one_ne_zero ((h7 h3 hu0).2 (hP.le h)),
      ⟨fun y => (w 0 + w 1) y, hmem (add_mem (hw 0) (hw 1)) (h8 hw0)
        (h7 (fun j => (h4 j).trans (hq' j)) hw0).1⟩, Subtype.ext (funext fun y => ?_)⟩
    have h9 := h6 0 y.2
    have h10 := h6 1 y.2
    change (u 0 + u 1) y * a.1 y = s.1 y * (w 0 + w 1) y
    rw [h1, h2]
    simp only [Pi.mul_apply, Pi.add_apply] at h9 h10 ⊢
    linear_combination -h9 - h10

/-- The regular functions on a part are finitely generated. -/
theorem finiteType_regularFunctions (c : LineCoordinate N) (i : Fin 2) :
    Algebra.FiniteType ℂ (regularFunctions N (c.part i)) := by
  let f : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] regularFunctions N (c.part i) :=
    MvPolynomial.aeval fun _ => c.gluing.coord i
  have h : f.toRingHom.Finite := (IsFinite.SpecMap_iff _).1 (c.isFinite_linePoint_coord i)
  have h1 := h.finiteType.comp (RingHom.finiteType_algebraMap.2
    (inferInstance : Algebra.FiniteType ℂ (MvPolynomial (Fin 1) ℂ)))
  exact RingHom.finiteType_algebraMap.1 (f.comp_algebraMap ▸ h1)

/-- **The branches at the closed points of the curve of a nodal Riemann surface.** -/
theorem hasBranches {x : c.gluing.glued} (hx : IsClosed {x}) :
    HasBranches (c.gluing.glued.presheaf.stalk x) := by
  obtain ⟨i, y, rfl⟩ := c.gluing.exists_chart_eq x
  have := c.finiteType_regularFunctions i
  let P : Ideal (regularFunctions N (c.part i)) := y.asIdeal
  have : P.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal y).1 (by
    have := hx.preimage (c.gluing.chart i).continuous
    rwa [← Set.image_singleton, Set.preimage_image_eq _
      (c.gluing.chart i).isOpenEmbedding.injective] at this)
  obtain ⟨φ, hφ⟩ := Unicity.exists_algHom_ker_eq (k := ℂ) P
  obtain ⟨p, rfl⟩ := c.exists_eq_evalRegular φ
  refine hasBranches_stalk (c.gluing.chart i) (?_ : HasBranches (Localization.AtPrime P))
  by_cases h : ∃ q : c.part i, s(p.1, q.1) ∈ N.nodePairs
  · obtain ⟨q, hq⟩ := h
    refine hasBranches_localization (x := ![p, q]) (.inr hq) (fun {y z} hyz hy => ?_) hφ.symm
    simp only [Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union,
      mem_insert_iff, mem_singleton_iff, Subtype.ext_iff] at hy ⊢
    have h := N.eq_of_mem_nodePairs hyz hq (Sym2.mem_mk_left _ _) (Sym2.mem_iff.2 hy)
    exact Sym2.mem_iff.1 (h ▸ Sym2.mem_mk_right y.1 z.1)
  · refine hasBranches_localization (x := fun _ => p) (.inl rfl) (fun {y z} hyz hy => ?_) hφ.symm
    obtain ⟨_, rfl⟩ := hy
    exact (h ⟨z, hyz⟩).elim

end LineCoordinate

end GromovWitten
