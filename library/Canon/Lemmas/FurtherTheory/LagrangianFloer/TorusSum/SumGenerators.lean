/-
Standard generators of the fundamental group of the connected sum of a surface and a torus.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TorusSum.SurfaceGroup
import Canon.Lemmas.Surface.SurfaceRelator

/-!
# Generators of the connected sum of a surface and a torus

Free generators of the group of `Σ ∖ {z}` and the two loops along the factors of the torus are free
generators of the group of `Σ# ∖ {w}`.
-/

open Set Topology FundamentalGroup

noncomputable section

namespace FurtherTheory.LagrangianFloer.TorusSum

/-- The relator of a surface is that of a surface with one handle less times a commutator. -/
theorem surfaceRelator_succ_eq (n : ℕ) : Surface.surfaceRelator (n + 1) =
    FreeGroup.map (Sum.map Fin.castSucc Fin.castSucc) (Surface.surfaceRelator n) *
      (.of (.inl (Fin.last n)) * .of (.inr (Fin.last n)) * (.of (.inl (Fin.last n)))⁻¹ *
        (.of (.inr (Fin.last n)))⁻¹) := by
  rw [Surface.surfaceRelator, List.ofFn_succ', List.concat_eq_append, List.prod_append,
    List.prod_singleton, Surface.surfaceRelator, map_list_prod, List.map_ofFn]
  congr 3

variable {Y : Type*} [TopologicalSpace Y] [T1Space Y] {b : ℂ × ℝ → Y} {U : Set Y} {g : ℕ}

theorem exists_generators (hb : IsOpenEmbedding b) (h : Fits b U {1 / 2})
    [PathConnectedSpace ↥(U \ {b 0})]
    (ψ : FreeGroup (Fin g ⊕ Fin g) ≃* FundamentalGroup _ (nearBall hb h rfl)) :
    ∃ e : FreeGroup (Fin (g + 1) ⊕ Fin (g + 1)) ≃*
        FundamentalGroup _ (inclusion b U {1 / 2} (nearBall hb h rfl)),
      (∀ s : Fin g ⊕ Fin g, e (.of (s.map Fin.castSucc Fin.castSucc)) =
        FundamentalGroup.map (inclusion b U {1 / 2}) (nearBall hb h rfl) (ψ (.of s))) ∧
      e (.of (.inl (Fin.last g))) = gridClass hb h rfl (fromPath (.mk rowLoop)) ∧
      e (.of (.inr (Fin.last g))) = gridClass hb h rfl (fromPath (.mk columnLoop)) := by
  let i := FundamentalGroup.map (inclusion b U {1 / 2}) (nearBall hb h rfl)
  let x := gridClass hb h rfl (fromPath (.mk rowLoop))
  let y := gridClass hb h rfl (fromPath (.mk columnLoop))
  let P := FundamentalGroup _ (inclusion b U {1 / 2} (nearBall hb h rfl))
  let e : FreeGroup (Fin (g + 1) ⊕ Fin (g + 1)) →* P := FreeGroup.lift
    (Sum.elim (Fin.snoc (α := fun _ => P) (fun j => i (ψ (.of (.inl j)))) x)
      (Fin.snoc (α := fun _ => P) (fun j => i (ψ (.of (.inr j)))) y))
  have he1 : ∀ s : Fin g ⊕ Fin g, e (.of (s.map Fin.castSucc Fin.castSucc)) = i (ψ (.of s)) := by
    rintro (s | s) <;> simp [e, Fin.snoc_castSucc]
  have he2 : e (.of (.inl (Fin.last g))) = x := by simp [e, Fin.snoc_last]
  have he3 : e (.of (.inr (Fin.last g))) = y := by simp [e, Fin.snoc_last]
  obtain ⟨k, ⟨hk1, hk2, hk3⟩, -⟩ := existsUnique_monoidHom_surface hb h
    ((FreeGroup.map (Sum.map Fin.castSucc Fin.castSucc)).comp ψ.symm.toMonoidHom)
    (.of (.inl (Fin.last g))) (.of (.inr (Fin.last g)))
  have h1 : k.comp e = MonoidHom.id _ := by
    have hk : ∀ s : Fin g ⊕ Fin g, k (e (.of (s.map Fin.castSucc Fin.castSucc))) =
        .of (s.map Fin.castSucc Fin.castSucc) := fun s => by
      rw [he1]
      refine (DFunLike.congr_fun hk1 _).trans ?_
      show FreeGroup.map _ (ψ.symm (ψ (.of s))) = _
      rw [ψ.symm_apply_apply, FreeGroup.map.of]
    refine FreeGroup.ext_hom _ _ fun s => ?_
    rcases s with s | s <;> induction s using Fin.lastCases with
      | last => first | exact (congrArg k he2).trans hk2 | exact (congrArg k he3).trans hk3
      | cast s => first | exact hk (.inl s) | exact hk (.inr s)
  have h2 : e.comp k = MonoidHom.id _ := by
    obtain ⟨k₀, -, hk₀⟩ := existsUnique_monoidHom_surface hb h i x y
    rw [hk₀ (e.comp k) ⟨?_, ?_, ?_⟩, hk₀ (MonoidHom.id _) ⟨rfl, rfl, rfl⟩]
    · rw [MonoidHom.comp_assoc, hk1, ← MonoidHom.comp_assoc]
      have : e.comp (FreeGroup.map (Sum.map Fin.castSucc Fin.castSucc)) = i.comp ψ.toMonoidHom :=
        FreeGroup.ext_hom _ _ fun s => by
          show e (FreeGroup.map _ (.of s)) = _
          rw [FreeGroup.map.of, he1]
          rfl
      rw [this, MonoidHom.comp_assoc]
      exact MonoidHom.ext fun p => congrArg i (ψ.apply_symm_apply p)
    · exact (congrArg e hk2).trans he2
    · exact (congrArg e hk3).trans he3
  exact ⟨MonoidHom.toMulEquiv e k h1 h2, he1, he2, he3⟩

/-! ### The loop around `w` -/

/-- A loop that represents a closed curve is carried to the curve by a path. -/
theorem exists_path_of_representsLoop {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    {c : FundamentalGroup X x₀} {γ : C(Circle, X)} (h : RepresentsLoop c γ) (p : Path x₁ x₁)
    (hp : ∀ t : unitInterval, γ (Circle.exp (2 * Real.pi * t)) = p t) :
    ∃ q : Path x₀ x₁, fundamentalGroupMulEquivOfPath q c = fromPath (.mk p) := by
  obtain rfl : γ 1 = x₁ := by simpa using hp 0
  obtain ⟨q, hq⟩ := h
  refine ⟨q, hq.trans (congrArg (fun p => fromPath (.mk p)) (Path.ext (funext fun t => hp t)))⟩

/-- A closed curve of nonzero numbers times a nonzero number. -/
def scale (a : {z : ℂ // z ≠ 0}) (σ : C(Circle, {z : ℂ // z ≠ 0})) : C(Circle, {z : ℂ // z ≠ 0}) where
  toFun u := ⟨a * σ u, mul_ne_zero a.2 (σ u).2⟩
  continuous_toFun := by fun_prop

theorem homotopic_scale {X : Type*} [TopologicalSpace X] (κ : C({z : ℂ // z ≠ 0}, X))
    (a : {z : ℂ // z ≠ 0}) (σ : C(Circle, {z : ℂ // z ≠ 0})) :
    (κ.comp (scale a σ)).Homotopic (κ.comp σ) := by
  have hc : IsPathConnected ({0}ᶜ : Set ℂ) :=
    isPathConnected_compl_singleton_of_one_lt_rank (by simp [Complex.rank_real_complex]) 0
  obtain ⟨γ⟩ := (isPathConnected_iff_pathConnectedSpace.1 hc).joined ⟨a.1, a.2⟩ ⟨1, one_ne_zero⟩
  refine ⟨{
    toFun := fun q => κ ⟨(γ q.1 : ℂ) * σ q.2, mul_ne_zero (γ q.1).2 (σ q.2).2⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun u => ?_
    map_one_left := fun u => ?_ }⟩
  · simp [scale]
  · simp

/-- The conjugate of a point of the circle. -/
def starCircle : C(Circle, {z : ℂ // z ≠ 0}) where
  toFun u := ⟨star (u : ℂ), star_ne_zero.2 u.coe_ne_zero⟩
  continuous_toFun := by fun_prop

/-- The clockwise loop at `(i, i)` around `(-1, -1)` is the loop around `w`. -/
theorem representsLoop_outerLoop :
    RepresentsLoop (fromPath (.mk outerLoop)) (nearNegOne.comp starCircle) := by
  refine (representsLoop_fromPath outerLoop (nearNegOne.comp (scale ⟨⟨-1, -1⟩, vec_ne (by norm_num) _⟩
    starCircle)) fun t => ?_).of_homotopic (homotopic_scale _ _ _)
  refine congrArg nearNegOne (Subtype.ext ?_)
  rw [Path.turn_apply]
  show (⟨-1, -1⟩ : ℂ) * star (Circle.exp (2 * Real.pi * t) : ℂ) = _
  refine Complex.ext ?_ ?_
  · rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Circle.re_exp,
      Circle.im_exp, Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
    ring
  · rw [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Circle.re_exp,
      Circle.im_exp, Complex.add_im, Complex.smul_im, Complex.smul_im, smul_eq_mul, smul_eq_mul]
    ring

theorem representsLoop_meridian (hb : IsOpenEmbedding b) (h : Fits b U {1 / 2}) :
    RepresentsLoop (gridClass hb h rfl (fromPath (.mk outerLoop))) (meridian b U) :=
  representsLoop_outerLoop.map_of_eq (gridInclusion b U (J := {1 / 2}) rfl)
    (gridInclusion_gridBase hb h rfl)

/-- The punctured disc around the base point of the surface. -/
def discInclusion (hb : IsOpenEmbedding b) (h : ∀ z : ℂ, b (z, 0) ∈ U) :
    C({z : ℂ // z ≠ 0}, ↥(U \ {b 0})) where
  toFun z := ⟨b (z, 0), h z, hb.injective.ne fun h' => z.2 (congrArg Prod.fst h')⟩
  continuous_toFun := (hb.continuous.comp (by fun_prop)).subtype_mk _

theorem evert_level (z : ℂ) : evert (z, 0) = ((Complex.normSq z)⁻¹ • star z, 0) := by
  simp [evert]

/-- The two circles around the centres of the balls are glued. -/
theorem evert_turn (t : unitInterval) :
    (ballPoint.1 * star (Circle.exp (2 * Real.pi * t) : ℂ), (0 : ℝ)) =
      evert ((cornerTurn t).1, 0) := by
  have h := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
  have hre := Circle.re_exp (2 * Real.pi * t)
  have him := Circle.im_exp (2 * Real.pi * t)
  rw [show (cornerTurn t).1 = Real.cos (2 * Real.pi * t) • (⟨1, 1⟩ : ℂ) +
    Real.sin (2 * Real.pi * t) • ⟨-1, 1⟩ from rfl, ballPoint, evert_level, evert_level]
  generalize Circle.exp (2 * Real.pi * t) = u at hre him ⊢
  generalize Real.cos (2 * Real.pi * t) = c at h hre ⊢
  generalize Real.sin (2 * Real.pi * t) = s at h him ⊢
  have h1 : Complex.normSq (⟨1, 1⟩ : ℂ) = 2 := by rw [Complex.normSq_mk]; norm_num
  have h2 : c • (⟨1, 1⟩ : ℂ) + s • ⟨-1, 1⟩ = ⟨c - s, c + s⟩ := by
    refine Complex.ext ?_ ?_ <;> simp [sub_eq_add_neg]
  have h3 : Complex.normSq ⟨c - s, c + s⟩ = 2 := by
    rw [Complex.normSq_mk]
    linear_combination 2 * h
  rw [h1, h2, h3]
  refine Prod.ext (Complex.ext ?_ ?_) rfl
  · simp [hre, him]
    ring
  · simp [hre, him]
    ring

theorem exists_path_centreLoop (hb : IsOpenEmbedding b) (h : Fits b U {1 / 2})
    (hU : ∀ z : ℂ, b (z, 0) ∈ U) {y₀ : ↥(U \ {b 0})} {c : FundamentalGroup _ y₀}
    (hc : RepresentsLoop c ((discInclusion hb hU).comp starCircle)) :
    ∃ q : Path y₀ (nearBall hb h rfl), FundamentalGroup.map (inclusion b U {1 / 2}) _
      (fundamentalGroupMulEquivOfPath q c) = gridClass hb h rfl (fromPath (.mk centreLoop)) := by
  let a : {z : ℂ // z ≠ 0} := ⟨ballPoint.1, fun h0 => ballPoint_ne (Prod.ext h0 (by
    simp [ballPoint, evert]))⟩
  have ha : ∀ t : unitInterval, b ((scale a starCircle (Circle.exp (2 * Real.pi * t))).1, 0) =
      b (evert ((cornerTurn t).1, 0)) :=
    fun t => congrArg b (evert_turn t)
  let p : Path (nearBall hb h rfl) (nearBall hb h rfl) :=
    { toFun := fun t => discInclusion hb hU (scale a starCircle (Circle.exp (2 * Real.pi * t)))
      continuous_toFun := by fun_prop
      source' := Subtype.ext ((ha 0).trans (by rw [Path.source]; rfl))
      target' := Subtype.ext ((ha 1).trans (by rw [Path.target]; rfl)) }
  obtain ⟨q, hq⟩ := exists_path_of_representsLoop
    (hc.of_homotopic (homotopic_scale (discInclusion hb hU) a starCircle).symm) p fun t => rfl
  refine ⟨q, ?_⟩
  rw [hq]
  refine .trans ?_ (mapOfEq_fromPath _ (gridInclusion_gridBase hb h rfl) _).symm
  refine congrArg (fun p => fromPath (.mk p)) (Path.ext (funext fun t => Subtype.ext ?_))
  have h0 : ((cornerTurn t).1, (0 : ℝ)) ≠ 0 := fun h0 => (cornerTurn t).2 (congrArg Prod.fst h0)
  exact (congrArg (inl b) (Subtype.ext (ha t))).trans (inl_evert hb h0)

/-- **Standard generators of the group of `Σ# ∖ {w}`.**  Let the standard generators `ψ` of the group
of `Σ ∖ {z}` have the loop around `z` as the product of their commutators.  Then there are standard
generators of the group of `Σ# ∖ {w}`, with the loop around `w` as the product of their commutators,
of which all but two come from `ψ`. -/
theorem exists_sumGenerators (hb : IsOpenEmbedding b) (hU : ∀ x, b x ∈ U ↔ x.2 = 0)
    [PathConnectedSpace ↥(U \ {b 0})] {y₀ : ↥(U \ {b 0})}
    (ψ : FreeGroup (Fin g ⊕ Fin g) ≃* FundamentalGroup _ y₀) {m : C(Circle, ↥(U \ {b 0}))}
    (hm : ∀ u : Circle, (m u : Y) = b (star (u : ℂ), 0))
    (hψ : RepresentsLoop (ψ (Surface.surfaceRelator g)) m) :
    ∃ e : FreeGroup (Fin (g + 1) ⊕ Fin (g + 1)) ≃* FundamentalGroup _ (inclusion b U {1 / 2} y₀),
      (∀ s : Fin g ⊕ Fin g, e (.of (s.map Fin.castSucc Fin.castSucc)) =
        FundamentalGroup.map (inclusion b U {1 / 2}) y₀ (ψ (.of s))) ∧
      RepresentsLoop (e (Surface.surfaceRelator (g + 1))) (meridian b U) := by
  have h := fits_surface hU
  have hU' : ∀ z : ℂ, b (z, 0) ∈ U := fun z => (hU _).2 rfl
  have hm' : (discInclusion hb hU').comp starCircle = m :=
    ContinuousMap.ext fun u => Subtype.ext (hm u).symm
  obtain ⟨q, hq⟩ := exists_path_centreLoop hb h hU' (hm' ▸ hψ)
  let ψ₁ := ψ.trans (fundamentalGroupMulEquivOfPath q)
  obtain ⟨e, he1, he2, he3⟩ := exists_generators hb h ψ₁
  let Q := fundamentalGroupMulEquivOfPath (q.map (map_continuous (inclusion b U {1 / 2})))
  refine ⟨e.trans Q.symm, fun s => ?_, ?_⟩
  · rw [MulEquiv.trans_apply, he1, MulEquiv.symm_apply_eq]
    exact map_fundamentalGroupMulEquivOfPath _ _ _
  · refine (representsLoop_mulEquivOfPath_iff (q.map (map_continuous (inclusion b U {1 / 2})))).1 ?_
    have e1 : e (FreeGroup.map (Sum.map Fin.castSucc Fin.castSucc) (Surface.surfaceRelator g)) =
        gridClass hb h rfl (fromPath (.mk centreLoop)) := by
      have : e.toMonoidHom.comp (FreeGroup.map (Sum.map Fin.castSucc Fin.castSucc)) =
          (FundamentalGroup.map (inclusion b U {1 / 2}) _).comp ψ₁.toMonoidHom :=
        FreeGroup.ext_hom _ _ fun s => by
          show e (FreeGroup.map _ (.of s)) = _
          rw [FreeGroup.map.of, he1]
          rfl
      exact (DFunLike.congr_fun this _).trans hq
    have e2 := congrArg (gridClass hb h rfl) fromPath_outerLoop
    have e3 : Q ((e.trans Q.symm) (Surface.surfaceRelator (g + 1))) =
        e (Surface.surfaceRelator (g + 1)) := Q.apply_symm_apply _
    have e4 := (representsLoop_meridian hb h).conj (gridClass hb h rfl (fromPath (.mk columnLoop)) *
      gridClass hb h rfl (fromPath (.mk rowLoop)))
    rw [e2] at e4
    refine Eq.subst (motive := fun c => RepresentsLoop c (meridian b U)) ?_ e4
    refine .trans ?_ e3.symm
    simp only [surfaceRelator_succ_eq, map_mul, map_inv, e1, he2, he3]
    group

end FurtherTheory.LagrangianFloer.TorusSum

end
