/-
The collar of a linear subspace as the product of the normal sphere and the cubes.
-/
import Canon.ChainFactorization.Collar
import Canon.Lemmas.FactorizationHomology.FramedEmbedding
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# `ℝ^n ∖ ℝ^d` and its collars as products

Taking the normal direction and the coordinates identifies `ℝ^n ∖ ℝ^d` with the product of the
unit sphere of the last `n - d` coordinates and `ℝ^(d+1)`, and the collar over unions of cubes
with the product of this sphere and the cubes.

## Main definitions and results

* `FurtherTheory.Collar.normalSphereHomeomorph`: the unit normal sphere is `S^(n-d-1)`.
* `FurtherTheory.Collar.complementHomeomorph`: `ℝ^n ∖ ℝ^d` is the sphere times `ℝ^(d+1)`.
* `FurtherTheory.Collar.collarHomeomorph`: a collar is the sphere times its cubes, the action of
  an embedding of cubes being the embedding in the second factor and the identity in the first.
* `FurtherTheory.Collar.exists_homeomorph`: the same in polar coordinates.
-/

open Topology FactorizationHomology ChainFactorization SliceExtension
open scoped unitInterval

noncomputable section

namespace FurtherTheory.Collar

open ChainFactorization.Collar

variable {d n : ℕ}

/-- The unit sphere in the last `n - d` coordinates of `ℝ^n`. -/
def normalSphere (d n : ℕ) : Set (Fin n → ℝ) :=
  {θ | rest d n θ = θ ∧ normalInner d θ θ = 1}

theorem normalSphere_ne_zero {θ : Fin n → ℝ} (hθ : θ ∈ normalSphere d n) : rest d n θ ≠ 0 :=
  fun e => one_ne_zero (α := ℝ) (hθ.2.symm.trans (by simp [normalInner, e]))

/-- A unit normal vector is its own direction and lies at unit distance. -/
theorem direction_of_mem {θ : Fin n → ℝ} (hθ : θ ∈ normalSphere d n) :
    logRadius d θ = 0 ∧ direction d θ = θ := by
  have h0 : logRadius d θ = 0 := by rw [logRadius, radiusSq, hθ.2, Real.log_one, zero_div]
  exact ⟨h0, by rw [direction, h0, neg_zero, Real.exp_zero, one_smul, hθ.1]⟩

theorem direction_mem {x : Fin n → ℝ} (hx : rest d n x ≠ 0) :
    direction d x ∈ normalSphere d n :=
  ⟨rest_direction x, normalInner_direction hx⟩

theorem direction_place_of_mem (w : Fin (d + 1) → ℝ) {θ : Fin n → ℝ}
    (hθ : θ ∈ normalSphere d n) : direction d (place w θ) = θ :=
  (direction_place w (normalSphere_ne_zero hθ)).trans (direction_of_mem hθ).2

/-- In the line the direction of a point from the origin is its sign. -/
theorem direction_line (x : Fin 1 → ℝ) : direction 0 x = fun _ => x 0 / |x 0| := by
  have hr : rest 0 1 x = x := funext fun i => by simp [rest_apply]
  have hl : logRadius 0 x = Real.log |x 0| := by
    rw [logRadius, radiusSq, normalInner, hr]
    simp [← pow_two]
  funext i
  rw [Subsingleton.elim (α := Fin 1) i 0, direction, hr, hl]
  rcases eq_or_ne (x 0) 0 with h0 | h0
  · simp [h0]
  · rw [Pi.smul_apply, smul_eq_mul, Real.exp_neg, Real.exp_log (abs_pos.2 h0), inv_mul_eq_div]

variable (h : d ≤ n)

/-- A point is recovered from its direction and coordinates. -/
theorem place_coords_direction (x : Fin n → ℝ) (hx : rest d n x ≠ 0) :
    place (coords h x) (direction d x) = x := by
  have hd : rest d n (direction d x) = Real.exp (-logRadius d x) • rest d n x := by
    rw [rest_direction, direction]
  rw [place, hd, logRadius_eq_of_rest hx hd, smul_smul, ← Real.exp_add]
  simp [coords, pad_restrict_add_rest]

theorem continuousOn_direction :
    ContinuousOn (direction d : (Fin n → ℝ) → Fin n → ℝ) {x | rest d n x ≠ 0} :=
  (Real.continuous_exp.comp_continuousOn continuousOn_logRadius.neg).smul
    (rest d n).continuous.continuousOn

/-- `ℝ^n ∖ ℝ^d` is the normal sphere times `ℝ^(d+1)`, by the direction and the coordinates. -/
def complementHomeomorph :
    {x : Fin n → ℝ // rest d n x ≠ 0} ≃ₜ normalSphere d n × (Fin (d + 1) → ℝ) where
  toFun x := (⟨direction d x.1, direction_mem x.2⟩, coords h x.1)
  invFun a := ⟨place a.2 a.1.1, rest_place_ne_zero _ (normalSphere_ne_zero a.1.2)⟩
  left_inv x := Subtype.ext (place_coords_direction h x.1 x.2)
  right_inv a := Prod.ext (Subtype.ext (direction_place_of_mem a.2 a.1.2))
    (coords_place h a.2 (normalSphere_ne_zero a.1.2))
  continuous_toFun :=
    ((continuousOn_direction.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk
      _).prodMk ((continuousOn_coords h).comp_continuous continuous_subtype_val fun x => x.2)
  continuous_invFun := Continuous.subtype_mk (continuousOn_place.comp_continuous
    (f := fun a : normalSphere d n × (Fin (d + 1) → ℝ) => (a.2, (a.1 : Fin n → ℝ)))
    (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
    fun a => normalSphere_ne_zero a.1.2) _

variable {h} {k l : ℕ}

variable (h k) in
/-- A collar over `k` cubes is the normal sphere times the `k` cubes. -/
def collarHomeomorph :
    (collar h k).support ≃ₜ normalSphere d n × (Fin k × Cube (d + 1)) where
  toFun p := (⟨direction d (val h k p), direction_mem (rest_val_ne_zero p)⟩, cubePoint h k p)
  invFun a := ⟨(0, place (shift d (a.2.1 : ℕ) + (a.2.2 : Fin (d + 1) → ℝ)) a.1.1),
    mem_support_collar.2 ⟨rfl, rest_place_ne_zero _ (normalSphere_ne_zero a.1.2), a.2.1, by
      rw [coords_place h _ (normalSphere_ne_zero a.1.2), add_sub_cancel_left]
      exact a.2.2.2⟩⟩
  left_inv p := ext_val (by
    change place _ (direction d (val h k p)) = val h k p
    rw [shift_add_cubePoint, place_coords_direction h _ (rest_val_ne_zero p)])
  right_inv a := Prod.ext (Subtype.ext (direction_place_of_mem _ a.1.2))
    (cubePoint_eq (coords_place h _ (normalSphere_ne_zero a.1.2)))
  continuous_toFun :=
    ((continuousOn_direction.comp_continuous continuous_val rest_val_ne_zero).subtype_mk
      _).prodMk continuous_cubePoint
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_const.prodMk ?_) _
    refine continuousOn_place.comp_continuous
      (f := fun a : normalSphere d n × (Fin k × Cube (d + 1)) =>
        (shift d (a.2.1 : ℕ) + (a.2.2 : Fin (d + 1) → ℝ), (a.1 : Fin n → ℝ)))
      ((Continuous.add ?_ (continuous_subtype_val.comp
        (continuous_snd.comp continuous_snd))).prodMk
          (continuous_subtype_val.comp continuous_fst)) fun a => normalSphere_ne_zero a.1.2
    exact (continuous_of_discreteTopology (f := fun c : Fin k => shift d (c : ℕ))).comp
      (continuous_fst.comp continuous_snd)

/-- The action of an embedding of cubes is that embedding in the second factor. -/
theorem collarHomeomorph_map (j : C(Fin k × Cube (d + 1), Fin l × Cube (d + 1)))
    (p : (collar h k).support) :
    collarHomeomorph h l (map j p) =
      Prod.map id j (collarHomeomorph h k p) :=
  Prod.ext (Subtype.ext (direction_place _ (rest_val_ne_zero p))) (cubePoint_map j p)

section NormalSphere

variable (h)

/-- The last `n - d` coordinates. -/
def normalPart (θ : Fin n → ℝ) (i : Fin (n - d)) : ℝ :=
  θ ⟨d + i, by omega⟩

/-- The vector with the given last `n - d` coordinates and the first `d` zero. -/
def normalPad (v : Fin (n - d) → ℝ) (j : Fin n) : ℝ :=
  if hj : d ≤ (j : ℕ) then v ⟨j - d, Nat.sub_lt_sub_right hj j.2⟩ else 0

theorem normalPad_normalPart (θ : Fin n → ℝ) : normalPad (normalPart h θ) = rest d n θ := by
  funext j
  by_cases hj : d ≤ (j : ℕ)
  · simp [normalPad, normalPart, hj, rest_apply, not_lt.2 hj]
  · simp [normalPad, hj, rest_apply, not_le.1 hj]

theorem normalPart_normalPad (v : Fin (n - d) → ℝ) : normalPart h (normalPad v) = v :=
  funext fun i => by simp [normalPart, normalPad]

theorem normalInner_eq_sum_normalPart (θ : Fin n → ℝ) :
    normalInner d θ θ = ∑ i, normalPart h θ i * normalPart h θ i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [normalInner, Fin.sum_univ_add,
    ← Fin.sum_congr' (fun i => normalPart h θ i * normalPart h θ i)
      (Nat.add_sub_cancel_left d m).symm]
  simp [normalPart, rest_apply]
  rfl

theorem mem_sphere_iff_sum {m : ℕ} (v : Fin m → ℝ) :
    WithLp.toLp 2 v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↔ ∑ i, v i * v i = 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp [← pow_two]

include h in
theorem normalPad_mem {v : EuclideanSpace ℝ (Fin (n - d))}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - d))) 1) :
    normalPad v.ofLp ∈ normalSphere d n :=
  ⟨(normalPad_normalPart h (normalPad v.ofLp)).symm.trans
      (congrArg normalPad (normalPart_normalPad h v.ofLp)),
    (normalInner_eq_sum_normalPart h _).trans (by
      rw [normalPart_normalPad h]
      exact (mem_sphere_iff_sum v.ofLp).1 hv)⟩

/-- The unit normal sphere is the unit sphere of `ℝ^(n-d)`. -/
def normalSphereHomeomorph :
    normalSphere d n ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - d))) 1 where
  toFun θ := ⟨WithLp.toLp 2 (normalPart h θ.1),
    (mem_sphere_iff_sum _).2 ((normalInner_eq_sum_normalPart h θ.1).symm.trans θ.2.2)⟩
  invFun v := ⟨normalPad v.1.ofLp, normalPad_mem h v.2⟩
  left_inv θ := Subtype.ext ((normalPad_normalPart h θ.1).trans θ.2.1)
  right_inv v := Subtype.ext (congrArg (WithLp.toLp 2) (normalPart_normalPad h v.1.ofLp))
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp ?_) _
    exact continuous_pi fun i => (continuous_apply _).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    unfold normalPad
    split
    · exact (continuous_apply _).comp
        ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)
    · exact continuous_const

end NormalSphere

variable (h k) in
/-- A collar over `k` cubes is `S^(n-d-1)` times `k` copies of `ℝ^(d+1)`. -/
def collarSphereHomeomorph :
    (collar h k).support ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - d))) 1 ×
      (Fin k × (Fin (d + 1) → ℝ)) :=
  (collarHomeomorph h k).trans
    ((normalSphereHomeomorph h).prodCongr
      ((Homeomorph.refl (Fin k)).prodCongr (squashHomeomorph (d + 1)).symm))

variable (h) in
/-- A collar over one cube is `ℝ^n ∖ ℝ^d`. -/
def collarComplementHomeomorph :
    (collar h 1).support ≃ₜ {x : Fin n → ℝ // rest d n x ≠ 0} :=
  (collarHomeomorph h 1).trans (((Homeomorph.refl _).prodCongr
    ((Homeomorph.uniqueProd (Fin 1) _).trans (squashHomeomorph (d + 1)).symm)).trans
      (complementHomeomorph h).symm)

/-- `ChainFactorization.collar h k` is `S^(n-d-1)` times `k` cubes in polar coordinates: the unit
vector `θ` and the point `z` of the cube with the number `c` give the point whose first `d`
coordinates are the last ones of `z` and whose other coordinates are `exp (-(4 c + z 0)) θ`.  By
`ChainFactorization.collarEmbedding` an embedding of cubes acts in the second factor. -/
theorem exists_homeomorph (h : d ≤ n) :
    ∃ H : ∀ k, (collar h k).support ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - d))) 1 × (Fin k × Cube (d + 1)),
      (∀ k θ c z, ((H k).symm (θ, c, z)).1.1 = 0 ∧
        (∀ i : Fin d, ((H k).symm (θ, c, z)).1.2 ⟨i, by omega⟩ = z.1 i.succ) ∧
          ∀ i : Fin (n - d), ((H k).symm (θ, c, z)).1.2 ⟨d + i, by omega⟩ =
            Real.exp (-(4 * c + z.1 0)) * θ.1 i) ∧
      ∀ k l (e : Emb1 (Sum.inl k : Piece (d + 1)) (Sum.inl l)) p,
        H l ((collarEmbedding h e).map p) = Prod.map id e.map (H k p) := by
  refine ⟨fun k => (collarHomeomorph h k).trans ((normalSphereHomeomorph h).prodCongr
    (Homeomorph.refl _)), fun k θ c z => ?_, fun k l e p =>
      congrArg (Prod.map (normalSphereHomeomorph h) id) (collarHomeomorph_map e.map p)⟩
  have hθ := normalPad_mem h θ.2
  refine ⟨rfl, fun i => ?_, fun i => ?_⟩
  · change place _ (normalPad θ.1.ofLp) _ = _
    rw [place, hθ.1]
    simp [shift, pad, normalPad]
  · change place _ (normalPad θ.1.ofLp) _ = _
    rw [place, hθ.1, (direction_of_mem hθ).1]
    simp [shift, pad, normalPad]

/-- On the vectors normal to `ℝ^d` and to the direction the homotopy of framings of an action
only rescales, from the old distance to the new one. -/
theorem path_apply_normal (j : C(Fin k × Cube (d + 1), Fin l × Cube (d + 1)))
    (γ : C((Fin k × Cube (d + 1)) × I, GLn (d + 1))) (p : (collar h k).support) (t : I)
    {v : Fin n → ℝ} (hv : rest d n v = v)
    (hv' : normalInner d (direction d (val h k p)) v = 0) :
    ((ChainFactorization.Collar.path j γ (p, t) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v =
      Real.exp ((t : ℝ) * (logRadius d (val h l (map j p)) - logRadius d (val h k p))) • v := by
  have hres : restrict h v = 0 := by rw [← hv, restrict_rest]
  have hs : ∀ (s : ℝ) {u : Fin n → ℝ}, rest d n u = u → scaleCLM d n s u = Real.exp s • u :=
    fun s u hu => by rw [scaleCLM_apply, hu, sub_smul, one_smul, add_sub_cancel]
  have hw : toRadial h (direction d (val h k p)) v = 0 := by
    funext i
    induction i using Fin.cases with
    | zero =>
      rw [toRadial_zero, hv', neg_zero]
      rfl
    | succ i => rw [toRadial_succ, hres]; rfl
  have hsm : ∀ c : ℝ, rest d n (c • v) = c • v := fun c => by rw [map_smul, hv]
  have hinv : ∀ s : ℝ, (((scaleGL d n s)⁻¹ : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v =
      Real.exp (-s) • v := fun s => hs (-s) hv
  simp only [ChainFactorization.Collar.path, ContinuousMap.coe_mk, Units.val_mul,
    mul_apply_eq_comp, hinv, map_smul]
  change Real.exp _ • scaleCLM d n _ (radialCLM h (direction d (val h k p)) _ v) = _
  rw [radialCLM_apply, hw]
  simp [hs _ hv, smul_smul, ← Real.exp_add]
  ring_nf

end FurtherTheory.Collar
