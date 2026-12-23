/-
Framed curves in a box as families of framed tangles.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Space.Normals
import Canon.Lemmas.HigherFusion.Ribbon.LineEnds

/-!
# Framed curves in a box as framed tangles

## Main statements

* `FurtherTheorems.FramedCurves.isFamily_raw`: a family of framed curves in a box that is vertical near
  the faces gives a family of framed tangles.
-/

open Set Filter Topology HigherBord Module
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.FramedCurves

open HigherFusion.Ribbon (IsRawFamily PointConfig toBox linePairs mem_linePairs
  pairwise_linePairs)

variable {G : Set (Space × ℝ)} {v o : Space × ℝ → Space} {m n : ℕ}

theorem exists_smul_of_isTangent (hG : IsRawFamily G v o) {y : Space × ℝ} (hy : y ∈ G) {e : Space}
    (he : IsTangent G y (e, 0)) : ∃ r : ℝ, r • v y = e := by
  obtain ⟨x, u⟩ := y
  obtain ⟨k, F, hk, hF, hF', hd⟩ := hG.family.exists_slice_localEquation (x := x) (s := u) hy
  obtain ⟨hv0, hv⟩ := hG.tangent.2 _ hy
  have hdim : finrank ℝ (LinearMap.ker (fderiv ℝ (fun x => F (x, u)) x).toLinearMap) = 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ (fun x => F (x, u)) x).toLinearMap
    rw [LinearMap.range_eq_top.2 hF'.2.1, finrank_top, finrank_fin_fun] at h1
    simp only [finrank_prod, finrank_euclideanSpace, Fintype.card_fin, finrank_self] at hk h1
    omega
  obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one hdim
    (x := (⟨v (x, u), (hd _).trans (hv k F hF)⟩ :
      LinearMap.ker (fderiv ℝ (fun x => F (x, u)) x).toLinearMap))
    (fun h => hv0 (congrArg Subtype.val h)) ⟨e, (hd _).trans (he k F hF)⟩
  exact ⟨r, congrArg Subtype.val hr⟩

theorem isFramedAt_raw (hG : IsRawFamily G v o) {y : Space × ℝ} (hy : y ∈ G) :
    IsFramedAt G (fun y => normals (v y) (o y)) y where
  submersive := hG.family.submersion y hy
  continuousWithinAt :=
    continuousOn_normals hG.tangent.1 hG.continuous (fun x hx => (hG.tangent.2 x hx).1) y hy
  linearIndependent := linearIndependent_normals (hG.tangent.2 y hy).1 (hG.normal y hy)
  inner_eq_zero j e he := by
    obtain ⟨r, rfl⟩ := exists_smul_of_isTangent hG hy he
    rw [real_inner_smul_right, inner_normals (hG.tangent.2 y hy).1, mul_zero]

/-- The coordinates in the box of a point of the cube. -/
def fromCube (x : EuclideanSpace ℝ (Fin (1 + 2))) : Space := !₂[x 1, 1 - 2 * x 0, x 2]

/-- A normal vector in the box, read in the cube. -/
def cubeVec (b : Space) : EuclideanSpace ℝ (Fin (1 + 2)) := !₂[-2 * b 1, b 0, b 2]

theorem toCube_fromCube (x : EuclideanSpace ℝ (Fin (1 + 2))) : toCube (fromCube x) = x := by
  ext i
  fin_cases i <;> simp [toCube, fromCube]

theorem fromCube_toCube (x : Space) : fromCube (toCube x) = x := by
  ext i
  fin_cases i <;> simp [toCube, fromCube]
  ring

theorem cubeVec_boxVec (g : EuclideanSpace ℝ (Fin (1 + 2))) : cubeVec (boxVec g) = g := by
  ext i
  fin_cases i <;> simp [boxVec, cubeVec]
  ring

theorem inner_cubeVec (w : EuclideanSpace ℝ (Fin (1 + 2))) (b : Space) :
    ⟪w, cubeVec b⟫ = ⟪(!₂[w 1, -2 * w 0, w 2] : Space), b⟫ := by
  have h : ∀ a b : Space, ⟪a, b⟫ = b 0 * a 0 + b 1 * a 1 + b 2 * a 2 := fun a b => by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  refine (h w (cubeVec b)).trans ((h _ b).trans ?_).symm
  simp [cubeVec]
  ring

theorem contDiff_fromCube : ContDiff ℝ ∞ fromCube := by
  refine (PiLp.contDiff_toLp).comp (contDiff_pi.2 fun i => ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  · exact contDiff_const.sub
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff

/-- Framed curves in the box, read in the cube. -/
theorem isFramedAt_cube {g : Space × ℝ → Fin 2 → Space} {y : EuclideanSpace ℝ (Fin (1 + 2)) × ℝ}
    (h : IsFramedAt G g (fromCube y.1, y.2)) :
    IsFramedAt {y : EuclideanSpace ℝ (Fin (1 + 2)) × ℝ | (fromCube y.1, y.2) ∈ G}
      (fun y j => cubeVec (g (fromCube y.1, y.2) j)) y := by
  let Ψ : Space × ℝ → Space := fun y => fromCube y.1
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_fromCube.comp contDiff_fst
  have hd : ∀ y w, fderiv ℝ Ψ y (w, 0) = !₂[w 1, -2 * w 0, w 2] := fun y w => by
    have h1 : HasDerivAt (fun t : ℝ => (y.1 + t • w, y.2)) (w, 0) 0 := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y.1
    have h2 : HasDerivAt (fun t : ℝ => Ψ (y.1 + t • w, y.2)) (fderiv ℝ Ψ y (w, 0)) 0 := by
      have := (hΨ.differentiable (by simp) (y.1 + (0 : ℝ) • w, y.2)).hasFDerivAt.comp_hasDerivAt 0
        h1
      simpa [Function.comp_def] using this
    refine h2.unique ?_
    have h3 : (fun t : ℝ => Ψ (y.1 + t • w, y.2)) = fun t => Ψ y + t • !₂[w 1, -2 * w 0, w 2] := by
      funext t
      ext i
      fin_cases i <;> simp [Ψ, fromCube]
      ring
    rw [h3]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const !₂[w 1, -2 * w 0, w 2]).const_add (Ψ y)
  have h1 := IsFramedAt.preimage (E := Space) (T := G) (f := g) (y := y) hΨ contDiff_id h fun w =>
    ⟨!₂[-(w 1) / 2, w 0, w 2], 0, fun d F _ => by rw [Prod.mk_zero_zero, map_zero], ?_⟩
  · refine h1.congr isOpen_univ trivial rfl fun z _ => funext fun j => ext_inner_left ℝ fun w => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    change _ = ⟪fderiv ℝ Ψ z (w, 0), g (fromCube z.1, z.2) j⟫
    rw [hd]
    exact inner_cubeVec w _
  · rw [hd]
    ext i
    fin_cases i <;> simp
    ring

theorem cubeVec_normals {s : ℝ} (hs : s ≠ 0) :
    (fun j => cubeVec (normals (s • toBox.symm (0, 0, 1)) (toBox.symm (0, -1, 0)) j)) =
      signFrame (decide (s < 0)) := by
  have e3 : (toBox.symm (0, 0, 1) : Space) = !₂[0, 0, 1] := rfl
  have e2 : (toBox.symm (0, -1, 0) : Space) = !₂[0, -1, 0] := rfl
  have h1 : perp (s • toBox.symm (0, 0, 1)) (toBox.symm (0, -1, 0)) = !₂[0, -1, 0] := by
    have : ⟪s • (toBox.symm (0, 0, 1) : Space), toBox.symm (0, -1, 0)⟫ = 0 := by
      rw [e3, e2, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Fin.sum_univ_three]
    rw [perp, this, zero_div, zero_smul, sub_zero, e2]
  have h2 : ‖s • (toBox.symm (0, 0, 1) : Space)‖ = |s| := by
    rw [norm_smul, e3, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  obtain ⟨h3, h4⟩ := boxVec_signFrame (decide (s < 0))
  funext j
  rw [← cubeVec_boxVec (signFrame _ j)]
  refine congrArg cubeVec ?_
  fin_cases j
  · refine Eq.trans ?_ h3.symm
    simp only [normals, h1]
    ext i
    fin_cases i <;> simp
    norm_num
  · refine Eq.trans ?_ h4.symm
    simp only [normals, h1, h2, cross_smul_left]
    have h5 : cross (toBox.symm (0, 0, 1)) !₂[0, -1, 0] = !₂[1, 0, 0] := by
      rw [e3, cross]
      ext i
      fin_cases i <;> simp [cross_apply]
    change (-|s|⁻¹) • s • cross (toBox.symm (0, 0, 1)) !₂[0, -1, 0] = _
    rw [h5, smul_smul]
    rcases lt_or_gt_of_ne hs with h | h
    · rw [abs_of_neg h, decide_eq_true h]
      ext i
      fin_cases i <;> simp [hs]
    · rw [abs_of_pos h, decide_eq_false h.not_gt]
      ext i
      fin_cases i <;> simp [hs]

/-- The bases of a family in the box, read in the cube. -/
def rawFrame (v o : Space × ℝ → Space) (y : EuclideanSpace ℝ (Fin (1 + 2)) × ℝ) (j : Fin (1 + 1)) :
    EuclideanSpace ℝ (Fin (1 + 2)) :=
  cubeVec (normals (v (fromCube y.1, y.2)) (o (fromCube y.1, y.2)) j)

theorem fromCube_eq_iff {x : EuclideanSpace ℝ (Fin (1 + 2))} {r : ℝ} :
    fromCube x = toBox.symm (r, 0, HigherFusion.Ribbon.height (fromCube x)) ↔
      x = place r (x FramedCurves.height) := by
  have e : (toBox.symm (r, 0, HigherFusion.Ribbon.height (fromCube x)) : Space) = !₂[r, 0, x 2] :=
    rfl
  rw [e]
  constructor <;> intro h
  · have h0 := congrArg (fun x : Space => x 0) h
    have h1 := congrArg (fun x : Space => x 1) h
    simp only [fromCube] at h0 h1
    refine ext_coords (by simp) ?_ fun j => ?_
    · rw [place_row]
      exact h0
    · rw [place_depth]
      have h2 : 1 - 2 * x 0 = 0 := h1
      obtain rfl : j = 0 := Subsingleton.elim _ _
      change x 0 = 1 / 2
      linarith
  · have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin (1 + 2)) => x row) h
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin (1 + 2)) => x (depth 0)) h
    simp only [place_row, place_depth] at h0 h1
    change x 0 = 1 / 2 at h1
    change x 1 = r at h0
    ext i
    fin_cases i
    · exact h0
    · change 1 - 2 * x 0 = 0
      rw [h1]
      norm_num
    · rfl

theorem isStandard_raw {P : PointConfig m} (hP : P.IsLine) {J : Set ℝ} (h : P.IsAlong J G v o)
    (u : ℝ) :
    IsStandard {x | (fromCube x, u) ∈ G}
      (fun x => rawFrame v o (x, u)) J hP.straightening.word := by
  refine ⟨linePairs (fun i => (P.point i).1) P.speed, hP.word_straightening.symm,
    pairwise_linePairs fun i j hij =>
      P.point_injective (Prod.ext hij ((hP i).1.trans (hP j).1.symm)),
    fun x hx => ?_⟩
  have key : ∀ i, fromCube x = P.above i (HigherFusion.Ribbon.height (fromCube x)) ↔
      x = place (P.point i).1 (x FramedCurves.height) := fun i => by
    rw [PointConfig.above, (hP i).1]
    exact fromCube_eq_iff
  have hm := h.1 (fromCube x, u) hx
  refine ⟨hm.trans ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨i, hi⟩
    exact ⟨_, mem_linePairs.2 ⟨i, rfl⟩, (key i).1 hi⟩
  · rintro ⟨p, hp, e⟩
    obtain ⟨i, rfl⟩ := mem_linePairs.1 hp
    exact ⟨i, (key i).2 e⟩
  · rintro p hp e
    obtain ⟨i, rfl⟩ := mem_linePairs.1 hp
    obtain ⟨h1, h2⟩ := h.2 (fromCube x, u) (hm.2 ⟨i, (key i).2 e⟩) hx i ((key i).2 e)
    rw [(hP i).2] at h2
    refine Eq.trans (funext fun j => ?_) (cubeVec_normals (P.speed_ne i))
    change cubeVec (normals (v (fromCube x, u)) (o (fromCube x, u)) j) = _
    rw [h1, h2]

/-- **Families in the box are families of framed curves**, after a change of the heights. -/
theorem isFamily_raw (hG : IsRawFamily G v o) {P₀ : PointConfig m} {P₁ : PointConfig n}
    (h₀ : P₀.IsLine)
    (h₁ : P₁.IsLine) {J₀ J₁ : Set ℝ} (hP₀ : P₀.IsAlong J₀ G v o) (hP₁ : P₁.IsAlong J₁ G v o)
    {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hr : ∀ t, θ t ∈ Ioo (-1 : ℝ) 2) (h0 : ∀ t ≤ 0, θ t ∈ J₀)
    (h1 : ∀ t ≥ 1, θ t ∈ J₁) (hd : ∀ t, 0 < deriv θ t) :
    IsFamily h₀.straightening.word h₁.straightening.word
      {y | (fromCube (raise (fun q => θ q.1) y), y.2) ∈ G}
      fun y => raiseFrame (fun q => θ q.1) y (rawFrame v o (raise (fun q => θ q.1) y, y.2)) := by
  set ψ : ℝ × ℝ → ℝ := fun q => θ q.1
  have hψ : ContDiff ℝ ∞ ψ := hθ.comp contDiff_fst
  have hψd : ∀ q : ℝ × ℝ, fderiv ℝ ψ q (1, 0) = deriv θ q.1 := fun q => by
    have h2 : HasFDerivAt ψ _ q :=
      ((hθ.differentiable (by simp) q.1).hasDerivAt.hasFDerivAt).comp q hasFDerivAt_fst
    rw [h2.fderiv]
    simp
  have hh : ∀ y : EuclideanSpace ℝ (Fin (1 + 2)) × ℝ,
      HigherFusion.Ribbon.height (fromCube (raise ψ y)) = θ (y.1 FramedCurves.height) := fun y =>
        raise_height y
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin (1 + 2)) × ℝ =>
    (fromCube (raise ψ y), y.2) :=
    (contDiff_fromCube.continuous.comp (contDiff_raise hψ).continuous).prodMk continuous_snd
  refine ⟨isClosed_of_closure_subset fun y hy => ?_, fun y hy i => ?_, fun y hy => ?_,
    fun u => (isStandard_raw h₀ hP₀ u).raise h0, fun u => (isStandard_raw h₁ hP₁ u).raise h1⟩
  · have h2 := closure_minimal (t := (fun y => (fromCube (raise ψ y), y.2)) ⁻¹' closure G)
      (fun z hz => subset_closure hz) (isClosed_closure.preimage hcont) hy
    exact hG.family.mem_of_mem_closure h2 (by rw [hh]; exact hr _)
  · obtain ⟨h2, h3⟩ := hG.inside _ hy
    have h4 := raise_castSucc (ψ := ψ) y i
    rw [← h4]
    fin_cases i
    · change 1 - 2 * raise ψ y 0 ∈ Ioo (-1 : ℝ) 1 at h3
      change raise ψ y 0 ∈ _
      constructor <;> linarith [h3.1, h3.2]
    · exact h2
  · refine isFramedAt_raise (T := {y | (fromCube y.1, y.2) ∈ G}) (f := rawFrame v o) hψ contDiff_id
      (isFramedAt_cube (y := (raise ψ y, y.2)) (isFramedAt_raw hG hy)) fun h => ?_
    rw [hψd] at h
    exact absurd h (hd _).ne'

end FurtherTheorems.FramedCurves
