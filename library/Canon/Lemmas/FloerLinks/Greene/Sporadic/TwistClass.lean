/-
The words and windings of a curve twisted along the lane of a braid.
-/
import Canon.Knot.DoublyPrimitive
import Canon.Lemmas.FloerLinks.Greene.Sporadic.Framing
import Canon.Lemmas.FloerLinks.Greene.Sporadic.Twist

/-!
# The class of a twist, read

In every part of the sphere that contains the surface, the word of a curve twisted `j` times
reads, up to an inner automorphism, as the curve followed by `j` times the middle line of the
lane; so a map to the circle winds on it as on the curve and `j` times as on the braid.

## Main results

* `IsThin.readingOn_twistCurve`: the word once round from the point opposite the crossing.
* `IsThin.reading_curveLoop`: the word of the twisted knot.
* `IsThin.hasWinding`: its windings.
-/

open Set Manifold3 Manifold3.TunnelOne Surface Surface.PointPush
open scoped Manifold Real

noncomputable section

namespace FloerLinks.Greene.Sporadic

open SolidTorusBraid
open Knot.SphereTunnel (S3)

/-- The word of the piece of a curve between two parameters. -/
def readingOn (z : C(ℝ, ↥twicePuncturedPlane)) (s t : ℝ) : FreeGroup (Fin 2) :=
  reading (pathOn z s t)

section readingOn

variable (z : C(ℝ, ↥twicePuncturedPlane))

/-- Adjacent pieces multiply their words. -/
theorem readingOn_trans (s t v : ℝ) :
    readingOn z s t * readingOn z t v = readingOn z s v := by
  rw [readingOn, readingOn, readingOn, ← reading_trans]
  exact reading_congr (pathOn_trans z s t v)

/-- The piece run backwards reads the inverse word. -/
theorem readingOn_symm (s t : ℝ) : readingOn z t s = (readingOn z s t)⁻¹ := by
  have h : readingOn z s s = 1 := by
    have := readingOn_trans z s s s
    exact mul_left_cancel (this.trans (mul_one _).symm)
  exact eq_inv_of_mul_eq_one_right ((readingOn_trans z s t s).trans h)

/-- Pieces with the same points read the same word. -/
theorem readingOn_congr (z' : C(ℝ, ↥twicePuncturedPlane)) (s t s' t' : ℝ)
    (h : ∀ u : unitInterval, z ((1 - u) * s + u * t) = z' ((1 - u) * s' + u * t')) :
    readingOn z s t = readingOn z' s' t' := by
  have hs : z s = z' s' := by simpa using h 0
  have ht : z t = z' t' := by simpa using h 1
  rw [readingOn, readingOn, ← reading_cast (pathOn z' s' t') hs ht]
  congr 1
  refine Path.ext (funext fun u => ?_)
  rw [Path.cast_coe, pathOn_apply, pathOn_apply]
  exact h u

variable {z} {P : ℝ} (hz : Function.Periodic z P)

include hz

/-- A piece moved by periods reads the same word. -/
theorem readingOn_shift (s t : ℝ) (m : ℤ) :
    readingOn z (s + m * P) (t + m * P) = readingOn z s t :=
  readingOn_congr z z _ _ _ _ fun u => by
    rw [show (1 - (u : ℝ)) * (s + m * P) + u * (t + m * P) =
      (1 - (u : ℝ)) * s + u * t + m * P by ring]
    exact hz.int_mul m _

/-- A period from another start reads a conjugate word. -/
theorem readingOn_period (s t : ℝ) :
    readingOn z s (s + P) = readingOn z s t * readingOn z t (t + P) * (readingOn z s t)⁻¹ := by
  have h := readingOn_shift hz s t 1
  rw [Int.cast_one, one_mul] at h
  rw [readingOn_trans, ← readingOn_symm z s t]
  conv_rhs => rw [← readingOn_trans z s (s + P) (t + P), h]
  rw [readingOn_symm z s t, mul_inv_cancel_right]

/-- Several periods read a power. -/
theorem readingOn_periods (s : ℝ) (m : ℤ) :
    readingOn z s (s + P * m) = readingOn z s (s + P) ^ m := by
  have step : ∀ i : ℤ, readingOn z s (s + P * (i + 1 : ℤ)) =
      readingOn z s (s + P * i) * readingOn z s (s + P) := fun i => by
    rw [← readingOn_trans z s (s + P * i) (s + P * (i + 1 : ℤ)), ← readingOn_shift hz s (s + P) i]
    congr 2 <;> push_cast <;> ring
  induction m using Int.induction_on with
  | zero =>
    rw [zpow_zero, Int.cast_zero, mul_zero, add_zero]
    exact mul_left_cancel ((readingOn_trans z s s s).trans (mul_one _).symm)
  | succ i hi => rw [step, hi, zpow_add_one]
  | pred i hi =>
    have h := step (-(i : ℤ) - 1)
    rw [sub_add_cancel, hi] at h
    rw [zpow_sub_one, h, mul_inv_cancel_right]

end readingOn

variable {w : ℕ} {a : ℤ} {n : ℕ} {c : ℝ → S3} {t₀ T₀ κ σ η : ℝ} {j : ℤ}

/-- **Once round a twisted curve** from the point opposite its crossing. -/
theorem IsThin.readingOn_twistCurve (h : IsThin w a n c t₀ T₀ κ σ η)
    (g : C(↥(frontier sideOne), ↥twicePuncturedPlane)) (zk zc zb : C(ℝ, ↥(frontier sideOne)))
    (hk : ∀ t, (zk t : S3) = twistCurve w a n c t₀ T₀ κ σ j η t) (hc : ∀ t, (zc t : S3) = c t)
    (hb : ∀ T, (zb T : S3) = lanePoint w a n (T, 0)) :
    readingOn (g.comp zk) (t₀ + π) (t₀ + π + 2 * π) = readingOn (g.comp zc) (t₀ - π) t₀ *
      readingOn (g.comp zb) T₀ (T₀ + w) ^ j * readingOn (g.comp zc) t₀ (t₀ + π) := by
  obtain ⟨e₀, e₁, e₂, e₃, hom⟩ := h.homotopic j zk zc zb hk hc hb
  have hom' := reading_congr (Path.Homotopic.map hom g)
  have mc : ∀ {x y x' y' : ↥(frontier sideOne)} (γ : Path x y) (hx : x' = x) (hy : y' = y),
      (γ.cast hx hy).map g.continuous = (γ.map g.continuous).cast (congrArg g hx) (congrArg g hy) :=
    fun _ _ _ => rfl
  simp only [mc, map_pathOn, Path.map_trans, reading_trans, reading_cast] at hom'
  have pk : Function.Periodic (g.comp zk) (2 * π) := fun t => congrArg g (Subtype.ext (by
    rw [hk, hk]; exact h.twistCurve_periodic t))
  have pb : Function.Periodic (g.comp zb) w := fun T => congrArg g (Subtype.ext (by
    rw [hb, hb]; exact lanePoint_add_period h.width_pos (T, 0)))
  have hs := readingOn_shift pk (t₀ - π) (t₀ + π) 1
  rw [Int.cast_one, one_mul, show t₀ - π + 2 * π = t₀ + π by ring] at hs
  rw [hs, ← readingOn_periods pb]
  exact hom'

/-- **The word of a twisted curve**, in any part of the sphere that contains the surface. -/
theorem IsThin.exists_readingOn (h : IsThin w a n c t₀ T₀ κ σ η) {H : Set S3}
    (hsub : frontier sideOne ⊆ H) (f : C(↥H, ↥twicePuncturedPlane)) (zk zc zb : C(ℝ, ↥H))
    (hk : ∀ t, (zk t : S3) = twistCurve w a n c t₀ T₀ κ σ j η t) (hc : ∀ t, (zc t : S3) = c t)
    (hb : ∀ T, (zb T : S3) = lanePoint w a n (T, 0)) (s : ℝ) :
    ∃ u : FreeGroup (Fin 2), readingOn (f.comp zk) s (s + 2 * π) =
      MulAut.conj u (readingOn (f.comp zc) t₀ (t₀ + 2 * π) *
        readingOn (f.comp zb) T₀ (T₀ + w) ^ j) := by
  have hb' : ∀ T, lanePoint w a n (T, 0) ∈ frontier sideOne := fun T =>
    (h.chart (T, 0) (by simpa using mul_pos (abs_pos.2 h.crossing.slope_ne) h.pos)).2.2
  let sk : C(ℝ, ↥(frontier sideOne)) := ⟨fun t => ⟨zk t, hk t ▸ h.mem_frontier t⟩, by fun_prop⟩
  let sc : C(ℝ, ↥(frontier sideOne)) :=
    ⟨fun t => ⟨zc t, hc t ▸ h.crossing.mem_frontier t⟩, by fun_prop⟩
  let sb : C(ℝ, ↥(frontier sideOne)) := ⟨fun T => ⟨zb T, hb T ▸ hb' T⟩, by fun_prop⟩
  let g : C(↥(frontier sideOne), ↥twicePuncturedPlane) :=
    f.comp ⟨Set.inclusion hsub, continuous_inclusion hsub⟩
  have hround : readingOn (f.comp zk) (t₀ + π) (t₀ + π + 2 * π) =
      readingOn (f.comp zc) (t₀ - π) t₀ * readingOn (f.comp zb) T₀ (T₀ + w) ^ j *
        readingOn (f.comp zc) t₀ (t₀ + π) :=
    h.readingOn_twistCurve g sk sc sb hk hc hb
  have pk : Function.Periodic (f.comp zk) (2 * π) := fun t => congrArg f (Subtype.ext (by
    rw [hk, hk]; exact h.twistCurve_periodic t))
  have pc : Function.Periodic (f.comp zc) (2 * π) := fun t => congrArg f (Subtype.ext (by
    rw [hc, hc]; exact h.crossing.periodic t))
  set A := readingOn (f.comp zc) (t₀ - π) t₀
  set B := readingOn (f.comp zb) T₀ (T₀ + w) ^ j
  set C := readingOn (f.comp zc) t₀ (t₀ + π)
  have hCA : readingOn (f.comp zc) t₀ (t₀ + 2 * π) = C * A := by
    have h1 := readingOn_shift pc (t₀ - π) t₀ 1
    rw [Int.cast_one, one_mul, show t₀ - π + 2 * π = t₀ + π by ring] at h1
    rw [← readingOn_trans (f.comp zc) t₀ (t₀ + π), h1]
  have hp := readingOn_period pk s (t₀ + π)
  rw [hround] at hp
  refine ⟨readingOn (f.comp zk) s (t₀ + π) * C⁻¹, ?_⟩
  rw [hp, MulAut.conj_apply, hCA]
  group

/-- **The word of the twisted knot.** -/
theorem IsThin.reading_curveLoop (h : IsThin w a n c t₀ T₀ κ σ η) {H : Set S3}
    (hsub : frontier sideOne ⊆ H) (f : C(↥H, ↥twicePuncturedPlane))
    {k : Knot.Link (𝓡 3) S3 1} (hkH : ∀ t, k 0 t ∈ H)
    (hk : ∀ t, k 0 t = twistCurve w a n c t₀ T₀ κ σ j η t) (zc zb : C(ℝ, ↥H))
    (hc : ∀ t, (zc t : S3) = c t) (hb : ∀ T, (zb T : S3) = lanePoint w a n (T, 0)) :
    ∃ θ : MulAut (FreeGroup (Fin 2)), reading ((curveLoop H k hkH).map f.continuous) =
      θ (reading (pathOn (f.comp zc) t₀ (t₀ + 2 * π)) *
        reading (pathOn (f.comp zb) T₀ (T₀ + w)) ^ j) := by
  let zk : C(ℝ, ↥H) := ⟨fun t => ⟨k 0 t, hkH t⟩, (k.contMDiff 0).continuous.subtype_mk _⟩
  obtain ⟨u, hθ⟩ := h.exists_readingOn hsub f zk zc zb hk hc hb 0
  refine ⟨MulAut.conj u, ?_⟩
  rw [zero_add] at hθ
  refine Eq.trans ?_ hθ
  have e0 : f ⟨k 0 0, hkH 0⟩ = f.comp zk 0 := rfl
  have e1 : f ⟨k 0 0, hkH 0⟩ = f.comp zk (2 * π) :=
    congrArg f (Subtype.ext (show k 0 0 = k 0 (2 * π) by simpa using (k.periodic 0 0).symm))
  rw [readingOn, ← reading_cast (pathOn (f.comp zk) 0 (2 * π)) e0 e1]
  congr 1
  refine Path.ext (funext fun u => congrArg f (Subtype.ext ?_))
  show k 0 (2 * π * u) = k 0 ((AffineMap.lineMap (0 : ℝ) (2 * π)) (u : ℝ))
  rw [AffineMap.lineMap_apply_ring]
  ring_nf

/-- The circle of radius `1/2` in the plane without two points. -/
def halfCircle : C(Circle, ↥twicePuncturedPlane) :=
  ⟨fun u => ⟨(u : ℂ) / 2, by
    refine mem_twicePuncturedPlane.2 ⟨div_ne_zero u.coe_ne_zero two_ne_zero, fun e => ?_⟩
    have := congrArg norm e
    rw [norm_div, Circle.norm_coe] at this
    norm_num at this⟩, by fun_prop⟩

/-- The phase about `0` undoes the embedding of the circle. -/
theorem puncturePhase_halfCircle (u : Circle) : puncturePhase 0 (halfCircle u) = u := by
  refine Circle.ext ?_
  show (‖(u : ℂ) / 2 - puncture 0‖ : ℂ)⁻¹ * ((u : ℂ) / 2 - puncture 0) = u
  simp [puncture, Circle.norm_coe]
  ring

/-- The winding of a closed curve on the circle is read on the circle of radius `1/2`. -/
theorem hasWinding_of_readingOn {z : C(ℝ, Circle)} (hz : Function.Periodic z (2 * π)) :
    HasWinding z (phaseWeight 0 (readingOn (halfCircle.comp z) 0 (2 * π))).toAdd := by
  have e : halfCircle.comp z 0 = halfCircle.comp z (2 * π) :=
    congrArg halfCircle (by simpa using (hz 0).symm)
  have h := hasWinding_puncturePhase_reading 0
    ((pathOn (halfCircle.comp z) 0 (2 * π)).cast rfl e) (z := halfCircle.comp z) fun u => by
      rw [Path.cast_coe, pathOn_apply, mul_zero, zero_add, mul_comm (u : ℝ)]
  rw [reading_cast] at h
  simp only [ContinuousMap.comp_apply, puncturePhase_halfCircle] at h
  exact h

/-- **The windings of a twisted curve.** -/
theorem IsThin.hasWinding (h : IsThin w a n c t₀ T₀ κ σ η) (hn : 0 < n)
    (f : C(↥(sideOne ∩ sideTwo), Circle)) {k : Knot.Link (𝓡 3) S3 1}
    (hk : ∀ t, k 0 t = twistCurve w a n c t₀ T₀ κ σ j η t)
    (hkS : ∀ t, k 0 t ∈ sideOne ∩ sideTwo) {zc : C(ℝ, ↥(sideOne ∩ sideTwo))}
    (hc : ∀ t, (zc t : S3) = c t) (d e : ℤ) (hd : HasWinding (fun t => f (zc t)) d)
    (he : HasWinding (fun t => f ⟨braidKnot h.width_pos hn a 0 t, braidKnot_mem _ _ t⟩) e) :
    HasWinding (fun t => f ⟨k 0 t, hkS t⟩) (d + j * e) := by
  have hw' : (w : ℝ) ≠ 0 := by have := h.width_pos; positivity
  let zk : C(ℝ, ↥(sideOne ∩ sideTwo)) :=
    ⟨fun t => ⟨k 0 t, hkS t⟩, (k.contMDiff 0).continuous.subtype_mk _⟩
  let zs : C(ℝ, ↥(sideOne ∩ sideTwo)) :=
    ⟨fun t => ⟨braidKnot h.width_pos hn a 0 t, braidKnot_mem _ _ t⟩,
      ((braidKnot h.width_pos hn a).contMDiff 0).continuous.subtype_mk _⟩
  let zb : C(ℝ, ↥(sideOne ∩ sideTwo)) := zs.comp ⟨fun T => 2 * π * T / w, by fun_prop⟩
  have hb : ∀ T, (zb T : S3) = lanePoint w a n (T, 0) := fun T =>
    (lanePoint_zero h.width_pos hn T).symm
  have hper : ∀ z : C(ℝ, ↥(sideOne ∩ sideTwo)), Function.Periodic (fun t => (z t : S3)) (2 * π) →
      Function.Periodic (f.comp z) (2 * π) := fun z hz t => congrArg f (Subtype.ext (hz t))
  have pk := hper zk fun t => k.periodic 0 t
  have ps := hper zs fun t => (braidKnot h.width_pos hn a).periodic 0 t
  have pc := hper zc fun t => by simp only [hc]; exact h.crossing.periodic t
  set g := halfCircle.comp f
  obtain ⟨θ, hθ⟩ := h.exists_readingOn
    (isSmoothHeegaardSplitting_sides.inter_eq_frontier_fst ▸ Subset.rfl) g zk zc zb hk hc hb 0
  rw [zero_add] at hθ
  let W : FreeGroup (Fin 2) →* Multiplicative ℤ := phaseWeight 0
  have wk := hasWinding_of_readingOn pk
  have wc := (hasWinding_of_readingOn pc).unique hd
  have ws := (hasWinding_of_readingOn ps).unique he
  -- the windings do not see the place of the base point
  have hconj : ∀ (z : C(ℝ, ↥twicePuncturedPlane)) (P : ℝ), Function.Periodic z P → ∀ s t,
      W (readingOn z s (s + P)) = W (readingOn z t (t + P)) := by
    intro z P hz s t
    rw [readingOn_period hz s t, map_mul, map_mul, map_inv, mul_comm (W _), mul_inv_cancel_right]
  have pb : Function.Periodic (g.comp zb) w := fun T => congrArg g (Subtype.ext (by
    rw [hb, hb]; exact lanePoint_add_period h.width_pos (T, 0)))
  have hW : W (readingOn (g.comp zk) 0 (2 * π)) =
      W (readingOn (g.comp zc) 0 (2 * π)) * W (readingOn (g.comp zs) 0 (2 * π)) ^ j := by
    rw [hθ, MulAut.conj_apply, map_mul, map_mul, map_mul, map_inv, map_zpow, mul_comm (W θ),
      mul_inv_cancel_right, hconj (g.comp zc) (2 * π) (fun t => congrArg halfCircle (pc t)) t₀ 0,
      zero_add, hconj (g.comp zb) w pb T₀ 0, zero_add,
      readingOn_congr (g.comp zb) (g.comp zs) 0 w 0 (2 * π) fun v => by
        show g (zs (2 * π * ((1 - (v : ℝ)) * 0 + v * w) / w)) = g (zs _)
        congr 2
        field_simp
        ring]
  have he' : (W (readingOn (g.comp zk) 0 (2 * π))).toAdd = d + j * e := by
    rw [hW, toAdd_mul, toAdd_zpow, smul_eq_mul]
    exact congrArg₂ (fun x y => x + j * y) wc ws
  rw [← he']
  exact wk

end FloerLinks.Greene.Sporadic
