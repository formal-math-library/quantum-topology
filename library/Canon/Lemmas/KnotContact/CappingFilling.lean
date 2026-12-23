/-
Two fillings of one framed path differ by whole spheres.
-/
import Canon.Lemmas.KnotContact.WeightUnique
import Canon.Lemmas.Quaternion.KleinTwist

/-!
# Fillings of framed paths

Orthonormal pairs of vectors are covered twice by the unit quaternions.  The frames of two
cappings with the same path lift to them over the square, and along the path the lifts differ by
the quaternion of half the angle between the frames, so this angle gains a multiple of `4π`.

## Main statements

* `KnotContact.exists_int_angle_sub`: the angles of two cappings of one path differ by `4π k`.
-/

noncomputable section

namespace KnotContact

open scoped RealInnerProductSpace Quaternion
open Set Metric Quaternion

/-- A vector as an imaginary quaternion. -/
def imQuat (v : Space) : ℍ[ℝ] := ⟨0, v 0, v 1, v 2⟩

theorem continuous_imQuat : Continuous imQuat := by
  have hc : ∀ i : Fin 3, Continuous fun v : Space => v i := fun i => by fun_prop
  have h : Continuous fun v : Space =>
      (WithLp.toLp 2 ![0, v 0, v 1, v 2] : EuclideanSpace ℝ (Fin 4)) :=
    (PiLp.continuous_toLp 2 fun _ : Fin 4 => ℝ).comp (continuous_pi fun i => by
      fin_cases i <;> first | exact continuous_const | exact hc _)
  exact (Quaternion.linearIsometryEquivTuple.symm.continuous.comp h).congr fun v => rfl

theorem imQuat_pair_mem {v w : Space} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (h : ⟪v, w⟫ = 0) :
    (imQuat v, imQuat w) ∈ ImPairs := by
  have hsq : ∀ u : Space, ‖u‖ = 1 → u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 := fun u hu => by
    have := congrArg (· ^ 2) hu
    simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, ← sq] using this
  have hv' := hsq v hv
  have hw' := hsq w hw
  simp [PiLp.inner_apply, Fin.sum_univ_three] at h
  have key : ∀ a b : ℍ[ℝ], a.re = 0 → b.re = 0 →
      a.imI * a.imI + a.imJ * a.imJ + a.imK * a.imK = 1 →
      b.imI * b.imI + b.imJ * b.imJ + b.imK * b.imK = 1 →
      a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK = 0 → (a, b) ∈ ImPairs := by
    intro a b ha hb h1 h2 h3
    refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [ha, hb] <;> linarith
  exact key _ _ rfl rfl hv' hw' (by simp only [imQuat]; linarith)

theorem imQuat_turn {a b : Space} (h : ⟪a, b⟫ = 0) (x y : ℝ) :
    imQuat (x • b + y • cross a b) = x • imQuat b + y • (imQuat a * imQuat b) := by
  simp [PiLp.inner_apply, Fin.sum_univ_three] at h
  have key : ∀ p r u : ℍ[ℝ], p.re = 0 → p.imI = a 0 → p.imJ = a 1 → p.imK = a 2 →
      r.re = 0 → r.imI = b 0 → r.imJ = b 1 → r.imK = b 2 →
      u.re = 0 → u.imI = x * b 0 + y * (a 1 * b 2 - a 2 * b 1) →
      u.imJ = x * b 1 + y * (a 2 * b 0 - a 0 * b 2) →
      u.imK = x * b 2 + y * (a 0 * b 1 - a 1 * b 0) → u = x • r + y • (p * r) := by
    intro p r u p0 p1 p2 p3 r0 r1 r2 r3 u0 u1 u2 u3
    ext <;> simp [p0, p1, p2, p3, r0, r1, r2, r3, u0, u1, u2, u3] <;>
      first
        | ring1
        | exact Or.inr (by linarith)
        | exact Or.inl (by linarith)
  refine key _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ <;>
    simp [imQuat, cross, crossProduct]

/-- The quaternion that turns the frame by `φ` about its first vector. -/
def halfTurn (φ : ℝ) : sphere (0 : ℍ[ℝ]) 1 :=
  ⟨(⟨Real.cos (φ / 2), Real.sin (φ / 2), 0, 0⟩ : ℍ[ℝ]), mem_sphere_zero_iff_norm.2 (by
    have key : ∀ r : ℍ[ℝ], r.re ^ 2 + r.imI ^ 2 + r.imJ ^ 2 + r.imK ^ 2 = 1 → ‖r‖ = 1 :=
      fun r hr => by
        rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, sq,
          ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', hr]
    exact key _ (by simp))⟩

theorem continuous_halfTurn : Continuous halfTurn := by
  refine Continuous.subtype_mk ?_ _
  have h : Continuous fun φ : ℝ =>
      (WithLp.toLp 2 ![Real.cos (φ / 2), Real.sin (φ / 2), 0, 0] : EuclideanSpace ℝ (Fin 4)) :=
    (PiLp.continuous_toLp 2 fun _ : Fin 4 => ℝ).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop)
  exact (Quaternion.linearIsometryEquivTuple.symm.continuous.comp h).congr fun φ => rfl

theorem adPair_mul_halfTurn (q : sphere (0 : ℍ[ℝ]) 1) (φ : ℝ) :
    adPair (q * halfTurn φ) = ((adPair q).1,
      Real.cos φ • (adPair q).2 + Real.sin φ • ((adPair q).1 * (adPair q).2)) := by
  have key : ∀ r i j : ℍ[ℝ], r.re = Real.cos (φ / 2) → r.imI = Real.sin (φ / 2) → r.imJ = 0 →
      r.imK = 0 → i.re = 0 → i.imI = 1 → i.imJ = 0 → i.imK = 0 →
      j.re = 0 → j.imI = 0 → j.imJ = 1 → j.imK = 0 →
      r * i * star r = i ∧ r * j * star r = Real.cos φ • j + Real.sin φ • (i * j) := by
    intro r i j a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4
    have hc : Real.cos φ = Real.cos (φ / 2) ^ 2 - Real.sin (φ / 2) ^ 2 := by
      rw [← Real.cos_two_mul', show 2 * (φ / 2) = φ by ring]
    have hs : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
      rw [← Real.sin_two_mul, show 2 * (φ / 2) = φ by ring]
    have := Real.sin_sq_add_cos_sq (φ / 2)
    constructor <;> ext <;> simp [a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, c4, hc, hs] <;>
      linarith
  obtain ⟨h1, h2⟩ := key (halfTurn φ) ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl
  have e : ((q * halfTurn φ : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) = (q : ℍ[ℝ]) * halfTurn φ := rfl
  have hm (a b c : ℍ[ℝ]) : a * b * c * star (a * b) = a * (b * c * star b) * star a := by
    rw [star_mul]
    simp only [mul_assoc]
  have hq : star (q : ℍ[ℝ]) * (q : ℍ[ℝ]) = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self]
    simp
  have hqq (a b : ℍ[ℝ]) : (q : ℍ[ℝ]) * a * star (q : ℍ[ℝ]) * ((q : ℍ[ℝ]) * b * star (q : ℍ[ℝ])) =
      (q : ℍ[ℝ]) * (a * b) * star (q : ℍ[ℝ]) := by
    calc (q : ℍ[ℝ]) * a * star (q : ℍ[ℝ]) * ((q : ℍ[ℝ]) * b * star (q : ℍ[ℝ]))
        = (q : ℍ[ℝ]) * a * (star (q : ℍ[ℝ]) * (q : ℍ[ℝ])) * (b * star (q : ℍ[ℝ])) := by
          simp only [mul_assoc]
      _ = (q : ℍ[ℝ]) * (a * b) * star (q : ℍ[ℝ]) := by
          rw [hq, mul_one]
          simp only [mul_assoc]
  have main : ∀ i j : ℍ[ℝ],
      (halfTurn φ : ℍ[ℝ]) * i * star (halfTurn φ : ℍ[ℝ]) = i →
      (halfTurn φ : ℍ[ℝ]) * j * star (halfTurn φ : ℍ[ℝ]) =
        Real.cos φ • j + Real.sin φ • (i * j) →
      (q : ℍ[ℝ]) * halfTurn φ * i * star ((q : ℍ[ℝ]) * halfTurn φ) = q * i * star (q : ℍ[ℝ]) ∧
      (q : ℍ[ℝ]) * halfTurn φ * j * star ((q : ℍ[ℝ]) * halfTurn φ) =
        Real.cos φ • ((q : ℍ[ℝ]) * j * star (q : ℍ[ℝ])) +
          Real.sin φ • ((q : ℍ[ℝ]) * i * star (q : ℍ[ℝ]) * ((q : ℍ[ℝ]) * j * star (q : ℍ[ℝ]))) := by
    intro i j hi hj
    refine ⟨by rw [hm, hi], ?_⟩
    rw [hm, hj, hqq]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
  obtain ⟨m1, m2⟩ := main _ _ h1 h2
  refine Prod.ext ?_ ?_
  · show ((q * halfTurn φ : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) * _ * star _ = _
    rw [e]
    exact m1
  · show ((q * halfTurn φ : sphere (0 : ℍ[ℝ]) 1) : ℍ[ℝ]) * _ * star _ = _
    rw [e]
    exact m2

/-- A path in the unit quaternions over a constant pair is constant. -/
theorem lift_eq_of_const {f : ℝ → sphere (0 : ℍ[ℝ]) 1} (hf : Continuous f) {r : ℍ[ℝ] × ℍ[ℝ]}
    (h : ∀ s, adPair (f s) = r) (s s' : ℝ) : f s = f s' :=
  congrFun (isCoveringMap_adPairCover.eq_of_comp_eq (g₁ := f) (g₂ := fun _ => f s') hf
    continuous_const (funext fun t => Subtype.ext ((h t).trans (h s').symm)) s' rfl) s

/-- A point of the square near a given point of the plane. -/
def clampSquare (x : ℝ × ℝ) : ℝ × ℝ :=
  (projIcc (0 : ℝ) 1 zero_le_one x.1, projIcc (0 : ℝ) 1 zero_le_one x.2)

theorem clampSquare_mem (x : ℝ × ℝ) : clampSquare x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
  ⟨Subtype.coe_prop _, Subtype.coe_prop _⟩

theorem continuous_clampSquare : Continuous clampSquare :=
  (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))

/-- A null homotopy of frames lifts to the unit quaternions with one value at both ends of the
path and any prescribed one at the beginning. -/
theorem exists_lift_frame {F : ℝ × ℝ → Space × Space}
    (hF : ContinuousOn F (Icc 0 1 ×ˢ Icc 0 1))
    (ho : ∀ a ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ‖(F a).1‖ = 1 ∧ ‖(F a).2‖ = 1 ∧ ⟪(F a).1, (F a).2⟫ = 0)
    (he : ∀ r ∈ Icc (0 : ℝ) 1, F (0, r) = F (0, 0) ∧ F (1, r) = F (0, 0) ∧ F (r, 1) = F (0, 0))
    (q₀ : sphere (0 : ℍ[ℝ]) 1) (hq₀ : adPair q₀ = (imQuat (F (0, 0)).1, imQuat (F (0, 0)).2)) :
    ∃ g : ℝ → sphere (0 : ℍ[ℝ]) 1, Continuous g ∧ g 0 = q₀ ∧ g 1 = q₀ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, adPair (g t) = (imQuat (F (t, 0)).1, imQuat (F (t, 0)).2) := by
  have hc : Continuous fun x => F (clampSquare x) :=
    hF.comp_continuous continuous_clampSquare clampSquare_mem
  let G : C(ℝ × ℝ, ImPairs) := ⟨fun x => ⟨(imQuat (F (clampSquare x)).1,
      imQuat (F (clampSquare x)).2), imQuat_pair_mem (ho _ (clampSquare_mem x)).1
      (ho _ (clampSquare_mem x)).2.1 (ho _ (clampSquare_mem x)).2.2⟩,
    ((continuous_imQuat.comp hc.fst).prodMk (continuous_imQuat.comp hc.snd)).subtype_mk _⟩
  have h0 : clampSquare (0, 0) = (0, 0) := by simp [clampSquare, projIcc]
  obtain ⟨t, ⟨ht0, ht⟩, -⟩ := isCoveringMap_adPairCover.existsUnique_continuousMap_lifts G (0, 0)
    q₀ (Subtype.ext (by rw [adPairCover]; simp [G, h0, hq₀]))
  have htG : ∀ x, adPair (t x) = (imQuat (F (clampSquare x)).1, imQuat (F (clampSquare x)).2) :=
    fun x => congrArg Subtype.val (congrFun ht x)
  have hconst : ∀ γ : ℝ → ℝ × ℝ, Continuous γ → (∀ s, F (clampSquare (γ s)) = F (0, 0)) →
      ∀ s s', t (γ s) = t (γ s') := fun γ hγ hF0 =>
    lift_eq_of_const (t.continuous.comp hγ) (r := (imQuat (F (0, 0)).1, imQuat (F (0, 0)).2))
      fun s => by rw [htG, hF0]
  have hp : ∀ s : ℝ, (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) ∈ Icc (0 : ℝ) 1 :=
    fun s => Subtype.coe_prop _
  have e1 := hconst (fun s => (0, s)) (by fun_prop) (fun s => by
    simpa [clampSquare, projIcc] using (he _ (hp s)).1) 0 1
  have e2 := hconst (fun s => (s, 1)) (by fun_prop) (fun s => by
    simpa [clampSquare, projIcc] using (he _ (hp s)).2.2) 0 1
  have e3 := hconst (fun s => (1, s)) (by fun_prop) (fun s => by
    simpa [clampSquare, projIcc] using (he _ (hp s)).2.1) 1 0
  refine ⟨fun s => t (s, 0), t.continuous.comp (by fun_prop), ht0, ?_, fun s hs => ?_⟩
  · exact ((e1.trans e2).trans e3).symm.trans ht0
  · rw [htG, show clampSquare (s, 0) = (s, 0) by simp [clampSquare, projIcc, hs.1, hs.2]]

/-- The angles of the tangent in two cappings of one path gain amounts that differ by a multiple
of `4π`. -/
theorem exists_int_angle_sub {K : SpaceKnot} {N : ℝ → Space} {c : ReebChord K}
    (γ γ' : FramedPath K N c) (hs : γ'.startCoord = γ.startCoord)
    (hf : γ'.finishCoord = γ.finishCoord) :
    ∃ k : ℤ, γ'.jump 2 - γ.jump 2 = k * (4 * Real.pi) := by
  set φ : ℝ → ℝ := fun t => γ.angle t - γ'.angle t with hφ
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, (t, (0 : ℝ)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    fun t ht => ⟨ht, le_rfl, zero_le_one⟩
  have hrel : ∀ t ∈ Icc (0 : ℝ) 1, (γ'.frame (t, 0)).1 = (γ.frame (t, 0)).1 ∧
      (γ'.frame (t, 0)).2 = Real.cos (φ t) • (γ.frame (t, 0)).2 +
        Real.sin (φ t) • cross (γ.frame (t, 0)).1 (γ.frame (t, 0)).2 := by
    intro t ht
    obtain ⟨b1, b2⟩ := γ.bottom t ht
    obtain ⟨b1', b2'⟩ := γ'.bottom t ht
    rw [hs, hf] at b1' b2'
    have e1 : (γ'.frame (t, 0)).1 = (γ.frame (t, 0)).1 := b1'.trans b1.symm
    rw [e1] at b2'
    refine ⟨e1, ?_⟩
    obtain ⟨o1, o2, o3⟩ := γ.orthonormal _ (hI t ht)
    obtain ⟨o1', o2', o3'⟩ := γ'.orthonormal _ (hI t ht)
    rw [e1] at o3'
    set p := (γ.frame (t, 0)).1
    set a := (γ.frame (t, 0)).2
    set b := (γ'.frame (t, 0)).2
    have hu : IsUnitPair p a := ⟨o1, o2, by rw [real_inner_comm]; exact o3⟩
    have hu' : IsUnitPair p b := ⟨o1, o2', by rw [real_inner_comm]; exact o3'⟩
    have key := exp_angle_eq hu hu' (b2.symm.trans b2')
    have hq : frameRatio p a b = Complex.exp (φ t * Complex.I) := by
      have : Complex.exp ((γ'.angle t : ℂ) * Complex.I) *
          Complex.exp (φ t * Complex.I) = Complex.exp (γ.angle t * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        simp only [hφ]
        push_cast
        ring
      exact mul_left_cancel₀ (Complex.exp_ne_zero _) (key.symm.trans this.symm)
    have hre := congrArg Complex.re hq
    have him := congrArg Complex.im hq
    simp [frameRatio, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at hre him
    obtain ⟨pp, aa, pa⟩ := hu.inner_self
    obtain ⟨-, bb, pb⟩ := hu'.inner_self
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, inner_cross_cross, pp, aa, pa, bb,
      (inner_self_cross p a).2, real_inner_comm a (cross p a), real_inner_comm b a,
      real_inner_comm b (cross p a), hre, him]
    linear_combination -Real.sin_sq_add_cos_sq (φ t)
  obtain ⟨o1, o2, o3⟩ := γ.orthonormal _ (hI 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨q₀, hq₀⟩ := exists_adPair_eq (imQuat_pair_mem o1 o2 o3)
  obtain ⟨g, hg, g0, g1, hgF⟩ :=
    exists_lift_frame γ.continuousOn_frame γ.orthonormal γ.edges q₀ hq₀
  have hturn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, adPair q =
      (imQuat (γ.frame (t, 0)).1, imQuat (γ.frame (t, 0)).2) →
      adPair (q * halfTurn (φ t)) =
        (imQuat (γ'.frame (t, 0)).1, imQuat (γ'.frame (t, 0)).2) := by
    intro t ht q hq
    obtain ⟨e1, e2⟩ := hrel t ht
    obtain ⟨-, -, o⟩ := γ.orthonormal _ (hI t ht)
    rw [adPair_mul_halfTurn, hq, e1, e2, imQuat_turn o]
  obtain ⟨g', hg', g0', g1', hgF'⟩ := exists_lift_frame γ'.continuousOn_frame γ'.orthonormal
    γ'.edges (q₀ * halfTurn (φ 0)) (hturn 0 ⟨le_rfl, zero_le_one⟩ q₀ hq₀)
  set P : ℝ → ℝ := fun t => φ (projIcc (0 : ℝ) 1 zero_le_one t)
  have hPc : Continuous P := (γ.continuousOn_angle.sub γ'.continuousOn_angle).comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun _ => Subtype.coe_prop _
  have hclamp : ∀ s : ℝ, (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) ∈ Icc (0 : ℝ) 1 :=
    fun s => Subtype.coe_prop _
  let π' : ℝ → ℝ := fun s => (projIcc (0 : ℝ) 1 zero_le_one s : ℝ)
  have hπ' : Continuous π' := continuous_subtype_val.comp continuous_projIcc
  have heq := congrFun (isCoveringMap_adPairCover.eq_of_comp_eq
    (g₁ := fun s => g' (π' s)) (g₂ := fun s => g (π' s) * halfTurn (P s)) (hg'.comp hπ')
    ((hg.comp hπ').mul (continuous_halfTurn.comp hPc))
    (funext fun s => Subtype.ext ((hgF' _ (hclamp s)).trans
      (hturn _ (hclamp s) _ (hgF _ (hclamp s))).symm)) 0
    (by simp [π', P, projIcc, g0, g0'])) 1
  have h1 : halfTurn (φ 0) = halfTurn (φ 1) := by
    simpa [π', P, projIcc, g1, g1'] using heq
  have hc := congrArg (fun x : sphere (0 : ℍ[ℝ]) 1 => (x : ℍ[ℝ]).re) h1
  have hsn := congrArg (fun x : sphere (0 : ℍ[ℝ]) 1 => (x : ℍ[ℝ]).imI) h1
  simp [halfTurn] at hc hsn
  obtain ⟨k, hk⟩ := exists_int_of_cos_sin hc hsn
  refine ⟨k, ?_⟩
  simp only [FramedPath.jump, Matrix.cons_val, hφ] at hk ⊢
  linarith

end KnotContact

end
