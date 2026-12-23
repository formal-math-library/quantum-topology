/-
Polygons that follow a link closely and pass exactly through the double points of its shadow.
-/
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.FloerLinks.Picture.Separation

/-!
# Tight polygons

For closed space curves whose shadows are in general position there is a polygon, with equally
many edges for all curves, that is first-order close to the curves and passes at the same
parameters through all points over double points: the nodes next to such a point are moved by the
error of the sampled polygon there.  The difference of the shadows is then small against the
distance of the points of the shadow of the polygon, so the shadows have the same double points.

## Main definitions and results

* `FloerLinks.Picture.shadowCurves γ`: the shadows.
* `FloerLinks.Picture.IsTight`: polygons of this kind.
* `FloerLinks.Picture.tightVertices`: the vertices; `exists_forall_isTight`, `exists_isTight`:
  they give tight polygons.
* `FloerLinks.Picture.IsTight.displacement_le`: the Lipschitz estimate.
* `FloerLinks.Picture.IsTight.isDoublePair_of_eq`: no other double points.
-/

open Set

open Diagram (SameParam vertProj vertProjL polygonLoop polygonAngle polygonEdgeAt)

noncomputable section

namespace FloerLinks.Picture

variable {k N : ℕ}

/-- The vertical shadows of space curves. -/
def shadowCurves (γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)) :
    Fin k → ℝ → EuclideanSpace ℝ (Fin 2) :=
  fun i t => vertProj (γ i t)

/-- The shadows of polygons. -/
abbrev polygonShadows (v : Fin k → Fin (N + 1) → EuclideanSpace ℝ (Fin 3)) :
    Fin k → ℝ → EuclideanSpace ℝ (Fin 2) :=
  shadowCurves fun i => polygonLoop (v i)

/-- The length of a step of a polygon with `N + 1` edges. -/
def step (N : ℕ) : ℝ := 2 * Real.pi / (N + 1)

/-- A step is positive. -/
theorem step_pos (N : ℕ) : 0 < step N := div_pos Real.two_pi_pos (by positivity)

/-- The vertical projection does not lengthen. -/
theorem norm_vertProj_le (x : EuclideanSpace ℝ (Fin 3)) : ‖vertProj x‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp only [vertProj, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  linarith [sq_nonneg ‖x 2‖]

/-- Fineness passes to the shadows. -/
theorem IsFine.shadow {γ P : ℝ → EuclideanSpace ℝ (Fin 3)} {ε ρ h : ℝ} (H : IsFine γ P ε ρ h)
    (hγ : Differentiable ℝ γ) :
    IsFine (fun t => vertProj (γ t)) (fun t => vertProj (P t)) ε ρ h := by
  refine ⟨fun θ => ?_, fun θ s t hs ht => ?_⟩
  · simp only [← Diagram.vertProjL_apply, ← map_sub]
    exact (norm_vertProj_le _).trans (H.close θ)
  · rw [Diagram.deriv_vertProj_comp (hγ θ)]
    simp only [← Diagram.vertProjL_apply, ← map_sub, ← map_smul]
    exact (norm_vertProj_le _).trans (H.secant θ s t hs ht)

/-- The polygons `v` follow the curves `γ` closely and meet them over the double points of the
shadows, which are met inside edges. -/
structure IsTight (γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3))
    (v : Fin k → Fin (N + 1) → EuclideanSpace ℝ (Fin 3)) (m M δ ε ρ c : ℝ) : Prop where
  gen : IsGeneric (shadowCurves γ)
  inj : ∀ i j s t, γ i s = γ j t → SameParam i j s t
  bounds : Bounds (shadowCurves γ) m M δ
  close_imp : ∀ i j s t, ‖shadowCurves γ i s - shadowCurves γ j t‖ < c →
    (i = j ∧ ∃ l : ℤ, |s - t - l * (2 * Real.pi)| < ρ) ∨
      ∃ s₀ t₀, IsDoublePair (shadowCurves γ) i j s₀ t₀ ∧ |s - s₀| < ρ ∧ |t - t₀| < ρ
  smooth : ∀ i, IsFine (shadowCurves γ i) (shadowCurves γ i) ε ρ (step N)
  fine : ∀ i, IsFine (shadowCurves γ i) (polygonShadows v i) ε ρ (step N)
  exact_of_double : ∀ i j s t, IsDoublePair (shadowCurves γ) i j s t → polygonLoop (v i) s = γ i s
  free : ∀ i j s t, IsDoublePair (shadowCurves γ) i j s t → ∀ z : ℤ, s ≠ polygonAngle N z
  speed_nonneg : 0 ≤ M
  eps_pos : 0 < ε
  eps_le : 16 * ε ≤ m
  rho_le : 2 * ρ ≤ δ
  step_le : step N ≤ ρ
  step_lt : 4 * step N < δ
  gap_small : 32 * (M + ε) * step N < c

/-- The parameter is one of a double point of the shadows. -/
def IsDoubleParam (f : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (i : Fin k) (s : ℝ) : Prop :=
  ∃ j t, IsDoublePair f i j s t

open Classical in
/-- The equally spaced points of the curves, those within a step of a double parameter moved by
the error of the sampled polygon at that parameter. -/
def tightVertices (γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)) (N : ℕ) :
    Fin k → Fin (N + 1) → EuclideanSpace ℝ (Fin 3) :=
  fun i => sample (γ i) N + fun a : Fin (N + 1) =>
    if h : ∃ s, IsDoubleParam (shadowCurves γ) i s ∧
        ∃ l : ℤ, |s + l * (2 * Real.pi) - polygonAngle N (a : ℕ)| < step N then
      γ i h.choose - polygonLoop (sample (γ i) N) h.choose else 0

/-- A node farther than a step from all double parameters keeps the point of the curve. -/
theorem tightVertices_of_far {γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)} {i : Fin k}
    {a : Fin (N + 1)} (h : ∀ s, IsDoubleParam (shadowCurves γ) i s → ∀ l : ℤ,
      step N ≤ |s + l * (2 * Real.pi) - polygonAngle N (a : ℕ)|) :
    tightVertices γ N i a = γ i (polygonAngle N (a : ℕ)) := by
  have hn : ¬ ∃ s, IsDoubleParam (shadowCurves γ) i s ∧
      ∃ l : ℤ, |s + l * (2 * Real.pi) - polygonAngle N (a : ℕ)| < step N :=
    fun ⟨s, hs, l, hl⟩ => absurd (h s hs l) (not_le.2 hl)
  simp only [tightVertices, Pi.add_apply, dif_neg hn, add_zero, sample]

/-- A node within a step of a double parameter is moved by the error at that parameter. -/
theorem tightVertices_edgeAt {γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)} {m M δ : ℝ}
    (hgen : IsGeneric (shadowCurves γ)) (hper : ∀ i, Function.Periodic (γ i) (2 * Real.pi))
    (hb : Bounds (shadowCurves γ) m M δ) (hN : 2 * step N ≤ δ) {i : Fin k} {s : ℝ}
    (h : IsDoubleParam (shadowCurves γ) i s) {x : ℤ} (hx : |s - polygonAngle N x| < step N) :
    tightVertices γ N i (polygonEdgeAt N x) =
      γ i (polygonAngle N x) + (γ i s - polygonLoop (sample (γ i) N) s) := by
  obtain ⟨j, t, h⟩ := h
  set a := polygonEdgeAt N (x : ℝ) with ha
  obtain ⟨q, hq⟩ : ∃ q : ℤ, polygonAngle N (a : ℕ) = polygonAngle N x + q * (2 * Real.pi) := by
    refine ⟨-(x / ((N : ℤ) + 1)), ?_⟩
    rw [← Diagram.polygonAngle_add_int_mul]
    congr 1
    have h1 : ((a : ℕ) : ℤ) = x % ((N : ℤ) + 1) := by
      rw [ha, Diagram.polygonEdgeAt_coe, Int.floor_intCast]
    have h2 := Int.emod_add_mul_ediv x ((N : ℤ) + 1)
    have : ((a : ℕ) : ℤ) = x + -(x / ((N : ℤ) + 1)) * ((N : ℤ) + 1) := by
      rw [h1]
      linarith
    exact_mod_cast this
  have hex : ∃ s, IsDoubleParam (shadowCurves γ) i s ∧
      ∃ l : ℤ, |s + l * (2 * Real.pi) - polygonAngle N (a : ℕ)| < step N :=
    ⟨s, ⟨j, t, h⟩, q, by
      rw [hq]
      convert hx using 2
      ring⟩
  simp only [tightVertices, Pi.add_apply, dif_pos hex, sample]
  obtain ⟨⟨j', t', h'⟩, l, hl⟩ := hex.choose_spec
  have hkey : hex.choose + ((l - q : ℤ) : ℝ) * (2 * Real.pi) = s := by
    refine hb.gap i j' _ _ i j s t (h'.add_periods hgen (l - q) 0) h ?_
    push_cast
    obtain ⟨a1, a2⟩ := abs_lt.1 hx
    obtain ⟨b1, b2⟩ := abs_lt.1 hl
    exact abs_lt.2 ⟨by linarith [hq], by linarith [hq]⟩
  have eγ := (hper i).int_mul (l - q) hex.choose
  have eP := (Diagram.polygonLoop_periodic (sample (γ i) N)).int_mul (l - q) hex.choose
  rw [hkey] at eγ eP
  rw [eγ, eP, show γ i (polygonAngle N (a : ℕ)) = γ i (polygonAngle N x) from
    (congrArg (γ i) hq).trans ((hper i).int_mul q _)]

/-- All polygons with sufficiently many edges whose nodes avoid the double parameters are tight,
with the same constants, of which `ε` and `ρ` may be as small as wanted. -/
theorem exists_forall_isTight {γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hgen : IsGeneric (shadowCurves γ)) (hγ : ∀ i, ContDiff ℝ 1 (γ i))
    (hper : ∀ i, Function.Periodic (γ i) (2 * Real.pi))
    (hinj : ∀ i j s t, γ i s = γ j t → SameParam i j s t) {e₀ : ℝ} (he₀ : 0 < e₀) :
    ∃ (m M δ ε ρ c : ℝ) (N₀ : ℕ), ε ≤ e₀ ∧ ρ ≤ e₀ ∧ ∀ N, N₀ ≤ N →
      (∀ i j s t, IsDoublePair (shadowCurves γ) i j s t → ∀ z : ℤ, s ≠ polygonAngle N z) →
      IsTight γ (tightVertices γ N) m M δ ε ρ c := by
  classical
  obtain ⟨m, M₀, δ, hb₀⟩ := exists_bounds hgen
  have hb : Bounds (shadowCurves γ) m |M₀| δ :=
    ⟨hb₀.pos, hb₀.gap_pos, fun i t => ⟨(hb₀.speed i t).1, (hb₀.speed i t).2.trans (le_abs_self _)⟩,
      hb₀.frame, hb₀.gap⟩
  obtain ⟨e, he, hem, hee⟩ : ∃ e : ℝ, 0 < e ∧ 48 * e ≤ m ∧ 3 * e ≤ e₀ :=
    ⟨min (m / 48) (e₀ / 3), lt_min (by linarith [hb.pos]) (by linarith),
      by linarith [min_le_left (m / 48) (e₀ / 3)], by linarith [min_le_right (m / 48) (e₀ / 3)]⟩
  choose ρ₁ hρ₁ N₁ hN₁ using fun i => exists_forall_isFine (hγ i) (hper i) he
  choose η hη Hη using fun i => Knot.exists_forall_norm_sub_le_of_periodic
    ((hgen.contDiff i).continuous_deriv le_rfl) (periodic_deriv (hgen.periodic i))
    (show (0 : ℝ) < 3 * e by linarith)
  obtain ⟨r₁, hr₁, hr₁le⟩ := Knot.exists_pos_forall_le_of_finite ρ₁ hρ₁
  obtain ⟨r₂, hr₂, hr₂le⟩ := Knot.exists_pos_forall_le_of_finite η hη
  obtain ⟨ρ, hρ, hρ1, hρ2, hρ3, hρe⟩ :
      ∃ ρ, 0 < ρ ∧ ρ ≤ r₁ ∧ 2 * ρ ≤ r₂ ∧ 2 * ρ ≤ δ ∧ ρ ≤ e₀ :=
    ⟨min r₁ (min (r₂ / 2) (min (δ / 2) e₀)),
      lt_min hr₁ (lt_min (half_pos hr₂) (lt_min (half_pos hb.gap_pos) he₀)), min_le_left _ _,
      (le_div_iff₀' two_pos).1 ((min_le_right _ _).trans (min_le_left _ _)),
      (le_div_iff₀' two_pos).1
        (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)),
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)⟩
  obtain ⟨c, hc, hclose⟩ := exists_close_imp hgen hρ
  have hA : 0 < 32 * (|M₀| + 3 * e) := by positivity
  obtain ⟨b, hb0, hbρ, hbδ, hbc⟩ : ∃ b, 0 < b ∧ b ≤ ρ ∧ 4 * b ≤ δ ∧
      32 * (|M₀| + 3 * e) * b ≤ c :=
    ⟨min ρ (min (δ / 4) (c / (32 * (|M₀| + 3 * e)))),
      lt_min hρ (lt_min (by linarith [hb.gap_pos]) (div_pos hc hA)), min_le_left _ _,
      (le_div_iff₀' four_pos).1 ((min_le_right _ _).trans (min_le_left _ _)),
      (le_div_iff₀' hA).1 ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * Real.pi / b)
  refine ⟨m, |M₀|, δ, 3 * e, ρ, c, max N₀ (Finset.univ.sup N₁), hee, hρe,
    fun N hN hfree => ?_⟩
  have hNb : step N < b := by
    rw [step, div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hb0] at hN₀
    have : (N₀ : ℝ) ≤ N := by exact_mod_cast (le_max_left _ _).trans hN
    nlinarith
  have hfine := fun i => hN₁ i N
    (((Finset.le_sup (Finset.mem_univ i)).trans (le_max_right _ _)).trans hN)
  refine ⟨hgen, hinj, hb, hclose, fun i => ?_, fun i => ?_, ?_, hfree, abs_nonneg _,
    by linarith, by linarith, hρ3, hNb.le.trans hbρ, by linarith,
    lt_of_lt_of_le ((mul_lt_mul_iff_right₀ hA).2 hNb) hbc⟩
  · refine ⟨fun θ => ?_, fun θ s t hs ht => ?_⟩
    · rw [sub_self, norm_zero]
      exact mul_nonneg (by linarith) (step_pos N).le
    · wlog hst : s ≤ t generalizing s t with hw
      · rw [abs_sub_comm t s]
        refine le_of_eq_of_le ?_ (hw t s ht hs (le_of_not_ge hst))
        exact (norm_neg _).symm.trans (congrArg _ (by module))
      rw [abs_of_nonneg (sub_nonneg.2 hst)]
      obtain ⟨hs1, hs2⟩ := abs_le.1 hs
      obtain ⟨ht1, ht2⟩ := abs_le.1 ht
      exact norm_sub_sub_smul_deriv_le ((hgen.contDiff i).differentiable one_ne_zero) hst
        fun x hx => Hη i θ x (abs_lt.2 ⟨by linarith [hx.1, hr₂le i], by linarith [hx.2, hr₂le i]⟩)
  · have hR : ∀ a, ‖(if h : ∃ s, IsDoubleParam (shadowCurves γ) i s ∧
        ∃ l : ℤ, |s + l * (2 * Real.pi) - polygonAngle N (a : Fin (N + 1)).val| < step N then
        γ i h.choose - polygonLoop (sample (γ i) N) h.choose else 0)‖ ≤ e * step N := by
      intro a
      split_ifs with h
      · rw [norm_sub_rev]
        exact (hfine i).close _
      · rw [norm_zero]
        exact mul_nonneg he.le (step_pos N).le
    have h0 := ((hfine i).add_nodes he.le hR).shadow ((hγ i).differentiable one_ne_zero)
    exact ⟨h0.close, fun θ s t hs ht => h0.secant θ s t (hs.trans (hρ1.trans (hr₁le i)))
      (ht.trans (hρ1.trans (hr₁le i)))⟩
  · intro i j s t h
    obtain ⟨z, hz0, hz1⟩ := exists_node N s
    have e1 := polygonAngle_add_one N (z : ℝ)
    rw [← step] at e1
    have hz0' : polygonAngle N z < s := lt_of_le_of_ne hz0 (fun e => hfree i j s t h z e.symm)
    have k0 := tightVertices_edgeAt hgen hper hb (by linarith) ⟨j, t, h⟩ (x := z)
      (abs_lt.2 ⟨by linarith [step_pos N], by linarith⟩)
    have k1 := tightVertices_edgeAt hgen hper hb (by linarith) ⟨j, t, h⟩ (x := z + 1)
      (abs_lt.2 ⟨by push_cast; linarith, by push_cast; linarith [step_pos N]⟩)
    have hx : (z : ℝ) ≤ s * ((N : ℝ) + 1) / (2 * Real.pi) ∧
        s * ((N : ℝ) + 1) / (2 * Real.pi) ≤ (z : ℝ) + 1 := by
      constructor
      · rw [← (Diagram.polygonAngle_strictMono N).le_iff_le, Diagram.polygonAngle_mul_div]
        exact hz0
      · rw [← (Diagram.polygonAngle_strictMono N).le_iff_le, Diagram.polygonAngle_mul_div]
        exact hz1.le
    push_cast at k1
    have hline : ∀ w : Fin (N + 1) → EuclideanSpace ℝ (Fin 3), polygonLoop w s =
        AffineMap.lineMap (w (polygonEdgeAt N z)) (w (polygonEdgeAt N ((z : ℝ) + 1)))
          (s * ((N : ℝ) + 1) / (2 * Real.pi) - z) := fun w => by
      rw [polygonLoop, Diagram.polygonRun_of_floor_le _ (z : ℝ) (by simpa using hx.1)
        (by simpa using hx.2), ← Diagram.polygonEdgeAt_add_one, Int.floor_intCast]
    have hnode : ∀ x : ℤ, sample (γ i) N (polygonEdgeAt N x) = γ i (polygonAngle N x) := fun x => by
      rw [sample_polygonEdgeAt (hper i), Int.floor_intCast]
    have h0 := hline (sample (γ i) N)
    have h1 := hnode (z + 1)
    push_cast at h1
    rw [hnode z, h1] at h0
    rw [hline, k0, k1, h0]
    simp only [AffineMap.lineMap_apply_module]
    module

/-- Tight polygons exist. -/
theorem exists_isTight {γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hgen : IsGeneric (shadowCurves γ)) (hγ : ∀ i, ContDiff ℝ 1 (γ i))
    (hper : ∀ i, Function.Periodic (γ i) (2 * Real.pi))
    (hinj : ∀ i j s t, γ i s = γ j t → SameParam i j s t)
    (hfree : ∀ i j s t, IsDoublePair (shadowCurves γ) i j s t →
      ∀ (N : ℕ) (z : ℤ), s ≠ polygonAngle N z) :
    ∃ (N : ℕ) (v : Fin k → Fin (N + 1) → EuclideanSpace ℝ (Fin 3)) (m M δ ε ρ c : ℝ),
      IsTight γ v m M δ ε ρ c := by
  obtain ⟨m, M, δ, ε, ρ, c, N₀, -, -, h⟩ := exists_forall_isTight hgen hγ hper hinj one_pos
  exact ⟨N₀, _, m, M, δ, ε, ρ, c, h N₀ le_rfl fun i j s t hd z => hfree i j s t hd N₀ z⟩

namespace IsTight

variable {γ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)}
  {v : Fin k → Fin (N + 1) → EuclideanSpace ℝ (Fin 3)} {m M δ ε ρ c : ℝ}
  (T : IsTight γ v m M δ ε ρ c)

include T

/-- Over a double point the shadow of the polygon passes through the double point. -/
theorem shadow_eq_of_double {i j : Fin k} {s t : ℝ} (h : IsDoublePair (shadowCurves γ) i j s t) :
    polygonShadows v i s = shadowCurves γ i s := by
  show vertProj (polygonLoop (v i) s) = vertProj (γ i s)
  rw [T.exact_of_double i j s t h]

omit T in
/-- The shadows of the polygons are periodic. -/
theorem periodic_shadow (i : Fin k) : Function.Periodic (polygonShadows v i) (2 * Real.pi) := fun
    θ =>
  congrArg vertProj (Diagram.polygonLoop_periodic (v i) θ)

/-- The displacement of the shadow of the polygons onto the shadows of the curves differs at two
parameters by at most a quarter of the distance of the points. -/
theorem displacement_le (i j : Fin k) (θ φ : ℝ) :
    ‖(shadowCurves γ i θ - polygonShadows v i θ) - (shadowCurves γ j φ - polygonShadows v j φ)‖ ≤
      1 / 4 * ‖polygonShadows v i θ - polygonShadows v j φ‖ := by
  have hsmall := T.eps_le
  have hεp := T.eps_pos
  by_cases hlt : ‖shadowCurves γ i θ - shadowCurves γ j φ‖ < c
  · rcases T.close_imp i j θ φ hlt with ⟨rfl, z, hz⟩ | ⟨s₀, t₀, h, hs, ht⟩
    · set φ' := φ + z * (2 * Real.pi) with hφ'
      have e1 : shadowCurves γ i φ' = shadowCurves γ i φ := (T.gen.periodic i).int_mul z φ
      have e2 : polygonShadows v i φ' = polygonShadows v i φ := (periodic_shadow i).int_mul z φ
      rw [← e1, ← e2]
      have hz' : |φ' - θ| ≤ ρ := by
        rw [abs_sub_comm, hφ', ← sub_sub]
        exact hz.le
      have h0 : |θ - θ| ≤ ρ := by simpa using (abs_nonneg _).trans hz'
      have a1 := (T.smooth i).secant θ φ' θ hz' h0
      have a2 := (T.fine i).secant θ φ' θ hz' h0
      have hsp := (T.bounds.speed i θ).1
      have hn : |θ - φ'| * m ≤ ‖(θ - φ') • deriv (shadowCurves γ i) θ‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hsp (abs_nonneg _)
      have low : (m - ε) * |θ - φ'| ≤ ‖polygonShadows v i θ - polygonShadows v i φ'‖ := by
        have := norm_le_insert' ((θ - φ') • deriv (shadowCurves γ i) θ)
            (polygonShadows v i θ - polygonShadows v i φ')
        rw [norm_sub_rev ((θ - φ') • _)] at this
        linarith
      calc ‖shadowCurves γ i θ - polygonShadows v i θ -
          (shadowCurves γ i φ' - polygonShadows v i φ')‖
          = ‖(shadowCurves γ i θ - shadowCurves γ i φ' - (θ - φ') • deriv (shadowCurves γ i) θ) -
              (polygonShadows v i θ - polygonShadows v i φ' - (θ - φ') • deriv (shadowCurves γ i)
                  θ)‖ := by
            congr 1
            abel
        _ ≤ 2 * ε * |θ - φ'| := (norm_sub_le _ _).trans (by linarith)
        _ ≤ 1 / 4 * ((m - ε) * |θ - φ'|) := by nlinarith [abs_nonneg (θ - φ')]
        _ ≤ _ := by linarith
    · have hρ0 : |s₀ - s₀| ≤ ρ ∧ |t₀ - t₀| ≤ ρ := by
        simpa using (abs_nonneg _).trans hs.le
      have a1 := (T.smooth i).secant s₀ s₀ θ hρ0.1 hs.le
      have a2 := (T.fine i).secant s₀ s₀ θ hρ0.1 hs.le
      have b1 := (T.smooth j).secant t₀ t₀ φ hρ0.2 ht.le
      have b2 := (T.fine j).secant t₀ t₀ φ hρ0.2 ht.le
      have eq0 : polygonShadows v i s₀ = shadowCurves γ i s₀ := T.shadow_eq_of_double h
      have eq1 : polygonShadows v j t₀ = shadowCurves γ i s₀ :=
          (T.shadow_eq_of_double h.symm).trans h.1.symm
      have eq2 : shadowCurves γ j t₀ = shadowCurves γ i s₀ := h.1.symm
      rw [eq0] at a2
      rw [eq1] at b2
      rw [eq2] at b1
      set X := shadowCurves γ i s₀
      set A := (θ - s₀) • deriv (shadowCurves γ i) s₀
      set B := (φ - t₀) • deriv (shadowCurves γ j) t₀
      have hn : m * (|θ - s₀| + |φ - t₀|) ≤ ‖A - B‖ := by
        have := T.bounds.frame i j s₀ t₀ h (θ - s₀) (-(φ - t₀))
        rwa [abs_neg, neg_smul, ← sub_eq_add_neg] at this
      have low : (m - ε) * (|θ - s₀| + |φ - t₀|) ≤ ‖polygonShadows v i θ - polygonShadows v j φ‖
          := by
        have hd : ‖(A - B) - (polygonShadows v i θ - polygonShadows v j φ)‖ ≤ ε * |θ - s₀| + ε *
            |φ - t₀| := by
          rw [show (A - B) - (polygonShadows v i θ - polygonShadows v j φ) =
              (polygonShadows v j φ - X - B) - (polygonShadows v i θ - X - A) by abel]
          exact (norm_sub_le _ _).trans (by linarith)
        linarith [norm_le_insert' (A - B) (polygonShadows v i θ - polygonShadows v j φ)]
      calc ‖shadowCurves γ i θ - polygonShadows v i θ - (shadowCurves γ j φ - polygonShadows v j φ)‖
          = ‖((shadowCurves γ i θ - X - A) - (polygonShadows v i θ - X - A)) -
              ((shadowCurves γ j φ - X - B) - (polygonShadows v j φ - X - B))‖ := by
            congr 1
            abel
        _ ≤ 2 * ε * (|θ - s₀| + |φ - t₀|) := (norm_sub_le _ _).trans (by
            linarith [norm_sub_le (shadowCurves γ i θ - X - A) (polygonShadows v i θ - X - A),
              norm_sub_le (shadowCurves γ j φ - X - B) (polygonShadows v j φ - X - B)])
        _ ≤ 1 / 4 * ((m - ε) * (|θ - s₀| + |φ - t₀|)) := by
            nlinarith [abs_nonneg (θ - s₀), abs_nonneg (φ - t₀)]
        _ ≤ _ := by linarith
  · have a1 := (T.fine i).close θ
    have a2 := (T.fine j).close φ
    have hg := T.gap_small
    have hd : ‖shadowCurves γ i θ - polygonShadows v i θ -
        (shadowCurves γ j φ - polygonShadows v j φ)‖ ≤ 2 * (ε * step N) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_sub_rev (shadowCurves γ i θ), norm_sub_rev (shadowCurves γ j φ)]
      linarith
    have hlow : c ≤ ‖polygonShadows v i θ - polygonShadows v j φ‖ +
        ‖shadowCurves γ i θ - polygonShadows v i θ - (shadowCurves γ j φ - polygonShadows v j φ)‖
            := by
      refine (not_lt.1 hlt).trans (le_of_eq_of_le ?_ (norm_add_le _ _))
      congr 1
      abel
    nlinarith [step_pos N, mul_nonneg T.speed_nonneg (step_pos N).le,
      mul_pos T.eps_pos (step_pos N)]

/-- Two points of the shadows of the curves are at most twice as far apart as the corresponding
points of the shadows of the polygons. -/
theorem norm_sub_le_two_mul (i j : Fin k) (θ φ : ℝ) :
    ‖shadowCurves γ i θ - shadowCurves γ j φ‖ ≤ 2 * ‖polygonShadows v i θ - polygonShadows v j φ‖
        := by
  have h1 := T.displacement_le i j θ φ
  have h2 := norm_le_insert' (shadowCurves γ i θ - shadowCurves γ j φ)
      (polygonShadows v i θ - polygonShadows v j φ)
  rw [sub_sub_sub_comm] at h2
  linarith [norm_nonneg (polygonShadows v i θ - polygonShadows v j φ)]

/-- The shadows of the polygons have no other double points than those of the curves. -/
theorem isDoublePair_of_eq {i j : Fin k} {θ φ : ℝ} (h : polygonShadows v i θ = polygonShadows v j φ)
    (hne : ¬ SameParam i j θ φ) : IsDoublePair (shadowCurves γ) i j θ φ := by
  have h1 := T.norm_sub_le_two_mul i j θ φ
  rw [h, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h1
  exact ⟨h1, hne⟩

end IsTight

end FloerLinks.Picture
