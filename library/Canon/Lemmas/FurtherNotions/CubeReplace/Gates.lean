/-
The places where a ribbon diagram enters a cube whose contents are replaced.
-/
import Canon.Lemmas.FurtherNotions.CubeReplace.Graft
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.Stacks
import Canon.Lemmas.RibbonGraph.Surface.CubeBoundary
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# The gates of a cube

A diagram `F` between two boundaries is to take the place of the contents of an embedded cube of a
diagram `T`.  The cube is given with a smooth left inverse, and `T` meets it near the points of the
two boundaries as `F` does.  At such a point, a gate, one ribbon of `T` runs from outside into the
cube; inside, near the gate, it runs through the band of the ribbon of `F` that ends there.

## Main definitions

* `FurtherNotions.CubeReplace.Data`: the data of the replacement.
* `FurtherNotions.CubeReplace.Data.IsGate`: a gate, seen by a ribbon of `T` and a ribbon of `F`.

## Main results

* `FurtherNotions.CubeReplace.Data.exists_isGate`: every free base of `F` lies at a gate.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped Topology ContDiff

universe v u

noncomputable section

namespace FurtherNotions.CubeReplace

/-- If a point of a finite family of curves is passed only once, the curves come near it only near
this parameter. -/
theorem eventually_near {n : ℕ} {E : Type*} [TopologicalSpace E] [T2Space E] {γ : Fin n → ℝ → E}
    (hγ : ∀ r, Continuous (γ r)) {r₀ : Fin n} {s₀ : ℝ}
    (huniq : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, γ r s = γ r₀ s₀ → r = r₀ ∧ s = s₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 (γ r₀ s₀), ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, γ r s = p → r = r₀ ∧ |s - s₀| < ε := by
  refine eventually_all.2 fun r => ?_
  have hcl : IsClosed {s : ℝ | r = r₀ → ε ≤ |s - s₀|} := by
    by_cases h : r = r₀
    · simpa [h] using isClosed_le continuous_const (continuous_id.sub continuous_const).abs
    · simp [h]
  have hK := (isCompact_Icc.inter_right hcl : IsCompact (Icc (0 : ℝ) 1 ∩ _)).image (hγ r)
  have hp : γ r₀ s₀ ∉ γ r '' (Icc (0 : ℝ) 1 ∩ {s : ℝ | r = r₀ → ε ≤ |s - s₀|}) := by
    rintro ⟨s, ⟨hs, hs'⟩, e⟩
    obtain ⟨h1, rfl⟩ := huniq r s hs e
    have := hs' h1
    rw [sub_self, abs_zero] at this
    exact absurd this (not_le.2 hε)
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hp] with p hp' s hs e
  by_contra h
  exact hp' ⟨s, ⟨hs, fun h1 => not_lt.1 fun h2 => h ⟨h1, h2⟩⟩, e⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B X Y : Boundary C}

/-- The data for putting the diagram `F` into an embedded cube in the place of the contents of the
diagram `T`. -/
structure Data (T : Diagram A B) (F : Diagram X Y) where
  /-- The embedding of the cube. -/
  Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  /-- Its inverse. -/
  Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  contDiff : ContDiff ℝ ∞ Φ
  contDiff_inverse : ContDiff ℝ ∞ Ψ
  left : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ᶠ z in 𝓝 x, Ψ (Φ z) = z
  right : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ᶠ q in 𝓝 (Φ x), Φ (Ψ q) = q
  det_pos : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
    0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0)) (fderiv ℝ Φ x (0, 0, 1))
  mem_openCube : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Φ x ∈ openCube
  straight : F.IsStraight
  upward : ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (fun q => Φ (F.plaque c q)) q (0, 1)).2.2
  germ : ∀ top, ∀ a ∈ (if top then Y else X).pts, ∀ᶠ q in 𝓝 (Φ (a.1.1, a.1.2, level top)),
    ∀ z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C, z.1 = q →
      (z ∈ T.figure.1 ∧ q ∈ Φ '' Icc 0 1 ↔ z ∈ (F.figure.map Φ).1)
  strand_cases : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, T.strand r s ∈ Φ '' Icc 0 1 →
    T.strand r s ∈ Φ '' openCube ∨
      ∃ top, ∃ a ∈ (if top then Y else X).pts, T.strand r s = Φ (a.1.1, a.1.2, level top)
  plaque_cases : ∀ c, (∀ q ∈ unitSquare, T.plaque c q ∉ Φ '' Icc 0 1) ∨
    ∀ q ∈ unitSquare, T.plaque c q ∈ Φ '' openCube
  base : ∀ r, T.graph.annular r = true → ∀ top, ∀ a ∈ (if top then Y else X).pts,
    T.strand r 0 ≠ Φ (a.1.1, a.1.2, level top)

namespace Data

variable {T : Diagram A B} {F : Diagram X Y} (D : Data T F)

/-- The image of the closed cube. -/
def cube : Set (ℝ × ℝ × ℝ) :=
  D.Φ '' Icc 0 1

/-- The core curve of a ribbon of `F` in the cube. -/
def curve (r : Fin F.graph.ribbons) (s : ℝ) : ℝ × ℝ × ℝ :=
  D.Φ (F.strand r s)

/-- The framing of a ribbon of `F` in the cube. -/
def frame (r : Fin F.graph.ribbons) (s : ℝ) : ℝ × ℝ × ℝ :=
  fderiv ℝ D.Φ (F.strand r s) (F.framing r s)

/-- The image of the closed cube is closed. -/
theorem isClosed_cube : IsClosed D.cube :=
  (isCompact_Icc.image D.contDiff.continuous).isClosed

/-- The embedding is injective on the closed cube. -/
theorem injOn : InjOn D.Φ (Icc 0 1) := fun x hx y hy h => by
  rw [← (D.left x hx).self_of_nhds, h, (D.left y hy).self_of_nhds]

/-- The embedding is differentiable. -/
theorem differentiable : Differentiable ℝ D.Φ :=
  D.contDiff.differentiable (by simp)

/-- The core curve of a ribbon of `F` in the cube is smooth. -/
theorem contDiff_curve (r : Fin F.graph.ribbons) : ContDiff ℝ ∞ (D.curve r) :=
  D.contDiff.comp (F.strand_contDiff r)

/-- The framing of a ribbon of `F` in the cube is smooth. -/
theorem contDiff_frame (r : Fin F.graph.ribbons) : ContDiff ℝ ∞ (D.frame r) :=
  contDiff_fderiv_comp_apply D.contDiff (F.strand_contDiff r) (F.framing_contDiff r)

/-- The tangent of a ribbon of `F` in the cube is the image of its tangent in `F`. -/
theorem deriv_curve (r : Fin F.graph.ribbons) (s : ℝ) :
    deriv (D.curve r) s = fderiv ℝ D.Φ (F.strand r s) (deriv (F.strand r) s) :=
  deriv_comp_space (D.differentiable _) ((F.strand_contDiff r).differentiable (by simp) s)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of the boundaries lie in the closed cube. -/
theorem mem_Icc_of_mem_pts {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (ha : a ∈ (if top then Y else X).pts) :
    ((a.1.1, a.1.2, level top) : ℝ × ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  have h := (if top then Y else X).mem_openSquare a ha
  have h' := level_mem_Icc top
  exact ⟨⟨h.1.1.le, h.2.1.le, h'.1⟩, ⟨h.1.2.le, h.2.2.le, h'.2⟩⟩

/-- The points of a diagram lie in the closed cube. -/
theorem strand_mem_Icc (F : Diagram X Y) (r : Fin F.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : F.strand r s ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  by_cases h : ∀ e, F.graph.IsFree (r, e) → s ≠ level e
  · exact openCube_subset_Icc (F.strand_mem_openCube r s hs h)
  · push Not at h
    obtain ⟨e, he, rfl⟩ := h
    obtain ⟨top, a, ha, -, -, hv⟩ := F.free_end (r, e) he
    rw [show F.strand r (level e) = (a.1.1, a.1.2, level top) from hv.1]
    exact mem_Icc_of_mem_pts ha

/-- The ribbons of `F` in the cube lie in the image of the closed cube. -/
theorem curve_mem_cube (r : Fin F.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    D.curve r s ∈ D.cube :=
  ⟨_, strand_mem_Icc F r hs, rfl⟩

/-- A free end of a ribbon of `F` in the cube is the image of its point of the boundary. -/
theorem curve_level {r : Fin F.graph.ribbons} {e top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (h : F.EndsAt r e top a) :
    D.curve r (level e) = D.Φ (a.1.1, a.1.2, level top) := by
  rw [curve, h.strand_level]

/-- The coloured points of `F` in the cube. -/
theorem mem_figure_map_iff {w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    w ∈ (F.figure.map D.Φ).1 ↔ ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      w = (D.curve r s, (a * outward (F.graph.dir r)) • deriv (D.curve r) s,
        b • D.frame r s + c • deriv (D.curve r) s, F.colouring.ribbon r) := by
  constructor
  · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨r, s, hs, a, ha, b, hb, c, by simp only [deriv_curve, map_add, map_smul]; rfl⟩
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, by
      simp only [deriv_curve, map_add, map_smul]; rfl⟩

/-- The ribbon `r` of `T` passes at the parameter `s` a gate at which the ribbon `r'` of `F` ends
with its base `e'`.  The part of `r` outside the cube near the gate ends there with the base `e`.
Inside the cube `r` runs near the gate through the band of `r'`. -/
structure IsGate (r' : Fin F.graph.ribbons) (e' : Bool) (r : Fin T.graph.ribbons) (s : ℝ)
    (e : Bool) : Prop where
  mem : s ∈ Ioo (0 : ℝ) 1
  strand_eq : T.strand r s = D.curve r' (level e')
  outside : ∀ᶠ u in 𝓝[>] (0 : ℝ), T.strand r (s - outward e * u) ∉ D.cube
  inside : ∀ᶠ u in 𝓝[≤] (0 : ℝ), T.strand r (s - outward e * u) ∈ D.cube
  colour : T.colouring.ribbon r = F.colouring.ribbon r'
  dir : (F.graph.dir r' == !e') = (T.graph.dir r == e)
  fits : ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ h 0 = 0 ∧ 0 < deriv h 0 ∧ ∀ᶠ u in 𝓝[≤] (0 : ℝ),
    T.strand r (s - outward e * u) = D.curve r' (fromEnd e' (h u)) ∧ ∃ b > (0 : ℝ), ∃ c : ℝ,
      T.framing r (s - outward e * u) = b • D.frame r' (fromEnd e' (h u)) +
        c • deriv (D.curve r') (fromEnd e' (h u))

/-- A point of a boundary is no end of a ribbon of `T`. -/
theorem mem_Ioo_of_strand_eq {r : Fin T.graph.ribbons} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ (if top then Y else X).pts)
    (h : T.strand r s = D.Φ (a.1.1, a.1.2, level top)) : s ∈ Ioo (0 : ℝ) 1 := by
  have hx := mem_Icc_of_mem_pts ha
  have key : ∀ e : Bool, s ≠ level e := by
    rintro e rfl
    cases hann : T.graph.annular r
    · by_cases hfree : T.graph.IsFree (r, e)
      · obtain ⟨top', a', -, -, -, hv⟩ := T.free_end (r, e) hfree
        have h1 := D.mem_openCube _ hx
        rw [← h, show T.strand r (level e) = (a'.1.1, a'.1.2, level top') from hv.1] at h1
        have h2 := h1.2
        cases top' <;> simp [level] at h2
      · obtain ⟨c, side, hc⟩ : ∃ c side, (r, e) ∈ T.graph.legs c side := by
          by_contra hc
          push Not at hc
          exact hfree ⟨hann, hc⟩
        obtain ⟨xs, -, hxs, hall⟩ := T.legs_attached c side
        obtain ⟨hlen, hzip⟩ := List.forall₂_iff_zip.1 hall
        obtain ⟨i, hi, hie⟩ := List.mem_iff_getElem.1 hc
        have hmem : ((r, e), xs[i]'(hlen ▸ hi)) ∈ (T.graph.legs c side).zip xs :=
          List.mem_iff_getElem.2 ⟨i, by simp [← hlen, hi], by simp [hie]⟩
        have h1 : T.strand r (level e) = T.plaque c (xs[i]'(hlen ▸ hi), level side) :=
          (hzip hmem).1
        have hq : ((xs[i]'(hlen ▸ hi), level side) : ℝ × ℝ) ∈ unitSquare :=
          ⟨Ioo_subset_Icc_self (hxs _ (List.getElem_mem _)), level_mem_Icc side⟩
        rcases D.plaque_cases c with h2 | h2
        · exact h2 _ hq ⟨_, hx, by rw [← h, h1]⟩
        · obtain ⟨y, hy, e'⟩ := h2 _ hq
          have h3 := D.injOn (openCube_subset_Icc hy) hx (e'.trans (h1.symm.trans h))
          rw [h3] at hy
          have h4 := hy.2
          cases top <;> simp [level] at h4
    · refine D.base r hann top a ha (Eq.trans ?_ h)
      have h1 := (T.annular_periodic r hann).1 0
      cases e
      · rfl
      · simpa [level] using h1.symm
  have h0 := key false
  have h1 := key true
  simp only [level, Bool.false_eq_true, if_false, if_true] at h0 h1
  exact ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_le_of_ne hs.2 h1⟩

/-- **The gates.**  At every free base of `F` there is a gate. -/
theorem exists_isGate {r' : Fin F.graph.ribbons} {e' top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (h : F.EndsAt r' e' top a) :
    ∃ r s e, D.IsGate r' e' r s e := by
  have ha := h.2.1
  have hx := mem_Icc_of_mem_pts ha
  set x : ℝ × ℝ × ℝ := (a.1.1, a.1.2, level top) with hxdef
  have hxF : F.strand r' (level e') = x := h.strand_level
  have hcl : D.curve r' (level e') = D.Φ x := D.curve_level h
  have hT : ∀ r, Differentiable ℝ (T.strand r) := fun r =>
    (T.strand_contDiff r).differentiable (by simp)
  have hF : Differentiable ℝ (F.strand r') := (F.strand_contDiff r').differentiable (by simp)
  have hgerm := D.germ top a ha
  -- the ribbon of `T` through the gate
  obtain ⟨r, s, hs, α, hα, β, hβ, δ, hz⟩ := ((hgerm.self_of_nhds _ rfl).2
    (D.mem_figure_map_iff.2 ⟨r', level e', level_mem_Icc e', 1, one_pos, 1, one_pos, 0, by
      rw [hcl]⟩)).1
  simp only [Prod.mk.injEq] at hz
  obtain ⟨hz1, hz2, -, hz4⟩ := hz
  have hsI := D.mem_Ioo_of_strand_eq hs ha hz1.symm
  set e : Bool := !(e' == (T.graph.dir r == F.graph.dir r')) with he
  have hout : outward e = -(outward e' * (outward (T.graph.dir r) * outward (F.graph.dir r'))) := by
    rw [he]
    cases e' <;> cases T.graph.dir r <;> cases F.graph.dir r' <;> simp [outward]
  -- the height in the cube along the ribbon
  set c : ℝ → ℝ × ℝ × ℝ := fun u => T.strand r (s - outward e * u) with hc
  have hcs : ContDiff ℝ ∞ c := (T.strand_contDiff r).comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id))
  have hc0 : c 0 = D.Φ x := by simp [hc, ← hz1]
  set k : ℝ → ℝ := fun u => outward top * ((D.Ψ (c u)).2.2 - level top) with hk
  have hks : ContDiff ℝ ∞ k :=
    contDiff_const.mul ((D.contDiff_inverse.comp hcs).snd.snd.sub contDiff_const)
  have hΨ0 : D.Ψ (c 0) = x := by rw [hc0, (D.left x hx).self_of_nhds]
  have hk0 : k 0 = 0 := by simp [hk, hΨ0, hxdef]
  have hkd : 0 < deriv k 0 := by
    have hv : deriv (T.strand r) s = (α⁻¹ * (outward (T.graph.dir r) * outward (F.graph.dir r'))) •
        fderiv ℝ D.Φ x (deriv (F.strand r') (level e')) := by
      have h1 := D.deriv_curve r' (level e')
      rw [hxF] at h1
      rw [← h1]
      have h2 := congrArg ((α⁻¹ * outward (T.graph.dir r)) • ·) hz2
      simp only [smul_smul, one_mul] at h2
      rw [show α⁻¹ * outward (T.graph.dir r) * (α * outward (T.graph.dir r)) =
        (α⁻¹ * α) * (outward (T.graph.dir r) * outward (T.graph.dir r)) by ring,
        inv_mul_cancel₀ hα.ne', outward_mul_self, one_mul, one_smul] at h2
      rw [← h2, mul_assoc]
    have hw : (deriv (F.strand r') (level e')).2.2 = outward e' * outward top := by
      have h1 : HasDerivAt (fun t => F.strand r' (fromEnd e' t))
          (outward e' • deriv (F.strand r') (level e')) 0 := by
        have h3 := (hF (fromEnd e' 0)).hasDerivAt.scomp 0 (hasDerivAt_fromEnd e' 0)
        rwa [fromEnd_zero] at h3
      have h2 : HasDerivAt (fun t : ℝ => ((a.1.1, a.1.2, level top + outward top * t) : ℝ × ℝ × ℝ))
          (0, 0, outward top * 1) 0 :=
        (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
          (((hasDerivAt_id _).const_mul _).const_add _))
      have h3 := (h1.congr_of_eventuallyEq (h.2.2.2.2.mono fun t ht => ht.1.symm)).unique h2
      have h4 := congrArg (fun z : ℝ × ℝ × ℝ => outward e' * z.2.2) h3
      simp only [Prod.smul_snd, smul_eq_mul, ← mul_assoc, outward_mul_self, one_mul, mul_one] at h4
      exact h4
    have h1 : HasDerivAt c (-outward e • deriv (T.strand r) s) 0 := by
      have h3 : HasDerivAt (fun u : ℝ => s - outward e * u) (-(outward e * 1)) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_mul (outward e)).const_sub s
      have h4 := (hT r (s - outward e * 0)).hasDerivAt.scomp (0 : ℝ) h3
      rwa [mul_zero, sub_zero, mul_one] at h4
    have h2 : HasDerivAt (fun u => D.Ψ (c u))
        (fderiv ℝ D.Ψ (D.Φ x) (-outward e • deriv (T.strand r) s)) 0 := by
      have h3 := ((D.contDiff_inverse.differentiable (by simp)) (c 0)).hasFDerivAt.comp_hasDerivAt
        0 h1
      rwa [hc0] at h3
    have h3 : ∀ v, fderiv ℝ D.Ψ (D.Φ x) (fderiv ℝ D.Φ x v) = v := by
      intro v
      have h4 : fderiv ℝ (D.Ψ ∘ D.Φ) x = ContinuousLinearMap.id ℝ _ := by
        rw [Filter.EventuallyEq.fderiv_eq (show D.Ψ ∘ D.Φ =ᶠ[𝓝 x] id from D.left x hx), fderiv_id]
      rw [fderiv_comp x ((D.contDiff_inverse.differentiable (by simp)) _)
        (D.differentiable x)] at h4
      exact congrArg (fun L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ => L v) h4
    have h5 : HasDerivAt k (outward top *
        (fderiv ℝ D.Ψ (D.Φ x) (-outward e • deriv (T.strand r) s)).2.2) 0 :=
      ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ
        (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt 0 h2).sub_const (level top)).const_mul (outward top)
    rw [h5.deriv, hv, map_smul, map_smul, h3]
    simp only [Prod.smul_snd, smul_eq_mul, hw, hout]
    have e1 := outward_mul_self e'
    have e2 := outward_mul_self top
    have e3 := outward_mul_self (T.graph.dir r)
    have e4 := outward_mul_self (F.graph.dir r')
    have e5 : outward top * (-(-(outward e' * (outward (T.graph.dir r) *
        outward (F.graph.dir r')))) * (α⁻¹ * (outward (T.graph.dir r) * outward (F.graph.dir r')) *
          (outward e' * outward top))) = α⁻¹ * ((outward top * outward top) *
            (outward e' * outward e') * (outward (T.graph.dir r) * outward (T.graph.dir r)) *
              (outward (F.graph.dir r') * outward (F.graph.dir r'))) := by ring
    rw [e5, e1, e2, e3, e4]
    simpa using hα
  -- near the gate
  have hcc : Continuous c := hcs.continuous
  have hcx : Tendsto c (𝓝 0) (𝓝 (D.Φ x)) := hc0 ▸ hcc.continuousAt
  have hΨx : Tendsto (fun u => D.Ψ (c u)) (𝓝 0) (𝓝 x) := by
    have h1 := (D.contDiff_inverse.continuous.comp hcc).continuousAt (x := 0)
    rwa [ContinuousAt, Function.comp_apply, hΨ0] at h1
  have hsign : ∀ᶠ u in 𝓝 (0 : ℝ), SignType.sign (k u) = SignType.sign u := by
    simpa using eventually_nhdsWithin_sign_eq_of_deriv_pos hkd hk0
  have hΨk : ∀ u, (D.Ψ (c u)).2.2 = level top + outward top * k u := by
    intro u
    simp only [hk, ← mul_assoc, outward_mul_self, one_mul]
    ring
  have hsu : ∀ᶠ u in 𝓝 (0 : ℝ), s - outward e * u ∈ Icc (0 : ℝ) 1 := by
    have h1 : Tendsto (fun u : ℝ => s - outward e * u) (𝓝 0) (𝓝 s) := by
      have h2 : Continuous fun u : ℝ => s - outward e * u := by fun_prop
      simpa using h2.tendsto 0
    exact h1.eventually (Icc_mem_nhds hsI.1 hsI.2)
  have hin : ∀ᶠ u in 𝓝[≤] (0 : ℝ), D.Ψ (c u) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
    have h1 : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 x, (z.1, z.2.1) ∈ openSquare := by
      have h2 : IsOpen openSquare := isOpen_Ioo.prod isOpen_Ioo
      exact (continuous_fst.prodMk continuous_snd.fst).continuousAt.eventually
        (h2.mem_nhds ((if top then Y else X).mem_openSquare a ha))
    have h3 : ∀ᶠ u in 𝓝 (0 : ℝ), -1 < k u :=
      hks.continuous.continuousAt.eventually (Ioi_mem_nhds (by rw [hk0]; norm_num))
    filter_upwards [nhdsWithin_le_nhds (hΨx.eventually h1), nhdsWithin_le_nhds h3,
      nhdsWithin_le_nhds hsign, self_mem_nhdsWithin] with u hu1 hu2 hu3 hu4
    have h5 : k u ≤ 0 := by
      rcases (mem_Iic.1 hu4).eq_or_lt with rfl | h6
      · exact hk0.le
      · rw [sign_neg h6, sign_eq_neg_one_iff] at hu3
        exact hu3.le
    have h7 : (D.Ψ (c u)).2.2 ∈ Icc (0 : ℝ) 1 := by
      rw [hΨk]
      cases top <;> simp [level, outward] <;> constructor <;> linarith
    exact ⟨⟨hu1.1.1.le, hu1.2.1.le, h7.1⟩, ⟨hu1.1.2.le, hu1.2.2.le, h7.2⟩⟩
  have hright := hcx.eventually (D.right x hx)
  have hmem : ∀ᶠ u in 𝓝[≤] (0 : ℝ), c u ∈ D.cube := by
    filter_upwards [hin, nhdsWithin_le_nhds hright] with u hu hu'
    exact ⟨_, hu, hu'⟩
  refine ⟨r, s, e, hsI, hz1.symm.trans hcl.symm, ?_, hmem, hz4.symm, ?_, k, hks, hk0, hkd, ?_⟩
  · filter_upwards [nhdsWithin_le_nhds hsign, self_mem_nhdsWithin] with u hu hu'
    rintro ⟨y, hy, e1⟩
    have h1 := hΨk u
    rw [show c u = D.Φ y from e1.symm, (D.left y hy).self_of_nhds] at h1
    rw [sign_pos (mem_Ioi.1 hu'), sign_eq_one_iff] at hu
    have h2 := hy.1.2.2
    have h3 := hy.2.2.2
    rw [h1] at h2 h3
    cases top <;> simp [level, outward] at h2 h3 <;> linarith
  · rw [he]
    cases e' <;> cases T.graph.dir r <;> cases F.graph.dir r' <;> rfl
  · obtain ⟨ε, hε, hst⟩ := Metric.eventually_nhds_iff.1 h.2.2.2.2
    have huniq : ∀ r₂, ∀ s₂ ∈ Icc (0 : ℝ) 1, F.strand r₂ s₂ = F.strand r' (level e') →
        r₂ = r' ∧ s₂ = level e' := by
      intro r₂ s₂ hs₂ h1
      obtain ⟨rfl, h2 | ⟨h2, -⟩⟩ := F.strand_injective r₂ r' s₂ _ hs₂ (level_mem_Icc e') h1
      · exact ⟨rfl, h2⟩
      · rw [h.1.1] at h2
        exact absurd h2 Bool.false_ne_true
    have hnear := eventually_near (fun r => (F.strand_contDiff r).continuous) huniq hε
    rw [hxF] at hnear
    filter_upwards [hin, hmem, nhdsWithin_le_nhds hsu, nhdsWithin_le_nhds (hΨx.eventually hnear),
      nhdsWithin_le_nhds (hcx.eventually hgerm)] with u hu1 hu2 hu3 hu4 hu5
    obtain ⟨r₂, s₂, hs₂, α₂, -, β₂, hβ₂, δ₂, e2⟩ := D.mem_figure_map_iff.1 ((hu5 (c u,
      (1 * outward (T.graph.dir r)) • deriv (T.strand r) (s - outward e * u),
      (1 : ℝ) • T.framing r (s - outward e * u) +
        (0 : ℝ) • deriv (T.strand r) (s - outward e * u), T.colouring.ribbon r) rfl).1
      ⟨⟨r, _, hu3, 1, one_pos, 1, one_pos, 0, rfl⟩, hu2⟩)
    simp only [Prod.mk.injEq] at e2
    have h1 : F.strand r₂ s₂ = D.Ψ (c u) := by
      rw [e2.1, curve, (D.left _ (strand_mem_Icc F r₂ hs₂)).self_of_nhds]
    obtain ⟨rfl, h2⟩ := hu4 r₂ s₂ hs₂ h1
    have h3 : s₂ = fromEnd e' (k u) := by
      have h4 : dist (toEnd e' s₂) 0 < ε := by
        rw [Real.dist_eq, sub_zero, toEnd, abs_mul]
        cases e' <;> simpa [outward] using h2
      have h5 := (hst h4).1
      rw [fromEnd_toEnd, h1] at h5
      have h6 := congrArg (fun z : ℝ × ℝ × ℝ => outward top * (z.2.2 - level top)) h5
      simp only [hΨk, add_sub_cancel_left, ← mul_assoc, outward_mul_self, one_mul] at h6
      rw [h6, fromEnd_toEnd]
    refine ⟨by rw [← h3]; exact e2.1, β₂, hβ₂, δ₂, ?_⟩
    rw [← h3, ← e2.2.2.1, one_smul, zero_smul, add_zero]

end Data

end FurtherNotions.CubeReplace

end
