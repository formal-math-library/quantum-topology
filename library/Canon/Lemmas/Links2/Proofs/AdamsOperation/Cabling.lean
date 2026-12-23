/-
The Adams operations on framed knots as connected cablings.
-/
import Canon.Topology.Knot.FiniteType.ChordDiagram.Adams

/-!
# The connected cablings of a framed knot

The proofs have the `q`-th connected cabling `ψ^q(K)` of a framed knot `K` for all integers `q ≠ 0`.
The official notion is the `n`-fold connected cabling of one circle of a framed tangle, for `n > 0`.
For a knot the two agree when `q` is positive. For negative `q` the curve runs along the reversed
knot and turns the other way around it, so its mirror image is an official cabling.

## Main results

* `Published2.Links.AdamsOperation.isAdamsCabling_natCast_iff`: the two notions for `q = n`.
* `Published2.Links.AdamsOperation.isAdamsCabling_neg_iff`: `q` and `-q`.
* `Published2.Links.AdamsOperation.isAdamsCabling_iff`: the cablings of the proofs in terms of the
  official ones, for all `q`.
-/

noncomputable section

open Set Real

open scoped ContDiff

namespace Published2.Links.AdamsOperation

/-- The space that contains the knots. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The skeleton of a knot, one circle. -/
abbrev circle : TangleSkeleton := TangleSkeleton.linesCircles 0 1

/-- The one component of a knot. -/
abbrev comp : Fin circle.circles := ⟨0, Nat.one_pos⟩

/-- **Positive connected cablings**: the `n`-th connected cabling of a framed knot in the sense of
the proofs (`FramedTangle.IsAdamsCabling`) is the official `n`-fold connected cabling of its circle
(`FramedTangle.IsConnectedCabling`), for every natural number `n`. -/
theorem isAdamsCabling_natCast_iff (K K' : FramedTangle circle) (n : ℕ) :
    K.IsAdamsCabling n K' ↔ K.IsConnectedCabling (m := 1) comp n K' := by
  have h0 (i : Fin 1) : i = comp := Subsingleton.elim _ _
  have hd (s : Set Space) : Disjoint s ((⋃ (j : Fin 1) (_ : j ≠ comp), range (K.circ j)) ∪
      ⋃ j : Fin 0, K.arc j '' Icc 0 1) := by
    refine Set.disjoint_left.2 fun x _ hx => ?_
    obtain hx | hx := hx
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      obtain ⟨hj, -⟩ := mem_iUnion.1 hj
      exact hj (h0 j)
    · obtain ⟨j, -⟩ := mem_iUnion.1 hx
      exact j.elim0
  unfold FramedTangle.IsAdamsCabling
  rw [Int.cast_natCast]
  constructor
  · rintro ⟨hn, hw, hh, ε, hε, w, h1, h2, h3, h4⟩
    refine ⟨by omega, hw, hh, funext fun i => i.elim0, funext fun i => i.elim0,
      funext fun i => i.elim0, funext fun i => i.elim0, ε, hε, w, h1, h2, h3, hd _,
      ⟨fun _ => .inr (), fun _ => comp, fun i => (h0 i).symm, ?_⟩, fun i => ⟨?_, ?_⟩⟩
    · rintro (⟨i, hi⟩ | _)
      exacts [(hi (h0 i)).elim, rfl]
    · rintro ⟨j, hj⟩
      exact (hj (h0 j)).elim
    · obtain rfl := h0 i
      exact fun _ => h4
  · rintro ⟨hn, hw, hh, -, -, -, -, ε, hε, w, h1, h2, h3, -, e, he⟩
    refine ⟨by omega, hw, hh, ε, hε, w, h1, h2, h3, fun s => ?_⟩
    have hi : e comp = .inr () := by
      rcases e comp with ⟨j, hj⟩ | _
      exacts [(hj (h0 j)).elim, rfl]
    exact (he comp).2 hi s

/-- The reflection of space in the plane `y = 0`. -/
def reflection : Space ≃ₗᵢ[ℝ] Space :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 3 =>
    if i = 1 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

theorem reflection_apply (v : Space) : reflection v = !₂[v 0, -v 1, v 2] := by
  ext i
  fin_cases i <;> rfl

theorem reflection_reflection (v : Space) : reflection (reflection v) = v := by
  ext i
  fin_cases i <;> simp [reflection_apply]

theorem deriv_reflection (f : ℝ → Space) (t : ℝ) :
    deriv (fun t => reflection (f t)) t = reflection (deriv f t) :=
  congrArg (fun L => L 1) (reflection.comp_fderiv (f := f) (x := t))

/-- The reflection changes the orientation. -/
theorem det_reflection (a b c : Space) :
    Matrix.det (Matrix.of ![WithLp.ofLp (reflection a), WithLp.ofLp (reflection b),
      WithLp.ofLp (reflection c)]) =
      -Matrix.det (Matrix.of ![WithLp.ofLp a, WithLp.ofLp b, WithLp.ofLp c]) := by
  simp only [Matrix.det_fin_three, reflection_apply]
  simp
  ring

/-- The framed knot with the opposite direction. -/
def reversed (K : FramedTangle circle) : FramedTangle circle :=
  { K with
    circ := fun i z => K.circ i z⁻¹
    circFrame := fun i z => K.circFrame i z⁻¹
    circ_contDiff := fun i => by
      simp only [← Circle.exp_neg]
      exact (K.circ_contDiff i).comp contDiff_neg
    circFrame_contDiff := fun i => by
      simp only [← Circle.exp_neg]
      exact (K.circFrame_contDiff i).comp contDiff_neg
    circ_deriv_ne_zero := fun i t => by
      simp only [← Circle.exp_neg]
      rw [deriv_comp_neg fun t => K.circ i (Circle.exp t)]
      exact neg_ne_zero.2 (K.circ_deriv_ne_zero i (-t))
    circFrame_ne := fun i t c => by
      simp only [← Circle.exp_neg]
      rw [deriv_comp_neg fun t => K.circ i (Circle.exp t), smul_neg, ← neg_smul]
      exact K.circFrame_ne i (-t) (-c)
    injective := by
      rintro (⟨i, z⟩ | ⟨j, -⟩) (⟨i', z'⟩ | ⟨j', -⟩) h
      · have e := Prod.mk.inj (Sum.inl_injective
          (K.injective (a₁ := .inl (i, z⁻¹)) (a₂ := .inl (i', z'⁻¹)) h))
        rw [e.1, inv_injective e.2]
      exacts [j'.elim0, j.elim0, j.elim0]
    circ_mem := fun i z => K.circ_mem i z⁻¹ }

/-- The mirror image of a framed knot in the plane `y = 0`. -/
def mirror (K : FramedTangle circle) : FramedTangle circle :=
  { K with
    circ := fun i z => reflection (K.circ i z)
    circFrame := fun i z => reflection (K.circFrame i z)
    circ_contDiff := fun i => reflection.contDiff.comp (K.circ_contDiff i)
    circFrame_contDiff := fun i => reflection.contDiff.comp (K.circFrame_contDiff i)
    circ_deriv_ne_zero := fun i t => by
      rw [deriv_reflection]
      exact (map_ne_zero_iff _ reflection.injective).2 (K.circ_deriv_ne_zero i t)
    circFrame_ne := fun i t c => by
      rw [deriv_reflection, ← map_smul]
      exact fun h => K.circFrame_ne i t c (reflection.injective h)
    injective := by
      rintro (⟨i, z⟩ | ⟨j, -⟩) (⟨i', z'⟩ | ⟨j', -⟩) h
      · exact congrArg _ (Sum.inl_injective (K.injective (a₁ := .inl (i, z)) (a₂ := .inl (i', z'))
          (reflection.injective h)))
      exacts [j'.elim0, j.elim0, j.elim0]
    circ_mem := fun i z => by
      obtain ⟨h0, h1, h2⟩ := K.circ_mem i z
      rw [reflection_apply]
      exact ⟨h0, ⟨neg_lt_neg h1.2, by simpa using neg_lt_neg h1.1⟩, h2⟩ }

/-- The condition of the proofs on the curve and the field of a connected cabling. -/
def IsCabling (c ν : Circle → Space) (q : ℤ) (c' ν' : Circle → Space) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ w : Circle → Space,
    ContDiff ℝ ∞ (fun t => w (Circle.exp t)) ∧ (∀ t, 0 < Matrix.det (Matrix.of
      ![WithLp.ofLp (deriv (fun t => c (Circle.exp t)) t),
        WithLp.ofLp (ν (Circle.exp t)), WithLp.ofLp (w (Circle.exp t))])) ∧
    InjOn (fun p : Circle × ℂ => c p.1 + p.2.re • ν p.1 + p.2.im • w p.1) {p | ‖p.2‖ ≤ ε} ∧
    ∀ s : ℝ, ν' (Circle.exp s) = ν (Circle.exp (q * s)) ∧
      c' (Circle.exp s) = c (Circle.exp (q * s)) +
        ε • (cos s • ν (Circle.exp (q * s)) + sin s • w (Circle.exp (q * s)))

/-- The mirror image of a cabling is one of the mirror image with the opposite direction. -/
theorem IsCabling.mirror {c ν c' ν' : Circle → Space} {q : ℤ} (h : IsCabling c ν q c' ν') :
    IsCabling (fun z => reflection (c z⁻¹)) (fun z => reflection (ν z⁻¹)) (-q)
      (fun z => reflection (c' z)) (fun z => reflection (ν' z)) := by
  obtain ⟨ε, hε, w, h1, h2, h3, h4⟩ := h
  refine ⟨ε, hε, fun z => reflection (w z⁻¹), ?_, fun t => ?_, ?_, fun s => ?_⟩
  · simp only [← Circle.exp_neg]
    exact reflection.contDiff.comp (h1.comp contDiff_neg)
  · simp only [← Circle.exp_neg]
    rw [deriv_reflection fun t => c (Circle.exp (-t)), det_reflection,
      deriv_comp_neg fun t => c (Circle.exp t)]
    have := h2 (-t)
    simp only [Matrix.det_fin_three] at this ⊢
    simp at this ⊢
    linarith
  · rintro ⟨z, a⟩ ha ⟨z', a'⟩ ha' h
    simp only [← map_smul, ← map_add] at h
    have e := Prod.mk.inj (h3 (x₁ := (z⁻¹, a)) ha (x₂ := (z'⁻¹, a')) ha' (reflection.injective h))
    rw [inv_injective e.1, e.2]
  · have e : (Circle.exp ((-q : ℤ) * s))⁻¹ = Circle.exp (q * s) := by
      rw [← Circle.exp_neg, Int.cast_neg, neg_mul, neg_neg]
    simp only [e, ← map_smul, ← map_add, (h4 s).1, (h4 s).2, and_self]

/-- A knot is the connected cabling of `K` for `-q` if and only if its mirror image is the connected
cabling for `q` of the mirror image of `K` with the opposite direction. -/
theorem isAdamsCabling_neg_iff (K K' : FramedTangle circle) (q : ℤ) :
    K.IsAdamsCabling (-q) K' ↔ (mirror (reversed K)).IsAdamsCabling q (mirror K') := by
  have h : IsCabling (K.circ comp) (K.circFrame comp) (-q) (K'.circ comp) (K'.circFrame comp) ↔
      IsCabling ((mirror (reversed K)).circ comp) ((mirror (reversed K)).circFrame comp) q
        ((mirror K').circ comp) ((mirror K').circFrame comp) := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := h.mirror
      rwa [neg_neg] at this
    · have := h.mirror
      simpa [mirror, reversed, reflection_reflection] using this
  exact and_congr neg_ne_zero (and_congr Iff.rfl (and_congr Iff.rfl h))

/-- **The Adams operations on framed knots are connected cablings**: for `q > 0` the `q`-th
connected cabling of the proofs (`FramedTangle.IsAdamsCabling`) is the official one
(`FramedTangle.IsConnectedCabling`); for `q < 0` its mirror image is the official `|q|`-fold
connected cabling of the mirror image of the knot with the opposite direction. -/
theorem isAdamsCabling_iff (K K' : FramedTangle circle) (q : ℤ) :
    K.IsAdamsCabling q K' ↔
      if 0 ≤ q then K.IsConnectedCabling (m := 1) comp q.natAbs K'
      else (mirror (reversed K)).IsConnectedCabling (m := 1) comp q.natAbs (mirror K') := by
  split_ifs with h
  · rw [← isAdamsCabling_natCast_iff, Int.natAbs_of_nonneg h]
  · rw [← isAdamsCabling_natCast_iff, ← isAdamsCabling_neg_iff,
      Int.ofNat_natAbs_of_nonpos (by omega), neg_neg]

end Published2.Links.AdamsOperation

end
