/-
Rings round the axis of a slab.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Moves
import Canon.Lemmas.LatticeConjectures.Skein.Realisation.RadialPush
import Canon.Lemmas.RibbonGraph.RoundAnnulus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Rings round the axis of a slab

In the coordinates `(x, y, w)` of a slab the ring of radius `r` at the height `w` is the circle
`planarNorm = r` in the plane of that height, directed as its angle or against it, and framed by
the axis direction. With the framing turned by an angle towards the radius it is still a closed
ribbon, and rings with positive radii move into one another radially, vertically and by turning
the framing.

## Main definitions

* `LatticeConjectures.Skein.framedRing`, `LatticeConjectures.Skein.slabRing`: the rings.
* `LatticeConjectures.Skein.ringFamily`: the moves between them.

## Main results

* `LatticeConjectures.Skein.shapePoints_framedRing`: their points.
* `LatticeConjectures.Skein.isLooseMove_framedRing`: two rings of a shell are joined by a loose
  move in it.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Exists
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace LatticeConjectures.Skein

/-- The circle of radius `r` round the axis at the height `w`. -/
def ringStrand (r w s : ℝ) : ℝ × ℝ × ℝ :=
  (r * Real.cos (2 * Real.pi * s), r * Real.sin (2 * Real.pi * s), w)

/-- The direction at the angle `a` to the axis, towards the radius at the parameter `s`. -/
def ringFraming (a s : ℝ) : ℝ × ℝ × ℝ :=
  (Real.sin a * Real.cos (2 * Real.pi * s), Real.sin a * Real.sin (2 * Real.pi * s), Real.cos a)

/-- The circle is smooth in radius, height and parameter. -/
theorem contDiff_ringStrand :
    ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => ringStrand z.1 z.2.1 z.2.2 := by
  simp only [ringStrand]
  fun_prop

/-- The framing is smooth in the angle and the parameter. -/
theorem contDiff_ringFraming : ContDiff ℝ ∞ fun z : ℝ × ℝ => ringFraming z.1 z.2 := by
  simp only [ringFraming]
  fun_prop

/-- The circle keeps its radius from the axis. -/
theorem planarNorm_ringStrand {r : ℝ} (hr : 0 ≤ r) (w s : ℝ) :
    planarNorm (ringStrand r w s) = r :=
  planarNorm_polar hr _ _

/-- The velocity of the circle. -/
theorem deriv_ringStrand (r w s : ℝ) :
    deriv (ringStrand r w) s = (-(2 * Real.pi * r) * Real.sin (2 * Real.pi * s),
      2 * Real.pi * r * Real.cos (2 * Real.pi * s), 0) := by
  have hx : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  have h : HasDerivAt (ringStrand r w) (r * (-Real.sin (2 * Real.pi * s) * (2 * Real.pi)),
      r * (Real.cos (2 * Real.pi * s) * (2 * Real.pi)), 0) s :=
    (hx.cos.const_mul r).prodMk ((hx.sin.const_mul r).prodMk (hasDerivAt_const s w))
  rw [h.deriv]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> ring

/-- The framing is nowhere tangent to a circle of nonzero radius. -/
theorem linearIndependent_ringFraming {r : ℝ} (hr : r ≠ 0) (w a s : ℝ) :
    LinearIndependent ℝ ![deriv (ringStrand r w) s, ringFraming a s] := by
  rw [deriv_ringStrand, LinearIndependent.pair_iff]
  intro x y h
  simp only [ringFraming, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk_eq_zero] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e₁ := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
  have e₃ := Real.sin_sq_add_cos_sq a
  set c := Real.cos (2 * Real.pi * s)
  set d := Real.sin (2 * Real.pi * s)
  have hx : x * (2 * Real.pi * r) = 0 := by
    linear_combination (-d) * h1 + c * h2 - x * (2 * Real.pi * r) * e₁
  have hx0 : x = 0 := by simpa [Real.pi_ne_zero, hr] using hx
  subst hx0
  have hn : y * Real.cos a = 0 := by linear_combination h3
  have hr' : y * Real.sin a = 0 := by
    linear_combination c * h1 + d * h2 - y * Real.sin a * e₁
  exact ⟨rfl, by linear_combination Real.cos a * hn + Real.sin a * hr' - y * e₃⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The ring** coloured `X` of radius `r` at the height `w`, framed at the angle `a` to the
axis, directed as its angle when `d = true`. -/
abbrev framedRing (X : C) (d : Bool) (r w a : ℝ) : Shape C :=
  Shape.mk (annulusGraph d) ⟨fun _ => X, fun c => Fin.elim0 c⟩ (fun _ => ringStrand r w)
    (fun _ => ringFraming a) (fun c => Fin.elim0 c)

/-- **The ring framed by the axis.** -/
abbrev slabRing (X : C) (d : Bool) (r w : ℝ) : Shape C :=
  framedRing X d r w 0

/-- A ring of positive radius is loose. -/
theorem isLoose_framedRing (X : C) (d : Bool) {r : ℝ} (hr : 0 < r) (w a : ℝ) :
    (framedRing X d r w a).IsLoose where
  closed := fun b hb => Bool.noConfusion (hb.1 : true = false)
  strand_contDiff _ := contDiff_ringStrand.comp (f := fun s : ℝ => (r, w, s))
    ((contDiff_const (c := r)).prodMk ((contDiff_const (c := w)).prodMk contDiff_id))
  framing_contDiff _ := contDiff_ringFraming.comp (f := fun s : ℝ => (a, s))
    ((contDiff_const (c := a)).prodMk contDiff_id)
  plaque_contDiff c := Fin.elim0 c
  framing_independent _ s _ := linearIndependent_ringFraming hr.ne' w a s
  plaque_immersion c := Fin.elim0 c
  annular_periodic _ _ := ⟨fun s => by
      change ringStrand r w (s + 1) = ringStrand r w s
      simp only [ringStrand, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi],
    fun s => by
      change ringFraming a (s + 1) = ringFraming a s
      simp only [ringFraming, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]⟩
  strand_injective r₁ r₂ s hs s' hs' h := by
    refine (Diagram.roundAnnulus X d).strand_injective r₁ r₂ s s' hs hs' ?_
    change ringStrand r w s = ringStrand r w s' at h
    simp only [ringStrand, Prod.mk.injEq] at h
    have h1 := mul_left_cancel₀ hr.ne' h.1
    have h2 := mul_left_cancel₀ hr.ne' h.2.1
    change roundStrand s = roundStrand s'
    simp only [roundStrand, h1, h2]
  plaque_injective c := Fin.elim0 c
  strand_plaque _ c := Fin.elim0 c
  legs_attached c := Fin.elim0 c

/-- The points of a ring are the circle. -/
theorem shapePoints_framedRing (X : C) (d : Bool) {r : ℝ} (hr : 0 < r) (w a : ℝ) :
    shapePoints (framedRing X d r w a) = {q | planarNorm q = r ∧ q.2.2 = w} := by
  ext q
  simp only [shapePoints, mem_union, mem_iUnion, mem_image, mem_ofPred_eq]
  constructor
  · rintro (⟨-, s, -, rfl⟩ | ⟨c, -⟩)
    · exact ⟨planarNorm_ringStrand hr.le w s, rfl⟩
    · exact Fin.elim0 c
  · rintro ⟨hn, hw⟩
    set z : ℂ := ⟨q.1, q.2.1⟩ with hz
    have hnorm : ‖z‖ = r := by
      rw [Complex.norm_def, Complex.normSq_mk, ← hn, planarNorm, sq, sq]
    refine Or.inl ⟨(0 : Fin 1), Int.fract (z.arg / (2 * Real.pi)),
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    have e : 2 * Real.pi * Int.fract (z.arg / (2 * Real.pi)) =
        z.arg - ⌊z.arg / (2 * Real.pi)⌋ * (2 * Real.pi) := by
      rw [Int.fract]
      field_simp
    refine Prod.ext ?_ (Prod.ext ?_ hw.symm)
    · change r * Real.cos _ = q.1
      rw [e, Real.cos_sub_int_mul_two_pi, ← hnorm, Complex.norm_mul_cos_arg]
    · change r * Real.sin _ = q.2.1
      rw [e, Real.sin_sub_int_mul_two_pi, ← hnorm, Complex.norm_mul_sin_arg]

/-- The move of rings that changes radius, height and angle linearly. -/
def ringFamily (X : C) (d : Bool) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (w w' a a' : ℝ) :
    LooseFamily C where
  graph := annulusGraph d
  colouring := ⟨fun _ => X, fun c => Fin.elim0 c⟩
  strand _ z := ringStrand (r + z.1 * (r' - r)) (w + z.1 * (w' - w)) z.2
  framing _ z := ringFraming (a + z.1 * (a' - a)) z.2
  plaque c := Fin.elim0 c
  strand_contDiff _ :=
    contDiff_ringStrand.comp
      (f := fun z : ℝ × ℝ => (r + z.1 * (r' - r), w + z.1 * (w' - w), z.2))
      ((contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk
        ((contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd))
  framing_contDiff _ :=
    contDiff_ringFraming.comp (f := fun z : ℝ × ℝ => (a + z.1 * (a' - a), z.2))
      ((contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd)
  plaque_contDiff c := Fin.elim0 c
  isLoose t ht := by
    have hpos : 0 < r + t * (r' - r) :=
      (convex_Ioi (0 : ℝ)).add_smul_sub_mem hr hr' ht
    refine cast (congrArg Shape.IsLoose ?_)
      (isLoose_framedRing X d hpos (w + t * (w' - w)) (a + t * (a' - a)))
    exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
      (funext fun c => Fin.elim0 c)))))

/-- A stage of the move is a ring. -/
theorem shapeAt_ringFamily (X : C) (d : Bool) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (w w' a a' t : ℝ) : (ringFamily X d hr hr' w w' a a').shapeAt t =
      framedRing X d (r + t * (r' - r)) (w + t * (w' - w)) (a + t * (a' - a)) := by
  exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
    (funext fun c => Fin.elim0 c)))))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- **Two rings of one shell are joined by a loose move in it**, whatever their radii, heights
and framing angles. -/
theorem isLooseMove_framedRing {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)}
    (hψ : IsSpaceChart o ψ N) {U : Set M} (X : C) (d : Bool) {r r' : ℝ} (hr : 0 < r)
    (hr' : 0 < r') {w w' : ℝ}
    (hshell : ∀ q, planarNorm q ∈ uIcc r r' → q.2.2 ∈ uIcc w w' → q ∈ N ∧ ψ q ∈ U) (a a' : ℝ)
    {T T' : InManifold C o} (hT : T.figure = Figure.image I ψ (shapeFigure (framedRing X d r w a)))
    (hT' : T'.figure = Figure.image I ψ (shapeFigure (framedRing X d r' w' a'))) :
    IsLooseMove U T T' := by
  refine ⟨ψ, N, ringFamily X d hr hr' w w' a a', hψ, fun t ht => ?_, ?_, ?_⟩
  · have hmem : ∀ x y : ℝ, x + t * (y - x) ∈ uIcc x y := fun x y => by
      rw [mem_uIcc]
      rcases le_total x y with h | h
      · exact Or.inl ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
      · exact Or.inr ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩
    have hpos : 0 < r + t * (r' - r) :=
      (convex_Ioi (0 : ℝ)).add_smul_sub_mem hr hr' ht
    rw [shapeAt_ringFamily, shapePoints_framedRing X d hpos]
    exact ⟨fun q hq => (hshell q (hq.1 ▸ hmem r r') (hq.2 ▸ hmem w w')).1,
      image_subset_iff.2 fun q hq => (hshell q (hq.1 ▸ hmem r r') (hq.2 ▸ hmem w w')).2⟩
  · rw [hT, shapeAt_ringFamily]
    simp
  · rw [hT', shapeAt_ringFamily]
    simp

end LatticeConjectures.Skein
