/-
Lemmas only: the parities of the indices of discs and triangles from the signs at their vertices.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleIndex
import Canon.Lemmas.HeegaardFloer.MaslovParity

/-!
# Signs of the common points of two tori and parities of indices

Orient the curves of two families by their parameters.  A common point of the two tori has the
sign of the permutation between its two tuples times the signs of its crossings.  The index of a
disc is even exactly when its ends have equal signs; the index of a triangle is even exactly when
the product of the signs of its three vertices is one (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, Sections 5 and 8).

## Main definitions

* `HeegaardFloer.MaslovParity.torusSign`: the sign of a common point of two tori.

## Main results

* `HeegaardFloer.MaslovParity.negOnePow_eq_torusSign`: the parity of a class of discs.
* `HeegaardFloer.MaslovParity.negOnePow_eq_torusSign_triangle`: the parity of a class of
  triangles.
-/

noncomputable section

namespace HeegaardFloer.MaslovParity

open Complex hiding mk
open Metric Set ClassMaslov CurveFamily TrivializationFamily FloerAnalysis.Polygon
open SymmetricProductSpace
open FloerAnalysis (IsWhitneyTriangle TriangleClass HasTriangleIndex IsTriangleIndex)
open scoped Manifold Topology Real ContDiff

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {a b c : Fin d → Circle → S}

/-- `σ`, `τ` and `ρ` are parameters of the common point `x` of the tori of `a` and `b`: the tuple
on `a` at `σ` lies over `x` and `ρ` carries it to the tuple on `b` at `τ`. -/
def IsParameters (a b : Fin d → Circle → S) (x : SymmetricProductSpace S d)
    (σ τ : Fin d → Circle) (ρ : Equiv.Perm (Fin d)) : Prop :=
  mk (fun j => a j (σ j)) = x ∧ (fun j => b j (τ j)) = (fun j => a j (σ j)) ∘ ρ

open Classical in
/-- The sign of a common point of the tori of `a` and `b`; one at the other points. -/
def torusSign (a b : Fin d → Circle → S) (x : SymmetricProductSpace S d) : ℤˣ :=
  if h : ∃ σ τ ρ, IsParameters a b x σ τ ρ then
    cornerSign a b h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose
  else 1

omit [ChartedSpace ℂ S] in
/-- A common point has parameters. -/
theorem exists_isParameters {x : SymmetricProductSpace S d}
    (hxa : x ∈ torus fun k => range (a k)) (hxb : x ∈ torus fun k => range (b k)) :
    ∃ σ τ ρ, IsParameters a b x σ τ ρ := by
  obtain ⟨p, hp, rfl⟩ := hxa
  obtain ⟨p', hp', he⟩ := hxb
  choose σ hσ using hp
  choose τ hτ using hp'
  obtain ⟨ρ, hρ⟩ := (mk_eq_mk_iff p p').1 he.symm
  exact ⟨σ, τ, ρ, by rw [funext hσ], by rw [funext hτ, funext hσ, hρ]⟩

/-- A common point has only one choice of parameters. -/
theorem IsParameters.unique (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    {x : SymmetricProductSpace S d} {σ τ σ' τ' : Fin d → Circle} {ρ ρ' : Equiv.Perm (Fin d)}
    (h : IsParameters a b x σ τ ρ) (h' : IsParameters a b x σ' τ' ρ') :
    σ' = σ ∧ τ' = τ ∧ ρ' = ρ := by
  have hfib : ∀ p p' : Fin d → S, mk p = mk p' → ∃ g : Equiv.Perm (Fin d), p' = p ∘ g :=
    fun p p' => (mk_eq_mk_iff p p').1
  have ea := MaslovUnique.eq_of_forall_mem hfib (c := fun k => range (a k)) ha.disjoint
    (fun k => mem_range_self (σ k)) (fun k => mem_range_self (σ' k)) (h.1.trans h'.1.symm)
  have eσ : σ' = σ := funext fun j => ha.injective j (congrFun ea j)
  subst eσ
  have eb := MaslovUnique.eq_of_forall_mem hfib (c := fun k => range (b k)) hb.disjoint
    (fun k => mem_range_self (τ k)) (fun k => mem_range_self (τ' k))
    (((mk_eq_mk_iff _ _).2 ⟨ρ, h.2⟩).symm.trans ((mk_eq_mk_iff _ _).2 ⟨ρ', h'.2⟩))
  have eτ : τ' = τ := funext fun j => hb.injective j (congrFun eb j)
  subst eτ
  refine ⟨rfl, rfl, Equiv.ext fun j => ?_⟩
  by_contra hne
  have e := congrFun (h.2.symm.trans h'.2) j
  simp only [Function.comp_apply] at e
  exact Set.disjoint_left.1 (ha.disjoint (Ne.symm hne)) ⟨σ' (ρ j), rfl⟩ ⟨σ' (ρ' j), e.symm⟩

/-- Any parameters give the sign. -/
theorem IsParameters.torusSign_eq (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    {x : SymmetricProductSpace S d} {σ τ : Fin d → Circle} {ρ : Equiv.Perm (Fin d)}
    (h : IsParameters a b x σ τ ρ) : torusSign a b x = cornerSign a b σ τ ρ := by
  have hex : ∃ σ τ ρ, IsParameters a b x σ τ ρ := ⟨σ, τ, ρ, h⟩
  have key : ∀ {σ' τ' : Fin d → Circle} {ρ' : Equiv.Perm (Fin d)}, IsParameters a b x σ' τ' ρ' →
      cornerSign a b σ' τ' ρ' = cornerSign a b σ τ ρ := fun h' => by
    obtain ⟨rfl, rfl, rfl⟩ := h.unique ha hb h'
    rfl
  rw [torusSign, dif_pos hex]
  exact key hex.choose_spec.choose_spec.choose_spec

variable [RiemannSurface S] [Nonempty S]

/-- **The parity of a class of discs** is the product of the signs of its ends. -/
theorem negOnePow_eq_torusSign (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) {x y : SymmetricProductSpace S d}
    {φ : WhitneyClass (torus fun k => range (a k)) (torus fun k => range (b k)) x y} {μ : ℤ}
    (hμ : IsMaslovIndex (fun k => range (a k)) (fun k => range (b k)) φ μ)
    (hx : x ∈ (torus fun k => range (a k)) ∩ torus fun k => range (b k))
    (hy : y ∈ (torus fun k => range (a k)) ∩ torus fun k => range (b k)) :
    μ.negOnePow = torusSign a b x * torusSign a b y := by
  obtain ⟨σx, τx, ρx, h₁⟩ := exists_isParameters hx.1 hx.2
  obtain ⟨σy, τy, ρy, h₂⟩ := exists_isParameters hy.1 hy.2
  rw [h₁.torusSign_eq ha hb, h₂.torusSign_eq ha hb]
  exact negOnePow_eq_of_isMaslovIndex ha hb hab hμ h₁.1 h₁.2 h₂.1 h₂.2

omit [RiemannSurface S] [Nonempty S] in
/-- The algebra of the three edges and the three corners. -/
theorem negOnePow_eq_of_directions (sx sy sv : ℤˣ) {A B : ℂ} {a b c x y v : ℝ} {μ : ℤ}
    (hA : A ≠ 0)
    (hb : ((sx : ℤ) : ℂ) * Complex.exp (x * I) * A = B * Complex.exp ((b / 2 : ℝ) * I))
    (hc : ((sy : ℤ) : ℂ) * Complex.exp (y * I) * B =
      ((sv : ℤ) : ℂ) * Complex.exp (v * I) * (A * Complex.exp ((a / 2 : ℝ) * I)) *
        Complex.exp ((c / 2 : ℝ) * I))
    (hμ : π * μ = a / 2 + c / 2 + b / 2 + v - x - y) : μ.negOnePow = sx * sy * sv := by
  have hsplit : Complex.exp ((μ : ℂ) * ((π : ℂ) * I)) = Complex.exp ((a / 2 : ℝ) * I) *
      Complex.exp ((c / 2 : ℝ) * I) * Complex.exp ((b / 2 : ℝ) * I) *
      Complex.exp (v * I) / (Complex.exp (x * I) * Complex.exp (y * I)) := by
    simp only [← Complex.exp_add, ← Complex.exp_sub]
    congr 1
    have h2 := congrArg (fun r : ℝ => (r : ℂ) * I) hμ
    push_cast at h2 ⊢
    linear_combination h2
  have hS : ((sv : ℤ) : ℂ) * ((sv : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or sv with rfl | rfl <;> simp
  have key : ((sx : ℤ) : ℂ) * ((sy : ℤ) : ℂ) * ((sv : ℤ) : ℂ) =
      ((μ.negOnePow : ℤ) : ℂ) := by
    rw [show ((μ.negOnePow : ℤ) : ℂ) = Complex.exp ((μ : ℂ) * ((π : ℂ) * I)) by
        rw [Complex.exp_int_mul, Complex.exp_pi_mul_I, Int.cast_negOnePow ℂ], hsplit,
      eq_div_iff (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))]
    refine mul_right_cancel₀ hA ?_
    linear_combination ((sy : ℤ) : ℂ) * ((sv : ℤ) : ℂ) * Complex.exp (y * I) * hb +
      ((sv : ℤ) : ℂ) * Complex.exp ((b / 2 : ℝ) * I) * hc +
      (A * Complex.exp ((a / 2 : ℝ) * I) * Complex.exp ((c / 2 : ℝ) * I) *
        Complex.exp ((b / 2 : ℝ) * I) * Complex.exp (v * I)) * hS
  rw [← Int.cast_mul, ← Int.cast_mul, ← Units.val_mul, ← Units.val_mul] at key
  exact (Units.ext (Int.cast_injective key)).symm

section Model

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [T2Space X] {q : (Fin d → S) → X}
  (hq : ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) 1 q)
  (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ g : Equiv.Perm (Fin d), p' = p ∘ g)
  (hbij : ∀ p : Fin d → S, Function.Injective p → Function.Bijective
    (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q p))

include hq hfib hbij in
omit [Nonempty S] in
/-- Along an arc of a disk on a torus there is a turn, and its half carries the direction of the
determinant of the velocities from the start to the end. -/
theorem exists_edgeTurn_direction {e : Fin d → Circle → S} (he : IsCurveFamily e)
    {u : C(closedBall (0 : ℂ) 1, X)} {Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hΨ : IsTrivialization u Ψ) {t₀ t₁ : ℝ} (h01 : t₀ ≤ t₁)
    (hmem : ∀ s ∈ Icc t₀ t₁,
      diskExtension u (Complex.exp (s * I)) ∈ torus.model q fun k => range (e k))
    {σ₀ σ₁ : Fin d → Circle} {z₀ z₁ : ℂ} (hz₀ : Complex.exp (t₀ * I) = z₀)
    (hz₁ : Complex.exp (t₁ * I) = z₁) (h₀ : q (fun j => e j (σ₀ j)) = diskExtension u z₀)
    (h₁ : q (fun j => e j (σ₁ j)) = diskExtension u z₁) :
    ∃ δ, HasEdgeTurn q e (fun s => diskExtension u (Complex.exp (s * I)))
        (fun s => Ψ (Complex.exp (s * I))) t₀ t₁ δ ∧
      frameDet q e σ₀ (Ψ z₀) ≠ 0 ∧ direction (frameDet q e σ₁ (Ψ z₁)) =
        direction (frameDet q e σ₀ (Ψ z₀)) * Complex.exp ((δ / 2 : ℝ) * I) := by
  have hframe : IsFrameOn (fun p : ℝ × ℂ => diskExtension u p.2)
      (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1) (fun p => Ψ p.2) :=
    (isTrivialization_iff_isFrameOn.1 hΨ).pullback continuous_snd.continuousOn
      (fun p hp => hp.2) fun p _ => rfl
  obtain ⟨σ, hDc, hσ⟩ := exists_frameDet_family hq hfib hbij he
    (f := fun p : ℝ × ℂ => diskExtension u p.2)
    ((MultiplicityUnique.continuousOn_diskExtension u).comp continuous_snd.continuousOn
      fun p hp => hp.2) hframe (t₀ := t₀) (t₁ := t₁)
    (fun p hp => ⟨hp.1, mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le⟩)
    fun p hp => hmem p.2 hp.2
  obtain ⟨ϑ, hϑc, hϑ⟩ := exists_turn_lift hDc fun p hp => (hσ p hp).2
  have hline : MapsTo (fun s : ℝ => ((0 : ℝ), s)) (Icc t₀ t₁)
      (Icc (0 : ℝ) 1 ×ˢ Icc t₀ t₁) := fun s hs => ⟨left_mem_Icc.2 zero_le_one, hs⟩
  have hc₁ : ContinuousOn (fun s => ϑ (0, s)) (Icc t₀ t₁) := hϑc.comp (by fun_prop) hline
  subst hz₀ hz₁
  have hi := (isClosedEmbedding_torus hq hfib he).injective
  have e₀ : σ (0, t₀) = σ₀ := hi ((hσ _ (hline (left_mem_Icc.2 h01))).1.trans h₀.symm)
  have e₁ : σ (0, t₁) = σ₁ := hi ((hσ _ (hline (right_mem_Icc.2 h01))).1.trans h₁.symm)
  have hDs := hDc.comp (f := fun s : ℝ => ((0 : ℝ), s)) (Continuous.continuousOn (by fun_prop))
    hline
  have key := direction_eq_of_turn_lift h01 hDs (fun s hs => (hσ _ (hline hs)).2) hc₁
    fun s hs => hϑ _ (hline hs)
  simp only [Function.comp_apply, e₀, e₁] at key
  exact ⟨ϑ (0, t₁) - ϑ (0, t₀), ⟨fun s => σ (0, s), fun s => ϑ (0, s), hc₁, rfl,
    fun s hs => ⟨(hσ _ (hline hs)).1, (hσ _ (hline hs)).2, hϑ _ (hline hs)⟩⟩,
    e₀ ▸ (hσ _ (hline (left_mem_Icc.2 h01))).2, key⟩

include hq hfib hbij in
omit [Nonempty S] in
/-- The parity of the index of a Whitney triangle, with parameters at its vertices, for a model
of the symmetric product. -/
theorem negOnePow_eq_cornerSign_triangle (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    {x y v : X} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyTriangle (torus.model q fun k => range (a k))
      (torus.model q fun k => range (b k)) (torus.model q fun k => range (c k)) x y v u) {μ : ℤ}
    (hμ : HasTriangleIndex q (fun k => range (a k)) (fun k => range (b k))
      (fun k => range (c k)) x y v u μ)
    {σx τx σy τy σv τv : Fin d → Circle} {ρx ρy ρv : Equiv.Perm (Fin d)}
    (hx : q (fun j => a j (σx j)) = x) (hρx : (fun j => b j (τx j)) = (fun j => a j (σx j)) ∘ ρx)
    (hy : q (fun j => b j (σy j)) = y) (hρy : (fun j => c j (τy j)) = (fun j => b j (σy j)) ∘ ρy)
    (hv : q (fun j => a j (σv j)) = v)
    (hρv : (fun j => c j (τv j)) = (fun j => a j (σv j)) ∘ ρv) :
    μ.negOnePow =
      cornerSign a b σx τx ρx * cornerSign b c σy τy ρy * cornerSign a c σv τv ρv := by
  set Θx := cornerAngle a b σx τx ρx with hΘx
  set Θy := cornerAngle b c σy τy ρy with hΘy
  set Θv := cornerAngle a c σv τv ρv with hΘv
  have hpoly := hasPolygonIndex_of_hasTriangleIndex hq hfib hbij ha hb hc hab hbc hac hu
    (hx ▸ isCornerAngle_cornerAngle (q := q) ha hb hρx)
    (hy ▸ isCornerAngle_cornerAngle (q := q) hb hc hρy)
    (hv ▸ isCornerAngle_cornerAngle (q := q) ha hc hρv) hμ
  obtain ⟨Ψ, -, hΨ, -, -⟩ := id hpoly
  obtain ⟨hvert, hmem⟩ := isPolygonMap_of_isWhitneyTriangle hu
  -- the four points of the circle
  have eq₀ : Complex.exp ((triangleTimes 0 : ℝ) * I) = -I := by
    apply Complex.ext <;> simp [triangleTimes, Complex.exp_re, Complex.exp_im]
  have eq₁ : Complex.exp ((triangleTimes 1 : ℝ) * I) = I := by
    apply Complex.ext <;> simp [triangleTimes]
  have eq₂ : Complex.exp ((triangleTimes 2 : ℝ) * I) = -1 := by
    rw [show triangleTimes 2 = π from rfl, Complex.exp_pi_mul_I]
  have eq₃ : Complex.exp ((triangleTimes 3 : ℝ) * I) = -I := by
    rw [triangleTimes_three, Complex.ofReal_add, add_mul, Complex.exp_add, eq₀]
    push_cast
    rw [Complex.exp_two_pi_mul_I, mul_one]
  have hxu : diskExtension u (-I) = x := eq₀ ▸ hvert 0 (by omega)
  have hvu : diskExtension u I = v := eq₁ ▸ hvert 1 (by omega)
  have hyu : diskExtension u (-1) = y := eq₂ ▸ hvert 2 (by omega)
  have hτx : q (fun j => b j (τx j)) = x := ((hfib _ _).2 ⟨ρx, hρx⟩).symm.trans hx
  have hτy : q (fun j => c j (τy j)) = y := ((hfib _ _).2 ⟨ρy, hρy⟩).symm.trans hy
  have hτv : q (fun j => c j (τv j)) = v := ((hfib _ _).2 ⟨ρv, hρv⟩).symm.trans hv
  obtain ⟨δa, hA, hne, da⟩ := exists_edgeTurn_direction hq hfib hbij ha hΨ
    (triangleTimes_le 0 (by omega)) (hmem 0 (by omega)) eq₀ eq₁ (hx.trans hxu.symm)
    (hv.trans hvu.symm)
  obtain ⟨δc, hC, -, dc⟩ := exists_edgeTurn_direction hq hfib hbij hc hΨ
    (triangleTimes_le 1 (by omega)) (hmem 1 (by omega)) eq₁ eq₂ (hτv.trans hvu.symm)
    (hτy.trans hyu.symm)
  obtain ⟨δb, hB, -, db⟩ := exists_edgeTurn_direction hq hfib hbij hb hΨ
    (triangleTimes_le 2 (by omega)) (hmem 2 (by omega)) eq₂ eq₃ (hy.trans hyu.symm)
    (hτx.trans hxu.symm)
  let δ : ℕ → ℝ := fun i => match i with
    | 0 => δa
    | 1 => δc
    | _ => δb
  have hsum := hpoly.sum_turns_eq hq hfib triangleTimes_le triangleTimes_three
    (fun i _ => match i with
      | 0 => ha
      | 1 => hc
      | 2 => hb
      | _ + 3 => ha) hΨ (δ' := δ) fun i hi => match i, hi with
      | 0, _ => hA
      | 1, _ => hC
      | 2, _ => hB
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, triangleAngles, δ] at hsum
  have hqd := hq.mdifferentiable one_ne_zero
  rw [direction_frameDet hqd hfib ha hb hρx (Ψ (-I))] at db
  rw [direction_frameDet hqd hfib hb hc hρy (Ψ (-1)),
    direction_frameDet hqd hfib ha hc hρv (Ψ I), da] at dc
  have hne' : direction (frameDet q a σx (Ψ (-I))) ≠ 0 := div_ne_zero hne (by simpa using hne)
  set A₀ := direction (frameDet q a σx (Ψ (-I)))
  set B₀ := direction (frameDet q b σy (Ψ (-1)))
  rw [← hΘx] at db
  rw [← hΘy, ← hΘv] at dc
  set sx : ℤˣ := cornerSign a b σx τx ρx
  set sy : ℤˣ := cornerSign b c σy τy ρy
  set sv : ℤˣ := cornerSign a c σv τv ρv
  exact negOnePow_eq_of_directions sx sy sv hne' db dc (by linarith)

end Model

/-- **The parity of a class of triangles** is the product of the signs of its vertices. -/
theorem negOnePow_eq_torusSign_triangle {x y v : SymmetricProductSpace S d}
    (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    {ψ : TriangleClass (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x y v} {μ : ℤ}
    (hμ : IsTriangleIndex (fun k => range (a k)) (fun k => range (b k)) (fun k => range (c k))
      ψ μ) :
    μ.negOnePow = torusSign a b x * torusSign b c y * torusSign a c v := by
  obtain ⟨u, hu, -, h⟩ := hμ
  obtain ⟨hvert, hmem⟩ := isPolygonMap_of_isWhitneyTriangle hu
  have hl := fun i (hi : i < 3) => hvert i hi.le ▸ hmem i hi _
    (left_mem_Icc.2 (triangleTimes_le i hi))
  have hr := fun i (hi : i < 3) => hvert (i + 1) hi ▸ hmem i hi _
    (right_mem_Icc.2 (triangleTimes_le i hi))
  obtain ⟨σx, τx, ρx, hx⟩ := exists_isParameters (a := a) (b := b) (x := x) (hl 0 (by omega))
    (hr 2 (by omega))
  obtain ⟨σy, τy, ρy, hy⟩ := exists_isParameters (a := b) (b := c) (x := y) (hl 2 (by omega))
    (hr 1 (by omega))
  obtain ⟨σv, τv, ρv, hv⟩ := exists_isParameters (a := a) (b := c) (x := v) (hr 0 (by omega))
    (hl 1 (by omega))
  rw [hx.torusSign_eq ha hb, hy.torusSign_eq hb hc, hv.torusSign_eq ha hc]
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  exact negOnePow_eq_cornerSign_triangle contMDiff_mk mk_eq_mk_iff
    (fun p hp => bijective_mfderiv_mk hp) ha hb hc hab hbc hac hu h hx.1 hx.2 hy.1 hy.2 hv.1 hv.2

end HeegaardFloer.MaslovParity

end
