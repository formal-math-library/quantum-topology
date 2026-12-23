/-
The scalar of a framed Heegaard diagram does not change when the framing is twisted about its
first vector.
-/
import Canon.Lemmas.Kuperberg.FrameTwist
import Canon.Lemmas.Kuperberg.FramedCodeUnique
import Canon.Lemmas.Kuperberg.TiltRotation
import Canon.Lemmas.Manifold3.HeegaardCode
import Canon.Manifold.FramingHomotopy

/-!
# Twisting the framing does not change Kuperberg's scalar

Twisting the framing of a framed Heegaard diagram about its first vector by `r` full turns, for
a continuous function `r` with integer values at the base points and at the crossings, changes
the second integer of a crossing of the lower circle `i` and the upper circle `j` by
`r (o_j) - r (o_i)`, the difference of the values at the two base points
(`Kuperberg.IsFramedHeegaardCode.twist`). So the exponents of the tilt change by an integer for
each lower circle, at all its crossings, and by an integer for each upper circle, at all its
crossings. These are rotation moves (`Kuperberg.framedContraction_add_lower`,
`Kuperberg.framedContraction_add_upper`), one for every circle, and none of them changes the
contraction.

The twisted framing is homotopic to the given one, through the framings twisted by `s r` for
`0 ≤ s ≤ 1`; so this is a case of the invariance of the scalar under homotopies of the framing
in which the numbers of the diagram change.

## Main results

* `Kuperberg.framingHomotopic_twistFrame`: a framing is homotopic to the framing twisted by a
  continuous function.
* `Kuperberg.framedContraction_add_sum_lower`, `Kuperberg.framedContraction_add_sum_upper`: the
  rotation move on several lower circles, or on several upper circles, at once.
* `Kuperberg.IsFramedValue.twistFrame`: a scalar of a framed Heegaard diagram is a scalar of
  the diagram for the twisted framing.
-/

open scoped Manifold ContDiff Real

namespace Kuperberg

section Homotopy

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}

/-- The rotation by no turn is the identity. -/
theorem planeTurn_zero : planeTurn 0 = LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) := by
  ext v i
  rw [planeTurn_apply]
  fin_cases i <;> simp

/-- The rotation of a vector is continuous in the number of turns and the vector. -/
theorem continuous_planeTurn {X : Type*} [TopologicalSpace X] {a : X → ℝ}
    {v : X → EuclideanSpace ℝ (Fin 3)} (ha : Continuous a) (hv : Continuous v) :
    Continuous fun x => planeTurn (a x) (v x) := by
  have hc : Continuous fun x => Real.cos (2 * π * a x) :=
    Real.continuous_cos.comp (continuous_const.mul ha)
  have hs : Continuous fun x => Real.sin (2 * π * a x) :=
    Real.continuous_sin.comp (continuous_const.mul ha)
  have hk : ∀ k : Fin 3, Continuous fun x => v x k :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp hv
  refine (PiLp.homeomorph 2 _).comp_continuous_iff.1 (continuous_pi fun i => ?_)
  fin_cases i
  · exact (hk 0).congr fun x => by
      show v x 0 = (planeTurn (a x) (v x)) 0
      rw [planeTurn_apply]
      rfl
  · exact ((hc.mul (hk 1)).sub (hs.mul (hk 2))).congr fun x => by
      show _ = (planeTurn (a x) (v x)) 1
      rw [planeTurn_apply]
      rfl
  · exact ((hs.mul (hk 1)).add (hc.mul (hk 2))).congr fun x => by
      show _ = (planeTurn (a x) (v x)) 2
      rw [planeTurn_apply]
      rfl

/-- A framing is homotopic to the framing twisted about its first vector by a continuous
function `r`: the frame fields twisted by `s r`, for `0 ≤ s ≤ 1`, are a homotopy. -/
theorem framingHomotopic_twistFrame (hF : Manifold.IsFraming o F) {r : M → ℝ}
    (hr : Continuous r) : Manifold.FramingHomotopic o F (twistFrame F r) := by
  refine ⟨fun s => twistFrame F fun p => (s : ℝ) * r p, ?_,
    fun s => isFraming_twistFrame hF (continuous_const.mul hr), ?_, ?_⟩
  · exact hF.1.comp ((continuous_snd.comp continuous_fst).prodMk (continuous_planeTurn
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).mul
        (hr.comp (continuous_snd.comp continuous_fst))) continuous_snd))
  · funext p
    simp [twistFrame, planeTurn_zero]
  · funext p
    simp [twistFrame]

end Homotopy

section Apply

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M]
  {F F' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {r : M → ℝ}

/-- A frame field whose vectors are those of `F` after the rotation of `ℝ³` by `r` full turns in
the plane of the last two coordinates is the frame field `F` twisted by `r`. -/
theorem eq_twistFrame_of_forall_apply
    (h : ∀ p v, F' p v = F p !₂[v 0, Real.cos (2 * π * r p) * v 1 - Real.sin (2 * π * r p) * v 2,
      Real.sin (2 * π * r p) * v 1 + Real.cos (2 * π * r p) * v 2]) :
    F' = twistFrame F r :=
  funext fun p => LinearEquiv.ext fun v => by
    rw [h]
    change _ = F p (planeTurn (r p) v)
    rw [planeTurn_apply]

end Apply

section Contraction

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]
variable {ι X : Type*} [Fintype ι] [Fintype X] [DecidableEq X]

/-- The rotation move on several lower circles at once: every circle of the list `cs` comes
with an integer, which is added to the exponents of the tilt at all its crossings. Every
crossing is to occur exactly once on the lower and once on the upper circles. -/
theorem framedContraction_add_sum_lower (b : Module.Basis ι k H) (P : IntegralPair k H)
    (lower upper : List (ℤ × List X)) (n t : X → ℤ)
    (hl : ∀ x, (lower.map Prod.snd).flatten.count x = 1)
    (hu : ∀ x, (upper.map Prod.snd).flatten.count x = 1) (cs : List ((ℤ × List X) × ℤ))
    (hcs : ∀ p ∈ cs, p.1 ∈ lower) :
    framedContraction b P lower upper n
        (fun x => t x + (cs.map fun p => if x ∈ p.1.2 then p.2 else 0).sum) =
      framedContraction b P lower upper n t := by
  induction cs with
  | nil => simp
  | cons p cs ih =>
    have h1 := framedContraction_add_lower b P lower upper n
      (fun x => t x + (cs.map fun p => if x ∈ p.1.2 then p.2 else 0).sum) hl hu
      (hcs p List.mem_cons_self) p.2
    rw [← ih fun q hq => hcs q (List.mem_cons_of_mem _ hq), ← h1]
    congr 1
    funext x
    simp only [List.map_cons, List.sum_cons]
    split_ifs <;> ring

/-- The rotation move on several upper circles at once: every circle of the list `cs` comes
with an integer, which is added to the exponents of the tilt at all its crossings. Every
crossing is to occur exactly once on the upper circles. -/
theorem framedContraction_add_sum_upper (b : Module.Basis ι k H) (P : IntegralPair k H)
    (lower upper : List (ℤ × List X)) (n t : X → ℤ)
    (hu : ∀ x, (upper.map Prod.snd).flatten.count x = 1) (cs : List ((ℤ × List X) × ℤ))
    (hcs : ∀ p ∈ cs, p.1 ∈ upper) :
    framedContraction b P lower upper n
        (fun x => t x + (cs.map fun p => if x ∈ p.1.2 then p.2 else 0).sum) =
      framedContraction b P lower upper n t := by
  induction cs with
  | nil => simp
  | cons p cs ih =>
    have h1 := framedContraction_add_upper b P lower upper n
      (fun x => t x + (cs.map fun p => if x ∈ p.1.2 then p.2 else 0).sum) hu
      (hcs p List.mem_cons_self) p.2
    rw [← ih fun q hq => hcs q (List.mem_cons_of_mem _ hq), ← h1]
    congr 1
    funext x
    simp only [List.map_cons, List.sum_cons]
    split_ifs <;> ring

end Contraction

section Diagram

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [Module.Finite k H]
  {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {g : ℕ} {H₁ H₂ : Set M}
  {α β : Fin g → Circle → M} {z : k}

/-- **Twisting the framing does not change the scalar of a framed diagram.** Let `r` be a
continuous function on the manifold with integer values at the base points of the circles and
at the crossings of a framed Heegaard diagram. Every scalar of the diagram for the framing `F`
is a scalar for the framing twisted about its first vector by `r` full turns: the second
integers of the crossings change by an integer for each lower circle and an integer for each
upper circle, and these are rotation moves. -/
theorem IsFramedValue.twistFrame (h : IsFramedValue k H o F H₁ H₂ α β z) {r : M → ℝ}
    (hr : Continuous r) {a b : Fin g → ℤ} (ha : ∀ i, r (α i 1) = a i)
    (hb : ∀ j, r (β j 1) = b j) (hx : ∀ i j x y, α i x = β j y → ∃ c : ℤ, r (α i x) = c) :
    IsFramedValue k H o (twistFrame F r) H₁ H₂ α β z := by
  classical
  obtain ⟨hc, hbd, P, m, bas, c, lower, upper, n, t, el, mu, hcode, hel, hmu, rfl⟩ := h
  obtain ⟨t', hcode', ht'⟩ := hcode.twist hr ha hb hx
  refine ⟨hc, hbd, P, m, bas, c, lower, upper, n, t', el, mu, hcode', hel, hmu, ?_⟩
  obtain ⟨ε, hε⟩ := exists_isHeegaardCode_of_isFramedHeegaardCode hcode
  have hl : ∀ x, ((List.ofFn fun i => (el i, (lower i).2)).map Prod.snd).flatten.count x = 1 :=
    fun x => by simpa [List.map_ofFn, Function.comp_def] using hε.count_lower x
  have hu : ∀ x, ((List.ofFn fun j => (mu j, (upper j).2)).map Prod.snd).flatten.count x = 1 :=
    fun x => by simpa [List.map_ofFn, Function.comp_def] using hε.count_upper x
  obtain ⟨-, -, f, -, -, -, -, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀, -, -,
    ⟨ε', i, j, s, u, -, -, -, hlow, hup⟩, -⟩ := hcode
  have e : t' = fun x => (t x +
      ((List.ofFn fun i₀ => ((el i₀, (lower i₀).2), -(a i₀))).map
        fun p => if x ∈ p.1.2 then p.2 else 0).sum) +
      ((List.ofFn fun j₀ => ((mu j₀, (upper j₀).2), b j₀)).map
        fun p => if x ∈ p.1.2 then p.2 else 0).sum := funext fun x => by
    rw [ht' x (i x) (j x) (((hlow (i x)).2 x).2 rfl) (((hup (j x)).2 x).2 rfl), List.map_ofFn,
      List.sum_ofFn, List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def, (hlow _).2 x, (hup _).2 x, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    ring
  rw [e, framedContraction_add_sum_upper bas P _ _ (fun x => n x + 1) _ hu _ fun p hp => by
      obtain ⟨j₀, rfl⟩ := List.mem_ofFn.1 hp
      exact List.mem_ofFn.2 ⟨j₀, rfl⟩,
    framedContraction_add_sum_lower bas P _ _ (fun x => n x + 1) t hl hu _ fun p hp => by
      obtain ⟨i₀, rfl⟩ := List.mem_ofFn.1 hp
      exact List.mem_ofFn.2 ⟨i₀, rfl⟩]

end Diagram

end Kuperberg
