/-
The scalar of a loosely presented framing for the same circles with the same base points.
-/
import Canon.Lemmas.Hennings.SignOrder.AngleChange
import Canon.Lemmas.Hennings.SignOrder.Proofs.LooseCode
import Canon.Lemmas.Hennings.SignOrder.Reverse
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseTwist
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SameCircles
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SameReading

/-!
# The same circles with the same base points

The scalar which a framing has for a Heegaard diagram does not depend on the directions, the
parametrisations and the numbers of the circles.

When a circle is run backwards its twist begins where it ended before, half a turn away. This value
must not be an integer, so the framing is first turned by a small angle about its first vector.

## Main results

* `IsLooseElement.exists_of_range_eq`: the scalar for the same circles with the same base points.
-/

open CategoryTheory MonoidalCategory Set Filter Kuperberg Topology AdditionalLemmas.Hennings
open AdditionalLemmas.SignOrder
open scoped Manifold ContDiff Real

universe v u

namespace FurtherProofs.KuperbergFramed

section Circles

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {h : M → ℝ} {c c' : Circle → M} {σ δ θ ψ₀ : ℝ} {ϑ ψ : ℝ → ℝ} {g : ℕ}

omit [IsManifold I ∞ M] in
/-- A circle of a framed diagram is smooth as a function of the angle, with a non-zero velocity off
its base point. -/
theorem isBasedCircle_of_isCircleRotation (hc : IsEmbedding c)
    (hr : IsCircleRotation F h c σ ϑ ψ θ ψ₀) : IsBasedCircle I c := by
  refine ⟨hc, hr.1, fun τ hτ h0 => ?_⟩
  have hv : frameVelocity F c τ = 0 :=
    (congrArg (F (c (Circle.exp τ))).symm h0).trans (map_zero _)
  obtain ⟨h1, h2⟩ := (hr.2.2.2.1 τ hτ).1
  simp [hv] at h1 h2

/-- An upper circle after a change of the angle. -/
theorem IsAngleChange.isUpperCircle {φ : ℝ → ℝ} (hφ : IsAngleChange φ) (hc : IsBasedCircle I c)
    (hc' : IsBasedCircle I c') (h1 : c' 1 = c 1)
    (he : ∀ τ ∈ Ioo 0 (2 * π), c' (Circle.exp τ) = c (Circle.exp (φ τ)))
    (hu : IsUpperCircle o F h c θ ϑ ψ ψ₀) : IsUpperCircle o F h c' θ (ϑ ∘ φ) (ψ ∘ φ) ψ₀ :=
  ⟨hφ.isCircleRotation hc hc' h1 he hu.1, hu.2.1, h1 ▸ hu.2.2⟩

/-- A number which is no integer lies between `-1` and `0` after adding an integer. -/
theorem add_floor_neg_mem {a : ℝ} (ha : ∀ z : ℤ, a ≠ z) : a + ⌊-a⌋ ∈ Ioo (-1 : ℝ) 0 := by
  refine ⟨by linarith [Int.lt_floor_add_one (-a)], ?_⟩
  refine (by linarith [Int.floor_le (-a)] : a + ⌊-a⌋ ≤ 0).lt_of_ne fun h0 => ha (-⌊-a⌋) ?_
  push_cast
  linarith

/-- An upper circle run backwards, with the twist normalised at the base point. -/
theorem exists_isUpperCircle_reverse (hu : IsUpperCircle o F h c θ ϑ ψ ψ₀)
    (h0 : ψ₀ ∈ Ioo (-1 : ℝ) 0) (h2 : ψ₀ ≠ -1 / 2) : ∃ N : ℤ, ∃ ψ₁ ∈ Ioo (-1 : ℝ) 0,
      IsUpperCircle o F h (fun w => c w⁻¹) (-θ) (fun s => ϑ (2 * π - s) - θ)
        (fun s => ψ (2 * π - s) + N) ψ₁ := by
  obtain ⟨m, hm⟩ := hu.2.1
  have hne : ∀ z : ℤ, ψ₀ + θ ≠ z := fun z hz => h2 <| by
    have h3 : ψ₀ = ((z - m : ℤ) : ℝ) - 1 / 2 := by
      push_cast
      linarith
    have h4 : (-1 : ℝ) < ((z - m : ℤ) : ℝ) := by linarith [h0.1]
    have h5 : ((z - m : ℤ) : ℝ) < 1 := by linarith [h0.2]
    have h6 : z - m = 0 := by
      have h4' : -1 < z - m := by exact_mod_cast h4
      have h5' : z - m < 1 := by exact_mod_cast h5
      omega
    rw [h3, h6]
    norm_num
  obtain ⟨h3, h4, h5⟩ := hu.reverse hne
  exact ⟨_, _, add_floor_neg_mem hne, isCircleRotation_add_int h3 _, h4, h5⟩

omit [IsManifold I ∞ M] in
/-- The half turn about the first vector commutes with all turns about it. -/
theorem turnFrame_twistFrame (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p)
    (r : M → ℝ) : turnFrame (twistFrame F r) = twistFrame (turnFrame F) r := by
  refine funext fun p => LinearEquiv.ext fun v => congrArg (F p) ?_
  have h : planeTurn (r p) (halfTurn v) = halfTurn (planeTurn (r p) v) := by
    rw [planeTurn_apply, planeTurn_apply, halfTurn_apply, halfTurn_apply]
    ext i
    fin_cases i <;> simp <;> ring
  exact h

end Circles

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {g : ℕ}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : TypedIntegrals H L} {z : End (𝟙_ C)}
  {α β β' : Fin g → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M}

/-- **The scalar for the same upper circles** with the same base points, for the framing turned by
an angle about its first vector. -/
theorem IsLooseElement.exists_of_upper_range_eq (hz : IsLooseElement P o F h α β χ z)
    (ρ : Equiv.Perm (Fin g)) (hβ' : ∀ j, IsBasedCircle (𝓡 3) (β' j))
    (hr : ∀ j, range (β' j) = range (β (ρ j))) (h1 : ∀ j, β' j 1 = β (ρ j) 1) :
    ∃ ε : ℝ, IsLooseElement P o (twistFrame F fun _ => ε) h α β' χ z := by
  classical
  obtain ⟨hF, θl, ϑl, ψl, θu, ϑu, ψu, hc, hval⟩ := hz
  have hβ : ∀ j, IsBasedCircle (𝓡 3) (β j) := fun j =>
    let ⟨_, _, hu, _⟩ := hc.upper j
    isBasedCircle_of_isCircleRotation (hc.isHeegaardDiagram.upper_isEmbedding j) hu
  choose ψl₀ hψl₀ hl using hc.lower
  choose ψu₀ hψu₀ hu using hc.upper
  -- the framing is turned a little
  obtain ⟨ε, hεl, hεu⟩ : ∃ ε : ℝ, (∀ i, ψl₀ i - ε ∈ Ioo (-1 : ℝ) 0) ∧
      ∀ j, ψu₀ j - ε ∈ Ioo (-1 : ℝ) 0 ∧ ψu₀ j - ε ≠ -1 / 2 := by
    have hnear : ∀ {a : ℝ}, a ∈ Ioo (-1 : ℝ) 0 → ∀ᶠ ε in 𝓝[≠] (0 : ℝ), a - ε ∈ Ioo (-1 : ℝ) 0 :=
      fun {a} ha => ((continuous_const.sub continuous_id).continuousAt.eventually_mem
        (isOpen_Ioo.mem_nhds (by simpa using ha))).filter_mono nhdsWithin_le_nhds
    have hne : ∀ a : ℝ, ∀ᶠ ε in 𝓝[≠] (0 : ℝ), a - ε ≠ -1 / 2 := fun a => by
      by_cases ha : a = -1 / 2
      · filter_upwards [self_mem_nhdsWithin] with ε hε h
        exact hε (by linarith : ε = 0)
      · exact ((continuous_const.sub continuous_id).continuousAt.eventually_ne
          (by simpa using ha)).filter_mono nhdsWithin_le_nhds
    exact ((eventually_all.2 fun i => hnear (hψl₀ i)).and
      (eventually_all.2 fun j => (hnear (hψu₀ j)).and (hne _))).exists
  have hint : ∀ {a : ℝ}, a ∈ Ioo (-1 : ℝ) 0 → ∀ z : ℤ, a ≠ z := by
    rintro a ha z rfl
    have h4 : -1 < z := by exact_mod_cast ha.1
    have h5 : z < 0 := by exact_mod_cast ha.2
    omega
  have hl' := fun i => isLowerCircle_twistFrame (hl i) (r := fun _ => ε) continuous_const
    (hint (hεl i))
  have hu' := fun j => isUpperCircle_twistFrame (hu j) (r := fun _ => ε) continuous_const
    (hint (hεu j).1)
  have hc' := hc.twist (r := fun _ => ε) continuous_const (fun i => ⟨_, hεl i, hl' i⟩)
    fun j => ⟨_, (hεu j).1, hu' j⟩
  have hval' := hval.twist fun _ => ε
  -- the changes of the angles and the directions
  choose φ hφ hdir using fun j =>
    exists_isAngleChange (hβ (ρ j)).isEmbedding (hβ' j).isEmbedding (hr j) (h1 j)
  choose N ψ₁ hψ₁ hN using fun j => exists_isUpperCircle_reverse (hu' j) (hεu j).1 (hεu j).2
  let r : Fin g → Prop := fun j =>
    ∀ τ ∈ Ioo 0 (2 * π), β' j (Circle.exp τ) = β (ρ j) (Circle.exp (φ j τ))⁻¹
  have hdir' : ∀ j, ∀ τ ∈ Ioo 0 (2 * π), β' j (Circle.exp τ) =
      (if r j then fun w => β (ρ j) w⁻¹ else β (ρ j)) (Circle.exp (φ j τ)) := fun j τ hτ => by
    by_cases hj : r j
    · simp only [hj, if_true]
      exact hj τ hτ
    · simp only [hj, if_false]
      exact (hdir j).resolve_right hj τ hτ
  -- the sign
  obtain ⟨_, _, _, _, _, hread, -⟩ := id hval
  have hcode := hasSmoothCode_of_isReading hF hc hread
  have hs : signScalar L (pairSign o {p | h p ≤ 0} {p | 0 ≤ h p} α β') * z =
      signScalar L (∏ j, if r j then -1 else 1) * (signScalar L ρ.sign *
        (signScalar L (pairSign o {p | h p ≤ 0} {p | 0 ≤ h p} α β) * z)) := by
    rw [pairSign_reverse_perm hcode ρ r fun j => ?_, signScalar_mul P, signScalar_mul P, mul_assoc,
      mul_assoc]
    have hm : ∀ w, β (ρ j) w ∈ {p | h p ≤ 0} ∩ {p | 0 ≤ h p} := fun w =>
      hc.isHeegaardDiagram.upper_subset (ρ j) (mem_range_self w)
    have hm' : ∀ w, β' j w ∈ {p | h p ≤ 0} ∩ {p | 0 ≤ h p} := fun w =>
      hc.isHeegaardDiagram.upper_subset (ρ j) (hr j ▸ mem_range_self w)
    refine turnAlike_of_isAngleChange (hφ j) ?_ ?_ (hβ' j).isEmbedding.continuous hm' (hdir' j)
    · split_ifs
      exacts [(hβ (ρ j)).isEmbedding.continuous.comp continuous_inv,
        (hβ (ρ j)).isEmbedding.continuous]
    · split_ifs
      exacts [fun w => hm _, hm]
  refine ⟨ε, (hF.twist continuous_const).of_range_eq ρ hβ hβ' hr h1, _, _, _, _, _, _,
    hc'.of_range_eq ρ (fun j => (hβ' j).isEmbedding) hr ?_,
    hs ▸ ((hval'.comp_perm ρ).reverse r fun j => N (ρ j)).changeAngle hφ hdir' ?_⟩
  · intro j
    by_cases hj : r j
    · simp only [hj, if_true]
      exact ⟨_, hψ₁ (ρ j), (hφ j).isUpperCircle (hβ (ρ j)).inv (hβ' j) (by simp [h1]) hj (hN (ρ j))⟩
    · simp only [hj, if_false]
      exact ⟨_, (hεu (ρ j)).1, (hφ j).isUpperCircle (hβ (ρ j)) (hβ' j) (h1 j)
        ((hdir j).resolve_right hj) (hu' (ρ j))⟩
  · intro j
    by_cases hj : r j
    · simp only [hj, if_true]
      exact (hr j).le.trans ((Equiv.inv Circle).surjective.range_comp (β (ρ j))).ge
    · simp only [hj, if_false]
      exact (hr j).le

attribute [local instance] opHopfObj

/-- The scalar for the same lower circles with the same base points, for the framing turned by an
angle about its first vector. -/
theorem IsLooseElement.exists_of_lower_range_eq {α' : Fin g → Circle → M}
    (hz : IsLooseElement P o F h α β χ z) (ρ : Equiv.Perm (Fin g))
    (hα' : ∀ i, IsBasedCircle (𝓡 3) (α' i)) (hr : ∀ i, range (α' i) = range (α (ρ i)))
    (h1 : ∀ i, α' i 1 = α (ρ i) 1) :
    ∃ ε : ℝ, IsLooseElement P o (twistFrame F fun _ => ε) h α' β χ z := by
  obtain ⟨ε, hε⟩ := (isLooseElement_op_iff.2 hz).exists_of_upper_range_eq ρ hα' hr h1
  rw [← turnFrame_twistFrame] at hε
  exact ⟨ε, isLooseElement_op_iff.1 hε⟩

/-- **The scalar for the same circles with the same base points**, otherwise directed, parametrised
and numbered. -/
theorem IsLooseElement.exists_of_range_eq {α' : Fin g → Circle → M}
    (hz : IsLooseElement P o F h α β χ z) (ρ ρ' : Equiv.Perm (Fin g))
    (hα' : ∀ i, IsBasedCircle (𝓡 3) (α' i)) (hβ' : ∀ j, IsBasedCircle (𝓡 3) (β' j))
    (hrα : ∀ i, range (α' i) = range (α (ρ i))) (hrβ : ∀ j, range (β' j) = range (β (ρ' j)))
    (h1α : ∀ i, α' i 1 = α (ρ i) 1) (h1β : ∀ j, β' j 1 = β (ρ' j) 1) :
    ∃ F', Manifold.FramingHomotopic o F F' ∧ IsLooseElement P o F' h α' β' χ z := by
  have hfr : ∀ {F} {a b : Fin g → Circle → M}, IsLooseElement P o F h a b χ z →
      Manifold.IsFraming o F := fun ⟨_, _, _, _, _, _, _, hc, _⟩ => hc.isFraming
  obtain ⟨ε, hε⟩ := hz.exists_of_lower_range_eq ρ hα' hrα h1α
  obtain ⟨ε', hε'⟩ := hε.exists_of_upper_range_eq ρ' hβ' hrβ h1β
  exact ⟨_, (framingHomotopic_twistFrame (hfr hz) continuous_const).trans
    (framingHomotopic_twistFrame (hfr hε) continuous_const), hε'⟩

end FurtherProofs.KuperbergFramed
