import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Members.Frame
import Canon.Lemmas.FloerAnalysis.ISO.BandLens
import Canon.Lemmas.FloerAnalysis.SpinClass.GeneratorClass
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Geometry.Proofs.MemberFields
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Wind.Proofs.PushedFrame

/-!
# The members at a pushed frame and lines above the graphs

The short lower arcs of a member lie in the open strips of the tunnels and the last misses them,
as it does next to the meridian.  So one line of each strip is above the middle graphs and misses
every arc, the
ends of the arcs meet the closed strip below it only on the cores and on the graphs, and the
basepoints of the push do not meet it.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.exists_band_height`: a compact set
  stays below some line.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.exists_memberHeight`: the line at a
  member.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.exists_joinData_at_member`: the
  structure of a member. -/

noncomputable section

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.DInvariant.FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame
  FloerAnalysis.Winding FloerAnalysis.Isotopy

open Bundle (TotalSpace)

open Manifold3.TunnelFilling HeegaardFloer.IsGeneratorSpinClass PoleDegree EulerVect
  FloerAnalysis.SpinClass FloerAnalysis.SpinClass.LowerFlow FloerAnalysis.Diag

open Canon (coreCircle)

open scoped Manifold ContDiff Real

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

open _root_.FloerTheory.NegativeDefinite _root_.FloerTheory.NegativeDefinite.SpinC

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

omit [RiemannSurface S] in
/-- A compact set in the open strip of a band is in a narrower strip. -/
theorem exists_band_height {G : ℝ × ℝ → S} (hG : IsBand G) {K : Set S} (hK : IsCompact K)
    (hKG : K ⊆ G '' {q | |q.2| < 1}) : ∃ ρ < (1 : ℝ), K ⊆ G '' {q | |q.2| < ρ} := by
  obtain ⟨⟨ρ, hρ⟩, hle⟩ := hK.elim_directed_cover (fun ρ : Iio (1 : ℝ) => G '' {q | |q.2| < ρ})
    (fun ρ => hG.isOpen_image (isOpen_lt (by fun_prop) continuous_const)
      fun q hq => (show |q.2| < (ρ : ℝ) from hq).trans ρ.2)
    (fun x hx => by
      obtain ⟨q, hq, rfl⟩ := hKG hx
      obtain ⟨r, hqr, hr⟩ := exists_between (show |q.2| < 1 from hq)
      exact mem_iUnion.2 ⟨⟨r, hr⟩, q, hqr, rfl⟩)
    (Monotone.directed_le fun ρ σ h => image_mono fun q hq =>
      (show |q.2| < (ρ : ℝ) from hq).trans_le h)
  exact ⟨ρ, hρ, hle⟩

variable {n : ℕ} {F : TriangleFrame S n} {a m : ℕ} {w ε : ℝ}

/-- **The line above a member.**  Above `ε` there is a height at which the lines of the strips
miss the arcs of a member; up to it the first ends of the arcs meet the strips only on the cores,
the second only on the middle graphs, and the basepoint not at all. -/
theorem exists_memberHeight (h : IsPush F a w) (ha : 0 < a) (hm : m ≤ a) (hε : 0 < ε)
    (hε' : ε ≤ 1) (hεw : 4 * ε ≤ w) {j : ℕ} (hj : j ≤ a) (i : Equiv.Perm (Fin (n + 1)))
    {α β φ ψ : Fin (n + 1) → ℝ}
    (htun : ∀ l : Fin n, ∀ r ∈ uIcc (α l.castSucc) (β l.castSucc),
      (h.frame ha hm).lower (i l.castSucc) (Circle.exp r) ∈ F.band l '' {q | |q.2| < 1})
    (hlast : ∀ l : Fin n, ∀ r ∈ uIcc (α (Fin.last n)) (β (Fin.last n)),
      (h.frame ha hm).lower (i (Fin.last n)) (Circle.exp r) ∉ F.band l '' {q | |q.2| < 1})
    (hα : ∀ k, (h.frame ha hm).lower (i k) (Circle.exp (α k)) =
      (h.frame ha hm).meridianSystem k (Circle.exp (φ k)))
    (hβ : ∀ k, (h.frame ha hm).lower (i k) (Circle.exp (β k)) =
      (h.frame ha hm).middleSystem hε hε' k (Circle.exp (ψ k))) :
    ∃ ρ, ε < ρ ∧ ρ < 1 ∧
      (∀ k, ∀ θ ∈ uIcc (α (i.symm k)) (β (i.symm k)), ∀ l τ,
        (h.frame ha hm).lower k (Circle.exp θ) ≠ F.band l (τ, ρ)) ∧
      (∀ k l τ u, |u| ≤ ρ →
        (h.frame ha hm).lower k (Circle.exp (α (i.symm k))) = F.band l (τ, u) → u = 0) ∧
      (∀ k l τ u, |u| ≤ ρ →
        (h.frame ha hm).lower k (Circle.exp (β (i.symm k))) = F.band l (τ, u) →
          u = ε * Real.sin τ) ∧
      ∀ l τ u, |u| ≤ ρ → pushPoint F w a j ≠ F.band l (τ, u) := by
  set G := h.frame ha hm
  have hw := h.pos
  have hle := h.le_radius
  have hε1 : ε < 1 := by linarith [F.radius_lt]
  have hcr : ∀ x : ℝ × ℝ, x.1 ∈ Icc 0 (2 * w) → x ∈ cross F.radius := fun x hx =>
    mem_cross.2 (Or.inl ⟨0, by rw [Int.cast_zero, sub_zero, abs_of_nonneg hx.1]; linarith [hx.2]⟩)
  have hsin : ∀ r, |ε * Real.sin r| < 1 := fun r => by
    rw [abs_mul, abs_of_pos hε]
    exact (mul_le_of_le_one_right hε.le (Real.abs_sin_le_one r)).trans_lt hε1
  choose ρ hρ hρK using fun l : Fin n => exists_band_height (F.isBand l)
    ((isCompact_uIcc (a := α l.castSucc) (b := β l.castSucc)).image
      ((G.lower_isSmoothEmbedding (i l.castSucc)).isEmbedding.continuous.comp
        Circle.exp.continuous))
    (image_subset_iff.2 fun r hr => htun l r hr)
  obtain ⟨b, hb, hρb⟩ : ∃ b < (1 : ℝ), ∀ l, ρ l ≤ b :=
    ⟨Finset.univ.fold max 0 ρ, by simp [Finset.fold_max_lt, hρ],
      fun l => (Finset.le_fold_max _).2 (Or.inr ⟨l, Finset.mem_univ _, le_rfl⟩)⟩
  set R := (max ε b + 1) / 2 with hR
  have hεR : ε < R ∧ b < R ∧ R < 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [hR] <;> rcases max_cases ε b with ⟨e, -⟩ | ⟨e, -⟩ <;>
      linarith [le_max_left ε b, le_max_right ε b]
  have hlt : ∀ {u : ℝ}, |u| ≤ R → |u| < 1 := fun hu => hu.trans_lt hεR.2.2
  refine ⟨R, hεR.1, hεR.2.2, fun k => ?_, fun k l τ u hu => ?_, fun k l τ u hu => ?_,
    fun l τ u hu e => ?_⟩
  · obtain ⟨k, rfl⟩ := i.surjective k
    rw [i.symm_apply_apply]
    intro θ hθ l τ e
    have hR0 : |R| < 1 := by rw [abs_of_pos (hε.trans hεR.1)]; exact hεR.2.2
    induction k using Fin.lastCases with
    | last =>
      exact hlast l θ hθ ⟨(τ, R), hR0, e.symm⟩
    | cast k =>
      obtain ⟨q, hq, hqe⟩ := hρK k ⟨θ, hθ, rfl⟩
      have hq1 : |q.2| < 1 := (show |q.2| < ρ k from hq).trans (hρ k)
      have hql : F.band k q = F.band l (τ, R) := hqe.trans e
      obtain rfl := F.band_disjoint k l q (τ, R) hq1 hR0 hql
      have hqR : q.2 = R := ((F.isBand k).injective q (τ, R) hq1 hR0 hql).1
      linarith [le_abs_self q.2, (show |q.2| < ρ k from hq), hρb k]
  · obtain ⟨k, rfl⟩ := i.surjective k
    rw [i.symm_apply_apply, hα k]
    intro e
    induction k using Fin.lastCases with
    | last =>
      rw [meridianSystem_last_exp G] at e
      exact absurd e.symm (F.band_ne_torus l (τ, u) (hlt hu) _ (F.meridian_mem_cross _))
    | cast k =>
      rw [meridianSystem_castSucc_exp G] at e
      obtain rfl := F.band_disjoint k l (_, 0) (τ, u) (by simp) (hlt hu) e
      exact ((F.isBand k).injective (_, 0) (τ, u) (by simp) (hlt hu) e).1.symm
  · obtain ⟨k, rfl⟩ := i.surjective k
    rw [i.symm_apply_apply, hβ k]
    intro e
    induction k using Fin.lastCases with
    | last =>
      rw [middleSystem_last_exp G] at e
      exact absurd e.symm (F.band_ne_torus l (τ, u) (hlt hu) _ (diagonalHeight_mem_cross _ _ hε
        hε' (by norm_num) (by norm_num) (by linarith) _))
    | cast k =>
      rw [middleSystem_castSucc_exp G] at e
      obtain rfl := F.band_disjoint k l (_, _) (τ, u) (hsin _) (hlt hu) e
      obtain ⟨h2, z, hz⟩ := (F.isBand k).injective (_, _) (τ, u) (hsin _) (hlt hu) e
      dsimp only at h2 hz
      rw [← h2, show τ = ψ k.castSucc - z * (2 * π) by linarith, Real.sin_sub_int_mul_two_pi]
  · obtain ⟨⟨h1, h2⟩, -⟩ := pushPoint_coordinate hw hj ha
    exact F.band_ne_torus l (τ, u) (hlt hu) _ (hcr _ ⟨by linarith, h2⟩) e.symm

variable {M N : BordismB.ClosedOrientedManifold 3} {U : Type} [TopologicalSpace U] [T2Space U]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U] {W : BordismB M N}
  {ι : U → W.carrier} {flow : ℝ → U → U} {V : U → EuclideanSpace ℝ (Fin 4)} {bs : ℂ × ℂ → U}
  {p : U} {κ : M.carrier → U} {κ' : N.carrier → U} {oU : Manifold.Orientation (𝓡 4) U}
  {C : EuclideanHalfSpace 1 × M.carrier → W.carrier}
  {C' : EuclideanHalfSpace 1 × N.carrier → W.carrier}
  [Nonempty M.carrier] [Nonempty N.carrier]
  {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {p₀ q₀ r₀ s₀ p₁ q₁ r₁ s₁ : ℤ}
  [CompactSpace S] [PreconnectedSpace S] [Nonempty S]

/-- **The structure of a member.**  At a pushed frame the two generators of a member, whose short
arcs stay off lines of the strips above the middle graphs, give glued fields that restrict to
their classes and agree with the compatible fields off given neighbourhoods of the generators and
the basepoint. -/
theorem exists_joinData_at_member (hfl : IsSaddleFlow W ι flow V bs p κ κ' oU C C')
    (F₀ : Filling oY T p₀ q₀ r₀ s₀ M.carrier M.orientation)
    (F₁ : Filling oY T p₁ q₁ r₁ s₁ N.carrier N.orientation)
    (hcore : F₀.coreCircle = coreCircle (lowFoot flow κ bs))
    (hcross : ∀ y, F₁.e y = crossMap flow κ κ' (F₀.e y))
    (FM : InstantonFloer.Closed.OrientedFrame M.orientation)
    (FN : InstantonFloer.Closed.OrientedFrame N.orientation) (g : Metric4 W.carrier)
    {χ : Fin n → EuclideanSpace ℝ (Fin 3) → Y} (hχ : IsTunnelCharts T.closedTube χ) {X₀ : Type}
    [TopologicalSpace X₀] [T2Space X₀] [CompactSpace X₀]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X₀] [IsManifold (𝓡 2) ∞ X₀]
    {oX : Manifold.Orientation (𝓡 2) X₀} {Col : X₀ × ℝ → Y}
    (hCol : SurfaceCollar oY T χ oX Col) (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X₀) {a₀ θ₀ R₀ : ℝ}
    (H : IsTriangleCoordinates T χ (level Col ∘ Φ) a₀ θ₀ R₀ F.band F.torus)
    (hαD : ∀ k, Bridge.BoundsSingularDisc (tunnelExterior T χ)
      ((level Col ∘ Φ) '' range (F.lower k)))
    -- the member
    (h : IsPush F a w) (ha : 0 < a) (hm : m ≤ a) (hε : 0 < ε) (hε' : ε ≤ 1)
    {j : ℕ}
    (hT : IsPointedTriple (h.frame ha hm).lower (h.frame ha hm).meridianSystem
      ((h.frame ha hm).middleSystem hε hε') (pushPoint F w a j))
    (i : Equiv.Perm (Fin (n + 1))) {α β φ ψ : Fin (n + 1) → ℝ}
    (hlen : ∀ k, |β k - α k| < 2 * π)
    (hα : ∀ k, (h.frame ha hm).lower (i k) (Circle.exp (α k)) =
      (h.frame ha hm).meridianSystem k (Circle.exp (φ k)))
    (hβ : ∀ k, (h.frame ha hm).lower (i k) (Circle.exp (β k)) =
      (h.frame ha hm).middleSystem hε hε' k (Circle.exp (ψ k)))
    -- the line above it
    {ρ : ℝ} (hρ : ρ < 1)
    (harc : ∀ k, ∀ θ ∈ uIcc (α (i.symm k)) (β (i.symm k)), ∀ l τ,
      (h.frame ha hm).lower k (Circle.exp θ) ≠ F.band l (τ, ρ))
    (hxG : ∀ k l τ u, |u| ≤ ρ →
      (h.frame ha hm).lower k (Circle.exp (α (i.symm k))) = F.band l (τ, u) → u = 0)
    (hyG : ∀ k l τ u, |u| ≤ ρ →
      (h.frame ha hm).lower k (Circle.exp (β (i.symm k))) = F.band l (τ, u) →
        u = ε * Real.sin τ)
    (hzG : ∀ l τ u, |u| ≤ ρ → pushPoint F w a j ≠ F.band l (τ, u))
    -- the bands
    {bd : Fin n → ℝ} (hbd : ∀ l, 0 < bd l) (hbdρ : ∀ l, ε + bd l ≤ ρ)
    {Gc Gc' : Fin (n + 1) → ℝ × ℝ → S} (hGc : ∀ i, IsBand (Gc i)) (hGc' : ∀ i, IsBand (Gc' i))
    (hGc0 : ∀ i θ, (h.frame ha hm).meridianSystem i (Circle.exp θ) = Gc i (θ, 0))
    (hGc0' : ∀ i θ, (h.frame ha hm).middleSystem hε hε' i (Circle.exp θ) = Gc' i (θ, 0))
    (hGce : ∀ l, Gc l.castSucc = fun q => F.band l (q.1, 0 + bd l * q.2))
    (hGce' : ∀ l, Gc' l.castSucc = fun q => F.band l (q.1, ε * Real.sin q.1 + bd l * q.2))
    (hGcn : ∀ i ∉ range (Fin.castSucc : Fin n → _), ∀ q : ℝ × ℝ, |q.2| < 1 →
      Gc i q ≠ pushPoint F w a j ∧
        ∀ l φ, Gc i q = (h.frame ha hm).meridianSystem l φ → q.2 = 0)
    (hGcn' : ∀ i ∉ range (Fin.castSucc : Fin n → _), ∀ q : ℝ × ℝ, |q.2| < 1 →
      Gc' i q ≠ pushPoint F w a j ∧
        ∀ l φ, Gc' i q = (h.frame ha hm).middleSystem hε hε' l φ → q.2 = 0)
    {Ga : Fin (n + 1) → ℝ × ℝ → S} (hGa : ∀ i, IsBand (Ga i))
    (hGa0 : ∀ i θ, (h.frame ha hm).lower i (Circle.exp θ) = Ga i (θ, 0))
    (hGaz : ∀ i (q : ℝ × ℝ), |q.2| < 1 → Ga i q ≠ pushPoint F w a j)
    (hGad : ∀ i k (q q' : ℝ × ℝ), |q.2| < 1 → |q'.2| < 1 → Ga i q = Ga k q' → i = k)
    {Wn : Set S} (hWn : IsOpen Wn) (hzW : pushPoint F w a j ∈ Wn)
    (harcW : ∀ k, ∀ θ ∈ uIcc (α k) (β k), (h.frame ha hm).lower (i k) (Circle.exp θ) ∈ Wn)
    {Wx Wy : Set S} (hWx : IsOpen Wx) (hWy : IsOpen Wy) (hzWx : pushPoint F w a j ∈ Wx)
    (hzWy : pushPoint F w a j ∈ Wy)
    (hxW : ∀ k, (h.frame ha hm).lower (i k) (Circle.exp (α k)) ∈ Wx)
    (hyW : ∀ k, (h.frame ha hm).lower (i k) (Circle.exp (β k)) ∈ Wy) {d₀ : ℝ} (hd₀ : 0 < d₀)
    {sx : Manifold.VectorFieldClass (𝓡 3) M.carrier}
    {sy : Manifold.VectorFieldClass (𝓡 3) N.carrier}
    (hsx : ∃ q : Fin (n + 1) → S, SymmetricProductSpace.mk q =
        SymmetricProductSpace.mk (fun k => (h.frame ha hm).lower (i k) (Circle.exp (α k))) ∧
      IsGeneratorSpinClass (F₀.lowerBody χ) (F₀.upperBody χ)
        (fun k => (F₀.extend ∘ level Col ∘ Φ) ∘ (h.frame ha hm).lower k)
        (fun k => (F₀.extend ∘ level Col ∘ Φ) ∘ (h.frame ha hm).meridianSystem k)
        ((F₀.extend ∘ level Col ∘ Φ) (pushPoint F w a j))
        ((F₀.extend ∘ level Col ∘ Φ) ∘ q) sx)
    (hsy : ∃ q : Fin (n + 1) → S, SymmetricProductSpace.mk q =
        SymmetricProductSpace.mk (fun k => (h.frame ha hm).lower (i k) (Circle.exp (β k))) ∧
      IsGeneratorSpinClass (F₁.lowerBody χ) (F₁.upperBody χ)
        (fun k => (F₁.extend ∘ level Col ∘ Φ) ∘ (h.frame ha hm).lower k)
        (fun k => (F₁.extend ∘ level Col ∘ Φ) ∘ (h.frame ha hm).middleSystem hε hε' k)
        ((F₁.extend ∘ level Col ∘ Φ) (pushPoint F w a j))
        ((F₁.extend ∘ level Col ∘ Φ) ∘ q) sy) :
    let D := traceModelOfFlow hfl FM FN
    let Ψ := fillingChange F₁ F₀
    let ι₁ := F₁.extend ∘ level Col ∘ Φ
    Ψ ∘ ι₁ = F₀.extend ∘ level Col ∘ Φ ∧
    ∃ (w : ∀ q : M.carrier, TangentSpace (𝓡 3) q) (w' : ∀ q : N.carrier, TangentSpace (𝓡 3) q)
      (_ : IsCompatibleField (F₀.lowerBody χ) (F₀.upperBody χ)
        (fun i => (Ψ ∘ ι₁) ∘ (h.frame ha hm).lower i)
        (fun j => (Ψ ∘ ι₁) ∘ (h.frame ha hm).meridianSystem j) w)
      (_ : IsCompatibleField (F₁.lowerBody χ) (F₁.upperBody χ)
        (fun i => ι₁ ∘ (h.frame ha hm).lower i)
        (fun j => ι₁ ∘ (h.frame ha hm).middleSystem hε hε' j) w')
      (u : ∀ q : M.carrier, TangentSpace (𝓡 3) q)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
      (u' : ∀ q : N.carrier, TangentSpace (𝓡 3) q)
      (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u'),
      Manifold.VectorFieldClass.mk u hu = sx ∧ Manifold.VectorFieldClass.mk u' hu' = sy ∧
      (∀ q ∉ Wn, u (Ψ (ι₁ q)) = w (Ψ (ι₁ q)) ∧ u' (ι₁ q) = w' (ι₁ q)) ∧
      (∀ q ∉ Wx, u (Ψ (ι₁ q)) = w (Ψ (ι₁ q))) ∧ (∀ q ∉ Wy, u' (ι₁ q) = w' (ι₁ q)) ∧
      (∃ (ξa ξc ξc' : Fin (n + 1) → ℤ) (d : ℝ), 0 < d ∧ d ≤ 1 / 4 ∧ d ≤ d₀ ∧
        (∀ i, (ξa i = 1 ∨ ξa i = -1) ∧ (ξc i = 1 ∨ ξc i = -1) ∧ (ξc' i = 1 ∨ ξc' i = -1)) ∧
        (∀ i τ e (σ : ℤ), e ∈ Icc d (1 / 4) → σ = 1 ∨ σ = -1 →
          u (Ψ (ι₁ (Ga i (τ, σ * e)))) = w (Ψ (ι₁ (Ga i (τ, σ * e)))) ∧
          u (Ψ (ι₁ (Gc i (τ, σ * e)))) = w (Ψ (ι₁ (Gc i (τ, σ * e)))) ∧
          u' (ι₁ (Ga i (τ, σ * e))) = w' (ι₁ (Ga i (τ, σ * e))) ∧
          u' (ι₁ (Gc' i (τ, σ * e))) = w' (ι₁ (Gc' i (τ, σ * e)))) ∧
        (∀ i, ∀ q : ℝ × ℝ, |q.2| < 1 → ∀ G₀ ξ,
          (G₀, ξ) ∈ ({(Ga i, ξa i), (Gc i, ξc i), (Gc' i, ξc' i)} :
            Set ((ℝ × ℝ → S) × ℤ)) →
          0 < (ξ : ℝ) * triple
            (frameMap FM.isFrame ((Ψ ∘ ι₁) (G₀ q)) (w ((Ψ ∘ ι₁) (G₀ q))))
            (bandVel (Ψ ∘ ι₁) (fun q => frameMap FM.isFrame q) G₀ q (1, 0))
            (bandVel (Ψ ∘ ι₁) (fun q => frameMap FM.isFrame q) G₀ q (0, 1))) ∧
        (∀ r : M.carrier → ℂ × ℂ, ContinuousOn r (F₀.lowerBody χ) →
          (∀ q ∈ F₀.lowerBody χ, IsSpinor (frameMap FM.isFrame q (u q)) (r q) ∧ r q ≠ 0) →
          ∀ i, HasSideTurns (Ψ ∘ ι₁) (fun q => frameMap FM.isFrame q) (Ga i) (ξa i) d r) ∧
        (∀ r : M.carrier → ℂ × ℂ, ContinuousOn r (F₀.upperBody χ) →
          (∀ q ∈ F₀.upperBody χ, IsSpinor (frameMap FM.isFrame q (u q)) (r q) ∧ r q ≠ 0) →
          ∀ i, HasSideTurns (Ψ ∘ ι₁) (fun q => frameMap FM.isFrame q) (Gc i) (ξc i) d r) ∧
        (∀ r : N.carrier → ℂ × ℂ, ContinuousOn r (F₁.lowerBody χ) →
          (∀ q ∈ F₁.lowerBody χ, IsSpinor (frameMap FN.isFrame q (u' q)) (r q) ∧ r q ≠ 0) →
          ∀ i, HasSideTurns ι₁ (fun q => frameMap FN.isFrame q) (Ga i) (ξa i) d r) ∧
        ∀ r : N.carrier → ℂ × ℂ, ContinuousOn r (F₁.upperBody χ) →
          (∀ q ∈ F₁.upperBody χ, IsSpinor (frameMap FN.isFrame q (u' q)) (r q) ∧ r q ≠ 0) →
          ∀ i, HasSideTurns ι₁ (fun q => frameMap FN.isFrame q) (Gc' i) (ξc' i) d r) ∧
      ∃ (P : Finset (ℝ × M.carrier)) (J : D.JoinData (P : Set (ℝ × M.carrier)))
        (hP : ∀ v ∈ P, v.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint v))
        (Z : Set (ℝ × M.carrier)) (Hh : ℝ → M.carrier → ℝ × ℂ)
        (R Tl : ℝ × M.carrier → ℂ × ℂ) (e : M.carrier → ℂ),
        J.lowerMap = (fun q => frameMap FM.isFrame q (u q)) ∧
        J.upperMap = (fun q => frameMap FN.isFrame q (u' q)) ∧
        RestrictsTo M.orientation (fun q => W.inCollar (0, q))
          (pairOfFields W.orientation g (TraceModel.gluedFields J hP)).spinC sx ∧
        RestrictsTo N.orientation (fun q => W.outCollar (0, q))
          (pairOfFields W.orientation g (TraceModel.gluedFields J hP)).spinC sy ∧
        Z.Finite ∧ (∀ σ q, (σ, Ψ (ι₁ q)) ∉ Z) ∧ (∀ σ q, (σ, Ψ (ι₁ q)) ∉ P) ∧
        (∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∉ F₀.openTorus,
          J.joining τ q = Hh (max 0 (min 1 (3 * τ - 1))) q) ∧
        ContinuousOn R (Icc 0 1 ×ˢ ((Ψ ∘ ι₁) '' Wnᶜ)) ∧
        ContinuousOn Tl (Icc 0 1 ×ˢ ((Ψ ∘ ι₁) '' Wnᶜ)) ∧
        ContinuousOn e ((Ψ ∘ ι₁) '' Wnᶜ) ∧
        ∀ q ∉ Wn,
          (∀ τ ∈ Icc (0 : ℝ) 1, (IsSpinor (segmentAt τ
              (frameChange FM.isFrame FN.toFun Ψ (ι₁ q) (frameMap FN.isFrame (ι₁ q) (w' (ι₁ q))))
              (frameMap FM.isFrame (Ψ (ι₁ q)) (w (Ψ (ι₁ q))))) (Tl (τ, Ψ (ι₁ q))) ∧
              Tl (τ, Ψ (ι₁ q)) ≠ 0) ∧
            ((τ, Ψ (ι₁ q)) ∉ Z →
              IsSpinor (Hh τ (Ψ (ι₁ q))) (R (τ, Ψ (ι₁ q))) ∧ R (τ, Ψ (ι₁ q)) ≠ 0)) ∧
          R (1, Ψ (ι₁ q)) = Tl (0, Ψ (ι₁ q)) ∧
          R (0, Ψ (ι₁ q)) = (Complex.exp (e (Ψ (ι₁ q))) * (Tl (1, Ψ (ι₁ q))).1,
            Complex.exp (e (Ψ (ι₁ q))) * (Tl (1, Ψ (ι₁ q))).2) := by
  obtain ⟨-, hatta, hattb, hattc, -, -, -, -⟩ := id hT
  have hoff : ∀ {c : Fin (n + 1) → Circle → S}, IsAttachingFamily c (pushPoint F w a j) →
      ∀ k, pushPoint F w a j ∉ range (c k) :=
    fun hc k hk => hc.2.2.2 (mem_iUnion.2 ⟨k, hk⟩)
  have hperm : ∀ (v q : Fin (n + 1) → S), SymmetricProductSpace.mk q =
      SymmetricProductSpace.mk v → ∃ σ : Equiv.Perm (Fin (n + 1)), v ∘ i.symm = q ∘ σ :=
    fun v q e => by
      obtain ⟨τ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 e
      exact ⟨i.symm.trans τ, rfl⟩
  obtain ⟨q, hq, hqs⟩ := hsx
  obtain ⟨σ, hσ⟩ := hperm _ _ hq
  obtain ⟨q', hq', hqs'⟩ := hsy
  obtain ⟨σ', hσ'⟩ := hperm _ _ hq'
  have hx : (fun k => (h.frame ha hm).lower k (Circle.exp (α (i.symm k)))) = q ∘ σ := by
    rw [← hσ]; funext k; simp
  have hy : (fun k => (h.frame ha hm).lower k (Circle.exp (β (i.symm k)))) = q' ∘ σ' := by
    rw [← hσ']; funext k; simp
  refine exists_joinData_of_generators hfl F₀ F₁ hcore hcross FM FN g hχ hCol Φ H
    (Diag.isCurveFamily_of_isSmoothEmbedding hatta.1 hatta.2.1)
    (Diag.isCurveFamily_of_isSmoothEmbedding hattb.1 hattb.2.1)
    (Diag.isCurveFamily_of_isSmoothEmbedding hattc.1 hattc.2.1)
    (boundsSingularDisc_push h hCol Φ hαD) (f := fun _ _ => 0)
    (f' := fun _ θ => ε * Real.sin θ) (fun _ => contDiff_const)
    (fun _ => contDiff_const.mul Real.contDiff_sin) (fun _ _ => rfl) (fun _ θ => by simp)
    (h := fun _ => ρ) hbd (fun _ => hρ)
    (fun l _ => by simp only [abs_zero]; linarith [hbdρ l])
    (fun l θ => by
      rw [abs_mul, abs_of_pos hε]
      linarith [mul_le_of_le_one_right hε.le (Real.abs_sin_le_one θ), hbdρ l])
    hGc hGc' hGc0 hGc0' hGce hGce' (hoff hatta) (hoff hattb) (hoff hattc) hGcn hGcn' i i
    (fun _ => rfl) (fun _ => rfl)
    (fun k => ⟨_, (hα k).symm.trans (by rw [i.symm_apply_apply])⟩)
    (fun k => ⟨_, (hβ k).symm.trans (by rw [i.symm_apply_apply])⟩)
    (fun k => by rw [abs_sub_comm]; exact hlen _) harc hxG hyG hzG hGa hGa0 hGaz hGad hWn hzW
    (fun k => by
      obtain ⟨k, rfl⟩ := i.surjective k
      simpa only [i.symm_apply_apply] using harcW k) hWx hWy hzWx hzWy
    (fun k => by
      obtain ⟨k, rfl⟩ := i.surjective k
      simpa only [i.symm_apply_apply] using hxW k)
    (fun k => by
      obtain ⟨k, rfl⟩ := i.surjective k
      simpa only [i.symm_apply_apply] using hyW k) hd₀ ?_ ?_
  · rw [hx]
    exact isGeneratorSpinClass_comp_perm σ hqs
  · rw [hy]
    exact isGeneratorSpinClass_comp_perm σ' hqs'

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

end
