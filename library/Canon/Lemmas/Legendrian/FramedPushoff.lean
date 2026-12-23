/-
The linking of a framed link with its push-off, and of a Legendrian link with the vertical
push-off.
-/
import Canon.Knot.Legendrian
import Canon.Lemmas.Analysis.GaussLinking.JumpFormula
import Canon.Lemmas.Knot.Framed
import Canon.Lemmas.Knot.FramedLinking
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Legendrian.FrontLinking
import Canon.Lemmas.Skein.FramedCurve

/-!
# The linking of a framed link with its push-off

For a framed link `K` in `ℝ³` with fields `ν` and a small `δ > 0` we add up the Gauss linking
integrals of `Kᵢ` with `Kⱼ + δ νⱼ` over all pairs `(i, j)`.  The terms with `i ≠ j` are linking
integrals of the link, those with `i = j` depend on the component with its field up to isotopy of
framed knots.  For a Legendrian link with the vertical field the sum is `4π` times the
Thurston–Bennequin number.

## Main definitions

* `Knot.FramedLink.framedLinking`: the sum of the terms.
* `Knot.FramedLink.componentKnot`: a component with its field.
* `Knot.Link.IsLegendrian.verticalFramed`: a Legendrian link with the vertical field.

## Main statements

* `Knot.FramedLink.IsotopicB.eventually_linkingIntegral_pushoff_eq`: invariance under framed isotopy.
* `Knot.FramedLink.exists_int_framedLinking`: the sum is `4π` times an integer, for small `δ`.
* `Knot.FramedLink.eventually_abs_framedLinking_sub_le`: only the diagonal terms can differ
  between isotopic links.
* `Knot.Link.IsLegendrian.framedLinking_verticalFramed`: the sum for a Legendrian link.
-/

open scoped Manifold ContDiff Topology
open Diagram (vertical)
open Filter Set GaussLinking

noncomputable section

namespace Knot

variable {n : ℕ}

namespace FramedLink

/-- The sum of the linking integrals of all components with all pushed components. -/
def framedLinking (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (δ : ℝ) : ℝ :=
  ∑ i, ∑ j, linkingIntegral (K.toFun i) (K.pushoff j δ)

/-- The `i`-th component with its field, as a framed knot. -/
def componentKnot (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) : FramedLink
    (EuclideanSpace ℝ (Fin 3)) 1 where
  toLink := K.toLink.component i
  framing _ := K.framing i
  contDiff_framing' _ := K.contDiff_framing i
  periodic_framing' _ := K.periodic_framing i
  not_tangent' _ t c := K.not_tangent i t c

/-- The diagonal term is that of the framed knot. -/
theorem pushoff_componentKnot (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (δ : ℝ) :
    linkingIntegral ((K.componentKnot i).toFun 0) ((K.componentKnot i).pushoff 0 δ) = linkingIntegral (K.toFun i) (K.pushoff i δ) := rfl

/-- In a band of a framed link a component misses every other component and every non-zero
push-off of itself. -/
theorem ne_pushoff_of_band {K : FramedLink (EuclideanSpace ℝ (Fin 3)) n} {ε : ℝ}
    (h : ∀ (i j : Fin n) (s t a b : ℝ), |a| ≤ ε → |b| ≤ ε →
      K.toFun i s + a • K.framing i s = K.toFun j t + b • K.framing j t →
        i = j ∧ a = b ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    {δ : ℝ} (hδ : |δ| ≤ ε) {i j : Fin n} (hij : δ ≠ 0 ∨ i ≠ j) (s t : ℝ) :
    K.toFun i s ≠ K.toFun j t + δ • K.framing j t := fun e => by
  obtain ⟨h1, h2, -⟩ := h i j s t 0 δ (by simpa using (abs_nonneg δ).trans hδ) hδ (by simpa using e)
  exact hij.elim (fun h => h h2.symm) fun h => h h1

/-- **Invariance under framed isotopy**: for small `δ > 0` every term is the same for two
isotopic framed links. -/
theorem IsotopicB.eventually_linkingIntegral_pushoff_eq {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n} (h :
    K.IsotopicB K') :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j, linkingIntegral (K'.toFun i) (K'.pushoff j δ) = linkingIntegral (K.toFun i) (K.pushoff j δ) := by
  obtain ⟨G, hG1, hG2, rfl, rfl⟩ := h
  obtain ⟨ε, hε, hband⟩ := NormalBand.exists_pos_band_family
    (c := fun u i => (G u).toFun i) (v := fun u i => (G u).framing i) Real.two_pi_pos
    (fun i => (hG1 i).of_le ENat.LEInfty.out) (fun i => (hG2 i).of_le ENat.LEInfty.out)
    (fun u i => (G u).toLink.periodic i) (fun u i => (G u).periodic_framing i)
    (fun u _ i j s t h => (G u).toLink.injective h)
    (fun u _ i t => (G u).linearIndependent_deriv_framing i t)
  filter_upwards [Ioc_mem_nhdsGT hε] with δ hδ i j
  refine gaussLinking_eq_of_disjoint_on_uIcc (T := 2 * Real.pi)
    (c₁ := fun u s => coords3 ((G u).toFun i s))
    (c₂ := fun u t => coords3 ((G u).toFun j t + δ • (G u).framing j t))
    (coords3.contDiff.comp ((hG1 i).of_le ENat.LEInfty.out))
    (coords3.contDiff.comp (((hG1 j).of_le ENat.LEInfty.out).add
      (((hG2 j).of_le ENat.LEInfty.out).const_smul δ)))
    (fun u s => by rw [(G u).toLink.periodic i s])
    (fun u t => by rw [(G u).toLink.periodic j t, (G u).periodic_framing j t])
    (u := 1) (u' := 0) fun v hv s t e => ?_
  rw [uIcc_of_ge zero_le_one] at hv
  exact ne_pushoff_of_band (hband v hv).1 (by rw [abs_of_pos hδ.1]; exact hδ.2)
    (Or.inl hδ.1.ne') s t (coords3_injective e)

/-- Two small positive translations give the same terms, and off the diagonal the translation
zero does too. -/
theorem exists_pos_linkingIntegral_pushoff_eq (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ ε > 0, ∀ δ, 0 < δ → δ ≤ ε → ∀ i j,
      linkingIntegral (K.toFun i) (K.pushoff j δ) = linkingIntegral (K.toFun i) (K.pushoff j ε) ∧
        (i ≠ j → linkingIntegral (K.toFun i) (K.pushoff j δ) = linkingIntegral (K.toFun i) (K.toFun j)) ∧
        ∀ s t, K.toFun i s ≠ K.toFun j t + δ • K.framing j t := by
  obtain ⟨ε, hε, hband, -⟩ := K.exists_pos_band
  have hC : ∀ i, ContDiff ℝ 2 (K.toFun i) := fun i =>
    (K.toLink.contDiff i).of_le ENat.LEInfty.out
  have hV : ∀ i, ContDiff ℝ 2 (K.framing i) := fun i =>
    (K.contDiff_framing i).of_le ENat.LEInfty.out
  have key : ∀ i j a b, (∀ e ∈ uIcc a b, ∀ s t, K.toFun i s ≠ K.toFun j t + e • K.framing j t) →
      linkingIntegral (K.toFun i) (K.pushoff j a) = linkingIntegral (K.toFun i) (K.pushoff j b) := fun i j a b hne =>
    gaussLinking_eq_of_disjoint_on_uIcc (T := 2 * Real.pi)
      (c₁ := fun _ s => coords3 (K.toFun i s))
      (c₂ := fun e t => coords3 (K.toFun j t + e • K.framing j t))
      (coords3.contDiff.comp ((hC i).comp contDiff_snd))
      (coords3.contDiff.comp (((hC j).comp contDiff_snd).add
        (contDiff_fst.smul ((hV j).comp contDiff_snd))))
      (fun u s => by rw [K.toLink.periodic i s])
      (fun u t => by rw [K.toLink.periodic j t, K.periodic_framing j t])
      fun e he s t h => hne e he s t (coords3_injective h)
  refine ⟨ε, hε, fun δ h0 h1 i j => ⟨?_, fun hij => ?_, ?_⟩⟩
  · refine key i j δ ε fun e he => ?_
    rw [uIcc_of_le h1] at he
    exact ne_pushoff_of_band hband (abs_le.2 ⟨by linarith [he.1], he.2⟩)
      (Or.inl (h0.trans_le he.1).ne')
  · refine (key i j δ 0 fun e he => ?_).trans
      (congrArg (linkingIntegral (K.toFun i)) (funext fun t => by simp [pushoff]))
    rw [uIcc_of_ge h0.le] at he
    exact ne_pushoff_of_band hband (abs_le.2 ⟨by linarith [he.1], he.2.trans h1⟩) (Or.inr hij)
  · exact ne_pushoff_of_band hband (abs_le.2 ⟨by linarith, h1⟩) (Or.inl h0.ne')

/-- For small `δ > 0` the sum is `4π` times an integer. -/
theorem exists_int_framedLinking (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ w : ℤ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), K.framedLinking δ = 4 * Real.pi * w := by
  obtain ⟨ε, hε, h⟩ := K.exists_pos_linkingIntegral_pushoff_eq
  have hk : ∀ i j, ∃ k : ℤ, linkingIntegral (K.toFun i) (K.pushoff j ε) = 4 * Real.pi * k :=
      fun i j =>
    exists_int_linkingIntegral ((K.toLink.contDiff i).of_le ENat.LEInfty.out)
      (((K.toLink.contDiff j).of_le ENat.LEInfty.out).add
        (((K.contDiff_framing j).of_le ENat.LEInfty.out).const_smul ε))
      (K.toLink.periodic i)
      (fun t => by simp only [pushoff]; rw [K.toLink.periodic j t, K.periodic_framing j t])
      (h ε hε le_rfl i j).2.2
  choose k hk using hk
  refine ⟨∑ i, ∑ j, k i j, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hε] with δ hδ
  simp only [framedLinking, Int.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    (h δ hδ.1 hδ.2 i j).1.trans (hk i j)

/-- **Only the diagonal terms can differ** between framed links with isotopic underlying links. -/
theorem eventually_abs_framedLinking_sub_le {K K' : FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    (h : K.toLink.IsotopicB K'.toLink) (b : Fin n → ℝ)
    (hb : ∀ i, ∀ᶠ δ in 𝓝[>] (0 : ℝ), |linkingIntegral (K.toFun i) (K.pushoff i δ) - linkingIntegral (K'.toFun i) (K'.pushoff i δ)| ≤ b i) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), |K.framedLinking δ - K'.framedLinking δ| ≤ ∑ i, b i := by
  obtain ⟨ε, hε, hK⟩ := K.exists_pos_linkingIntegral_pushoff_eq
  obtain ⟨ε', hε', hK'⟩ := K'.exists_pos_linkingIntegral_pushoff_eq
  obtain ⟨F, hF, h0, h1⟩ := h
  filter_upwards [Ioc_mem_nhdsGT hε, Ioc_mem_nhdsGT hε', eventually_all.2 hb] with δ hδ hδ' hbδ
  have hoff : ∀ i j, i ≠ j → linkingIntegral (K.toFun i) (K.pushoff j δ) = linkingIntegral (K'.toFun i) (K'.pushoff j δ) := fun i j hij => by
    rw [(hK δ hδ.1 hδ.2 i j).2.1 hij, (hK' δ hδ'.1 hδ'.2 i j).2.1 hij]
    have := Link.IsSmoothFamily.linkingIntegral_eq hF hij 0 1
    rwa [h0, h1] at this
  have hrow : ∀ i, ∑ j, (linkingIntegral (K.toFun i) (K.pushoff j δ) - linkingIntegral (K'.toFun i) (K'.pushoff j δ)) =
      linkingIntegral (K.toFun i) (K.pushoff i δ) - linkingIntegral (K'.toFun i) (K'.pushoff i δ) := fun i =>
    Finset.sum_eq_single i (fun j _ hj => sub_eq_zero.2 (hoff i j fun e => hj e.symm)) (by simp)
  simp only [framedLinking, ← Finset.sum_sub_distrib, hrow]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hbδ i)

/-- A diagonal term is the same for components that are isotopic as framed knots. -/
theorem eventually_linkingIntegral_pushoff_self_eq {m : ℕ} {K : FramedLink (EuclideanSpace ℝ (Fin 3)) n} {K' :
    FramedLink (EuclideanSpace ℝ (Fin 3)) m}
    {i : Fin n} {i' : Fin m} (h : (K.componentKnot i).IsotopicB (K'.componentKnot i')) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), linkingIntegral (K'.toFun i') (K'.pushoff i' δ) = linkingIntegral (K.toFun i) (K.pushoff i δ) := by
  filter_upwards [h.eventually_linkingIntegral_pushoff_eq] with δ hδ
  exact hδ 0 0

end FramedLink

namespace Link

variable {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The vertical direction is transverse to a Legendrian link. -/
theorem IsLegendrian.vertical_ne_smul_deriv (hL : L.IsLegendrian) (i : Fin n) (t c : ℝ) :
    (vertical : (EuclideanSpace ℝ (Fin 3))) ≠ c • deriv (L i) t := fun e => by
  have e0 := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 0) e
  have e2 := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 2) e
  simp [vertical] at e0 e2
  rcases e0 with h | h
  · simp [h] at e2
  · rw [hL i t, h] at e2
    simp at e2

/-- A Legendrian link with the vertical field. -/
def IsLegendrian.verticalFramed (hL : L.IsLegendrian) : FramedLink (EuclideanSpace ℝ (Fin 3)) n :=
  FramedLink.withFraming L (fun _ _ => vertical) (fun _ => contDiff_const) (fun _ _ => rfl)
    hL.vertical_ne_smul_deriv

/-- With the vertical field the sum is the linking with the vertical push-off. -/
theorem IsLegendrian.framedLinking_verticalFramed (hL : L.IsLegendrian) (δ : ℝ) :
    hL.verticalFramed.framedLinking δ = L.pushoffLinking δ := rfl

end Link

end Knot

end
