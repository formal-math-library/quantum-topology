/-
Connections whose transports agree up to conjugation and signs.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.SeparatingTrace
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Bundle

/-!
# Isomorphisms up to signs

Let the transports of two connections round all loops at a point be conjugate by one unit quaternion
up to signs.  Then conjugations by unit quaternions, one for each point, carry the first connection
to the second one.

## Main result

* `FurtherProofs.Orbifold.exists_field_of_conj`: the conjugations.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed

namespace FurtherProofs.Orbifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  {A B : Form M}

/-- Two paths to a point conjugate in the same way. -/
private theorem mul_mul_star_eq {a a' b b' g : ℍ[ℝ]} (ha : a * star a = 1)
    (hb : b' * star b' = 1) (hg : star g * g = 1)
    (h : star b' * b = g * (star a' * a) * star g ∨ star b' * b = -(g * (star a' * a) * star g))
    (q : ℍ[ℝ]) : b * g * star a * q * star (b * g * star a) =
      b' * g * star a' * q * star (b' * g * star a') := by
  have h1 : b' * (g * (star a' * a) * star g) * g * star a = b' * g * star a' := by
    calc _ = b' * g * star a' * (a * (star g * g) * star a) := by simp only [mul_assoc]
      _ = _ := by rw [hg, mul_one, ha, mul_one]
  have h2 : b = b' * (star b' * b) := by rw [← mul_assoc, hb, one_mul]
  rcases h with h | h <;> rw [h] at h2 <;> rw [h2]
  · rw [h1]
  · simp only [mul_neg, neg_mul, h1, star_neg, neg_neg]

/-- The covariant derivative of a conjugate. -/
private theorem covDeriv_conj {U f : M → ℍ[ℝ]} {y : M}
    (hU : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) U y) (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) f y)
    {i : Fin 3} (hA : star (A i y) = -A i y) (hB : star (B i y) = -B i y)
    (hd : e.deriv i U y = U y * A i y - B i y * U y) :
    covDeriv e B (fun y => U y * f y * star (U y)) i y =
      U y * covDeriv e A f i y * star (U y) := by
  have hs : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => star (U y)) y := by
    obtain ⟨L, hL⟩ := exists_clm_eq_star
    simp only [← hL]
    exact L.mdifferentiableAt.comp y hU
  have hm : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => U y * f y) y := hU.mul hf
  rw [covDeriv, covDeriv, e.deriv_fun_mul i hm hs, e.deriv_fun_mul i hU hf, e.deriv_star i hU, hd,
    Ring.lie_def, Ring.lie_def]
  simp only [star_sub, star_mul, hA, hB]
  noncomm_ring

variable [PreconnectedSpace M]

/-- **Connections whose transports are conjugate up to signs** are isomorphic up to signs. -/
theorem exists_field_of_conj (hA : IsConnection A) (hB : IsConnection B) {x : M} {g : ℍ[ℝ]}
    (hg : ‖g‖ = 1) (h : ∀ c, IsFlatPath x x c →
      (curveTransport e B c 1 = g * curveTransport e A c 1 * star g ∨
        curveTransport e B c 1 = -(g * curveTransport e A c 1 * star g))) :
    ∃ W : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ y p q, W y (p * q) = W y p * W y q) ∧
      (∀ y c, IsFlatPath x y c → ∀ q,
        W y (curveTransport e A c 1 * q * star (curveTransport e A c 1)) =
          curveTransport e B c 1 * (g * q * star g) * star (curveTransport e B c 1)) ∧
      ∀ (f : M → ℍ[ℝ]) (y : M), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f y →
        ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => W y (f y)) y ∧ ∀ i,
          covDeriv e B (fun y => W y (f y)) i y = W y (covDeriv e A f i y) := by
  have hgg := (LinearTransport.star_mul_self_of_norm_eq_one hg).1
  choose path hpath using exists_isFlatPath e x
  let u (c : ℝ → M) : ℍ[ℝ] := curveTransport e B c 1 * g * star (curveTransport e A c 1)
  have hu {y : M} {c : ℝ → M} (hc : IsFlatPath x y c) : ‖u c‖ = 1 := by
    simp [u, hg, norm_curveTransport e hc.1 hA, norm_curveTransport e hc.1 hB]
  have hwd {y : M} {c c' : ℝ → M} (hc : IsFlatPath x y c) (hc' : IsFlatPath x y c') (q : ℍ[ℝ]) :
      u c * q * star (u c) = u c' * q * star (u c') := by
    obtain ⟨w, hw, hwT⟩ := IsFlatPath.exists_trans e hc hc'.symm
    have h₁ := h w hw
    rw [(hwT A A hA hA).1, (hwT B B hB hB).1, (hc'.symm_transport e hA hA).1,
      (hc'.symm_transport e hB hB).1] at h₁
    exact mul_mul_star_eq (star_mul_curveTransport e hc.1 hA 1).2
      (star_mul_curveTransport e hc'.1 hB 1).2 hgg h₁ q
  let W (y : M) := InstantonKnot.Official.conjugation (u (path y)) (hu (hpath y))
  have hW {y : M} {c : ℝ → M} (hc : IsFlatPath x y c) (q : ℍ[ℝ]) : W y q = u c * q * star (u c) :=
    hwd (hpath y) hc q
  refine ⟨W, fun y p q => ?_, fun y c hc q => ?_, fun f y hf => ?_⟩
  · have h1 := (LinearTransport.star_mul_self_of_norm_eq_one (hu (hpath y))).1
    rw [hW (hpath y), hW (hpath y), hW (hpath y)]
    set v := u (path y)
    calc v * (p * q) * star v = v * p * (star v * v) * q * star v := by
          rw [h1, mul_one, mul_assoc v p q]
      _ = _ := by simp only [mul_assoc]
  · rw [hW hc]
    have h1 := (star_mul_curveTransport e hc.1 hA 1).1
    have h2 (q : ℍ[ℝ]) : star (curveTransport e A c 1) * (curveTransport e A c 1 * q) = q := by
      rw [← mul_assoc, h1, one_mul]
    simp only [u, star_mul, star_star, mul_assoc, h2]
  obtain ⟨G, hev, hG⟩ := exists_radialTransport e y
  set φ := extChartAt (𝓡 3) y
  have hφ : ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ φ y := contMDiffAt_extChartAt
  have hs {C : Form M} (hC : IsConnection C) :
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => G C (φ z)) y :=
    (hG C hC).1.contMDiff.contMDiffAt.comp y hφ
  have hd {C : Form M} (hC : IsConnection C) (i : Fin 3) :
      e.deriv i (fun z => G C (φ z)) y = -(C i y) := by
    rw [← (hG C hC).2.2 i]
    show mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (G C ∘ φ) y (e.toFun i y) = _
    rw [mfderiv_comp y ((hG C hC).1.differentiable (by simp) _).mdifferentiableAt
      (hφ.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    rfl
  let U (z : M) : ℍ[ℝ] := G B (φ z) * u (path y) * star (G A (φ z))
  have hU1 : U y = u (path y) := by
    show G B (φ y) * u (path y) * star (G A (φ y)) = _
    rw [(hG A hA).2.1, (hG B hB).2.1, one_mul, star_one, mul_one]
  have hmul {p q : M → ℍ[ℝ]} (hp : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p y)
      (hq : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ q y) :
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => p z * q z) y :=
    contDiff_mul.contDiffAt.comp_contMDiffAt (hp.prodMk_space hq)
  obtain ⟨L, hL⟩ := exists_clm_eq_star
  have hstar {p : M → ℍ[ℝ]} (hp : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p y) :
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => star (p z)) y := by
    simp only [← hL]
    exact L.contMDiff.contMDiffAt.comp y hp
  have hsB := hmul (hs hB) (contMDiffAt_const (c := u (path y)))
  have hU : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ U y := hmul hsB (hstar (hs hA))
  have hWU (f : M → ℍ[ℝ]) : (fun z => W z (f z)) =ᶠ[𝓝 y] fun z => U z * f z * star (U z) := by
    filter_upwards [hev] with z ⟨c, hc, hcT⟩
    obtain ⟨w, hw, hwT⟩ := IsFlatPath.exists_trans e (hpath y) hc
    have h1 : u w = U z := by
      simp only [u, U, (hwT A A hA hA).1, (hwT B B hB hB).1, hcT A hA, hcT B hB, star_mul,
        mul_assoc]
    rw [hW hw, h1]
  refine ⟨ContMDiffAt.congr_of_eventuallyEq ?_ (hWU f), fun i => ?_⟩
  · exact hmul (hmul hU hf) (hstar hU)
  have h1 : e.deriv i (fun z => W z (f z)) y = e.deriv i (fun z => U z * f z * star (U z)) y :=
    congrArg (fun D : TangentSpace (𝓡 3) y →L[ℝ] ℍ[ℝ] => D (e.toFun i y)) (hWU f).mfderiv_eq
  have h2 : covDeriv e B (fun z => W z (f z)) i y =
      covDeriv e B (fun z => U z * f z * star (U z)) i y :=
    congrArg₂ (fun p q => p + ⁅B i y, q⁆) h1 (hWU f).self_of_nhds
  have hdiff {p : M → ℍ[ℝ]} (hp : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p y) :=
    hp.mdifferentiableAt (by simp)
  have h3 : e.deriv i (fun _ => u (path y)) y = 0 := Manifold.frameDeriv_fun_const e.toFun i _ y
  rw [h2, covDeriv_conj e (A := A) (hdiff hU) (hdiff hf) (Quaternion.star_eq_neg.2 ((hA i).2 y))
    (Quaternion.star_eq_neg.2 ((hB i).2 y)) ?_, hU1, hW (hpath y)]
  rw [e.deriv_fun_mul i (hdiff hsB) (hdiff (hstar (hs hA))), e.deriv_star i (hdiff (hs hA)),
    e.deriv_fun_mul i (hdiff (hs hB)) (hdiff contMDiffAt_const), h3, hd hA, hd hB, hU1,
    (hG A hA).2.1, (hG B hB).2.1, star_neg, Quaternion.star_eq_neg.2 ((hA i).2 y)]
  simp only [neg_neg, one_mul, mul_zero, zero_add, star_one, mul_one, neg_mul, sub_eq_add_neg]

end FurtherProofs.Orbifold
