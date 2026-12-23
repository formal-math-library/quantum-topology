/-
The torsion distance of knots from any of their grid presentations, and its bound by the ribbon
distance from a bound for one ribbon concordance.
-/
import Canon.Knot.RibbonDistance
import Canon.KnotFloer.TorsionOrder
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Grid.LabelledCromwell
import Canon.Lemmas.Grid.MarkedMinusHomology
import Canon.Lemmas.Grid.MinusHatInvariant
import Canon.Lemmas.Grid.PresentationExists
import Canon.Lemmas.Grid.Torsion.Module

/-!
# The torsion distance of knots

Minus grid homology over `F₂[v]` does not depend on the presentation, so the torsion order and
the torsion distance can be read off any presentations, and the distance is an ultrametric on the
knots of the sphere.  A bound for the ends of every single ribbon concordance therefore bounds
the distance by the ribbon distance.

## Main results

* `KnotFloer.torsionOrder_eq_of_presentsAt`, `KnotFloer.torsionDistance_eq_of_presentsAt`.
* `KnotFloer.torsionDistance_triangle`: the ultrametric inequality.
* `KnotFloer.max_torsionOrder_le_torsionDistance`: knots with different torsion orders.
* `KnotFloer.torsionDistance_le_ribbonDistance_of_forall`: the reduction to one concordance.
-/

open scoped Manifold

namespace KnotFloer

variable {K K' K'' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {n n' : ℕ} {G : Grid.Diagram n} {G' : Grid.Diagram n'} {c : Fin n} {c' : Fin n'}

/-- Two presentations of a knot have isomorphic minus homology over `F₂[v]`. -/
theorem nonempty_linearEquiv_of_presentsAt (h : G.PresentsAt ![c] K)
    (h' : G'.PresentsAt ![c'] K) :
    Nonempty (G.markedMinusHomology (ZMod 2) (fun _ => 1) ![c] ≃ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      G'.markedMinusHomology (ZMod 2) (fun _ => 1) ![c']) := by
  have aux : ∀ {m : ℕ} {D : Grid.Diagram m} {a : Fin m}, D.PresentsAt ![a] K →
      ∃ e : D.Component ≃ Fin 1, ∀ i, e (D.comp (![a] i)) = i := by
    intro m D a hD
    obtain ⟨L, ⟨hb, -⟩, -⟩ := hD
    exact ⟨(Equiv.ofBijective _ hb).symm, fun i => Subsingleton.elim _ _⟩
  obtain ⟨e, he⟩ := aux h
  obtain ⟨e', he'⟩ := aux h'
  have hmove := Grid.Diagram.lMoveEquiv_of_presentsAt K G G' ![c] ![c'] h h'
    (fun a => e (G.comp a)) (fun a => e' (G'.comp a))
    (fun a => Subsingleton.elim _ _) he (fun a => Subsingleton.elim _ _) he'
  obtain ⟨⟨Φ, hΦ, -⟩, -⟩ :=
    (Grid.Diagram.isMoveInvariant_minusHatEquiv (ZMod 2)).of_lMoveEquiv hmove e (fun _ => rfl) e'
      (fun _ => rfl) ![c] he ![c'] he'
      (Grid.isSignFunction_of_two_eq_zero (by decide) (fun _ => 1))
      (Grid.isSignFunction_of_two_eq_zero (by decide) (fun _ => 1))
  exact ⟨Grid.Diagram.markedLinearEquiv Φ hΦ⟩

/-- Every knot of the sphere has a presentation. -/
theorem exists_presentsAt
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (n : ℕ) (G : Grid.Diagram n) (c : Fin n), G.PresentsAt ![c] K := by
  obtain ⟨n, G, -, hG⟩ := Grid.Diagram.exists_presents_of_smooth le_rfl K
  obtain ⟨m, hm⟩ := Grid.Diagram.presents_iff_exists_presentsAt.1 hG
  refine ⟨n, G, m 0, ?_⟩
  rwa [show ![m 0] = m from funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl]

/-- The torsion order is read off any presentation. -/
theorem torsionOrder_eq_of_presentsAt (h : G.PresentsAt ![c] K) :
    torsionOrder K = Module.powTorsionOrder (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2))
      (G.markedMinusHomology (ZMod 2) (fun _ => 1) ![c]) := by
  unfold torsionOrder
  refine le_antisymm (iInf_le_of_le n (iInf_le_of_le G (iInf_le_of_le c (iInf_le _ h)))) ?_
  refine le_iInf fun m => le_iInf fun D => le_iInf fun a => le_iInf fun hD => ?_
  obtain ⟨ε⟩ := nonempty_linearEquiv_of_presentsAt h hD
  exact (Module.powTorsionOrder_congr_linearEquiv ε).le

/-- The torsion distance is read off any presentations. -/
theorem torsionDistance_eq_of_presentsAt (h : G.PresentsAt ![c] K)
    (h' : G'.PresentsAt ![c'] K') :
    torsionDistance K K' =
      Module.powRangeDistance (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2))
        (G.markedMinusHomology (ZMod 2) (fun _ => 1) ![c])
        (G'.markedMinusHomology (ZMod 2) (fun _ => 1) ![c']) := by
  unfold torsionDistance
  refine le_antisymm (iInf_le_of_le n (iInf_le_of_le G (iInf_le_of_le c (iInf_le_of_le h
    (iInf_le_of_le n' (iInf_le_of_le G' (iInf_le_of_le c' (iInf_le _ h')))))))) ?_
  refine le_iInf fun m => le_iInf fun D => le_iInf fun a => le_iInf fun hD =>
    le_iInf fun m' => le_iInf fun D' => le_iInf fun a' => le_iInf fun hD' => ?_
  obtain ⟨ε⟩ := nonempty_linearEquiv_of_presentsAt h hD
  obtain ⟨ε'⟩ := nonempty_linearEquiv_of_presentsAt h' hD'
  refine le_trans Module.powRangeDistance_triangle (max_le ?_ (le_trans
    Module.powRangeDistance_triangle (max_le le_rfl ?_)))
  · rw [Module.powRangeDistance_eq_zero_of_linearEquiv ε]
    exact zero_le
  · rw [Module.powRangeDistance_eq_zero_of_linearEquiv ε'.symm]
    exact zero_le

/-- The torsion distance of a knot from itself is zero. -/
theorem torsionDistance_self_eq_zero
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    torsionDistance K K = 0 := by
  obtain ⟨n, G, c, h⟩ := exists_presentsAt K
  rw [torsionDistance_eq_of_presentsAt h h]
  exact Module.powRangeDistance_eq_zero_of_linearEquiv (LinearEquiv.refl _ _)

/-- The torsion distance is symmetric. -/
theorem torsionDistance_comm
    (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    torsionDistance K K' = torsionDistance K' K := by
  obtain ⟨n, G, c, h⟩ := exists_presentsAt K
  obtain ⟨n', G', c', h'⟩ := exists_presentsAt K'
  rw [torsionDistance_eq_of_presentsAt h h', torsionDistance_eq_of_presentsAt h' h,
    Module.powRangeDistance_comm]

/-- **The torsion distance is an ultrametric.** -/
theorem torsionDistance_triangle
    (K K' K'' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    torsionDistance K K'' ≤ max (torsionDistance K K') (torsionDistance K' K'') := by
  obtain ⟨n, G, c, h⟩ := exists_presentsAt K
  obtain ⟨n', G', c', h'⟩ := exists_presentsAt K'
  obtain ⟨n'', G'', c'', h''⟩ := exists_presentsAt K''
  rw [torsionDistance_eq_of_presentsAt h h', torsionDistance_eq_of_presentsAt h' h'',
    torsionDistance_eq_of_presentsAt h h'']
  exact Module.powRangeDistance_triangle

/-- Knots with different torsion orders are at least as far apart as the larger of them. -/
theorem max_torsionOrder_le_torsionDistance (hne : torsionOrder K ≠ torsionOrder K') :
    max (torsionOrder K) (torsionOrder K') ≤ torsionDistance K K' := by
  obtain ⟨n, G, c, h⟩ := exists_presentsAt K
  obtain ⟨n', G', c', h'⟩ := exists_presentsAt K'
  rw [torsionOrder_eq_of_presentsAt h, torsionOrder_eq_of_presentsAt h'] at hne ⊢
  rw [torsionDistance_eq_of_presentsAt h h']
  exact Module.max_powTorsionOrder_le_powRangeDistance
    (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero 0)) hne

/-- **From one ribbon concordance to the ribbon distance.**  If the ends of every ribbon
concordance with `k` saddles are at torsion distance at most `k`, the torsion distance is
at most the ribbon distance and bounds different torsion orders. -/
theorem torsionDistance_le_ribbonDistance_of_forall
    (hstep : ∀ L L' F k, Knot.IsRibbonConcordanceWith L L' F k → torsionDistance L L' ≤ (k : ℕ))
    (K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    torsionDistance K K' ≤ Knot.ribbonDistance K K' ∧
      (torsionOrder K ≠ torsionOrder K' →
        max (torsionOrder K) (torsionOrder K') ≤ Knot.ribbonDistance K K') := by
  have hle : torsionDistance K K' ≤ Knot.ribbonDistance K K' := by
    refine le_sInf ?_
    rintro _ ⟨k, hk, rfl⟩
    induction hk with
    | refl => rw [torsionDistance_self_eq_zero]; exact zero_le
    | @tail L L' _ hL ih =>
      refine (torsionDistance_triangle K L L').trans (max_le ih ?_)
      obtain ⟨F, b, hb, hF | hF⟩ := hL
      · exact (hstep L L' F b hF).trans (by exact_mod_cast hb)
      · exact ((torsionDistance_comm L L').trans_le (hstep L' L F b hF)).trans
          (by exact_mod_cast hb)
  exact ⟨hle, fun hne => (max_torsionOrder_le_torsionDistance hne).trans hle⟩

end KnotFloer
