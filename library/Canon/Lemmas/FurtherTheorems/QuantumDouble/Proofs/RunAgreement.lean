import Canon.FockGoncharov.DonaldsonThomas.Proofs.SystemRun

/-!
# Runs that follow the same framed local systems

Two runs of mutations that carry the coordinates of framed local systems to the coordinates of
isomorphic systems agree at every point with positive real coordinates.

## Main results

* `FurtherTheorems.QuantumDouble.eq_of_holdsGenerically`: quotients of positive polynomials.
* `FurtherTheorems.QuantumDouble.xMutationRun_eq_of_imageAt`: the two runs agree.
-/

namespace FurtherTheorems.QuantumDouble

open Cluster FockGoncharov GarsideBaxter.DonaldsonThomas MvPolynomial Surface

/-- Quotients of positive polynomials that agree generically agree at every positive point. -/
theorem eq_of_holdsGenerically {I : Type*}
    {f g : ∀ (K : Type) [Field K] [CharZero K], (I → K) → K} (hf : IsPositiveRational f)
    (hg : IsPositiveRational g) (h : HoldsGenerically fun K _ _ x => f K x = g K x) {x : I → ℝ}
    (hx : ∀ i, 0 < x i) : f ℝ x = g ℝ x := by
  obtain ⟨q₀, hq₀, h⟩ := h
  obtain ⟨q, N, D, hpos, hval⟩ := hf
  obtain ⟨q', N', D', hpos', hval'⟩ := hg
  have hzero : N * D' - N' * D = 0 := by
    by_contra hne
    obtain ⟨y, hy, hyne⟩ := exists_mem_aeval_ne_zero (mul_ne_zero hq₀ hne)
      (fun _ => Set.Ioi (0 : ℝ)) fun _ => Set.Ioi_infinite 0
    rw [map_mul, mul_ne_zero_iff] at hyne
    have h1 : f ℝ y = g ℝ y := h ℝ y (fun i => (Set.mem_Ioi.1 (hy i)).ne') hyne.1
    rw [(hval ℝ y (hpos y hy).1.ne').2.2, (hval' ℝ y (hpos' y hy).1.ne').2.2,
      div_eq_div_iff (hpos y hy).2.2.ne' (hpos' y hy).2.2.ne'] at h1
    exact hyne.2 (by rw [map_sub, map_mul, map_mul, h1, sub_self])
  have h1 := congrArg (aeval x) hzero
  rw [map_sub, map_mul, map_mul, map_zero, sub_eq_zero] at h1
  rw [(hval ℝ x (hpos x hx).1.ne').2.2, (hval' ℝ x (hpos' x hx).1.ne').2.2,
    div_eq_div_iff (hpos x hx).2.2.ne' (hpos' x hx).2.2.ne', h1]

universe u

/-- **Two runs that carry the coordinates of framed local systems to the coordinates of isomorphic
systems agree at the positive points.** -/
theorem xMutationRun_eq_of_imageAt {m : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    [T2Space M] {P : Finset M} {F E F' E' : Type*} [Fintype F] [Fintype F']
    {T : IdealTriangulation ↥((P : Set M)ᶜ) F E} {T' : IdealTriangulation ↥((P : Set M)ᶜ) F' E'}
    (hm : 0 < m) {Φ Ψ : SystemRel m P} {ks ls : List (InnerVertex T.side m)}
    {e e' : InnerVertex T'.side m → InnerVertex T.side m}
    (hΦ : HoldsGenerically fun K _ _ x =>
      ImageAt T T' Φ K x fun a => xMutationRun (mTriangulationExchange T m) ks x (e a))
    (hΨ : HoldsGenerically fun K _ _ x =>
      ImageAt T T' Ψ K x fun a => xMutationRun (mTriangulationExchange T m) ls x (e' a))
    (h : ∀ (K : Type) [Field K] (L L' L'' : FramedLocalSystem K m P),
      Φ K L L' → Ψ K L L'' → L'.IsIsomorphic L'')
    {x : InnerVertex T.side m → ℝ} (hx : ∀ i, 0 < x i) (a : InnerVertex T'.side m) :
    xMutationRun (mTriangulationExchange T m) ks x (e a) =
      xMutationRun (mTriangulationExchange T m) ls x (e' a) := by
  refine eq_of_holdsGenerically
    (isPositiveRational_run ks (mTriangulationExchange T m) (fun i _ _ _ x => x i)
      IsPositiveRational.coord (e a))
    (isPositiveRational_run ls (mTriangulationExchange T m) (fun i _ _ _ x => x i)
      IsPositiveRational.coord (e' a))
    ((hΦ.and hΨ).mono fun K _ _ y hy hyy => ?_) hx
  obtain ⟨L, hL⟩ := exists_hasInnerCoordinates (T := T) (P := P) hm hy
  obtain ⟨⟨L', hL'⟩, h1⟩ := hyy.1 L hL
  obtain ⟨⟨L'', hL''⟩, h2⟩ := hyy.2 L hL
  exact congrFun (eq_of_hasInnerCoordinates
    (hasInnerCoordinates_of_isIsomorphic hm (h1 L' hL') (h K L L' L'' hL' hL'')) (h2 L'' hL'')) a

end FurtherTheorems.QuantumDouble
