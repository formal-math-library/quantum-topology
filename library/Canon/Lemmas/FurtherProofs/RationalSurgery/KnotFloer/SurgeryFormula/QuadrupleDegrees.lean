/-
Degrees of classes of triangles in a quadruple with periodic classes in the tunnels.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandPeriodicClasses
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Stab.ModelTurns
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.ArcDegrees

/-!
# Degrees in a quadruple with periodic classes

Let the degree of a class at a point be its index less twice the multiplicity there.  When the
middle two families of a triple have periodic classes of degree zero with any turns off one index,
and the outer pair has no periodic degree, a class depends on the length of the middle arc at this
index only, and a map to the circle of non-zero degree there reads that length from the one on the
third family.  In a quadruple a pair of classes around a rectangle then leaves the fourth one,
with the sum of the degrees.

## Main results

* `KnotFloer.SurgeryFormula.exists_hasDiscArcs_of_jumps`: periodic classes from domains.
* `KnotFloer.SurgeryFormula.HasArcs.exists_spliced`: splicing with exact lengths.
* `KnotFloer.SurgeryFormula.HasArcs.degree_eq_of_meridian`: one length gives the degree.
* `KnotFloer.SurgeryFormula.HasArcs.meridian_eq`: the map to the circle reads the length.
* `KnotFloer.SurgeryFormula.HasArcs.exists_subtract`, `exists_add`: the fourth class of a rectangle.
-/

noncomputable section

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery Manifold3
open scoped Manifold Real

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Circle → S} {p : S} {x x' y v : SymmetricProductSpace S d}
  {θ θ' θ'' : SymmetricProductSpace S d}

/-- The lengths of whole turns `N`. -/
def turnLengths (N : Fin d → ℤ) : Fin d → ℝ := fun k => (N k : ℝ) * (2 * π)

/-- No turns have length zero. -/
theorem turnLengths_zero : turnLengths (0 : Fin d → ℤ) = 0 := funext fun k => by simp [turnLengths]

/-- **Periodic classes from domains**: constant jumps give arcs of whole turns. -/
theorem exists_hasDiscArcs_of_jumps (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) (hpa : p ∉ circleSet a) (hpb : p ∉ circleSet b)
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x} {μ : ℤ} {f : S → ℤ}
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ b) φ μ) (hf : IsDomain (range ∘ a) (range ∘ b) φ f)
    {N : Fin d → ℤ}
    (hja : ∀ k t, (∀ j, a k (Circle.exp t) ∉ range (b j)) → HasJump f (a k) t (N k))
    (hjb : ∀ k t, (∀ j, b k (Circle.exp t) ∉ range (a j)) → HasJump f (b k) t (-N k)) :
    HasDiscArcs a b p x x (turnLengths N) (turnLengths (-N)) (μ - 2 * f p) := by
  obtain ⟨g, sa, ea, sb, eb, -, hmult, hA, hB, hsum⟩ := exists_disc_edges ha hb φ
  have heq : ∀ w ∈ offCurves (range ∘ a) (range ∘ b), g w = f w := fun w hw => by
    obtain ⟨h₁, h₂⟩ := notMem_of_mem_offCurves hw
    refine ((hmult w (fun h => (mem_iUnion.1 h).elim h₁) (fun h => (mem_iUnion.1 h).elim h₂)
      _).1 ?_).symm
    exact (hf w hw _).2 rfl
  have hlen : ∀ {q r : Fin d → Circle → S}, IsCurveFamily q → IsCurveFamily r → Crosses r q →
      ∀ {s e : Fin d → ℝ} {M : Fin d → ℤ}, HasEdgeEnds g q (circleSet r) x x s e →
      (∀ k t, (∀ j, q k (Circle.exp t) ∉ range (r j)) → HasJump f (q k) t (M k) ∧
        ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0), g (sidePoint (q k) t ε) = f (sidePoint (q k) t ε) ∧
          g (sidePoint (q k) t (-ε)) = f (sidePoint (q k) t (-ε))) → e - s = turnLengths M := by
    intro q r hq hr hqr s e M hE hj
    funext k
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (exp_eq_of_mk_eq hq hE.finish hE.start k)
    obtain ⟨t, ht⟩ := exists_free_point hq (n := 1) (b := fun _ => r) (fun _ => hr) (fun _ => hqr) k
    obtain ⟨h₁, h₂⟩ := hj k t (ht 0)
    have h₃ : HasJump f (q k) t (crossCount t (s k) (e k)) := by
      filter_upwards [hE.jump k t (by simpa [circleSet] using ht 0), h₂] with ε hε he
      rw [← he.1, ← he.2]
      exact hε
    have hc := h₃.unique h₁
    rw [hn, DomainDetermines.crossCount_add_int_mul] at hc
    simp [turnLengths, hn, hc]
  have h1 : ea - sa = turnLengths N := hlen ha hb (Duality.crosses_symm hab) hA fun k t ht =>
    ⟨hja k t ht, (Stab.eventually_sidePoint_mem_offCurves ha hb ht).mono fun ε hε =>
      ⟨heq _ hε.1, heq _ hε.2⟩⟩
  have h2 : eb - sb = turnLengths (-N) := hlen hb ha hab hB fun k t ht =>
    ⟨hjb k t ht, (Stab.eventually_sidePoint_mem_offCurves hb ha ht).mono fun ε hε =>
      ⟨heq _ (by simpa [offCurves, curveUnion, and_comm] using hε.1),
        heq _ (by simpa [offCurves, curveUnion, and_comm] using hε.2)⟩⟩
  refine ⟨φ, μ, g, sa, ea, sb, eb, hμ, fun w h₁ h₂ => ?_, hA, hB, hsum, h1.symm, h2.symm, ?_⟩
  · exact (hmult w (fun h => (mem_iUnion.1 h).elim h₁) (fun h => (mem_iUnion.1 h).elim h₂) _).2 rfl
  · rw [heq p (by simpa [offCurves, curveUnion, circleSet] using And.intro hpa hpb)]

/-- **The constant class.** -/
theorem exists_hasDiscArcs_zero (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b) (hpa : p ∉ circleSet a) (hpb : p ∉ circleSet b)
    (hx : x ∈ torus (range ∘ a)) (hx' : x ∈ torus (range ∘ b)) :
    HasDiscArcs a b p x x 0 0 0 := by
  have hG : Isotopy.IsBandFamily (∅ : Set S) (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → S)) :=
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨φ, f, hf, hμ, hout, hja, hjb⟩ := hG.exists_periodicClass_of_bands (v := 0) (v' := 0)
    (by simp) (by simp) ha hb hab (e := fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun k _ i => i.elim0) hx hx' 0 fun _ _ => rfl
  have h0 : f p = 0 :=
    hout p (by simpa [offCurves, curveUnion, circleSet] using And.intro hpa hpb) fun i => i.elim0
  have h := exists_hasDiscArcs_of_jumps ha hb hab hpa hpb hμ hf (N := 0) hja hjb
  rw [neg_zero, turnLengths_zero, h0] at h
  simpa using h

variable {g : ℕ} (hS : Surface.IsOfType S g 0 0) (hd : 2 ≤ d ∨ (d = 1 ∧ g ≤ 1))
  (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
  (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
  (hpa : p ∉ circleSet a) (hpb : p ∉ circleSet b) (hpc : p ∉ circleSet c)
  {Δa Δb Δc A B P Q : Fin d → ℝ} {m m₁ m₂ mφ mπ : ℤ}

include ha hb hc hab hbc hac hpa hpb hpc

include hS hd in
/-- **A spliced class with exact lengths**, when the pair at the third corner has no periodic
degree. -/
theorem HasArcs.exists_spliced
    (hloop : ∀ (χ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v v) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ c) χ μ →
        IsClassMultiplicity (range ∘ a) (range ∘ c) p χ n → μ = 2 * n)
    (h : HasArcs a b c p x' θ' v Δa Δb Δc m) (hφ : HasDiscArcs a b p x x' A B mφ)
    (hπ : HasDiscArcs b c p θ θ' P Q mπ) :
    HasArcs a b c p x θ v (A + Δa) (P + Δb + B) (Δc + Q) (m + mφ + mπ) := by
  have hgr : ∀ (χ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v v) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ c) χ μ →
        IsClassMultiplicity (range ∘ a) (range ∘ c) p χ n → (0 : ℤ) - 0 = μ - 2 * n :=
    fun χ μ n h₁ h₂ => by rw [hloop χ μ n h₁ h₂]; ring
  obtain ⟨φ, α, u, sau, eau, sbu, ebu, -, -, A₁, B₁, sum₁, rfl, rfl, -⟩ := id hφ
  obtain ⟨π₀, β, w, sbw, ebw, scw, ecw, -, -, B₂, C₂, sum₂, rfl, rfl, -⟩ := id hπ
  obtain ⟨ψ, μ, f, sa, ea, sb, eb, sc, ec, -, -, -, A₃, B₃, C₃, -, rfl, rfl, rfl, -⟩ := id h
  -- the angles where the arcs follow each other
  have ea' := exp_eq_of_mk_eq ha A₁.finish A₃.start
  have eb' := exp_eq_of_mk_eq hb B₂.finish B₃.start
  have eb'' := exp_eq_of_mk_eq hb B₃.finish B₁.start
  have ec' := exp_eq_of_mk_eq hc C₃.finish C₂.start
  have hea : SymmetricProductSpace.mk
      (fun k => a k (Circle.exp ((sau + ((eau - sau) + (ea - sa))) k))) = v := by
    refine (congrArg _ (funext fun k => congrArg (a k) ?_)).trans A₃.finish
    rw [Pi.add_apply, Pi.add_apply, Pi.sub_apply, Pi.sub_apply,
      show sau k + (eau k - sau k + (ea k - sa k)) = eau k + (ea k - sa k) by ring,
      Circle.exp_add, Circle.exp_sub, ea' k, mul_div_cancel]
  have heb : SymmetricProductSpace.mk (fun k => b k (Circle.exp
      ((sbw + ((ebw - sbw) + (eb - sb) + (ebu - sbu))) k))) = x := by
    refine (congrArg _ (funext fun k => congrArg (b k) ?_)).trans B₁.finish
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [show sbw k + (ebw k - sbw k + (eb k - sb k) + (ebu k - sbu k)) =
      ebw k + (eb k - sb k) + (ebu k - sbu k) by ring, Circle.exp_add, Circle.exp_add,
      Circle.exp_sub, Circle.exp_sub, eb' k, mul_div_cancel, eb'' k, mul_div_cancel]
  have hec : SymmetricProductSpace.mk
      (fun k => c k (Circle.exp ((sc + ((ec - sc) + (ecw - scw))) k))) = θ := by
    refine (congrArg _ (funext fun k => congrArg (c k) ?_)).trans C₂.finish
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [show sc k + (ec k - sc k + (ecw k - scw k)) = ec k + (ecw k - scw k) by ring,
      Circle.exp_add, Circle.exp_sub, ec' k, mul_div_cancel]
  have hshift : ∀ {G : C(S, Circle)} {q : Circle → S} {H : ℝ → ℝ}, IsCircleLift G q H →
      ∀ {s₁ e₁ s₂ e₂ : ℝ}, Circle.exp e₁ = Circle.exp s₂ →
      H (e₁ + (e₂ - s₂)) - H e₁ = H e₂ - H s₂ := by
    intro G q H hH s₁ e₁ s₂ e₂ he
    obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 he
    obtain ⟨D, hD⟩ := hH.exists_degree
    rw [show e₁ + (e₂ - s₂) = e₂ + (l : ℝ) * (2 * π) by linarith, hl,
      IsCircleLift.add_int_mul hD, IsCircleLift.add_int_mul hD]
    ring
  obtain ⟨m', hm'⟩ := exists_hasArcs (p := p) ha hb hc hab hbc hac hS hd A₁.start hea B₂.start heb
    C₃.start hec fun G Ha Hb Hc hA hB hC => by
      have t₁ := sum₁ G Ha Hb hA hB
      have t₂ := sum₂ G Hb Hc hB hC
      have t₃ := h.sum_eq_zero ha hb hc A₃.start B₃.start C₃.start G hA hB hC
      simp only [Pi.sub_apply, add_sub_cancel] at t₃
      have k₁ : ∀ k, Ha k ((sau + ((eau - sau) + (ea - sa))) k) - Ha k (sau k) =
          (Ha k (eau k) - Ha k (sau k)) + (Ha k (ea k) - Ha k (sa k)) := fun k => by
        simp only [Pi.add_apply, Pi.sub_apply]
        rw [show sau k + (eau k - sau k + (ea k - sa k)) = eau k + (ea k - sa k) by ring,
          ← hshift (hA k) (s₁ := sau k) (ea' k)]
        ring
      have k₂ : ∀ k, Hb k ((sbw + ((ebw - sbw) + (eb - sb) + (ebu - sbu))) k) - Hb k (sbw k) =
          (Hb k (ebw k) - Hb k (sbw k)) + (Hb k (eb k) - Hb k (sb k)) +
            (Hb k (ebu k) - Hb k (sbu k)) := fun k => by
        simp only [Pi.add_apply, Pi.sub_apply]
        rw [show sbw k + (ebw k - sbw k + (eb k - sb k) + (ebu k - sbu k)) =
          ebw k + (eb k - sb k) + (ebu k - sbu k) by ring,
          ← hshift (hB k) (s₁ := sbw k) (eb' k),
          ← hshift (hB k) (s₁ := sbw k) (e₁ := ebw k + (eb k - sb k)) (s₂ := sbu k)
            (by rw [Circle.exp_add, Circle.exp_sub, eb' k, mul_div_cancel, eb'' k])]
        ring
      have k₃ : ∀ k, Hc k ((sc + ((ec - sc) + (ecw - scw))) k) - Hc k (sc k) =
          (Hc k (ec k) - Hc k (sc k)) + (Hc k (ecw k) - Hc k (scw k)) := fun k => by
        simp only [Pi.add_apply, Pi.sub_apply]
        rw [show sc k + (ec k - sc k + (ecw k - scw k)) = ec k + (ecw k - scw k) by ring,
          ← hshift (hC k) (s₁ := sc k) (ec' k)]
        ring
      simp only [k₁, k₂, k₃, Finset.sum_add_distrib]
      linarith
  simp only [add_sub_cancel_left] at hm'
  have := hm'.spliced ha hb hc hab hbc hac hpa hpb hpc hgr h hφ hπ fun k => rfl
  rwa [show m + mφ + mπ = m' by linarith]

/-- **One length gives the degree**, with periodic classes of the middle pair of any turns off
`k₀`. -/
theorem HasArcs.degree_eq_of_meridian
    (hloop : ∀ (χ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v v) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ c) χ μ →
        IsClassMultiplicity (range ∘ a) (range ∘ c) p χ n → μ = 2 * n)
    (hx : x ∈ torus (range ∘ a)) (hx' : x ∈ torus (range ∘ b)) {k₀ : Fin d}
    (hper : ∀ N : Fin d → ℤ, N k₀ = 0 → ∃ Q, HasDiscArcs b c p θ θ (turnLengths N) Q 0)
    {Δa₁ Δb₁ Δc₁ Δa₂ Δb₂ Δc₂ : Fin d → ℝ}
    (h₁ : HasArcs a b c p x θ v Δa₁ Δb₁ Δc₁ m₁) (h₂ : HasArcs a b c p x θ v Δa₂ Δb₂ Δc₂ m₂)
    (hk : Δb₁ k₀ = Δb₂ k₀) : m₁ = m₂ := by
  obtain ⟨_, _, _, _, _, sb, eb, _, _, -, -, -, -, B₁, -, -, -, rfl, -, -⟩ := id h₁
  obtain ⟨_, _, _, _, _, sb', eb', _, _, -, -, -, -, B₂, -, -, -, rfl, -, -⟩ := id h₂
  choose N hN using fun k => show ∃ N : ℤ, (eb k - sb k) - (eb' k - sb' k) = N * (2 * π) from by
    obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 (exp_eq_of_mk_eq hb B₁.finish B₂.finish k)
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (exp_eq_of_mk_eq hb B₁.start B₂.start k)
    exact ⟨i - j, by rw [hi, hj]; push_cast; ring⟩
  have hN0 : N k₀ = 0 := by
    have h := hN k₀
    simp only [Pi.sub_apply] at hk
    rw [hk, sub_self] at h
    have := h.symm
    simp only [mul_eq_zero, Int.cast_eq_zero] at this
    exact this.resolve_right (by simp [Real.pi_ne_zero])
  obtain ⟨Q, hQ⟩ := hper N hN0
  have := h₁.spliced ha hb hc hab hbc hac hpa hpb hpc (g := 0) (g' := 0)
    (fun χ μ n i₁ i₂ => by rw [hloop χ μ n i₁ i₂]; ring) h₂
    (exists_hasDiscArcs_zero ha hb hab hpa hpb hx hx') hQ fun k => by
      simp only [Pi.sub_apply, Pi.zero_apply, turnLengths]
      linarith [hN k]
  linarith

omit hab hbc hac hpa hpb hpc in
/-- **The map to the circle reads the length**: of degree zero on the first family and zero off
`k₀` on the others, non-zero at `k₀` on the second. -/
theorem HasArcs.meridian_eq {u : C(S, Circle)} {Ha Hb Hc : Fin d → ℝ → ℝ} {Db Dc : Fin d → ℤ}
    (hHa : ∀ k, IsCircleLift u (a k) (Ha k)) (hHb : ∀ k, IsCircleLift u (b k) (Hb k))
    (hHc : ∀ k, IsCircleLift u (c k) (Hc k)) (ha0 : ∀ k s, Ha k (s + 2 * π) = Ha k s)
    (hb0 : ∀ k s, Hb k (s + 2 * π) = Hb k s + Db k * (2 * π))
    (hc0 : ∀ k s, Hc k (s + 2 * π) = Hc k s + Dc k * (2 * π)) {k₀ : Fin d}
    (hb1 : ∀ k ≠ k₀, Db k = 0) (hb2 : Db k₀ ≠ 0) (hc1 : ∀ k ≠ k₀, Dc k = 0)
    {Δa₁ Δb₁ Δc₁ Δa₂ Δb₂ Δc₂ : Fin d → ℝ}
    (h₁ : HasArcs a b c p x θ v Δa₁ Δb₁ Δc₁ m₁) (h₂ : HasArcs a b c p x θ v Δa₂ Δb₂ Δc₂ m₂)
    (hk : Δc₁ k₀ = Δc₂ k₀) : Δb₁ k₀ = Δb₂ k₀ := by
  obtain ⟨_, _, _, sa, ea, sb, eb, sc, ec, -, -, -, A₁, B₁, C₁, -, rfl, rfl, rfl, -⟩ := id h₁
  obtain ⟨_, _, _, sa', ea', sb', eb', sc', ec', -, -, -, A₂, B₂, C₂, -, rfl, rfl, rfl, -⟩ :=
    id h₂
  have t₁ := h₁.sum_eq_zero ha hb hc A₁.start B₁.start C₁.start u hHa hHb hHc
  have t₂ := h₂.sum_eq_zero ha hb hc A₁.start B₁.start C₁.start u hHa hHb hHc
  have hdiff : ∀ {q : Fin d → Circle → S}, IsCurveFamily q → ∀ {H : Fin d → ℝ → ℝ}
      {D : Fin d → ℤ}, (∀ k s, H k (s + 2 * π) = H k s + D k * (2 * π)) →
      ∀ {z z' : SymmetricProductSpace S d} {s e s' e' : Fin d → ℝ},
      SymmetricProductSpace.mk (fun k => q k (Circle.exp (s k))) = z →
      SymmetricProductSpace.mk (fun k => q k (Circle.exp (e k))) = z' →
      SymmetricProductSpace.mk (fun k => q k (Circle.exp (s' k))) = z →
      SymmetricProductSpace.mk (fun k => q k (Circle.exp (e' k))) = z' → ∀ k,
      H k (s k + (e' k - s' k)) - H k (s k + (e k - s k)) =
        D k * ((e' k - s' k) - (e k - s k)) := by
    intro q hq H D hD z z' s e s' e' hs he hs' he' k
    obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 (exp_eq_of_mk_eq hq he' he k)
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (exp_eq_of_mk_eq hq hs' hs k)
    rw [show s k + (e' k - s' k) = s k + (e k - s k) + ((i - j : ℤ) : ℝ) * (2 * π) by
      rw [hi, hj]; push_cast; ring, IsCircleLift.add_int_mul (hD k), hi, hj]
    push_cast
    ring
  simp only [Pi.sub_apply] at t₁ t₂ hk ⊢
  have zA : ∀ k, Ha k (sa k + (ea' k - sa' k)) = Ha k (sa k + (ea k - sa k)) := fun k => by
    have := hdiff ha (H := Ha) (D := fun _ => 0) (fun k s => by simp [ha0]) A₁.start
      A₁.finish A₂.start A₂.finish k
    simpa [sub_eq_zero] using this
  have zB := hdiff hb hb0 B₁.start B₁.finish B₂.start B₂.finish
  have zC : ∀ k, Hc k (sc k + (ec' k - sc' k)) = Hc k (sc k + (ec k - sc k)) := fun k => by
    have := hdiff hc hc0 C₁.start C₁.finish C₂.start C₂.finish k
    rcases eq_or_ne k k₀ with rfl | hne
    · rw [← hk]
    · simpa [hc1 k hne, sub_eq_zero] using this
  simp only [zA, zC] at t₂
  have t : ∑ k, (Hb k (sb k + (eb' k - sb' k)) - Hb k (sb k + (eb k - sb k))) = 0 := by
    simp only [Finset.sum_sub_distrib] at t₁ t₂ ⊢
    linarith
  simp only [zB] at t
  rw [Finset.sum_eq_single k₀ (fun k _ hne => by simp [hb1 k hne]) (by simp), mul_eq_zero] at t
  rcases t with h | h
  · exact absurd (by exact_mod_cast h) hb2
  · linarith

variable (he : IsCurveFamily e) (hbe : Crosses b e) (hce : Crosses c e) (hae : Crosses a e)
  (hpe : p ∉ circleSet e)

include hS hd he hbe hce hae hpe in
/-- **The fourth class of a rectangle**: from a class at the last corner of a product, the product
and a class from `y`, one from `x` to `y` with the sum of the degrees. -/
theorem HasArcs.exists_subtract
    (hloop : ∀ (χ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ e)) v v) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ e) χ μ →
        IsClassMultiplicity (range ∘ a) (range ∘ e) p χ n → μ = 2 * n)
    (hx : x ∈ torus (range ∘ a)) (hx' : x ∈ torus (range ∘ b)) {k₀ : Fin d}
    (hper : ∀ N : Fin d → ℤ, N k₀ = 0 →
      HasDiscArcs b e p θ'' θ'' (turnLengths N) (turnLengths (-N)) 0)
    {Δa₂ Δb₂ Δc₂ Δa₃ Δb₃ Δc₃ Δa₄ Δb₄ Δc₄ : Fin d → ℝ} {m₃ m₄ : ℤ}
    (h₂ : HasArcs a c e p y θ' v Δa₂ Δb₂ Δc₂ m₂) (h₃ : HasArcs b c e p θ θ' θ'' Δa₃ Δb₃ Δc₃ m₃)
    (h₄ : HasArcs a b e p x θ'' v Δa₄ Δb₄ Δc₄ m₄) (hk : Δc₄ k₀ = Δc₂ k₀ - Δc₃ k₀) :
    ∃ Δa₁ Δb₁ m₁, HasArcs a b c p x θ y Δa₁ Δb₁ (Δb₃ - Δb₂) m₁ ∧ m₁ + m₂ = m₃ + m₄ := by
  obtain ⟨_, _, _, sa₂, ea₂, sb₂, eb₂, sc₂, ec₂, -, -, -, A₂, B₂, C₂, -, rfl, rfl, rfl, -⟩ :=
    id h₂
  obtain ⟨_, _, _, sa₃, ea₃, sb₃, eb₃, sc₃, ec₃, -, -, -, A₃, B₃, C₃, -, rfl, rfl, rfl, -⟩ :=
    id h₃
  obtain ⟨_, _, _, _, _, _, _, sc₄, ec₄, -, -, -, -, -, C₄, -, -, -, rfl, -⟩ := id h₄
  -- turns off `k₀` make the lengths on the last family those of the others
  choose N hN using fun k => show ∃ N : ℤ,
      (ec₄ k - sc₄ k) - ((ec₂ k - sc₂ k) - (ec₃ k - sc₃ k)) = N * (2 * π) from by
    obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 (exp_eq_of_mk_eq he C₄.finish C₃.start k)
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (exp_eq_of_mk_eq he C₄.start C₂.start k)
    obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (exp_eq_of_mk_eq he C₂.finish C₃.finish k)
    exact ⟨i - j - l, by rw [hi, hj, hl]; push_cast; ring⟩
  have hN0 : N k₀ = 0 := by
    have h := hN k₀
    simp only [Pi.sub_apply] at hk
    rw [hk, sub_self] at h
    have := h.symm
    simp only [mul_eq_zero, Int.cast_eq_zero] at this
    exact this.resolve_right (by simp [Real.pi_ne_zero])
  have h₄' := h₄.exists_spliced hS hd ha hb he hab hbe hae hpa hpb hpe hloop
    (exists_hasDiscArcs_zero ha hb hab hpa hpb hx hx') (hper N hN0)
  simp only [zero_add, add_zero] at h₄'
  have hC' : ec₄ - sc₄ + turnLengths (-N) = (ec₂ - sc₂) - (ec₃ - sc₃) := by
    funext k
    simp only [Pi.add_apply, Pi.sub_apply, turnLengths, Pi.neg_apply, Int.cast_neg]
    linarith [hN k]
  rw [hC'] at h₄'
  obtain ⟨_, _, _, sa, ea, sb, eb, sc, ec, -, -, -, A₄, B₄, C', -, eA, eB, eC, -⟩ := id h₄'
  set Δa₁ := (ea - sa) - (ea₂ - sa₂)
  set Δb₁ := (ea₃ - sa₃) + (eb - sb)
  set Δc₁ := (eb₃ - sb₃) - (eb₂ - sb₂)
  have hea : SymmetricProductSpace.mk (fun k => a k (Circle.exp ((sa + Δa₁) k))) = y := by
    refine (congrArg _ (funext fun k => congrArg (a k) ?_)).trans A₂.start
    simp only [Δa₁, Pi.add_apply, Pi.sub_apply]
    rw [show sa k + (ea k - sa k - (ea₂ k - sa₂ k)) = ea k - (ea₂ k - sa₂ k) by ring,
      Circle.exp_sub, Circle.exp_sub, exp_eq_of_mk_eq ha A₄.finish A₂.finish k, div_div_cancel]
  have heb : SymmetricProductSpace.mk (fun k => b k (Circle.exp ((sa₃ + Δb₁) k))) = x := by
    refine (congrArg _ (funext fun k => congrArg (b k) ?_)).trans B₄.finish
    simp only [Δb₁, Pi.add_apply, Pi.sub_apply]
    rw [show sa₃ k + (ea₃ k - sa₃ k + (eb k - sb k)) = ea₃ k + (eb k - sb k) by ring,
      Circle.exp_add, Circle.exp_sub, exp_eq_of_mk_eq hb A₃.finish B₄.start k, mul_div_cancel]
  have hec : SymmetricProductSpace.mk (fun k => c k (Circle.exp ((eb₂ + Δc₁) k))) = θ := by
    refine (congrArg _ (funext fun k => congrArg (c k) ?_)).trans B₃.finish
    simp only [Δc₁, Pi.add_apply, Pi.sub_apply]
    rw [show eb₂ k + (eb₃ k - sb₃ k - (eb₂ k - sb₂ k)) = sb₂ k + (eb₃ k - sb₃ k) by ring,
      Circle.exp_add, Circle.exp_sub, exp_eq_of_mk_eq hc B₂.start B₃.start k, mul_div_cancel]
  have he₂ : SymmetricProductSpace.mk (fun k => e k (Circle.exp
      ((sc₂ + (ec₂ - sc₂) - (ec₃ - sc₃)) k))) = θ'' := by
    refine (congrArg _ (funext fun k => congrArg (e k) ?_)).trans C₃.start
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [show sc₂ k + (ec₂ k - sc₂ k) - (ec₃ k - sc₃ k) = ec₂ k - (ec₃ k - sc₃ k) by ring,
      Circle.exp_sub, Circle.exp_sub, exp_eq_of_mk_eq he C₂.finish C₃.finish k, div_div_cancel]
  obtain ⟨m₁, hm₁⟩ := exists_hasArcs (p := p) ha hb hc hab hbc hac hS hd A₄.start hea A₃.start heb
    B₂.finish hec fun G Ha Hb Hc hA hB hC => by
      choose He hE using fun k => exists_isCircleLift G (c := e k) (he.continuous k)
      have t₂ := h₂.sum_eq_zero ha hc he hea B₂.start C₂.start G hA hC hE
      have t₃ := h₃.sum_eq_zero hb hc he A₃.start B₂.start he₂ G hB hC hE
      have t₄ := h₄'.sum_eq_zero ha hb he A₄.start A₃.finish C₂.start G hA hB hE
      rw [eA, eB] at t₄
      have k₁ : ∀ k, sa k + Δa₁ k + (ea₂ k - sa₂ k) = sa k + (ea k - sa k) := fun k => by
        simp only [Δa₁, Pi.sub_apply]; ring
      have k₂ : ∀ k, sb₂ k + (eb₂ k - sb₂ k) = eb₂ k ∧
          eb₂ k + Δc₁ k = sb₂ k + (eb₃ k - sb₃ k) ∧ sa₃ k + (ea₃ k - sa₃ k) = ea₃ k ∧
          sa₃ k + Δb₁ k = ea₃ k + (eb k - sb k) := fun k => by
        simp only [Δb₁, Δc₁, Pi.add_apply, Pi.sub_apply]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
      have k₃ : ∀ k, sc₂ k + (ec₂ k - sc₂ k) - (ec₃ k - sc₃ k) + (ec₃ k - sc₃ k) =
          sc₂ k + (ec₂ k - sc₂ k) ∧ sc₂ k + (ec₂ k - sc₂ k - (ec₃ k - sc₃ k)) =
          sc₂ k + (ec₂ k - sc₂ k) - (ec₃ k - sc₃ k) := fun k =>
        ⟨by ring, by ring⟩
      simp only [Pi.add_apply, Pi.sub_apply, k₁, k₂, k₃, Finset.sum_sub_distrib] at t₂ t₃ t₄ ⊢
      linarith
  simp only [add_sub_cancel_left] at hm₁
  refine ⟨_, _, m₁, hm₁, ?_⟩
  have := hm₁.rectangle ha hb hc hab hbc hac he hbe hce hae hpa hpb hpc hpe (g := 0) (g' := 0)
    (fun χ μ n i₁ i₂ => by rw [hloop χ μ n i₁ i₂]; ring) h₂ h₃ h₄'
    (fun k => by rw [eB]; simp [Δb₁]) fun k => by simp [Δc₁]
  linarith

include hS hd he hbe hce hae hpe in
/-- **The last class of a rectangle**: from a class at `y`, a class from `y` and the product one
at the last corner, with the sum of the degrees. -/
theorem HasArcs.exists_add
    (hloop₁ : ∀ (χ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) y y) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ c) χ μ →
        IsClassMultiplicity (range ∘ a) (range ∘ c) p χ n → μ = 2 * n)
    (hloop : ∀ (χ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ e)) v v) (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ e) χ μ →
        IsClassMultiplicity (range ∘ a) (range ∘ e) p χ n → μ = 2 * n)
    (hx : x ∈ torus (range ∘ a)) (hx' : x ∈ torus (range ∘ b)) {k₀ : Fin d}
    (hper : ∀ N : Fin d → ℤ, N k₀ = 0 →
      HasDiscArcs b c p θ θ (turnLengths N) (turnLengths (-N)) 0)
    {Δa₁ Δb₁ Δc₁ Δa₂ Δb₂ Δc₂ Δa₃ Δb₃ Δc₃ : Fin d → ℝ} {m₃ : ℤ}
    (h₁ : HasArcs a b c p x θ y Δa₁ Δb₁ Δc₁ m₁) (h₂ : HasArcs a c e p y θ' v Δa₂ Δb₂ Δc₂ m₂)
    (h₃ : HasArcs b c e p θ θ' θ'' Δa₃ Δb₃ Δc₃ m₃) (hk : Δc₁ k₀ = Δb₃ k₀ - Δb₂ k₀) :
    ∃ Δa₄ Δb₄ m₄, HasArcs a b e p x θ'' v Δa₄ Δb₄ (Δc₂ - Δc₃) m₄ ∧ m₁ + m₂ = m₃ + m₄ := by
  obtain ⟨_, _, _, sa₂, ea₂, sb₂, eb₂, sc₂, ec₂, -, -, -, A₂, B₂, C₂, -, rfl, rfl, rfl, -⟩ :=
    id h₂
  obtain ⟨_, _, _, sa₃, ea₃, sb₃, eb₃, sc₃, ec₃, -, -, -, A₃, B₃, C₃, -, rfl, rfl, rfl, -⟩ :=
    id h₃
  obtain ⟨_, _, _, _, _, _, _, sc₁, ec₁, -, -, -, -, -, C₁, -, -, -, rfl, -⟩ := id h₁
  -- turns off `k₀` make the lengths on the middle family those of the others
  choose N hN using fun k => show ∃ N : ℤ,
      (ec₁ k - sc₁ k) - ((eb₃ k - sb₃ k) - (eb₂ k - sb₂ k)) = N * (2 * π) from by
    obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 (exp_eq_of_mk_eq hc C₁.finish B₃.finish k)
    obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (exp_eq_of_mk_eq hc C₁.start B₂.finish k)
    obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (exp_eq_of_mk_eq hc B₂.start B₃.start k)
    exact ⟨i - j - l, by rw [hi, hj, hl]; push_cast; ring⟩
  have hN0 : N k₀ = 0 := by
    have h := hN k₀
    simp only [Pi.sub_apply] at hk
    rw [hk, sub_self] at h
    have := h.symm
    simp only [mul_eq_zero, Int.cast_eq_zero] at this
    exact this.resolve_right (by simp [Real.pi_ne_zero])
  have h₁' := h₁.exists_spliced hS hd ha hb hc hab hbc hac hpa hpb hpc hloop₁
    (exists_hasDiscArcs_zero ha hb hab hpa hpb hx hx') (hper N hN0)
  simp only [zero_add, add_zero] at h₁'
  have hC' : ec₁ - sc₁ + turnLengths (-N) = (eb₃ - sb₃) - (eb₂ - sb₂) := by
    funext k
    simp only [Pi.add_apply, Pi.sub_apply, turnLengths, Pi.neg_apply, Int.cast_neg]
    linarith [hN k]
  rw [hC'] at h₁'
  obtain ⟨_, _, _, sa, ea, sb, eb, sc, ec, -, -, -, A₁, B₁, C', -, eA, eB, eC, -⟩ := id h₁'
  set Δa₄ := (ea - sa) + (ea₂ - sa₂)
  set Δb₄ := (eb - sb) - (ea₃ - sa₃)
  set Δc₄ := (ec₂ - sc₂) - (ec₃ - sc₃)
  have hea : SymmetricProductSpace.mk (fun k => a k (Circle.exp ((sa + Δa₄) k))) = v := by
    refine (congrArg _ (funext fun k => congrArg (a k) ?_)).trans A₂.finish
    simp only [Δa₄, Pi.add_apply, Pi.sub_apply]
    rw [show sa k + (ea k - sa k + (ea₂ k - sa₂ k)) = ea k + (ea₂ k - sa₂ k) by ring,
      Circle.exp_add, Circle.exp_sub, exp_eq_of_mk_eq ha A₁.finish A₂.start k, mul_div_cancel]
  have heb : SymmetricProductSpace.mk (fun k => b k (Circle.exp ((ea₃ + Δb₄) k))) = x := by
    refine (congrArg _ (funext fun k => congrArg (b k) ?_)).trans B₁.finish
    simp only [Δb₄, Pi.add_apply, Pi.sub_apply]
    rw [show ea₃ k + (eb k - sb k - (ea₃ k - sa₃ k)) = sa₃ k + (eb k - sb k) by ring,
      Circle.exp_add, Circle.exp_sub, exp_eq_of_mk_eq hb A₃.start B₁.start k, mul_div_cancel]
  have hec : SymmetricProductSpace.mk
      (fun k => e k (Circle.exp ((sc₂ + Δc₄) k))) = θ'' := by
    refine (congrArg _ (funext fun k => congrArg (e k) ?_)).trans C₃.start
    simp only [Δc₄, Pi.add_apply, Pi.sub_apply]
    rw [show sc₂ k + (ec₂ k - sc₂ k - (ec₃ k - sc₃ k)) = ec₂ k - (ec₃ k - sc₃ k) by ring,
      Circle.exp_sub, Circle.exp_sub, exp_eq_of_mk_eq he C₂.finish C₃.finish k, div_div_cancel]
  obtain ⟨m₄, hm₄⟩ := exists_hasArcs (p := p) ha hb he hab hbe hae hS hd A₁.start hea A₃.finish heb
    C₂.start hec fun G Ha Hb He hA hB hE => by
      choose Hc hC using fun k => exists_isCircleLift G (c := c k) (hc.continuous k)
      have hstart : SymmetricProductSpace.mk (fun k => a k (Circle.exp (ea k))) = y := A₁.finish
      have hmid : SymmetricProductSpace.mk (fun k => c k (Circle.exp
          ((sb₂ + (eb₂ - sb₂)) k))) = y := by
        simp only [Pi.add_apply, Pi.sub_apply, add_sub_cancel]
        exact B₂.finish
      have he₂ : SymmetricProductSpace.mk (fun k => e k (Circle.exp
          ((sc₂ + Δc₄) k))) = θ'' := hec
      have t₂ := h₂.sum_eq_zero ha hc he hstart B₂.start C₂.start G hA hC hE
      have t₃ := h₃.sum_eq_zero hb hc he A₃.start B₂.start he₂ G hB hC hE
      have t₁ := h₁'.sum_eq_zero ha hb hc A₁.start A₃.start hmid G hA hB hC
      rw [eA, eB] at t₁
      have k₁ : ∀ k, sa k + Δa₄ k = ea k + (ea₂ k - sa₂ k) ∧ sa k + (ea k - sa k) = ea k ∧
          sa₃ k + (ea₃ k - sa₃ k) = ea₃ k ∧
          ea₃ k + Δb₄ k = sa₃ k + (eb k - sb k) ∧
          sb₂ k + (eb₂ k - sb₂ k) + (eb₃ k - sb₃ k - (eb₂ k - sb₂ k)) =
            sb₂ k + (eb₃ k - sb₃ k) ∧
          sc₂ k + Δc₄ k + (ec₃ k - sc₃ k) = sc₂ k + (ec₂ k - sc₂ k) := fun k => by
        simp only [Δa₄, Δb₄, Δc₄, Pi.add_apply, Pi.sub_apply]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
      simp only [Pi.add_apply, Pi.sub_apply, k₁, Finset.sum_sub_distrib] at t₁ t₂ t₃ ⊢
      linarith
  simp only [add_sub_cancel_left] at hm₄
  refine ⟨_, _, m₄, hm₄, ?_⟩
  have := h₁'.rectangle ha hb hc hab hbc hac he hbe hce hae hpa hpb hpc hpe (g := 0) (g' := 0)
    (fun χ μ n i₁ i₂ => by rw [hloop χ μ n i₁ i₂]; ring) h₂ h₃ hm₄
    (fun k => by rw [eB]; simp [Δb₄]) fun k => by simp
  linarith

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
