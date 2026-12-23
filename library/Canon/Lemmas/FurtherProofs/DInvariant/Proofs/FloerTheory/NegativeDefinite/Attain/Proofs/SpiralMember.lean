import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.Proofs.MemberTunnel
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.MemberStrand
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.SpiralPush

/-!
# Spirals as members

A spiral triangle at a pushed frame gives what a member gives: parameters of its lower sides,
shorter than a turn, in the tunnels or off them, off the meridian system past their first ends,
the parameters of its second and third edges, and parameters beside its corners where the Chern
pairing reads a periodic domain (Ozsváth and Szabó, 2003, the absolute gradings, Section 9).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_memberData_of_pushSpiral`: the
  parameters. -/

open scoped Manifold ContDiff Topology Real ComplexConjugate

open Set Function Filter Metric HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame FloerAnalysis.Winding

open FloerAnalysis.Isotopy (IsBand cutTriangle)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}
  {F G : TriangleFrame S t} {a m : ℕ} {w₀ : ℝ} (hP : IsPush G a w₀) (ha : 0 < a) (hm : m ≤ a)
  {ι : Type*} {gam : ι → ℝ → ℝ} {W c : ℝ} {σ : ℝ → ℝ} {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}

include hP in
/-- **A spiral triangle is a member.**  The representative of the class of a spiral, with the
sides of its factors, carries the parameters of a member. -/
theorem exists_memberData_of_pushSpiral (hε3 : 3 * ε < 1)
    (hεr : ε ≤ (hP.frame ha hm).radius) {z : S}
    (hT : IsPointedTriple (hP.frame ha hm).lower (hP.frame ha hm).meridianSystem
      ((hP.frame ha hm).middleSystem hε hε') z)
    (htor : G.torus = fun x => F.torus (x.2 + c + σ x.1, -x.1))
    (hann : ∀ x : ℝ × ℝ, |x.1| < W → (∀ i (p : ℝ × ℝ), |p.2| < 1 → G.band i p ≠ G.torus x) ∧
      ∀ y : ℝ × ℝ, |y.1| < W ∨ y ∈ cross G.radius → G.torus x = G.torus y →
        (∃ i : ℤ, x.1 - y.1 = i) ∧ ∃ j : ℤ, x.2 - y.2 = j)
    {w θ L : ℝ} (hw : 0 < w) (hwW : w < W) (hw2 : w < 1 / 2) (hθ : θ ∈ Ioo (0 : ℝ) 1) (p : ι)
    {B : ℝ × ℝ → S} {T : ℝ → ℝ} (hB : IsBand B)
    (hBeq : ∀ x : ℝ × ℝ, |x.2| ≤ 1 →
      B x = F.torus (gam p (w * x.2) + x.1 / (2 * π), w * x.2))
    (hTeq : ∀ u, |u| ≤ w → T u = c + σ u - gam p (-u))
    {x v : SymmetricProductSpace S (t + 1)}
    {ψ : TriangleClass (torus (range ∘ (hP.frame ha hm).lower))
      (torus (range ∘ (hP.frame ha hm).meridianSystem))
      (torus (range ∘ (hP.frame ha hm).middleSystem hε hε')) x
      ((hP.frame ha hm).topFirst ε) v}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S (t + 1))}
    (hW : IsWhitneyTriangle (torus (range ∘ (hP.frame ha hm).lower))
      (torus (range ∘ (hP.frame ha hm).meridianSystem))
      (torus (range ∘ (hP.frame ha hm).middleSystem hε hε')) x
      ((hP.frame ha hm).topFirst ε) v u)
    (hψ : ψ = Quot.mk _ ⟨u, hW⟩) {τ : Equiv.Perm (Fin (t + 1))} {Ψ : Fin (t + 1) → ℂ → S}
    {Φ : ℂ → ℝ × ℝ} (huΨ : ∀ z, u z = SymmetricProductSpace.mk fun k => Ψ k z)
    (hlast : Ψ (τ.symm (Fin.last t)) = B ∘ Φ) (hΦc : ContinuousOn Φ (closedBall 0 1))
    (hΦ : BijOn Φ (closedBall 0 1) (cutTriangle (spiralCurve hε hε' w T) L θ))
    (hΦs : HasCutSides (spiralCurve hε hε' w T) L θ Φ)
    (hΨ : IsSpiralFactors (hP.frame ha hm) hε hε' τ Ψ) :
    ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S (t + 1)))
      (hu : IsWhitneyTriangle (torus (range ∘ (hP.frame ha hm).lower))
        (torus (range ∘ (hP.frame ha hm).meridianSystem))
        (torus (range ∘ (hP.frame ha hm).middleSystem hε hε')) x
        ((hP.frame ha hm).topFirst ε) v u)
      (vb vc : Fin (t + 1) → ℝ → ℝ) (i : Equiv.Perm (Fin (t + 1)))
      (α β φ φ' u₀ u₁ w₀ w₁ wc : Fin (t + 1) → ℝ),
      ψ = Quot.mk _ ⟨u, hu⟩ ∧
      IsBoundaryLift ((hP.frame ha hm).middleSystem hε hε') u (π / 2) π vc ∧
      IsBoundaryLift (hP.frame ha hm).meridianSystem u π (3 * π / 2) vb ∧
      (∀ k, |β k - α k| < 2 * π) ∧
      (∀ l : Fin t, ∀ r ∈ uIcc (α l.castSucc) (β l.castSucc),
        (hP.frame ha hm).lower (i l.castSucc) (Circle.exp r) ∈ G.band l '' {q | |q.2| < 1}) ∧
      (∀ l : Fin t, ∀ r ∈ uIcc (α (Fin.last t)) (β (Fin.last t)),
        (hP.frame ha hm).lower (i (Fin.last t)) (Circle.exp r) ∉
          G.band l '' {q | |q.2| < 1}) ∧
      (∀ k, ∀ r ∈ uIcc (α k) (β k), r ≠ α k → (hP.frame ha hm).lower (i k) (Circle.exp r) ∉
        circleSet (hP.frame ha hm).meridianSystem) ∧
      (∀ k, vb k π = φ' k ∧ vb k (3 * π / 2) = φ k) ∧
      ∀ k,
        (∀ r ∈ uIcc (vc k (π / 2)) (wc k),
          (hP.frame ha hm).middleSystem hε hε' k (Circle.exp r)
            ∉ circleSet (hP.frame ha hm).meridianSystem) ∧
        (∀ r ∈ uIcc (wc k) (vc k π), (hP.frame ha hm).middleSystem hε hε' k (Circle.exp r)
          ∉ circleSet (hP.frame ha hm).lower) ∧
        (∀ r ∈ uIcc (wc k) (vc k π), r ≠ vc k π →
          (hP.frame ha hm).middleSystem hε hε' k (Circle.exp r)
            ∉ circleSet (hP.frame ha hm).meridianSystem) ∧
        (hP.frame ha hm).lower (i k) (Circle.exp (α k)) =
          (hP.frame ha hm).meridianSystem k (Circle.exp (φ k)) ∧
        (hP.frame ha hm).lower (i k) (Circle.exp (β k)) =
          (hP.frame ha hm).middleSystem hε hε' k (Circle.exp (vc k (π / 2))) ∧
        (hP.frame ha hm).middleSystem hε hε' k (Circle.exp (vc k π)) =
          (hP.frame ha hm).meridianSystem k (Circle.exp (φ' k)) ∧
        (u₀ k - α k) * (u₁ k - α k) < 0 ∧ (w₀ k - β k) * (w₁ k - β k) < 0 ∧
        (∀ r ∈ uIcc (u₀ k) (u₁ k), r ≠ α k → (hP.frame ha hm).lower (i k) (Circle.exp r) ∉
          circleSet (hP.frame ha hm).meridianSystem ∪
            circleSet ((hP.frame ha hm).middleSystem hε hε')) ∧
        (∀ r ∈ uIcc (w₀ k) (w₁ k), r ≠ β k → (hP.frame ha hm).lower (i k) (Circle.exp r) ∉
          circleSet (hP.frame ha hm).meridianSystem ∪
            circleSet ((hP.frame ha hm).middleSystem hε hε')) ∧
        (0 < (wc k - vc k π) *
            (conj (velocity ((hP.frame ha hm).middleSystem hε hε' k) (Circle.exp (vc k π))) *
              velocity ((hP.frame ha hm).meridianSystem k) (Circle.exp (φ' k))).im ↔
          0 < (u₁ k - α k) *
            (conj (velocity ((hP.frame ha hm).lower (i k)) (Circle.exp (α k))) *
              velocity ((hP.frame ha hm).meridianSystem k) (Circle.exp (φ k))).im) ∧
        0 < (u₁ k - α k) * (β k - α k) ∧ 0 < (w₁ k - β k) * (β k - α k) := by
  set H := hP.frame ha hm
  obtain ⟨hΨc, hturns, htun⟩ := hΨ
  have hπ := Real.pi_pos
  have hball : ∀ s : ℝ, Complex.exp (s * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun s => by
    simp [Complex.norm_exp_ofReal_mul_I]
  have hpath : ∀ k a b, ContinuousOn (fun s : ℝ => Ψ (τ.symm k) (Complex.exp (s * Complex.I)))
      (Icc a b) := fun k a b => (hΨc _).comp (by fun_prop) fun s _ => hball s
  have hmem := fun (k : Fin (t + 1)) (s : ℝ) =>
    (hturns (τ.symm k)).mem (Complex.norm_exp_ofReal_mul_I s)
  simp only [τ.apply_symm_apply] at hmem
  have hb := Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.1.1 hT.2.2.1.2.1
  have hc := Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.2.1.1 hT.2.2.2.1.2.1
  -- the angles of the three sides
  choose a hac hae using fun k => exists_sideLift (c := H.lower (τ.symm k))
    (H.lower_isSmoothEmbedding _).isEmbedding (hpath k (-(π / 2)) (π / 2)) fun s hs =>
      (hmem k s).1 (by rw [Complex.exp_ofReal_mul_I_re]; exact Real.cos_nonneg_of_mem_Icc hs)
  choose vc hvcc hvce using fun k => exists_sideLift (c := H.middleSystem hε hε' k)
    ((hc.continuous k).isClosedEmbedding (hc.injective k)).isEmbedding (hpath k (π / 2) π)
    fun s hs => (hmem k s).2.2
      (by rw [Complex.exp_ofReal_mul_I_re]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le hs.1 (by linarith [hs.2]))
      (by rw [Complex.exp_ofReal_mul_I_im]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.1]) hs.2)
  choose vb hvbc hvbe using fun k => exists_sideLift (c := H.meridianSystem k)
    ((hb.continuous k).isClosedEmbedding (hb.injective k)).isEmbedding
    (hpath k π (3 * π / 2)) fun s hs => (hmem k s).2.1
      (by rw [Complex.exp_ofReal_mul_I_re]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hs.1]) (by linarith [hs.2]))
      (by rw [Complex.exp_ofReal_mul_I_im, ← neg_nonneg, ← Real.sin_sub_pi]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.1]) (by linarith [hs.2]))
  -- the coordinates of the band
  have htw : ∀ r v : ℝ, |r| < 1 →
      H.torus (-(w * r), v) = B (2 * π * (v + T (-(w * r))), r) := fun r v hr => by
    show G.torus (-(w * r), v) = _
    rw [htor, hBeq _ hr.le, hTeq _ (by
      rw [abs_neg, abs_mul, abs_of_pos hw]; exact mul_le_of_le_one_right hw.le hr.le),
      mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
    simp only [neg_neg]
    congr 2
    ring
  obtain ⟨hband, hinj⟩ := annulus_frame hP ha hm hann hwW
  -- the sides
  have hsides : ∀ k,
      (∀ r ∈ uIcc (a k (-(π / 2))) (a k (π / 2)), r ≠ a k (-(π / 2)) →
        H.lower (τ.symm k) (Circle.exp r) ∉ circleSet H.meridianSystem) ∧
      (∀ r ∈ uIcc (vc k (π / 2)) (vc k π), r ≠ vc k π →
        H.middleSystem hε hε' k (Circle.exp r) ∉ circleSet H.meridianSystem) ∧
      (0 < (vc k (π / 2) - vc k π) *
          (conj (velocity (H.middleSystem hε hε' k) (Circle.exp (vc k π))) *
            velocity (H.meridianSystem k) (Circle.exp (vb k π))).im ↔
        0 < (a k (π / 2) - a k (-(π / 2))) *
          (conj (velocity (H.lower (τ.symm k)) (Circle.exp (a k (-(π / 2))))) *
            velocity (H.meridianSystem k) (Circle.exp (vb k (3 * π / 2)))).im) ∧
      (∀ l : Fin t, k = l.castSucc → ∀ r ∈ uIcc (a k (-(π / 2))) (a k (π / 2)),
        H.lower (τ.symm k) (Circle.exp r) ∈ H.band l '' {q | |q.2| < 1}) ∧
      (k = Fin.last t → ∀ l : Fin t, ∀ r ∈ uIcc (a k (-(π / 2))) (a k (π / 2)),
        H.lower (τ.symm k) (Circle.exp r) ∉ H.band l '' {q | |q.2| < 1}) := fun k => by
    induction k using Fin.lastCases with
    | last =>
      obtain ⟨h1, h2, h3, h4⟩ := strand_member_sides hB hw hw2 hεr htw hband hinj hT hθ hΦc hΦ
        hΦs (hac _) (fun s hs => (hae _ s hs).trans (congrFun hlast _)) (hvcc _)
        (fun s hs => (hvce _ s hs).trans (congrFun hlast _))
        fun s hs => (hvbe _ s hs).trans (congrFun hlast _)
      exact ⟨h2, h3, h4, fun l e => absurd e.symm (Fin.castSucc_ne_last l), fun _ => h1⟩
    | cast l =>
      obtain ⟨hy, hbox, hside⟩ := htun (τ.symm l.castSucc) l (τ.apply_symm_apply _)
      obtain ⟨h1, h2, h3, h4⟩ := tunnel_member_sides hε3 hT hy hbox hside (hac _) (hae _)
        (hvcc _) (hvce _) (hvbe _)
      exact ⟨h2, h3, h4, fun l' e => by
        obtain rfl := Fin.castSucc_injective _ e
        exact h1, fun e => absurd e (Fin.castSucc_ne_last l)⟩
  -- the corners
  set α := fun k => a k (-(π / 2))
  set β := fun k => a k (π / 2)
  have hxb : ∀ k, H.lower (τ.symm k) (Circle.exp (α k)) =
      H.meridianSystem k (Circle.exp (vb k (3 * π / 2))) := fun k => by
    rw [hae k _ ⟨le_rfl, by linarith⟩, hvbe k _ ⟨by linarith, le_rfl⟩]
    congr 1
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-1, ?_⟩
    push_cast
    ring
  have hvb : ∀ k, H.lower (τ.symm k) (Circle.exp (β k)) =
      H.middleSystem hε hε' k (Circle.exp (vc k (π / 2))) := fun k => by
    rw [hae k _ ⟨by linarith, le_rfl⟩, hvce k _ ⟨le_rfl, by linarith⟩]
  have hyb : ∀ k, H.middleSystem hε hε' k (Circle.exp (vc k π)) =
      H.meridianSystem k (Circle.exp (vb k π)) := fun k => by
    rw [hvce k _ ⟨by linarith, le_rfl⟩, hvbe k _ ⟨le_rfl, by linarith⟩]
  have hlift : ∀ {e : Fin (t + 1) → Circle → S} {f : Fin (t + 1) → ℝ → ℝ} (s : ℝ),
      (∀ k, e k (Circle.exp (f k s)) = Ψ (τ.symm k) (Complex.exp (s * Complex.I))) →
      SymmetricProductSpace.mk (fun k => e k (Circle.exp (f k s))) =
        diskExtension u (Complex.exp (s * Complex.I)) := fun s he => by
    rw [diskExtension, dif_pos (hball s), huΨ]
    exact (congrArg _ (funext he)).trans
      (Transport.mk_comp_perm (fun k => Ψ k (Complex.exp (s * Complex.I))) τ.symm)
  obtain ⟨δ, hδ, hdata⟩ := ((eventually_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioi 0).and
    (exists_straddles hT τ.symm hxb hvb hyb (fun k => (hsides k).2.1)
      fun k => (hsides k).2.2.1)).exists
  refine ⟨u, hW, vb, vc, τ.symm, α, β, fun k => vb k (3 * π / 2), fun k => vb k π,
    fun k => α k - δ * (β k - α k), fun k => α k + δ * (β k - α k),
    fun k => β k - δ * (β k - α k), fun k => β k + δ * (β k - α k),
    fun k => vc k π + δ * (vc k (π / 2) - vc k π), hψ,
    ⟨hvcc, fun s hs => hlift s fun k => hvce k s hs⟩,
    ⟨hvbc, fun s hs => hlift s fun k => hvbe k s hs⟩, fun k => ?_,
    fun l => (hsides _).2.2.2.1 l rfl, (hsides _).2.2.2.2 rfl, fun k => (hsides k).1,
    fun k => ⟨rfl, rfl⟩, fun k => ?_⟩
  · refine abs_sub_lt_two_pi_of_clean (c := H.lower (τ.symm k)) ?_ (hsides k).1
    rw [hxb k]
    exact mem_iUnion.2 ⟨k, mem_range_self _⟩
  obtain ⟨c₁, c₂, c₃, s₁, s₂, d₁, d₂, e⟩ := hdata _ _ _ _ _ (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) k
  refine ⟨c₁, c₂, c₃, hxb k, hvb k, hyb k, s₁, s₂, d₁, d₂, e, ?_, ?_⟩ <;>
  · have hne : β k - α k ≠ 0 := fun e0 => by simp [e0] at s₁
    rw [add_sub_cancel_left, mul_assoc]
    exact mul_pos hδ (mul_self_pos.2 hne)

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
