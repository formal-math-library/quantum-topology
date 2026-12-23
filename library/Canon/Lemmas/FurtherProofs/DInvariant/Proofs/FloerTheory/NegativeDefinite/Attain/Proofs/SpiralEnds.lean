import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Members.Frame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.GeneratorMatch
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Attain.Proofs.SpiralPush

/-!
# The ends of spirals

A generator of the cores and the meridian has its vertex on the meridian on one strand.  An end of
a spiral determines the generator, and every middle generator whose last vertex is on the climb is
such an end, of one generator at one height.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_strandData`: the strand of a
  generator.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.strandData_unique`: its vertices,
  permutation and strand.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.levelEnd_injective`: the end determines the
  generator.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_levelEnd_eq`: every crossing on the
  climb is an end.
-/

open scoped Manifold ContDiff Topology Real

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Winding

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}
  {F G : TriangleFrame S t} {a m : ℕ} {w₀ : ℝ} (hP : IsPush G a w₀) (ha : 0 < a) (hm : m ≤ a)
  {ι : Type*} [Finite ι] {cir : ι → Fin (t + 1)} {gam : ι → ℝ → ℝ} {W L c : ℝ} {σ : ℝ → ℝ}
  {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  {Mu : S → S}

omit [Finite ι] in
/-- **The strand of a generator.** -/
theorem exists_strandData (hW : 0 < W)
    (hstrand : ∀ p, ∃ η, IsStrand F.torus F.lower (cir p) (gam p 0) η W L (gam p))
    (hlines : ∀ x : ℝ × ℝ, |x.2| < W → F.torus x ∈ circleSet F.lower →
      ∃! p, ∃ j : ℤ, x.1 = gam p x.2 + j)
    (hlow : G.lower = F.lower) (htor : G.torus = fun x => F.torus (x.2 + c + σ x.1, -x.1))
    (hann : ∀ x : ℝ × ℝ, |x.1| < W → (∀ i (p : ℝ × ℝ), |p.2| < 1 → G.band i p ≠ G.torus x) ∧
      ∀ y : ℝ × ℝ, |y.1| < W ∨ y ∈ cross G.radius → G.torus x = G.torus y →
        (∃ i : ℤ, x.1 - y.1 = i) ∧ ∃ j : ℤ, x.2 - y.2 = j)
    {w : ℝ} (hw : 0 < w) (hw' : w < W ∧ w < 1 / 2)
    (x : ↥(HeegaardFloer.torus (range ∘ (hP.frame ha hm).lower) ∩
      HeegaardFloer.torus (range ∘ (hP.frame ha hm).meridianSystem))) :
    ∃ (P : Fin (t + 1) → S) (τ : Equiv.Perm (Fin (t + 1))) (p : ι),
      x.1 = SymmetricProductSpace.mk P ∧
      (∀ k, P k ∈ range ((hP.frame ha hm).lower k) ∩
        range ((hP.frame ha hm).meridianSystem (τ k))) ∧
      cir p = τ.symm (Fin.last t) ∧ P (cir p) = F.torus (gam p 0, 0) := by
  obtain ⟨P, τ, hxP, hPm⟩ := exists_vertices x
  obtain ⟨hk, hl'⟩ := hPm (τ.symm (Fin.last t))
  rw [τ.apply_symm_apply] at hl'
  obtain ⟨v, hv⟩ : ∃ v : ℝ, G.torus (0, v) = P (τ.symm (Fin.last t)) := by
    obtain ⟨z, hz⟩ := hl'
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    exact ⟨_, (meridianSystem_last_exp (hP.frame ha hm) s).symm.trans hz⟩
  rw [← hv, mem_range_frame_lower_iff hP ha hm hann hw' ⟨by linarith, le_rfl⟩, hlow, hv] at hk
  have hvF : P (τ.symm (Fin.last t)) = F.torus (v + c + σ 0, 0) := by
    rw [← hv, htor]
    simp
  obtain ⟨p, ⟨j, hj⟩, -⟩ := hlines (v + c + σ 0, 0) (by simpa using hW)
    (mem_iUnion.2 ⟨_, hvF ▸ hk⟩)
  simp only at hj
  have hPp : P (τ.symm (Fin.last t)) = F.torus (gam p 0, 0) := by
    rw [hvF, hj]
    simpa using F.torus_periodic (gam p 0, 0) j 0
  have hcir : cir p = τ.symm (Fin.last t) := by
    obtain ⟨η, hp⟩ := hstrand p
    by_contra hne
    exact disjoint_left.1 (F.lower_disjoint hne) (hp.mem 0 ⟨by linarith, hW⟩) (hPp ▸ hk)
  exact ⟨P, τ, p, hxP, hPm, hcir, hcir ▸ hPp⟩

omit [Finite ι] in
/-- **The data of a generator are its own.** -/
theorem strandData_unique (hW : 0 < W)
    (hstrand : ∀ p, ∃ η, IsStrand F.torus F.lower (cir p) (gam p 0) η W L (gam p))
    (hlines : ∀ x : ℝ × ℝ, |x.2| < W → F.torus x ∈ circleSet F.lower →
      ∃! p, ∃ j : ℤ, x.1 = gam p x.2 + j)
    {P P' : Fin (t + 1) → S} {τ τ' : Equiv.Perm (Fin (t + 1))} {p p' : ι}
    (he : SymmetricProductSpace.mk P = SymmetricProductSpace.mk P')
    (hP₁ : ∀ k, P k ∈ range ((hP.frame ha hm).lower k) ∩
      range ((hP.frame ha hm).meridianSystem (τ k)))
    (hc₁ : cir p = τ.symm (Fin.last t)) (hp₁ : P (cir p) = F.torus (gam p 0, 0))
    (hP₂ : ∀ k, P' k ∈ range ((hP.frame ha hm).lower k) ∩
      range ((hP.frame ha hm).meridianSystem (τ' k)))
    (hc₂ : cir p' = τ'.symm (Fin.last t)) (hp₂ : P' (cir p') = F.torus (gam p' 0, 0)) :
    P = P' ∧ τ = τ' ∧ p = p' := by
  obtain rfl : P = P' := HS.eq_of_mk_eq_of_subordinate (hP.frame ha hm).lower_disjoint
    (A := range ∘ (hP.frame ha hm).lower) (fun k => (hP₁ k).1) (fun k => (hP₂ k).1) he
  obtain rfl : τ = τ' := Equiv.ext fun k => by
    by_contra hne
    exact disjoint_left.1 ((hP.frame ha hm).disjoint_meridianSystem hne) (hP₁ k).2 (hP₂ k).2
  refine ⟨rfl, rfl, ?_⟩
  have e : F.torus (gam p 0, 0) = F.torus (gam p' 0, 0) := by
    rw [← hp₁, ← hp₂, hc₁, hc₂]
  obtain ⟨⟨i, hi⟩, -⟩ := F.torus_injective _ (F.longitude_mem_cross _) _
    (F.longitude_mem_cross _) e
  simp only at hi
  obtain ⟨η, hp⟩ := hstrand p
  obtain ⟨q₀, -, huniq⟩ := hlines (gam p 0, 0) (by simpa using hW)
    (mem_iUnion.2 ⟨_, hp.mem 0 ⟨by linarith, hW⟩⟩)
  exact (huniq p ⟨0, by simp⟩).trans (huniq p' ⟨i, by simp only; linarith⟩).symm

omit [Finite ι] in
/-- **The end of a spiral determines its generator.** -/
theorem levelEnd_injective [Nonempty S]
    (h : (hP.frame ha hm).IsSmall Q K circ lo hi ch q hε hε') (hWF : W ≤ F.radius)
    (hstrand : ∀ p, ∃ η, IsStrand F.torus F.lower (cir p) (gam p 0) η W L (gam p))
    (hlines : ∀ x : ℝ × ℝ, |x.2| < W → F.torus x ∈ circleSet F.lower →
      ∃! p, ∃ j : ℤ, x.1 = gam p x.2 + j)
    (hlow : G.lower = F.lower) (htor : G.torus = fun x => F.torus (x.2 + c + σ x.1, -x.1))
    (hann : ∀ x : ℝ × ℝ, |x.1| < W → (∀ i (p : ℝ × ℝ), |p.2| < 1 → G.band i p ≠ G.torus x) ∧
      ∀ y : ℝ × ℝ, |y.1| < W ∨ y ∈ cross G.radius → G.torus x = G.torus y →
        (∃ i : ℤ, x.1 - y.1 = i) ∧ ∃ j : ℤ, x.2 - y.2 = j)
    (hMu : ∀ (k : Fin (t + 1)) (i : Fin t),
      BijOn Mu (range ((hP.frame ha hm).lower k) ∩
          range ((hP.frame ha hm).meridianSystem i.castSucc))
        (range ((hP.frame ha hm).lower k) ∩
          range ((hP.frame ha hm).middleSystem hε hε' i.castSucc)))
    {w : ℝ} (hw : 0 < w) (hw' : w < W ∧ w < 1 / 2)
    {P P' : Fin (t + 1) → S} {τ τ' : Equiv.Perm (Fin (t + 1))} {p p' : ι} {θ θ' : ℝ} {j j' : ℤ}
    (hP₁ : ∀ k, P k ∈ range ((hP.frame ha hm).lower k) ∩
      range ((hP.frame ha hm).meridianSystem (τ k)))
    (hc₁ : cir p = τ.symm (Fin.last t)) (hp₁ : P (cir p) = F.torus (gam p 0, 0))
    (hθ : θ ∈ Icc (0 : ℝ) 1)
    (heq : middleHeight hε hε' (-(w * θ)) + (c + σ (-(w * θ)) - gam p (w * θ)) = j)
    (hP₂ : ∀ k, P' k ∈ range ((hP.frame ha hm).lower k) ∩
      range ((hP.frame ha hm).meridianSystem (τ' k)))
    (hc₂ : cir p' = τ'.symm (Fin.last t)) (hp₂ : P' (cir p') = F.torus (gam p' 0, 0))
    (hθ' : θ' ∈ Icc (0 : ℝ) 1)
    (heq' : middleHeight hε hε' (-(w * θ')) + (c + σ (-(w * θ')) - gam p' (w * θ')) = j')
    (he : SymmetricProductSpace.mk
        (update (Mu ∘ P) (τ.symm (Fin.last t)) (F.torus (gam p (w * θ), w * θ))) =
      SymmetricProductSpace.mk
        (update (Mu ∘ P') (τ'.symm (Fin.last t)) (F.torus (gam p' (w * θ'), w * θ')))) :
    P = P' := by
  have hq : ∀ (p : ι) (θ : ℝ) (j : ℤ), θ ∈ Icc (0 : ℝ) 1 →
      middleHeight hε hε' (-(w * θ)) + (c + σ (-(w * θ)) - gam p (w * θ)) = j →
      F.torus (gam p (w * θ), w * θ) ∈ range ((hP.frame ha hm).lower (cir p)) ∩
        range ((hP.frame ha hm).middleSystem hε hε' (Fin.last t)) := fun p θ j hθ heq =>
    (pushTurn_mem_inter hP ha hm hstrand hlow htor hann hw' hw hθ p
      (T := fun _ => c + σ (-(w * θ)) - gam p (w * θ)) rfl (by rw [spiralCurve, heq])).2
  obtain ⟨rfl, hqq, hPP⟩ := eq_of_matched_eq h hMu hP₁
    (hc₁ ▸ hq _ _ _ hθ heq) hP₂ (hc₂ ▸ hq _ _ _ hθ' heq') he
  obtain ⟨rfl, -, -⟩ := turn_injective (hε := hε) (hε' := hε') (σ := σ) (c := c) hWF hstrand
    hlines hw hw'.1 hθ hθ' (T := fun _ => c + σ (-(w * θ)) - gam p (w * θ))
    (T' := fun _ => c + σ (-(w * θ')) - gam p' (w * θ')) rfl rfl
    (by rw [spiralCurve, heq]) (by rw [spiralCurve, heq']) hqq
  refine funext fun k => ?_
  by_cases hk : k = τ.symm (Fin.last t)
  · rw [hk, ← hc₁, hp₁, hp₂]
  · exact hPP k hk

omit [Finite ι] in
/-- **Every crossing on the climb is an end.** -/
theorem exists_levelEnd_eq [Nonempty S]
    (h : (hP.frame ha hm).IsSmall Q K circ lo hi ch q hε hε')
    (hstrand : ∀ p, ∃ η, IsStrand F.torus F.lower (cir p) (gam p 0) η W L (gam p))
    (hlines : ∀ x : ℝ × ℝ, |x.2| < W → F.torus x ∈ circleSet F.lower →
      ∃! p, ∃ j : ℤ, x.1 = gam p x.2 + j)
    (hlow : G.lower = F.lower) (htor : G.torus = fun x => F.torus (x.2 + c + σ x.1, -x.1))
    (hann : ∀ x : ℝ × ℝ, |x.1| < W → (∀ i (p : ℝ × ℝ), |p.2| < 1 → G.band i p ≠ G.torus x) ∧
      ∀ y : ℝ × ℝ, |y.1| < W ∨ y ∈ cross G.radius → G.torus x = G.torus y →
        (∃ i : ℤ, x.1 - y.1 = i) ∧ ∃ j : ℤ, x.2 - y.2 = j)
    (hMu : ∀ (k : Fin (t + 1)) (i : Fin t),
      BijOn Mu (range ((hP.frame ha hm).lower k) ∩
          range ((hP.frame ha hm).meridianSystem i.castSucc))
        (range ((hP.frame ha hm).lower k) ∩
          range ((hP.frame ha hm).middleSystem hε hε' i.castSucc)))
    {w : ℝ} (hw : 0 < w) (hw' : w < W ∧ w < 1 / 2) {V : Fin (t + 1) → S}
    {ς : Equiv.Perm (Fin (t + 1))}
    (hV : ∀ k, V k ∈ range ((hP.frame ha hm).lower k) ∩
      range ((hP.frame ha hm).middleSystem hε hε' (ς k)))
    {u : ℝ} (hu : u ∈ Icc (-w) 0)
    (hVl : V (ς.symm (Fin.last t)) = G.torus (u, middleHeight hε hε' u)) :
    ∃ (P : Fin (t + 1) → S) (p : ι) (θ : ℝ) (j : ℤ),
      (∀ k, P k ∈ range ((hP.frame ha hm).lower k) ∩
        range ((hP.frame ha hm).meridianSystem (ς k))) ∧
      cir p = ς.symm (Fin.last t) ∧ P (cir p) = F.torus (gam p 0, 0) ∧
      θ ∈ Icc (0 : ℝ) 1 ∧ w * θ = -u ∧
      middleHeight hε hε' (-(w * θ)) + (c + σ (-(w * θ)) - gam p (w * θ)) = j ∧
      update (Mu ∘ P) (ς.symm (Fin.last t)) (F.torus (gam p (w * θ), w * θ)) = V := by
  have hwθ : w * (-u / w) = -u := by field_simp
  set θ := -u / w
  have hθ : θ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hu.2]) hw.le, (div_le_one hw).2 (by linarith [hu.1])⟩
  set k₁ := ς.symm (Fin.last t) with hk₁
  have hmemG : G.torus (u, middleHeight hε hε' u) ∈ range (G.lower k₁) :=
    (mem_range_frame_lower_iff hP ha hm hann hw' hu _ k₁).1 (hVl ▸ (hV k₁).1)
  obtain ⟨p, ⟨j, hj⟩, -⟩ := existsUnique_turn_of_mem (hε := hε) (hε' := hε') (σ := σ) hlines
    hlow htor hw hw'.1 hθ (by
      rw [hwθ, neg_neg]
      exact mem_iUnion.2 ⟨_, hmemG⟩)
  have hjT := hj (fun _ => c + σ (-(w * θ)) - gam p (w * θ)) rfl
  rw [spiralCurve, mul_right_inj' Real.two_pi_pos.ne'] at hjT
  have hq : V k₁ = F.torus (gam p (w * θ), w * θ) := by
    rw [hVl, hwθ, htor]
    simp only
    rw [← show F.torus (gam p (-u) + j, -u) = F.torus (gam p (-u), -u) by
      simpa using F.torus_periodic (gam p (-u), -u) j 0]
    congr 2
    simp only [hwθ, neg_neg] at hjT
    linarith
  obtain ⟨η, hp⟩ := hstrand p
  have hmem : |w * θ| < W := by rw [hwθ, abs_neg, abs_lt]; constructor <;> linarith [hu.1, hu.2]
  have hcir : cir p = k₁ := by
    by_contra hne
    exact disjoint_left.1 (F.lower_disjoint hne) (hp.mem (w * θ) (abs_lt.1 hmem))
      (hq ▸ hVl.symm ▸ hlow ▸ hmemG)
  have hp0 : F.torus (gam p 0, 0) ∈ range ((hP.frame ha hm).lower k₁) ∩
      range ((hP.frame ha hm).meridianSystem (Fin.last t)) :=
    hcir ▸ (pushTurn_mem_inter hP ha hm hstrand hlow htor hann hw' hw hθ p
      (T := fun _ => c + σ (-(w * θ)) - gam p (w * θ)) (hε := hε) (hε' := hε') rfl (by
        rw [spiralCurve, hjT])).1
  obtain ⟨P, ⟨hPm, hPp, hupd⟩, -⟩ := existsUnique_matched h hMu hV hp0
  exact ⟨P, p, θ, j, hPm, hcir, hcir.symm ▸ hPp, hθ, hwθ, hjT, hq ▸ hupd⟩

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
