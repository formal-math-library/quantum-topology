/-
The half seams of the once-punctured torus and their deck elements.
-/
import Canon.Lemmas.FurtherTheory.HalfSeam.Loop
import Canon.Lemmas.FurtherTheory.TorusTwist.SeamSystem
import Canon.Lemmas.FurtherTheory.TorusTwist.Square

/-!
# Half seams of the once-punctured torus

In a lift of the square a loop runs from the left end of the middle segment through the upper side,
back through the left side and down again.  It is a half seam for the seam curves past the puncture,
and its deck element is a conjugate of the translation along the meridian.

## Main statements

* `FurtherTheory.TorusTwist.exists_halfSeam`: the loop.
-/

open Topology Filter Set Teichmuller.FurtherTheory
open scoped unitInterval

noncomputable section

namespace FurtherTheory.TorusTwist

variable {G E S : Type*} [Group G] [MulAction G E] [TopologicalSpace E] [TopologicalSpace S]

/-- A path in a translate of the square. -/
def squarePath [ContinuousConstSMul G E] {Q : ℝ × ℝ → E} (hQ : ContinuousOn Q squareDom) (g : G)
    (f : C(I, ℝ × ℝ)) (hf : ∀ u, f u ∈ squareDom) {x y : E} (hx : g • Q (f 0) = x)
    (hy : g • Q (f 1) = y) : Path x y where
  toFun u := g • Q (f u)
  continuous_toFun := (continuous_const_smul g).comp (hQ.comp_continuous f.continuous hf)
  source' := hx
  target' := hy

/-- A point of the square that is on no vertical side or on no horizontal one. -/
theorem mem_squareDom {s t : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1)
    (h : 0 < s ∧ s < 1 ∨ 0 < t ∧ t < 1) : (s, t) ∈ squareDom := by
  refine ⟨hs, ht, fun ⟨h1, h2⟩ => ?_⟩
  dsimp only at h1 h2
  rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rcases h1 with rfl | rfl <;> linarith
  · rcases h2 with rfl | rfl <;> linarith

/-- **The loop through four translates of the square.** -/
theorem exists_squareLoop {p : E → S} (hp : IsQuotientCoveringMap p G) {Q : ℝ × ℝ → E} {A B : G}
    (hQ : ContinuousOn Q squareDom) (hright : ∀ t ∈ Ioo (0 : ℝ) 1, Q (1, t) = A • Q (0, t))
    (htop : ∀ s ∈ Ioo (0 : ℝ) 1, Q (s, 1) = B • Q (s, 0)) {W Z : Set S}
    (hW : ∀ z ∈ squareDom, z.2 ≠ 1 / 2 → p (Q z) ∉ W)
    (hZ : ∀ z ∈ squareDom, p (Q z) ∈ Z ↔ ∃ k : ℤ, 2 * (z.1 - |z.2 - 1 / 2|) = k) :
    ∃ (a : C(Circle, S)) (m : C(ℝ, E)), (∀ s : ℝ, p (m s) = a (Circle.exp (2 * Real.pi * s))) ∧
      m 0 = Q (0, 1 / 2) ∧ m 1 = (B * A⁻¹ * B⁻¹) • Q (0, 1 / 2) ∧ (∀ z ≠ 1, a z ∉ W) ∧
      ∃! z, z ≠ 1 ∧ a z ∈ Z := by
  have := hp.toContinuousConstSMul
  have hI : ∀ u : I, (0 : ℝ) ≤ u ∧ (u : ℝ) ≤ 1 := fun u => u.2
  have hm₁ : ∀ u : I, ((u / 4, 1 / 2 + u / 2) : ℝ × ℝ) ∈ squareDom := fun u => by
    obtain ⟨h0, h1⟩ := hI u
    refine mem_squareDom ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ?_
    rcases h0.eq_or_lt with h | h
    exacts [Or.inr ⟨by linarith, by linarith⟩, Or.inl ⟨by linarith, by linarith⟩]
  have hm₂ : ∀ u : I, (((1 - u) / 4, u / 4) : ℝ × ℝ) ∈ squareDom := fun u => by
    obtain ⟨h0, h1⟩ := hI u
    refine mem_squareDom ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ?_
    rcases h0.eq_or_lt with h | h
    exacts [Or.inl ⟨by linarith, by linarith⟩, Or.inr ⟨by linarith, by linarith⟩]
  have hm₃ : ∀ u : I, ((1 - u / 4, (1 - u) / 4) : ℝ × ℝ) ∈ squareDom := fun u => by
    obtain ⟨h0, h1⟩ := hI u
    refine mem_squareDom ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ?_
    rcases h0.eq_or_lt with h | h
    exacts [Or.inr ⟨by linarith, by linarith⟩, Or.inl ⟨by linarith, by linarith⟩]
  have hm₄ : ∀ u : I, ((3 / 4 * (1 - u), 1 - u / 2) : ℝ × ℝ) ∈ squareDom := fun u => by
    obtain ⟨h0, h1⟩ := hI u
    refine mem_squareDom ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ?_
    rcases h0.eq_or_lt with h | h
    exacts [Or.inl ⟨by linarith, by linarith⟩, Or.inr ⟨by linarith, by linarith⟩]
  let γ₁ : Path (Q (0, 1 / 2)) (Q (1 / 4, 1)) :=
    squarePath hQ (1 : G) ⟨fun u => (u / 4, 1 / 2 + u / 2), by fun_prop⟩ hm₁ (by simp)
      (by norm_num)
  let γ₂ : Path (Q (1 / 4, 1)) (B • Q (0, 1 / 4)) :=
    squarePath hQ B ⟨fun u => ((1 - u) / 4, u / 4), by fun_prop⟩ hm₂
      (by rw [htop _ (by norm_num)]; simp) (by simp)
  let γ₃ : Path (B • Q (0, 1 / 4)) ((B * A⁻¹) • Q (3 / 4, 0)) :=
    squarePath hQ (B * A⁻¹) ⟨fun u => (1 - u / 4, (1 - u) / 4), by fun_prop⟩ hm₃
      (by
        have := hright (1 / 4) (by norm_num)
        simp only [ContinuousMap.coe_mk, Icc.coe_zero, zero_div, sub_zero]
        rw [this, mul_smul, inv_smul_smul]) (by norm_num)
  let γ₄ : Path ((B * A⁻¹) • Q (3 / 4, 0)) ((B * A⁻¹ * B⁻¹) • Q (0, 1 / 2)) :=
    squarePath hQ (B * A⁻¹ * B⁻¹) ⟨fun u => (3 / 4 * (1 - u), 1 - u / 2), by fun_prop⟩ hm₄
      (by
        have := htop (3 / 4) (by norm_num)
        simp only [ContinuousMap.coe_mk, Icc.coe_zero, zero_div, sub_zero, mul_one]
        rw [this, mul_smul _ B⁻¹, inv_smul_smul]) (by norm_num)
  let Γ := (γ₁.trans γ₂).trans (γ₃.trans γ₄)
  have hpg : ∀ (g : G) (e : E), p (g • e) = p e := fun g e => hp.map_smul g
  have k₁ : ∀ u : I, (0 : ℝ) < u → p (γ₁ u) ∉ W ∧ p (γ₁ u) ∉ Z := fun u hu => by
    have e : p (γ₁ u) = p (Q (u / 4, 1 / 2 + u / 2)) := hpg _ _
    rw [e]
    refine ⟨hW _ (hm₁ u) (by dsimp only; linarith), fun h => ?_⟩
    obtain ⟨k, hk⟩ := (hZ _ (hm₁ u)).1 h
    dsimp only at hk
    rw [add_sub_cancel_left, abs_of_pos (by linarith)] at hk
    have h1 : (-1 : ℝ) < k := by linarith [(hI u).2]
    have h2 : (k : ℝ) < 0 := by linarith
    have h1' : -1 < k := by exact_mod_cast h1
    have h2' : k < 0 := by exact_mod_cast h2
    omega
  have k₂ : ∀ u : I, p (γ₂ u) ∉ W ∧ p (γ₂ u) ∉ Z := fun u => by
    have e : p (γ₂ u) = p (Q ((1 - u) / 4, u / 4)) := hpg _ _
    obtain ⟨h0, h1⟩ := hI u
    rw [e]
    refine ⟨hW _ (hm₂ u) (by dsimp only; linarith), fun h => ?_⟩
    obtain ⟨k, hk⟩ := (hZ _ (hm₂ u)).1 h
    dsimp only at hk
    rw [abs_of_neg (by linarith)] at hk
    have h1 : (-1 : ℝ) < k := by linarith
    have h2 : (k : ℝ) < 0 := by linarith
    have h1' : -1 < k := by exact_mod_cast h1
    have h2' : k < 0 := by exact_mod_cast h2
    omega
  have k₃ : ∀ u : I, p (γ₃ u) ∉ W ∧ (p (γ₃ u) ∈ Z ↔ (u : ℝ) = 1 / 2) := fun u => by
    have e : p (γ₃ u) = p (Q (1 - u / 4, (1 - u) / 4)) := hpg _ _
    obtain ⟨h0, h1⟩ := hI u
    rw [e, hZ _ (hm₃ u)]
    refine ⟨hW _ (hm₃ u) (by dsimp only; linarith), ?_⟩
    dsimp only
    rw [abs_of_neg (by linarith)]
    refine ⟨fun ⟨k, hk⟩ => ?_, fun h => ⟨1, by rw [h]; norm_num⟩⟩
    have h1 : (0 : ℝ) < k := by linarith
    have h2 : (k : ℝ) < 2 := by linarith
    have h1' : 0 < k := by exact_mod_cast h1
    have h2' : k < 2 := by exact_mod_cast h2
    obtain rfl : k = 1 := by omega
    push_cast at hk
    linarith
  have k₄ : ∀ u : I, (u : ℝ) < 1 → p (γ₄ u) ∉ W ∧ p (γ₄ u) ∉ Z := fun u hu => by
    have e : p (γ₄ u) = p (Q (3 / 4 * (1 - u), 1 - u / 2)) := hpg _ _
    rw [e]
    refine ⟨hW _ (hm₄ u) (by dsimp only; linarith), fun h => ?_⟩
    obtain ⟨k, hk⟩ := (hZ _ (hm₄ u)).1 h
    dsimp only at hk
    rw [abs_of_pos (by linarith)] at hk
    have h1 : (0 : ℝ) < k := by linarith
    have h2 : (k : ℝ) < 1 := by linarith [(hI u).1]
    have h1' : 0 < k := by exact_mod_cast h1
    have h2' : k < 1 := by exact_mod_cast h2
    omega
  have key : ∀ t : I, t ≠ 0 → t ≠ 1 → p (Γ t) ∉ W ∧ (p (Γ t) ∈ Z ↔ (t : ℝ) = 5 / 8) := by
    intro t ht0 ht1
    have h0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun e => ht0 (Subtype.ext e.symm)
    have h1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun e => ht1 (Subtype.ext e)
    rw [Path.trans_apply]
    split_ifs with hle <;> rw [Path.trans_apply] <;> split_ifs with hle' <;> dsimp only at hle'
    · obtain ⟨e1, e2⟩ := k₁ ⟨2 * (2 * t), _⟩ (by dsimp only; linarith)
      exact ⟨e1, iff_of_false e2 fun h => by linarith⟩
    · obtain ⟨e1, e2⟩ := k₂ ⟨2 * (2 * t) - 1, _⟩
      exact ⟨e1, iff_of_false e2 fun h => by linarith⟩
    · obtain ⟨e1, e2⟩ := k₃ ⟨2 * (2 * t - 1), _⟩
      exact ⟨e1, e2.trans ⟨fun h => by dsimp only at h; linarith, fun h => by dsimp only; linarith⟩⟩
    · obtain ⟨e1, e2⟩ := k₄ ⟨2 * (2 * t - 1) - 1, _⟩ (by dsimp only; linarith)
      exact ⟨e1, iff_of_false e2 fun h => by linarith⟩
  let t₀ : I := ⟨5 / 8, by norm_num, by norm_num⟩
  have h0 : t₀ ≠ 0 := fun e => by have := congrArg Subtype.val e; norm_num [t₀] at this
  have h1 : t₀ ≠ 1 := fun e => by have := congrArg Subtype.val e; norm_num [t₀] at this
  have hpc : Continuous p := hp.isCoveringMap.continuous
  obtain ⟨a, ha, -, haP, haA⟩ := exists_closedCurve_of_path (P := Wᶜ)
    (A := Z) ((Γ.map hpc).cast rfl (hpg _ _).symm) h0 h1 fun t ht0 ht1 =>
      (key t ht0 ht1).imp id fun h => h.trans
        ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
  obtain ⟨m, hm0, hm1, hm⟩ := exists_line_lift hp.isCoveringMap
    (L := Γ.toContinuousMap) fun t => (ha t).symm
  exact ⟨a, m, hm, hm0.trans Γ.source, hm1.trans Γ.target, haP, haA⟩

variable {C : Type*} [MulAction G C] [SimplyConnectedSpace E] [CircularOrder C]
  {p : E → Surface.puncturedTorus} {cusp : C → Filter E}
  {T : FareySet.IdealTriangulation G p cusp (Fin 3)}
  {c : Unit → C(Circle, Surface.puncturedTorus)}

/-- **The half seams of the torus** on the two sides of the meridian, with their deck elements at
the left end of its lift. -/
theorem exists_halfSeam (T : FareySet.IdealTriangulation G p cusp (Fin 3)) {Q : ℝ × ℝ → E}
    {A B : G} {v x y w : C} (hQ : IsSquareLift p cusp Q A B v x y w)
    (hmer : ∀ z, (c () z : Circle × Circle) = (z, Circle.exp Real.pi)) {B' : G}
    (hB : B' = B ∨ B' = B⁻¹) :
    ∃ (a : C(Circle, Surface.puncturedTorus)) (m : C(ℝ, E)), IsHalfSeam c () foldedSeams a ∧
      (∀ s : ℝ, p (m s) = a (Circle.exp (2 * Real.pi * s))) ∧ m 0 = Q (0, 1 / 2) ∧
        m 1 = (B' * A⁻¹ * B'⁻¹) • Q (0, 1 / 2) := by
  have hp := T.isQuotientCoveringMap
  have hpi : Circle.exp Real.pi = Circle.exp (2 * Real.pi * (1 / 2)) := by
    rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring]
  have key : ∀ (Q' : ℝ × ℝ → E) (B' : G), ContinuousOn Q' squareDom →
      (∀ t ∈ Ioo (0 : ℝ) 1, Q' (1, t) = A • Q' (0, t)) →
      (∀ s ∈ Ioo (0 : ℝ) 1, Q' (s, 1) = B' • Q' (s, 0)) →
      (∀ z ∈ squareDom, ∃ t ∈ Icc (0 : ℝ) 1, |t - 1 / 2| = |z.2 - 1 / 2| ∧
        (p (Q' z) : Circle × Circle) = squarePoint (z.1, t)) → Q' (0, 1 / 2) = Q (0, 1 / 2) →
      ∃ (a : C(Circle, Surface.puncturedTorus)) (m : C(ℝ, E)), IsHalfSeam c () foldedSeams a ∧
        (∀ s : ℝ, p (m s) = a (Circle.exp (2 * Real.pi * s))) ∧ m 0 = Q (0, 1 / 2) ∧
          m 1 = (B' * A⁻¹ * B'⁻¹) • Q (0, 1 / 2) := by
    intro Q' B' hc hr ht hsq h0
    have hW : ∀ z ∈ squareDom, z.2 ≠ 1 / 2 → p (Q' z) ∉ range (c ()) := fun z hz hne ⟨ζ, hζ⟩ => by
      obtain ⟨t, ht, htz, e⟩ := hsq z hz
      rw [← hζ, hmer] at e
      have h := congrArg Prod.snd e
      simp only [squarePoint] at h
      rw [hpi, Surface.IdealTriangulation.circle_exp_two_pi_mul_eq_iff (by norm_num) ht] at h
      rcases h with h | h | h
      · rw [← h, sub_self, abs_zero] at htz
        exact hne (sub_eq_zero.1 (abs_eq_zero.1 htz.symm))
      · norm_num at h
      · norm_num at h
    have hZ : ∀ z ∈ squareDom, p (Q' z) ∈ foldedSeams ↔
        ∃ k : ℤ, 2 * (z.1 - |z.2 - 1 / 2|) = k := fun z hz => by
      obtain ⟨t, ht, htz, e⟩ := hsq z hz
      rw [foldedSeams, mem_ofPred_eq, e, squarePoint, fold_exp ht, ← Circle.exp_neg,
        ← Circle.exp_add, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_eq_zero_iff, htz]
      have := Real.pi_pos
      refine exists_congr fun k => ⟨fun h => mul_left_cancel₀ this.ne' (by linarith), fun h => ?_⟩
      rw [← h]
      ring
    obtain ⟨a, m, hm, hm0, hm1, haW, haZ⟩ := exists_squareLoop hp hc hr ht hW hZ
    have hd : ((0, 1 / 2) : ℝ × ℝ) ∈ squareDom := mem_squareDom (by simp) (by norm_num)
      (Or.inr (by norm_num))
    have h1 : p (Q (0, 1 / 2)) = c () 1 := Subtype.ext (by
      rw [hQ.proj _ hd, hmer, squarePoint, hpi]
      simp)
    refine ⟨a, m, ⟨?_, ?_, fun _ z hz => haW z hz, haZ⟩, hm, hm0.trans h0, by rw [hm1, h0]⟩
    · have := hm 0
      rw [hm0, h0, h1] at this
      simpa using this.symm
    · rw [← h1, ← h0, hZ _ hd]
      exact ⟨0, by simp⟩
  rcases hB with rfl | rfl
  · exact key Q B' hQ.continuousOn hQ.right hQ.top
      (fun z hz => ⟨z.2, hz.2.1, rfl, hQ.proj z hz⟩) rfl
  · have hd : ∀ z ∈ squareDom, (z.1, 1 - z.2) ∈ squareDom := fun z hz => by
      obtain ⟨h1, h2, h3⟩ := hz
      refine ⟨h1, ⟨by linarith [h2.2], by linarith [h2.1]⟩, fun ⟨h4, h5⟩ => h3 ⟨h4, ?_⟩⟩
      dsimp only at h5
      exact h5.symm.imp (fun h => by linarith) fun h => by linarith
    refine key (fun z => Q (z.1, 1 - z.2)) B⁻¹ (hQ.continuousOn.comp (by fun_prop) hd)
      (fun t ht => hQ.right _ ⟨by linarith [ht.2], by linarith [ht.1]⟩) (fun s hs => ?_)
      (fun z hz => ⟨1 - z.2, (hd z hz).2.1, ?_, hQ.proj _ (hd z hz)⟩) (by norm_num)
    · simp only [sub_self, sub_zero]
      rw [hQ.top s hs, inv_smul_smul]
    · rw [← abs_neg]
      congr 1
      ring

end FurtherTheory.TorusTwist
