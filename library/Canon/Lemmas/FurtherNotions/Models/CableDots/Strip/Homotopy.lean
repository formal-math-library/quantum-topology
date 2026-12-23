/-
Strip pictures joined by a regular homotopy of plane curves have equal maps.
-/
import Canon.Lemmas.FurtherNotions.Models.CableDots.Strip.Basic

/-!
# Regular homotopies of strip pictures

Two strip pictures are joined by strip paths, immersed plane curves which may cross one another,
whose ends stand still.  Lifted to different heights in the imaginary direction the curves do not
meet, and the vector `I` stays transverse to them, as the plane curves stay immersed.  So the two
pictures have equal maps.

## Main results

* `FoamCat.KirbyColour.totalMap_eq_of_homotopy`: the maps agree.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {m m' : Fin n → ℕ}
  {κ : Type} {comp : κ → Fin n}

/-- A cut-off that is `1` on `[η, 1 - η]` and `0` outside `[η/2, 1 - η/2]`. -/
def stripBump (η u : ℝ) : ℝ :=
  Real.smoothTransition ((u - η / 2) / (η / 2)) *
    Real.smoothTransition ((1 - η / 2 - u) / (η / 2))

/-- The height of the curve with the number `k`. -/
def stripHeight (η : ℝ) (k : ℕ) (u : ℝ) : ℝ := stripBump η u * (2 * k + 1 + u)

theorem contDiff_stripHeight (η : ℝ) (k : ℕ) : ContDiff ℝ ∞ (stripHeight η k) :=
  ((Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))).mul
    (contDiff_const.add contDiff_id)

theorem stripBump_one {η u : ℝ} (hη : 0 < η) (hu : u ∈ Icc η (1 - η)) : stripBump η u = 1 := by
  rw [stripBump,
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith [hu.1])),
    Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith [hu.2])),
    one_mul]

theorem stripHeight_zero {η u : ℝ} (hη : 0 < η) (k : ℕ) (hu : u ∉ Icc (η / 2) (1 - η / 2)) :
    stripHeight η k u = 0 := by
  rw [stripHeight, stripBump]
  rcases not_and_or.1 hu with h | h <;> rw [not_le] at h
  · rw [Real.smoothTransition.zero_of_nonpos (x := (u - η / 2) / (η / 2))
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_mul, zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x := (1 - η / 2 - u) / (η / 2))
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), mul_zero, zero_mul]

/-- Equal heights in the middle belong to one curve and one parameter. -/
theorem stripHeight_inj {η u v : ℝ} {k l : ℕ} (hη : 0 < η) (hu : u ∈ Icc η (1 - η))
    (hv : v ∈ Icc η (1 - η)) (h : stripHeight η k u = stripHeight η l v) : k = l ∧ u = v := by
  rw [stripHeight, stripHeight, stripBump_one hη hu, stripBump_one hη hv] at h
  have h1 : (k : ℝ) < l + 1 ∧ (l : ℝ) < k + 1 :=
    ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
  have e : k = l := by
    have a : k < l + 1 := by exact_mod_cast h1.1
    have c : l < k + 1 := by exact_mod_cast h1.2
    omega
  subst e
  exact ⟨rfl, by linarith⟩

/-- **Strip pictures joined by a regular homotopy have equal maps**: strip paths `p α s` for the
times `s` in `[0, 1]`, whose parameters outside `[η, 1 - η]` stand still and whose moving points
never meet the standing ones, join two strip pictures. -/
theorem totalMap_eq_of_homotopy {R : Type} [CommRing R] {N : ℕ} (A : Lasagna.Theory.{0} R N)
    (T : Knot.Tube L) [Finite κ] {r η : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hη : 0 < η)
    (p : κ → ℝ → ℝ → ℝ × ℝ) (hp : ∀ α, ContDiff ℝ ∞ fun q : ℝ × ℝ => p α q.1 q.2)
    (hpath : ∀ s ∈ Icc (0 : ℝ) 1, IsStripPath r m m' comp fun α => p α s)
    (hfix : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, u ∉ Icc η (1 - η) → ∀ s s', p α s u = p α s' u)
    (hsep : ∀ α β, ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc η (1 - η), ∀ v ∈ Icc (0 : ℝ) 1,
      v ∉ Icc η (1 - η) → comp α = comp β → p α s u ≠ p β s v)
    (h0 : IsStrip r m m' comp fun α => p α 0) (h1 : IsStrip r m m' comp fun α => p α 1)
    (D D' : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m'))
    (hb : ∀ x, (D.ball ()).toFun x = r • x) (hb' : ∀ x, (D'.ball ()).toFun x = r • x)
    (hD : D.surface.HasShape T.toSphere (stripShape comp fun α => p α 0))
    (hD' : D'.surface.HasShape T.toSphere (stripShape comp fun α => p α 1)) :
    A.totalMap D' = A.totalMap D := by
  cases nonempty_fintype κ
  let h : κ → ℝ → ℝ := fun α => stripHeight η (Fintype.equivFin κ α)
  have hh : ∀ α, ContDiff ℝ ∞ (h α) := fun α => contDiff_stripHeight _ _
  have hinner : ∀ u ∈ Icc (η / 2) (1 - η / 2), u ∈ Ioo (0 : ℝ) 1 := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hend : ∀ α (a : ℝ), a * h α 0 = 0 ∧ a * h α 1 = 0 := fun α a => by
    constructor <;> rw [show h α _ = 0 from stripHeight_zero hη _ fun hu => by
      linarith [hu.1, hu.2], mul_zero]
  -- curves with heights `H s`, moved along `P s`
  have stage : ∀ (P : κ → ℝ → ℝ → ℝ × ℝ) (a : ℝ → ℝ),
      (∀ α, ContDiff ℝ ∞ fun q : ℝ × ℝ => P α q.1 q.2) → ContDiff ℝ ∞ a →
      (∀ s ∈ Icc (0 : ℝ) 1, IsStripPath r m m' comp fun α => P α s) →
      (∀ α, ∀ u ∈ Icc (0 : ℝ) 1, u ∉ Icc (η / 2) (1 - η / 2) → ∀ s s', P α s u = P α s' u) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ α β, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, comp α = comp β →
        P α s u = P β s v → a s * h α u = a s * h β v → α = β ∧ u = v) →
      ∀ E E' : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m'),
      (∀ x, (E.ball ()).toFun x = r • x) → (∀ x, (E'.ball ()).toFun x = r • x) →
      E.surface.HasShape T.toSphere
        (Lasagna.Shape.ofCurves comp fun α => stripCurve (P α 0) fun u => a 0 * h α u) →
      E'.surface.HasShape T.toSphere
        (Lasagna.Shape.ofCurves comp fun α => stripCurve (P α 1) fun u => a 1 * h α u) →
      A.totalMap E' = A.totalMap E := by
    intro P a hP ha hPp hPf hPi E E' hE hE' hES hES'
    refine A.totalMap_eq_of_curveFamily (η := η / 2)
      (c := fun α s => stripCurve (P α s) fun u => a s * h α u) hr
      ⟨fun α => ?_, fun α s hs u hu => (hPp s hs).mem_Icc α u hu,
        fun α s hs u hu => (hPp s hs).mem_Ioo α u (hinner u hu), fun α s hs u hu => ?_,
        fun s hs α β u hu v hv hc e => hPi s hs α β u hu v hv hc (stripCurve_inj e).1
          (stripCurve_inj e).2, fun α u hu hu' s s' => ?_⟩
      (fun s hs => (hPp s hs).exists_diagram_lift T hr _ (fun α => contDiff_const.mul (hh α))
        (fun α => hend α (a s)) fun α β u hu v hv hc e =>
          hPi s hs α β u hu v hv hc (stripCurve_inj e).1 (stripCurve_inj e).2)
      E E' hE hE' hES hES'
    · exact (hP α).fst.prodMk ((Complex.ofRealCLM.contDiff.comp (hP α).snd).add
        ((Complex.ofRealCLM.contDiff.comp
          ((ha.comp contDiff_fst).mul ((hh α).comp contDiff_snd))).mul contDiff_const))
    · exact re_deriv_stripCurve_ne_zero (((hPp s hs).contDiff α).differentiable (by simp))
        ((contDiff_const.mul (hh α)).differentiable (by simp)) ((hPp s hs).deriv_ne_zero α u hu)
    · simp only [stripCurve, hPf α u hu hu' s s', h, stripHeight_zero hη _ hu', mul_zero]
  have hflat : ∀ s : ℝ, (fun α => stripCurve (p α s) fun u => (0 : ℝ) * h α u) =
      fun α => stripCurve (p α s) 0 := fun s => by
    funext α u; simp [stripCurve]
  have hout : ∀ α, ∀ u ∈ Icc (0 : ℝ) 1, u ∉ Icc (η / 2) (1 - η / 2) →
      ∀ s s', p α s u = p α s' u := fun α u hu hu' =>
    hfix α u hu fun hu'' => hu' ⟨by linarith [hu''.1], by linarith [hu''.2]⟩
  have hlift : ∀ s, s = 0 ∨ s = 1 →
      ∃ E : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m'),
        (∀ x, (E.ball ()).toFun x = r • x) ∧ E.surface.HasShape T.toSphere
          (Lasagna.Shape.ofCurves comp fun α => stripCurve (p α s) fun u => 1 * h α u) := by
    intro s hs
    have h' : IsStrip r m m' comp fun α => p α s := by rcases hs with rfl | rfl <;> assumption
    exact h'.exists_diagram_lift T hr _ (fun α => contDiff_const.mul (hh α))
      (fun α => hend α 1) fun α β u hu v hv hc e =>
        h'.injective α β u hu v hv hc (stripCurve_inj e).1
  obtain ⟨E₀, hE₀, hS₀⟩ := hlift 0 (.inl rfl)
  obtain ⟨E₁, hE₁, hS₁⟩ := hlift 1 (.inr rfl)
  have hs01 : ∀ s, s = (0 : ℝ) ∨ s = 1 → s ∈ Icc (0 : ℝ) 1 := by rintro s (rfl | rfl) <;> simp
  have up : ∀ s, (hs : s = 0 ∨ s = 1) → IsStrip r m m' comp (fun α => p α s) →
      ∀ F F' : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m'),
      (∀ x, (F.ball ()).toFun x = r • x) → (∀ x, (F'.ball ()).toFun x = r • x) →
      F.surface.HasShape T.toSphere (stripShape comp fun α => p α s) →
      F'.surface.HasShape T.toSphere
        (Lasagna.Shape.ofCurves comp fun α => stripCurve (p α s) fun u => 1 * h α u) →
      A.totalMap F' = A.totalMap F := fun s hs hstr F F' hF hF' hFS hFS' =>
    stage (fun α _ => p α s) id
      (fun α => ((hp α).comp (contDiff_const.prodMk contDiff_snd)))
      contDiff_id (fun _ _ => hpath s (hs01 s hs)) (fun _ _ _ _ _ _ => rfl)
      (fun _ _ α β u hu v hv hc e _ => hstr.injective α β u hu v hv hc e) F F' hF hF'
      (by rw [show (id 0 : ℝ) = 0 from rfl, hflat]; exact hFS) hFS'
  rw [← up 1 (.inr rfl) h1 D' E₁ hb' hE₁ hD' hS₁, ← up 0 (.inl rfl) h0 D E₀ hb hE₀ hD hS₀]
  refine stage p (fun _ => 1) hp contDiff_const hpath hout
    (fun s hs α β u hu v hv hc e e' => ?_) E₀ E₁ hE₀ hE₁ hS₀ hS₁
  simp only [one_mul] at e'
  by_cases hu' : u ∈ Icc η (1 - η) <;> by_cases hv' : v ∈ Icc η (1 - η)
  · obtain ⟨ek, euv⟩ := stripHeight_inj hη hu' hv' e'
    exact ⟨(Fintype.equivFin κ).injective (Fin.val_injective ek), euv⟩
  · exact absurd e (hsep α β s hs u hu' v hv hv' hc)
  · exact absurd e.symm (hsep β α s hs v hv' u hu hu' hc.symm)
  · rw [hfix α u hu hu' s 0, hfix β v hv hv' s 0] at e
    exact h0.injective α β u hu v hv hc e

end FoamCat.KirbyColour

end
