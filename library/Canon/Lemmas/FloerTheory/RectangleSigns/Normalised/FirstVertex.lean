/-
The sign at the first vertex of rectangles normalised at the neck.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TriangleParity
import Canon.Lemmas.FloerTheory.RectangleSigns.Normalised.FirstValues
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.ZeroMapTransport

/-!
# The sign at the first vertex

Let the orientations of two systems of rectangles be normalised at the neck for triangle
orientations that a disc at the first corner multiplies with the sign one.  A disc at the first
vertex of a long rectangle glued from two triangles is, as the disc slides towards the triangles
at a fixed height, the gluing of the first triangle with the disc and of the second.  So the sign
at the first vertex, with the rectangle written first, is the sign of exchanging the two indices.

## Main results

* `FloerTheory.RectangleSigns.eventually_firstVertexSign_eq`: the sign at the first vertex.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip stripTargets StripBorder)
open SingularInstanton FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.Signs (Patching TriangleW TriangleE IsTrianglePotential IsTriangleStaticPotential
  IsTriangleFraming IsTriangleSignSystem SignFunction incomingField sideShift sideBorder
  movedTarget triangleSpaces triangleModelMap endParity)
open scoped ENNReal Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- **Orientations of three borders bracketed and exchanged.** -/
theorem sign_append_exchange {h : ℝ} {hh : 1 / 5 ≤ h} {φ : Fin 4 → Fin d → ℝ}
    {o : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hh → ℤ}
    (ho : IsRectangleModelSign hh φ o) {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : IsRectanglePotential h φ B) {G A A' : RectangleBorder d hh}
    (hf : IsRectangleFraming ((G.append A).append A') (rectangleModelMap hh B))
    (hg : IsRectangleFraming ((A.append A').append G) (rectangleModelMap hh B)) :
    o B ((A.append A').append G) = o B ((G.append A).append A') *
      (-1) ^ ((A.append A').m * G.m + (A.append A').n * G.n) := by
  obtain ⟨h₁, e₁⟩ := relSign_append_comm (U0 := ⊤) (T0 := ⊤)
    (Q0 := boundedForms (RectangleW d hh)) (isLinearMap_top (rectangleModelMap hh B))
    (f := G) (c := A.append A') hg
  obtain ⟨-, e₂⟩ := relSign_append_assoc (U0 := ⊤) (T0 := ⊤)
    (Q0 := boundedForms (RectangleW d hh)) (isLinearMap_top (rectangleModelMap hh B)) h₁
  have u : o B (G.append (A.append A')) = o B ((G.append A).append A') := by
    rw [ho.mul_relSign B _ _ hB hf h₁]
    exact (congrArg _ e₂).trans (mul_one _)
  have v : o B ((A.append A').append G) = o B (G.append (A.append A')) *
      (-1) ^ (G.m * (A.append A').m + G.n * (A.append A').n) := by
    rw [ho.mul_relSign B _ _ hB h₁ hg]
    exact congrArg _ e₁
  rw [v, u, mul_comm G.m, mul_comm G.n]

/-- A framing of three borders with the first written last is a framing. -/
theorem isFraming_append_exchange {h : ℝ} {hh : 1 / 5 ≤ h}
    {L : RectangleW d hh →L[ℝ] RectangleE d h} {G A A' : RectangleBorder d hh}
    (hf : IsRectangleFraming ((G.append A).append A') L) :
    IsRectangleFraming ((A.append A').append G) L := by
  have c : ∀ {f g : RectangleBorder d hh}, IsRectangleFraming (g.append f) L →
      IsRectangleFraming (f.append g) L := fun hg =>
    (relSign_append_comm (U0 := ⊤) (T0 := ⊤) (Q0 := boundedForms (RectangleW d hh))
      (isLinearMap_top L) hg).1
  have as : ∀ {f g k : RectangleBorder d hh}, IsRectangleFraming (f.append (g.append k)) L →
      IsRectangleFraming ((f.append g).append k) L := fun hg =>
    (relSign_append_assoc (U0 := ⊤) (T0 := ⊤) (Q0 := boundedForms (RectangleW d hh))
      (isLinearMap_top L) hg).1
  exact as (c (as (c hf)))

/-- The parity of the index of the operator of a potential of a rectangle. -/
theorem rectangleParity_eq {h : ℝ} {hh : 1 / 5 ≤ h} {a b c e : Fin d → ℝ}
    (hφ : IsGenericEnds ![a, b, c, e]) {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : IsRectanglePotential h ![a, b, c, e] B) {f : RectangleBorder d hh}
    (hf : IsRectangleFraming f (rectangleModelMap hh B)) :
    ((f.m + f.n : ℕ) : ZMod 2) = endParity a + endParity b + endParity c + endParity e := by
  obtain ⟨hF, hI⟩ := hB.isFredholm_index hφ hh
  have hi := (banachRealisation (RectangleW d hh) (RectangleE d h)).index_eq_of_isFraming
    (banachRealisation_realises _) hF hf
  rw [hI] at hi
  have e' := congrArg (fun k : ℤ => (k : ZMod 2)) hi
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e'
  push_cast at e'
  simp only [endParity, Int.cast_sum]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := rfl
  linear_combination -e' + ((f.m : ZMod 2) - (d : ZMod 2) -
    (∑ k, ((⌊a k / π⌋ : ℤ) : ZMod 2)) - (∑ k, ((⌊b k / π⌋ : ℤ) : ZMod 2)) -
    (∑ k, ((⌊c k / π⌋ : ℤ) : ZMod 2))) * h2

/-- The forms of two triangles glued at a long neck evaluate at points of the rectangle. -/
theorem exists_pointForms_pushedPair {n₁ n₂ m₁ m₂ : ℕ} {x₁ : Fin n₁ → ℝ × ℝ}
    {x₂ : Fin n₂ → ℝ × ℝ} (hx₁ : ∀ i, x₁ i ∈ FarFloer.ContactIndependence.triangleStrip)
    (hx₂ : ∀ i, x₂ i ∈ FarFloer.ContactIndependence.triangleStrip) {T : NeckLength} {w : ℝ}
    (hw₁ : ∀ i, |(x₁ i).2| ≤ w) (hw₂ : ∀ i, |(x₂ i).2| ≤ w) (hT : 4 * w + 4 ≤ (T : ℝ))
    (l₁ : Fin n₁ → (Fin d → ℂ) →L[ℝ] ℝ) (l₂ : Fin n₂ → (Fin d → ℂ) →L[ℝ] ℝ)
    (e₁ : Fin m₁ → TriangleE d) (e₂ : Fin m₂ → TriangleE d) (M₁ : Matrix (Fin n₁) (Fin m₁) ℝ)
    (M₂ : Matrix (Fin n₂) (Fin m₂) ℝ) :
    let P := trianglePatching d T
    let f := (pushBorder P.cutE P.resW e₁ (fun i => (l₁ i).comp (pointEval (hC := isSpaced_zero)
        two_lt_four four_ne_top (x₁ i))) M₁).append
      (pushBorder P.cutE' P.resW' e₂ (fun i => (l₂ i).comp (pointEval (hC := isSpaced_zero)
        two_lt_four four_ne_top (x₂ i))) M₂)
    ∃ (xR : Fin f.n → ℝ × ℝ) (lR : Fin f.n → (Fin d → ℂ) →L[ℝ] ℝ),
      (∀ i, xR i ∈ puncturedStrip ({0, 2 * (T : ℝ)} : Finset ℝ)) ∧
        ∀ i, ∀ u, f.Q u i = lR i (rep u (xR i)) := by
  intro P f
  have hT0 : (4 : ℝ) < T := T.2
  have hmem : ∀ {x : ℝ × ℝ}, x ∈ FarFloer.ContactIndependence.triangleStrip →
      x ∈ puncturedStrip ({0} : Finset ℝ) := fun {x} hx =>
    FarFloer.Signs.mem_puncturedStrip_iff.2 ⟨hx.1, fun c hc h0 => by
      obtain rfl : c = 0 := by simpa using hc
      exact hx.2 h0⟩
  refine ⟨Fin.append (fun i => ((x₁ i).1, (x₁ i).2 + glueShift (T : ℝ) false))
    fun i => ((x₂ i).1, (x₂ i).2 + glueShift (T : ℝ) true), Fin.append l₁ l₂, fun i => ?_,
    fun i u => ?_⟩
  · refine FarFloer.Signs.mem_puncturedStrip_iff.2 ?_
    change Fin (n₁ + n₂) at i
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      refine ⟨⟨(hx₁ i).1.1, mem_univ _⟩, fun c hc h0 => ?_⟩
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h0
      simp [glueShift] at h₁ h₂
      rcases (by simpa using hc : c = 0 ∨ c = 2 * (T : ℝ)) with rfl | rfl
      · exact (hx₁ i).2 (Prod.ext h₁ h₂)
      · linarith [hw₁ i, le_abs_self (x₁ i).2, abs_nonneg (x₁ i).2]
    | right i =>
      rw [Fin.append_right]
      refine ⟨⟨(hx₂ i).1.1, mem_univ _⟩, fun c hc h0 => ?_⟩
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h0
      simp [glueShift] at h₁ h₂
      rcases (by simpa using hc : c = 0 ∨ c = 2 * (T : ℝ)) with rfl | rfl
      · linarith [hw₂ i, neg_abs_le (x₂ i).2, abs_nonneg (x₂ i).2]
      · exact (hx₂ i).2 (Prod.ext h₁ (show (x₂ i).2 = 0 by linarith))
  · change Fin (n₁ + n₂) at i
    show Fin.append
      (fun i => ((l₁ i).comp (pointEval (hC := isSpaced_zero) two_lt_four four_ne_top (x₁ i)))
        (P.resW u))
      (fun i => ((l₂ i).comp (pointEval (hC := isSpaced_zero) two_lt_four four_ne_top (x₂ i)))
        (P.resW' u)) i = _
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left, Fin.append_left, Fin.append_left, (trianglePatching_res T).1]
      exact DFunLike.congr_fun (evalForms_cutPatching (isNeckCut_self T) (hmem (hx₁ i))
        (show (x₁ i).2 + glueShift (T : ℝ) false ∈ clearSide (T : ℝ) T false by
          simp [clearSide, glueShift]
          linarith [hw₁ i, le_abs_self (x₁ i).2, abs_nonneg (x₁ i).2]) (l₁ i)) u
    | right i =>
      rw [Fin.append_right, Fin.append_right, Fin.append_right, (trianglePatching_res T).2]
      exact DFunLike.congr_fun (evalForms_cutPatching (isNeckCut_self T) (hmem (hx₂ i))
        (show (x₂ i).2 + glueShift (T : ℝ) true ∈ clearSide (T : ℝ) T true by
          simp [clearSide, glueShift]
          linarith [hw₂ i, neg_abs_le (x₂ i).2, abs_nonneg (x₂ i).2]) (l₂ i)) u

/-- The signs of reordering at the first vertex multiply to the sign of exchanging the indices. -/
theorem combine_parities {σ' σ z κ : ℤ} {M N gm gn : ℕ}
    (h : σ' * (-1) ^ (M * gm + N * gn) * ((-1) ^ (M * (gm + gn)) * (σ * z)) = κ)
    (hz : σ' * σ * z = (-1) ^ (gm * (M + N))) :
    κ = (-1) ^ (((M + N : ℕ) : ZMod 2) * ((gm + gn : ℕ) : ZMod 2)).val := by
  rw [← Nat.cast_mul, ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two, ← h]
  calc σ' * (-1) ^ (M * gm + N * gn) * ((-1) ^ (M * (gm + gn)) * (σ * z)) =
      (-1) ^ (M * gm + N * gn) * (-1) ^ (M * (gm + gn)) * (σ' * σ * z) := by ring
    _ = (-1) ^ ((M + N) * (gm + gn)) := by
      rw [hz, ← pow_add, ← pow_add, show M * gm + N * gn + M * (gm + gn) + gm * (M + N) =
        2 * (M * gm) + (M + N) * (gm + gn) by ring, pow_add, pow_mul, neg_one_sq, one_pow,
        one_mul]

variable {a' a b m c e : Fin d → ℝ} {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {τ : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn sgn' : ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ}

/-- **The first vertex.**  At long necks every sign of gluing a disc at the first vertex between
systems with the sign one at the neck is that of exchanging the indices of rectangle and disc. -/
theorem eventually_firstVertexSign_eq (hτ : IsTriangleSignSystem s τ)
    (ha' : IsGeneric a') (ha : IsGeneric a) (hb : IsGeneric b) (hm : IsGeneric m)
    (hc : IsGeneric c) (he : IsGeneric e) (hR' : IsRectangleSignSystem ![a', b, c, e] sgn')
    (hn : IsNeckSign a b m c e (τ a b m) (τ m c e)
      (fun T => sgn (2 * (T : ℝ)) (neckHeight_le T)) fun _ => 1)
    (hn' : IsNeckSign a' b m c e (τ a' b m) (τ m c e)
      (fun T => sgn' (2 * (T : ℝ)) (neckHeight_le T)) fun _ => 1) :
    ∀ᶠ T : NeckLength in atTop, ∀ κ, IsVertexSign (-1) (neckHeight_le T) ![a, b, c, e]
      ![a', b, c, e] a' a (s a' a) (sgn (2 * (T : ℝ)) (neckHeight_le T))
      (sgn' (2 * (T : ℝ)) (neckHeight_le T)) κ →
      κ = (-1) ^ ((endParity a + endParity b + endParity c + endParity e) *
        (endParity a' + endParity a)).val := by
  obtain ⟨R₁, S₁, hS₁, k₁⟩ := FarFloer.Signs.exists_static_trianglePotential a b m
  obtain ⟨R₂, S₂, hS₂, k₂⟩ := FarFloer.Signs.exists_static_trianglePotential m c e
  obtain ⟨D, hD, kD⟩ := exists_static_potential a' a
  set R := max (max R₁ R₂) 1
  replace k₁ := k₁.mono (show R₁ ≤ R from (le_max_left _ _).trans (le_max_left _ _))
  replace k₂ := k₂.mono (show R₂ ≤ R from (le_max_right _ _).trans (le_max_left _ _))
  replace kD := kD.mono (show 1 ≤ R from le_max_right _ _)
  obtain ⟨g, hg⟩ := (realisation d).exists_framing
    ((Orientation.stripModel d).realises _ _ _ ha' ha hD)
    ((Orientation.stripModel d).isFredholm _ _ _ ha' ha hD)
  obtain ⟨f₁, hf₁⟩ := FarFloer.Signs.exists_isTriangleFraming ha hb hm hS₁
  obtain ⟨f₂, hf₂⟩ := FarFloer.Signs.exists_isTriangleFraming hm hc he hS₂
  choose xg lg hxg hQg using hg.2.1
  choose x₁ l₁ hx₁ hQ₁ using hf₁.2.1
  choose x₂ l₂ hx₂ hQ₂ using hf₂.2.1
  let ℓ₁ : Fin f₁.n → TriangleW d →L[ℝ] ℝ := fun i =>
    (l₁ i).comp (pointEval (hC := isSpaced_zero) two_lt_four four_ne_top (x₁ i))
  let ℓ₂ : Fin f₂.n → TriangleW d →L[ℝ] ℝ := fun i =>
    (l₂ i).comp (pointEval (hC := isSpaced_zero) two_lt_four four_ne_top (x₂ i))
  have hℓ₁ : ∀ i, ∀ u : FarFloer.Signs.triangleSectionSubmodule d,
      f₁.Q u i = ℓ₁ i ((triangleSpaces d).emb u) := fun i u =>
    (congrFun (hQ₁ i) u).trans (congrArg (l₁ i)
      (congrFun (FarFloer.Signs.rep_triangleSectionEmb two_lt_four four_ne_top u) (x₁ i)).symm)
  have hℓ₂ : ∀ i, ∀ u : FarFloer.Signs.triangleSectionSubmodule d,
      f₂.Q u i = ℓ₂ i ((triangleSpaces d).emb u) := fun i u =>
    (congrFun (hQ₂ i) u).trans (congrArg (l₂ i)
      (congrFun (FarFloer.Signs.rep_triangleSectionEmb two_lt_four four_ne_top u) (x₂ i)).symm)
  set w := (∑ i, |(xg i).2|) + (∑ i, |(x₁ i).2|) + ∑ i, |(x₂ i).2|
  have hs₀ : ∀ {n : ℕ} (x : Fin n → ℝ × ℝ), 0 ≤ ∑ i, |(x i).2| := fun x =>
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hs₁ : ∀ {n : ℕ} (x : Fin n → ℝ × ℝ) i, |(x i).2| ≤ ∑ j, |(x j).2| := fun x i =>
    Finset.single_le_sum (f := fun i => |(x i).2|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hwg : ∀ i, |(xg i).2| ≤ w := fun i => by linarith [hs₁ xg i, hs₀ x₁, hs₀ x₂]
  have hw₁ : ∀ i, |(x₁ i).2| ≤ w := fun i => by linarith [hs₁ x₁ i, hs₀ xg, hs₀ x₂]
  have hw₂ : ∀ i, |(x₂ i).2| ≤ w := fun i => by linarith [hs₁ x₂ i, hs₀ xg, hs₀ x₁]
  have hw0 : 0 ≤ w := by linarith [hs₀ xg, hs₀ x₁, hs₀ x₂]
  have hmem : ∀ {x : ℝ × ℝ}, x ∈ FarFloer.ContactIndependence.triangleStrip →
      x ∈ puncturedStrip ({0} : Finset ℝ) := fun {x} hx =>
    FarFloer.Signs.mem_puncturedStrip_iff.2 ⟨hx.1, fun c hc h0 => by
      obtain rfl : c = 0 := by simpa using hc
      exact hx.2 h0⟩
  have hseen₁ : ∀ i, IsSeenWithin w (ℓ₁ i) := fun i =>
    isSeenWithin_of_eq (hmem (hx₁ i)) (hw₁ i) (l₁ i) fun _ => rfl
  have hseen₂ : ∀ i, IsSeenWithin w (ℓ₂ i) := fun i =>
    isSeenWithin_of_eq (hmem (hx₂ i)) (hw₂ i) (l₂ i) fun _ => rfl
  obtain ⟨q₁, hq₁⟩ := FarFloer.Signs.exists_equiv_of_isFraming (triangleSpaces d)
    (FarFloer.Signs.realises_triangleModelMap ha hb hm hS₁)
    (FarFloer.Signs.isFredholm_triangleModelMap hS₁ ha hb hm) hf₁ hℓ₁
  obtain ⟨q₂, hq₂⟩ := FarFloer.Signs.exists_equiv_of_isFraming (triangleSpaces d)
    (FarFloer.Signs.realises_triangleModelMap hm hc he hS₂)
    (FarFloer.Signs.isFredholm_triangleModelMap hS₂ hm hc he) hf₂ hℓ₂
  obtain ⟨M₀, U', hinv⟩ := exists_inverse_incoming (c := c) (e := e) (R := R) ha' ha hb hm hD kD hS₁ k₁ hS₂ k₂ hg hQg hf₁
    (ℓ₁ := ℓ₁) fun i y => congrFun (hQ₁ i) (rep y)
  obtain ⟨LS, hslide⟩ := exists_sgn_movedPair_eq hg.1 lg ha' hb hc he hR' hD kD hS₁ k₁ hS₂ k₂
    hxg hw0 hwg hseen₁ hseen₂ hinv q₂ hq₂
  obtain ⟨LI, hval⟩ := exists_incomingValue_eq hτ ha' ha hb hm hn hn' hD kD hS₁ k₁ hS₂ k₂ hg hxg
    hQg hf₁ hf₂ hℓ₁ hℓ₂ hwg hseen₁ hseen₂
  obtain ⟨LF, hfram⟩ := exists_isFraming_pushedPair ha hb hc he hS₁ hS₂ k₁ k₂ hseen₁ hseen₂ q₁
    hq₁ q₂ hq₂
  obtain ⟨Lp, hpot⟩ := exists_isRectanglePotential_incoming a' a b m c e R
  filter_upwards [hval (max LI (max LS Lp)) (le_max_left _ _), tendsto_neckLength.eventually_ge_atTop LS,
    tendsto_neckLength.eventually_ge_atTop LF,
    tendsto_neckLength.eventually_ge_atTop (2 * R + 2),
    tendsto_neckLength.eventually_ge_atTop (4 * w + 4)] with T v₀ hTS hTF hTR hTw κ hκ
  set P := trianglePatching d T
  let e₁ : Fin f₁.m → TriangleE d := fun j => (triangleSpaces d).tgt ⟨f₁.ψ j, hf₁.1 j⟩
  let B₁ : RectangleBorder d (neckHeight_le T) := pushBorder P.cutE P.resW e₁ ℓ₁ f₁.M
  let B₂ : RectangleBorder d (neckHeight_le T) := pushBorder P.cutE' P.resW'
    (fun j => (triangleSpaces d).tgt ⟨f₂.ψ j, hf₂.1 j⟩) ℓ₂ f₂.M
  obtain ⟨xR, lR, hxR, hQR⟩ := exists_pointForms_pushedPair (d := d) hx₁ hx₂ hw₁ hw₂ hTw l₁ l₂ e₁
    (fun j => (triangleSpaces d).tgt ⟨f₂.ψ j, hf₂.1 j⟩) f₁.M f₂.M
  have hfR : IsRectangleFraming (B₁.append B₂)
      (rectangleModelMap (neckHeight_le T) (gluedPotential (T : ℝ) S₁ S₂)) := hfram T hTF
  obtain ⟨U₁, hU₁, hV⟩ := exists_vertexValue_eq hTR hκ hD kD hS₁ k₁ hS₂ k₂ hg hxg hQg hwg
    (f := B₁.append B₂) hxR hQR
    ⟨hfR.1, fun i => ⟨xR i, hxR i, lR i, funext fun u => hQR i u⟩, hfR.2.2⟩ (max LI (max LS Lp))
  obtain ⟨hfr, hmove⟩ := hslide T hTS (max LI (max LS Lp)) U₁
    ((le_max_left _ _).trans (le_max_right _ _)) hU₁
  set G : ℝ → RectangleBorder d (neckHeight_le T) := fun U =>
    pushBorder P.cutE P.resW (belowVectors hg.1 U) (belowForms xg lg U) g.M
  have eG : ∀ U, pushBorder P.cutE P.resW (Fin.append (belowVectors hg.1 U) e₁)
      (Fin.append (belowForms xg lg U) ℓ₁) ((sideBorder (-1) g U).append f₁).M =
        (G U).append B₁ := fun U =>
    pushBorder_append P.cutE P.resW (sideBorder (-1) g U) f₁ (belowVectors (g := g) hg.1 U) e₁
      (belowForms xg lg U) ℓ₁
  replace hfr : IsRectangleFraming (((G U₁).append B₁).append B₂)
      (rectangleModelMap (neckHeight_le T) (gluedPotential (T : ℝ) (incomingField D S₁ U₁) S₂)) :=
    (congrArg (fun Z : RectangleBorder d (neckHeight_le T) => IsRectangleFraming (Z.append B₂)
      (rectangleModelMap (neckHeight_le T) (gluedPotential (T : ℝ) (incomingField D S₁ U₁) S₂)))
      (eG U₁)).mp hfr
  let U₀ : ℝ := max LI (max LS Lp)
  replace hmove : sgn' (2 * (T : ℝ)) (neckHeight_le T)
      (gluedPotential (T : ℝ) (incomingField D S₁ U₁) S₂) (((G U₁).append B₁).append B₂) =
      sgn' (2 * (T : ℝ)) (neckHeight_le T) (gluedPotential (T : ℝ) (incomingField D S₁ U₀) S₂)
        (((G U₀).append B₁).append B₂) :=
    ((congrArg (fun Z : RectangleBorder d (neckHeight_le T) => sgn' (2 * (T : ℝ)) (neckHeight_le T)
      (gluedPotential (T : ℝ) (incomingField D S₁ U₁) S₂) (Z.append B₂)) (eG U₁)).symm.trans
      hmove).trans (congrArg (fun Z : RectangleBorder d (neckHeight_le T) =>
        sgn' (2 * (T : ℝ)) (neckHeight_le T) (gluedPotential (T : ℝ) (incomingField D S₁ U₀) S₂)
          (Z.append B₂)) (eG U₀))
  have hgr := isFraming_append_exchange hfr
  rw [sign_append_exchange (hR'.model _ _) (hpot U₁ (((le_max_right _ _).trans (le_max_right _ _)).trans
    hU₁) T hTR D S₁ S₂ hD kD hS₁ k₁ hS₂ k₂).2.2 hfr hgr] at hV
  have hpg := FarFloer.Signs.stripParity_eq ha' ha hD hg
  have hpR := rectangleParity_eq (isGenericEnds_vec ha hb hc he)
    (isRectanglePotential_gluedPotential k₁ k₂ hTR hS₁ hS₂) hfR
  rw [← hpR, ← hpg]
  rw [pieceValue] at hV
  refine combine_parities hV ?_
  rw [hmove]
  exact v₀.trans (congrArg _ (by show _ = g.m * (f₁.m + f₂.m + (f₁.n + f₂.n)); ring))

end FloerTheory.RectangleSigns

end
