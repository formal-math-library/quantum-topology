/-
The sign of gluing two triangles under the double turn of the rectangle.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.SignConstant
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Flip
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TriangleParity
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.ModelSign
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.GluedPotential
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.NearBorders
import Canon.Lemmas.FloerTheory.RectangleSigns.Normalised.DoubleNeckPotential
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoublePotential
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleValues
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleVectors
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAlgebra

/-!
# The neck under the double turn

The double turn carries the neck between triangles with the ends `a, b, m` and `m, c, e` to that
between the second, turned twice, with the ends `c, -e, -m`, and the first, turned once, with
`-m, a, -b`.  Orientations with a sign of gluing at the first neck give, read through the turns,
orientations whose sign at the second is that times the parity of the product of the two indices,
from the exchange of the pieces.

## Main results

* `FloerTheory.RectangleSigns.isNeckSign_doubleTurned`: **the neck under the double turn**.
-/

open MeasureTheory Set Filter Topology SingularInstanton FloerAnalysis.Punctured
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation
open FarFloer.Signs (Patching TriangleW TriangleE IsTrianglePotential IsTriangleModelSign
  IsTriangleFraming IsTriangleStaticPotential SignFunction triangleModelMap triangleSpaces
  triangleSectionSubmodule triangleTargetSubmodule triangleEval rotatePotential rotateChange
  rotateTarget rotateTarget_mem isGeneric_neg)
open FarFloer.ContactIndependence (triangleStrip triangleForms)
open HeegaardFloer (StripBorder)
open scoped Real ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- Three turns give a potential back on the triangle. -/
theorem eqOn_rotatePotential_three (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    EqOn (rotatePotential (rotatePotential (rotatePotential S))) S triangleStrip := fun p hp => by
  simp only [rotatePotential, ← ContinuousLinearMap.comp_assoc,
    FarFloer.Signs.scaleBy_mulI_comp, ← map_mul, FarFloer.Signs.cornerCoord_iterate_three hp]
  rw [← mul_assoc, FarFloer.Signs.cornerDeriv_mul_three hp]
  ext v
  simp [FarFloer.Signs.scaleBy_mulI_apply]

/-- The operator of a potential turned four times is its own. -/
theorem rectangleModelMap_doublePotential_twice {H : ℝ} {hh : 1 / 5 ≤ H}
    {φ : Fin 4 → Fin d → ℝ} {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : IsRectanglePotential H φ B) :
    rectangleModelMap hh (doublePotential H (doublePotential H B)) = rectangleModelMap hh B := by
  refine ContinuousLinearMap.ext fun u => ?_
  have h := rectangleModelMap_doublePotential (hh := hh)
    (isRectanglePotential_doublePotential (pos_of_fifth_le hh) hB) (doubleSections hh u)
  have e₁ : doubleSections hh (doubleSections hh u) = u := by
    conv_lhs => arg 1; rw [← doubleSections_symm hh]
    exact (doubleSections hh).symm_apply_apply u
  have e₂ : ∀ v : RectangleE d H,
      doubleTarget (pos_of_fifth_le hh) (doubleTarget (pos_of_fifth_le hh) v) = v := fun v => by
    conv_lhs => arg 1; rw [← doubleTarget_symm]
    exact (doubleTarget (pos_of_fifth_le hh)).symm_apply_apply v
  rwa [e₁, rectangleModelMap_doublePotential hB u, e₂] at h

/-- Two composites near in norm stay so after a functional. -/
theorem tendsto_norm_comp_comp_sub {α : Type*} {l : Filter α} {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {W : α → Type*}
    [∀ k, NormedAddCommGroup (W k)] [∀ k, NormedSpace ℝ (W k)] (a : X →L[ℝ] ℝ) (p p' : Y →L[ℝ] X)
    (u v : ∀ k, W k →L[ℝ] Y)
    (h : Tendsto (fun k => ‖p.comp (u k) - p'.comp (v k)‖) l (𝓝 0)) :
    Tendsto (fun k => ‖(a.comp p).comp (u k) - (a.comp p').comp (v k)‖) l (𝓝 0) :=
  squeeze_zero (g := fun k => ‖a‖ * ‖p.comp (u k) - p'.comp (v k)‖) (fun _ => norm_nonneg _)
    (fun k => by
      rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
        ← ContinuousLinearMap.comp_sub]
      exact a.opNorm_comp_le _)
    (by simpa using h.const_mul ‖a‖)

/-- An evaluation of the realised sections is the evaluation. -/
theorem triangleEval_emb (z : ℝ × ℝ) (u : triangleSectionSubmodule d) :
    triangleEval two_lt_four four_ne_top z ((triangleSpaces d).emb u) =
      (u : ℝ × ℝ → Fin d → ℂ) z :=
  congrFun (FarFloer.Signs.rep_triangleSectionEmb two_lt_four four_ne_top u) z

/-- The equations of a framed border of the triangle evaluate at finitely many points, which a
window holds together with their images by the automorphism. -/
theorem exists_points_of_framing {g : StripBorder d}
    {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hg : IsTriangleFraming g S) :
    ∃ (x : Fin g.n → ℝ × ℝ) (l : Fin g.n → (Fin d → ℂ) →L[ℝ] ℝ) (w : ℝ),
      (∀ i, x i ∈ triangleStrip) ∧ (∀ i ξ, g.Q ξ i = l i (ξ (x i))) ∧
      ∀ i, |(x i).2| ≤ w ∧ |(cornerCoord (x i)).2| ≤ w ∧
        |(cornerCoord (cornerCoord (x i))).2| ≤ w := by
  choose x l hx hQ using fun i => show ∃ (x : ℝ × ℝ) (l : (Fin d → ℂ) →L[ℝ] ℝ),
    x ∈ triangleStrip ∧ (fun u => g.Q u i) = fun ξ => l (ξ x) from hg.2.1 i
  obtain ⟨w, hw⟩ := (Set.finite_range fun i => max |(x i).2|
    (max |(cornerCoord (x i)).2| |(cornerCoord (cornerCoord (x i))).2|)).bddAbove
  exact ⟨x, l, w, hx, fun i ξ => congrFun (hQ i) ξ, fun i =>
    ⟨(le_max_left _ _).trans (hw ⟨i, rfl⟩),
      ((le_max_left _ _).trans (le_max_right _ _)).trans (hw ⟨i, rfl⟩),
      ((le_max_right _ _).trans (le_max_right _ _)).trans (hw ⟨i, rfl⟩)⟩⟩

variable {a b m c e : Fin d → ℝ} {s₁ s₂ : SignFunction d} {sgn : NeckSignFunction d}
  {μ : NeckLength → ℤ} {i₁ i₂ : ZMod 2}

/-- **A border near a pushed pair.**  At long necks a border with vectors and forms near those
pushed from framings of the pieces, and their matrix, frames the glued operator with the same
orientation. -/
theorem eventually_sign_eq_of_near (ha : IsGeneric a) (hb : IsGeneric b) (hm : IsGeneric m)
    (hc : IsGeneric c) (he : IsGeneric e)
    (hs : ∀ T : NeckLength, IsRectangleModelSign (neckHeight_le T) ![a, b, c, e] (sgn T))
    {S₁ S₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hS₁ : IsTrianglePotential a b m S₁)
    (hS₂ : IsTrianglePotential m c e S₂)
    {B : NeckLength → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : IsGluedPotential a b c e S₁ S₂ B) {f f' : StripBorder d}
    (hf : IsTriangleFraming f S₁) (hf' : IsTriangleFraming f' S₂)
    {ℓ : Fin f.n → TriangleW d →L[ℝ] ℝ} {ℓ' : Fin f'.n → TriangleW d →L[ℝ] ℝ} {w : ℝ}
    (hℓ : ∀ i, ∀ u : triangleSectionSubmodule d, f.Q u i = ℓ i ((triangleSpaces d).emb u))
    (hℓ' : ∀ i, ∀ u : triangleSectionSubmodule d, f'.Q u i = ℓ' i ((triangleSpaces d).emb u))
    (hw : ∀ i, IsSeenWithin w (ℓ i)) (hw' : ∀ i, IsSeenWithin w (ℓ' i))
    (X : ∀ T : NeckLength, Fin (f.m + f'.m) → RectangleE d (2 * (T : ℝ)))
    (Z : ∀ T : NeckLength, Fin (f.n + f'.n) → RectangleW d (neckHeight_le T) →L[ℝ] ℝ)
    (hX : ∀ j, Tendsto (fun T : NeckLength => ‖X T (Fin.castAdd f'.m j) -
      (trianglePatching d T).cutE ((triangleSpaces d).tgt ⟨f.ψ j, hf.1 j⟩)‖) atTop (𝓝 0))
    (hX' : ∀ j, Tendsto (fun T : NeckLength => ‖X T (Fin.natAdd f.m j) -
      (trianglePatching d T).cutE' ((triangleSpaces d).tgt ⟨f'.ψ j, hf'.1 j⟩)‖) atTop (𝓝 0))
    (hZ : ∀ i, Tendsto (fun T : NeckLength => ‖Z T (Fin.castAdd f'.n i) -
      (ℓ i).comp (trianglePatching d T).resW‖) atTop (𝓝 0))
    (hZ' : ∀ i, Tendsto (fun T : NeckLength => ‖Z T (Fin.natAdd f.n i) -
      (ℓ' i).comp (trianglePatching d T).resW'‖) atTop (𝓝 0)) :
    ∀ᶠ T : NeckLength in atTop,
      IsRectangleFraming (⟨f.m + f'.m, f.n + f'.n, X T, fun u i => Z T i u, (f.append f').M⟩ :
          RectangleBorder d (neckHeight_le T)) (rectangleModelMap (neckHeight_le T) (B T)) ∧
        sgn T (B T) (⟨f.m + f'.m, f.n + f'.n, X T, fun u i => Z T i u, (f.append f').M⟩ :
          RectangleBorder d (neckHeight_le T)) =
        sgn T (B T) ((pushBorder (trianglePatching d T).cutE (trianglePatching d T).resW
            (fun j => (triangleSpaces d).tgt ⟨f.ψ j, hf.1 j⟩) ℓ f.M).append
          (pushBorder (trianglePatching d T).cutE' (trianglePatching d T).resW'
            (fun j => (triangleSpaces d).tgt ⟨f'.ψ j, hf'.1 j⟩) ℓ' f'.M)) := by
  obtain ⟨mf, nf, ψ, Q, M⟩ := f
  obtain ⟨mg, ng, ψ', Q', M'⟩ := f'
  obtain ⟨a₁, ha₁⟩ := FarFloer.Signs.exists_equiv_of_isFraming (triangleSpaces d)
    (FarFloer.Signs.realises_triangleModelMap ha hb hm hS₁)
    (FarFloer.Signs.isFredholm_triangleModelMap hS₁ ha hb hm) hf hℓ
  obtain ⟨a₂, ha₂⟩ := FarFloer.Signs.exists_equiv_of_isFraming (triangleSpaces d)
    (FarFloer.Signs.realises_triangleModelMap hm hc he hS₂)
    (FarFloer.Signs.isFredholm_triangleModelMap hS₂ hm hc he) hf' hℓ'
  obtain ⟨hP, C, hC⟩ := hB
  set M₀ := max ‖a₁.symm.toContinuousLinearMap‖ ‖a₂.symm.toContinuousLinearMap‖
  obtain ⟨θ, hθ, hθs⟩ := FarFloer.Signs.exists_pos_forall_mul_lt
    (K := |2 * C * M₀| * (1 + ((mf : ℝ) + mg))) (by positivity)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨N, hN⟩ := exists_isBlock_neckPatching (C := fun _ => ({0} : Finset ℝ))
    (fun _ => isSpaced_zero) four_ne_top (fun j => (triangleSpaces d).tgt ⟨ψ j, hf.1 j⟩)
    (fun j => (triangleSpaces d).tgt ⟨ψ' j, hf'.1 j⟩) hw hw' hθ
  obtain ⟨δ₀, hδ₀, hnear⟩ := exists_relSign_one_of_near (4 * C * C * M₀) (mf + mg) (nf + ng)
  have key : ∀ {r : NeckLength → ℝ}, Tendsto r atTop (𝓝 0) → ∀ᶠ T in atTop, r T ≤ δ₀ :=
    fun h => h.eventually (eventually_le_nhds hδ₀)
  filter_upwards [hP, hC θ hθ, tendsto_neckLength.eventually_ge_atTop N,
    eventually_all.2 fun j => key (hX j), eventually_all.2 fun j => key (hX' j),
    eventually_all.2 fun i => key (hZ i), eventually_all.2 fun i => key (hZ' i)]
    with T hBT hPT hTN x₁ x₂ z₁ z₂
  have hblk := hN _ hTN (isLongNeck_neckLength T) (isSpaced_pair (neckHeight_le T))
    (gluePunctures_triangles T)
  have hC1 : (1 : ℝ) ≤ C := hPT.one_le
  have hM₀ : 0 ≤ M₀ := (norm_nonneg a₁.symm.toContinuousLinearMap).trans (le_max_left _ _)
  have hsmall : 2 * C * M₀ * (θ + ((mf : ℝ) + mg) * θ) ≤ 1 / 2 := by
    have h := (hθs θ le_rfl).le
    rw [abs_of_nonneg (by positivity)] at h
    linarith
  have hL := (hBT.isFredholm_index (isGenericEnds_vec ha hb hc he) (neckHeight_le T)).1
  obtain ⟨hG, A, hA, hAn⟩ := isFraming_pushBorder_append hPT hL hblk.1 hblk.2 (M := M) (M' := M')
    a₁ a₂ ha₁ ha₂ (le_max_left _ _) (le_max_right _ _) hθ.le hθ.le hsmall
  obtain ⟨-, hF, hrel⟩ := hnear _ _ _ hL _ (X T) _ (Z T) _ A hA hAn
    (Fin.addCases (fun j => by simp only [Fin.append_left]; exact x₁ j)
      fun j => by simp only [Fin.append_right]; exact x₂ j)
    (Fin.addCases (fun i => by simp only [Fin.append_left]; exact z₁ i)
      fun i => by simp only [Fin.append_right]; exact z₂ i)
  refine ⟨hF, ?_⟩
  refine ((hs T).mul_relSign _ _ _ hBT hG hF).trans ?_
  refine (congrArg _ ?_).trans (mul_one _)
  refine Eq.trans (congrArg (fun G => relSign (rectangleModelMap (neckHeight_le T) (B T))
    ((⊤ : Submodule ℝ (RectangleW d (neckHeight_le T))) : Set _)
    (⊤ : Submodule ℝ (RectangleE d (2 * (T : ℝ))))
    (boundedForms (RectangleW d (neckHeight_le T))) G
    (⟨mf + mg, nf + ng, X T, fun u i => Z T i u, _⟩ : RectangleBorder d (neckHeight_le T))) ?_)
    hrel
  refine congrArg (fun Q => (⟨mf + mg, nf + ng, _, Q, _⟩ :
    RectangleBorder d (neckHeight_le T))) (funext fun u => funext fun i => ?_)
  induction i using Fin.addCases <;> simp

/-- A border carried along whose pieces stand in the other order. -/
theorem operatorEquiv_push_append {W E X X' Y Y' : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] (P : W ≃L[ℝ] W)
    (hP : P.symm = P) (Q : E ≃L[ℝ] E) {cut : Y →L[ℝ] E} {res : W →L[ℝ] X} {cut' : Y' →L[ℝ] E}
    {res' : W →L[ℝ] X'} {m n m' n' : ℕ} (e : Fin m → Y) (e' : Fin m' → Y')
    (ℓ : Fin n → X →L[ℝ] ℝ) (ℓ' : Fin n' → X' →L[ℝ] ℝ) (M : Matrix (Fin n) (Fin m) ℝ)
    (M' : Matrix (Fin n') (Fin m') ℝ) :
    (operatorEquiv P Q).push ((pushBorder cut res e ℓ M).append (pushBorder cut' res' e' ℓ' M')) =
      (⟨m + m', n + n', Fin.append (fun j => Q (cut (e j))) fun j => Q (cut' (e' j)),
        fun u i => Fin.append (fun i => (ℓ i).comp (res.comp P.toContinuousLinearMap))
          (fun i => (ℓ' i).comp (res'.comp P.toContinuousLinearMap)) i u,
        ((pushBorder cut res e ℓ M).append (pushBorder cut' res' e' ℓ' M')).M⟩ : Border W E) := by
  refine congrArg₂ (fun ψ R => (⟨m + m', n + n', ψ, R, _⟩ : Border W E))
    (funext fun j => ?_) (funext fun u => funext fun i => ?_)
  · show Q (Fin.append (fun j => cut (e j)) (fun j => cut' (e' j)) j) = _
    induction j using Fin.addCases <;> simp
  · have hu : P.symm u = P u := by rw [hP]
    show Fin.append (fun i => ℓ i (res (P.symm u))) (fun i => ℓ' i (res' (P.symm u))) i = _
    induction i using Fin.addCases <;> simp [hu]

/-- The parity of the two reorderings and of the exchange. -/
theorem neckSwap_parity {i₁ i₂ : ZMod 2} {mu nu mv nv : ℕ} (h₁ : ((mv + nv : ℕ) : ZMod 2) = i₁)
    (h₂ : ((mu + nu : ℕ) : ZMod 2) = i₂) :
    (-1 : ℤ) ^ (mu * mv + nu * nv + mu * (mv + nv) + mv * (mu + nu)) =
      (-1) ^ (i₁.val * i₂.val) := by
  refine neg_one_pow_congr ?_
  rw [← ZMod.natCast_eq_zero_iff_even, ← ZMod.natCast_eq_zero_iff_even]
  refine Eq.congr_left ?_
  simp only [Nat.cast_add, Nat.cast_mul] at h₁ h₂ ⊢
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ← h₁, ← h₂]
  linear_combination (mu : ZMod 2) * mv * CharTwo.two_eq_zero (R := ZMod 2)

/-- The equations turned back evaluate at the points turned twice and once. -/
theorem apply_back_emb (l : (Fin d → ℂ) →L[ℝ] ℝ) {x : ℝ × ℝ} (hx : x ∈ triangleStrip)
    (u : triangleSectionSubmodule d) :
    l ((rotateChange d).back (u : ℝ × ℝ → Fin d → ℂ) x) =
        l.comp (triangleEval two_lt_four four_ne_top (cornerCoord (cornerCoord x)))
          ((triangleSpaces d).emb u) ∧
      l ((rotateChange d).back ((rotateChange d).back (u : ℝ × ℝ → Fin d → ℂ)) x) =
        l.comp (triangleEval two_lt_four four_ne_top (cornerCoord x))
          ((triangleSpaces d).emb u) := by
  have h2 := FarFloer.Signs.mapsTo_cornerCoord hx
  have h3 := FarFloer.Signs.mapsTo_cornerCoord h2
  constructor <;>
    rw [ContinuousLinearMap.comp_apply, triangleEval_emb] <;>
    simp [rotateChange, FarFloer.Signs.rotateSection_apply _ hx,
      FarFloer.Signs.rotateSection_apply _ h2, FarFloer.Signs.rotateSection_apply _ h3,
      FarFloer.Signs.cornerCoord_iterate_three hx]

/-- The orientations of the turned pieces. -/
theorem isTriangleModelSign_rotated {a b m c e : Fin d → ℝ} {s₁ s₂ : SignFunction d}
    (h₁ : IsTriangleModelSign a b m s₁) (h₂ : IsTriangleModelSign m c e s₂) :
    IsTriangleModelSign c (-e) (-m) (fun S f => s₂ (rotatePotential S)
        (f.transport (rotateChange d).out (rotateChange d).back)) ∧
      IsTriangleModelSign (-m) a (-b) fun S f => s₁ (rotatePotential (rotatePotential S))
        ((f.transport (rotateChange d).out (rotateChange d).back).transport
          (rotateChange d).out (rotateChange d).back) := by
  have hs₁' : IsTriangleModelSign b (-m) (-a) fun S f =>
      s₁ (rotatePotential S) (f.transport (rotateChange d).out (rotateChange d).back) :=
    IsTriangleModelSign.rotate (by simpa only [neg_neg] using h₁)
  exact ⟨IsTriangleModelSign.rotate (by simpa only [neg_neg] using h₂),
    IsTriangleModelSign.rotate (a := -m) (b := a) (c := -b) (by simpa only [neg_neg] using hs₁')⟩

/-- Glued potentials turned four times are glued. -/
theorem isGluedPotential_doublePotential_twice {a b c e : Fin d → ℝ} {φ : Fin 4 → Fin d → ℝ}
    (hφ : turnedEnds (turnedEnds φ) = ![a, b, c, e])
    {S₁ S₂ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {B : NeckLength → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : IsGluedPotential a b c e S₁ S₂ B)
    (hD : ∀ᶠ T : NeckLength in atTop,
      IsRectanglePotential (2 * (T : ℝ)) φ (doublePotential (2 * (T : ℝ)) (B T))) :
    IsGluedPotential a b c e S₁ S₂ fun T =>
      doublePotential (2 * (T : ℝ)) (doublePotential (2 * (T : ℝ)) (B T)) := by
  obtain ⟨hP, C, hC⟩ := hB
  refine ⟨hD.mono fun T h => hφ ▸
    isRectanglePotential_doublePotential (pos_of_fifth_le (neckHeight_le T)) h, C, fun ε hε => ?_⟩
  exact (hC ε hε).mp (hP.mono fun T h hp => by
    rwa [rectangleModelMap_doublePotential_twice (hh := neckHeight_le T) h])

/-- **The exchange before the double turn.** -/
theorem sign_push_swap {H : ℝ} {hh : 1 / 5 ≤ H} {φ : Fin 4 → Fin d → ℝ}
    {o : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hh → ℤ}
    (ho : IsRectangleModelSign hh φ fun B g => o (doublePotential H B)
      ((operatorEquiv (doubleSections hh) (doubleTarget (pos_of_fifth_le hh))).push g))
    {D : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hD : IsRectanglePotential H φ D)
    (p q : RectangleBorder d hh)
    (hX : IsRectangleFraming ((operatorEquiv (doubleSections hh)
        (doubleTarget (pos_of_fifth_le hh))).push (q.append p))
      (rectangleModelMap hh (doublePotential H D))) :
    o (doublePotential H D) ((operatorEquiv (doubleSections hh)
        (doubleTarget (pos_of_fifth_le hh))).push (q.append p)) =
      o (doublePotential H D) ((operatorEquiv (doubleSections hh)
        (doubleTarget (pos_of_fifth_le hh))).push (p.append q)) *
          (-1) ^ (p.m * q.m + p.n * q.n) := by
  have hswap := (isRectangleFraming_doubleTurned hD).1 hX
  obtain ⟨hH, hcomm⟩ := relSign_append_comm
    (banachRealisation_realises (rectangleModelMap hh D)).isLinearMap
    (T0 := (⊤ : Submodule ℝ (RectangleE d H))) (Q0 := boundedForms (RectangleW d hh))
    (f := p) (c := q) hswap
  have hmul := ho.mul_relSign _ (p.append q) (q.append p) hD hH hswap
  rwa [hcomm] at hmul

/-- The value after the exchange from that before. -/
theorem neckSwap_value {i₁ i₂ : ZMod 2} {mu nu mv nv : ℕ} {G G' μ u v u' v' : ℤ}
    (hT : G * ((-1) ^ (mv * (mu + nu)) * (v * u)) = μ)
    (hswap : G = G' * (-1) ^ (mu * mv + nu * nv)) (h₁ : ((mv + nv : ℕ) : ZMod 2) = i₁)
    (h₂ : ((mu + nu : ℕ) : ZMod 2) = i₂) (hv : v' = v) (hu : u' = u) :
    G' * ((-1) ^ (mu * (mv + nv)) * (u' * v')) = μ * (-1) ^ (i₁.val * i₂.val) := by
  have hsq : ∀ k : ℕ, (-1 : ℤ) ^ k * (-1) ^ k = 1 := fun k => by rw [← mul_pow]; norm_num
  subst hv hu hswap hT
  rw [← neckSwap_parity h₁ h₂, pow_add, pow_add]
  linear_combination -(G' * (-1) ^ (mu * (mv + nv)) * (v' * u')) * hsq (mu * mv + nu * nv) -
    (G' * (-1) ^ (mu * (mv + nv)) * (v' * u') *
      ((-1) ^ (mu * mv + nu * nv) * (-1) ^ (mu * mv + nu * nv))) * hsq (mv * (mu + nu))

/-- The value at one height after the exchange and the turn. -/
theorem neckValue_of_turned {T : NeckLength} {φ : Fin 4 → Fin d → ℝ}
    {o : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d (neckHeight_le T) → ℤ}
    (ho : IsRectangleModelSign (neckHeight_le T) φ fun B g => o (doublePotential (2 * (T : ℝ)) B)
      ((operatorEquiv (doubleSections (neckHeight_le T))
        (doubleTarget (pos_of_fifth_le (neckHeight_le T)))).push g))
    {D : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hD : IsRectanglePotential (2 * (T : ℝ)) φ D)
    {mu nu mv nv : ℕ} (M : Matrix (Fin nu) (Fin mu) ℝ) (M' : Matrix (Fin nv) (Fin mv) ℝ)
    (v : Fin mu → TriangleE d) (v' : Fin mv → TriangleE d)
    (ℓ : Fin nu → TriangleW d →L[ℝ] ℝ) (ℓ' : Fin nv → TriangleW d →L[ℝ] ℝ)
    {N : Matrix (Fin (nv + nu)) (Fin (mv + mu)) ℝ}
    (hN : N = ((pushBorder (trianglePatching d T).cutE' (trianglePatching d T).resW' v' ℓ'
      M').append (pushBorder (trianglePatching d T).cutE (trianglePatching d T).resW v ℓ M)).M)
    (hX : IsRectangleFraming (⟨mv + mu, nv + nu,
        Fin.append (fun j => doubleTarget (pos_of_fifth_le (neckHeight_le T))
            ((trianglePatching d T).cutE' (v' j)))
          fun j => doubleTarget (pos_of_fifth_le (neckHeight_le T))
            ((trianglePatching d T).cutE (v j)),
        fun u i => Fin.append (fun i => (ℓ' i).comp ((trianglePatching d T).resW'.comp
            (doubleSections (d := d) (neckHeight_le T)).toContinuousLinearMap))
          (fun i => (ℓ i).comp ((trianglePatching d T).resW.comp
            (doubleSections (d := d) (neckHeight_le T)).toContinuousLinearMap)) i u, N⟩ :
        RectangleBorder d (neckHeight_le T))
      (rectangleModelMap (neckHeight_le T) (doublePotential (2 * (T : ℝ)) D)))
    {G : ℤ}
    (hXs : o (doublePotential (2 * (T : ℝ)) D) (⟨mv + mu, nv + nu,
        Fin.append (fun j => doubleTarget (pos_of_fifth_le (neckHeight_le T))
            ((trianglePatching d T).cutE' (v' j)))
          fun j => doubleTarget (pos_of_fifth_le (neckHeight_le T))
            ((trianglePatching d T).cutE (v j)),
        fun u i => Fin.append (fun i => (ℓ' i).comp ((trianglePatching d T).resW'.comp
            (doubleSections (d := d) (neckHeight_le T)).toContinuousLinearMap))
          (fun i => (ℓ i).comp ((trianglePatching d T).resW.comp
            (doubleSections (d := d) (neckHeight_le T)).toContinuousLinearMap)) i u, N⟩ :
        RectangleBorder d (neckHeight_le T)) = G)
    {μ r r' q q' : ℤ} {i₁ i₂ : ZMod 2}
    (hT : G * ((-1) ^ (mv * (mu + nu)) * (r * q)) = μ) (h₁ : ((mv + nv : ℕ) : ZMod 2) = i₁)
    (h₂ : ((mu + nu : ℕ) : ZMod 2) = i₂) (hr : r' = r) (hq : q' = q) :
    o (doublePotential (2 * (T : ℝ)) D) ((operatorEquiv (doubleSections (neckHeight_le T))
        (doubleTarget (pos_of_fifth_le (neckHeight_le T)))).push
      ((pushBorder (trianglePatching d T).cutE (trianglePatching d T).resW v ℓ M).append
        (pushBorder (trianglePatching d T).cutE' (trianglePatching d T).resW' v' ℓ' M'))) *
      ((-1) ^ (mu * (mv + nv)) * (q' * r')) = μ * (-1) ^ (i₁.val * i₂.val) := by
  subst hN
  rw [← operatorEquiv_push_append _ (doubleSections_symm _)] at hX hXs
  exact neckSwap_value hT (hXs.symm.trans (sign_push_swap ho hD _ _ hX)) h₁ h₂ hr hq

/-- **The neck under the double turn.** -/
theorem isNeckSign_doubleTurned (ha : IsGeneric a) (hb : IsGeneric b) (hm : IsGeneric m)
    (hc : IsGeneric c) (he : IsGeneric e) (h₁ : IsTriangleModelSign a b m s₁)
    (h₂ : IsTriangleModelSign m c e s₂)
    (hi₁ : ∀ S (f : StripBorder d), IsTrianglePotential a b m S → IsTriangleFraming f S →
      ((f.m + f.n : ℕ) : ZMod 2) = i₁)
    (hi₂ : ∀ S (f : StripBorder d), IsTrianglePotential m c e S → IsTriangleFraming f S →
      ((f.m + f.n : ℕ) : ZMod 2) = i₂)
    (hs : ∀ T : NeckLength, IsRectangleModelSign (neckHeight_le T) ![a, b, c, e] (sgn T))
    (hn : IsNeckSign a b m c e s₁ s₂ sgn μ) :
    IsNeckSign c (-e) (-m) a (-b)
      (fun S f => s₂ (rotatePotential S) (f.transport (rotateChange d).out (rotateChange d).back))
      (fun S f => s₁ (rotatePotential (rotatePotential S))
        ((f.transport (rotateChange d).out (rotateChange d).back).transport
          (rotateChange d).out (rotateChange d).back))
      (fun T B f => sgn T (doublePotential (2 * (T : ℝ)) B)
        ((operatorEquiv (doubleSections (neckHeight_le T))
          (doubleTarget (pos_of_fifth_le (neckHeight_le T)))).push f))
      fun T => μ T * (-1) ^ (i₁.val * i₂.val) := by
  have hne := isGeneric_neg he
  have hnm := isGeneric_neg hm
  have hnb := isGeneric_neg hb
  -- the orientations of the target
  obtain ⟨hs₂, hs₁⟩ := isTriangleModelSign_rotated h₁ h₂
  have hφ : turnedEnds (turnedEnds (![c, -e, a, -b] : Fin 4 → Fin d → ℝ)) = ![a, b, c, e] := by
    rw [turnedEnds_turnedEnds]
    funext k
    fin_cases k <;> simp
  have hs' : ∀ T : NeckLength, IsRectangleModelSign (neckHeight_le T) ![c, -e, a, -b]
      fun B f => sgn T (doublePotential (2 * (T : ℝ)) B)
        ((operatorEquiv (doubleSections (neckHeight_le T))
          (doubleTarget (pos_of_fifth_le (neckHeight_le T)))).push f) := fun T =>
    IsRectangleModelSign.doubleTurned (hφ ▸ hs T)
  -- one choice of pieces and framings
  obtain ⟨R₁, S₁, hS₁, k₁⟩ := FarFloer.Signs.exists_static_trianglePotential a b m
  obtain ⟨R₂, S₂, hS₂, k₂⟩ := FarFloer.Signs.exists_static_trianglePotential m c e
  have j₁ := k₁.mono (le_max_left R₁ R₂)
  have j₂ := k₂.mono (le_max_right R₁ R₂)
  let U := rotatePotential (rotatePotential S₂)
  let V := rotatePotential S₁
  have hU : IsTrianglePotential c (-e) (-m) U := by
    simpa only [neg_neg] using hS₂.rotate.rotate
  have hV : IsTrianglePotential (-m) a (-b) V := hS₁.rotate
  have hBg := isGluedPotential_gluedPotential hS₁ hS₂ j₁ j₂
  have hD := isGluedPotential_doublePotential hS₁ hS₂ j₁ j₂
  obtain ⟨⟨mu, nu, ψ, Q, M⟩, hg⟩ := FarFloer.Signs.exists_isTriangleFraming hc hne hnm hU
  obtain ⟨⟨mv, nv, ψ', Q', M'⟩, hg'⟩ := FarFloer.Signs.exists_isTriangleFraming hnm ha hnb hV
  let g : StripBorder d := ⟨mu, nu, ψ, Q, M⟩
  let g' : StripBorder d := ⟨mv, nv, ψ', Q', M'⟩
  let f : StripBorder d := ⟨mv, nv, fun j => rotateTarget d (rotateTarget d (ψ' j)),
    fun u => Q' ((rotateChange d).back ((rotateChange d).back u)), M'⟩
  let f' : StripBorder d := ⟨mu, nu, fun j => rotateTarget d (ψ j),
    fun u => Q ((rotateChange d).back u), M⟩
  have hfW : IsTriangleFraming f' (rotatePotential U) := (rotateChange d).isFraming
    (FarFloer.Signs.rotateChange_intertwines hU.isTriangleField) hg
  have hfV : IsTriangleFraming f (rotatePotential (rotatePotential V)) :=
    (rotateChange d).isFraming
      (FarFloer.Signs.rotateChange_intertwines hV.rotate.isTriangleField)
      ((rotateChange d).isFraming
        (FarFloer.Signs.rotateChange_intertwines hV.isTriangleField) hg')
  have hopU := FarFloer.Signs.triangleModelOperator_congr (eqOn_rotatePotential_three S₂)
  have hopV := FarFloer.Signs.triangleModelOperator_congr (eqOn_rotatePotential_three S₁)
  have hf' : IsTriangleFraming f' S₂ := by
    unfold IsTriangleFraming at hfW ⊢
    rwa [← hopU]
  have hf : IsTriangleFraming f S₁ := by
    unfold IsTriangleFraming at hfV ⊢
    rwa [← hopV]
  have e₂ : s₂ (rotatePotential U) f' = s₂ S₂ f' :=
    h₂.congr hm hc he hS₂ (eqOn_rotatePotential_three S₂) hf'
  have e₁ : s₁ (rotatePotential (rotatePotential V)) f = s₁ S₁ f :=
    h₁.congr ha hb hm hS₁ (eqOn_rotatePotential_three S₁) hf
  -- the forms
  obtain ⟨x, l, w₂, hx, hQ, hxw⟩ := exists_points_of_framing hg
  obtain ⟨x', l', w₁, hx', hQ', hxw'⟩ := exists_points_of_framing hg'
  let y : Fin nu → ℝ × ℝ := fun i => cornerCoord (cornerCoord (x i))
  let y' : Fin nv → ℝ × ℝ := fun i => cornerCoord (x' i)
  let ev := fun z : ℝ × ℝ => triangleEval (d := d) two_lt_four four_ne_top z
  let w := max w₁ w₂
  have hy : ∀ i, y i ∈ triangleStrip := fun i =>
    FarFloer.Signs.mapsTo_cornerCoord (FarFloer.Signs.mapsTo_cornerCoord (hx i))
  have hy' : ∀ i, y' i ∈ triangleStrip := fun i => FarFloer.Signs.mapsTo_cornerCoord (hx' i)
  have hℓf' : ∀ i, ∀ u : triangleSectionSubmodule d,
      f'.Q u i = (l i).comp (ev (y i)) ((triangleSpaces d).emb u) := fun i u =>
    (hQ i _).trans (apply_back_emb (l i) (hx i) u).1
  have hℓf : ∀ i, ∀ u : triangleSectionSubmodule d,
      f.Q u i = (l' i).comp (ev (y' i)) ((triangleSpaces d).emb u) := fun i u =>
    (hQ' i _).trans (apply_back_emb (l' i) (hx' i) u).2
  have hℓg : ∀ i, ∀ u : triangleSectionSubmodule d,
      g.Q u i = (l i).comp (ev (x i)) ((triangleSpaces d).emb u) := fun i u =>
    (hQ i _).trans (congrArg (l i) (triangleEval_emb (x i) u).symm)
  have hℓg' : ∀ i, ∀ u : triangleSectionSubmodule d,
      g'.Q u i = (l' i).comp (ev (x' i)) ((triangleSpaces d).emb u) := fun i u =>
    (hQ' i _).trans (congrArg (l' i) (triangleEval_emb (x' i) u).symm)
  have hseen : ∀ (z : ℝ × ℝ) (k : (Fin d → ℂ) →L[ℝ] ℝ), z ∈ triangleStrip → |z.2| ≤ w →
      IsSeenWithin w (k.comp (ev z)) := fun z k hz hzw =>
    isSeenWithin_of_eq (mem_puncturedStrip_zero.2 hz) hzw k fun _ => rfl
  have hwf : ∀ i, IsSeenWithin w ((l' i).comp (ev (y' i))) := fun i =>
    hseen _ _ (hy' i) ((hxw' i).2.1.trans (le_max_left _ _))
  have hwf' : ∀ i, IsSeenWithin w ((l i).comp (ev (y i))) := fun i =>
    hseen _ _ (hy i) ((hxw i).2.2.trans (le_max_right _ _))
  have hwg : ∀ i, IsSeenWithin w ((l i).comp (ev (x i))) := fun i =>
    hseen _ _ (hx i) ((hxw i).1.trans (le_max_right _ _))
  have hwg' : ∀ i, IsSeenWithin w ((l' i).comp (ev (x' i))) := fun i =>
    hseen _ _ (hx' i) ((hxw' i).1.trans (le_max_left _ _))
  -- the given sign at the potentials turned four times
  let B := fun T : NeckLength => doublePotential (2 * (T : ℝ))
    (doublePotential (2 * (T : ℝ)) (gluedPotential (T : ℝ) S₁ S₂))
  have hB : IsGluedPotential a b c e S₁ S₂ B :=
    isGluedPotential_doublePotential_twice hφ hBg hD.1
  have hval := hn S₁ S₂ B hS₁ hS₂ hB f f' hf hf' _ _ w hℓf hℓf' hwf hwf'
  have hnear := eventually_sign_eq_of_near ha hb hm hc he hs hS₁ hS₂ hB hf hf' hℓf hℓf' hwf hwf'
    (fun T => Fin.append
      (fun j => doubleTarget (pos_of_fifth_le (neckHeight_le T))
        ((trianglePatching d T).cutE' ((triangleSpaces d).tgt ⟨ψ' j, hg'.1 j⟩)))
      fun j => doubleTarget (pos_of_fifth_le (neckHeight_le T))
        ((trianglePatching d T).cutE ((triangleSpaces d).tgt ⟨ψ j, hg.1 j⟩)))
    (fun T => Fin.append
      (fun i => ((l' i).comp (ev (x' i))).comp ((trianglePatching d T).resW'.comp
        (doubleSections (d := d) (neckHeight_le T)).toContinuousLinearMap))
      fun i => ((l i).comp (ev (x i))).comp ((trianglePatching d T).resW.comp
        (doubleSections (d := d) (neckHeight_le T)).toContinuousLinearMap))
    (fun j => by
      simp only [Fin.append_left]
      exact tendsto_norm_doubleTarget_cutE'_tgt ⟨ψ' j, hg'.1 j⟩)
    (fun j => by
      simp only [Fin.append_right]
      exact tendsto_norm_doubleTarget_cutE_tgt ⟨ψ j, hg.1 j⟩)
    (fun i => by
      simp only [Fin.append_left]
      exact tendsto_norm_comp_comp_sub (l' i) (ev (x' i)) (ev (y' i))
        (fun T : NeckLength => (trianglePatching d T).resW'.comp
          (doubleSections (d := d) (neckHeight_le T)).toContinuousLinearMap)
        (fun T => (trianglePatching d T).resW) (tendsto_norm_eval_double_upper (hx' i)))
    (fun i => by
      simp only [Fin.append_right]
      exact tendsto_norm_comp_comp_sub (l i) (ev (x i)) (ev (y i))
        (fun T : NeckLength => (trianglePatching d T).resW.comp
          (doubleSections (d := d) (neckHeight_le T)).toContinuousLinearMap)
        (fun T => (trianglePatching d T).resW') (tendsto_norm_eval_double_lower (hx i)))
  have hsrc : ∀ᶠ T : NeckLength in atTop,
      neckValue (trianglePatching d T)
        (fun G => sgn T (B T) ((operatorEquiv (doubleSections (neckHeight_le T))
            (doubleTarget (pos_of_fifth_le (neckHeight_le T)))).push G))
        (fun k => s₂ (rotatePotential U)
          (k.transport (rotateChange d).out (rotateChange d).back))
        (fun k => s₁ (rotatePotential (rotatePotential V))
          ((k.transport (rotateChange d).out (rotateChange d).back).transport
            (rotateChange d).out (rotateChange d).back))
        g (fun j => (triangleSpaces d).tgt ⟨g.ψ j, hg.1 j⟩) (fun i => (l i).comp (ev (x i)))
        g' (fun j => (triangleSpaces d).tgt ⟨g'.ψ j, hg'.1 j⟩)
          (fun i => (l' i).comp (ev (x' i))) = μ T * (-1) ^ (i₁.val * i₂.val) := by
    filter_upwards [hval, hD.1, hnear] with T hT hDT hn'
    exact neckValue_of_turned (hs' T) hDT _ _ (fun j => (triangleSpaces d).tgt ⟨g.ψ j, hg.1 j⟩)
      (fun j => (triangleSpaces d).tgt ⟨g'.ψ j, hg'.1 j⟩) (fun i => (l i).comp (ev (x i)))
      (fun i => (l' i).comp (ev (x' i))) rfl hn'.1 hn'.2 hT (hi₁ _ f hS₁ hf) (hi₂ _ f' hS₂ hf')
      e₁ e₂
  -- all pieces
  intro U' V' D' hU' hV' hD' k k' hk hk' ℓk ℓk' u hℓk hℓk' hu hu'
  filter_upwards [hsrc, eventually_neckValue_eq_of_glued hc hne hnm ha hnb hs₂ hs₁ hs' hU' hV'
    hD' hU hV hD hk hk' hg hg' hℓk hℓk' hℓg hℓg' (w := max u w)
    (fun i => (hu i).mono (le_max_left _ _)) (fun i => (hu' i).mono (le_max_left _ _))
    (fun i => (hwg i).mono (le_max_right _ _)) (fun i => (hwg' i).mono (le_max_right _ _))]
    with T h1 h2
  exact h2.trans h1

end FloerTheory.RectangleSigns

end
