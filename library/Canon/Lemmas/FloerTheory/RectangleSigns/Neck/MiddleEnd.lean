/-
The sign of gluing two triangles does not depend on their common end.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Nesting
import Canon.Lemmas.FloerTheory.RectangleSigns.Neck.MovedBorder
import Canon.Lemmas.FloerTheory.RectangleSigns.Normalised.FirstPieces

/-!
# Independence of the middle end

For a system of signs of the triangles over a system on the strips, a strip from `m` to `m'` glued
to the last corner of a triangle `a, b, m` or to the first corner of a triangle `m', c, e` gives
the two pairs of triangles of one rectangle `a, b, c, e`.  Moving the strip along a long neck
carries the one pair to the other, so the signs of gluing over `m` and over `m'` are the same.

## Main results

* `FloerTheory.RectangleSigns.eventually_neckSign_eq`: the two signs are the same at long necks.
* `FloerTheory.RectangleSigns.isNeckSign_middle`: the sign over one end is that over all.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (StripBorder)
open SingularInstanton FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.Signs (TriangleW TriangleE IsTrianglePotential IsTriangleStaticPotential
  IsTriangleModelSign IsTriangleFraming IsTriangleSignSystem SignFunction incomingField
  outgoingField triangleModelMap triangleSpaces triangleTargetSubmodule triangleSectionSubmodule
  triangleEval sideBorder)
open FarFloer.ContactIndependence (triangleForms)
open scoped ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- The forms of a border of the triangle as bounded forms that see a window. -/
theorem exists_triangleForms {g : StripBorder d}
    (hQ : ∀ i, (fun u => g.Q u i) ∈ triangleForms d) :
    ∃ (w : ℝ) (ℓ : Fin g.n → TriangleW d →L[ℝ] ℝ), (∀ i v, ℓ i v = g.Q (rep v) i) ∧
      (∀ i, ∀ u : triangleSectionSubmodule d, g.Q u i = ℓ i ((triangleSpaces d).emb u)) ∧
      ∀ i, IsSeenWithin w (ℓ i) := by
  choose x l hx hl using hQ
  refine ⟨∑ i, |(x i).2|, fun i => (l i).comp (triangleEval two_lt_four four_ne_top (x i)),
    fun i v => ?_, fun i u => ?_, fun i => isSeenWithin_of_eq
      (by rw [puncturedStrip_zero]; exact hx i)
      (Finset.single_le_sum (f := fun i => |(x i).2|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)) (l i) fun v => rfl⟩
  · rw [ContinuousLinearMap.comp_apply, FarFloer.Signs.triangleEval_apply]
    exact (congrFun (hl i) (rep v)).symm
  · rw [ContinuousLinearMap.comp_apply, FarFloer.Signs.triangleEval_apply]
    exact (congrFun (hl i) u).trans (congrArg (l i) (congrFun
      (FarFloer.Signs.rep_triangleSectionEmb two_lt_four four_ne_top u).symm (x i)))

/-- The pieces of two appended borders. -/
theorem append_pieces {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
    {f g : Border U T} :
    (∀ P : Set T, (∀ j, (f.append g).ψ j ∈ P) → (∀ j, f.ψ j ∈ P) ∧ ∀ j, g.ψ j ∈ P) ∧
      ∀ P : Set (U → ℝ), (∀ i, (fun u => (f.append g).Q u i) ∈ P) →
        (∀ i, (fun u => f.Q u i) ∈ P) ∧ ∀ i, (fun u => g.Q u i) ∈ P := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  obtain ⟨m', n', ψ', Q', M'⟩ := g
  refine ⟨fun P h => ⟨fun j => ?_, fun j => ?_⟩, fun P h => ⟨fun i => ?_, fun i => ?_⟩⟩
  · have := h (Fin.castAdd m' j)
    change Fin.append ψ ψ' (Fin.castAdd m' j) ∈ P at this
    rw [Fin.append_left] at this
    exact this
  · have := h (Fin.natAdd m j)
    change Fin.append ψ ψ' (Fin.natAdd m j) ∈ P at this
    rw [Fin.append_right] at this
    exact this
  · have := h (Fin.castAdd n' i)
    change (fun u => Fin.append (Q u) (Q' u) (Fin.castAdd n' i)) ∈ P at this
    simp only [Fin.append_left] at this
    exact this
  · have := h (Fin.natAdd n i)
    change (fun u => Fin.append (Q u) (Q' u) (Fin.natAdd n i)) ∈ P at this
    simp only [Fin.append_right] at this
    exact this

/-- **The border of two appended borders pushed to one side** is that of the two pushed borders,
for forms that read their functions. -/
theorem pushBorder_append_of_forms {U T X Y W E : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup T] [Module ℝ T] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (cut : Y →L[ℝ] E) (res : W →L[ℝ] X) {T0 : Set T}
    (tgt : T0 → Y) (f g : Border U T) (h : ∀ j, (f.append g).ψ j ∈ T0) (hf : ∀ j, f.ψ j ∈ T0)
    (hg : ∀ j, g.ψ j ∈ T0) {ℓ : Fin (f.append g).n → X →L[ℝ] ℝ} {ℓ₁ : Fin f.n → X →L[ℝ] ℝ}
    {ℓ₂ : Fin g.n → X →L[ℝ] ℝ} {j : X → U} (hℓ : ∀ i v, ℓ i v = (f.append g).Q (j v) i)
    (hℓ₁ : ∀ i v, ℓ₁ i v = f.Q (j v) i) (hℓ₂ : ∀ i v, ℓ₂ i v = g.Q (j v) i) :
    pushBorder cut res (fun k => tgt ⟨_, h k⟩) ℓ (f.append g).M =
      (pushBorder cut res (fun k => tgt ⟨_, hf k⟩) ℓ₁ f.M).append
        (pushBorder cut res (fun k => tgt ⟨_, hg k⟩) ℓ₂ g.M) := by
  rw [← pushBorder_append cut res f g]
  obtain ⟨m, n, ψ, Q, M⟩ := f
  obtain ⟨m', n', ψ', Q', M'⟩ := g
  congr 1
  · funext k
    show tgt ⟨Fin.append ψ ψ' k, h k⟩ = _
    induction k using Fin.addCases with
    | left k => simp only [Fin.append_left]; rfl
    | right k => simp only [Fin.append_right]; rfl
  · funext i
    refine ContinuousLinearMap.ext fun v => (hℓ i v).trans ?_
    show Fin.append (Q (j v)) (Q' (j v)) i = _
    induction i using Fin.addCases with
    | left i => simp only [Fin.append_left]; exact (hℓ₁ i v).symm
    | right i => simp only [Fin.append_right]; exact (hℓ₂ i v).symm

variable {a b m m' c e : Fin d → ℝ} {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {t : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d} {sgn : NeckSignFunction d}

/-- The orientation of a rectangle does not see the bracketing of three borders. -/
theorem sgn_append_assoc {T : NeckLength} {φ : Fin 4 → Fin d → ℝ}
    {o : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d (neckHeight_le T) → ℤ}
    (ho : IsRectangleModelSign (neckHeight_le T) φ o) {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : IsRectanglePotential (2 * (T : ℝ)) φ B) {f g k : RectangleBorder d (neckHeight_le T)}
    (h : IsRectangleFraming (f.append (g.append k)) (rectangleModelMap (neckHeight_le T) B)) :
    o B ((f.append g).append k) = o B (f.append (g.append k)) := by
  obtain ⟨h', hrel⟩ := relSign_append_assoc
    (U0 := (⊤ : Submodule ℝ (RectangleW d (neckHeight_le T))))
    (T0 := (⊤ : Submodule ℝ (RectangleE d (2 * (T : ℝ)))))
    (Q0 := boundedForms (RectangleW d (neckHeight_le T)))
    (D := ⇑(rectangleModelMap (neckHeight_le T) B))
    ⟨fun x y => map_add (rectangleModelMap (neckHeight_le T) B) (x : RectangleW d _) y,
      fun r x => map_smul (rectangleModelMap (neckHeight_le T) B) r (x : RectangleW d _)⟩ h
  have key := ho.mul_relSign B _ _ hB h' h
  rw [hrel, mul_one] at key
  exact key.symm

/-- **The signs of gluing over two middle ends are the same** at long necks. -/
theorem eventually_neckSign_eq (ht : IsTriangleSignSystem s t) (ha : IsGeneric a)
    (hb : IsGeneric b) (hm : IsGeneric m) (hm' : IsGeneric m') (hc : IsGeneric c) (he : IsGeneric e)
    (hs : ∀ T : NeckLength, IsRectangleModelSign (neckHeight_le T) ![a, b, c, e] (sgn T))
    {κ κ' : NeckLength → ℤ} (hκ : IsNeckSign a b m c e (t a b m) (t m c e) sgn κ)
    (hκ' : IsNeckSign a b m' c e (t a b m') (t m' c e) sgn κ') :
    ∀ᶠ T in atTop, κ' T = κ T := by
  -- the three pieces
  obtain ⟨R₁, S₁, hS₁, k₁⟩ := FarFloer.Signs.exists_static_trianglePotential a b m
  obtain ⟨R₂, S₂, hS₂, k₂⟩ := FarFloer.Signs.exists_static_trianglePotential m' c e
  obtain ⟨S', hS', k'⟩ := exists_static_potential m m'
  set R := max R₁ (max R₂ 1)
  have h₁ := k₁.mono (show R₁ ≤ R from le_max_left _ _)
  have h₂ := k₂.mono (show R₂ ≤ R from (le_max_left _ _).trans (le_max_right _ _))
  have h' := k'.mono (show (1 : ℝ) ≤ R from (le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨f, hf⟩ := FarFloer.Signs.exists_isTriangleFraming ha hb hm hS₁
  obtain ⟨f'', hf''⟩ := FarFloer.Signs.exists_isTriangleFraming hm' hc he hS₂
  obtain ⟨f', hf'⟩ := (realisation d).exists_framing
    ((FloerAnalysis.Orientation.stripModel d).realises _ _ _ hm hm' hS')
    ((FloerAnalysis.Orientation.stripModel d).isFredholm _ _ _ hm hm' hS')
  -- the time of the strip
  obtain ⟨U₁, hmove⟩ := exists_sign_eq_moved_strip ha hb hm hm' hc he hs hS₁ h₁ hS' h' hS₂ h₂
    hf hf' hf''
  obtain ⟨A₁, hout⟩ := ht.outgoing a b m m' ha hb hm hm' R S₁ S' f f' hS₁ h₁ hS' h' hf hf'
  obtain ⟨A₂, hin⟩ := ht.incoming m m' c e hm hm' hc he R S' S₂ f' f'' hS' h' hS₂ h₂ hf' hf''
  obtain ⟨L₁, hX⟩ := FarFloer.Signs.exists_isTrianglePotential_outgoing a b m m' R
  obtain ⟨L₂, hY⟩ := FarFloer.Signs.exists_isTrianglePotential_incoming m m' c e R
  obtain ⟨U, u₁, u₂, u₃, u₄, u₅, u0⟩ : ∃ U, U₁ ≤ U ∧ A₁ ≤ U ∧ A₂ ≤ U ∧ L₁ ≤ U ∧ L₂ ≤ U ∧
      (0 : ℝ) ≤ U :=
    ((eventually_ge_atTop U₁).and ((eventually_ge_atTop A₁).and ((eventually_ge_atTop A₂).and
      ((eventually_ge_atTop L₁).and ((eventually_ge_atTop L₂).and
        (eventually_ge_atTop (0 : ℝ))))))).exists
  obtain ⟨hXp, hXs⟩ := hX U u₄ S₁ S' hS₁ h₁ hS' h'
  obtain ⟨hYp, hYs⟩ := hY U u₅ S' S₂ hS' h' hS₂ h₂
  rw [FarFloer.Signs.sideField_one] at hXp hXs
  rw [FarFloer.Signs.sideField_neg_one] at hYp hYs
  obtain ⟨hfX, vX⟩ := hout U u₂
  obtain ⟨hfY, vY⟩ := hin U u₃
  rw [← FarFloer.Signs.sideBorder_one] at hfX vX
  rw [← FarFloer.Signs.sideBorder_neg_one] at hfY vY
  -- their forms
  obtain ⟨wX, ℓl, hℓl, kl, wl⟩ := exists_triangleForms hfX.2.1
  obtain ⟨wY, ℓY, hℓY, kY, wY'⟩ := exists_triangleForms hfY.2.1
  obtain ⟨hψr, hψt⟩ := append_pieces.1 _ hfY.1
  obtain ⟨hQr, -⟩ := append_pieces.2 _ hfY.2.1
  obtain ⟨-, ℓr, hℓr, -, -⟩ := exists_triangleForms hQr
  obtain ⟨wf, ℓf, hℓf, kf, wf'⟩ := exists_triangleForms hf.2.1
  obtain ⟨wt, ℓt, hℓt, kt, wt'⟩ := exists_triangleForms hf''.2.1
  -- the two glued families
  have hR' : R ≤ 2 * U + R := by linarith
  have hL := isGluedPotential_gluedPotential hXp hS₂ hXs (h₂.mono hR')
  have hM := isGluedPotential_gluedPotential hS₁ hYp (h₁.mono hR') hYs
  set wR := max wf wY
  filter_upwards [hmove U u₁ hfX.1 hψr ℓl ℓf ℓr ℓt hℓl hℓf hℓr hℓt,
    hκ S₁ _ _ hS₁ hYp hM f _ hf hfY ℓf ℓY wR kf kY (fun i => (wf' i).mono (le_max_left _ _))
      (fun i => (wY' i).mono (le_max_right _ _)),
    hκ' _ S₂ _ hXp hS₂ hL _ f'' hfX hf'' ℓl ℓt (max wX wt) kl kt
      (fun i => (wl i).mono (le_max_left _ _)) (fun i => (wt' i).mono (le_max_right _ _)),
    eventually_isRectangleFraming_neck ha hb hm hc he hS₁ hYp hM hf hfY kf kY (w := wR)
      (fun i => (wf' i).mono (le_max_left _ _)) fun i => (wY' i).mono (le_max_right _ _)]
    with T hT e e' hT'
  obtain ⟨hB, hfr⟩ := hT'
  rw [pushBorder_append_of_forms (trianglePatching d T).cutE' (trianglePatching d T).resW'
    (T0 := (triangleTargetSubmodule d : Set (ℝ × ℝ → Fin d → ℂ)))
    (fun x => (triangleSpaces d).tgt x)
    _ _ hfY.1 hψr hψt (j := fun v => rep v) hℓY hℓr hℓt] at hfr
  rw [neckValue, pushBorder_append_of_forms (trianglePatching d T).cutE'
    (trianglePatching d T).resW'
    (T0 := (triangleTargetSubmodule d : Set (ℝ × ℝ → Fin d → ℂ)))
    (fun x => (triangleSpaces d).tgt x)
    _ _ hfY.1 hψr hψt (j := fun v => rep v) hℓY hℓr hℓt, ← sgn_append_assoc (hs T) hB hfr,
    ← hT] at e
  rw [← e', ← e, neckValue]
  refine congrArg _ ?_
  simp only [pieceValue, vX, vY, one_mul, FarFloer.Signs.append_level,
    FarFloer.Signs.sideBorder_level]
  ring

/-- **The sign of gluing over one middle end is that over every other.** -/
theorem isNeckSign_middle (ht : IsTriangleSignSystem s t)
    (ha : IsGeneric a) (hb : IsGeneric b) (hm : IsGeneric m) (hm' : IsGeneric m')
    (hc : IsGeneric c) (he : IsGeneric e)
    (hs : ∀ T : NeckLength, IsRectangleModelSign (neckHeight_le T) ![a, b, c, e] (sgn T))
    {κ : NeckLength → ℤ} (hκ : IsNeckSign a b m c e (t a b m) (t m c e) sgn κ) :
    IsNeckSign a b m' c e (t a b m') (t m' c e) sgn κ := by
  obtain ⟨R₁, S₁, hS₁, k₁⟩ := FarFloer.Signs.exists_static_trianglePotential a b m'
  obtain ⟨R₂, S₂, hS₂, k₂⟩ := FarFloer.Signs.exists_static_trianglePotential m' c e
  obtain ⟨κ', -, hκ'⟩ := exists_isNeckSign ha hb hm' hc he (ht.isModelSign a b m' ha hb hm')
    (ht.isModelSign m' c e hm' hc he) hs hS₁ hS₂ (isGluedPotential_gluedPotential hS₁ hS₂
      (k₁.mono (le_max_left R₁ R₂)) (k₂.mono (le_max_right R₁ R₂)))
  intro U V B hU hV hB g g' hg hg' ℓ ℓ' w q q' hw hw'
  filter_upwards [eventually_neckSign_eq ht ha hb hm hm' hc he hs hκ hκ',
    hκ' U V B hU hV hB g g' hg hg' ℓ ℓ' w q q' hw hw'] with T h h'
  rw [h', h]

end FloerTheory.RectangleSigns

end
