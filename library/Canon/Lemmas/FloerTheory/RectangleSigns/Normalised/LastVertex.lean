/-
The sign of gluing at the last vertex is one for systems with the neck sign one.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TurnConstant
import Canon.Lemmas.FloerTheory.RectangleSigns.Normalised.FirstPieces
import Canon.Lemmas.FloerTheory.RectangleSigns.Normalised.OuterPath
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndSignExists

/-!
# The last vertex of a long rectangle

Orientations of long rectangles with the sign one at the neck, for triangles whose orientations
multiply with the sign one at the last corner, have the sign one at the last vertex.  A strip
glued to the second triangle has the value of the neck while it is near, keeps it while it moves
out, and far out its pushed border is a block of the end.

## Main results

* `FloerTheory.RectangleSigns.exists_vertexValue_outer`: the value of the vertex far out.
* `FloerTheory.RectangleSigns.eventually_lastVertexSign_eq_one`: the sign is one.
-/

open MeasureTheory Set Filter Topology
open HeegaardFloer (strip StripBorder)
open SingularInstanton FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.Signs (Patching TriangleW TriangleE SignFunction IsTrianglePotential
  IsTriangleStaticPotential IsTriangleModelSign IsTriangleFraming IsOutgoingSign triangleSpaces
  triangleSectionSubmodule outgoingField sideBorder sideShift movedTarget movedTarget_mem
  sideBorder_one sideField_one)
open scoped ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {a b m c e e' : Fin d → ℝ} {R : ℝ}
  {S₁ S₂ S' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- The signs of reordering of three pieces cancel. -/
theorem value_eq_one_of_products {o o₀ p₁ p₂ p : ℤ} (h₁ : p₁ = 1 ∨ p₁ = -1)
    (h₂ : p₂ = 1 ∨ p₂ = -1) (m₁ m₂ n₂ m₃ n₃ : ℕ)
    (e₁ : o * ((-1) ^ (m₁ * ((m₂ + m₃) + (n₂ + n₃))) *
      (p₁ * (1 * ((-1) ^ (m₂ * (m₃ + n₃)) * (p₂ * p))))) = 1)
    (e₂ : o₀ * ((-1) ^ (m₁ * (m₂ + n₂)) * (p₁ * p₂)) = 1) :
    o * ((-1) ^ ((m₁ + m₂) * (m₃ + n₃)) * (o₀ * p)) = 1 := by
  have hD : (-1 : ℤ) ^ (m₁ * ((m₂ + m₃) + (n₂ + n₃))) * (-1) ^ (m₂ * (m₃ + n₃)) *
      (-1) ^ (m₁ * (m₂ + n₂)) = (-1) ^ ((m₁ + m₂) * (m₃ + n₃)) := by
    rw [← pow_add, ← pow_add, show m₁ * ((m₂ + m₃) + (n₂ + n₃)) + m₂ * (m₃ + n₃) +
      m₁ * (m₂ + n₂) = (m₁ + m₂) * (m₃ + n₃) + 2 * (m₁ * (m₂ + n₂)) by ring, pow_add, pow_mul]
    simp
  have h := congrArg₂ (· * ·) e₁ e₂
  rw [← hD]
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> linear_combination h

section Points

variable {n₁ n₂ : ℕ} {x₁ : Fin n₁ → ℝ × ℝ} {x₂ : Fin n₂ → ℝ × ℝ} {r : ℝ} {T : NeckLength}

/-- Pushed evaluations near the origins of the two triangles evaluate on the rectangle. -/
theorem exists_points_neckBorder
    (hx₁ : ∀ i, x₁ i ∈ puncturedStrip ({0} : Finset ℝ) ∧ |(x₁ i).2| ≤ r)
    (hx₂ : ∀ i, x₂ i ∈ puncturedStrip ({0} : Finset ℝ) ∧ |(x₂ i).2| ≤ r) (hr : 4 * r ≤ T)
    (p₁ : Fin n₁ → (Fin d → ℂ) →L[ℝ] ℝ) (p₂ : Fin n₂ → (Fin d → ℂ) →L[ℝ] ℝ)
    (i : Fin (n₁ + n₂)) : ∃ w ∈ puncturedStrip ({0, 2 * (T : ℝ)} : Finset ℝ),
      ∃ k : (Fin d → ℂ) →L[ℝ] ℝ, ∀ u : RectangleW d (neckHeight_le T),
        Fin.append (fun i => p₁ i (rep ((trianglePatching d T).resW u) (x₁ i)))
          (fun i => p₂ i (rep ((trianglePatching d T).resW' u) (x₂ i))) i = k (rep u w) := by
  have hT : (4 : ℝ) < T := T.2
  induction i using Fin.addCases with
  | left i =>
    refine ⟨x₁ i, ?_, p₁ i, fun u => ?_⟩
    · simpa [moveTime, glueShift] using mem_puncturedStrip_neck (k := false)
        (isLongNeck_neckLength T) (gluePunctures_triangles (T : ℝ)) (w := r) hr (hx₁ i).1
        (hx₁ i).2
    · rw [Fin.append_left]
      exact congrArg (p₁ i) ((rep_trianglePatching_res (hx₁ i).1 u).1
        (by linarith [(hx₁ i).2, le_abs_self (x₁ i).2]))
  | right i =>
    refine ⟨((x₂ i).1, (x₂ i).2 + 2 * (T : ℝ)), ?_, p₂ i, fun u => ?_⟩
    · simpa [moveTime, glueShift] using mem_puncturedStrip_neck (k := true)
        (isLongNeck_neckLength T) (gluePunctures_triangles (T : ℝ)) (w := r) hr (hx₂ i).1
        (hx₂ i).2
    · rw [Fin.append_right]
      exact congrArg (p₂ i) ((rep_trianglePatching_res (hx₂ i).1 u).2
        (by linarith [(hx₂ i).2, neg_abs_le (x₂ i).2]))

end Points

/-- A point of the strip read late at the last corner is off the origin. -/
theorem mem_puncturedStrip_zero_of_one_le {x : ℝ × ℝ} (hx : x ∈ strip) {V : ℝ}
    (hV : 1 ≤ x.2 + sideShift 1 V) :
    (x.1, x.2 + sideShift 1 V) ∈ puncturedStrip ({0} : Finset ℝ) := by
  refine FarFloer.Signs.mem_puncturedStrip_iff.2 ⟨⟨hx.1, mem_univ _⟩, fun c hc he => ?_⟩
  have h0 : x.2 + sideShift 1 V = c := (Prod.ext_iff.1 he).2
  rw [Finset.mem_singleton.1 hc] at h0
  linarith

/-- **The value of a vertex with the strip far out.**  The sign of the vertex is the value of
the pushed border of the strip beside any framing that evaluates at points. -/
theorem exists_vertexValue_outer {s : SignFunction d} {T : NeckLength}
    {o o' : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) →
      RectangleBorder d (neckHeight_le T) → ℤ} {κ : ℤ}
    (hκ : IsVertexSign 1 (neckHeight_le T) ![a, b, c, e] ![a, b, c, e'] e e' s o o' κ)
    (h₁ : IsTriangleStaticPotential a b m R S₁) (h₂ : IsTriangleStaticPotential m c e R S₂)
    (hS' : IsPotential e e' S') (h' : IsStatic e e' R S') (hT : 2 * R + 2 ≤ (T : ℝ))
    (hB₀ : IsRectanglePotential (2 * (T : ℝ)) ![a, b, c, e] (gluedPotential T S₁ S₂)) {V₀ : ℝ}
    (hpot : ∀ V ≥ V₀, IsRectanglePotential (2 * (T : ℝ)) ![a, b, c, e']
      (gluedPotential T S₁ (outgoingField S₂ S' V)))
    {f : RectangleBorder d (neckHeight_le T)}
    (hf : IsRectangleFraming f (rectangleModelMap (neckHeight_le T) (gluedPotential T S₁ S₂)))
    (hfp : ∀ i, ∃ w ∈ puncturedStrip ({0, 2 * (T : ℝ)} : Finset ℝ),
      ∃ k : (Fin d → ℂ) →L[ℝ] ℝ, ∀ u, f.Q u i = k (rep u w))
    {g : StripBorder d} (hg : IsModelFraming g S') {y : Fin g.n → ℝ × ℝ}
    {q : Fin g.n → (Fin d → ℂ) →L[ℝ] ℝ} (hy : ∀ i, y i ∈ strip)
    (hgQ : ∀ i u, g.Q u i = q i (u (y i))) :
    ∃ V ≥ V₀, o' (gluedPotential T S₁ (outgoingField S₂ S' V))
        (f.append (pushBorder (trianglePatching d T).cutE' (trianglePatching d T).resW'
          (fun j => (triangleSpaces d).tgt
            ⟨movedTarget 1 V (g.ψ j), movedTarget_mem (hg.1 j) 1 V⟩)
          (fun i => ((q i).comp (pointEval two_lt_four four_ne_top
            ((y i).1, (y i).2 + sideShift 1 V)) : TriangleW d →L[ℝ] ℝ)) g.M)) *
      pieceValue (o (gluedPotential T S₁ S₂)) (s S') f g = κ := by
  choose w hw k hk using hfp
  obtain ⟨Ce, hCe⟩ := exists_isPatched_outerStrip_end (e' := e') h₁ h₂ hS' h' hT hB₀
  obtain ⟨η, hη, hvertex⟩ := hκ _ S' hB₀ hS' f g
    ⟨hf.1, fun i => ⟨w i, hw i, k i, funext (hk i)⟩, hf.2.2⟩ hg
    (fun i => (k i).comp (pointEval two_lt_four four_ne_top (w i)))
    (fun i => (q i).comp (pointEval two_lt_four four_ne_top (y i)))
    (fun i u => hk i u)
    (fun i u => (hgQ i _).trans
      (congrArg (q i) (FarFloer.Signs.rep_spacedStrip_emb two_lt_four four_ne_top u (hy i)).symm))
    Ce
  obtain ⟨b₁, hb₁, L₁, hL₁⟩ := exists_isBlock_main (hC := isSpaced_pair (neckHeight_le T))
    two_lt_four four_ne_top f.ψ hw k hη
  choose N hN using fun j =>
    exists_norm_cutE_main_sub_le (hC := isSpaced_pair (neckHeight_le T)) four_ne_top (f.ψ j) hb₁
  obtain ⟨b₂, hb₂, L₂, hL₂⟩ := exists_isBlock_strip (hC := isSpaced_pair (neckHeight_le T))
    two_lt_four four_ne_top (fun j => (FarFloer.Signs.spacedStripRealisation two_lt_four
      four_ne_top).tgt ⟨g.ψ j, hg.1 j⟩) hy q hη
  have hT4 : (4 : ℝ) < T := T.2
  obtain ⟨U, hUv, hUe, hUn, hUN, hUL, hUF⟩ := (hvertex.and ((hCe η hη).and
    ((eventually_all.2 fun j =>
      eventually_norm_outer_movedTarget_sub_le ⟨g.ψ j, hg.1 j⟩ T hb₂).and
    ((eventually_all.2 fun j => eventually_ge_atTop (N j)).and
    ((eventually_ge_atTop (max (max L₁ L₂) (max (max 4 (4 * (∑ i, |(y i).2|) + 2 * (T : ℝ) + 1))
      ((T : ℝ) + V₀)))).and
      (eventually_isFarBelow ({0, 2 * (T : ℝ)} : Finset ℝ))))))).exists
  simp only [max_le_iff] at hUL
  obtain ⟨⟨hUL₁, hUL₂⟩, ⟨hU4, hUy⟩, hUV⟩ := hUL
  have hV : V₀ ≤ U - T := by linarith
  have hy4 : ∀ i, |(y i).2| ≤ U / 4 := fun i => by
    linarith [Finset.single_le_sum (f := fun i => |(y i).2|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)]
  have hGQ : ∀ (i : Fin g.n) (u : RectangleW d (neckHeight_le T)),
      q i (rep ((trianglePatching d T).resW' u) ((y i).1, (y i).2 + sideShift 1 (U - T))) =
        q i (rep u ((y i).1, (y i).2 + sideShift 1 U)) := fun i u => by
    have h1 : 1 ≤ (y i).2 + sideShift 1 (U - T) := by
      simp [sideShift]
      linarith [hy4 i, neg_abs_le (y i).2, abs_nonneg (y i).2,
        Finset.single_le_sum (f := fun i => |(y i).2|) (fun i _ => abs_nonneg _)
          (Finset.mem_univ i)]
    rw [(rep_trianglePatching_res (mem_puncturedStrip_zero_of_one_le (hy i) h1) u).2 (by linarith)]
    simp [sideShift]
    ring_nf
  exact ⟨U - T, hV, hUv hU4 hUF _ (hpot _ hV) (hUe hU4 hUF (hpot _ hV))
    f.ψ f.Q (fun i => (k i).comp (pointEval two_lt_four four_ne_top (w i))) _ _
    (fun i => (q i).comp (pointEval two_lt_four four_ne_top
      ((y i).1, (y i).2 + sideShift 1 U)))
    ⟨fun _ => trivial, fun _ => trivial, fun i => ⟨w i, hw i, k i, funext (hk i)⟩,
      fun i u => hk i u,
      hL₁ 1 U U hUL₁ le_rfl hU4 hUF _ fun j => hN j 1 U U (hUN j) le_rfl hU4 hUF⟩
    ⟨fun j => hg.1 j, fun _ => trivial,
      fun i => ⟨_, (moved_mem_puncturedStrip le_rfl hU4 hUF (hy i) (hy4 i)).1, q i,
        funext fun u => hGQ i u⟩,
      fun i u => hGQ i u, hL₂ 1 U U hUL₂ le_rfl hU4 hUF _ fun j => hUn j hU4 hUF⟩⟩

/-- **The value near the neck.**  With the strip at a fixed late time the sign one at the neck
gives the orientation of the pushed borders. -/
theorem eventually_outerValue_start {s s₁ s₂ s₂' : SignFunction d} {sgn' : NeckSignFunction d}
    (hn' : IsNeckSign a b m c e' s₁ s₂' sgn' fun _ => 1)
    (hS₁ : IsTrianglePotential a b m S₁) (h₁ : IsTriangleStaticPotential a b m R S₁) {V : ℝ}
    (hV : 0 ≤ V) (hX : IsTrianglePotential m c e' (outgoingField S₂ S' V))
    (kX : IsTriangleStaticPotential m c e' (2 * V + R) (outgoingField S₂ S' V))
    {m₁ n₁ : ℕ} {ψ₁ : Fin m₁ → ℝ × ℝ → Fin d → ℂ} {Q₁ : (ℝ × ℝ → Fin d → ℂ) → Fin n₁ → ℝ}
    {M₁ : Matrix (Fin n₁) (Fin m₁) ℝ}
    (hg₁ : IsTriangleFraming (⟨m₁, n₁, ψ₁, Q₁, M₁⟩ : StripBorder d) S₁)
    {m₂ n₂ : ℕ} {ψ₂ : Fin m₂ → ℝ × ℝ → Fin d → ℂ} {Q₂ : (ℝ × ℝ → Fin d → ℂ) → Fin n₂ → ℝ}
    {M₂ : Matrix (Fin n₂) (Fin m₂) ℝ}
    (hψ₂ : ∀ j, ψ₂ j ∈ FarFloer.Signs.triangleTargetSubmodule d)
    {m' n' : ℕ} {ψ' : Fin m' → ℝ × ℝ → Fin d → ℂ} {Q' : (ℝ × ℝ → Fin d → ℂ) → Fin n' → ℝ}
    {M' : Matrix (Fin n') (Fin m') ℝ} (hψ' : ∀ j, ψ' j ∈ targetSubmodule d)
    (hfr : IsTriangleFraming (Border.append (⟨m₂, n₂, ψ₂, Q₂, M₂⟩ : StripBorder d)
      (sideBorder 1 ⟨m', n', ψ', Q', M'⟩ V)) (outgoingField S₂ S' V))
    (hval : s₂' (outgoingField S₂ S' V) (Border.append (⟨m₂, n₂, ψ₂, Q₂, M₂⟩ : StripBorder d)
      (sideBorder 1 ⟨m', n', ψ', Q', M'⟩ V)) = 1 * ((-1) ^ (m₂ * (m' + n')) *
        (s₂ S₂ ⟨m₂, n₂, ψ₂, Q₂, M₂⟩ * s S' ⟨m', n', ψ', Q', M'⟩)))
    {x₁ : Fin n₁ → ℝ × ℝ} {p₁ : Fin n₁ → (Fin d → ℂ) →L[ℝ] ℝ}
    (hQ₁ : ∀ i u, Q₁ u i = p₁ i (u (x₁ i))) {x₂ : Fin n₂ → ℝ × ℝ}
    {p₂ : Fin n₂ → (Fin d → ℂ) →L[ℝ] ℝ} (hQ₂ : ∀ i u, Q₂ u i = p₂ i (u (x₂ i)))
    {y : Fin n' → ℝ × ℝ} {q : Fin n' → (Fin d → ℂ) →L[ℝ] ℝ}
    (hQ : ∀ i u, Q' u i = q i (u (y i))) {r : ℝ}
    (hx₁ : ∀ i, x₁ i ∈ puncturedStrip ({0} : Finset ℝ) ∧ |(x₁ i).2| ≤ r)
    (hz : ∀ i, Fin.append x₂ (fun i => ((y i).1, (y i).2 + sideShift 1 V)) i ∈
        puncturedStrip ({0} : Finset ℝ) ∧
      |(Fin.append x₂ (fun i => ((y i).1, (y i).2 + sideShift 1 V)) i).2| ≤ r) :
    ∀ᶠ T : NeckLength in atTop,
      sgn' T (gluedPotential T S₁ (outgoingField S₂ S' V))
        (neckBorder T (fun j => (triangleSpaces d).tgt ⟨ψ₁ j, hg₁.1 j⟩)
          (Fin.append (fun j => (triangleSpaces d).tgt ⟨ψ₂ j, hψ₂ j⟩) fun j =>
            (triangleSpaces d).tgt ⟨movedTarget 1 V (ψ' j), movedTarget_mem (hψ' j) 1 V⟩)
          (fun i => (p₁ i).comp (pointEval two_lt_four four_ne_top (x₁ i)))
          (fun i => ((Fin.append p₂ q i).comp (pointEval two_lt_four four_ne_top
            (Fin.append x₂ (fun i => ((y i).1, (y i).2 + sideShift 1 V)) i)) :
              TriangleW d →L[ℝ] ℝ)) M₁
          (Matrix.of fun i j => Fin.addCases (fun i₁ => Fin.addCases (M₂ i₁) 0 j)
            (fun i₂ => Fin.addCases 0 (M' i₂) j) i)) *
      ((-1) ^ (m₁ * ((m₂ + m') + (n₂ + n'))) * (s₁ S₁ ⟨m₁, n₁, ψ₁, Q₁, M₁⟩ *
        (1 * ((-1) ^ (m₂ * (m' + n')) * (s₂ S₂ ⟨m₂, n₂, ψ₂, Q₂, M₂⟩ *
          s S' ⟨m', n', ψ', Q', M'⟩))))) = 1 := by
  have hℓ : ∀ i : Fin (n₂ + n'), ∀ u : triangleSectionSubmodule d,
      Fin.append (Q₂ u) (Q' (HeegaardFloer.stripShift (-sideShift 1 V) u)) i =
        ((Fin.append p₂ q i).comp (pointEval two_lt_four four_ne_top
          (Fin.append x₂ (fun i => ((y i).1, (y i).2 + sideShift 1 V)) i)) : TriangleW d →L[ℝ] ℝ)
            ((triangleSpaces d).emb u) := fun i u => by
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      refine (hQ₂ i _).trans ?_
      simp [triangleSpaces, FarFloer.Signs.triangleRealisation,
        FarFloer.Signs.rep_triangleSectionEmb]
    | right i =>
      rw [Fin.append_right]
      refine (hQ i _).trans ?_
      simp [triangleSpaces, FarFloer.Signs.triangleRealisation,
        FarFloer.Signs.rep_triangleSectionEmb, HeegaardFloer.stripShift]
  have hN := hn' S₁ _ _ hS₁ hX
    (isGluedPotential_gluedPotential hS₁ hX (h₁.mono (le_add_of_nonneg_left (by linarith))) kX)
    _ _ hg₁ hfr (fun i => (p₁ i).comp (pointEval two_lt_four four_ne_top (x₁ i)))
    (fun i => (Fin.append p₂ q i).comp (pointEval two_lt_four four_ne_top
      (Fin.append x₂ (fun i => ((y i).1, (y i).2 + sideShift 1 V)) i))) r
    (fun i u => (hQ₁ i _).trans (by
      simp [triangleSpaces, FarFloer.Signs.triangleRealisation,
        FarFloer.Signs.rep_triangleSectionEmb]))
    hℓ (fun i => isSeenWithin_of_eq (hx₁ i).1 (hx₁ i).2 (p₁ i) fun _ => rfl)
    fun i => isSeenWithin_of_eq (hz i).1 (hz i).2 (Fin.append p₂ q i) fun _ => rfl
  have e'' : (fun j : Fin (m₂ + m') => (triangleSpaces d).tgt
      ⟨Fin.append ψ₂ (fun j => movedTarget 1 V (ψ' j)) j, hfr.1 j⟩) =
      Fin.append (fun j => (triangleSpaces d).tgt ⟨ψ₂ j, hψ₂ j⟩) fun j =>
        (triangleSpaces d).tgt ⟨movedTarget 1 V (ψ' j), movedTarget_mem (hψ' j) 1 V⟩ :=
    funext fun j => by
      induction j using Fin.addCases with
      | left j => simp only [Fin.append_left]
      | right j => simp only [Fin.append_right]
  filter_upwards [hN] with T hT
  rw [← e'', ← hval]
  exact hT

/-- **The sign of gluing at the last vertex is one** for systems with the sign one at the neck,
when the orientations of the triangles multiply with the sign one at their last corner. -/
theorem eventually_lastVertexSign_eq_one {s s₁ s₂ s₂' : SignFunction d}
    {sgn sgn' : NeckSignFunction d} (ha : IsGeneric a) (hb : IsGeneric b) (hm : IsGeneric m)
    (hc : IsGeneric c) (he : IsGeneric e) (he' : IsGeneric e')
    (hs₁ : IsTriangleModelSign a b m s₁) (hs₂ : IsTriangleModelSign m c e s₂)
    (hout : IsOutgoingSign m c e e' s₂ s s₂' 1)
    (hr' : ∀ T, IsRectangleModelSign (neckHeight_le T) ![a, b, c, e'] (sgn' T))
    (hn : IsNeckSign a b m c e s₁ s₂ sgn fun _ => 1)
    (hn' : IsNeckSign a b m c e' s₁ s₂' sgn' fun _ => 1) :
    ∀ᶠ T : NeckLength in atTop, ∀ κ : ℤ, IsVertexSign 1 (neckHeight_le T) ![a, b, c, e]
      ![a, b, c, e'] e e' s (sgn T) (sgn' T) κ → κ = 1 := by
  obtain ⟨R₁, S₁, hS₁, k₁⟩ := FarFloer.Signs.exists_static_trianglePotential a b m
  obtain ⟨R₂, S₂, hS₂, k₂⟩ := FarFloer.Signs.exists_static_trianglePotential m c e
  obtain ⟨S', g, ρ', hS', k', hg, hgw⟩ := FarFloer.Signs.exists_static_framed_windowed he he'
  obtain ⟨g₁, ρ₁, hg₁, hw₁⟩ := FarFloer.Signs.exists_isTriangleFraming_windowed ha hb hm hS₁
  obtain ⟨g₂, ρ₂, hg₂, hw₂⟩ := FarFloer.Signs.exists_isTriangleFraming_windowed hm hc he hS₂
  obtain ⟨m₁, n₁, ψ₁, Q₁, M₁⟩ := g₁
  obtain ⟨m₂, n₂, ψ₂, Q₂, M₂⟩ := g₂
  obtain ⟨m', n', ψ', Q', M'⟩ := g
  choose x₁ p₁ hx₁ hxρ₁ _ hQ₁ using (fun i : Fin n₁ => hw₁.equation i)
  choose x₂ p₂ hx₂ hxρ₂ _ hQ₂ using (fun i : Fin n₂ => hw₂.equation i)
  choose y q hy hyρ hQ using (fun i : Fin n' => hgw.equation i)
  set R := max (max R₁ R₂) 1
  have h₁ := k₁.mono ((le_max_left R₁ R₂).trans (le_max_left _ 1))
  have h₂ := k₂.mono ((le_max_right R₁ R₂).trans (le_max_left _ 1))
  have h' : IsStatic e e' R S' := IsStatic.mono k' (le_max_right _ _)
  obtain ⟨Lp₁, hLp₁⟩ := exists_isRectanglePotential_outerStrip a b m c e e' R
  obtain ⟨Lp₂, hLp₂⟩ := FarFloer.Signs.exists_isTrianglePotential_outgoing m c e e' R
  obtain ⟨Ci, Li, hinv⟩ := exists_inverse_outer hm hc he he' hS₂ h₂ hS' h' hg₂ hg
    (x := x₂) (p := p₂) (fun i u => congrFun (hQ₂ i) u) (y := y) (q := q)
    (fun i u => congrFun (hQ i) u)
  obtain ⟨T₀, hT₀⟩ := hout R S₂ S' ⟨m₂, n₂, ψ₂, Q₂, M₂⟩ ⟨m', n', ψ', Q', M'⟩ hS₂ h₂ hS' h' hg₂ hg
  set V₀ := max (max (max Lp₁ Lp₂) (max Li T₀)) (max R (|ρ'| + 1))
  set r := max (max |ρ₁| |ρ₂|) 1
  have hr : |ρ₁| ≤ r ∧ |ρ₂| ≤ r ∧ 1 ≤ r :=
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      le_max_right _ _⟩
  have hV₀ : ∀ V ≥ V₀, Lp₁ ≤ V ∧ Lp₂ ≤ V ∧ Li ≤ V ∧ T₀ ≤ V ∧ R ≤ V ∧ |ρ'| + 1 ≤ V := by
    intro V hV
    simp only [V₀, ge_iff_le, max_le_iff] at hV
    exact ⟨hV.1.1.1, hV.1.1.2, hV.1.2.1, hV.1.2.2, hV.2.1, hV.2.2⟩
  obtain ⟨hV₀Lp₁, hV₀Lp₂, -, hV₀T, hV₀R, hV₀ρ⟩ := hV₀ V₀ le_rfl
  have hV₀0 : 0 ≤ V₀ := by linarith [abs_nonneg ρ']
  have hshift : ∀ V ≥ V₀, ∀ i, 1 ≤ (y i).2 + sideShift 1 V := fun V hV i => by
    simp [sideShift]
    linarith [neg_abs_le (y i).2, (hV₀ V hV).2.2.2.2.2, hyρ i, le_abs_self ρ', abs_nonneg ρ']
  let e₁ : Fin m₁ → TriangleE d := fun j => (triangleSpaces d).tgt ⟨ψ₁ j, hg₁.1 j⟩
  let e₂ : Fin m₂ → TriangleE d := fun j => (triangleSpaces d).tgt ⟨ψ₂ j, hg₂.1 j⟩
  have hx₁' : ∀ i, x₁ i ∈ puncturedStrip ({0} : Finset ℝ) ∧ |(x₁ i).2| ≤ r := fun i =>
    ⟨by rw [puncturedStrip_zero]; exact hx₁ i, (hxρ₁ i).le.trans ((le_abs_self _).trans hr.1)⟩
  have hx₂' : ∀ i, x₂ i ∈ puncturedStrip ({0} : Finset ℝ) ∧ |(x₂ i).2| ≤ r := fun i =>
    ⟨by rw [puncturedStrip_zero]; exact hx₂ i, (hxρ₂ i).le.trans ((le_abs_self _).trans hr.2.1)⟩
  have hz : ∀ V ≥ V₀, ∀ i, Fin.append x₂ (fun i => ((y i).1, (y i).2 + sideShift 1 V)) i ∈
        puncturedStrip ({0} : Finset ℝ) ∧
      -r ≤ (Fin.append x₂ (fun i => ((y i).1, (y i).2 + sideShift 1 V)) i).2 ∧
      |(Fin.append x₂ (fun i => ((y i).1, (y i).2 + sideShift 1 V)) i).2| ≤
        r + |ρ'| + 2 * |V| := fun V hV i => by
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      exact ⟨(hx₂' i).1, by linarith [(hx₂' i).2, neg_abs_le (x₂ i).2],
        by linarith [(hx₂' i).2, abs_nonneg ρ', abs_nonneg V]⟩
    | right i =>
      simp only [Fin.append_right]
      refine ⟨mem_puncturedStrip_zero_of_one_le (hy i) (hshift V hV i),
        by linarith [hr.2.2, hshift V hV i],
        (abs_add_le _ _).trans ?_⟩
      simp [sideShift, abs_mul]
      linarith [hyρ i, le_abs_self ρ', hr.2.2]
  have hv : ∀ V ≥ V₀, ∀ j, ∀ᵐ p ∂puncturedMeasure ({0} : Finset ℝ), p.2 ≤ -r →
      (Fin.append e₂ fun j => ((triangleSpaces d).tgt
        ⟨movedTarget 1 V (ψ' j), movedTarget_mem (hg.1 j) 1 V⟩ : TriangleE d)) j p = 0 :=
    fun V _ j => by
    induction j using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      exact (ae_tgt_eq_zero_of_windowed hw₂ j (hg₂.1 j)).mono fun p hp h =>
        hp (by linarith [le_abs_self ρ₂, hr.2.1, neg_abs_le p.2])
    | right j =>
      simp only [Fin.append_right]
      exact (ae_tgt_movedTarget_eq_zero ⟨ψ' j, hg.1 j⟩ V).mono fun p hp h =>
        hp (by linarith [hr.2.2])
  have hvc : ∀ j, ContinuousOn (fun V => (Fin.append e₂ fun j => ((triangleSpaces d).tgt
      ⟨movedTarget 1 V (ψ' j), movedTarget_mem (hg.1 j) 1 V⟩ : TriangleE d)) j) (Ici V₀) :=
    fun j => by
    induction j using Fin.addCases with
    | left j =>
      exact (continuousOn_const (c := e₂ j)).congr fun V _ => Fin.append_left _ _ j
    | right j =>
      exact (continuousOn_tgt_movedTarget ⟨ψ' j, hg.1 j⟩ continuousOn_id).congr fun V _ =>
        Fin.append_right _ _ j
  have hzc : ∀ i, ContinuousOn (fun V => ((Fin.append p₂ q i).comp (pointEval two_lt_four
      four_ne_top (Fin.append x₂ (fun i => ((y i).1, (y i).2 + sideShift 1 V)) i)) :
        TriangleW d →L[ℝ] ℝ)) (Ici V₀) := fun i => by
    induction i using Fin.addCases with
    | left i =>
      exact (continuousOn_const (c := ((p₂ i).comp (pointEval two_lt_four four_ne_top (x₂ i)) :
        TriangleW d →L[ℝ] ℝ))).congr fun V _ => by simp
    | right i =>
      refine (continuousOn_comp_pointEval_moved (hy i) (q i) (s := fun V => sideShift 1 V)
        (continuous_const.mul (continuous_const.mul continuous_id)).continuousOn
        fun V hV c hc => ?_).congr fun V _ => by simp
      rw [Finset.mem_singleton.1 hc, sub_zero]
      exact (hshift V hV i).trans (le_abs_self _)
  have hpot : ∀ V ≥ V₀, IsTrianglePotential m c e' (outgoingField S₂ S' V) ∧
      ∀ T : ℝ, 2 * R + 2 ≤ T → IsRectanglePotential (2 * T) ![a, b, c, e']
        (gluedPotential T S₁ (outgoingField S₂ S' V)) := fun V hV =>
    ⟨(hLp₁ V (hV₀ V hV).1 _ le_rfl S₁ S₂ S' hS₁ h₁ hS₂ h₂ hS' h').1,
      fun T hT => (hLp₁ V (hV₀ V hV).1 T hT S₁ S₂ S' hS₁ h₁ hS₂ h₂ hS' h').2⟩
  have hsgn := eventually_sgn_outer_eq ha hb hm hc he' hr' hS₁ h₁ h₂ hS' h'
    (f := ⟨m₁, n₁, ψ₁, Q₁, M₁⟩) hg₁ (x := x₁) (p := p₁) (fun i u => congrFun (hQ₁ i) u)
    (r := r) (V₀ := V₀) (C := Ci) hx₁'
    (fun j => (ae_tgt_eq_zero_of_windowed hw₁ j (hg₁.1 j)).mono fun p hp h =>
      hp (by linarith [le_abs_self ρ₁, hr.1]))
    hV₀R hpot (fun V hV => hinv V (hV₀ V hV).2.2.1 (hpot V hV).1) hv
    (fun V hV i => ⟨(hz V hV i).1, (hz V hV i).2.1⟩) hvc hzc
  obtain ⟨hfr, hval⟩ := hT₀ V₀ hV₀T
  rw [← sideBorder_one (⟨m', n', ψ', Q', M'⟩ : StripBorder d)] at hfr hval
  obtain ⟨hX, kX⟩ := hLp₂ V₀ hV₀Lp₂ S₂ S' hS₂ h₂ hS' h'
  rw [sideField_one] at hX kX
  have hstart := eventually_outerValue_start hn' hS₁ h₁ hV₀0 hX kX hg₁ hg₂.1 hg.1 hfr hval
    (x₁ := x₁) (p₁ := p₁) (fun i u => congrFun (hQ₁ i) u) (x₂ := x₂) (p₂ := p₂)
    (fun i u => congrFun (hQ₂ i) u) (y := y) (q := q) (fun i u => congrFun (hQ i) u)
    (r := r + |ρ'| + 2 * |V₀|)
    (fun i => ⟨(hx₁' i).1, by linarith [(hx₁' i).2, abs_nonneg ρ', abs_nonneg V₀]⟩)
    fun i => ⟨(hz V₀ le_rfl i).1, (hz V₀ le_rfl i).2.2⟩
  let ℓ₁ : Fin n₁ → TriangleW d →L[ℝ] ℝ :=
    fun i => (p₁ i).comp (pointEval two_lt_four four_ne_top (x₁ i))
  let ℓ₂ : Fin n₂ → TriangleW d →L[ℝ] ℝ :=
    fun i => (p₂ i).comp (pointEval two_lt_four four_ne_top (x₂ i))
  have hℓ₁ : ∀ i, ∀ u : triangleSectionSubmodule d,
      Border.Q (⟨m₁, n₁, ψ₁, Q₁, M₁⟩ : StripBorder d) u i = ℓ₁ i ((triangleSpaces d).emb u) :=
    fun i u => (congrFun (hQ₁ i) u).trans (by
      simp [ℓ₁, triangleSpaces, FarFloer.Signs.triangleRealisation,
        FarFloer.Signs.rep_triangleSectionEmb])
  have hℓ₂ : ∀ i, ∀ u : triangleSectionSubmodule d,
      Border.Q (⟨m₂, n₂, ψ₂, Q₂, M₂⟩ : StripBorder d) u i = ℓ₂ i ((triangleSpaces d).emb u) :=
    fun i u => (congrFun (hQ₂ i) u).trans (by
      simp [ℓ₂, triangleSpaces, FarFloer.Signs.triangleRealisation,
        FarFloer.Signs.rep_triangleSectionEmb])
  have hG₀ := isGluedPotential_gluedPotential hS₁ hS₂ h₁ h₂
  have hN₀ := hn S₁ S₂ _ hS₁ hS₂ hG₀ _ _ hg₁ hg₂ ℓ₁ ℓ₂ r hℓ₁ hℓ₂
    (fun i => isSeenWithin_of_eq (hx₁' i).1 (hx₁' i).2 (p₁ i) fun _ => rfl)
    (fun i => isSeenWithin_of_eq (hx₂' i).1 (hx₂' i).2 (p₂ i) fun _ => rfl)
  obtain ⟨hpot₀, C₀, hC₀⟩ := hG₀
  obtain ⟨η₁, hη₁, hframe⟩ := exists_isFraming_neckBorder
    (f := ⟨m₁, n₁, ψ₁, Q₁, M₁⟩) (f' := ⟨m₂, n₂, ψ₂, Q₂, M₂⟩)
    (ℓ := ℓ₁) (ℓ' := ℓ₂) ha hb hm hc he hS₁ hS₂ hg₁ hg₂ hℓ₁ hℓ₂ (le_max_right C₀ 1)
  filter_upwards [hsgn, hstart, hN₀, hpot₀, hC₀ η₁ hη₁,
    tendsto_neckLength.eventually_ge_atTop (max (2 * R + 2) (4 * r))]
    with T hsgn hN₁ hN₀ hB₀ hP₀ hT κ hκ
  simp only [max_le_iff] at hT
  obtain ⟨hTR, hTr⟩ := hT
  have hfb : IsRectangleFraming (neckBorder T e₁ e₂ ℓ₁ ℓ₂ M₁ M₂)
      (rectangleModelMap (neckHeight_le T) (gluedPotential T S₁ S₂)) :=
    hframe η₁ hη₁ le_rfl T _
      (hB₀.isFredholm_index (isGenericEnds_vec ha hb hc he) (neckHeight_le T)).1
      (isPatched_of_le hP₀ (le_max_left _ _)) e₁ e₂
      ⟨isBlock_trianglePatching_first (fun j => (ae_tgt_eq_zero_of_windowed hw₁ j (hg₁.1 j)).mono
          fun p hp h => hp (by linarith [le_abs_self ρ₁, hr.1, le_abs_self p.2, hr.2.2]))
          (fun i => (hx₁' i).1)
          (fun i => by linarith [(hx₁' i).2, le_abs_self (x₁ i).2, hr.2.2]) p₁ hη₁.le,
        isBlock_trianglePatching_second (fun j => (ae_tgt_eq_zero_of_windowed hw₂ j
          (hg₂.1 j)).mono fun p hp h =>
            hp (by linarith [le_abs_self ρ₂, hr.2.1, neg_abs_le p.2, hr.2.2]))
          (fun i => (hx₂' i).1)
          (fun i => by linarith [(hx₂' i).2, neg_abs_le (x₂ i).2, hr.2.2]) p₂ hη₁.le⟩
  obtain ⟨V, hV, hvert⟩ := exists_vertexValue_outer hκ h₁ h₂ hS' h' hTR hB₀
    (fun V hV => (hpot V hV).2 T hTR) hfb (exists_points_neckBorder hx₁' hx₂' hTr p₁ p₂)
    (g := ⟨m', n', ψ', Q', M'⟩) hg (y := y) (q := q) hy fun i u => congrFun (hQ i) u
  obtain ⟨hGf, hGV⟩ := hsgn V hV
  have hforms : (fun i => ((Fin.append p₂ q i).comp (pointEval two_lt_four four_ne_top
      (Fin.append x₂ (fun i => ((y i).1, (y i).2 + sideShift 1 V)) i)) : TriangleW d →L[ℝ] ℝ)) =
      Fin.append ℓ₂ fun i => (q i).comp (pointEval two_lt_four four_ne_top
        ((y i).1, (y i).2 + sideShift 1 V)) := funext fun i => by
    induction i using Fin.addCases <;> simp [ℓ₂]
  have hsplit := congrArg (Border.append (pushBorder (trianglePatching d T).cutE
    (trianglePatching d T).resW e₁ ℓ₁ M₁)) (pushBorder_append (trianglePatching d T).cutE'
      (trianglePatching d T).resW' (⟨m₂, n₂, ψ₂, Q₂, M₂⟩ : StripBorder d) ⟨m', n', ψ', Q', M'⟩
      e₂ (fun j => (triangleSpaces d).tgt
        ⟨movedTarget 1 V (ψ' j), movedTarget_mem (hg.1 j) 1 V⟩)
      ℓ₂ (fun i => (q i).comp (pointEval two_lt_four four_ne_top
        ((y i).1, (y i).2 + sideShift 1 V))))
  rw [← hforms] at hsplit
  have hassoc := (hr' T).append_assoc ((hpot V hV).2 T hTR)
    ((congrArg (fun G => IsRectangleFraming G (rectangleModelMap (neckHeight_le T)
      (gluedPotential T S₁ (outgoingField S₂ S' V)))) hsplit).mp hGf)
  have hone := value_eq_one_of_products (hs₁.eq_one_or _ _ hS₁ hg₁) (hs₂.eq_one_or _ _ hS₂ hg₂)
    m₁ m₂ n₂ m' n' hN₁ hN₀
  refine hvert.symm.trans (Eq.trans ?_ hone)
  exact congrArg₂ (· * ·) ((hassoc.trans (congrArg _ hsplit.symm)).trans hGV) rfl

end FloerTheory.RectangleSigns

end
