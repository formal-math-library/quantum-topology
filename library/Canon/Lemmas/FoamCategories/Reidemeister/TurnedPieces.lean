/-
Pieces of foam turned upside down.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.StackedPieces
import Canon.Lemmas.FoamCategories.Reidemeister.FoamDual

/-!
# Pieces of foam upside down

A foam that is a piece in a disc and walls outside is, upside down, that piece upside down and the
same walls.  So a map that is a sum of pieces has a dual that is the sum of the pieces upside down,
the same whatever lies outside.

* `FoamCat.turnedTerm`: a piece upside down.
* `FoamCat.isRealizedBy_turnedFoam`: it is realised by the foam upside down.
* `FoamCat.exists_isDual_of_isPieceSum`: **the dual of a sum of pieces**.
-/

open GlFoam Triangulation FurtherTheory.Membrane FloerLinks

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {Γ Γ' : PlaneWeb}

namespace IsDual

variable {φ φ₁ : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ'}
  {ψ ψ₁ : StateSpace N ℤ Γ' →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ}

/-- The zero maps are dual. -/
theorem zero : IsDual (0 : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ')
    (0 : StateSpace N ℤ Γ' →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ) :=
  ⟨0, 0, HasColourBlock.zero, HasColourBlock.zero, fun γ γ' => by simp⟩

/-- Sums of dual maps are dual. -/
theorem add (h : IsDual φ ψ) (h₁ : IsDual φ₁ ψ₁) : IsDual (φ + φ₁) (ψ + ψ₁) := by
  obtain ⟨B, C, hB, hC, e⟩ := h
  obtain ⟨B₁, C₁, hB₁, hC₁, e₁⟩ := h₁
  refine ⟨B + B₁, C + C₁, hB.add hB₁, hC.add hC₁, fun γ γ' => ?_⟩
  rw [Matrix.add_apply, Matrix.add_apply, add_mul, add_mul, e, e₁]

/-- Multiples of dual maps are dual. -/
theorem smul (p : SymPoly N ℤ) (h : IsDual φ ψ) : IsDual (p • φ) (p • ψ) := by
  obtain ⟨B, C, hB, hC, e⟩ := h
  refine ⟨_, _, hB.smul p, hC.smul p, fun γ γ' => ?_⟩
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc, mul_assoc, e]

end IsDual

/-- A triangle upside down. -/
noncomputable def turnedTriangle (p : (Fin 3 → (ℝ × ℝ) × ℝ) × ℕ) :
    (Fin 3 → (ℝ × ℝ) × ℝ) × ℕ :=
  (fun i => turnOver (p.1 (-i)), p.2)

/-- A piece of foam upside down. -/
noncomputable def turnedTerm (T : LocalTerm N) : LocalTerm N :=
  (T.coeff, turnedTriangle '' T.pieces, T.dots.map fun d => (turnOver d.1, d.2))

/-- The dots stay strictly between the two ends. -/
theorem hasInnerDots_turnedTerm {T : LocalTerm N} (h : HasInnerDots T) :
    HasInnerDots (turnedTerm T) := by
  intro d hd
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
  obtain ⟨h₀, h₁⟩ := h a ha
  exact ⟨sub_pos.2 h₁, sub_lt_self _ h₀⟩

/-- The points of a foam upside down. -/
theorem foamSupport_turnedFoam (W : FoamBetween Γ Γ') :
    foamSupport (turnedFoam W) = turnOver '' foamSupport W := by
  rw [foamSupport, foamSupport, Set.image_iUnion]
  refine Set.iUnion_congr fun t => ?_
  change Fin W.numTriangles at t
  show convexHull ℝ (Set.range ((upended W.toDecoratedFoam).vertex t)) = _
  rw [range_upended, convexHull_turnOver]

/-- Reflection in the middle plane twice. -/
theorem turnOver_turnOver (v : (ℝ × ℝ) × ℝ) : turnOver (turnOver v) = v :=
  Prod.ext rfl (sub_sub_cancel 1 v.2)

/-- **A piece upside down is realised by the foam upside down.** -/
theorem isRealizedBy_turnedFoam {U : Set (ℝ × ℝ)} {T : LocalTerm N} {W : FoamBetween Γ Γ'}
    (h : T.IsRealizedBy U W) (hsame : webSupport Γ' \ interior U = webSupport Γ \ interior U) :
    (turnedTerm T).IsRealizedBy U (turnedFoam W) := by
  obtain ⟨hp, hw, hc, hi, site, hs, hdec⟩ := h
  have hull : ∀ t : Fin W.numTriangles, convexHull ℝ (Set.range ((turnedFoam W).vertex t)) =
      turnOver '' convexHull ℝ (Set.range (W.vertex t)) := fun t => by
    rw [← convexHull_turnOver, ← range_upended]
    rfl
  refine ⟨?_, fun t ht => ?_, fun x hx => ?_, fun d hd => ?_, ?_⟩
  · show turnedTriangle '' T.pieces = _
    rw [hp]
    ext p
    constructor
    · rintro ⟨q, ⟨t, r, h₁, h₂, h₃⟩, rfl⟩
      refine ⟨t, -r, fun i => h₁ (-i), funext fun i => ?_, h₃⟩
      show turnOver (q.1 (-i)) = turnOver (W.vertex t (-(i + -r)))
      rw [h₂, neg_add, neg_neg]
    · rintro ⟨t, r, h₁, h₂, h₃⟩
      refine ⟨(fun i => W.vertex t (i - r), p.2), ⟨t, -r, fun i => ?_, funext fun i => ?_, h₃⟩,
        Prod.ext (funext fun i => ?_) rfl⟩
      · exact neg_neg i ▸ h₁ (-i)
      · exact congrArg (W.vertex t) (sub_eq_add_neg i r)
      · rw [h₂]
        show turnOver (W.vertex t (-i - r)) = turnOver (W.vertex t (-(i + r)))
        rw [neg_add, sub_eq_add_neg]
  · change Fin W.numTriangles at t
    obtain ⟨i, hi⟩ := ht
    rw [hull]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := hw t ⟨-i, hi⟩ hy
    exact ⟨hsame ▸ h₁, sub_nonneg.2 h₃, sub_le_self _ h₂⟩
  · obtain ⟨⟨h₁, hU⟩, h₂, h₃⟩ := hx
    rw [foamSupport_turnedFoam]
    exact ⟨turnOver x, hc ⟨⟨(hsame.le ⟨h₁, fun h => hU (interior_subset h)⟩).1, hU⟩,
      sub_nonneg.2 h₃, sub_le_self _ h₂⟩, turnOver_turnOver x⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd
    exact hi a ha
  · have n : (turnedTerm T).dots.length = T.dots.length := List.length_map _
    have get : ∀ k : Fin (turnedTerm T).dots.length, (turnedTerm T).dots[k] =
        (turnOver T.dots[Fin.cast n k].1, T.dots[Fin.cast n k].2) := fun k => List.getElem_map _
    refine ⟨fun k => (facetUpended W.toDecoratedFoam).symm (site (Fin.cast n k)),
      fun k => ⟨?_, fun t ht => ?_⟩, fun f => ?_⟩
    · rw [get, foamSupport_turnedFoam]
      exact ⟨_, (hs _).1, rfl⟩
    · change Fin W.numTriangles at t
      rw [get, hull] at ht
      obtain ⟨y, hy, e⟩ := ht
      exact (facetUpended W.toDecoratedFoam).eq_symm_apply.2
        ((hs _).2 t (turnOver_injective e ▸ hy))
    · obtain ⟨t, rfl⟩ := Quot.exists_rep f
      change Fin W.numTriangles at t
      refine (hdec (W.toFoam.facet t)).trans ?_
      simp only [Finset.prod_filter]
      refine (Fintype.prod_equiv (finCongr n) _ _ fun k => ?_).symm
      rw [get]
      classical exact if_congr (facetUpended W.toDecoratedFoam).symm_apply_eq rfl rfl

/-- **The dual of a sum of pieces** is the sum of the pieces upside down. -/
theorem exists_isDual_of_isPieceSum {U : Set (ℝ × ℝ)} {L : List (LocalTerm N)}
    {φ : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ'} (h : IsPieceSum U L φ)
    (hΓ : IsDualWeb N Γ) (hΓ' : IsDualWeb N Γ')
    (hsame : webSupport Γ' \ interior U = webSupport Γ \ interior U) :
    ∃ ψ, IsDual φ ψ ∧ IsPieceSum U (L.map turnedTerm) ψ := by
  induction L generalizing φ with
  | nil =>
    obtain ⟨-, V, -, rfl⟩ := h
    exact ⟨0, by simpa using IsDual.zero, IsPieceSum.nil⟩
  | cons T L ih =>
    obtain ⟨W, φ₀, hd, hW, h₀, rfl⟩ := h.of_cons
    obtain ⟨ψ₀, hψ, hL⟩ := ih h₀
    exact ⟨_, ((isDual_turnedFoam W hΓ hΓ').smul T.coeff).add hψ,
      hL.cons (T := turnedTerm T) (hasInnerDots_turnedTerm hd) (isRealizedBy_turnedFoam hW hsame)⟩

end FoamCat
