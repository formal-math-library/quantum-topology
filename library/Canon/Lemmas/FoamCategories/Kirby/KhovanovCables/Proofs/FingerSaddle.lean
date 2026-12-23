/-
Fingers that close up over a straight horizontal piece of a link.
-/
import Canon.Bridge.Proofs.KhRTwo.MirrorStep
import Canon.Bridge.Proofs.KhRTwo.Records
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.FlatFinger
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.MirrorCobordism

/-!
# Saddles of fingers

Near a parameter where a link is straight and horizontal the ribbon of its tube lies in a horizontal
plane, and the coordinates of the ribbon are affine there.  So a finger that closes up over a
rectangle of the ribbon is a saddle.

## Main results

* `FoamCat.KirbyColour.exists_isSaddleStep_of_fingerSet`.
-/

open scoped Manifold
open Diagram Set
open KhRTwo (mirrorRecord)
open FurtherProofs.LasagnaAlgebra (mirrorCobordism)

noncomputable section

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {m : Fin n → ℕ}
  {T : Knot.Tube L} {ε : ℝ} {i : Fin n} {y : Parallel m → ℝ} {θ₀ d : ℝ}
  {w : EuclideanSpace ℝ (Fin 3)}

/-- The affine coordinates of the plane along a horizontal vector and its quarter turn. -/
theorem exists_affineEquiv_vertProj (p : EuclideanSpace ℝ (Fin 3)) (hw : 0 < w 0 ^ 2 + w 1 ^ 2)
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      ∀ z, e z = vertProj (p + (b * z 1) • w - (a * z 0) • leftNormal w) := by
  let M : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun z => vertProjL ((b * z 1) • w - (a * z 0) • leftNormal w)
      map_add' := fun z z' => by
        rw [← map_add]
        congr 1
        simp only [PiLp.add_apply]
        module
      map_smul' := fun r z => by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        simp only [PiLp.smul_apply, smul_eq_mul]
        module }
  have hM : Function.Injective M := by
    refine (injective_iff_map_eq_zero M).2 fun z hz => ?_
    have h0 : b * z 1 * w 0 + a * z 0 * w 1 = 0 := by
      simpa [M, vertProjL_apply, vertProj] using congrArg (fun q => q 0) hz
    have h1 : b * z 1 * w 1 - a * z 0 * w 0 = 0 := by
      simpa [M, vertProjL_apply, vertProj] using congrArg (fun q => q 1) hz
    ext j
    fin_cases j
    · exact mul_left_cancel₀ (mul_ne_zero ha hw.ne')
        (by show _ * z 0 = _ * 0; linear_combination w 1 * h0 - w 0 * h1)
    · exact mul_left_cancel₀ (mul_ne_zero hb hw.ne')
        (by show _ * z 1 = _ * 0; linear_combination w 0 * h0 + w 1 * h1)
  refine ⟨(LinearEquiv.ofInjectiveEndo M hM).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ _ (vertProj p)), fun z => ?_⟩
  show vertProjL p + vertProjL _ = vertProjL _
  rw [← map_add, add_sub_assoc]

/-- **A finger that closes up**, or opens, over a rectangle of the ribbon is a saddle step. -/
theorem exists_isSaddleStep_of_fingerSet (hT : T.IsRibbon ε) (hf : IsFlatSpot T i w θ₀ d)
    {X Y : DrawnLink} {S : Knot.LinkCobordism X.link Y.link} {v : ℝ → ℝ → ℝ}
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, (p, t) ∈ S.carrier ↔ p ∈ fingerSet T i y (v t))
    {c ℓ τ : ℝ} (hc : 0 < c) (hc' : c < Real.pi / 2)
    (hcy : ∀ l, c < |Real.arctan (y ⟨i, l⟩)|) (hℓ : 0 < ℓ) (hℓd : ℓ ≤ d) (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hper : ∀ t, Function.Periodic (v t) (2 * Real.pi))
    (hrest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, (∀ k : ℤ, ℓ < |θ - θ₀ - k * (2 * Real.pi)|) → v t θ = v 0 θ)
    (hlt : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, |s| ≤ ℓ → v t (θ₀ + s) < c ^ 2)
    (hprofile : (∀ t ∈ Icc (0 : ℝ) 1, (t < τ → Knot.IsThroughProfile fun q => v t (θ₀ + ℓ * q)) ∧
        (τ < t → Knot.IsCutProfile fun q => v t (θ₀ + ℓ * q))) ∨
      ∀ t ∈ Icc (0 : ℝ) 1, (t < τ → Knot.IsCutProfile fun q => v t (θ₀ + ℓ * q)) ∧
        (τ < t → Knot.IsThroughProfile fun q => v t (θ₀ + ℓ * q))) :
    ∃ s, s.kind = .saddle ∧
      Knot.IsSaddleStep (mirrorRecord X).frame (mirrorRecord Y).frame (mirrorCobordism S) s := by
  obtain ⟨σ, hk, hσ⟩ := FurtherTheorems.TangleCobordism.exists_tracksStatic .saddle
    (mirrorRecord X).frame (mirrorRecord Y).frame
  have hw := hf.horizontal
  have hε := hT.1
  have hrib : ∀ {s}, |s| ≤ ℓ → ∀ x : ℝ, T i (θ₀ + s, (x : ℂ)) =
      L i θ₀ + s • w - (ε * Real.arctan x) • leftNormal w := fun hs x =>
    hf.apply hT (hs.trans hℓd) x
  obtain ⟨e, he⟩ := exists_affineEquiv_vertProj (L i θ₀) hf.sq_add_sq_pos (mul_pos hε hc).ne' hℓ.ne'
  have hc2 : 0 < c ^ 2 := by positivity
  have hle : ∀ {r a : ℝ}, 0 < r → |a| ≤ 1 → |r * a| ≤ r := fun hr ha => by
    rw [abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le ha
  -- the square in the coordinates of the ribbon
  have hrib' : ∀ {z : EuclideanSpace ℝ (Fin 2)} {x : ℝ}, |z 1| ≤ 1 → Real.arctan x = c * z 0 →
      vertProj (T i (θ₀ + ℓ * z 1, (x : ℂ))) = e z := fun {z x} hz hx => by
    rw [hrib (hle hℓ hz), he, hx, mul_assoc]
  have hrun : ∀ {γ : ℝ → ℝ}, Knot.IsThroughProfile γ → Knot.IsThroughProfile fun q => γ q / c ^ 2 :=
    fun h q hq => div_pos (h q hq) hc2
  have hcut : ∀ {γ : ℝ → ℝ}, Knot.IsCutProfile γ → Knot.IsCutProfile fun q => γ q / c ^ 2 := by
    rintro γ ⟨q₁, q₂, h₁, h₂, h₃, h⟩
    refine ⟨q₁, q₂, h₁, h₂, h₃, fun q hq => ?_⟩
    rw [← (h q hq).1, ← (h q hq).2, div_lt_iff₀ hc2, zero_mul, div_eq_zero_iff, or_iff_left hc2.ne']
    exact ⟨Iff.rfl, Iff.rfl⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ (mirrorCobordism S).carrier ↔
      Knot.mirrorMap x ∈ fingerSet T i y (v t) := fun t ht x => hS t ht _
  have hlink : ∀ x, x ∈ (mirrorRecord X).frame.link.carrier ↔
      Knot.mirrorMap x ∈ fingerSet T i y (v 0) := fun x => by
    obtain ⟨δ, hδ, hb⟩ := S.bottom'
    rw [← hS 0 ⟨le_rfl, zero_le_one⟩, (hb 0 hδ).1]
    exact FurtherProofs.LasagnaAlgebra.mem_carrier_mirror X.link x
  -- outside the square the finger rests
  have hout : ∀ t' ∈ Icc (0 : ℝ) 1, ∀ θ x : ℝ, Real.arctan x ^ 2 = v t' θ →
      vertProj (T i (θ, (x : ℂ))) ∉ e '' Knot.unitSquare → ∀ t ∈ Icc (0 : ℝ) 1, v t θ = v 0 θ := by
    intro t' ht' θ x hx h t ht
    refine hrest t ht θ fun k => lt_of_not_ge fun hk => h ?_
    set s := θ - θ₀ - k * (2 * Real.pi) with hs
    have hθ : θ₀ + s = θ - k * (2 * Real.pi) := by rw [hs]; ring
    have hlt' := hlt t' ht' s hk
    rw [hθ, (hper t').sub_int_mul_eq k, ← hx, sq_lt_sq, abs_of_pos hc] at hlt'
    have h₁ : |s / ℓ| ≤ 1 := by rwa [abs_div, abs_of_pos hℓ, div_le_one hℓ]
    refine ⟨!₂[Real.arctan x / c, s / ℓ], ⟨?_, h₁⟩, ?_⟩
    · show |Real.arctan x / c| ≤ 1
      rw [abs_div, abs_of_pos hc, div_le_one hc]
      exact hlt'.le
    · rw [← hrib' (x := x) h₁ (by show _ = c * (Real.arctan x / c); field_simp)]
      show vertProj (T i (θ₀ + ℓ * (s / ℓ), (x : ℂ))) = _
      rw [mul_div_cancel₀ _ hℓ.ne', hθ]
      exact congrArg vertProj ((show Function.Periodic (fun u : ℝ => T i (u, (x : ℂ))) (2 * Real.pi)
        from fun u => T.periodic i u x).sub_int_mul_eq k)
  refine ⟨σ, hk, e, -(L i θ₀ 2), τ, fun q t => v t (θ₀ + ℓ * q) / c ^ 2, hτ.1, hτ.2,
    fun t ht x hx => ?_, fun t ht x hx => ?_, fun t ht q hq => ?_, ?_, hσ⟩
  · have hx' : vertProj (Knot.mirrorMap x) ∉ e '' Knot.unitSquare := by
      rwa [Knot.vertProj_mirrorMap]
    refine (hmem t ht x).trans (Iff.trans (or_congr_right ⟨?_, ?_⟩) (hlink x).symm) <;>
      rintro ⟨θ, u, h, h'⟩
    · exact ⟨θ, u, h.trans (hout t ht θ u h (h' ▸ hx') t ht), h'⟩
    · exact ⟨θ, u, h.trans (hout 0 ⟨le_rfl, zero_le_one⟩ θ u h (h' ▸ hx') t ht).symm, h'⟩
  · obtain ⟨z, ⟨h0, h1⟩, hz⟩ := hx
    have hz0 := hle hc h0
    have hξ : Real.arctan (Real.tan (c * z 0)) = c * z 0 :=
      Real.arctan_tan (by linarith [(abs_le.1 hz0).1]) (by linarith [(abs_le.1 hz0).2])
    set ξ := Real.tan (c * z 0)
    have hs := hle hℓ h1
    have hP : vertProj (Knot.mirrorMap x) = vertProj (T i (θ₀ + ℓ * z 1, (ξ : ℂ))) := by
      rw [Knot.vertProj_mirrorMap, hrib' h1 hξ, hz]
    have hP2 : T i (θ₀ + ℓ * z 1, (ξ : ℂ)) 2 = L i θ₀ 2 := by
      rw [hrib hs]
      simp [hw]
    refine (hmem t ht x).trans ⟨?_, ?_⟩
    · rintro (⟨⟨j, l⟩, θ, h⟩ | ⟨θ, u, h, h'⟩)
      · have hj := hf.clear _ _ _ _ _ (hs.trans hℓd) ((congrArg vertProj h).trans hP)
        obtain ⟨rfl, hy, -⟩ := T.injective hj
        refine absurd (hcy l) (not_lt.2 ?_)
        rw [Complex.ofReal_injective hy, hξ]
        exact hz0
      · have hj := hf.clear _ _ _ _ _ (hs.trans hℓd) ((congrArg vertProj h').trans hP)
        obtain ⟨-, hu, k, hk⟩ := T.injective hj
        refine ⟨?_, z, hz, ?_⟩
        · rw [← hP2, ← hj, h', Knot.mirrorMap_apply_two, neg_neg]
        · rw [eq_div_iff hc2.ne', ← mul_pow, mul_comm, ← hξ, ← Complex.ofReal_injective hu, h,
            ← (hper t).int_mul k (θ₀ + ℓ * z 1), ← hk, add_sub_cancel]
    · rintro ⟨h2, z', hz', hv⟩
      obtain rfl := e.injective (hz'.trans hz.symm)
      refine Or.inr ⟨θ₀ + ℓ * z' 1, ξ, ?_, ?_⟩
      · rw [hξ, mul_pow, hv]
        exact mul_div_cancel₀ _ hc2.ne'
      · refine eq_of_vertProj_eq_of_apply_two_eq hP.symm ?_
        rw [hP2, Knot.mirrorMap_apply_two, h2, neg_neg]
  · rw [div_lt_one hc2]
    exact hlt t ht _ (hle hℓ (abs_le.2 hq))
  · exact hprofile.imp (fun h t ht => (h t ht).imp (hrun ∘ ·) (hcut ∘ ·))
      fun h t ht => (h t ht).imp (hcut ∘ ·) (hrun ∘ ·)

end FoamCat.KirbyColour

end
