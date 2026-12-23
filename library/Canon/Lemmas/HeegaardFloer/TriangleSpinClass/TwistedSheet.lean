/-
Twisted fields over a handlebody.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.ClosedExtension
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.HandlebodySheet

/-!
# Twisted fields over a handlebody

Let a vector field of a closed three-manifold be a positive normal of the complex tangencies deep in
a handlebody.  Every factor of the lift of the sheet near the boundary of the handlebody is that of
another field, equal to the given one near the boundary.

## Main result

* `FloerAnalysis.TriangleSpinClass.exists_twisted_sheet`: the field and the sheet.
-/

open scoped Manifold ContDiff Topology
open Set Function PoleDegree FloerAnalysis.SpinClass

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

open FloerTheory.NegativeDefinite

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {S : AlmostComplexPair oX}
  {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {w : ∀ q : M, TangentSpace (𝓡 3) q} {g : ℕ}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}

omit [T2Space M] [CompactSpace M] in
/-- Positive normals with given coordinates in a positive frame. -/
theorem isNormal_of_frameVector (ho : IsRightHanded o he) {j : M → X} (hj : IsBoundaryPiece j)
    {x : M} {n : ℝ × ℂ} (hn : IsPositiveNormalAt o j S.J x (frameVector e x n)) :
    IsNormal (S.J (j x)) (sheetFrame e j x) n := by
  have h1 := isNormal_of_isPositiveNormalAt ho (hj.2.2.1 x) (S.isAlmostComplex.2 0
    ⟨le_rfl, zero_le_one⟩ (j x) fun hx => disjoint_left.1 (𝓡∂ 4).disjoint_interior_boundary
      (S.isInterior _ hx) (hj.2.2.2 x)).1 hn
  rwa [frameMap_apply, frameCoord_frameVector] at h1

/-- **Twisting a field over a handlebody.**  Let a field be a positive normal of the complex
tangencies over the closed part `K` of a handlebody `H`.  Its sheet over `H` is changed in the open
set `W₁` by the factor `u` of the lift on the rest `L` of `H`. -/
theorem exists_twisted_sheet (ho : IsRightHanded o he) {j : M → X} (hj : IsBoundaryPiece j)
    (G : LowerFlow w g) {H W₁ W₂ K L : Set M} (hG : G.below = H) (hW₁ : IsOpen W₁)
    (hW₂ : IsOpen W₂) (hW : W₁ ∪ W₂ = univ) (hK : IsClosed K) (hWK : W₁ ⊆ K) (hL : IsClosed L)
    (hLH : L ⊆ H) (hWL : W₁ ∩ W₂ ⊆ L) (hH : H ⊆ W₁ ∪ L) {f : M → ℝ × ℂ} (hf : Continuous f)
    (hf0 : ∀ x, f x ≠ 0) (hfS : ∀ x ∈ K, IsPositiveNormalAt o j S.J x (frameVector e x (f x)))
    {u : M → Circle} (hu : ContinuousOn u L) :
    ∃ (f' : M → ℝ × ℂ) (n n' : H → ℝ × ℂ) (s s' : H → ℂ × ℂ), Continuous f' ∧ (∀ x, f' x ≠ 0) ∧
      EqOn f' f W₁ᶜ ∧ EqOn f' f L ∧
      IsSheet S (fun a : H => j a) (fun a => sheetFrame e j a) n s ∧
      (∀ S' : AlmostComplexPair oX, (∀ x ∈ L, S'.J (j x) = S.J (j x)) →
        (∀ x ∈ W₁, IsPositiveNormalAt o j S'.J x (frameVector e x (f' x))) →
          IsSheet S' (fun a : H => j a) (fun a => sheetFrame e j a) n' s') ∧
      ∀ a : H, (a : M) ∈ L → n' a = n a ∧ s' a = (u a * (s a).1, u a * (s a).2) := by
  classical
  have hp (S : AlmostComplexPair oX) (q : M) : j q ∉ S.punctures := fun hq =>
    disjoint_left.1 (𝓡∂ 4).disjoint_interior_boundary (S.isInterior _ hq) (hj.2.2.2 q)
  obtain ⟨n, s, hs, hn⟩ := exists_isSheet_below (S := S) G hG (p := fun a : H => j a)
    (ℓ := fun a => sheetFrame e j a) (fun y => (continuous_sheetFrame he hj.1 y).comp
      continuous_subtype_val) (fun a => injective_sheetFrame he (hj.2.2.1 a)) (fun a => hp S a)
    (hK.preimage continuous_subtype_val) (hf.comp continuous_subtype_val)
    fun a ha => isNormal_of_frameVector ho hj (hfS a ha)
  let N : M → ℝ × ℂ := extend Subtype.val n 0
  let T : M → ℂ × ℂ := extend Subtype.val s 0
  have hN (a : H) : N a = n a := Subtype.val_injective.extend_apply _ _ _
  have hT (a : H) : T a = s a := Subtype.val_injective.extend_apply _ _ _
  have hNc : ContinuousOn N H := continuousOn_iff_continuous_domRestrict.2
    (hs.continuous_normal.congr fun a => (hN a).symm)
  have hTc : ContinuousOn T H := continuousOn_iff_continuous_domRestrict.2
    (hs.continuous_lift.congr fun a => (hT a).symm)
  replace hTc := hTc.mono hLH
  have huc : ContinuousOn (fun x => (u x : ℂ)) L := continuous_subtype_val.comp_continuousOn hu
  obtain ⟨n', s', hn', hs', h0, h1, hnL, hsL⟩ := exists_isSpinor_extension hL (hNc.mono hLH)
    (s := fun x => (u x * (T x).1, u x * (T x).2)) ((huc.mul hTc.fst).prodMk (huc.mul hTc.snd))
    (fun x hx => (hN ⟨x, hLH hx⟩).trans_ne (hs.isNormal _).ne_zero) fun x hx => by
      obtain ⟨h2, h3⟩ := hs.isSpinor ⟨x, hLH hx⟩
      rw [← hN, ← hT] at h2
      rw [← hT] at h3
      refine ⟨h2.mul _, fun h4 => h3 ?_⟩
      have h5 := Circle.coe_ne_zero (u x)
      exact Prod.ext ((mul_eq_zero.1 (congrArg Prod.fst h4)).resolve_left h5)
        ((mul_eq_zero.1 (congrArg Prod.snd h4)).resolve_left h5)
  have hfL (x : M) (hx : x ∈ L) (hxW : x ∈ W₁) : n' x = f x :=
    (hnL hx).trans ((hN ⟨x, hLH hx⟩).trans (hn (hWK hxW)))
  refine ⟨fun x => if x ∈ W₁ then n' x else f x, n, fun a => n' a, s, fun a => s' a,
    continuous_iff_continuousAt.2 fun x => ?_, fun x => ?_, fun x hx => if_neg hx, fun x hx => ?_,
    hs, fun S' hL' hW' => ?_, fun a ha => ⟨(hnL ha).trans (hN a), (hsL ha).trans
      (congrArg (fun t : ℂ × ℂ => ((u a * t.1, u a * t.2) : ℂ × ℂ)) (hT a))⟩⟩
  · rcases hW.ge (mem_univ x) with hx | hx
    · refine hn'.continuousAt.congr ?_
      filter_upwards [hW₁.mem_nhds hx] with y hy using (if_pos hy).symm
    · refine hf.continuousAt.congr ?_
      filter_upwards [hW₂.mem_nhds hx] with y hy
      split_ifs with hy'
      exacts [(hfL y (hWL ⟨hy', hy⟩) hy').symm, rfl]
  · beta_reduce
    split_ifs
    exacts [h0 x, hf0 x]
  · by_cases hx' : x ∈ W₁
    exacts [(if_pos hx').trans (hfL x hx hx'), if_neg hx']
  · refine ⟨hs.continuous_frame, hs.injective, fun a => hp S' a, hn'.comp continuous_subtype_val,
      fun a => ?_, hs'.comp continuous_subtype_val, fun a => h1 a⟩
    by_cases ha : (a : M) ∈ W₁
    · have h2 := isNormal_of_frameVector ho hj (hW' a ha)
      beta_reduce at h2
      rwa [if_pos ha] at h2
    · have h2 := (hH a.2).resolve_left ha
      rw [hL' a h2, hnL h2, hN]
      exact hs.isNormal a

end FloerAnalysis.TriangleSpinClass
