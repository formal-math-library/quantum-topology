/-
One sign of the compatible fields at the surface of a filling.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.Proofs.FillingTunnels
import Canon.Lemmas.FloerAnalysis.SpinClass.FrameMap
import Canon.Lemmas.FloerAnalysis.SpinClass.SurfaceSign

/-!
# One sign of all compatible fields

The fields compatible with two bodies cross their common surface from the first to the second,
each increasing along a function of its own.  Where one function increases along a direction the
other does not decrease, so both fields increase the sum of the functions and have the same sign
in a trivialisation.  Hence one sign serves all compatible fields of a filling, whatever their
circles.

## Main results

* `FloerTheory.NegativeDefinite.SpinC.mfderiv_nonneg_of_superlevel`: the comparison.
* `FloerTheory.NegativeDefinite.SpinC.exists_sign_of_compatibleFields`: one sign for all fields.
* `FloerTheory.NegativeDefinite.SpinC.exists_sign_fillingSurface`: the sign of a filling.
-/

open Set Filter Function Topology Manifold
open FloerAnalysis FloerAnalysis.SpinClass
open FloerAnalysis.Surgery (Filling SurfaceCollar)
open HeegaardFloer.IsGeneratorSpinClass (IsCompatibleField)
open FloerAnalysis.Diag (level)
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.NegativeDefinite.SpinC

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- Along a direction in which `f` increases a function at least its level where `f` exceeds its
own does not decrease. -/
theorem mfderiv_nonneg_of_superlevel {f g : M → ℝ} {p : M}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f p) (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g p)
    (hfg : ∀ q, f p < f q → g p ≤ g q) {v : TangentSpace (𝓡 3) p}
    (hv : 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f p v)) :
    0 ≤ (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g p v) := by
  set e := extChartAt (𝓡 3) p
  let v' : EuclideanSpace ℝ (Fin 3) := v
  have hD : ∀ {h : M → ℝ}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h p →
      HasDerivAt (fun s : ℝ => h (e.symm (e p + s • v')))
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p v) 0 := fun {h} hh => by
    have hd : DifferentiableAt ℝ (h ∘ e.symm) (e p) := by
      simpa [e, Function.comp_def, chartAt_self_eq, differentiableWithinAt_univ] using
        hh.differentiableWithinAt_writtenInExtChartAt
    have he : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p = fderiv ℝ (h ∘ e.symm) (e p) := by
      rw [hh.mfderiv]
      simp [e, Function.comp_def, chartAt_self_eq]
      rfl
    rw [he]
    have hl : HasDerivAt (fun s : ℝ => e p + s • v') v' 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v').const_add (e p)
    have h' : HasFDerivAt (h ∘ e.symm) (fderiv ℝ (h ∘ e.symm) (e p)) (e p + (0 : ℝ) • v') := by
      simpa using hd.hasFDerivAt
    exact h'.comp_hasDerivAt 0 hl
  have h0 : e.symm (e p + (0 : ℝ) • v') = p := by
    rw [zero_smul, add_zero, extChartAt_to_inv]
  have hs := hasDerivAt_iff_tendsto_slope.1 (hD hf)
  have ht := hasDerivAt_iff_tendsto_slope.1 (hD hg)
  refine ge_of_tendsto (ht.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))) ?_
  filter_upwards [(hs.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))).eventually (eventually_gt_nhds hv),
    eventually_mem_nhdsWithin] with s hs' (hs0 : 0 < s)
  rw [slope_def_field, h0, sub_zero] at hs' ⊢
  exact div_nonneg (sub_nonneg.2 (hfg _ (sub_pos.1 ((div_pos_iff_of_pos_right hs0).1 hs')))) hs0.le

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [PreconnectedSpace S] [Nonempty S] {ι : S → M}
  {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}

/-- **One sign for all compatible fields** on a connected surface between two bodies that cover
the manifold. -/
theorem exists_sign_of_compatibleFields (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x))
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    {H₁ H₂ : Set M} (hcover : H₁ ∪ H₂ = univ) (hιH : range ι ⊆ H₁ ∩ H₂) :
    ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ ∀ {d : ℕ} (α β : Fin d → Circle → M)
      (w : ∀ q : M, TangentSpace (𝓡 3) q), IsCompatibleField H₁ H₂ α β w →
      ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
        0 < (τ : ℝ) * surfaceTriple ι L w (chartAt ℂ p₀) u := by
  classical
  -- what a compatible field gives
  have data : ∀ {d : ℕ} {α β : Fin d → Circle → M} {w : ∀ q : M, TangentSpace (𝓡 3) q},
      IsCompatibleField H₁ H₂ α β w → ∃ (f : M → ℝ) (c : ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
        (∀ q ∈ H₁ ∩ H₂, f q = c) ∧ (∀ q, c < f q ↔ q ∈ H₂ \ H₁) ∧
        (∀ p, 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (ι p) (w (ι p)))) ∧
        Continuous fun q => L q (w q) := by
    rintro d α β w ⟨hw, a₀, b₀, a, b, f, c, ha, hb, -, -, -, -, hzero, -, hf, hpos,
      ⟨h0, h1, h2⟩, -, -⟩
    refine ⟨f, c, hf, h0, fun q => ⟨fun hq => ?_, h2 q⟩, fun p => hpos _ fun e => ?_,
      hLc.comp hw.continuous⟩
    · by_cases hq1 : q ∈ H₁
      · by_cases hq2 : q ∈ H₂
        · linarith [h0 q ⟨hq1, hq2⟩]
        · linarith [h1 q ⟨hq1, hq2⟩]
      · exact ⟨(hcover.ge (mem_univ q)).resolve_left hq1, hq1⟩
    · rcases (hzero _).1 e with he | he
      exacts [(ha he).2 (hιH ⟨p, rfl⟩).2, (hb he).2 (hιH ⟨p, rfl⟩).1]
  by_cases hex : ∃ (d : ℕ) (α β : Fin d → Circle → M) (w : ∀ q : M, TangentSpace (𝓡 3) q),
      IsCompatibleField H₁ H₂ α β w
  · obtain ⟨d₀, α₀, β₀, w₀, hw₀⟩ := hex
    obtain ⟨f₀, c₀, hf₀, hl₀, hgt₀, hp₀, hc₀⟩ := data hw₀
    obtain ⟨τ, hτ, hsign⟩ := exists_surfaceSign hι hdι hLc hLi hf₀
      (fun p => hl₀ _ (hιH ⟨p, rfl⟩)) hc₀ fun p => (hp₀ p).ne'
    refine ⟨τ, hτ, fun α β w hw p u hu => ?_⟩
    obtain ⟨f, c, hf, hl, hgt, hp, -⟩ := data hw
    have hsum : ∀ (V : ∀ q : M, TangentSpace (𝓡 3) q) (x : S),
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (f₀ + f) (ι x) (V (ι x))) =
          (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f₀ (ι x) (V (ι x))) +
            (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (ι x) (V (ι x))) := fun V x => by
      rw [mfderiv_add ((hf₀ _).mdifferentiableAt (by simp)) ((hf _).mdifferentiableAt (by simp))]
      rfl
    have hcross : ∀ {g g' : M → ℝ} {e e' : ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g →
        ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g' → (∀ q ∈ H₁ ∩ H₂, g q = e) →
        (∀ q ∈ H₁ ∩ H₂, g' q = e') → (∀ q, e < g q ↔ q ∈ H₂ \ H₁) →
        (∀ q, e' < g' q ↔ q ∈ H₂ \ H₁) → ∀ (x : S) (v : TangentSpace (𝓡 3) (ι x)),
          0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (ι x) v) →
            0 ≤ (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g' (ι x) v) :=
      fun {g g' e e'} hg hg' he he' hge hge' x v hv => mfderiv_nonneg_of_superlevel
        ((hg _).mdifferentiableAt (by simp)) ((hg' _).mdifferentiableAt (by simp))
        (fun q hq => by
          rw [he _ (hιH ⟨x, rfl⟩)] at hq
          rw [he' _ (hιH ⟨x, rfl⟩)]
          exact ((hge' q).2 ((hge q).1 hq)).le) hv
    have h := surfaceTriple_mul_pos (L := L) (f := f₀ + f) (c := c₀ + c) (V := w₀) (V' := w)
      hι hdι hLi (hf₀.add hf)
      (fun x => congrArg₂ (· + ·) (hl₀ _ (hιH ⟨x, rfl⟩)) (hl _ (hιH ⟨x, rfl⟩)))
      (fun x => by
        rw [hsum]
        exact add_pos_of_pos_of_nonneg (hp₀ x) (hcross hf₀ hf hl₀ hl hgt₀ hgt x _ (hp₀ x)))
      (fun x => by
        rw [hsum]
        exact add_pos_of_nonneg_of_pos (hcross hf hf₀ hl hl₀ hgt hgt₀ x _ (hp x)) (hp x))
      p hu
    have key : ∀ A B : ℝ, 0 < (τ : ℝ) * A → 0 < A * B → 0 < (τ : ℝ) * B := fun A B hA hAB =>
      pos_of_mul_pos_left (show 0 < (τ : ℝ) * B * (A * A) by nlinarith [mul_pos hA hAB])
        (mul_self_nonneg A)
    exact key _ _ (hsign p u hu) h
  · exact ⟨1, Or.inl rfl, fun α β w hw => absurd ⟨_, α, β, w, hw⟩ hex⟩

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {p q r s : ℤ} [T2Space M] {oM : Manifold.Orientation (𝓡 3) M}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {t : ℕ}

/-- **The sign of a filling.**  At the surface of a filling all fields compatible with its bodies
have one sign in a frame, whatever their circles. -/
theorem exists_sign_fillingSurface [CompactSpace S] (F : Filling oY T p q r s M oM)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {χ : Fin t → EuclideanSpace ℝ (Fin 3) → Y}
    (hχ : Manifold3.TunnelFilling.IsTunnelCharts T.closedTube χ) {X₀ : Type} [TopologicalSpace X₀]
    [T2Space X₀] [CompactSpace X₀] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X₀]
    [IsManifold (𝓡 2) ∞ X₀] {oX : Manifold.Orientation (𝓡 2) X₀} {Col : X₀ × ℝ → Y}
    (hCol : SurfaceCollar oY T χ oX Col) (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X₀) :
    ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ ∀ {d : ℕ} (α β : Fin d → Circle → M)
      (w : ∀ x : M, TangentSpace (𝓡 3) x),
      IsCompatibleField (F.lowerBody χ) (F.upperBody χ) α β w →
      ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
        0 < (τ : ℝ) * surfaceTriple (F.extend ∘ level Col ∘ Φ) (fun x => frameMap he x) w
          (chartAt ℂ p₀) u := by
  obtain ⟨hι, -, hdι, hr⟩ := fillingSurface_spec F hχ hCol Φ
  exact exists_sign_of_compatibleFields hι hdι (continuous_frameMap he) (injective_frameMap he)
    (lowerBody_union_upperBody F hχ) hr.le

end FloerTheory.NegativeDefinite.SpinC

end
