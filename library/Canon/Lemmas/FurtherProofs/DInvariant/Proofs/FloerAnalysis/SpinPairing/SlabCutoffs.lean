import Canon.Lemmas.FloerAnalysis.SpinPairing.SlabValue
import Canon.Lemmas.FloerAnalysis.SpinPairing.SlabWindow
import Canon.Lemmas.FloerAnalysis.SpinPairing.SpinorFrame
import Canon.Lemmas.Manifold.FrameCoeff
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.SaddleBox

/-!
# Windows over a slab

Smooth functions on the manifold that are in a box of the slab coordinates a bump, the height times
a jump and the step in the angle (`FurtherProofs.DInvariant.FloerAnalysis.SpinPairing.IsWindow`,
`FurtherProofs.DInvariant.FloerAnalysis.SpinPairing.exists_window`), with the smoothness of
coordinates and normals and the determinant of the frame in coordinates. -/

open scoped Manifold ContDiff Topology Real

open Set Filter Function Manifold Matrix Module PoleDegree EulerVect ComplexConjugate HeegaardFloer
  FurtherProofs.DInvariant.HeegaardFloer FloerAnalysis.SpinClass FloerAnalysis.SpinClass.LowerFlow

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.SpinPairing

open _root_.FloerAnalysis.SpinPairing

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) R3 ∞ e univ}

omit [T2Space M] in
/-- The coordinates of a smooth field are smooth. -/
theorem contMDiff_frameMap_field {u : (x : M) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, R3)) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ fun x => frameMap he x (u x) := by
  let A : (Fin 3 → ℝ) →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.proj 0).prod
    ((ContinuousLinearMap.proj 1).smulRight (1 : ℂ) +
      (ContinuousLinearMap.proj 2).smulRight Complex.I)
  refine ContMDiff.congr (A.contMDiff.comp (contMDiff_frame_coeff he hu)) fun x => ?_
  simp [A, frameMap, mul_comm]

omit [T2Space M] in
/-- The determinant of the frame is that of the coordinates. -/
theorem det_frame_eq_triple (x : M) (v : Fin 3 → TangentSpace (𝓡 3) x) :
    (he.toBasisAt (mem_univ x)).det v =
      triple (frameMap he x (v 0)) (frameMap he x (v 1)) (frameMap he x (v 2)) := by
  rw [← det_stdBasis, Module.Basis.det_apply, Module.Basis.det_apply]
  congr 1
  ext i j
  rw [Module.Basis.toMatrix_apply, Module.Basis.toMatrix_apply]
  have h : (![frameMap he x (v 0), frameMap he x (v 1), frameMap he x (v 2)] : Fin 3 → ℝ × ℂ) j =
      frameMap he x (v j) := by fin_cases j <;> rfl
  have hc : he.coeff i x (v j) = (he.toBasisAt (mem_univ x)).repr (v j) i := by
    simp [IsLocalFrameOn.coeff, mem_univ]
  rw [h, ← hc]
  rcases stdBasis_repr (frameMap he x (v j)) with ⟨h0, h1, h2⟩
  fin_cases i
  all_goals simp_all [frameMap]

/-- The normal is smooth in the pair. -/
theorem contDiffAt_spinorNormal {s : ℂ × ℂ} (hs : s ≠ 0) : ContDiffAt ℝ ∞ spinorNormal s := by
  have h1 : ContDiffAt ℝ ∞ (fun s : ℂ × ℂ => s.1) s := contDiffAt_fst
  have h2 : ContDiffAt ℝ ∞ (fun s : ℂ × ℂ => s.2) s := contDiffAt_snd
  have hc : ∀ {f : ℂ × ℂ → ℂ}, ContDiffAt ℝ ∞ f s → ContDiffAt ℝ ∞ (fun p => conj (f p)) s :=
    fun h => (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp s h
  have hn : ∀ {f : ℂ × ℂ → ℂ}, ContDiffAt ℝ ∞ f s →
      ContDiffAt ℝ ∞ (fun p => Complex.normSq (f p)) s := fun h => by
    simp only [Complex.normSq_eq_norm_sq]
    exact h.norm_sq ℝ
  have hre : ∀ {f : ℂ × ℂ → ℂ}, ContDiffAt ℝ ∞ f s → ContDiffAt ℝ ∞ (fun p => (f p).re) s :=
    fun h => Complex.reCLM.contDiff.contDiffAt.comp s h
  have him : ∀ {f : ℂ × ℂ → ℂ}, ContDiffAt ℝ ∞ f s → ContDiffAt ℝ ∞ (fun p => (f p).im) s :=
    fun h => Complex.imCLM.contDiff.contDiffAt.comp s h
  refine (((hn h1).add (hn h2)).inv (normSq_add_pos hs).ne').smul ?_
  have hv : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ =>
      ![-(2 * (p.1 * p.2).re), (conj p.1 ^ 2 - p.2 ^ 2).re, (conj p.1 ^ 2 - p.2 ^ 2).im]) s := by
    refine contDiffAt_pi.2 fun k => ?_
    fin_cases k
    exacts [(contDiffAt_const.mul (hre (h1.mul h2))).neg, hre (((hc h1).pow 2).sub (h2.pow 2)),
      him (((hc h1).pow 2).sub (h2.pow 2))]
  refine hv.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
  ext k
  fin_cases k <;> simp [coordVec, spinorRotation_apply]

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The derivatives along the frame of a function constant near the point vanish. -/
theorem frameDeriv_eq_zero_of_eventually_const (e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
    {f : M → ℝ} {x : M} {c : ℝ} (h : f =ᶠ[𝓝 x] fun _ => c) (k : Fin 3) :
    frameDeriv e k f x = 0 := by
  show mfderiv _ _ _ _ _ = 0
  rw [h.mfderiv_eq, mfderiv_const]
  rfl

variable {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q} {F : LowerFlow w g}
  {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}

/-- The functions `φ`, `Fi`, `Q` are a window of the slab `i`: smooth; `φ` lives in the box and is
`1` on its middle; `Fi` is the jump times the step of the height and `Q` the step of the angle
near the box. -/
structure IsWindow (B : F.Bands L) (i : Fin g) (a : ℤ) (φ Fi Q : M → ℝ) : Prop where
  /-- The bump is smooth. -/
  smooth_bump : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ φ
  /-- The jump is smooth. -/
  smooth_jump : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ Fi
  /-- The step is smooth. -/
  smooth_step : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ Q
  /-- The bump lives in the box. -/
  mem_box : ∀ x, φ x ≠ 0 → x ∈ slabPoint B i ''
    coordBox ![B.ε i / 8, 7 / 12, π / 4] ![7 * B.ε i / 8, 17 / 6, 7 * π / 4]
  /-- It is `1` in the middle. -/
  eq_one : ∀ z : R3, z 0 ∈ Icc (B.ε i / 5) (3 * B.ε i / 5) → z 1 ∈ Icc (2 / 3) (11 / 4) →
    z 2 ∈ Icc (π / 2) (3 * π / 2) → φ (slabPoint B i z) = 1
  /-- The jump near the box. -/
  jump_eq : ∀ z ∈ coordBox ![B.ε i / 8, 7 / 12, π / 4] ![7 * B.ε i / 8, 17 / 6, 7 * π / 4],
    Fi ∘ slabPoint B i =ᶠ[𝓝 z] fun z => a * slabStep (B.ε i) (z 0)
  /-- The step near the box. -/
  step_eq : ∀ z : R3, z 0 ∈ Icc (B.ε i / 8) (7 * B.ε i / 8) → z 1 ∈ Icc (7 / 12) (17 / 6) →
    z 2 ∈ Ioo (π / 8) (15 * π / 8) → Q ∘ slabPoint B i =ᶠ[𝓝 z] fun z => turnStep (z 2)

/-- **Windows exist.** -/
theorem exists_window (B : F.Bands L) (i : Fin g) (a : ℤ) :
    ∃ φ Fi Q : M → ℝ, IsWindow B i a φ Fi Q := by
  have hε := B.ε_pos i
  have hπ := Real.pi_pos
  obtain ⟨χ₀, hχ₀s, hχ₀1, c₀, d₀, hc₀, hd₀, hχ₀0⟩ := exists_cutoff (a := B.ε i / 20)
    (a' := B.ε i / 10) (b' := 9 * B.ε i / 10) (b := 19 * B.ε i / 20) (by linarith)
    (by linarith)
  obtain ⟨χ₁, hχ₁s, hχ₁1, c₁, d₁, hc₁, hd₁, hχ₁0⟩ := exists_cutoff (a := 1 / 4)
    (a' := 1 / 2) (b' := 35 / 12) (b := 3) (by norm_num) (by norm_num)
  obtain ⟨χ₂, hχ₂s, hχ₂1, c₂, d₂, hc₂, hd₂, hχ₂0⟩ := exists_cutoff (a := 0)
    (a' := π / 8) (b' := 15 * π / 8) (b := 2 * π) (by linarith) (by linarith)
  obtain ⟨ψ₀, hψ₀s, hψ₀1, u₀, v₀, hu₀, hv₀, hψ₀0⟩ := exists_cutoff (a := B.ε i / 8)
    (a' := B.ε i / 5) (b' := 3 * B.ε i / 5) (b := 7 * B.ε i / 8) (by linarith)
    (by linarith)
  obtain ⟨ψ₁, hψ₁s, hψ₁1, u₁, v₁, hu₁, hv₁, hψ₁0⟩ := exists_cutoff (a := 7 / 12)
    (a' := 2 / 3) (b' := 11 / 4) (b := 17 / 6) (by norm_num) (by norm_num)
  obtain ⟨ψ₂, hψ₂s, hψ₂1, u₂, v₂, hu₂, hv₂, hψ₂0⟩ := exists_cutoff (a := π / 4)
    (a' := π / 2) (b' := 3 * π / 2) (b := 7 * π / 4) (by linarith) (by linarith)
  set O : Set R3 := {z | z 0 ∈ Ioo (B.ε i / 20) (19 * B.ε i / 20) ∧ z 1 ∈ Ioo (1 / 4 : ℝ) 3 ∧
    z 2 ∈ Ioo 0 (2 * π)}
  have hOo : IsOpen O :=
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun z : R3 => z 0)).inter
      ((isOpen_Ioo.preimage (by fun_prop : Continuous fun z : R3 => z 1)).inter
        (isOpen_Ioo.preimage (by fun_prop : Continuous fun z : R3 => z 2)))
  have hOs : O ⊆ slabStrip B i := fun z hz =>
    show |z 0| < B.ε i from abs_lt.2 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  have hOinj : InjOn (slabPoint B i) O := fun z hz z' hz' h => by
    obtain ⟨e0, e1, k, e2⟩ := eq_of_slabPoint (hOs hz) (hOs hz') h
    have hk : |(k : ℝ)| * (2 * π) < 1 * (2 * π) := by
      rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, one_mul, abs_of_pos Real.two_pi_pos, abs_lt]
      exact ⟨by linarith [hz.2.2.2, hz'.2.2.1], by linarith [hz.2.2.1, hz'.2.2.2]⟩
    have hk0 : k = 0 := Int.abs_lt_one_iff.1
      (by exact_mod_cast lt_of_mul_lt_mul_right hk Real.two_pi_pos.le)
    ext j
    fin_cases j
    exacts [e0, e1, by simpa [hk0] using e2.symm]
  -- extension of a product
  have hext : ∀ (η₀ η₁ η₂ : ℝ → ℝ) (f : R3 → ℝ) (p q : Fin 3 → ℝ), ContDiff ℝ ∞ η₀ →
      ContDiff ℝ ∞ η₁ → ContDiff ℝ ∞ η₂ → ContDiff ℝ ∞ f →
      (∀ x, x ∉ Icc (p 0) (q 0) → η₀ x = 0) → (∀ x, x ∉ Icc (p 1) (q 1) → η₁ x = 0) →
      (∀ x, x ∉ Icc (p 2) (q 2) → η₂ x = 0) →
      {z : R3 | ∀ k, z k ∈ Icc (p k) (q k)} ⊆ O →
      -B.ε i < p 0 → q 0 < B.ε i →
      ∃ H : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ H ∧
        (∀ z ∈ O, H (slabPoint B i z) = η₀ (z 0) * η₁ (z 1) * η₂ (z 2) * f z) ∧
        ∀ x, H x ≠ 0 → x ∈ slabPoint B i '' {z : R3 | ∀ k, z k ∈ Icc (p k) (q k)} := by
    intro η₀ η₁ η₂ f p q h0 h1 h2 hf s0 s1 s2 hsub hp hq
    obtain ⟨H, hH, hHv, hH0⟩ := exists_slab_extension (B := B) (i := i) hOo hOs
      (isCompact_image_box hp hq).isClosed hsub
      (h := fun z => η₀ (z 0) * η₁ (z 1) * η₂ (z 2) * f z)
      (fun z hz z' hz' h => by rw [hOinj hz hz' h])
      (fun z _ hz => by
        simp only [mem_ofPred_eq, not_forall] at hz
        obtain ⟨k, hk⟩ := hz
        fin_cases k
        exacts [mul_eq_zero_of_left (mul_eq_zero_of_left (mul_eq_zero_of_left (s0 _ hk) _) _) _,
          mul_eq_zero_of_left (mul_eq_zero_of_left (mul_eq_zero_of_right _ (s1 _ hk)) _) _,
          mul_eq_zero_of_left (mul_eq_zero_of_right _ (s2 _ hk)) _])
      (fun z _ => ((((h0.comp (contDiff_piLp_apply (p := 2))).mul
        (h1.comp (contDiff_piLp_apply (p := 2)))).mul
          (h2.comp (contDiff_piLp_apply (p := 2)))).mul hf).contDiffAt)
    exact ⟨H, hH, hHv, fun x hx => by_contra fun h => hx (hH0 x h)⟩
  have hC : ∀ {p q : Fin 3 → ℝ}, B.ε i / 20 < p 0 → q 0 < 19 * B.ε i / 20 → 1 / 4 < p 1 →
      q 1 < 3 → 0 < p 2 → q 2 < 2 * π → {z : R3 | ∀ k, z k ∈ Icc (p k) (q k)} ⊆ O :=
    fun a b c d f g z hz => ⟨⟨a.trans_le (hz 0).1, (hz 0).2.trans_lt b⟩,
      ⟨c.trans_le (hz 1).1, (hz 1).2.trans_lt d⟩, ⟨f.trans_le (hz 2).1, (hz 2).2.trans_lt g⟩⟩
  obtain ⟨φ, hφ, hφv, hφs⟩ := hext ψ₀ ψ₁ ψ₂ (fun _ => 1) ![u₀, u₁, u₂] ![v₀, v₁, v₂] hψ₀s hψ₁s
    hψ₂s contDiff_const hψ₀0 hψ₁0 hψ₂0
    (hC (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith)
      (by simp; linarith) (by simp; linarith)) (by simp; linarith) (by simp; linarith)
  obtain ⟨Fi, hFi, hFiv, -⟩ := hext χ₀ χ₁ χ₂ (fun z => a * slabStep (B.ε i) (z 0))
    ![c₀, c₁, c₂] ![d₀, d₁, d₂] hχ₀s hχ₁s hχ₂s
    (contDiff_const.mul ((contDiff_slabStep _).comp (contDiff_piLp_apply (p := 2))))
    hχ₀0 hχ₁0 hχ₂0 (hC hc₀ hd₀ hc₁ hd₁ hc₂ hd₂) (by simp; linarith) (by simp; linarith)
  obtain ⟨Q, hQ, hQv, -⟩ := hext χ₀ χ₁ χ₂ (fun z => turnStep (z 2))
    ![c₀, c₁, c₂] ![d₀, d₁, d₂] hχ₀s hχ₁s hχ₂s
    (contDiff_turnStep.comp (contDiff_piLp_apply (p := 2)))
    hχ₀0 hχ₁0 hχ₂0 (hC hc₀ hd₀ hc₁ hd₁ hc₂ hd₂) (by simp; linarith) (by simp; linarith)
  have hnear : ∀ (G : M → ℝ) (f : R3 → ℝ),
      (∀ z ∈ O, G (slabPoint B i z) = χ₀ (z 0) * χ₁ (z 1) * χ₂ (z 2) * f z) →
      ∀ z : R3, z 0 ∈ Ioo (B.ε i / 10) (9 * B.ε i / 10) → z 1 ∈ Ioo (1 / 2 : ℝ) (35 / 12) →
        z 2 ∈ Ioo (π / 8) (15 * π / 8) → G ∘ slabPoint B i =ᶠ[𝓝 z] f := fun G f hG z h0 h1 h2 => by
    filter_upwards [(isOpen_Ioo.preimage (by fun_prop : Continuous fun z : R3 => z 0)).mem_nhds h0,
      (isOpen_Ioo.preimage (by fun_prop : Continuous fun z : R3 => z 1)).mem_nhds h1,
      (isOpen_Ioo.preimage (by fun_prop : Continuous fun z : R3 => z 2)).mem_nhds h2] with y a b c
    rw [mem_preimage] at a b c
    rw [Function.comp_apply, hG y ⟨⟨by linarith [a.1], by linarith [a.2]⟩,
        ⟨by linarith [b.1], by linarith [b.2]⟩, ⟨by linarith [c.1], by linarith [c.2]⟩⟩,
      hχ₀1 _ (Ioo_subset_Icc_self a), hχ₁1 _ (Ioo_subset_Icc_self b),
      hχ₂1 _ (Ioo_subset_Icc_self c)]
    ring
  refine ⟨φ, Fi, Q, hφ, hFi, hQ, fun x hx => ?_, fun z h0 h1 h2 => ?_, fun z hz => ?_,
    fun z h0 h1 h2 => hnear Q _ hQv z ⟨by linarith [h0.1], by linarith [h0.2]⟩
      ⟨by linarith [h1.1], by linarith [h1.2]⟩ h2⟩
  · obtain ⟨z, hz, rfl⟩ := hφs x hx
    refine mem_image_of_mem _ fun k => ?_
    have := hz k
    fin_cases k <;> simp at this ⊢ <;> exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · rw [hφv z ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, ⟨by linarith [h1.1], by linarith [h1.2]⟩,
      ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩, hψ₀1 _ h0, hψ₁1 _ h1, hψ₂1 _ h2]
    norm_num
  · have h0 := hz 0
    have h1 := hz 1
    have h2 := hz 2
    simp at h0 h1 h2
    exact hnear Fi _ hFiv z ⟨by linarith [h0.1], by linarith [h0.2]⟩
      ⟨by linarith [h1.1], by linarith [h1.2]⟩ ⟨by linarith [h2.1], by linarith [h2.2]⟩

end FurtherProofs.DInvariant.FloerAnalysis.SpinPairing
