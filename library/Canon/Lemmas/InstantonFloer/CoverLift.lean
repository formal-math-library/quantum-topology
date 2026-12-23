/-
Fields of endomorphisms that are Lipschitz on a branched double cover have a lift there.
-/
import Canon.Lemmas.InstantonFloer.CoverField
import Canon.Lemmas.InstantonFloer.CoverMap

/-!
# Lifts of Lipschitz fields to a branched double cover

Let `J` be a field of almost complex structures on `ℝ × S³` off a surface `S` whose matrices in the
frame of a double cover branched along `S` are Lipschitz.  Then `J` has a locally Lipschitz lift to
the double cover, also at the branch points, and it has limits at the points of `S` on the vectors
tangent to `S`, which are tangent to `S` again.

## Main results

* `tendsto_mulVec_of_coverField`: the limits at a point of the surface.
* `exists_lift_of_coverField`: the lift.
-/

open Matrix Filter Topology Asymptotics
open scoped Quaternion ContDiff NNReal

noncomputable section

namespace SingularInstanton

/-- A function that is uniformly Lipschitz on a set near a point agrees there with a Lipschitz
function. -/
theorem exists_lipschitzWith_of_isBigO {V ι : Type*} [NormedAddCommGroup V] [Fintype ι] {s : Set V}
    {p : V} {f : V → ι → ℝ} (h : ∀ i, (fun q : V × V => f q.1 i - f q.2 i)
      =O[𝓝[s] p ×ˢ 𝓝[s] p] fun q => ‖q.1 - q.2‖) :
    ∃ (C : ℝ≥0) (g : V → ι → ℝ), LipschitzWith C g ∧ ∀ᶠ q in 𝓝 p, q ∈ s → f q = g q := by
  have h0 : (fun q : V × V => f q.1 - f q.2) =O[𝓝[s] p ×ˢ 𝓝[s] p] fun q => ‖q.1 - q.2‖ :=
    isBigO_pi.2 h
  obtain ⟨C, hC, h1⟩ := h0.exists_nonneg
  obtain ⟨t, ht, h2⟩ := (eventually_prod_self_iff (r := fun x y =>
    ‖f x - f y‖ ≤ C * ‖‖x - y‖‖)).1 h1.bound
  have h3 : LipschitzOnWith ⟨C, hC⟩ f t := LipschitzOnWith.of_dist_le_mul fun x hx y hy =>
    show dist (f x) (f y) ≤ C * dist x y by simpa [dist_eq_norm] using h2 x hx y hy
  obtain ⟨g, hg, h4⟩ := h3.extend_pi
  exact ⟨_, g, hg, (mem_nhdsWithin_iff_eventually.1 ht).mono fun q hq hs => h4 (hq hs)⟩

variable {S U : Set (ℝ × ℍ[ℝ])} {s₀ s₁ : Fin 4 → ℝ} {ζ : ℝ → ℍ[ℝ] → ℂ} {p₀ p : ℝ × ℍ[ℝ]}
  {J : Gram4}

/-- The entries of the differential of the square. -/
theorem continuous_branchMatrix_apply (i j : Fin 4) : Continuous fun w => branchMatrix w i j := by
  have h1 := Complex.continuous_re
  have h2 := Complex.continuous_im
  fin_cases i <;> fin_cases j <;> simp [branchMatrix] <;> fun_prop

/-- The last two columns of the differential of the square. -/
theorem isBigO_branchMatrix_apply (i : Fin 4) {j : Fin 4} (hj : j.val / 2 = 1) :
    (fun q : ℝ × ℍ[ℝ] × ℂ => branchMatrix q.2.2 i j) =O[branchFilter U ζ p] fun q => ‖q.2.2‖ := by
  have h1 := (isSmall_root (U := U) (ζ := ζ) (p₀ := p) Complex.reCLM).isBigO.const_mul_left 2
  have h2 := (isSmall_root (U := U) (ζ := ζ) (p₀ := p) Complex.imCLM).isBigO.const_mul_left 2
  have h3 := (isSmall_root (U := U) (ζ := ζ) (p₀ := p) Complex.imCLM).isBigO.const_mul_left (-2)
  fin_cases i <;> fin_cases j <;> first | exact absurd hj (by decide) | skip
  exacts [isBigO_zero _ _, isBigO_zero _ _, isBigO_zero _ _, isBigO_zero _ _, h1, h3, h2, h1]

/-- **The values at a point of the surface** of a field that is continuous on the double cover, on
the vectors tangent to the surface. -/
theorem tendsto_mulVec_of_coverField (hζ : IsSurfaceFunctionOn S U ζ) (hpS : p ∈ S ∩ U)
    (hp : ‖p.2‖ = 1) (hdet : 0 < (surfaceCoframe s₀ s₁ ζ p).det) {K : Matrix (Fin 4) (Fin 4) ℝ}
    (hK : ∀ i j, Tendsto (fun q => coverField s₀ s₁ ζ J q i j) (branchFilter U ζ p) (𝓝 (K i j)))
    (hK' : ∀ i j : Fin 4, i.val / 2 ≠ j.val / 2 →
      (fun q => coverField s₀ s₁ ζ J q i j) =O[branchFilter U ζ p] fun q => ‖q.2.2‖)
    {c : Fin 4 → ℝ} (hc : surfaceDeriv ζ p c = 0) :
    Tendsto (fun p => J p.1 p.2 *ᵥ c) (𝓝[{p | ‖p.2‖ = 1 ∧ p ∉ S}] p)
      (𝓝 ((surfaceCoframe s₀ s₁ ζ p)⁻¹ *ᵥ
        (branchMatrix 0 *ᵥ (K *ᵥ ![s₀ ⬝ᵥ c, s₁ ⬝ᵥ c, 0, 0])))) := by
  refine Tendsto.mono_left (tendsto_map'_iff.2 ?_) (nhdsWithin_compl_le hζ hpS hp)
  have hp0 : toCylinder p = p := toCylinder_of_norm_eq_one hp
  have hpU : p ∈ overCylinder U := ⟨fun h0 => by simp [h0] at hp, by rw [hp0]; exact hpS.2⟩
  have hC := contDiffAt_surfaceCoframe (s₀ := s₀) (s₁ := s₁) hζ hpU
  have hdet' : ∀ᶠ q in branchFilter U ζ p, 0 < (surfaceCoframe s₀ s₁ ζ (q.1, q.2.1)).det := by
    filter_upwards [tendsto_base_branchFilter.eventually
      (eventually_det_surfaceCoframe hζ hpS.2 hp hdet), eventually_mem_branchFilter] with q h hq
    exact h hq.1.1
  -- the product with the branch matrix
  let W (q : ℝ × ℍ[ℝ] × ℂ) : Matrix (Fin 4) (Fin 4) ℝ := branchMatrix q.2.2 * coverField s₀ s₁ ζ J q
  let b : Fin 4 → ℝ := ![s₀ ⬝ᵥ c, s₁ ⬝ᵥ c, 0, 0]
  let z (q : ℝ × ℍ[ℝ] × ℂ) : ℂ := surfaceDeriv ζ (q.1, q.2.1) c / (2 * q.2.2)
  have hw : Tendsto (fun q : ℝ × ℍ[ℝ] × ℂ => q.2.2) (branchFilter U ζ p) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 tendsto_norm_branchFilter
  have hm (i j : Fin 4) : Tendsto (fun q : ℝ × ℍ[ℝ] × ℂ => branchMatrix q.2.2 i j)
      (branchFilter U ζ p) (𝓝 (branchMatrix 0 i j)) :=
    ((continuous_branchMatrix_apply i j).tendsto 0).comp hw
  have h1 : Tendsto (fun q => W q *ᵥ b) (branchFilter U ζ p) (𝓝 ((branchMatrix 0 * K) *ᵥ b)) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    simp only [W, mulVec, dotProduct, Matrix.mul_apply]
    exact tendsto_finsetSum _ fun j _ => (tendsto_finsetSum _ fun k _ =>
      (hm i k).mul (hK k j)).mul_const _
  have h2 (i j : Fin 4) (hj : j.val / 2 = 1) :
      (fun q => W q i j) =O[branchFilter U ζ p] fun q => ‖q.2.2‖ := by
    simp only [W, Matrix.mul_apply]
    refine IsBigO.fun_sum fun k _ => ?_
    by_cases hk : k.val / 2 = 1
    · simpa only [mul_one] using (isBigO_branchMatrix_apply i hk).mul ((hK k j).isBigO_one ℝ)
    · simpa only [one_mul] using ((hm i k).isBigO_one ℝ).mul (hK' k j fun h => hk (h.trans hj))
  have hd : Tendsto (fun q : ℝ × ℍ[ℝ] × ℂ => surfaceDeriv ζ (q.1, q.2.1) c) (branchFilter U ζ p)
      (𝓝 0) := by
    have h3 := ((contDiffOn_surfaceDeriv hζ.1 hζ.2.1 (c := fun _ => c) contDiffOn_const).contDiffAt
      ((isOpen_overCylinder hζ.1).mem_nhds hpU)).continuousAt.tendsto.comp
        (tendsto_base_branchFilter (U := U) (ζ := ζ))
    rw [hp0, hc] at h3
    refine h3.congr' (eventually_mem_branchFilter.mono fun q hq => ?_)
    rw [Function.comp_apply, toCylinder_of_norm_eq_one (p := (q.1, q.2.1)) hq.1.1]
  have hz (L : ℂ →L[ℝ] ℝ) (i : Fin 4) {j : Fin 4} (hj : j.val / 2 = 1) :
      Tendsto (fun q => W q i j * L (z q)) (branchFilter U ζ p) (𝓝 0) := by
    have h4 : (fun q => W q i j * L (z q)) =O[branchFilter U ζ p] fun q => ‖q.2.2‖ * ‖z q‖ :=
      (h2 i j hj).mul (L.isBigO_comp z (branchFilter U ζ p)).norm_right
    have h5 : (fun q : ℝ × ℍ[ℝ] × ℂ => ‖q.2.2‖ * ‖z q‖) =O[branchFilter U ζ p]
        fun q => surfaceDeriv ζ (q.1, q.2.1) c := by
      refine .of_bound 1 (eventually_mem_branchFilter.mono fun q hq => ?_)
      have h3 : ‖q.2.2‖ ≠ 0 := norm_ne_zero_iff.2 hq.2
      rw [norm_mul, norm_norm, norm_norm, norm_div, norm_mul, Complex.norm_ofNat, one_mul]
      field_simp
      linarith [norm_nonneg (surfaceDeriv ζ (q.1, q.2.1) c)]
    exact (h4.trans h5).trans_tendsto hd
  have h3 : Tendsto (fun q => W q *ᵥ ![0, 0, (z q).re, (z q).im]) (branchFilter U ζ p) (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    have h4 := (hz Complex.reCLM i (j := 2) rfl).add (hz Complex.imCLM i (j := 3) rfl)
    rw [add_zero] at h4
    exact h4.congr fun q => by simp [mulVec, dotProduct, Fin.sum_univ_four]
  have h4 : ∀ᶠ q in branchFilter U ζ p, (surfaceCoframe s₀ s₁ ζ (toCylinder (q.1, q.2.1)))⁻¹ *ᵥ
      (W q *ᵥ b + W q *ᵥ ![0, 0, (z q).re, (z q).im]) = J q.1 q.2.1 *ᵥ c := by
    filter_upwards [hdet', eventually_mem_branchFilter] with q h h'
    have h5 := coverFrame_mulVec h'.1.1 h.ne' (c := c) (z := z q)
      (mul_div_cancel₀ _ (mul_ne_zero two_ne_zero h'.2))
    have h6 : b + ![0, 0, (z q).re, (z q).im] = ![s₀ ⬝ᵥ c, s₁ ⬝ᵥ c, (z q).re, (z q).im] := by
      simp [b]
    rw [← mulVec_add, h6]
    conv_rhs => rw [← h5]
    simp only [W, mulVec_mulVec, coverField]
    congr 1
    have h7 := (det_coverFrame_pos h'.1.1 h'.2 h).ne'.isUnit
    have h8 : (surfaceCoframe s₀ s₁ ζ (toCylinder (q.1, q.2.1)))⁻¹ * branchMatrix q.2.2 =
      coverFrame s₀ s₁ ζ q := rfl
    simp only [← Matrix.mul_assoc, h8]
    rw [Matrix.mul_nonsing_inv _ h7, Matrix.one_mul]
  refine Tendsto.congr' h4 ?_
  have h5 := h1.add h3
  rw [add_zero, ← mulVec_mulVec] at h5
  have h6 (i j : Fin 4) : Tendsto (fun q : ℝ × ℍ[ℝ] × ℂ =>
      (surfaceCoframe s₀ s₁ ζ (toCylinder (q.1, q.2.1)))⁻¹ i j) (branchFilter U ζ p)
        (𝓝 ((surfaceCoframe s₀ s₁ ζ p)⁻¹ i j)) := by
    have h7 := (contDiffAt_inv_apply hC (by rw [hp0]; exact hdet.ne') i j).continuousAt.tendsto.comp
      (tendsto_base_branchFilter (U := U) (ζ := ζ))
    rwa [hp0] at h7
  refine tendsto_pi_nhds.2 fun i => ?_
  simp only [mulVec, dotProduct]
  exact tendsto_finsetSum _ fun j _ => (h6 i j).mul (tendsto_pi_nhds.1 h5 j)

/-- The value of a field on the double cover at a branch point, on the tangent space of the
surface. -/
def surfaceBlock (K : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![K 0 0, K 0 1, 0, 0; K 1 0, K 1 1, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

/-- The value is an almost complex structure. -/
theorem surfaceBlock_mul_self {K : Matrix (Fin 4) (Fin 4) ℝ} (h : K * K = -1)
    (h' : ∀ i j : Fin 4, i.val / 2 ≠ j.val / 2 → K i j = 0) :
    surfaceBlock K * surfaceBlock K = -1 := by
  have h1 (i j : Fin 4) := congrFun (congrFun h i) j
  simp only [Matrix.mul_apply, Fin.sum_univ_four] at h1
  have h2 := h1 0 0
  have h3 := h1 0 1
  have h4 := h1 1 0
  have h5 := h1 1 1
  rw [h' 0 2 (by decide), h' 0 3 (by decide)] at h2 h3
  rw [h' 1 2 (by decide), h' 1 3 (by decide)] at h4 h5
  ext i j
  fin_cases i <;> fin_cases j <;> simp [surfaceBlock, Matrix.mul_apply, Fin.sum_univ_four] <;>
    simp at h2 h3 h4 h5 <;> linarith

/-- The value on the vectors tangent to the surface. -/
theorem surfaceBlock_mulVec {K : Matrix (Fin 4) (Fin 4) ℝ}
    (h' : ∀ i j : Fin 4, i.val / 2 ≠ j.val / 2 → K i j = 0) (a b : ℝ) (z : ℂ) :
    branchMatrix 0 *ᵥ (K *ᵥ ![a, b, z.re, z.im]) = surfaceBlock K *ᵥ ![a, b, 0, 0] := by
  have h0 := h' 0 2 (by decide)
  have h1 := h' 0 3 (by decide)
  have h2 := h' 1 2 (by decide)
  have h3 := h' 1 3 (by decide)
  ext i
  fin_cases i <;> simp [surfaceBlock, branchMatrix, mulVec, dotProduct, Fin.sum_univ_four, *]

/-- **A field that is Lipschitz on the double cover** off the branch points has a lift there. -/
theorem exists_lift_of_coverField (hζ : IsSurfaceFunctionOn S U ζ) (hp₀ : p₀ ∈ S ∩ U)
    (hp : ‖p₀.2‖ = 1) (hdet : 0 < (surfaceCoframe s₀ s₁ ζ p₀).det)
    (hJ : ∀ t x, ‖x‖ = 1 → (t, x) ∉ S → J t x * J t x = -1)
    (hK : ∀ i j, (fun q : (ℝ × ℍ[ℝ] × ℂ) × (ℝ × ℍ[ℝ] × ℂ) =>
      coverField s₀ s₁ ζ J q.1 i j - coverField s₀ s₁ ζ J q.2 i j)
        =O[branchFilter U ζ p₀ ×ˢ branchFilter U ζ p₀] fun q => ‖q.1 - q.2‖) :
    ∃ (O : Set (ℝ × ℍ[ℝ])) (L : ℝ × ℍ[ℝ] × ℂ → ((ℝ × ℍ[ℝ] × ℂ) →L[ℝ] (ℝ × ℍ[ℝ] × ℂ))),
      p₀ ∈ O ∧ IsSurfaceFunctionOn S O ζ ∧ LocallyLipschitzOn (doubleCover O ζ) L ∧
      (∀ (t : ℝ) (x : ℍ[ℝ]) (w : ℂ), (t, x, w) ∈ doubleCover O ζ → w ≠ 0 →
        ∀ (c : Fin 4 → ℝ) (z : ℂ), 2 * w * z = surfaceDeriv ζ (t, x) c →
          ∃ z' : ℂ, 2 * w * z' = surfaceDeriv ζ (t, x) (J t x *ᵥ c) ∧
            L (t, x, w) (liftVector x c z) = liftVector x (J t x *ᵥ c) z') ∧
      ∀ p ∈ S ∩ O, ‖p.2‖ = 1 → ∃ A : Matrix (Fin 4) (Fin 4) ℝ, A * A = -1 ∧
        ∀ c, surfaceDeriv ζ p c = 0 → surfaceDeriv ζ p (A *ᵥ c) = 0 ∧
          Tendsto (fun p => J p.1 p.2 *ᵥ c) (𝓝[{p | ‖p.2‖ = 1 ∧ p ∉ S}] p) (𝓝 (A *ᵥ c)) ∧
          ∀ z, ∃ z', L (p.1, p.2, 0) (liftVector p.2 c z) = liftVector p.2 (A *ᵥ c) z' := by
  -- the entries that are odd for the involution of the double cover
  have hodd (i j : Fin 4) (hij : i.val / 2 ≠ j.val / 2) :
      IsSmall (branchFilter U ζ p₀) (fun q => ‖q.2.2‖) (fun q => coverField s₀ s₁ ζ J q i j) :=
    .of_odd (hK i j) tendsto_coverInvolution (.of_forall fun q => by
      rw [coverField_coverInvolution, branchSign_conj_apply _ hij]) isBigO_coverInvolution
  let s : Set (ℝ × ℍ[ℝ] × ℂ) := {q ∈ doubleCover U ζ | q.2.2 ≠ 0}
  obtain ⟨C, g, hg, hgK⟩ := exists_lipschitzWith_of_isBigO (s := s) (p := (p₀.1, p₀.2, 0))
    (f := fun q (i : Fin 4 × Fin 4) => coverField s₀ s₁ ζ J q i.1 i.2) fun i => hK i.1 i.2
  choose D hD using fun (i j : Fin 4) (hij : i.val / 2 ≠ j.val / 2) => (hodd i j hij).isBigO.bound
  obtain ⟨O, hO, hpO, hP⟩ := FurtherProofs.Orbifold.exists_forall_mem_doubleCover hζ hp hp₀.2
    (P := fun v => (∀ᶠ q in 𝓝 v, q ∈ s →
        (fun i : Fin 4 × Fin 4 => coverField s₀ s₁ ζ J q i.1 i.2) = g q) ∧
      (∀ i j : Fin 4, i.val / 2 ≠ j.val / 2 →
        (fun q => coverField s₀ s₁ ζ J q i j) =O[𝓝[s] v] fun q => ‖q.2.2‖) ∧
      (‖v.2.1‖ = 1 → 0 < (surfaceCoframe s₀ s₁ ζ (v.1, v.2.1)).det)) fun w hw => by
    obtain rfl : w = 0 := by
      rw [(hζ.2.2.1 _ _ hp hp₀.2).2 hp₀.1] at hw
      simpa using hw
    refine hgK.eventually_nhds.and
      ((eventually_all.2 fun i => eventually_all.2 fun j => ?_).and ?_)
    · by_cases hij : i.val / 2 = j.val / 2
      · exact .of_forall fun _ h => absurd hij h
      · exact (mem_nhdsWithin_iff_eventually.1 (hD i j hij)).eventually_nhds.mono fun v hv _ =>
          .of_bound _ (mem_nhdsWithin_iff_eventually.2 hv)
    · have h1 : ContinuousAt (fun v : ℝ × ℍ[ℝ] × ℂ => (v.1, v.2.1)) (p₀.1, p₀.2, 0) := by fun_prop
      exact h1.eventually (eventually_det_surfaceCoframe hζ hp₀.2 hp hdet)
  have hmem {q : ℝ × ℍ[ℝ] × ℂ} (hq : q ∈ doubleCover (U ∩ O) ζ) :
      q ∈ doubleCover U ζ ∧ q ∈ doubleCover O ζ :=
    ⟨⟨hq.1, hq.2.1.1, hq.2.2⟩, ⟨hq.1, hq.2.1.2, hq.2.2⟩⟩
  refine ⟨U ∩ O, fun q => coverMap s₀ s₁ ζ (q, g q), ⟨hp₀.2, hpO⟩, hζ.inter hO, fun q hq => ?_,
    ?_, ?_⟩
  · obtain ⟨-, -, h1⟩ := hP q (hmem hq).2
    have h2 : toCylinder (q.1, q.2.1) = (q.1, q.2.1) := toCylinder_of_norm_eq_one hq.1
    refine exists_lipschitzOnWith_comp (f := fun q => (q, g q)) (contDiffAt_coverMap hζ ?_ ?_ _) hq
      ⟨_, Set.univ, univ_mem, (LipschitzWith.id.prodMk hg).lipschitzOnWith⟩
    · exact ⟨fun h0 : q.2.1 = 0 => one_ne_zero (hq.1.symm.trans (by rw [h0, norm_zero])),
        by rw [h2]; exact hq.2.1.1⟩
    · rw [h2]
      exact (h1 hq.1).ne'
  · intro t x w hq hw c z hz
    obtain ⟨h1, -, h2⟩ := hP _ (hmem hq).2
    have h3 := h1.self_of_nhds ⟨(hmem hq).1, hw⟩
    have h4 := coverFrame_mulVec hq.1 (h2 hq.1).ne' hz
    have h5 := det_coverFrame_pos hq.1 hw (h2 hq.1)
    set a := coverField s₀ s₁ ζ J (t, x, w) *ᵥ ![s₀ ⬝ᵥ c, s₁ ⬝ᵥ c, z.re, z.im] with ha
    have h6 : coverFrame s₀ s₁ ζ (t, x, w) *ᵥ a = J t x *ᵥ c := by
      conv_rhs => rw [← h4]
      rw [ha, coverField, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv_cancel_left _ _ h5.ne'.isUnit]
    refine ⟨⟨a 2, a 3⟩, ?_, ?_⟩
    · rw [← h6, surfaceDeriv_coverFrame hq.1 (h2 hq.1).ne']
    · show coverVector s₀ s₁ ζ (t, x, w) (Matrix.of (fun i j => g (t, x, w) (i, j)) *ᵥ
        coverComponents s₀ s₁ x (liftVector x c z)) = _
      rw [coverComponents_liftVector hq.1, ← h3]
      show coverVector s₀ s₁ ζ (t, x, w) a = _
      rw [coverVector, h6]
  · intro p hpS hp
    have hpS' : p ∈ S ∩ U := ⟨hpS.1, hpS.2.1⟩
    have hq : (p.1, p.2, 0) ∈ doubleCover (U ∩ O) ζ :=
      ⟨hp, hpS.2, by simp [(hζ.2.2.1 _ _ hp hpS.2.1).2 hpS.1]⟩
    obtain ⟨h1, h2, h3⟩ := hP _ (hmem hq).2
    have h3 := h3 hp
    let K : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => g (p.1, p.2, 0) (i, j)
    have hK (i j : Fin 4) :
        Tendsto (fun q => coverField s₀ s₁ ζ J q i j) (branchFilter U ζ p) (𝓝 (K i j)) := by
      have h4 := ((continuous_apply (i, j)).comp hg.continuous).tendsto (p.1, p.2, 0)
      exact (h4.mono_left nhdsWithin_le_nhds).congr' (mem_nhdsWithin_iff_eventually.2
        (h1.mono fun q hq hs => (congrFun (hq hs) (i, j)).symm))
    have := neBot_branchFilter hζ hpS' hp
    have hK0 (i j : Fin 4) (hij : i.val / 2 ≠ j.val / 2) : K i j = 0 :=
      tendsto_nhds_unique (hK i j) ((h2 i j hij).trans_tendsto tendsto_norm_branchFilter)
    have hK1 : K * K = -1 := by
      ext i j
      rw [Matrix.mul_apply]
      refine tendsto_nhds_unique (tendsto_finsetSum _ fun k _ => (hK i k).mul (hK k j))
        (tendsto_const_nhds.congr' ?_)
      filter_upwards [tendsto_base_branchFilter.eventually
        (eventually_det_surfaceCoframe hζ hpS'.2 hp h3), eventually_mem_branchFilter] with q h4 h5
      have h6 := det_coverFrame_pos h5.1.1 h5.2 (h4 h5.1.1)
      rw [← Matrix.mul_apply, coverField, changeBasis_mul_self h6.ne'
        (hJ _ _ h5.1.1 (notMem_of_mem_doubleCover hζ h5.1 h5.2))]
    set F := surfaceCoframe s₀ s₁ ζ p with hF
    have hA (c : Fin 4 → ℝ) (hc : surfaceDeriv ζ p c = 0) : (F⁻¹ * surfaceBlock K * F) *ᵥ c =
        F⁻¹ *ᵥ (surfaceBlock K *ᵥ ![s₀ ⬝ᵥ c, s₁ ⬝ᵥ c, 0, 0]) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hF, surfaceCoframe_mulVec, hc]
      rfl
    refine ⟨F⁻¹ * surfaceBlock K * F, ?_, fun c hc => ⟨?_, ?_, fun z => ?_⟩⟩
    · exact changeBasis_mul_self h3.ne' (surfaceBlock_mul_self hK1 hK0)
    · have h4 := surfaceCoframe_mulVec (s₀ := s₀) (s₁ := s₁) (ζ := ζ) (p := p)
        ((F⁻¹ * surfaceBlock K * F) *ᵥ c)
      rw [hA c hc, mulVec_mulVec, ← hF, Matrix.mul_nonsing_inv _ h3.ne'.isUnit, one_mulVec,
        ← hA c hc] at h4
      refine Complex.ext ((congrFun h4 2).symm.trans ?_) ((congrFun h4 3).symm.trans ?_) <;>
        simp [surfaceBlock, mulVec, dotProduct, Fin.sum_univ_four]
    · rw [hA c hc, ← surfaceBlock_mulVec hK0 _ _ 0]
      exact tendsto_mulVec_of_coverField hζ hpS' hp h3 hK h2 hc
    · refine ⟨⟨(K *ᵥ ![s₀ ⬝ᵥ c, s₁ ⬝ᵥ c, z.re, z.im]) 2,
        (K *ᵥ ![s₀ ⬝ᵥ c, s₁ ⬝ᵥ c, z.re, z.im]) 3⟩, ?_⟩
      show coverVector s₀ s₁ ζ (p.1, p.2, 0) (K *ᵥ
        coverComponents s₀ s₁ p.2 (liftVector p.2 c z)) = _
      rw [coverComponents_liftVector hp, coverVector, coverFrame, ← mulVec_mulVec,
        surfaceBlock_mulVec hK0, toCylinder_of_norm_eq_one (p := (p.1, p.2)) hp, hA c hc]

end SingularInstanton
