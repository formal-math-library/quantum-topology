/-
Finitely many directions make all instantons of bounded energy over an orbifold regular.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.FiniteFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Alternative
import Canon.Lemmas.FurtherProofs.Orbifold.Good.CombinationBound
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Concentration
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Normalise

/-!
# Finitely many directions suffice over orbifolds

Let all instantons of energy less than `e` be regular, and let those of energy `e` be regular
together with the directions in a set.  Then finitely many of these directions suffice, also if
small multiples of them are added to the perturbation.

## Main results

* `FurtherProofs.Orbifold.SliceTerm.IsRegular.eventually_forall_isRegularWith`: regularity is
  open.
* `FurtherProofs.Orbifold.SliceTerm.IsRegular.exists_isRegularWith_range`: finitely many
  directions suffice.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.InstantonKnot (ImaginaryForm imaginaryPart toForm toForm_imaginaryPart
  translate)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.SliceTerm

section Finite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {𝓢 : Set (SliceTerm F)} {A B : ℝ × N → FormSpace}

/-- Translates of instantons. -/
theorem IsInstanton.comp_translate (hA : S.IsInstanton A) (t : ℝ) :
    S.IsInstanton (A ∘ translate N t) where
  toIsSolutionOn := hA.toIsSolutionOn.comp_translate t
  integrable := (hA.integrable.comp_add_right t).congr (ae_of_all _ fun s =>
    (hA.isConnection.sliceEnergy_comp_translate t s).symm)

/-- The energy of translates. -/
theorem integral_sliceEnergy_comp_translate (hA : F.cylinder.IsConnection A) (t : ℝ) :
    ∫ s, F.sliceEnergy (A ∘ translate N t) s = ∫ s, F.sliceEnergy A s := by
  simp only [hA.sliceEnergy_comp_translate]
  exact integral_add_right_eq_self _ t

/-- **Finitely many directions suffice** at one instanton. -/
theorem IsInstanton.exists_finite [IsNearlyDouble I N] [T2Space N] [CompactSpace N]
    [SecondCountableTopology N] [ConnectedSpace N]
    (hS : S.IsRegular) (hB : S.IsInstanton B) (hb : ∃ K, ∀ x, ‖B x‖ ≤ K)
    (h𝓢 : ∀ Q ∈ 𝓢, S.IsDirection Q) (h : S.IsRegularWith 𝓢 B) :
    ∃ 𝓣 ⊆ 𝓢, 𝓣.Finite ∧ S.IsRegularWith 𝓣 B := by
  obtain ⟨C, hC⟩ : ∃ C, F.cylinder.imaginaryForms.IsEmbedded C :=
    T.exists_isSobolevPiece_cylinder.imp' _ fun _ h => F.cylinder.imaginaryForms.isEmbedded h
  have hq (Q : 𝓢) : MemLp (fun x => imaginaryPart (Q.1.line.toFun B x)) 2 T.cylinder.volume :=
    imaginaryPart.comp_memLp' (hB.memLp_toFun hS (h𝓢 Q Q.2))
  have hqB (Q : 𝓢) : ∀ᵐ x ∂T.cylinder.volume, toForm ((hq Q).toLp _ x) = Q.1.line.toFun B x := by
    filter_upwards [(hq Q).coeFn_toLp] with x hx
    rw [hx, toForm_imaginaryPart fun i => Q.1.line.re_eq_zero x i hB.isConnection]
  have key {p : Lp (ImaginaryForm 4) 2 T.cylinder.volume} {ψ : ℝ × N → FormSpace}
      (hp : ∀ᵐ x ∂T.cylinder.volume, toForm (p x) = ψ x) (Q : 𝓢) :
      ⟪p, (hq Q).toLp _⟫ = ∫ x, ⟪ψ x, Q.1.line.toFun B x⟫ ∂T.cylinder.volume := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hp, hqB Q] with x h1 h2
    rw [← toForm.inner_map_map, h1, h2]
  obtain ⟨t, ht, h'⟩ := (hB.isFredholm_sliceDeriv hS hb hC).exists_finite
    (q := fun Q : 𝓢 => (hq Q).toLp _) fun p hp hpq => by
      obtain ⟨ψ, hψ, hpψ⟩ := exists_isObstruction hB.isConnection hb hC hp
      have hψ0 : ψ = 0 := h ψ hψ fun Q hQ => (key hpψ ⟨Q, hQ⟩).symm.trans (hpq ⟨Q, hQ⟩)
      refine Lp.ext ?_
      filter_upwards [hpψ, Lp.coeFn_zero (ImaginaryForm 4) 2 T.cylinder.volume] with x h1 h2
      rw [h2]
      exact toForm.injective (by rw [h1, hψ0, Pi.zero_apply, Pi.zero_apply, map_zero])
  refine ⟨Subtype.val '' t, by simp, ht.image _, fun ψ hψ hψt => ?_⟩
  have hψ2 : MemLp (fun x => imaginaryPart (ψ x)) 2 T.cylinder.volume :=
    imaginaryPart.comp_memLp' hψ.memLp
  have hp : ∀ᵐ x ∂T.cylinder.volume, toForm (hψ2.toLp _ x) = ψ x := by
    filter_upwards [hψ2.coeFn_toLp] with x hx
    rw [hx, toForm_imaginaryPart (hψ.re_eq_zero x)]
  have hp0 := h' _ (hψ.inner_sliceDeriv_eq_zero hB.isConnection hb hC hp) fun Q hQ =>
    (key hp Q).trans (hψt Q (mem_image_of_mem _ hQ))
  have h4 : (fun x => ‖ψ x‖) =ᵐ[T.cylinder.volume] fun _ => 0 := by
    filter_upwards [hp, Lp.coeFn_zero (ImaginaryForm 4) 2 T.cylinder.volume] with x h1 h2
    rw [← h1, hp0, h2, Pi.zero_apply, map_zero, norm_zero]
  exact funext fun x => norm_eq_zero.1 (congrFun ((hψ.isSmooth.continuous_norm.ae_eq_iff_eq
    T.cylinder.volume continuous_const).1 h4) x)

end Finite

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [IsNearlyDouble I N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]
  [ConnectedSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F} {e : ℝ}

/-- Translates of instantons which are not regular converge, if all instantons with less energy are
regular. -/
private theorem exists_isClose {ι : Type*} [Fintype ι] {R : ι → SliceTerm F} (hE : finrank ℝ E = 3)
    (hS : S.IsRegular) (hR : ∀ j, S.IsDirection (R j))
    (h1 : ∀ A, S.IsInstanton A → ∫ t, F.sliceEnergy A t < e → S.IsRegularWith ∅ A) {κ : Type*}
    {l : Ultrafilter κ} {c : κ → ι → ℝ} (hc : Tendsto c l (𝓝 0)) {A : κ → ℝ × N → FormSpace}
    (hA : ∀ n, (S + combination R (c n)).IsInstanton (A n))
    (he : ∀ n, ∫ t, F.sliceEnergy (A n) t ≤ e) {𝓢 : κ → Set (SliceTerm F)}
    (h𝓢 : ∀ n, ¬(S + combination R (c n)).IsRegularWith (𝓢 n) (A n)) :
    ∃ (A' : κ → ℝ × N → FormSpace) (B : ℝ × N → FormSpace),
      (∀ n, (S + combination R (c n)).IsInstanton (A' n)) ∧
      (∀ n, ¬(S + combination R (c n)).IsRegularWith (𝓢 n) (A' n)) ∧ S.IsInstanton B ∧
      (∃ K, ∀ x, ‖B x‖ ≤ K) ∧ ∫ t, F.sliceEnergy B t ≤ e ∧
      ∀ δ : ℝ≥0∞, 0 < δ → ∃ K, IsCompact K ∧ ∀ᶠ n in (l : Filter κ),
        ∃ g ∈ F.cylinder.gaugeGroup,
          T.cylinder.IsClose K (F.cylinder.gaugeTransform g (A' n)) B δ := by
  have h2 (n : κ) : ∃ ψ, (S + combination R (c n)).line.IsObstruction (A n) ψ ∧ ψ ≠ 0 := by
    have h3 := h𝓢 n
    simp only [IsRegularWith, not_forall] at h3
    obtain ⟨ψ, hψ, -, h0⟩ := h3
    exact ⟨ψ, hψ, h0⟩
  choose ψ hψ hψ0 using h2
  choose t r hr hm hm' using fun n =>
    T.exists_translate (hψ n).isSmooth.continuous_norm (hψ n).memLp (hψ0 n)
  obtain ⟨τ, hτ, 𝓑, ε, h⟩ := hS.exists_isClose_or_isBubbleLimit hE hR e
  have hA' (n : κ) := (hA n).comp_translate (t n)
  have he' (n : κ) :=
    (integral_sliceEnergy_comp_translate (hA n).isConnection (t n)).trans_le (he n)
  rcases h hc hA' he' with ⟨B, hB, hb, hBe, hn⟩ | ⟨Z, B, hZ, hB, hBe⟩
  · exact ⟨_, B, hA', fun n => mt (isRegularWith_comp_translate_iff (t n)).1 (h𝓢 n), hB, hb, hBe,
      hn⟩
  · have hψ' (n : κ) : (S + combination R (c n)).line.IsObstruction (A n ∘ translate N (t n))
        fun p => r n • ψ n (translate N (t n) p) := by
      have h3 := isObstruction_comp_translate (t n) (hψ n)
      exact
        { isSmooth := h3.isSmooth.const_smul (r n)
          re_eq_zero := fun x i => by
            simpa using Or.inr (h3.re_eq_zero x i)
          memLp := h3.memLp.const_smul (r n)
          integral_eq_zero := fun ha hac => by
            simp only [real_inner_smul_left, integral_const_mul]
            exact mul_eq_zero_of_right _ (h3.integral_eq_zero ha hac) }
    have h3 := tendsto_lintegral_obstruction hS hτ hc hZ hB (h1 B hB hBe)
      (fun n => (hA' n).toIsSolutionOn) hψ' hm
    obtain ⟨n, hn⟩ := (h3.eventually_lt_const (u := 2⁻¹) (by norm_num)).exists
    exact absurd (hm' n) hn.not_ge

/-- **Regularity is open**: if finitely many directions make all instantons regular, up to a given
energy, then this stays true when small multiples of directions are added. -/
theorem IsRegular.eventually_forall_isRegularWith (hE : finrank ℝ E = 3) (hS : S.IsRegular)
    {𝓢 : Set (SliceTerm F)} (h𝓢 : 𝓢.Finite) (h𝓢' : ∀ Q ∈ 𝓢, S.IsDirection Q) {ι : Type*} [Fintype ι]
    {R : ι → SliceTerm F} (hR : ∀ j, S.IsDirection (R j))
    (h1 : ∀ A, S.IsInstanton A → ∫ t, F.sliceEnergy A t < e → S.IsRegularWith ∅ A)
    (h2 : ∀ A, S.IsInstanton A → ∫ t, F.sliceEnergy A t ≤ e → S.IsRegularWith 𝓢 A) :
    ∀ᶠ c in 𝓝 (0 : ι → ℝ), ∀ A, (S + combination R c).IsInstanton A →
      ∫ t, F.sliceEnergy A t ≤ e → (S + combination R c).IsRegularWith 𝓢 A := by
  by_contra h5
  rw [not_eventually] at h5
  simp only [not_forall] at h5
  let κ : Type _ := {c : ι → ℝ // ∃ A, ∃ (_ : (S + combination R c).IsInstanton A)
    (_ : ∫ t, F.sliceEnergy A t ≤ e), ¬(S + combination R c).IsRegularWith 𝓢 A}
  have : (comap (Subtype.val : κ → ι → ℝ) (𝓝 0)).NeBot :=
    comap_neBot_iff_frequently.2 (by simpa using h5)
  choose A hA he hn using fun c : κ => c.2
  have hc := tendsto_comap.mono_left (Ultrafilter.of_le (comap (Subtype.val : κ → ι → ℝ) (𝓝 0)))
  obtain ⟨A', B, hA', hn', hB, hb, hBe, hcl⟩ := exists_isClose hE hS hR h1 hc hA he hn
  obtain ⟨c, hc⟩ := (eventually_isRegularWith hS h𝓢 h𝓢' hB hb (h2 B hB hBe) hc hA' hcl).exists
  exact hn' c hc

/-- **Finitely many directions suffice**, also if small multiples of them are added. -/
theorem IsRegular.exists_isRegularWith_range (hE : finrank ℝ E = 3) (hS : S.IsRegular)
    {𝓓 : Set (SliceTerm F)} (h𝓓 : ∀ R ∈ 𝓓, S.IsDirection R)
    (h1 : ∀ A, S.IsInstanton A → ∫ t, F.sliceEnergy A t < e → S.IsRegularWith ∅ A)
    (h2 : ∀ A, S.IsInstanton A → ∫ t, F.sliceEnergy A t = e → S.IsRegularWith 𝓓 A) :
    ∃ (n : ℕ) (R : Fin n → SliceTerm F), (∀ j, R j ∈ 𝓓) ∧ ∀ᶠ c in 𝓝 (0 : Fin n → ℝ), ∀ A,
      (S + combination R c).IsInstanton A → ∫ t, F.sliceEnergy A t ≤ e →
        (S + combination R c).IsRegularWith (range R) A := by
  have h3 (A) (hA : S.IsInstanton A) (he : ∫ t, F.sliceEnergy A t ≤ e) : S.IsRegularWith 𝓓 A :=
    he.lt_or_eq.elim (fun h => (h1 A hA h).mono (empty_subset _)) (h2 A hA)
  -- finitely many directions suffice for the given perturbation
  obtain ⟨𝓢, h𝓢, h𝓢', h4⟩ : ∃ 𝓢 ⊆ 𝓓, 𝓢.Finite ∧ ∀ A, S.IsInstanton A →
      ∫ t, F.sliceEnergy A t ≤ e → S.IsRegularWith 𝓢 A := by
    by_contra! h4
    choose A hA he hn using fun s : Finset 𝓓 =>
      h4 (Subtype.val '' (s : Set 𝓓)) (by simp) (s.finite_toSet.image _)
    let R : Fin 0 → SliceTerm F := Fin.elim0
    have hR (j) : S.IsDirection (R j) := j.elim0
    have hf (A) (_ : F.IsConnection A) : (S + combination R 0).toFun A = S.toFun A :=
      add_combination_toFun (R := R) 0 fun j => j.elim0
    obtain ⟨A', B, hA', hn', hB, hb, hBe, hcl⟩ := exists_isClose (l := .of atTop) hE hS hR h1
      (c := fun _ => 0) tendsto_const_nhds (fun s => (hA s).congr_term hf) he
        fun s => mt (isRegularWith_congr hf (hA s).isConnection).1 (hn s)
    obtain ⟨𝓣, h𝓣, h𝓣', hB𝓣⟩ := hB.exists_finite hS hb h𝓓 (h3 B hB hBe)
    have h5 := eventually_isRegularWith hS h𝓣' (fun Q hQ => h𝓓 Q (h𝓣 hQ)) hB hb hB𝓣
      (c := fun _ => 0) tendsto_const_nhds hA' hcl
    have h6 := Ultrafilter.of_le atTop (eventually_ge_atTop
      (h𝓣'.preimage (f := ((↑) : 𝓓 → SliceTerm F)) Subtype.val_injective.injOn).toFinset)
    obtain ⟨s, hs, hs'⟩ := (h5.and h6).exists
    exact hn' s (hs.mono fun Q hQ => ⟨⟨Q, h𝓣 hQ⟩, hs' (by simpa using hQ), rfl⟩)
  obtain ⟨n, R, -, rfl⟩ := h𝓢'.fin_param
  have hR (j) : S.IsDirection (R j) := h𝓓 _ (h𝓢 (mem_range_self j))
  exact ⟨n, R, fun j => h𝓢 (mem_range_self j),
    hS.eventually_forall_isRegularWith hE h𝓢' (forall_mem_range.2 hR) hR h1 h4⟩

end FurtherProofs.Orbifold.SliceTerm
