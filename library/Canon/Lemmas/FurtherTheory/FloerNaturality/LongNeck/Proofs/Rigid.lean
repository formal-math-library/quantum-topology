/-
Rigid triangles with a long neck have a triangle and a strip as their limit.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Breaking
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Inputs
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Multiplicity
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.OneDisc
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Proofs.TurnIndex

/-!
# Rigid triangles with a long neck

When non-constant discs of the paths have positive index and no triangle of `F` and no disc of `S`
has negative index, then by the sum of the indices a limit of triangles of index at most zero, for
necks that become long, consists with one basepoint of a triangle of `F` and at most one disc of
`S`, both of index zero.

## Main results

* `FloerAnalysis.MultiAnalyticData.NeckInputs.exists_limit`: the limit.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

open Continuation (discs)

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {i j l : Fin N}
  {Jij Jjl J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {F : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {S : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T₀ T' : ℝ}

/-- **The limit of rigid triangles with long necks.** -/
theorem NeckInputs.exists_limit {p : ℝ≥0∞} [Fact (1 ≤ p)] {A : Set (D.Generator i j)}
    {B : Set (D.Generator j l)} {C : Set (D.Generator i l)} {M : ℕ}
    (H : Δ.NeckInputs p Jij Jjl J J' F T₀ S T' A B C M) [Subsingleton (Fin D.k)] (m₀ : Fin D.k)
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} (hx : x ∈ A) (hy : y ∈ B)
    (hv : v ∈ C) {ψ : ℕ → D.TriClass x y v}
    (hψ : ∀ n, ∃ μ ≤ 0,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) (ψ n) μ)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {T : ℕ → ℝ}
    (hT : Tendsto T atTop atTop) (hTT₀ : ∀ n, T₀ < T n) (hTT' : ∀ n, T' < T n)
    (hu : ∀ n, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ)
      (insertTop (T n) F fun s t => S t s) (ψ n))
    (hM : ∀ n, ∀ z ∈ Δ.marked, ∀ m, IsTriangleMultiplicity z (ψ n) m → m ≤ (M : ℤ)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (φ : ℕ → ℕ) (v' : D.Generator i l) (c₀ : D.TriClass x y v')
      (U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) (d₀ : D.DiscClass v' v)
      (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      StrictMono φ ∧ v' ∈ C ∧ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F c₀ ∧
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c₀ 0 ∧
      (∀ z ∈ Δ.marked, ∀ n, IsTriangleMultiplicity z c₀ n → n ≤ (M : ℤ)) ∧
      w ∈ discs S (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) v'.1 v.1 d₀ ∧
      (IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) d₀ 0 ∧
        ∀ z ∈ Δ.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
          (range ∘ D.curve l) z d₀ n → n ≤ (M : ℤ)) ∧
      Δ.IsBubbledCore (range D.w) e (fun n => u (φ n)) U ∅ ∧
      ∃ R > 0, ∀ᶠ n in atTop, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, R ≤ t →
        dist (e (cornerForm 1 (diskExtension (u (φ n))) (s, -t))) (e x.1) < δ ∧
        dist (e (cornerForm (-I) (diskExtension (u (φ n))) (s, -t))) (e y.1) < δ ∧
        (t ≤ T (φ n) →
          dist (e (cornerForm 1 (diskExtension (u (φ n))) (s, t))) (e v'.1) < δ) ∧
        (T (φ n) ≤ t → dist (e (cornerForm 1 (diskExtension (u (φ n))) (s, t)))
          (e (stripForm w (s, t - 2 * T (φ n)))) < 2 * δ) := by
  obtain ⟨h, hh⟩ := MultiDiagram.exists_turn_maps hij hjl hil m₀
  obtain ⟨φ, x', y', v', c₀, U, B₀, hφ, hU, hcore, ⟨L₁⟩, ⟨L₂⟩, ⟨L₃⟩⟩ := Δ.exists_neckBreaking
    hij hjl hil H.path_fst H.path_snd H.family H.one_le H.joining H.path_strip he h hT hTT₀ hTT' hu
    hM hδ
  have hL := Δ.isStripFamily_of_isPathJoining hil H.joining H.path_strip
  have hemb := (he i j hij).isClosedEmbedding.isEmbedding
  have hpos := fun n => FurtherTheory.FloerNaturality.isPositiveTriangle_of_mem_triangleModuli
    (H.family.insertTop hL H.one_le (hTT₀ (φ n)) (hTT' (φ n))) (hu (φ n))
  have hmult := fun z hz => multiplicity_le_of_neckWindows H.family hemb.isInducing hpos hU hcore
    L₁ L₂ L₃ hz fun n => hM (φ n) z hz
  -- the chains at the vertices
  have hc₁ := L₁.corner_mem (fun _ _ ⟨c⟩ => H.fst.mem_iff c) (Or.inl hx)
  have hc₂ := L₂.corner_mem (fun _ _ ⟨c⟩ => H.snd.mem_iff c) (Or.inl hy)
  have hc₃ := L₃.corner_mem (fun _ _ ⟨c⟩ => H.bottom.mem_iff c) (Or.inr hv)
  obtain ⟨μ₁, hμ₁, hμ₁'⟩ := L₁.exists_isIndexChain hij (D.hasNeckIndex_const H.fst H.path_fst.1) hc₁
  obtain ⟨μ₂, hμ₂, hμ₂'⟩ := L₂.exists_isIndexChain hjl (D.hasNeckIndex_const H.snd H.path_snd.1) hc₂
  obtain ⟨μ₃, hμ₃, hμ₃'⟩ := L₃.exists_isIndexChain hil (D.hasNeckIndex_of_isPathJoining H.bottom
    H.top H.joining fun p hp q hq φ ⟨w, hw⟩ μ hμ => (H.strip p hp q hq φ w hw μ hμ).1) hc₃
  have hμ₁0 : ∀ k, 1 ≤ μ₁ k := fun k => (hμ₁' k).1
  have hμ₂0 : ∀ k, 1 ≤ μ₂ k := fun k => (hμ₂' k).1
  have hμ₃0 : ∀ k, 0 ≤ μ₃ k := fun k => le_trans (by split_ifs <;> simp) (hμ₃' k).1
  obtain ⟨μ₀, hμ₀, -⟩ := Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) c₀
  have hμ₀0 : 0 ≤ μ₀ := (H.triangle _ (L₁.last ▸ hc₁ _) _ (L₂.last ▸ hc₂ _) _ (L₃.first ▸ hc₃ _) c₀
    (fun z hz => (hmult z hz).1) U hU μ₀ hμ₀).1
  -- the sum of the indices
  obtain ⟨k, c, ⟨μc, hμc, hle⟩, ⟨n, a, hn, ha, hsum⟩, uc, huc, rfl, hturn⟩ :=
    FurtherTheory.FloerNaturality.exists_composite_class hij hjl hil H.family hemb hpos
      (fun n m k hk => hM (φ n) _ (Δ.w_mem m) k hk) hU ⟨μ₀, hμ₀, le_rfl⟩ hcore
      (L₁.vertexBreaking (hμ₁.mono fun k => zero_le_one.trans (hμ₁0 k)))
      (L₂.vertexBreaking (hμ₂.mono fun k => zero_le_one.trans (hμ₂0 k)))
      (L₃.vertexBreaking (hμ₃.mono hμ₃0)) hμ₁ hμ₂ hμ₃
  obtain ⟨μ, hμ0, hμk⟩ := hψ (φ k)
  obtain ⟨huk, hψk, -, -⟩ := hu (φ k)
  rw [← hψk] at hμk ha
  have hμ := hh x y v uc (u (φ k)) huc huk μc μ (n m₀) (a m₀) hμc hμk (hn m₀) (ha m₀) hturn
  rw [Fintype.sum_subsingleton _ m₀, Fintype.sum_subsingleton _ m₀] at hsum
  have hs : ∀ {m : ℕ} {μ : Fin m → ℤ}, (∀ k, 1 ≤ μ k) → (m : ℤ) ≤ ∑ k, μ k := fun {m μ} h => by
    simpa using Finset.card_nsmul_le_sum Finset.univ μ 1 fun k _ => h k
  have hs₁ := hs hμ₁0
  have hs₂ := hs hμ₂0
  have hs₃ := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hμ₃0 k
  have hp : ∀ {m : ℕ} (B : Fin m → Set (ℝ × ℝ)), 0 ≤ ∑ k, ((B k).ncard : ℤ) := fun B =>
    Finset.sum_nonneg fun k _ => Nat.cast_nonneg _
  have hp₁ := hp L₁.points
  have hp₂ := hp L₂.points
  have hp₃ := hp L₃.points
  change n m₀ + (B₀.ncard + ∑ k, ((L₁.points k).ncard : ℤ) + ∑ k, ((L₂.points k).ncard : ℤ) +
    ∑ k, ((L₃.points k).ncard : ℤ)) ≤ a m₀ at hsum
  change μ₀ + ∑ k, μ₁ k + ∑ k, μ₂ k + ∑ k, μ₃ k ≤ μc at hle
  -- so nothing is left over
  obtain rfl : μ₀ = 0 := by omega
  have hl₁ : L₁.length = 0 := by omega
  have hl₂ : L₂.length = 0 := by omega
  have hz₃ : ∀ k, μ₃ k = 0 := fun k =>
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hμ₃0 k).1 (by omega) k (Finset.mem_univ k)
  have hnone : ∀ {m : ℕ} {B : Fin m → Set (ℝ × ℝ)}, ∑ k, ((B k).ncard : ℤ) = 0 →
      (∀ k, (B k).Finite) → ∀ k, B k = ∅ := fun {m B} h hfin k => by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => Nat.cast_nonneg _).1 h k
      (Finset.mem_univ k)
    exact (ncard_eq_zero (hfin k)).1 (by exact_mod_cast h0)
  have hB₁ := hnone (by omega) L₁.windows.finite
  have hB₂ := hnone (by omega) L₂.windows.finite
  have hB₃ := hnone (by omega) L₃.windows.finite
  obtain rfl : B₀ = ∅ := (ncard_eq_zero hcore.finite).1 (by omega)
  obtain rfl : x = x' :=
    L₁.first.symm.trans ((congrArg L₁.corner (Fin.ext (by simp [hl₁]))).trans L₁.last)
  obtain rfl : y = y' :=
    L₂.first.symm.trans ((congrArg L₂.corner (Fin.ext (by simp [hl₂]))).trans L₂.last)
  obtain ⟨d₀, w, hw, hd₀, R₃, -, hR₃⟩ := L₃.exists_disc_near (C := fun p q d =>
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) d 0 ∧ ∀ z ∈ Δ.marked, ∀ n,
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i) (range ∘ D.curve l) z d
          n → n ≤ (M : ℤ)) H.joining
    (he i l hil).isClosedEmbedding.continuous (hT.comp hφ.tendsto_atTop) hB₃ (fun k => by
      have hk := (hμ₃' k).1
      rw [hz₃ k] at hk
      induction hp : L₃.param (L₃.place k) using EReal.rec with
      | bot => simp [hp] at hk
      | coe τ => exact ⟨τ, rfl⟩
      | top => simp [hp] at hk) hδ (fun hc => by
        have hrefl : (WhitneyPath.classEquiv v'.2 v'.2).symm (Path.Homotopic.Quotient.refl _) =
          Quot.mk _ ⟨_, hc⟩ := (Equiv.symm_apply_eq _).2 rfl
        refine ⟨hrefl ▸ MaslovSplice.maslovIndex_refl (D.isCurveFamily_curve i)
          (D.isCurveFamily_curve l) (D.transverse i l hil) v'.2, fun z hz n hn => ?_⟩
        have hoff : ∀ a k, z ∉ (range ∘ D.curve a) k := fun a k =>
          D.notMem_circle (Δ.marked_finite_and_off.2 z hz) a k
        exact ((CLS.existsUnique_hasClassMultiplicity (hoff i) (hoff l) _).unique hn
          (hasClassMultiplicity_refl SymmetricProductSpace.mk_eq_mk_iff (hoff i) v'.2 rfl)).trans_le
            (Nat.cast_nonneg M))
      fun k => ⟨hz₃ k ▸ (hμ₃' k).2, fun z hz => (hmult z hz).2 k⟩
  obtain ⟨R₁, -, hR₁⟩ := L₁.eventually_dist_lt hB₁ hδ
  obtain ⟨R₂, -, hR₂⟩ := L₂.eventually_dist_lt hB₂ hδ
  refine ⟨φ, v', c₀, U, d₀, w, hφ, L₃.first ▸ hc₃ 0, hU, hμ₀, fun z hz => (hmult z hz).1, hw, hd₀,
    hcore,
    max 1 (max R₁ (max R₂ R₃)), by positivity, ?_⟩
  filter_upwards [hR₁, hR₂, hR₃] with n h₁ h₂ h₃ s hs t ht
  simp only [max_le_iff] at ht
  have e₁ := h₁ 0 (-t) (by linarith) (fun k => absurd k.2 (by omega))
    (fun k => absurd k.2 (by omega)) s hs
  have e₂ := h₂ 0 (-t) (by linarith) (fun k => absurd k.2 (by omega))
    (fun k => absurd k.2 (by omega)) s hs
  rw [L₁.first] at e₁
  rw [L₂.first] at e₂
  exact ⟨e₁, e₂, (h₃ s hs t ht.2.2.2).1, (h₃ s hs t ht.2.2.2).2⟩

end FloerAnalysis.MultiAnalyticData
