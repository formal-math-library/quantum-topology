/-
Solutions with held ends and with conditions at points.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.InsertionLimit
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.SliceQuiet
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.HeldEnds

/-!
# Held ends and conditions at points

On the product of the line with a closed three-manifold the solutions whose ends are held have
little energy at one end, or they are close to the constant connection of the other end almost
everywhere.  If the conditions at some points do not hold for this constant connection, then the
second case is excluded.

## Main results

* `FurtherProofs.PropertyP.IsHeldEnd.convergesOn`: solutions with little energy.
* `FurtherProofs.PropertyP.ConvergesOn.value_eq_zero`: conditions at points and limits.
* `FurtherProofs.PropertyP.IsHeldEnd.exists_timeEnergy_le`: the energy does not escape.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Filter Manifold MeasureTheory FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N] [ConnectedSpace N]
  {G : Type*} [Group G] [Finite G] [MulAction G N] {q : G → ℍ[ℝ]}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₄ ∞ e univ} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {P : Perturbation (I := I) e q} {S : SliceTerm f.isFrame q} {ρ : ℝ → ℝ}
  {A₀ X : Fin 4 → M → ℍ[ℝ]} {γ : Form N} {c d : ℝ}
  {ν : Type*} {κ : ν → ℝ} {A : ν → Fin 4 → M → ℍ[ℝ]}

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- **Solutions with little energy** converge to a constant connection. -/
theorem IsHeldEnd.convergesOn (h : IsProductPart G f.toFun e univ τ R j)
    (hE : IsHeldEnd P R j S ρ A₀ γ c) (ht : IsTwist e q) (ht' : IsTwist f.toFun q) (hd : 0 < d)
    (hl : HasFlatLevels f q d) (hc : HasCommutingHarmonicForms f q) (hA₀ : IsConnection I q A₀)
    {l : Filter ν} (hκ0 : ∀ n, 0 ≤ κ n) (hκ : Tendsto κ l (𝓝 0))
    (hA : ∀ n, A n ∈ solutionsNear he (κ n • P) A₀)
    (hsmall : ∀ θ > 0, ∀ᶠ n in l, ∀ b ≥ -c,
      ∫ t in (-c)..b, timeEnergy f (productForm R j (A n)) t ≤ θ)
    (hX : ∀ t ≥ 3 - c, IsConstantAt R j X γ t) : ConvergesOn e q l A X {x | 3 - c < τ x} := by
  obtain ⟨F, π, hS⟩ := hE.isHolonomyGradient.exists_gradient_eq
  obtain ⟨δ, hδ⟩ := hE.exists_isPeak
  obtain ⟨r, hr, H⟩ := hl.exists_isQuietSlice hd hc ht' hE.isRise hE.isConnection
    (hδ.isHighest hS hE.isConnection)
  intro L hLO hL ε hε
  obtain ⟨θ, hθ, κ₀, hκ₀, H⟩ := H (ε / 2) (half_pos hε)
  filter_upwards [hsmall θ hθ, hκ.eventually_le_const hκ₀] with n hn hn'
  obtain ⟨w, hw, hwg, hq⟩ := H (κ n) ⟨hκ0 n, hn'⟩ _ _
    (hE.isHeldSolution h ht ht' hS hA₀ (hA n) le_rfl) hn
  obtain ⟨v, hv, H⟩ := h.exists_near_of_isQuietSlice he ht' (hA n).1.isConnection hw hwg
    (Z := Ici (3 - c)) (subset_univ _) fun t htc => hq t (by linarith [show 3 - c ≤ t from htc])
  refine ⟨v, hv, fun x hx => ?_⟩
  have hx' : 3 - c < τ x := hLO hx
  obtain ⟨h1, h2, h3, -⟩ := H X x hx'.le (hX _ hx'.le)
  refine ⟨h1, h2, fun i => (PiLp.norm_apply_le (toForm (gaugeTransform e v (A n) - X) x) i).trans
    (h3.trans ?_)⟩
  have h4 : Real.exp (-r * (τ x - -c)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  nlinarith

variable {o' : Manifold.Orientation (𝓡 3) N} {f' : OrientedFrame o'}
  {R' : N → Matrix (Fin 4) (Fin 4) ℝ} {j' : OpenPartialHomeomorph (ℝ × N) M}
  {S' : SliceTerm f'.isFrame q} {ρ' : ℝ → ℝ} {γ' : Form N}
  {ι K Φ : Type*} [Fintype K] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {C : Insertions e G ι K Φ}
  {m : ℕ} {F : ι → K → Set M} {L : ι → Set M} {x : ν → ι → M}

omit [MeasurableSpace M] [BorelSpace M] [MulAction G N] [Finite G] in
/-- **Conditions which hold in the limit** hold for the limit. -/
theorem ConvergesOn.value_eq_zero {l : Filter ν} [l.NeBot] {B : Fin 4 → M → ℍ[ℝ]} {O : Set M}
    (h : ConvergesOn e q l A B O) (he : IsLocalFrameOn I E₄ ∞ e univ) (hO : IsOpen O)
    (hq : ∀ g, ‖q g‖ = 1) (hA : ∀ n, IsConnection I q (A n)) (hB : IsConnection I q B)
    (hC : C.IsFamily m F (fun _ : ℝ => C.weight) fun _ => C.place) {y : ι → M}
    (hx : ∀ i, Tendsto (fun n => x n i) l (𝓝 (y i)))
    (hy : ∀ i k, y i ∈ F i k → ∀ s ∈ Icc (0 : ℝ) 1, (C.path i k).point (s, y i) ∈ O)
    (h0 : Tendsto (fun n => C.value q (A n) (x n)) l (𝓝 0)) : C.value q B y = 0 := by
  funext i
  have h1 := tendsto_pi_nhds.1 h0 i
  refine Prod.ext (h.transportSum_eq_zero he hO hq hA hB (hx i) (w := fun _ => C.weight i)
    (fun k => ?_) (fun k hk => ?_) ((continuous_fst.tendsto _).comp h1)) ?_
  · have h2 := ((hC.isWeightFamily i).contMDiff k).continuous.tendsto ((0 : ℝ), y i)
    exact h2.comp (tendsto_const_nhds.prodMk_nhds (hx i))
  · have h2 : y i ∈ F i k := by_contra fun h => hk ((hC.isWeightFamily i).eq_zero 0 k h)
    exact ⟨(hC.isWeightFamily i).subset_source k h2, hy i k h2⟩
  · have h2 := (hC.contMDiff_place i).continuous.tendsto ((0 : ℝ), y i)
    exact tendsto_nhds_unique (h2.comp (tendsto_const_nhds.prodMk_nhds (hx i)))
      ((continuous_snd.tendsto _).comp h1)

/-- **The energy does not escape** at an end if there are conditions at points which do not hold for
the constant connection of the other end. -/
theorem IsHeldEnd.exists_timeEnergy_le (h : IsProductPart G f.toFun e univ τ R j)
    (hE : IsHeldEnd P R j S ρ A₀ γ c) (ht : IsTwist e q) (ht' : IsTwist f.toFun q)
    (h' : IsProductPart G f'.toFun e univ (fun x => -τ x) R' j')
    (hE' : IsHeldEnd P R' j' S' ρ' A₀ γ' c) (ht'' : IsTwist f'.toFun q) (hd : 0 < d)
    (hl : HasFlatLevels f q d) (hc : HasCommutingHarmonicForms f q) (hl' : HasFlatLevels f' q d)
    (hc' : HasCommutingHarmonicForms f' q) (hA₀ : IsConnection I q A₀)
    (hi : Integrable (energyDensity he A₀) (frameVolume e)) (hcd : charge he A₀ ≤ d)
    {l : Ultrafilter ν} (hκ0 : ∀ n, 0 ≤ κ n) (hκ : Tendsto κ l (𝓝 0))
    (hA : ∀ n, A n ∈ solutionsNear he (κ n • P) A₀)
    (hC : C.IsFamily m F (fun _ : ℝ => C.weight) fun _ => C.place) (hL : ∀ i, IsCompact (L i))
    (hLF : ∀ i k, ∀ x ∈ L i, x ∈ F i k → ∀ s ∈ Icc (0 : ℝ) 1,
      τ ((C.path i k).point (s, x)) < c - 3)
    (hno : ∀ X, IsConnection I q X → (∀ t, IsConstantAt R' j' X γ' t) → ∀ x, (∀ i, x i ∈ L i) →
      C.value q X x ≠ 0)
    (hx : ∀ n i, x n i ∈ L i) (h0 : Tendsto (fun n => C.value q (A n) (x n)) l (𝓝 0)) {θ : ℝ}
    (hθ : 0 < θ) :
    ∃ T ≥ -c, ∀ᶠ n in l, ∀ b ≥ T, ∫ t in T..b, timeEnergy f (productForm R j (A n)) t ≤ θ := by
  refine (hE.timeEnergy_le_or h ht ht' h' hE' ht'' hd hl hc hA₀ hi hcd hκ0 hκ hA).elim
    (fun h1 => h1 θ hθ) fun h1 => ?_
  obtain ⟨X, hX, hXc⟩ := h'.exists_isConnection he ht ht'' h'.contMDiff_time.continuous isOpen_univ
    isClosed_univ (subset_univ _) hE'.isConnection
  have hconv := hE'.convergesOn h' ht ht'' hd hl' hc' hA₀ hκ0 hκ hA h1 fun t _ => hXc t (mem_univ t)
  choose y hy hlim using fun i => (hL i).ultrafilter_le_nhds (l.map fun n => x n i)
    (tendsto_principal (f := fun n => x n i).2 (.of_forall fun n => hx n i))
  exact (hno X hX (fun t => hXc t (mem_univ t)) y hy (hconv.value_eq_zero he
    (isOpen_lt continuous_const h'.contMDiff_time.continuous) ht.norm_eq_one
    (fun n => (hA n).1.isConnection) hX hC hlim (fun i k hk s hs => show 3 - c < -τ _ by
      linarith [hLF i k _ (hy i) hk s hs]) h0)).elim

end FurtherProofs.PropertyP
