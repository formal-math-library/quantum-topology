/-
The maps of the moves of a bridge are injective on hat homology.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.BridgeChain
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepMoveBridge

/-!
# The maps of a bridge

Every step of a bridge has a slight side seen from the far basepoint, in either direction: below
the top the first crossing of two neighbours is the corner of the move down, at the top the second.
So a small wave beside the upper family makes the hat map of that corner injective in all data that
serve the four families, and a small wave beside the lower family does it for some corner back.

## Main results

* `KnotFloer.SurgeryFormula.SurgeryGeometry.IsFarSide.exists_injectiveData`: one step.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_bridgeInjective`: the injective maps.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Diag HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry

open FurtherProofs.RationalSurgery

variable {K₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K₀}
  {q : ℕ} {n : ℤ} {G : SurgeryGeometry T q n}

/-- **A step seen from the far basepoint**: some wave completes it to four families in whose data
the hat map of the corner over one of the two zones is injective on hat homology. -/
theorem IsFarSide.exists_injectiveData (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (I : BP.MoveInputs) {γ₀ ρ δ : ℝ} (hW : IsBandWidth G.σ γ₀ ρ δ) (hγ : γ₀ ≤ G.ε / 2)
    (hρ : 8 * ρ ≤ G.η) (hδ : δ ≤ ρ / 2) (hδε : δ ≤ G.ε / 8) {m : ℕ} {b' b : ℝ}
    {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ} {γ' γ : Circle → G.S} {r₀ : ℤ} {l₁ h₁ l₂ h₂ : ℝ} {r : Bool}
    (D : IsStepSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m) G.ε b' b G.η
      L' L v' v γ' γ 0 r₀ l₁ h₁ l₂ h₂)
    (H : G.IsFarSide b' b L' L r₀ l₁ δ r)
    (hadm : (D.quadruple G.p (D.far_notMem G.picture G.gap G.picture.base_mem)).IsAdmissible)
    (hw : G.F.wPoint ∉ circleSet (waveFamily G.F v' γ'))
    (hz : G.F.zPoint ∉ circleSet (waveFamily G.F v' γ')) {W : Set G.S} (hWf : W.Finite)
    (hWd : Disjoint W (circleSet (waveFamily G.F v' γ'))) :
    ∃ Ω₄ : Fin (G.t + 1) → Circle → G.S,
      let c₄ := ![G.F.lower, waveFamily G.F v' γ', waveFamily G.F v γ, Ω₄]
      CurveFamily.IsCurveFamily Ω₄ ∧ G.F.wPoint ∉ circleSet Ω₄ ∧ G.F.zPoint ∉ circleSet Ω₄ ∧
      G.p ∉ circleSet Ω₄ ∧ Disjoint W (circleSet Ω₄) ∧
      (∀ x : G.S, ∃ U ∈ 𝓝 x, ∃ P : Bool × Bool → Set G.S,
        (∀ σ, IsPreconnected (P σ) ∧ P σ ⊆ (⋃ i, ⋃ j, range (c₄ i j))ᶜ) ∧
          U \ (⋃ i, ⋃ j, range (c₄ i j)) ⊆ ⋃ σ, P σ) ∧
      ∃ θ₁ ∈ Ioo l₁ h₁, ∃ θ₂ ∈ Ioo l₂ h₂, L r₀ θ₁ = L' r₀ θ₁ ∧ L r₀ θ₂ = L' r₀ θ₂ ∧
      ∃ θ : ↥(torus (range ∘ c₄ 1) ∩ torus (range ∘ c₄ 2)),
        θ.1 = moveTuple G.F v' v (G.F.band G.F.μ (L' r₀ (cond r θ₁ θ₂), cond r θ₁ θ₂)) ∧
        ∀ (B : Set G.S) (V : Set (SymmetricProductSpace G.S (G.t + 1)))
          (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
            fun x : G.S => TangentSpace 𝓘(ℝ, ℂ) x)
          (hns : ∃ J, ∀ k l, IsNearlySymmetric (range ∘ c₄ k) (range ∘ c₄ l) B V g J),
          G.p ∈ B →
          (∀ x ∉ ⋃ i, ⋃ j, range (c₄ i j),
            ∃ z ∈ B, z ∈ connectedComponentIn (⋃ i, ⋃ j, range (c₄ i j))ᶜ x) →
          (∀ k, Disjoint (closure V) (torus (range ∘ c₄ k))) →
          IsInjectiveTriangle (range ∘ c₄ 0) (range ∘ c₄ 1) (range ∘ c₄ 2)
            (fun _ : Fin 1 => G.p) B V g (hns.imp fun _ hJ => hJ 0 1)
            (hns.imp fun _ hJ => hJ 1 2) (hns.imp fun _ hJ => hJ 0 2) θ := by
  obtain ⟨M, _, _, _, oM, hM⟩ := Manifold3.exists_isOrientedDehnSurgery_sphere T ho
    (p := fun _ => n + q * m) (q := fun _ => (q : ℤ)) fun _ => D.lower.strands.coprime.symm
  have := hM.1
  obtain ⟨Ω₄, hΩ, -, hZ, θ₁, hm₁, θ₂, hm₂, he₁, he₂, θ, hθ, hinj⟩ :=
    H.exists_injectiveMove D hW hγ hρ hδ hδε le_rfl I hadm hM
      (Z := insert G.F.wPoint (insert G.F.zPoint W)) ((hWf.insert _).insert _)
      (disjoint_insert_left.2 ⟨hw, disjoint_insert_left.2 ⟨hz, hWd⟩⟩)
  rw [add_zero] at hθ he₁ he₂
  have hQ : ∀ k, ((subfamilies (D.quadruple G.p (D.far_notMem G.picture G.gap G.picture.base_mem))
      (by norm_num : 2 ≤ 3) (f := ![0, 1, 2]) (by decide)).addFamily hΩ).curve k =
        ![G.F.lower, waveFamily G.F v' γ', waveFamily G.F v γ, Ω₄] k :=
    fun k => by fin_cases k <;> rfl
  obtain ⟨θ', hθ', hI⟩ := exists_isInjectiveTriangle_of_sets
    (fun k => congrArg (fun f : Fin (G.t + 1) → Circle → G.S => range ∘ f) (hQ k)) θ hinj
  refine ⟨Ω₄, isCurveFamily_of_isSmoothEmbedding hΩ.isSmoothEmbedding hΩ.disjoint,
    disjoint_left.1 hZ (mem_insert _ _),
    disjoint_left.1 hZ (mem_insert_of_mem _ (mem_insert _ _)), hΩ.w_notMem ⟨0, one_pos⟩,
    hZ.mono_left ((subset_insert _ W).trans (subset_insert _ _)), fun x => ?_,
    θ₁, hm₁, θ₂, hm₂, he₁, he₂, θ',
    hθ'.trans (hθ.trans (mk_stepCorner G.F L' v' v r₀ (cond r θ₁ θ₂))),
    fun B V g hns hB hmeet hV => hI B V g hns (fun _ => hB) hmeet hV⟩
  have := ((subfamilies (D.quadruple G.p (D.far_notMem G.picture G.gap G.picture.base_mem))
    (by norm_num : 2 ≤ 3) (f := ![0, 1, 2]) (by decide)).addFamily hΩ).exists_preconnected_cover x
  rwa [funext hQ] at this

variable (G) in
/-- **The maps of a bridge are injective**: for bridges of slight enough steps each two neighbours
have, with the lower circles and some waves, data in which the hat map of the corner of the move
down is injective on hat homology, and so is one of some corner back; the waves may also avoid
finitely many given points off the bridge. -/
theorem exists_bridgeInjective (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (I : BP.MoveInputs) :
    ∃ w > 0, ∀ {m a : ℕ} {c ξ : ℝ} {r : ℤ} {v : ℕ → ℝ × ℝ} {γ : ℕ → Circle → G.S} {b : ℕ → ℝ}
      {L : ℕ → ℤ → ℝ → ℝ}, G.IsBridgeChain m a c ξ r v γ b L → ((a * q : ℕ) + 1) * ξ < w →
      ∀ {W : Set G.S}, W.Finite →
      (∀ i ≤ a * q + 1, Disjoint W (circleSet (waveFamily G.F (v i) (γ i)))) →
      ∀ i ≤ a * q,
      (∃ Ω₄ : Fin (G.t + 1) → Circle → G.S,
        let c₄ := ![G.F.lower, waveFamily G.F (v i) (γ i),
          waveFamily G.F (v (i + 1)) (γ (i + 1)), Ω₄]
        CurveFamily.IsCurveFamily Ω₄ ∧ G.F.wPoint ∉ circleSet Ω₄ ∧ G.F.zPoint ∉ circleSet Ω₄ ∧
        G.p ∉ circleSet Ω₄ ∧ Disjoint W (circleSet Ω₄) ∧
        (∀ x : G.S, ∃ U ∈ 𝓝 x, ∃ P : Bool × Bool → Set G.S,
          (∀ σ, IsPreconnected (P σ) ∧ P σ ⊆ (⋃ i, ⋃ j, range (c₄ i j))ᶜ) ∧
            U \ (⋃ i, ⋃ j, range (c₄ i j)) ⊆ ⋃ σ, P σ) ∧
        ∀ θ : ↥(torus (range ∘ c₄ 1) ∩ torus (range ∘ c₄ 2)),
          (∃ x ∈ (if i = 0 then Ioo (-(5 / 8) : ℝ) (-(9 / 16))
              else Ioo (-(11 / 16) : ℝ) (-(5 / 8))),
            L i r x = L (i + 1) r x ∧
            θ.1 = moveTuple G.F (v i) (v (i + 1)) (G.F.band G.F.μ (L (i + 1) r x, x))) →
          ∀ (B : Set G.S) (V : Set (SymmetricProductSpace G.S (G.t + 1)))
            (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
              fun x : G.S => TangentSpace 𝓘(ℝ, ℂ) x)
            (hns : ∃ J, ∀ k l, IsNearlySymmetric (range ∘ c₄ k) (range ∘ c₄ l) B V g J),
            G.p ∈ B →
            (∀ x ∉ ⋃ i, ⋃ j, range (c₄ i j),
              ∃ z ∈ B, z ∈ connectedComponentIn (⋃ i, ⋃ j, range (c₄ i j))ᶜ x) →
            (∀ k, Disjoint (closure V) (torus (range ∘ c₄ k))) →
            IsInjectiveTriangle (range ∘ c₄ 0) (range ∘ c₄ 1) (range ∘ c₄ 2)
              (fun _ : Fin 1 => G.p) B V g (hns.imp fun _ hJ => hJ 0 1)
              (hns.imp fun _ hJ => hJ 1 2) (hns.imp fun _ hJ => hJ 0 2) θ) ∧
      ∃ Ω₄ : Fin (G.t + 1) → Circle → G.S,
        let c₄ := ![G.F.lower, waveFamily G.F (v (i + 1)) (γ (i + 1)),
          waveFamily G.F (v i) (γ i), Ω₄]
        CurveFamily.IsCurveFamily Ω₄ ∧ G.F.wPoint ∉ circleSet Ω₄ ∧ G.F.zPoint ∉ circleSet Ω₄ ∧
        G.p ∉ circleSet Ω₄ ∧ Disjoint W (circleSet Ω₄) ∧
        (∀ x : G.S, ∃ U ∈ 𝓝 x, ∃ P : Bool × Bool → Set G.S,
          (∀ σ, IsPreconnected (P σ) ∧ P σ ⊆ (⋃ i, ⋃ j, range (c₄ i j))ᶜ) ∧
            U \ (⋃ i, ⋃ j, range (c₄ i j)) ⊆ ⋃ σ, P σ) ∧
        ∃ θ : ↥(torus (range ∘ c₄ 1) ∩ torus (range ∘ c₄ 2)),
          ∀ (B : Set G.S) (V : Set (SymmetricProductSpace G.S (G.t + 1)))
            (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
              fun x : G.S => TangentSpace 𝓘(ℝ, ℂ) x)
            (hns : ∃ J, ∀ k l, IsNearlySymmetric (range ∘ c₄ k) (range ∘ c₄ l) B V g J),
            G.p ∈ B →
            (∀ x ∉ ⋃ i, ⋃ j, range (c₄ i j),
              ∃ z ∈ B, z ∈ connectedComponentIn (⋃ i, ⋃ j, range (c₄ i j))ᶜ x) →
            (∀ k, Disjoint (closure V) (torus (range ∘ c₄ k))) →
            IsInjectiveTriangle (range ∘ c₄ 0) (range ∘ c₄ 1) (range ∘ c₄ 2)
              (fun _ : Fin 1 => G.p) B V g (hns.imp fun _ hJ => hJ 0 1)
              (hns.imp fun _ hJ => hJ 1 2) (hns.imp fun _ hJ => hJ 0 2) θ := by
  obtain ⟨γ₀, ρ, δ, hW, hγ, hρη, hδρ, hδε⟩ := G.exists_stepWidth
  refine ⟨δ / 8, by linarith [hW.near_pos],
    fun {m a c ξ r v γ b L} h hξw {W} hWf hWd i hi => ?_⟩
  have hlt : i < a * q + 1 := Nat.lt_succ_of_le hi
  have hδ' : 8 * ((((a * q : ℕ) : ℝ) + 1) * ξ) ≤ δ := by linarith
  have hb := h.below
  have hc' : c + 2 * ((a * q : ℕ) * ξ) < 0 := by nlinarith [h.pos]
  have H : G.IsFarSide (b i) (b (i + 1)) (L i) (L (i + 1)) r (-(11 / 16)) δ (decide (i ≠ 0)) := by
    rcases eq_or_ne i 0 with rfl | h0
    · obtain ⟨e₁, e₂⟩ := h.first_values
      rw [h.base_top, h.level_top, e₁, e₂]
      simpa using G.isFarSide_bridge_last h.pos h.half h.slope hδ' hδε hc' h.turns_pos le_rfl
    · obtain ⟨p, hp, -, e₁, e₂, e₃, e₄⟩ := h.step_values hlt h0
      rw [e₁, e₂, e₃, e₄, decide_eq_true h0]
      exact G.isFarSide_bridge h.shift_neg h.pos h.half h.slope hδ' hδε hp
  have D := h.step i hlt
  have D' : IsStepSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m) G.ε
      (b (i + 1)) (b i) G.η (L (i + 1)) (L i) (v (i + 1)) (v i) (γ (i + 1)) (γ i) 0 r
      (-(11 / 16)) (-(5 / 8)) (-(5 / 8)) (-(9 / 16)) := by simpa using D.symm
  have hpts : ∀ k,
      G.F.wPoint ∉ circleSet (stepFamilies G.F (v i) (v (i + 1)) (γ i) (γ (i + 1)) k) ∧
      G.F.zPoint ∉ circleSet (stepFamilies G.F (v i) (v (i + 1)) (γ i) (γ (i + 1)) k) := fun k =>
    ⟨(h.step_facts hlt).1 (-(1 / 4)) ⟨le_rfl, by norm_num⟩ k (Or.inl (by norm_num)),
      (h.step_facts hlt).1 (1 / 4) ⟨by norm_num, le_rfl⟩ k (Or.inl (by norm_num))⟩
  constructor
  · obtain ⟨Ω₄, hΩ, hw, hz, hp, hΩW, hcov, θ₁, hm₁, θ₂, hm₂, he₁, he₂, θ₀, hθ₀, hI⟩ :=
      H.exists_injectiveData ho I hW hγ hρη hδρ hδε D (h.step_facts hlt).2 (hpts 1).1 (hpts 1).2
        hWf (hWd i (hi.trans (Nat.le_succ _)))
    refine ⟨Ω₄, hΩ, hw, hz, hp, hΩW, hcov, ?_⟩
    rintro θ ⟨x, hx, hex, hθ⟩
    obtain rfl : θ = θ₀ := by
      refine Subtype.ext (hθ.trans (Eq.trans ?_ hθ₀.symm))
      rw [← hex]
      rcases eq_or_ne i 0 with rfl | h0
      · rw [if_pos rfl] at hx
        obtain rfl : x = θ₂ := (D.pair.existsUnique_second r (by simp)).unique
          ⟨hx, by simpa using hex⟩ ⟨hm₂, by simpa using he₂.symm⟩
        rfl
      · rw [if_neg h0] at hx
        obtain rfl : x = θ₁ := (D.pair.existsUnique_first r (by simp)).unique
          ⟨hx, by simpa using hex⟩ ⟨hm₁, by simpa using he₁.symm⟩
        rw [decide_eq_true h0]
        rfl
    exact hI
  · obtain ⟨Ω₄, hΩ, hw, hz, hp, hΩW, hcov, -, -, -, -, -, -, θ₀, -, hI⟩ :=
      H.symm.exists_injectiveData ho I hW hγ hρη hδρ hδε D'
        (D.isAdmissible_symm _ (h.step_facts hlt).2) (hpts 2).1 (hpts 2).2 hWf
        (hWd (i + 1) hlt)
    exact ⟨Ω₄, hΩ, hw, hz, hp, hΩW, hcov, θ₀, hI⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry

end
