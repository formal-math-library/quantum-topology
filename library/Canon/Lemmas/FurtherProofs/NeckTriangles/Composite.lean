/-
The composite of a limit triangle with the discs at its vertices.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Chains
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.CoreTurns
import Canon.Lemmas.FurtherProofs.NeckTriangles.EndChains

/-!
# The composite of the limits

Maps of the disc that are triangles outside shrinking squares converge to a holomorphic triangle and
break into chains of discs at its vertices.  The composite is a class of triangles with the corners
of the maps.  Its multiplicities are the sums of those of the limits, each disc adds at least one to
the index, and given maps to the circle turn along it as along the maps of the sequence.

## Main results

* `FurtherProofs.NeckTriangles.exists_composite_class`: the composite.
-/

open Complex Filter Set Metric HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.NeckTriangles

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {i j l : Fin N}
  {Jab Jbc Jac : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
  {W : Type*} [NormedAddCommGroup W] {e : SymmetricProductSpace D.Surface D.d → W}
  {f : ℕ → ℂ → SymmetricProductSpace D.Surface D.d}
  {κ : Type*} {h : κ → C(SymmetricProductSpace D.Surface D.d, Circle)}
  {G : ℕ → κ → C(closedBall (0 : ℂ) 1, Circle)}

section Chain

variable {a b : Fin N} {r : ℂ} {σ : ℝ} {O : ℕ → Set (ℝ × ℝ)} {x₀ x₁ : D.Generator a b}
  (L : EndLimits Δ e Jab r σ f O h G x₀ x₁)

/-- The ends of the discs of the chain. -/
theorem EndLimits.apply_ends (k : Fin L.length) :
    L.disc (L.place k) StripPath.bottomPoint = (L.corner k.castSucc).1 ∧
      L.disc (L.place k) StripPath.topPoint = (L.corner k.succ).1 :=
  ⟨((L.whitney _).1 _ rfl).trans (L.chain.source k),
    ((L.whitney _).2.1 _ rfl).trans (L.chain.target k)⟩

/-- Without discs the chain joins a corner to itself. -/
theorem EndLimits.eq_of_length_eq_zero (hL : L.length = 0) : x₁ = x₀ :=
  L.chain.last.symm.trans ((congrArg L.corner (Fin.ext (by simp [hL]))).trans L.chain.first)

/-- At a marked point the discs of the chain have no more than the multiplicity of all discs. -/
theorem EndLimits.sum_place_le {w₀ : D.Surface} (hw₀ : w₀ ∈ Δ.marked) {n : Fin L.size → ℤ}
    (hn : ∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve a)
      (range ∘ D.curve b) w₀ (Quot.mk _ ⟨L.disc k, L.whitney k⟩) (n k)) :
    ∑ k, n (L.place k) ≤ ∑ k, n k := by
  classical
  rw [← Finset.sum_image (f := n) fun a _ b _ h => L.chain.injective h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ =>
    Δ.multiplicity_nonneg_of_holomorphicIn hw₀ (L.whitney k) (L.holo k) (hn k)

end Chain

/-- **The composite.**  A limit triangle and the chains at its vertices splice into a class with the
corners of the maps, whose index exceeds that of the triangle by at least the number of discs, whose
multiplicities are the sums and along which the maps `h` turn as the maps `G n`, late in the
sequence. -/
theorem exists_composite_class [Fintype κ] (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (h1ab : D.HasPositiveIndex i j Jab) (h1bc : D.HasPositiveIndex j l Jbc)
    (h1ac : D.HasPositiveIndex i l Jac) {x x' : D.Generator i j} {y y' : D.Generator j l}
    {v v' : D.Generator i l} {O₁ O₂ O₃ : ℕ → Set (ℝ × ℝ)}
    (L₁ : EndLimits Δ e Jab 1 (-1) f O₁ h G x x') (L₂ : EndLimits Δ e Jbc (-I) (-1) f O₂ h G y y')
    (L₃ : EndLimits Δ e Jac 1 1 f O₃ h G v' v)
    {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hU : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x'.1 y'.1 v'.1 U) {μ₀ : ℤ}
    (hμ₀ : D.IndexAtLeast (Quot.mk _ ⟨U, hU⟩ : D.TriClass x' y' v') μ₀)
    {q : Fin D.k → D.Surface} (hq : ∀ o a k, q o ∉ (range ∘ D.curve a) k) {n₀ : Fin D.k → ℤ}
    (hn₀ : ∀ o, IsTriangleMultiplicity (q o) (Quot.mk _ ⟨U, hU⟩ : D.TriClass x' y' v') (n₀ o))
    {n₁ : Fin D.k → Fin L₁.size → ℤ} {n₂ : Fin D.k → Fin L₂.size → ℤ}
    {n₃ : Fin D.k → Fin L₃.size → ℤ}
    (hn₁ : ∀ o k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
      (range ∘ D.curve j) (q o) (Quot.mk _ ⟨L₁.disc k, L₁.whitney k⟩) (n₁ o k))
    (hn₂ : ∀ o k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve j)
      (range ∘ D.curve l) (q o) (Quot.mk _ ⟨L₂.disc k, L₂.whitney k⟩) (n₂ o k))
    (hn₃ : ∀ o k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
      (range ∘ D.curve l) (q o) (Quot.mk _ ⟨L₃.disc k, L₃.whitney k⟩) (n₃ o k))
    (hG : ∀ n k, ∀ z : closedBall (0 : ℂ) 1, ((z : ℂ) = -I → G n k z = h k x.1) ∧
      ((z : ℂ) = -1 → G n k z = h k y.1) ∧ ((z : ℂ) = I → G n k z = h k v.1))
    {F : Set ℂ} (hF : F.Finite)
    (hlim : TendstoLocallyUniformlyOn (fun n => diskExtension (ContinuousMap.pi (G n)))
      (diskExtension ((ContinuousMap.pi h).comp U)) atTop (ball 0 1 \ F)) :
    ∃ (uc : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (huc : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x.1 y.1 v.1 uc),
      D.IndexAtLeast (Quot.mk _ ⟨uc, huc⟩ : D.TriClass x y v)
        (μ₀ + L₁.length + L₂.length + L₃.length) ∧
      (∀ o, IsTriangleMultiplicity (q o) (Quot.mk _ ⟨uc, huc⟩ : D.TriClass x y v)
        (n₀ o + ∑ k, n₁ o (L₁.place k) + ∑ k, n₂ o (L₂.place k) + ∑ k, n₃ o (L₃.place k))) ∧
      ∀ᶠ n in atTop, ∀ k (Θc Θ : C(closedBall (0 : ℂ) 1, ℝ)),
        (∀ z, Circle.exp (Θc z) = h k (uc z)) → (∀ z, Circle.exp (Θ z) = G n k z) →
        ∀ z z' : closedBall (0 : ℂ) 1, (z : ℂ) ∈ ({-I, -1, I} : Set ℂ) →
          (z' : ℂ) ∈ ({-I, -1, I} : Set ℂ) → Θ z' - Θ z = Θc z' - Θc z := by
  classical
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  let pm : closedBall (0 : ℂ) 1 := ⟨-1, by simp⟩
  -- the turns of the limit and of the discs of the chains
  choose Λ hΛ using fun k => Bubble.exists_angle_closedBall ((h k).comp U)
  have hT₀ : HasTurns h (Quot.mk _ ⟨U, hU⟩ : D.TriClass x' y' v') fun k =>
      (Λ k pm - Λ k StripPath.bottomPoint, Λ k StripPath.topPoint - Λ k StripPath.bottomPoint) :=
    ⟨U, hU, rfl, fun k Θ hΘ z hz => by
      obtain rfl : z = pm := Subtype.ext hz
      have heq := Bubble.sub_eq_sub_of_exp_eq Θ.continuous (Λ k).continuous
        fun z => (hΘ z).trans (hΛ k z).symm
      exact Prod.ext
        (by linarith [heq pm StripPath.bottomPoint])
        (by linarith [heq StripPath.topPoint StripPath.bottomPoint])⟩
  choose f₁ hf₁ using fun a k => Bubble.exists_forall_turn_eq ((h k).comp (L₁.disc a))
  choose f₂ hf₂ using fun a k => Bubble.exists_forall_turn_eq ((h k).comp (L₂.disc a))
  choose f₃ hf₃ using fun a k => Bubble.exists_forall_turn_eq ((h k).comp (L₃.disc a))
  obtain ⟨c₁, hc₁, hm₁, hT₁⟩ := (isIndexChain_of_isDiscChain hij h1ab L₁.chain).exists_spliceFirst
    hij hjl hil hq L₁.whitney hn₁ hμ₀ hn₀ hf₁ hT₀
  obtain ⟨c₂, hc₂, hm₂, hT₂⟩ := (isIndexChain_of_isDiscChain hjl h1bc L₂.chain).exists_spliceSecond
    hij hjl hil hq L₂.whitney hn₂ hc₁ hm₁ hf₂ hT₁
  obtain ⟨c₃, hc₃, hm₃, uc, huc, rfl, hT₃⟩ :=
    (isIndexChain_of_isDiscChain hil h1ac L₃.chain).exists_spliceThird hij hjl hil hq L₃.whitney hn₃
      hc₂ hm₂ hf₃ hT₂
  refine ⟨uc, huc, by simpa using hc₃, hm₃, ?_⟩
  -- late in the sequence the maps turn between the vertices as the composite does
  set H := ContinuousMap.pi h with hH
  have hV₁ : ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = 1 * ((-1 : ℝ) * I) →
      (-1 : ℝ) = 1 ∧ H.comp U V = H (L₁.corner 0).1 ∧
          (∀ n, ContinuousMap.pi (G n) V = H (L₁.corner (Fin.last _)).1) ∨
        (-1 : ℝ) = -1 ∧ H.comp U V = H (L₁.corner (Fin.last _)).1 ∧
          ∀ n, ContinuousMap.pi (G n) V = H (L₁.corner 0).1 := fun V hV => by
    have hV' : (V : ℂ) = -I := by simpa using hV
    refine Or.inr ⟨rfl, ?_, fun n => ?_⟩
    · rw [L₁.chain.last]
      exact congrArg H (hU.1 _ hV')
    · rw [L₁.chain.first]
      exact funext fun k => (hG n k V).1 hV'
  have hV₂ : ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = -I * ((-1 : ℝ) * I) →
      (-1 : ℝ) = 1 ∧ H.comp U V = H (L₂.corner 0).1 ∧
          (∀ n, ContinuousMap.pi (G n) V = H (L₂.corner (Fin.last _)).1) ∨
        (-1 : ℝ) = -1 ∧ H.comp U V = H (L₂.corner (Fin.last _)).1 ∧
          ∀ n, ContinuousMap.pi (G n) V = H (L₂.corner 0).1 := fun V hV => by
    have hV' : (V : ℂ) = -1 := by simpa using hV
    refine Or.inr ⟨rfl, ?_, fun n => ?_⟩
    · rw [L₂.chain.last]
      exact congrArg H (hU.2.1 _ hV')
    · rw [L₂.chain.first]
      exact funext fun k => (hG n k V).2.1 hV'
  have hV₃ : ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = 1 * ((1 : ℝ) * I) →
      (1 : ℝ) = 1 ∧ H.comp U V = H (L₃.corner 0).1 ∧
          (∀ n, ContinuousMap.pi (G n) V = H (L₃.corner (Fin.last _)).1) ∨
        (1 : ℝ) = -1 ∧ H.comp U V = H (L₃.corner (Fin.last _)).1 ∧
          ∀ n, ContinuousMap.pi (G n) V = H (L₃.corner 0).1 := fun V hV => by
    have hV' : (V : ℂ) = I := by simpa using hV
    refine Or.inl ⟨rfl, ?_, fun n => ?_⟩
    · rw [L₃.chain.first]
      exact congrArg H (hU.2.2.1 _ hV')
    · rw [L₃.chain.last]
      exact funext fun k => (hG n k V).2.2 hV'
  have hends : ∀ {a b : Fin N} {P : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p} {r : ℂ} {σ : ℝ}
      {O : ℕ → Set (ℝ × ℝ)} {x₀ x₁ : D.Generator a b} (L : EndLimits Δ e P r σ f O h G x₀ x₁) k,
      H.comp (L.disc (L.place k)) StripPath.bottomPoint = H (L.corner k.castSucc).1 ∧
        H.comp (L.disc (L.place k)) StripPath.topPoint = H (L.corner k.succ).1 := fun L k =>
    ⟨congrArg H (L.apply_ends k).1, congrArg H (L.apply_ends k).2⟩
  have h12 := fun k => L₁.turns.eventually_end_eq (e := id) Topology.IsEmbedding.id L₂.turns
    norm_one (by simp) (Or.inr rfl) (Or.inr rfl) (p := fun a => H (L₁.corner a).1)
    (p' := fun a => H (L₂.corner a).1) (hends L₁) (hends L₂) hV₁ hV₂ hF hlim k
  have h13 := fun k => L₁.turns.eventually_end_eq (e := id) Topology.IsEmbedding.id L₃.turns
    norm_one norm_one (Or.inr rfl) (Or.inl rfl) (p := fun a => H (L₁.corner a).1)
    (p' := fun a => H (L₃.corner a).1) (hends L₁) (hends L₃) hV₁ hV₃ hF hlim k
  filter_upwards [eventually_all.2 fun k => (h12 k).and (h13 k)] with n hn k Θc Θ hΘc hΘ z z' hz hz'
  obtain ⟨h12', h13'⟩ := hn k
  choose Θ₁ hΘ₁ using fun a => Bubble.exists_angle_closedBall ((h k).comp (L₁.disc (L₁.place a)))
  choose Θ₂ hΘ₂ using fun a => Bubble.exists_angle_closedBall ((h k).comp (L₂.disc (L₂.place a)))
  choose Θ₃ hΘ₃ using fun a => Bubble.exists_angle_closedBall ((h k).comp (L₃.disc (L₃.place a)))
  have e12 := h12' Θ (Λ k) hΘ (hΛ k) Θ₁ hΘ₁ Θ₂ hΘ₂ StripPath.bottomPoint pm
    (show (-I : ℂ) = 1 * ((-1 : ℝ) * I) by simp) (show (-1 : ℂ) = -I * ((-1 : ℝ) * I) by simp)
  have e13 := h13' Θ (Λ k) hΘ (hΛ k) Θ₁ hΘ₁ Θ₃ hΘ₃ StripPath.bottomPoint StripPath.topPoint
    (show (-I : ℂ) = 1 * ((-1 : ℝ) * I) by simp) (show (I : ℂ) = 1 * ((1 : ℝ) * I) by simp)
  have hc := Prod.ext_iff.1 (hT₃ k Θc hΘc pm rfl)
  simp only [hf₁ _ k _ (hΘ₁ _), hf₂ _ k _ (hΘ₂ _)] at e12
  simp only [hf₁ _ k _ (hΘ₁ _), hf₃ _ k _ (hΘ₃ _)] at e13
  have hcases : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ ({-I, -1, I} : Set ℂ) →
      Θ z - Θc z = Θ StripPath.bottomPoint - Θc StripPath.bottomPoint := fun z hz => by
    rcases hz with hz | hz | hz
    · rw [show z = StripPath.bottomPoint from Subtype.ext hz]
    · rw [show z = pm from Subtype.ext hz]
      linarith [hc.1]
    · rw [show z = StripPath.topPoint from Subtype.ext hz]
      linarith [hc.2]
  linarith [hcases z hz, hcases z' hz']

end FurtherProofs.NeckTriangles

end
