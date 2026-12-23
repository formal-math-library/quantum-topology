/-
The windows at a vertex for triangles of converging families.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.BubbledCore
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.ChartsOrCentres
import Canon.Lemmas.FurtherProofs.FloerNaturality.AsymptoticEnds.Windows

/-!
# Windows at a vertex for converging families

Let families over the triangle with totally real tori converge, with their paths at a vertex, and
let maps of the disc solve their equations.  In windows that move into the vertex the maps converge
to holomorphic discs of the limit path, some of which join the corner of the limit of the maps to
their own.

## Main results

* `FurtherTheory.FloerNaturality.exists_endBreaking_of_isTorusFamily`: the windows.
-/

open Complex Filter Set Metric MeasureTheory HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherTheory.FloerNaturality

open FamilySpace (Family)
open FurtherProofs.FloerNaturality (TendstoPath)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
  {P₁ P₂ P₃ : ℕ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {P₁' P₂' P₃' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {R : ℝ} {K : ℕ → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hK : ∀ n, IsTorusFamily D (P₁ n) (P₂ n) (P₃ n) R (K n))
  (hfam : IsTorusFamily D P₁' P₂' P₃' R J) (hKJ : Tendsto K atTop (𝓝 J))
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}

include hK hfam hKJ in
/-- **The windows at a vertex.**  Let maps `u n` of the disc solve, in a chart of the strip, the
equations of converging families, which beyond the time `T` are paths, and converge beyond `T'` to a
map with another corner.  The maps `f n` near them have, along a subsequence, windows at the vertex
with discs of the limit path. -/
theorem exists_endBreaking_of_isTorusFamily {a b : Fin N} (hne : a ≠ b)
    (Tg : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a))
      e)
    {κ : Type*} [Finite κ] (h : κ → C(SymmetricProductSpace D.Surface D.d, Circle))
    {r : ℂ} (hr : ‖r‖ = 1) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {T : ℝ} {O : Set (ℝ × ℝ)}
    (hTO : ∀ z : ℝ × ℝ, T < σ * z.2 → z ∈ O)
    (hav : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), T < σ * z.2 →
      discChart r (z.1 + z.2 * I) ∉ triangleVertices)
    {u f : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hsol : ∀ n, IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a))
      (fun p => K n (discChart r (p.1 + p.2 * I))) O (cornerForm r (diskExtension (u n))))
    {F : ℕ → ℝ × ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (hF : IsStructureFamily (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a)) F)
    (hFK : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), T < σ * z.2 →
      F n z = K n (discChart r (z.1 + z.2 * I)))
    {Pn : ℕ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hPn : ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), T < σ * z.2 →
      K n (discChart r (z.1 + z.2 * I)) = Pn n z.1)
    (hPJ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), T < σ * z.2 →
      J (discChart r (z.1 + z.2 * I)) = P z.1)
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P)
    {A : ℝ} (hA : ∀ n,
      dirichletIntegral (e ∘ cornerForm r (diskExtension (u n))) univ ≤ ENNReal.ofReal A)
    (hf : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z, dist (e (f n z)) (e (u n z)) < ε)
    (hmeet : MeetsAtConcentration Δ e u f) {φ₀ : ℕ → ℕ} (hφ₀ : StrictMono φ₀)
    {U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {O' B : Set (ℝ × ℝ)} {q : ℝ}
    (hlim : IsPartLimit (fun n => e ∘ cornerForm r (diskExtension (u (φ₀ n)))) O' q B
      (e ∘ cornerForm r (diskExtension U))) {T' : ℝ}
    (hRO : {z | T' < σ * z.2} ∩ Icc (0 : ℝ) 1 ×ˢ univ ⊆ (O' ∩ Icc (0 : ℝ) 1 ×ˢ univ) \ B)
    {x x' x₀ x₁ : D.Generator a b}
    (hx : ∀ n, ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = r * (σ * I) → u n V = x.1 ∧ f n V = x.1)
    (hx' : ∀ V : closedBall (0 : ℂ) 1, (V : ℂ) = r * (σ * I) → U V = x'.1)
    (hord : σ = 1 ∧ x₀ = x' ∧ x₁ = x ∨ σ = -1 ∧ x₀ = x ∧ x₁ = x')
    (zc : ℕ → ℝ × ℝ) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∃ (φ : ℕ → ℕ) (L : Δ.EndBreaking (range D.w) h e P r σ (fun k => f (φ₀ (φ k))) x₀ x₁),
      StrictMono φ ∧
      ((Tendsto (fun n => σ * (zc (φ₀ n)).2) atTop atTop ∧
          ∀ n, zc n ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧ ENNReal.ofReal η <
            squareIntegral (e ∘ cornerForm r (diskExtension (u n))) (zc n) (ρ n)) →
        ∃ i, (L.points i).Nonempty) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  have hball : ∀ {z w : ℝ × ℝ}, w ∈ closedBall z 1 → σ * z.2 - 1 ≤ σ * w.2 := fun {z w} hw => by
    have h1 : |w.2 - z.2| ≤ 1 := (le_max_right _ _).trans (mem_closedBall.1 hw)
    have h2 : |σ * (w.2 - z.2)| ≤ 1 := by rwa [abs_mul, hσ1, one_mul]
    linarith [(abs_le.1 h2).1, mul_sub σ w.2 z.2]
  set O₁ : Set (ℝ × ℝ) := {z | T < σ * z.2} with hO₁
  have hO₁o : IsOpen O₁ := isOpen_lt continuous_const (by fun_prop)
  have hv : ∀ n, IsStripSolution (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a)) (F n) O₁
      (cornerForm r (diskExtension (u n))) := fun n =>
    ⟨hO₁o, (hsol n).contMDiffOn.mono (inter_subset_inter_left _ fun z hz => hTO z hz),
      fun z hz => by
        rw [hFK n z ⟨Ioo_subset_Icc_self hz.2.1, mem_univ _⟩ hz.1]
        exact (hsol n).equation z ⟨hTO z hz.1, hz.2⟩,
      fun t ht => (hsol n).edge_zero t (hTO _ ht), fun t ht => (hsol n).edge_one t (hTO _ ht)⟩
  obtain ⟨q₀, hq₀, hbd⟩ := exists_quantum_deriv_bound_on Tg hF
  -- concentration in translates
  have hmeet' : ∀ (χ : ℕ → ℕ) (τ : ℕ → ℝ), StrictMono χ → Tendsto (fun n => σ * τ n) atTop atTop →
      ∀ z ∈ S, (∀ s > 0, ∀ᶠ n in atTop, ENNReal.ofReal q₀ ≤ squareIntegral (fun y =>
        e (Bubble.shiftTime (cornerForm r (diskExtension (u (φ₀ (χ n))))) (τ n) y)) z s) →
      ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∃ w₀ ∈ range D.w, Δ.MeetsNear w₀ (fun n =>
        Bubble.shiftTime (cornerForm r (diskExtension (f (φ₀ (χ (θ n)))))) (τ (θ n))) z := by
    intro χ τ hχ hτ z hz hconc
    obtain ⟨θ, hθ, m, hm⟩ := hmeet r hr a b hne (fun n => φ₀ (χ n)) τ
      (fun n p => F (φ₀ (χ n)) (p + (0, τ n)))
      (fun n => (fun w : ℝ × ℝ => w + ((0 : ℝ), τ n)) ⁻¹' O₁) (hφ₀.comp hχ) (fun n => by
        have h := (hv (φ₀ (χ n))).translate_preimage (τ n)
        have hfun : (fun p : ℝ × ℝ => cornerForm r (diskExtension (u (φ₀ (χ n)))) (p + (0, τ n))) =
            Bubble.shiftTime (cornerForm r (diskExtension (u (φ₀ (χ n))))) (τ n) := funext fun p =>
          congrArg (cornerForm r (diskExtension (u (φ₀ (χ n))))) (Prod.ext (by simp) rfl)
        rw [hfun] at h
        exact h) z hz 1 one_pos (by
        filter_upwards [hτ.eventually_gt_atTop (T + 1 - σ * z.2)] with n hn w hw
        show T < σ * (w + (0, τ n)).2
        have := hball hw
        simp only [Prod.snd_add, mul_add]
        linarith) q₀ hq₀ hconc
    exact ⟨θ, hθ, _, mem_range_self m, hm⟩
  -- the structures tend to the path
  have hpath : TendstoPath σ (fun n => F (φ₀ n)) P := fun p s hs y hy => by
    have hT : T < σ * (σ * (T + 1)) := by rcases hσ with rfl | rfl <;> linarith
    have hproj : Tendsto (fun q : (ℕ × ℝ) × (Fin D.d → ℂ) => (q.1.1, q.2))
        ((atTop ×ˢ comap (σ * ·) atTop) ×ˢ 𝓝 y) (atTop ×ˢ 𝓝 y) :=
      (tendsto_fst.comp tendsto_fst).prodMk tendsto_snd
    have hlim := (tendsto_path_of_isTorusFamily (fun n => hK (φ₀ n)) hfam
      (hKJ.comp hφ₀.tendsto_atTop) hr (t := σ * (T + 1)) (Pn := fun n => Pn (φ₀ n)) (P := P)
      (fun s hs => hav (s, σ * (T + 1)) ⟨hs, mem_univ _⟩ hT)
      (fun n s hs => hPn _ (s, σ * (T + 1)) ⟨hs, mem_univ _⟩ hT)
      (fun s hs => hPJ (s, σ * (T + 1)) ⟨hs, mem_univ _⟩ hT) p hs 0 0 hy).comp hproj
    refine hlim.congr' ?_
    have hev : ∀ᶠ q : (ℕ × ℝ) × (Fin D.d → ℂ) in
        (atTop ×ˢ comap (σ * ·) atTop) ×ˢ 𝓝 y, T < σ * q.1.2 :=
      (tendsto_comap.comp (tendsto_snd.comp tendsto_fst)).eventually_gt_atTop T
    filter_upwards [hev] with q hq
    have hmem : ((s, q.1.2) : ℝ × ℝ) ∈ S := ⟨hs, mem_univ _⟩
    simp only [chartCoeff]
    rw [hFK (φ₀ q.1.1) (s, q.1.2) hmem hq, hPn (φ₀ q.1.1) (s, q.1.2) hmem hq]
    rfl
  have hT₂ : T + 2 ≤ max T' (T + 2) := le_max_right _ _
  obtain ⟨φ, L, hφ, hL⟩ := FurtherProofs.FloerNaturality.exists_endBreaking Δ Tg h hr hσ
    (R := max T' (T + 2)) (O := fun _ => O₁)
    (fun _ z _ hz w hw => show T < σ * w.2 by linarith [hball hw])
    (u := fun n => u (φ₀ n)) (f := fun n => f (φ₀ n)) (fun n => hv (φ₀ n)) hq₀
    (fun k s hs => (hbd k s hs).imp fun C hC n z => hC (φ₀ n) O₁ _ (hv (φ₀ n)) z)
    (fun n => hA _) (fun ε hε => hφ₀.tendsto_atTop.eventually (hf ε hε)) hmeet'
    (g := cornerForm r (diskExtension U)) (hlim.tendsto.mono fun z hz =>
      hRO ⟨lt_of_le_of_lt (le_max_left T' (T + 2)) hz.1, hz.2⟩) (fun n => hx _)
    (fun ε hε => exists_halfLine_dist_lt_of_vertex Tg.isClosedEmbedding.continuous _ hr hσ hx' hε)
    hord hne hP hpath (fun n => zc (φ₀ n)) (hρ.comp hφ₀.tendsto_atTop) hη
  exact ⟨φ, L, hφ, fun h => hL ⟨h.1, fun n => h.2 (φ₀ n)⟩⟩

end FurtherTheory.FloerNaturality
