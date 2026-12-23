/-
The numbers of rigid triangles of each multiplicity are those of the limit.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Divisors
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Proofs.BoundedCount

/-!
# Triangles of each multiplicity in the limit

Let families over the triangle for nearby surfaces have a limit, as for the count of rigid triangles
of bounded multiplicities, and let the classes of index zero that are nowhere negative and have at
the basepoint a multiplicity of a given set be bounded at the marked points.  Then eventually the
families have as many rigid triangles of each multiplicity in the set as the limit.

## Main results

* `IsTriangleFamilyLimit.eventually_triangleLevelCount_eq`: the count.
-/

open scoped Manifold ContDiff Topology ENNReal
open Metric Set Function Filter FloerAnalysis HeegaardFloer

noncomputable section

namespace FurtherTheory.FloerNaturality

/-- Disjoint finite sets with as many members each have unions with as many members. -/
theorem ncard_setOf_exists_eq {C Ω : Type*} {Q : C → Prop} {A B : C → Set Ω}
    (hA : ∀ c c', ∀ u ∈ A c, u ∈ A c' → c = c') (hB : ∀ c c', ∀ u ∈ B c, u ∈ B c' → c = c')
    (h : ∀ c, Q c → (A c).Finite ∧ (B c).Finite ∧ (A c).ncard = (B c).ncard) :
    {u | ∃ c, Q c ∧ u ∈ A c}.ncard = {u | ∃ c, Q c ∧ u ∈ B c}.ncard := by
  have key : ∀ {A : C → Set Ω}, (∀ c c', ∀ u ∈ A c, u ∈ A c' → c = c') →
      {u | ∃ c, Q c ∧ u ∈ A c}.ncard = Nat.card (Σ c : {c // Q c}, A c) := fun {A} hA => by
    refine (Nat.card_coe_set_eq _).symm.trans (Nat.card_eq_of_bijective
      (fun t => ⟨t.2.1, t.1.1, t.1.2, t.2.2⟩)
      ⟨?_, fun ⟨u, c, hc, hu⟩ => ⟨⟨⟨c, hc⟩, u, hu⟩, rfl⟩⟩).symm
    rintro ⟨⟨c, hc⟩, u, hu⟩ ⟨⟨c', hc'⟩, u', hu'⟩ e
    obtain rfl : u = u' := congrArg Subtype.val e
    obtain rfl := hA c c' u hu hu'
    rfl
  have he : ∀ c : {c // Q c}, Nonempty (A c ≃ B c) := fun c => by
    obtain ⟨hfA, hfB, hc⟩ := h c c.2
    have := hfA.to_subtype
    have := hfB.to_subtype
    exact ⟨(Finite.equivFinOfCardEq hc).trans (Finite.equivFinOfCardEq rfl).symm⟩
  rw [key hA, key hB]
  exact Nat.card_congr (Equiv.sigmaCongrRight fun c => (he c).some)

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : P → Type}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)]
  {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace (T a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set P} {a₀ : P} {W : Set (SymmetricProductSpace D.Surface D.d)}
  {σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ T a₀} {i j l : Fin N} {p : ℝ≥0∞} [Fact (1 ≤ p)] {R : ℝ}
  {ι : Type*} {𝔩 : Filter ι} {τ : ι → P}
  {J : ι → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K : ι → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

omit [NormedSpace ℝ P] in
/-- Families that are all the limit have it as limit. -/
theorem IsTriangleFamilyLimit.const
    (hlim : IsTriangleFamilyLimit Φ Δ.nearDiagonal Δ.metric R 𝔩 τ J K a₀ J₀ K₀) {ι' : Type*}
    (𝔩' : Filter ι') : IsTriangleFamilyLimit Φ Δ.nearDiagonal Δ.metric R 𝔩' (fun _ => a₀)
      (fun _ => J₀) (fun _ => K₀) a₀ J₀ K₀ where
  base_path := hlim.base_path
  base_family := hlim.base_family
  path := Eventually.of_forall fun _ => hlim.base_path
  family := Eventually.of_forall fun _ => hlim.base_family
  tendsto_param := tendsto_const_nhds
  tendsto_path _ := tendsto_const_nhds
  tendsto_family := tendsto_const_nhds

/-- **The number of rigid triangles of each multiplicity in the limit.**  Let `M` bound the classes
of index zero through the corners in `B'` that are nowhere negative and have a multiplicity in `Λ`
at `q`.  Where the count of the rigid triangles of multiplicities at most `M` persists, eventually
the families have as many rigid triangles of each multiplicity in `Λ` through these corners as the
limit. -/
theorem IsTriangleFamilyLimit.eventually_triangleLevelCount_eq [𝔩.IsCountablyGenerated]
    (hlim : IsTriangleFamilyLimit Φ Δ.nearDiagonal Δ.metric R 𝔩 τ J K a₀ J₀ K₀)
    (hF : IsTrivialisedFamily h Φ Δ.metric g' U a₀ W) (hσ : ∀ x, h a₀ x = σ x)
    (hWV : W ⊆ Δ.nearDiagonal) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
    [Subsingleton (Fin D.k)] (m₀ : Fin D.k)
    {A : Set (D.Generator i j)} {B : Set (D.Generator j l)} {C : Set (D.Generator i l)}
    (hA : HasPositiveIndexOn D (J₀ 0) A) (hB : HasPositiveIndexOn D (J₀ 1) B)
    (hC : HasPositiveIndexOn D (J₀ 2) C) {M : ℕ}
    (h0 : ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ, ∀ μ,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
      0 ≤ μ ∧ (μ = 0 → IsRegularTriangle p K₀ (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 y.1 v.1 u))
    {q : D.Surface} {Λ : Set ℤ} {B' : Set (D.Generator j l)}
    (hM : ∀ x ∈ A, ∀ y ∈ B', ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      (∃ n ∈ Λ, IsTriangleMultiplicity q ψ n) →
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k) →
      ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ))
    (hB' : B' ⊆ B := by exact subset_rfl) :
    ∀ᶠ o in 𝔩, ∀ x ∈ A, ∀ y ∈ B', ∀ v ∈ C, ∀ n ∈ Λ,
      triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) q (K o)
          x.1 y.1 v.1 n =
        triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) q K₀
          x.1 y.1 v.1 n := by
  rcases 𝔩.eq_or_neBot with rfl | _
  · exact eventually_bot
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hF.isOpen_params a₀ hF.base_mem
  obtain ⟨o₀, ho₀⟩ := ((hlim.const 𝔩).eventually_ncard_eq_of_le hF hσ hWV hij hjl hil hp hp' m₀ hA
    hB hC h0).exists
  filter_upwards [hlim.eventually_ncard_eq_of_le hF hσ hWV hij hjl hil hp hp' m₀ hA hB hC h0,
    hlim.tendsto_param.eventually (ball_mem_nhds a₀ hr), hlim.family]
    with o ho hor hK x hx y hy v hv n hn
  -- a class with a triangle is nowhere negative, hence bounded
  have hmem : ∀ ψ : D.TriClass x y v,
      (∀ μ, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ ↔
        μ = 0) ∧ (∀ m, IsTriangleMultiplicity q ψ m ↔ m = n) →
      ∀ {a J₁ J₂ J₃ L}, a ∈ ball a₀ r →
        IsTriangleFamilyThrough (Φ a) Δ.nearDiagonal Δ.metric J₁ J₂ J₃ R L →
        ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) L ψ,
          ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ) :=
    fun ψ hψ {a _ _ _ L} ha hL u hu => hM x hx y hy v hv ψ ((hψ.1 0).2 rfl)
      ⟨n, hn, (hψ.2 n).2 rfl⟩ fun z hz k hk => (multiplicity_nonneg hF hWV hrU ha hL hu
        (Δ.marked_finite_and_off.2 z hz) hk).1
  have hdisj : ∀ (L : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
      (ψ ψ' : D.TriClass x y v), ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) L ψ,
        u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) L ψ' → ψ = ψ' := fun L ψ ψ' u hu hu' =>
    hu.2.1.symm.trans hu'.2.1
  simp only [triangleLevelCount, ← and_assoc]
  refine congrArg (Nat.cast (R := ZMod 2))
    (ncard_setOf_exists_eq (hdisj _) (hdisj _) fun ψ hψ => ?_)
  by_cases hψM : ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)
  · have h := ho x hx y (hB' hy) v hv ψ hψM ((hψ.1 0).2 rfl)
    exact ⟨h.1, (ho₀ x hx y (hB' hy) v hv ψ hψM ((hψ.1 0).2 rfl)).1, h.2⟩
  · have h₁ := eq_empty_iff_forall_notMem.2 fun u hu => hψM (hmem ψ hψ hor hK u hu)
    have h₀ := eq_empty_iff_forall_notMem.2 fun u hu =>
      hψM (hmem ψ hψ (mem_ball_self hr) hlim.base_family u hu)
    rw [h₁, h₀]
    exact ⟨finite_empty, finite_empty, rfl⟩

end FurtherTheory.FloerNaturality
