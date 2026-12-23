/-
Regular families near one whose rigid triangles are regular at some corners only.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CyclicSymmetry.Proofs.GenericCount

/-!
# Rigid triangles at chosen corners

On a diagram with one basepoint let a family over the triangle have no triangles of negative index,
and let its triangles of index zero be regular at some triples of corners, where the classes of
index zero of holomorphic triangles are bounded.  Then for all paths near those at the vertices
every generic property holds for a family with these paths that has as many rigid triangles at these
corners.

## Main results

* `FurtherProofs.FloerNaturality.eventually_triangleLevelCount_eq_at`: families with a limit.
* `FurtherProofs.FloerNaturality.exists_nhds_generic_triangleLevelCount_eq`: generic families.
-/

open scoped Manifold ContDiff Topology ENNReal
open Metric Set Function Filter FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}

/-- A family through the identity is a family over the triangle. -/
theorem isTriangleFamily_of_refl
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {R : ℝ} {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : IsTriangleFamilyThrough (Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d) ∞) Δ.nearDiagonal Δ.metric Jab Jbc Jac R K) :
    IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric Jab Jbc Jac R K := by
  obtain ⟨I, hI⟩ := Δ.exists_isNearlySymmetric
  have key : ∀ z ∈ puncturedTriangle, IsNearlySymmetricPathFor SymmetricProductSpace.mk
      Δ.nearDiagonal Δ.metric fun _ => K z := fun z hz =>
    have h := hK.isNearlySymmetricThrough z hz
    ⟨h.isAlmostComplexPath, fun s hs x hx v => DFunLike.congr_fun ((h.eq_pullback s hs x hx).trans
      (congrFun (congrFun (pullbackPath_refl _) s) x)) v, h.tames⟩
  exact ⟨hK.contMDiffOn, fun z hz => ⟨⟨(hI i j).1, key z hz⟩, (hI j l).1, key z hz⟩, hK.incoming,
    hK.corner, hK.outgoing⟩

variable (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {J₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ₀ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J₀ k))
  [Subsingleton (Fin D.k)] (m₀ : Fin D.k) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {A : Set (D.Generator i j)} {B : Set (D.Generator j l)} {C : Set (D.Generator i l)}
  (hA : HasPositiveIndexOn D (J₀ 0) A) (hB : HasPositiveIndexOn D (J₀ 1) B)
  (hC : HasPositiveIndexOn D (J₀ 2) C) {R : ℝ}
  {K₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hK₀ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
    Δ.nearDiagonal Δ.metric (J₀ 0) (J₀ 1) (J₀ 2) R K₀)
  (h0 : ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
    ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ, ∀ μ,
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ → 0 ≤ μ)
  {E : Set (D.Generator i j × D.Generator j l × D.Generator i l)} (hE : E ⊆ A ×ˢ B ×ˢ C)
  (hreg : ∀ c ∈ E, ∀ ψ : D.TriClass c.1 c.2.1 c.2.2,
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
    ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ, IsRegularTriangle p K₀ (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) c.1.1 c.2.1.1 c.2.2.1 u)
  {M : ℕ} (hM : ∀ c ∈ E, ∀ ψ : D.TriClass c.1 c.2.1 c.2.2,
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
    (∃ P₁ P₂ P₃ τ L, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric P₁ P₂ P₃ τ L ∧
        (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) L ψ).Nonempty) →
    ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ))

include hij hjl hil hJ₀ m₀ hp hp' hA hB hC hK₀ h0 hE hreg hM

omit hJ₀ hK₀ in
/-- **Families with a limit** have eventually as many rigid triangles as the limit at the chosen
corners. -/
theorem eventually_triangleLevelCount_eq_at {τ : ℕ → ℝ}
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {K : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hlim : IsTriangleFamilyLimit (fun _ : ℝ => Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d) ∞) Δ.nearDiagonal Δ.metric R atTop τ J K 0 J₀ K₀) :
    ∀ᶠ o in atTop, ∀ c ∈ E, ∀ q n,
      triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) q (K o)
          c.1.1 c.2.1.1 c.2.2.1 n =
        triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) q K₀
          c.1.1 c.2.1.1 c.2.2.1 n := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have hF : IsTrivialisedFamily (T := fun _ : ℝ => D.Surface)
      (fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞)
      (fun _ => Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) ∞)
      Δ.metric (fun _ => Δ.metric) univ 0 ∅ :=
    (Δ.pairData i j hij).toNearlySymmetricData.isTrivialisedFamily_refl
  have key : ∀ c : E, ∀ {τ : ℕ → ℝ} {J : ℕ → Fin 3 → _} {K : ℕ → _},
      IsTriangleFamilyLimit (fun _ : ℝ => Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d) ∞) Δ.nearDiagonal Δ.metric R atTop τ J K 0 J₀ K₀ →
      ∀ᶠ o in atTop, ∀ ψ ∈ {ψ : D.TriClass c.1.1 c.1.2.1 c.1.2.2 |
        (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) ∧
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0},
        (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K o) ψ).Finite ∧
          (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K o) ψ).ncard =
            (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ).ncard := fun ⟨c, hc⟩ {τ J K} hlim => by
    obtain ⟨hx, hy, hv⟩ := hE hc
    refine hlim.eventually_ncard_eq (T := fun _ : ℝ => D.Surface)
      (h := fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞) hF
      (σ := Diffeomorph.refl 𝓘(ℂ) D.Surface _) (fun _ => rfl) (empty_subset _) hij hjl hil hp hp'
      (fun ψ hψ => hψ.2) (fun ψ hψ u hu => hreg c hc ψ hψ.2 u hu) fun o ψ u ho hψ => ?_
    obtain ⟨φ, hφ, c₀, hev, w, hw, ht⟩ := hlim.exists_subseq_tendsto_triangle
      (T := fun _ : ℝ => D.Surface) (h := fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞) hF
      (σ := Diffeomorph.refl 𝓘(ℂ) D.Surface _) (fun _ => rfl) (empty_subset _) hij hjl hil m₀ hA hB
      hC (fun x hx y hy v hv ψ ⟨u, hu⟩ _ μ hμ => h0 x hx y hy v hv ψ u hu μ hμ) hx hy hv
      (fun n => (hψ n).1.1) ho (fun n => (hψ n).2) fun n => ⟨0, le_rfl, (hψ n).1.2⟩
    obtain ⟨n, rfl⟩ := hev.exists
    exact ⟨φ, hφ, _, (hψ (φ n)).1, w, hw, ht⟩
  have hconst : ∀ c : E, ∀ ψ : D.TriClass c.1.1 c.1.2.1 c.1.2.2,
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ).Finite := fun c ψ h₁ h₂ =>
    ((key c (hlim.const atTop)).exists.choose_spec ψ ⟨h₁, h₂⟩).1
  filter_upwards [eventually_all.2 fun c : E => key c hlim, hlim.family] with o ho hK c hc q n
  have hdisj : ∀ (L : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
      (ψ ψ' : D.TriClass c.1 c.2.1 c.2.2), ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) L ψ,
        u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) L ψ' → ψ = ψ' := fun L ψ ψ' u hu hu' =>
    hu.2.1.symm.trans hu'.2.1
  simp only [triangleLevelCount, ← and_assoc]
  refine congrArg (Nat.cast (R := ZMod 2))
    (ncard_setOf_exists_eq (hdisj _) (hdisj _) fun ψ hψ => ?_)
  have hψ0 := (hψ.1 0).2 rfl
  by_cases hψM : ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)
  · have h := ho ⟨c, hc⟩ ψ ⟨hψM, hψ0⟩
    exact ⟨h.1, hconst ⟨c, hc⟩ ψ hψM hψ0, h.2⟩
  · have hemp : ∀ {J₁ J₂ J₃ L}, IsTriangleFamilyThrough (Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d) ∞) Δ.nearDiagonal Δ.metric J₁ J₂ J₃ R L →
        triangleModuli 𝓘(ℝ, Fin D.d → ℂ) L ψ = ∅ := fun hL =>
      eq_empty_iff_forall_notMem.2 fun u hu => hψM (hM c hc ψ hψ0
        ⟨_, _, _, _, _, isTriangleFamily_of_refl Δ hL, u, hu⟩)
    rw [hemp hK, hemp hlim.base_family]
    exact ⟨finite_empty, finite_empty, rfl⟩

/-- **Generic families near a given one** have as many rigid triangles at the chosen corners. -/
theorem exists_nhds_generic_triangleLevelCount_eq (hR : 1 ≤ R) :
    ∃ O : Fin 3 → Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)),
      (∀ k, O k ∈ 𝓝 (J₀ k)) ∧
      ∀ J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
        (∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J k)) →
        (∀ k, J k ∈ O k) → ∀ Q, HoldsForGenericTriangleFamily (range ∘ D.curve i)
            (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J 0) (J 1)
            (J 2) Q →
          ∃ K, Q K ∧ ∀ c ∈ E, ∀ q n,
            triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) q K
                c.1.1 c.2.1.1 c.2.2.1 n =
              triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) q K₀
                c.1.1 c.2.1.1 c.2.2.1 n := by
  have hF : IsTrivialisedFamily (T := fun _ : ℝ => D.Surface)
      (fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞)
      (fun _ => Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) ∞)
      Δ.metric (fun _ => Δ.metric) univ 0 ∅ :=
    (Δ.pairData i j hij).toNearlySymmetricData.isTrivialisedFamily_refl
  obtain ⟨O₀, hO₀, O, hO, h⟩ := exists_nhds_forall_generic hF (empty_subset _) i j l hR
    (fun k => isNearlySymmetricThrough_refl Δ (hJ₀ k)) (isTriangleFamilyThrough_refl Δ hK₀)
    (Z := fun K => ∀ c ∈ E, ∀ q n,
      triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) q K
          c.1.1 c.2.1.1 c.2.2.1 n =
        triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) q K₀
          c.1.1 c.2.1.1 c.2.2.1 n)
    (eventually_triangleLevelCount_eq_at Δ hij hjl hil m₀ hp hp' hA hB hC h0 hE hreg hM)
  have hV : (dataAt hF (mem_univ 0) (empty_subset _)).nearDiagonal = Δ.nearDiagonal := image_id _
  have hB' : (dataAt hF (mem_univ 0) (empty_subset _)).marked = Δ.marked := image_id _
  refine ⟨O, hO, fun J hJ hJO Q hQ => ?_⟩
  obtain ⟨K, hK, hcount⟩ := h 0 (mem_of_mem_nhds hO₀) (mem_univ _) J
    (fun k => by rw [hV]; exact hJ k) (fun k => by rw [pullbackPath_refl]; exact hJO k) Q
    (by rw [hV, hB']; exact hQ)
  have hpull : pullbackFamily (Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d) ∞) K = K :=
    funext fun z => congrFun (pullbackPath_refl fun _ => K z) 0
  rw [hpull] at hcount
  exact ⟨K, hK, hcount⟩

end FurtherProofs.FloerNaturality
