/-
The surgery triangle from the maps of three bordisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Operators
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Moves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.CircleFunction
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.FilledMaps
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Law

/-!
# The surgery triangle from the maps of three bordisms

The three bordisms of a surgery triangle are parts of one closed four-manifold.  If their maps make
up an exact triangle, then it has the properties of the surgery triangle: a surface off the solid
torus is moved through the closed four-manifold.

## Main results

* `FurtherProofs.InstantonKnot.exists_circuitFunction`: maps to the circle on the three manifolds
  and on the closed four-manifold.
* `FurtherProofs.InstantonKnot.exists_exactTriangle`: the surgery triangle.
-/

open scoped Manifold ContDiff
open Set Manifold Clasper InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

section

variable {P : Fin 3 → Marked} {κ : ℝ × ℂ → (P 0).Y} {f : (P 0).Y → (P 1).Y} {ν : ℝ × ℂ → (P 1).Y}
  {f' : (P 0).Y → (P 2).Y} {ν' : ℝ × ℂ → (P 2).Y} (h : (P 0).IsSurgery (P 1) κ f ν)
  (h' : (P 0).IsSurgery (P 2) (turnedTube κ 1) f' ν') (hτ : IsTube (unroll κ))
  {ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) (P 0).Y (P k).Y ∞} {τ' : ∀ k, Circle × ℂ → (P k).Y}
  (hψ : ∀ k : Fin 3, IsFilling k (unroll κ) (ψ k) (τ' k)) (h₀ : ∀ y ∈ hτ.exterior, ψ 0 y = y)
  (h₁ : ∀ y ∈ hτ.exterior, ψ 1 y = f y) (h₂ : ∀ y ∈ hτ.exterior, ψ 2 y = f' y)
include h h' hψ h₀ h₁ h₂

/-- Maps to the circle on the three fillings which have one class off the solid torus have a
counterpart on the closed four-manifold. -/
theorem exists_circuitFunction {θ : ∀ k, (P k).Y → ℂ} (hθ : ∀ k, IsCircleMap (θ k))
    (hs : SameClassOn (solidTorus κ)ᶜ (θ 0) (θ 1 ∘ f))
    (hs' : SameClassOn (solidTorus κ)ᶜ (θ 0) (θ 2 ∘ f')) :
    ∃ (η : ∀ k, (P k).Y → ℂ) (Θ : Circuit hτ → ℂ),
      (∀ k, IsCircleMap (η k) ∧ SameClassOn univ (θ k) (η k)) ∧ ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ Θ ∧
        (∀ x, ‖Θ x‖ = 1) ∧ ∀ k x, Θ x = η k (Circuit.levelMap hτ (ψ k) (τ' k) k x).2 := by
  obtain ⟨η, hη, hθη, hη1⟩ := h.exists_eq_one (hθ 0) (hθ 1) hs
  have hcore (y) : y ∈ hτ.exterior ↔ y ∉ GraphClasper.tubeCores fun _ : Unit => κ := by
    rw [tubeCores_eq_range fun s t hst => (h.isFramedSurgery.1.2.2.2 () () (s, 0) (by simp) (t, 0)
      (by simp)).2 ⟨rfl, rfl, hst⟩]
    rfl
  have hturn : (GraphClasper.tubeCores fun _ : Unit => turnedTube κ 1) =
      GraphClasper.tubeCores fun _ : Unit => κ := by
    simp [GraphClasper.tubeCores, turnedTube]
  obtain ⟨η₁, hη₁, h1, h2, h3⟩ := h.exists_comp_eq hη one_half_pos hη1
  obtain ⟨η₂, hη₂, h4, h5, h6⟩ := h'.exists_comp_eq hη one_half_pos fun p hp => hη1 _ <| by
    rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hturn] at h4 h5
  obtain ⟨Θ, hΘ, hΘ1, hΘη⟩ := Circuit.exists_circleFunction hτ hη.contMDiff hη.norm_eq_one
    one_half_pos fun q hq => hη1 (Complex.arg q.1, disc q.2) <| by
      have h7 : 1 ≤ √(1 + ‖q.2‖ ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
      rw [disc_apply, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h7)).trans_lt hq
  have htarget (k : Fin 3) (a : Circle) (y) (hy : y ∈ hτ.exterior) : ψ k y ≠ τ' k (a, 0) := fun e =>
    ((hψ k).target_eq ▸ (ψ k).map_source ((hψ k).source_eq ▸ hy) :
      ψ k y ∈ (range fun a => τ' k (a, 0))ᶜ) ⟨a, e.symm⟩
  have hu := hθη.symm.mono (subset_univ (solidTorus κ)ᶜ)
  refine ⟨fun k => match k with | 0 => η | 1 => η₁ | 2 => η₂, Θ, fun k => ?_, hΘ, hΘ1, fun k => ?_⟩
  · fin_cases k
    · exact ⟨hη, hθη⟩
    · exact ⟨hη₁, h3 (hθ 1) (hu.trans hs)⟩
    · exact ⟨hη₂, h6 (hθ 2) (by rw [solidTorus_turnedTube]; exact hu.trans hs')⟩
  · refine hΘη (hψ k) (fun y hy => ?_) fun a => ?_
    · fin_cases k
      · exact congrArg η (h₀ y hy)
      · exact (congrArg η₁ (h₁ y hy)).trans (h1 y ((hcore y).1 hy))
      · exact (congrArg η₂ (h₂ y hy)).trans (h4 y ((hcore y).1 hy))
    · fin_cases k
      · have h7 : τ' 0 (a, 0) ∉ hτ.exterior := fun hy => htarget 0 a _ hy (h₀ _ hy)
        obtain ⟨b, hb⟩ := not_not.1 h7
        show η (τ' 0 (a, 0)) = 1
        rw [← hb]
        exact hη1 (Complex.arg b, disc 0) (by simp [disc_apply])
      · refine h2 _ fun ⟨y, hy, e⟩ => ?_
        exact htarget 1 a y ((hcore y).2 hy) ((h₁ y ((hcore y).2 hy)).trans e)
      · refine h5 _ fun ⟨y, hy, e⟩ => ?_
        exact htarget 2 a y ((hcore y).2 hy) ((h₂ y ((hcore y).2 hy)).trans e)

end

/-- **The surgery triangle from the maps of three bordisms**, which are parts of the closed
four-manifold. -/
theorem exists_exactTriangle (V : Values) (L : BasicLaws) {N : Fin 3 → FloerSlice}
    {κ : ℝ × ℂ → (N 0).Space} {f : (N 0).Space → (N 1).Space} {ν : ℝ × ℂ → (N 1).Space}
    {f' : (N 0).Space → (N 2).Space} {ν' : ℝ × ℂ → (N 2).Space}
    (h : (N 0).marked.IsSurgery (N 1).marked κ f ν)
    (h' : (N 0).marked.IsSurgery (N 2).marked (turnedTube κ 1) f' ν') (hτ : IsTube (unroll κ))
    {ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) (N 0).Space (N k).Space ∞}
    {τ' : ∀ k, Circle × ℂ → (N k).Space}
    (hψ : ∀ k : Fin 3, IsFilling k (unroll κ) (ψ k) (τ' k)) (h₀ : ∀ y ∈ hτ.exterior, ψ 0 y = y)
    (h₁ : ∀ y ∈ hτ.exterior, ψ 1 y = f y) (h₂ : ∀ y ∈ hτ.exterior, ψ 2 y = f' y)
    {W : ∀ i, Bordism (fun _ : Unit => N i) fun _ : Unit => N (i + 1)}
    (hW : ∀ i, PreconnectedSpace (W i).Space) {j : ∀ i, (W i).Space → Circuit hτ}
    (hj : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (j i))
    (hin : ∀ i p, p.1 < -1 →
      (Circuit.levelMap hτ (ψ i) (τ' i) i (j i ((W i).incoming () p))).2 = p.2)
    (hout : ∀ i p, 1 < p.1 → (Circuit.levelMap hτ (ψ (i + 1)) (τ' (i + 1)) (i + 1)
      (j i ((W i).outgoing () p))).2 = p.2)
    {F : ∀ i, (N i).homology →ₗ[ℂ] (N (i + 1)).homology}
    (hF : ∀ i, ∃ c : ℂ, c ≠ 0 ∧ ∀ x ξ, V.value (W i) x ξ = c * ξ () (F i (x ())))
    (hexact : ∀ i, LinearMap.range (F i) = LinearMap.ker (F (i + 1))) {degree : Fin 3 → ZMod 2}
    (hdegree : ∀ i {ε ε'}, GaugeAnalysis.IsCanonicalParity (N i).orientation ε →
      GaugeAnalysis.IsCanonicalParity (N (i + 1)).orientation ε' → ∀ p,
        ∀ x ∈ (N i).orientation.degreePart ε p,
          F i x ∈ (N (i + 1)).orientation.degreePart ε' (p + degree i))
    (hb : (N 0).marked.betti = (N 1).marked.betti + 1 → degree = ![0, 0, 1])
    (hb' : (N 1).marked.betti = (N 0).marked.betti + 1 → degree = ![1, 0, 0])
    (hb'' : (N 2).marked.betti = (N 0).marked.betti + 1 → degree = ![0, 1, 0]) :
    Nonempty (ExactTriangle κ f f' (N 0).orientation (N 1).orientation (N 2).orientation) := by
  choose c hc hF using hF
  have hpt (i) (x : (N i).homology) :
      F i ((N i).orientation.muPoint x) = (N (i + 1)).orientation.muPoint (F i x) := by
    have := hW i
    exact V.map_muPoint (hc i) (hF i) x
  refine ⟨{
    fst := F 0
    snd := F 1
    thd := F 2
    range_fst := hexact 0
    range_snd := hexact 1
    range_thd := hexact 2
    fst_muPoint := hpt 0
    snd_muPoint := hpt 1
    thd_muPoint := hpt 2
    mu := fun {θ θ' θ''} hθ hθ' hθ'' hs hs' => ?_
    degree := degree
    mem_parityPart := fun hε hε' hε'' p => ⟨hdegree 0 hε hε' p, hdegree 1 hε' hε'' p,
      hdegree 2 hε'' hε p⟩
    degree_of_betti_fst := hb
    degree_of_betti_snd := hb'
    degree_of_betti_thd := hb'' }⟩
  let θ₀ : ∀ k, (N k).Space → ℂ := fun k => match k with | 0 => θ | 1 => θ' | 2 => θ''
  have hθ₀ (k) : IsCircleMap (θ₀ k) := by
    fin_cases k
    exacts [hθ, hθ', hθ'']
  obtain ⟨η, Θ, hη, hΘ, hΘ1, hΘη⟩ := exists_circuitFunction (P := fun k => (N k).marked) h h' hτ hψ
    h₀ h₁ h₂ hθ₀ hs hs'
  have key (i) (x : (N i).homology) :
      F i ((N i).orientation.muOfMap (θ₀ i) x) =
          (N (i + 1)).orientation.muOfMap (θ₀ (i + 1)) (F i x) := by
    have h3 (k) : (N k).orientation.muOfMap (θ₀ k) = (N k).orientation.muOfMap (η k) :=
      ((L.isAdditive_mu (N k).orientation).eq_of_sameClassOn (hθ₀ k) (hη k).1 (hη k).2).symm
    rw [h3, h3]
    refine V.map_mu (hc i) (hF i) (θ := Θ ∘ j i) ⟨hΘ.comp (hj i), fun x => hΘ1 _, fun _ p hp => ?_,
      fun _ p hp => ?_⟩ x
    · exact (hΘη i _).trans (congrArg (η i) (hin i p hp))
    · exact (hΘη (i + 1) _).trans (congrArg (η (i + 1)) (hout i p hp))
  exact ⟨key 0, key 1, key 2⟩

end FurtherProofs.InstantonKnot
