/-
The counts of index one persist at nearby paths.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.ClassCount
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.Compactness

/-!
# The counts in index one are locally constant

On a diagram with one basepoint let a set of generators be closed under classes of discs and let the
index be monotone in the domain on it, as on a strongly admissible diagram for the generators of a
`Spin^c` structure.  Let the non-constant discs of index at most one of a path of the data between
these generators be regular.  Then eventually nearby paths have as many unparametrised discs as it
in every class of index one between these generators, all classes at once.

## Main results

* `FurtherTheory.FloerNaturality.IsNearbyPaths.eventually_ncard_eq_of_class`: one class.
* `FurtherTheory.FloerNaturality.IsNearbyPaths.eventually_ncard_eq`: all classes.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Function Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace FurtherTheory.FloerNaturality.IsNearbyPaths

variable {D : PointedDiagram} {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : Set D.Generator}
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : E → Type*}
  [∀ a, TopologicalSpace (R a)] [∀ a, ChartedSpace ℂ (R a)] [∀ a, RiemannSurface (R a)]
  [∀ a, Nonempty (R a)] {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ),
    𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace (R a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : R a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {W : Set (SymmetricProductSpace D.Surface D.d)} {ι : Type*} {τ : ι → E}
  {J : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {a₀ : E}
  {l : Filter ι} [l.IsCountablyGenerated] (H : IsNearbyPaths A Φ τ J a₀ J₀ l)
  (hF : IsTrivialisedFamily h Φ A.metric g' U a₀ W) (hWV : W ⊆ A.nearDiagonal)
  (hJ₀ : A.IsPath J₀) (hk : D.k = 1) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S)
  (hreg : IsLowRegular p S J₀)

include H hF hWV hJ₀ hk hp hp' hS hreg

/-- **The count of one class persists.**  A class of index one from a generator of `S` has finitely
many unparametrised discs for the limit path, and eventually nearby paths have as many. -/
theorem eventually_ncard_eq_of_class (hord : HasDomainOrder D S) {x y : D.Generator} (hx : x ∈ S)
    {φ : Cls D.lower D.upper x y}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1) :
    ∀ᶠ i in l, (Orbits D.lower D.upper J₀ φ).Finite ∧
      (Orbits D.lower D.upper (J i) φ).ncard = (Orbits D.lower D.upper J₀ φ).ncard := by
  have hnc : ∀ {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ, ∃ z z', u z ≠ u z' := fun u hu =>
    CPT.not_forall_eq_of_isMaslovIndex_one
      (fun ν hν => (TR.existsUnique_isMaslovIndex φ).unique hν hμ) hu.2.choose hu.2.choose_spec.1
  refine (H.eventually_ncard_eq_of_compact hJ₀ hp hp' hμ (fun u hu => hreg x hx y (hS x hx y ⟨φ⟩) φ
    1 hμ le_rfl u hu (hnc u hu)) fun i hi u hu => ?_).mono fun i hi => ⟨hi.1, hi.2.2⟩
  obtain ⟨σ, ψ, v, v₀, hσ, hψ, hv₀, -, hv, hlim⟩ := H.exists_tendsto_translate hF hWV hJ₀ hk hp hp'
    hS hreg hord hx hi (φ := fun _ => φ) (μ := fun _ => 1) (fun _ => hμ) (fun _ => le_rfl) hu
    fun n => hnc _ (hu n)
  obtain rfl := hψ 0
  exact ⟨σ, v, v₀, hσ, hv₀, hv, hlim⟩

/-- **The counts persist in all classes.**  For nearby paths all classes of index one between
generators of `S` eventually have as many unparametrised discs as for the limit path. -/
theorem eventually_ncard_eq (hord : HasDomainOrder D S) :
    ∀ᶠ i in l, ∀ x ∈ S, ∀ y ∈ S, ∀ φ : Cls D.lower D.upper x y,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      (Orbits D.lower D.upper (J i) φ).ncard = (Orbits D.lower D.upper J₀ φ).ncard := by
  have := D.finite_generator
  suffices h : ∀ x : ↥S, ∀ y : D.Generator, ∀ᶠ i in l, ∀ φ : Cls D.lower D.upper x.1 y,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      (Orbits D.lower D.upper (J i) φ).ncard = (Orbits D.lower D.upper J₀ φ).ncard from
    (eventually_all.2 fun x => eventually_all.2 (h x)).mono fun i hi x hx y _ => hi ⟨x, hx⟩ y
  rintro ⟨x, hx⟩ y
  have hone := fun {ψ : Cls D.lower D.upper x y}
      (hψ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1) =>
    H.eventually_ncard_eq_of_class hF hWV hJ₀ hk hp hp' hS hreg hord hx hψ
  by_contra hnot
  obtain ⟨i, hi, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hnot)
  push Not at hbad
  choose φ hμ hne using hbad
  have hl : l.NeBot := hi.neBot
  -- every one of these classes has a disc for some nearby path
  obtain ⟨b, hb⟩ := l.exists_antitone_basis
  have hnon : ∀ n, ∃ j, (j ∈ b n ∨ j = i n) ∧ (Orbits D.lower D.upper (J j) (φ n)).Nonempty := by
    intro n
    by_cases hn : (Orbits D.lower D.upper (J (i n)) (φ n)).Nonempty
    · exact ⟨i n, Or.inr rfl, hn⟩
    have h₀ : (Orbits D.lower D.upper J₀ (φ n)).Nonempty := by
      by_contra h₀
      exact hne n (by rw [not_nonempty_iff_eq_empty.1 hn, not_nonempty_iff_eq_empty.1 h₀])
    obtain ⟨j, ⟨hfin, hj⟩, hjb⟩ := ((hone (hμ n)).and (hb.mem n)).exists
    exact ⟨j, Or.inl hjb, nonempty_of_ncard_ne_zero (hj ▸ (ncard_pos hfin).2 h₀ |>.ne')⟩
  choose j hj hjne using hnon
  have hjl : Tendsto j atTop l := hb.toHasBasis.tendsto_right_iff.2 fun m _ => by
    filter_upwards [hi.eventually (hb.mem m), eventually_ge_atTop m] with n hn hmn
    rcases hj n with h | h
    exacts [hb.antitone hmn h, h ▸ hn]
  choose O u hu _ using hjne
  obtain ⟨σ, ψ, -, -, hσ, hψ, -⟩ := H.exists_tendsto_translate hF hWV hJ₀ hk hp hp' hS hreg hord hx
    hjl hμ (fun _ => le_rfl) hu fun n => CPT.not_forall_eq_of_isMaslovIndex_one
      (fun ν hν => (TR.existsUnique_isMaslovIndex (φ n)).unique hν (hμ n)) (hu n).2.choose
      (hu n).2.choose_spec.1
  obtain ⟨n, -, hn⟩ := ((hi.comp hσ.tendsto_atTop).eventually (hone (hψ 0 ▸ hμ (σ 0)))).exists
  exact hne (σ n) (hψ n ▸ hn)

end FurtherTheory.FloerNaturality.IsNearbyPaths
