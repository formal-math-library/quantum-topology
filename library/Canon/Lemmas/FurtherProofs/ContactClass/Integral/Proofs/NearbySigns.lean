/-
The signed counts of index one persist at nearby paths.
-/
import Canon.Lemmas.FloerApplications.Signs.Transport.Proofs.LocalSigns
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.FixedSurface
import Canon.Lemmas.FloerTheory.HFInvariance.PointedMatching

/-!
# The signed counts in index one are locally constant

Near a path whose discs of index at most one are regular, tamed paths have as many unparametrised
discs in every class of index one.  They have the same signed counts too, for all systems of
orientations and all classes at once.

## Main results

* `FurtherProofs.ContactClass.eventually_finsum_diskSign_eq`: the signed counts.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.Degeneration
  FurtherTheory.FloerNaturality
open FloerAnalysis.Orientation (IsTamedPath)

noncomputable section

namespace FurtherProofs.ContactClass

variable {D : PointedDiagram} {A : AnalyticData D} {S : Set D.Generator}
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
  {l : Filter ι} [l.IsCountablyGenerated]

/-- **The signed counts persist in all classes.**  Nearby tamed paths eventually have the signed
counts of the limit path in every class of index one between generators of `S`, where finite, for
every system of orientations. -/
theorem eventually_finsum_diskSign_eq (H : IsNearbyPaths A Φ τ J a₀ J₀ l)
    (hF : IsTrivialisedFamily h Φ A.metric g' U a₀ W) (hWV : W ⊆ A.nearDiagonal)
    (hJ₀ : A.IsPath J₀) (hk : D.k = 1)
    (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S)
    [Fact ((1 : ℝ≥0∞) ≤ 4)] (hreg : IsLowRegular 4 S J₀) (hord : HasDomainOrder D S)
    (htame : ∀ᶠ i in l, IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (J i)) :
    ∀ᶠ i in l, ∀ x ∈ S, ∀ y ∈ S, ∀ φ : Cls D.lower D.upper x y,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      (Orbits D.lower D.upper (J i) φ).Finite → ∀ õ : TamedOrientations D,
        ∑ᶠ O ∈ Orbits D.lower D.upper (J i) φ, õ.diskSign (x := x) (y := y) (J i) φ O =
          ∑ᶠ O ∈ Orbits D.lower D.upper J₀ φ, õ.diskSign (x := x) (y := y) J₀ φ O := by
  have := D.finite_generator
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  suffices h : ∀ x : ↥S, ∀ y : D.Generator, ∀ᶠ i in l, ∀ φ : Cls D.lower D.upper x.1 y,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      (Orbits D.lower D.upper (J i) φ).Finite → ∀ õ : TamedOrientations D,
        ∑ᶠ O ∈ Orbits D.lower D.upper (J i) φ, õ.diskSign (x := x.1) (y := y) (J i) φ O =
          ∑ᶠ O ∈ Orbits D.lower D.upper J₀ φ, õ.diskSign (x := x.1) (y := y) J₀ φ O from
    (eventually_all.2 fun x => eventually_all.2 (h x)).mono fun i hi x hx y _ => hi ⟨x, hx⟩ y
  rintro ⟨x, hx⟩ y
  have hnc : ∀ {φ : Cls D.lower D.upper x y}
      {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ, ∃ z z', u z ≠ u z' := fun hμ u hu => CPT.not_forall_eq_of_isMaslovIndex_one
      (fun ν hν => (TR.existsUnique_isMaslovIndex _).unique hν hμ) hu.2.choose hu.2.choose_spec.1
  have hfin := fun {φ : Cls D.lower D.upper x y}
      (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1) =>
    finite_orbits_of_isLowRegular hJ₀ hk hp hp' hS hreg hord hx hμ
  have hone : ∀ φ : Cls D.lower D.upper x y,
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 → ∀ᶠ i in l,
      (Orbits D.lower D.upper (J i) φ).Finite → ∀ õ : TamedOrientations D,
        ∑ᶠ O ∈ Orbits D.lower D.upper (J i) φ, õ.diskSign (x := x) (y := y) (J i) φ O =
          ∑ᶠ O ∈ Orbits D.lower D.upper J₀ φ, õ.diskSign (x := x) (y := y) J₀ φ O := fun φ hμ =>
    FarFloer.Signs.eventually_forall_finsum_diskSign_eq_of_isPath A hJ₀ hμ htame H.tendsto_path
      (H.isSmooth.mono fun i hi => hi x y φ)
      (fun u hu => hreg x hx y (hS x hx y ⟨φ⟩) φ 1 hμ le_rfl u hu (hnc hμ u hu)) (hfin hμ)
      ((H.eventually_ncard_eq_of_class hF hWV hJ₀ hk hp hp' hS hreg hord hx hμ).mono
        fun i hi => hi.2)
  by_contra hnot
  obtain ⟨i, hi, hbad⟩ := exists_seq_forall_of_frequently ((not_eventually.1 hnot).and_eventually
    (H.eventually_ncard_eq hF hWV hJ₀ hk hp hp' hS hreg hord))
  have hbad' := fun n => (hbad n).1
  push Not at hbad'
  choose φ hμ hφ õ hne using hbad'
  have hnon : ∀ n, (Orbits D.lower D.upper (J (i n)) (φ n)).Nonempty := fun n => by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    have h0 := (hbad n).2 x hx y (hS x hx y ⟨φ n⟩) (φ n) (hμ n)
    rw [hn, ncard_empty, eq_comm, ncard_eq_zero (hfin (hμ n))] at h0
    exact hne n (by rw [hn, h0, finsum_mem_empty, finsum_mem_empty])
  choose O u hu _ using hnon
  obtain ⟨σ, ψ, -, -, hσ, hψ, -⟩ := H.exists_tendsto_translate hF hWV hJ₀ hk hp hp' hS hreg hord hx
    hi hμ (fun _ => le_rfl) hu fun n => hnc (hμ n) _ (hu n)
  obtain ⟨n, hn⟩ := ((hi.comp hσ.tendsto_atTop).eventually (hone ψ (hψ 0 ▸ hμ (σ 0)))).exists
  obtain rfl := hψ n
  exact hne (σ n) (hn (hφ (σ n)) (õ (σ n)))

end FurtherProofs.ContactClass

end
