/-
The signed counts of the hat complex persist at nearby paths.
-/
import Canon.Lemmas.FloerApplications.Signs.Transport.Proofs.LocalSigns
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.FixedSurface
import Canon.Lemmas.FurtherProofs.ContactClass.HatPerturbations.Proofs.HatLimits
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.AgreeingSystems

/-!
# The signed counts of the hat complex are locally constant

On a weakly admissible diagram let the discs into which a disc of the hat complex can break be
regular for a path.  Then nearby tamed paths have the signed counts of that path in all classes of
index one that miss the basepoint, for every system of orientations.

## Main results

* `FurtherProofs.ContactClass.eventually_signedCount_eq`: the signed counts.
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

/-- A class that the hat complex counts has index one. -/
theorem IsHatClass.isMaslovIndex {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Set S} {z : S}
    {x y : ↥(torus a ∩ torus b)}
    {φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y}
    (h : IsHatClass a b z x y φ) : IsMaslovIndex a b φ 1 :=
  (h.1 1).2 rfl

/-- A class that the hat complex counts is a hat piece. -/
theorem IsHatClass.isHatPiece {m : Fin D.k} {x y : D.Generator} (hx : x ∈ S) (hy : y ∈ S)
    {φ : Cls D.lower D.upper x y}
    (h : IsHatClass (range ∘ D.lower) (range ∘ D.upper) (D.w m) x y φ) :
    IsHatPiece (range ∘ D.lower) (range ∘ D.upper) (D.w m) (Subtype.val '' S) φ :=
  ⟨x.1, mem_image_of_mem _ hx, y.1, mem_image_of_mem _ hy, φ, Or.inr h.isMaslovIndex, (h.2 0).2 rfl,
    fun p hp n n' hn hn' => ((existsUnique_mult φ (by
      rwa [iUnion_union_distrib] at hp)).unique hn hn').le⟩

/-- **The signed counts persist** in all classes of the hat complex, for tamed paths near one at
which the discs of hat pieces are regular. -/
theorem eventually_signedCount_eq (H : IsNearbyPaths A Φ τ J a₀ J₀ l)
    (hF : IsTrivialisedFamily h Φ A.metric g' U a₀ W) (hWV : W ⊆ A.nearDiagonal)
    (hJ₀ : A.IsPath J₀) (hk : D.k = 1) (m : Fin D.k)
    (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S)
    [Fact ((1 : ℝ≥0∞) ≤ 4)] (hreg : HasRegularHatSolutions (range ∘ D.lower) (range ∘ D.upper)
      (D.w m) (Subtype.val '' S) 4 J₀) (hanti : FlavourLevels.HasDomainAntichain D S)
    (htame : ∀ᶠ i in l, IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (J i)) :
    ∀ᶠ i in l, ∀ x ∈ S, ∀ y ∈ S, ∀ o : TamedOrientations D,
      o.signedCount (J i) x y (IsHatClass (range ∘ D.lower) (range ∘ D.upper) (D.w m) x y) =
        o.signedCount J₀ x y (IsHatClass (range ∘ D.lower) (range ∘ D.upper) (D.w m) x y) := by
  have := D.finite_generator
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  suffices h : ∀ x : ↥S, ∀ y : ↥S, ∀ᶠ i in l, ∀ φ : Cls D.lower D.upper x.1 y.1,
      IsHatClass (range ∘ D.lower) (range ∘ D.upper) (D.w m) x.1 y.1 φ →
      ∀ o : TamedOrientations D,
        ∑ᶠ O ∈ Orbits D.lower D.upper (J i) φ, o.diskSign (x := x.1) (y := y.1) (J i) φ O =
          ∑ᶠ O ∈ Orbits D.lower D.upper J₀ φ, o.diskSign (x := x.1) (y := y.1) J₀ φ O by
    filter_upwards [eventually_all.2 fun x => eventually_all.2 (h x)] with i hi x hx y hy o
    classical
    exact finsum_congr fun φ => by
      split_ifs with hφ
      exacts [hi ⟨x, hx⟩ ⟨y, hy⟩ φ hφ o, rfl]
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  have hnc : ∀ {φ : Cls D.lower D.upper x y}
      {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      IsHatClass (range ∘ D.lower) (range ∘ D.upper) (D.w m) x y φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ, ∃ z z', u z ≠ u z' := fun hφ u hu => CPT.not_forall_eq_of_isMaslovIndex_one
      (fun ν hν => (hφ.1 ν).1 hν) hu.2.choose hu.2.choose_spec.1
  have hempty : ∀ {φ : Cls D.lower D.upper x y}
      {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      ¬ (moduliSpace 𝓘(ℝ, Fin D.d → ℂ) K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ).Nonempty → Orbits D.lower D.upper K φ = ∅ := fun h =>
    eq_empty_of_forall_notMem fun O ⟨u, hu, _⟩ => h ⟨u, hu⟩
  -- finitely many of these classes have discs for the limit path
  set 𝒞 : Set (Cls D.lower D.upper x y) :=
    {φ | IsHatClass (range ∘ D.lower) (range ∘ D.upper) (D.w m) x y φ ∧
      (moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ).Nonempty}
  have hfin : 𝒞.Finite := by
    by_contra hinf
    have := (Set.not_finite.1 hinf).to_subtype
    let f := Infinite.natEmbedding 𝒞
    choose u hu using fun n => (f n).2.2
    obtain ⟨σ, ψ, -, -, hσ, hψ, -⟩ := exists_tendsto_translate_hat (i := fun _ => ())
      (isNearbyPaths_of_isPath (l := (pure () : Filter Unit)) (F := fun _ => J₀) hJ₀
        tendsto_const_nhds (Eventually.of_forall fun _ => hJ₀)) A.isTrivialisedFamily_refl
      (empty_subset _) hJ₀ hk m hp hp' hS hreg hanti hx (tendsto_pure.2 (.of_forall fun _ => rfl))
      (φ := fun n => (f n).1) (μ := fun _ => 1) (fun n => (f n).2.1.isMaslovIndex)
      (fun _ => le_rfl) (fun n => (f n).2.1.isHatPiece hx hy) hu fun n => hnc (f n).2.1 _ (hu n)
    exact (hσ zero_lt_one).ne (f.injective (Subtype.ext ((hψ 0).trans (hψ 1).symm)))
  -- and no others have discs for nearby paths
  have hin : ∀ᶠ i in l, ∀ φ : Cls D.lower D.upper x y,
      IsHatClass (range ∘ D.lower) (range ∘ D.upper) (D.w m) x y φ →
      (moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i) (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ).Nonempty → φ ∈ 𝒞 := by
    by_contra hnot
    obtain ⟨i, hi, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hnot)
    push Not at hbad
    choose φ hφ hne hC using hbad
    choose u hu using hne
    obtain ⟨σ, ψ, -, v₀, hσ, hψ, hv₀, -⟩ := exists_tendsto_translate_hat H hF hWV hJ₀ hk m hp hp' hS
      hreg hanti hx hi (μ := fun _ => 1) (fun n => (hφ n).isMaslovIndex) (fun _ => le_rfl)
      (fun n => (hφ n).isHatPiece hx hy) hu fun n => hnc (hφ n) _ (hu n)
    exact hC (σ 0) ⟨hφ _, v₀, (hψ 0).symm ▸ hv₀⟩
  have hone : ∀ φ ∈ 𝒞, ∀ᶠ i in l, ∀ o : TamedOrientations D,
      ∑ᶠ O ∈ Orbits D.lower D.upper (J i) φ, o.diskSign (x := x) (y := y) (J i) φ O =
        ∑ᶠ O ∈ Orbits D.lower D.upper J₀ φ, o.diskSign (x := x) (y := y) J₀ φ O := by
    rintro φ ⟨hφ, -⟩
    have hr := fun u hu => hreg x.1 (mem_image_of_mem _ hx) y.1 (mem_image_of_mem _ hy) φ 1 le_rfl
      hφ.isMaslovIndex (hφ.isHatPiece hx hy) u hu (hnc hφ u hu)
    have hcount := H.eventually_ncard_eq_of_compact hJ₀ hp hp' hφ.isMaslovIndex hr
      fun i hi u hu => by
        obtain ⟨σ, ψ, v, v₀, hσ, hψ, hv₀, -, hv, hlim⟩ := exists_tendsto_translate_hat H hF hWV hJ₀
          hk m hp hp' hS hreg hanti hx hi (φ := fun _ => φ) (μ := fun _ => 1)
          (fun _ => hφ.isMaslovIndex) (fun _ => le_rfl) (fun _ => hφ.isHatPiece hx hy) hu
          fun n => hnc hφ _ (hu n)
        obtain rfl := hψ 0
        exact ⟨σ, v, v₀, hσ, hv₀, hv, hlim⟩
    rcases l.eq_or_neBot with hl | hl
    · simp [hl]
    filter_upwards [hcount, FarFloer.Signs.eventually_forall_finsum_diskSign_eq_of_isPath A hJ₀
      hφ.isMaslovIndex htame H.tendsto_path (H.isSmooth.mono fun i hi => hi x y φ) hr
      hcount.exists.choose_spec.1 (hcount.mono fun i hi => hi.2.2)] with i hi hsum
    exact hsum hi.2.1
  filter_upwards [hin, hfin.eventually_all.2 hone] with i hi hsum φ hφ o
  by_cases hC : φ ∈ 𝒞
  · exact hsum φ hC o
  · rw [hempty fun h => hC (hi φ hφ h), hempty fun h => hC ⟨hφ, h⟩, finsum_mem_empty,
      finsum_mem_empty]

end FurtherProofs.ContactClass

end
