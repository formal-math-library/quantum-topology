/-
The small triangles at the first corners of the twisted surgery triangle.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.TriangleReference
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedSmallEscape
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedSmallTunnel

/-!
# The small triangles at the first corners

The first corner of a strand has the crossing of the two curves just left of the height `1 / 2`
on the meridian and the corners of the waves in the tunnels.  For a small translation every
generator of the lower circles with the first family spans with the corner of the residue of its
strand and the matched generator a small triangle: one region in the strips and one in the middle
half of each tunnel.

## Main definitions

* `KnotFloer.SurgeryFormula.IsSmallSupport`: the places of the regions.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.firstCorner`: the first corners.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.smallIndex`: the residue of a generator.

## Main results

* `KnotFloer.SurgeryFormula.exists_isSmallTriangle_first`: the small triangles.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.exists_isCurveBand`: the band it takes exists.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (IsBand)
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ ρ : ℝ} {γ δ : Circle → S}
  {G : ℝ × ℝ → S}

/-- *A small support*: a closed set off `Z` that leaves free the band of the meridian between the
heights `-5 / 8` and `1 / 4` and two opposite fibres in the middle half of every tunnel. -/
structure IsSmallSupport (F : WindingFrame S (t + 1)) (Z U : Set S) : Prop where
  isClosed : IsClosed U
  disjoint : Disjoint U Z
  meridian : ∀ (s : ℝ), ∀ θ ∈ Ioc (-(5 / 8) : ℝ) (1 / 4), F.band F.μ (s, θ) ∉ U
  tunnel : ∀ j, j ≠ F.μ → ∃ s, ∀ u : ℝ, |u| ≤ 1 / 2 →
    F.band j (s, u) ∉ U ∧ F.band j (s + π, u) ∉ U

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

omit [RiemannSurface S] in
/-- The corner on a strand of the first curve is on the second one. -/
theorem cornerParam_mem (j : ℤ) : γ (cornerParam a₀ δ₀ q n m a c j) ∈ range δ := by
  have hθ : cornerHeight m a c ∈ Ioo (1 / 4 : ℝ) (1 / 2) ∧
      twistDescent m a (cornerHeight m a c) = m * (2 * π) + c := D.cornerHeight_spec
  obtain ⟨hθ, hW⟩ := hθ
  have habs : |cornerHeight m a c| ≤ 3 / 4 :=
    abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  refine ⟨strandParam a₀ δ₀ q (n + q * m) (j + m * q) (cornerHeight m a c), ?_⟩
  rw [cornerParam, D.second.apply_strandParam _ habs, D.first.apply_strandParam _ habs, twistLevel,
    hW, turnLevel_add_mul D.first.strands.pos]
  push_cast
  ring_nf

/-- The parameters of the first corner on the strand `j`. -/
def cornerTuple (_D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ) (j : ℤ) :
    Fin (t + 1) → Circle :=
  update (fun _ => Circle.exp (cornerAngle φ)) F.μ (cornerParam a₀ δ₀ q n m a c j)

omit [RiemannSurface S] in
/-- The corners are common points of the two families. -/
theorem cornerTuple_mem (j : ℤ) (k : Fin (t + 1)) :
    shiftedFamily F φ γ k (D.cornerTuple j k) ∈ range (fractionalFamily F δ k) := by
  rcases eq_or_ne k F.μ with rfl | hk
  · rw [cornerTuple, update_self, shiftedFamily_self, fractionalFamily_self]
    exact D.cornerParam_mem j
  · refine ⟨Circle.exp (cornerAngle φ), ?_⟩
    rw [cornerTuple, update_of_ne hk, shiftedFamily_exp φ γ hk, fractionalFamily_exp δ hk]
    obtain ⟨A, -, hA⟩ := exists_translateHeight_sub_shiftHeight φ
    have h := hA (cornerAngle φ)
    rw [sub_self, Real.sin_zero, mul_zero, sub_eq_zero] at h
    rw [h]

/-- **The first corner** on the strand `j`. -/
def firstCorner (j : ℤ) : Gen (shiftedFamily F φ γ) (fractionalFamily F δ) :=
  ⟨SymmetricProductSpace.mk fun k => shiftedFamily F φ γ k (D.cornerTuple j k),
    mk_mem_torus _ _, _, fun k => D.cornerTuple_mem j k, rfl⟩

omit [RiemannSurface S] in
/-- The corners of strands with one residue are equal. -/
theorem firstCorner_add_mul (j k : ℤ) : D.firstCorner (j + k * q) = D.firstCorner j := by
  refine Subtype.ext (congrArg SymmetricProductSpace.mk (funext fun l => ?_))
  rw [cornerTuple, cornerTuple, cornerParam, cornerParam, D.first.strandParam_add_mul]

variable {P : Type*} {cP : P → Fin (t + 1)} {X : P → ℝ → ℝ}
  (hX : IsGapPlaces T ι F a₀ δ₀ σ η cP X) (hη : b + ε * q ≤ F.s₀ + η / 2)

include hX hη

/-- The crossing of the first curve of a generator. -/
def meridianCrossing (x : Gen F.lower (shiftedFamily F φ γ)) :
    Crossing F (fun j θ => b + turnLevel q n ε j θ) q P :=
  (D.firstCrossings hX hη).symm
    ⟨torusParam (shiftedFamily F φ γ) x.1 F.μ, by
      obtain ⟨p, hp⟩ := (generatorEquiv D.isCurveFamily_first (range ∘ F.lower) x).2
      exact mem_iUnion.2 ⟨p F.μ, by simpa [shiftedFamily_self, generatorEquiv] using hp F.μ⟩⟩

/-- **The residue of the corner of a generator**: that of the strand of its crossing. -/
def smallIndex (x : Gen F.lower (shiftedFamily F φ γ)) : Fin q :=
  ⟨(smallStrand n (D.meridianCrossing hX hη x) % q).toNat, by
    have hq : (0 : ℤ) < q := by exact_mod_cast D.first.strands.pos
    have := Int.emod_lt_of_pos (smallStrand n (D.meridianCrossing hX hη x)) hq
    have := Int.emod_nonneg (smallStrand n (D.meridianCrossing hX hη x)) hq.ne'
    omega⟩

/-- The corner of a generator is that on the strand of its crossing. -/
theorem firstCorner_smallIndex (x : Gen F.lower (shiftedFamily F φ γ)) :
    D.firstCorner ((D.smallIndex hX hη x : ℕ) : ℤ) =
      D.firstCorner (smallStrand n (D.meridianCrossing hX hη x)) := by
  set j := smallStrand n (D.meridianCrossing hX hη x)
  have hq : (0 : ℤ) < q := by exact_mod_cast D.first.strands.pos
  conv_rhs => rw [← Int.emod_add_mul_ediv j q, mul_comm (q : ℤ) (j / q), D.firstCorner_add_mul]
  congr 1
  simp only [smallIndex]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne')

end IsTwistedSystem

/-- A tuple does not depend on the order of its points. -/
theorem mk_comp_perm {S : Type*} [TopologicalSpace S] {d : ℕ} (p : Equiv.Perm (Fin d))
    (f : Fin d → S) : SymmetricProductSpace.mk (fun k => f (p.symm k)) =
      SymmetricProductSpace.mk f :=
  ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨p.symm, funext fun k => by simp⟩).symm

variable [PreconnectedSpace S] {P : Type*} [Finite P] {cP : P → Fin (t + 1)} {X : P → ℝ → ℝ}

/-- **Translations small for all crossings** of the first curve with the lower circles: each
bounds a triangle in the strips. -/
theorem exists_meridian_regions (hγ : IsFractionalSystem T φT ι F a₀ δ₀ σ q n ε b η
      (fun j θ => b + turnLevel q n ε j θ) γ)
    (hG : IsCurveBand T ι q (turnLoop a₀ δ₀ σ q n ε b) ρ G)
    (hX : IsGapPlaces T ι F a₀ δ₀ σ η cP X) (hη : b + ε * q ≤ F.s₀ + η / 2) {r₀ : ℝ}
    (hr₀ : 0 < r₀) :
    ∃ c₁ > 0, ∀ (m a : ℕ) [NeZero m] (c φ : ℝ) (δ : Circle → S)
      (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ), -c < c₁ →
      ∀ (z : Crossing F (fun j θ => b + turnLevel q n ε j θ) q P) (i : Fin (t + 1)),
        γ (crossingParam F a₀ δ₀ q n ε b (fun j θ => b + turnLevel q n ε j θ) X z) ∈
          range (F.lower i) →
        ∃ (K E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (φc : OpenPartialHomeomorph S ℂ),
          HS.IsTranslateRegion (circleSet F.lower) (F.lower i) γ δ K E Φ Ψ φc ∧
          K ⊆ stripRegion G a₀ δ₀ σ q n m a ε b c ρ r₀ ∧
          Ψ (-Complex.I) =
            γ (crossingParam F a₀ δ₀ q n ε b (fun j θ => b + turnLevel q n ε j θ) X z) ∧
          Ψ (-1) = γ (cornerParam a₀ δ₀ q n m a c (smallStrand n z)) ∧
          Ψ Complex.I = δ (crossingParam F a₀ δ₀ q (n + q * m) ε (b + c)
            (twistLevel q n m a ε (b + c)) X (D.twistCrossing (.inl z))) := by
  by_cases hex : ∃ (m a : ℕ) (c φ : ℝ) (δ : Circle → S),
      IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ
  swap
  · exact ⟨1, one_pos, fun m a _ c φ δ D _ => absurd ⟨m, a, c, φ, δ, D⟩ hex⟩
  obtain ⟨m₀, a', c', φ', δ', D₀⟩ := hex
  have hfin : {z : Crossing F (fun j θ => b + turnLevel q n ε j θ) q P × Fin (t + 1) |
      γ (crossingParam F a₀ δ₀ q n ε b (fun j θ => b + turnLevel q n ε j θ) X z.1) ∈
        range (F.lower z.2)}.Finite := by
    have hpair : ∀ i, {u : Circle | γ u ∈ range (F.lower i)}.Finite := fun i => by
      refine ((finite_crossings F.isCurveFamily_lower D₀.isCurveFamily_first
        D₀.crosses_lower_first i F.μ).image Prod.snd).subset fun u hu => ?_
      obtain ⟨v, hv⟩ := hu
      exact ⟨(v, u), by rw [mem_ofPred_eq, shiftedFamily_self]; exact hv, rfl⟩
    refine ((finite_iUnion fun i => (hpair i).prod (finite_singleton i)).preimage
      (f := fun z => (crossingParam F a₀ δ₀ q n ε b (fun j θ => b + turnLevel q n ε j θ) X z.1,
        z.2)) fun z _ z' _ e => ?_).subset ?_
    rotate_left
    · intro z hz
      exact mem_iUnion.2 ⟨z.2, hz, rfl⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    refine Prod.ext ((D₀.first.crossingParam_bijective hX
      (fun r => by simpa using D₀.residue_near hη (d := 0) ⟨D₀.neg.le, le_rfl⟩ r)).1 e1) e2
  choose! c₁ hc₁ hreg using fun (z : Crossing F (fun j θ => b + turnLevel q n ε j θ) q P ×
      Fin (t + 1)) (hz : γ (crossingParam F a₀ δ₀ q n ε b (fun j θ => b + turnLevel q n ε j θ)
        X z.1) ∈ range (F.lower z.2)) =>
    exists_crossing_region hγ hG hX hη hr₀ z.1 hz
  obtain ⟨d, hd, hle⟩ : ∃ d > (0 : ℝ), ∀ z ∈ hfin.toFinset, d ≤ c₁ z := by
    have : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ z ∈ hfin.toFinset, d ≤ c₁ z :=
      (Finset.eventually_all _).2 fun z hz => by
        filter_upwards [Ioo_mem_nhdsGT (hc₁ z (hfin.mem_toFinset.1 hz))] with d hd
        exact hd.2.le
    obtain ⟨d, h1, h2⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨d, h2, h1⟩
  exact ⟨d, hd, fun m a _ c φ δ D hc z i hi =>
    hreg (z, i) hi m a c φ δ D (hc.trans_le (hle (z, i) (hfin.mem_toFinset.2 hi)))⟩

/-- **The small triangles at the first corners.**  For a band along the first curve and a closed
set `Z` off this curve and off the middle halves of the tunnels there is a bound on the
translations below which, in the quadruple about a basepoint in `Z`, every generator of the lower
circles with the first family spans with the corner of its residue and the matched generator a
small triangle, if products are counted oddly and a multi-periodic domain without negative values
outside a small support vanishes. -/
theorem exists_isSmallTriangle_first [Nonempty S] (hγ : IsFractionalSystem T φT ι F a₀ δ₀ σ q n ε b
    η
      (fun j θ => b + turnLevel q n ε j θ) γ) (hε : 0 < ε) (hεq : ε * q ≤ 2 * π)
    (hG : IsCurveBand T ι q (turnLoop a₀ δ₀ σ q n ε b) ρ G)
    (hX : IsGapPlaces T ι F a₀ δ₀ σ η cP X) (hη : b + ε * q ≤ F.s₀ + η / 2) {Z : Set S}
    (hZ : IsClosed Z) (hZγ : Disjoint Z (range γ))
    (hZband : ∀ j, j ≠ F.μ → ∀ x : ℝ × ℝ, |x.2| ≤ 1 / 2 → F.band j x ∉ Z) :
    ∃ c₁ > 0, ∀ (m a : ℕ) [NeZero m] (c φ : ℝ) (δ : Circle → S)
      (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ), -c < c₁ →
      ∀ (p : S) (hp : ∀ i, p ∉ circleSet (IsTwistedSystem.families F φ γ δ i)), p ∈ Z →
      ∀ (Δ : MultiAnalyticData (D.quadruple p hp)), (D.quadruple p hp).IsAdmissible →
      HasTranslateCounts (D.quadruple p hp) Δ 0 1 2 →
      (∀ U, IsSmallSupport F Z U → ∀ f, (D.quadruple p hp).IsMultiPeriodicDomain f →
        (∀ u ∉ ⋃ i, ⋃ k, range ((D.quadruple p hp).curve i k), u ∉ U → 0 ≤ f u) →
        ∀ u ∉ ⋃ i, ⋃ k, range ((D.quadruple p hp).curve i k), f u = 0) →
      ∀ z : Finset S, ↑z ⊆ Z →
      (∀ u ∈ z, ∀ i, u ∉ circleSet (IsTwistedSystem.families F φ γ δ i)) →
      ∀ (wt : Gen F.lower F.core × Fin q → ZMod m) (x : Gen F.lower (shiftedFamily F φ γ)),
        IsSmallTriangle (M := D.quadruple p hp) Δ 0 1 2 x.1
          (D.firstCorner ((D.smallIndex hX hη x : ℕ) : ℤ)).1
          (D.generators hX hη wt (.inl x)).1 z := by
  obtain ⟨r₀, hr₀, htube, c₁, hc₁, hesc⟩ := exists_strip_escape hγ hε hεq hG hZ hZγ
  obtain ⟨c₂, hc₂, hregμ⟩ := exists_meridian_regions hγ hG hX hη hr₀.1
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂,
    fun m a _ c φ δ D hc p hp hpZ Δ hadm hcount hzero z hzZ hzoff wt x => ?_⟩
  -- the parameters
  set τ := torusParam (shiftedFamily F φ γ) x.1
  obtain ⟨e, he⟩ : IsCrossingTuple (range ∘ F.lower) (shiftedFamily F φ γ) τ :=
    (generatorEquiv D.isCurveFamily_first (range ∘ F.lower) x).2
  set zμ := D.meridianCrossing hX hη x
  have hzμ : crossingParam F a₀ δ₀ q n ε b (fun j θ => b + turnLevel q n ε j θ) X zμ = τ F.μ :=
    congrArg Subtype.val ((D.firstCrossings hX hη).apply_symm_apply _)
  set τ' := torusParam (fractionalFamily F δ) (D.generators hX hη wt (.inl x)).1
  have hτ' : τ' = update τ F.μ (crossingParam F a₀ δ₀ q (n + q * m) ε (b + c)
      (twistLevel q n m a ε (b + c)) X (D.twistCrossing (.inl zμ))) := by
    simp only [τ', (D.torusParam_generators hX hη wt).1 x, IsTwistedSystem.twistTuple]
    rfl
  -- a region at each index
  have hreg : ∀ j, ∃ (K E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (φc : OpenPartialHomeomorph S ℂ),
      HS.IsTranslateRegion (circleSet F.lower) (F.lower (e j)) (shiftedFamily F φ γ j)
        (fractionalFamily F δ j) K E Φ Ψ φc ∧
      (j = F.μ → K ⊆ stripRegion G a₀ δ₀ σ q n m a ε b c ρ r₀) ∧
      (j ≠ F.μ → ∃ L R : ℝ, R - L < π ∧
        K ⊆ F.band j '' (Icc L R ×ˢ Ioo (-(1 / 2)) (1 / 2))) ∧
      Ψ (-Complex.I) = shiftedFamily F φ γ j (τ j) ∧
      Ψ (-1) = shiftedFamily F φ γ j (D.cornerTuple (smallStrand n zμ) j) ∧
      Ψ Complex.I = fractionalFamily F δ j (τ' j) := by
    intro j
    have hej : shiftedFamily F φ γ j (τ j) ∈ range (F.lower (e j)) := he j
    rcases eq_or_ne j F.μ with rfl | hj
    · obtain ⟨K, E, Φ, Ψ, φc, hR, hK, h0, h1, h2⟩ :=
        hregμ m a c φ δ D (hc.trans_le (min_le_right _ _)) zμ (e F.μ)
          (by rw [hzμ, ← shiftedFamily_self (F := F) φ γ]; exact hej)
      refine ⟨K, E, Φ, Ψ, φc, by rwa [shiftedFamily_self, fractionalFamily_self], fun _ => hK,
        fun h => absurd rfl h, ?_, ?_, ?_⟩
      · rw [h0, hzμ, shiftedFamily_self]
      · rw [h1, IsTwistedSystem.cornerTuple, update_self, shiftedFamily_self]
      · rw [h2, hτ', update_self, fractionalFamily_self]
    · obtain ⟨K, E, Φ, Ψ, φc, L, R, hR, hLR, hK, h0, h1, h2⟩ :=
        exists_tunnel_region D.phase γ δ hj (u := τ j) hej
      refine ⟨K, E, Φ, Ψ, φc, hR, fun h => absurd h hj, fun _ => ⟨L, R, hLR, hK⟩, h0, ?_, ?_⟩
      · rw [h1, IsTwistedSystem.cornerTuple, update_of_ne hj]
      · rw [h2, hτ', update_of_ne hj]
  choose W E Φ Ψ φc hR hWμ hWj hΨ0 hΨ1 hΨ2 using hreg
  -- where the regions are
  have hW' : ∀ j, j ≠ F.μ → ∀ u ∈ W j, ∃ s v : ℝ, |v| < 1 / 2 ∧ F.band j (s, v) = u := by
    intro j hj u hu
    obtain ⟨L, R, -, hK⟩ := hWj j hj
    obtain ⟨⟨s, v⟩, ⟨-, hv⟩, rfl⟩ := hK hu
    exact ⟨s, v, abs_lt.2 hv, rfl⟩
  have hWhalf : ∀ j, j ≠ F.μ → W j ⊆ halfBands F := fun j hj u hu => by
    obtain ⟨s, v, hv, rfl⟩ := hW' j hj u hu
    exact band_mem_halfBands hj (p := (s, v)) hv.le
  have hstrip : ∀ u ∈ stripRegion G a₀ δ₀ σ q n m a ε b c ρ r₀, u ∉ Z ∪ halfBands F := by
    rintro _ ⟨w, y, rfl, -, -, -, hy⟩
    exact htube y hy
  have hWZ : ∀ j, ∀ u ∈ W j, u ∉ Z := fun j u hu hZu => by
    rcases eq_or_ne j F.μ with rfl | hj
    · exact hstrip u (hWμ _ rfl hu) (Or.inl hZu)
    · obtain ⟨s, v, hv, rfl⟩ := hW' j hj u hu
      exact hZband j hj (s, v) hv.le hZu
  have huniq : ∀ {j j'}, j ≠ F.μ → ∀ {s v : ℝ}, |v| ≤ 1 / 2 → F.band j (s, v) ∈ W j' →
      j' = j := fun {j j'} hj {s v} hv hmem => by
    rcases eq_or_ne j' F.μ with rfl | hj'
    · exact absurd (Or.inr (band_mem_halfBands hj (p := (s, v)) hv))
        (hstrip _ (hWμ _ rfl hmem))
    · obtain ⟨s', v', hv', he'⟩ := hW' j' hj' _ hmem
      exact F.band_disjoint j' j _ _ (hv'.trans (by norm_num)) (hv.trans_lt (by norm_num)) he'
  have hdisj : ∀ {j j' : Fin (t + 1)} {u : S}, u ∈ W j → u ∈ W j' → j = j' := by
    intro j j' u hu hu'
    rcases eq_or_ne j F.μ with rfl | hj
    · rcases eq_or_ne j' F.μ with rfl | hj'
      · rfl
      · exact absurd (Or.inr (hWhalf j' hj' hu')) (hstrip _ (hWμ _ rfl hu))
    · obtain ⟨s, v, hv, rfl⟩ := hW' j hj u hu
      exact (huniq hj hv.le hu').symm
  have hsmall : ∀ s, |shiftHeight φ s| ≤ 1 / 2 ∧ |translateHeight s| ≤ 1 / 2 := fun s =>
    ⟨((shiftHeight_spec φ).2.2 s).trans (by norm_num),
      (translateHeight_spec.2.2 s).trans (by norm_num)⟩
  have hmember : ∀ {A : Fin (t + 1) → Circle → S} {f : ℝ → ℝ}, (∀ s, |f s| ≤ 1 / 2) →
      (∀ j, j ≠ F.μ → ∀ s, A j (Circle.exp s) = F.band j (s, f s)) →
      (∀ j, j ≠ F.μ → ∀ x : ℝ × ℝ, |x.2| ≤ 1 / 2 → ∀ u, F.band j x ≠ A F.μ u) →
      ∀ {j : Fin (t + 1)} {u : S}, u ∈ W j → u ∈ circleSet A → u ∈ range (A j) := by
    intro A f hf hA hne j u hu hm
    obtain ⟨i, v, rfl⟩ := mem_iUnion.1 hm
    rcases eq_or_ne i F.μ with rfl | hi
    · rcases eq_or_ne j F.μ with rfl | hj
      · exact mem_range_self _
      · obtain ⟨s, v', hv', he'⟩ := hW' j hj _ hu
        exact absurd he' (hne j hj (s, v') hv'.le v)
    · obtain ⟨s, rfl⟩ := Circle.exp_surjective v
      rw [hA i hi] at hu
      rw [huniq hi (hf s) hu]
      exact mem_range_self _
  have hcompact : ∀ j, IsClosed (W j) := fun j =>
    ((hR j).region.image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (hR j).region.inv_continuousOn).isClosed
  have hUW : ∀ {u : S}, u ∈ ⋃ k, W (e.symm k) → ∃ j, u ∈ W j := fun hu =>
    let ⟨k, hk⟩ := mem_iUnion.1 hu
    ⟨e.symm k, hk⟩
  have hRk : ∀ k, HS.IsTranslateRegion (circleSet F.lower) (F.lower k)
      (shiftedFamily F φ γ (e.symm k)) (fractionalFamily F δ (e.symm k)) (W (e.symm k))
      (E (e.symm k)) (Φ (e.symm k)) (Ψ (e.symm k)) (φc (e.symm k)) := fun k => by
    have h := hR (e.symm k)
    rwa [e.apply_symm_apply] at h
  -- the triangle
  refine isSmallTriangle_of_regions (M := D.quadruple p hp) Δ (by decide) (by decide) (by decide)
    hadm hcount (x := x) (y := D.firstCorner ((D.smallIndex hX hη x : ℕ) : ℤ))
    (v := D.generators hX hη wt (.inl x)) (τ := e.symm) (K := fun k => W (e.symm k))
    (E := fun k => E (e.symm k)) (Φ := fun k => Φ (e.symm k)) (Ψ := fun k => Ψ (e.symm k))
    (φ := fun k => φc (e.symm k)) hRk
    (fun k k' hne => disjoint_left.2 fun u hu hu' => hne (e.symm.injective (hdisj hu hu')))
    (fun k u hu hm => ?_) ?_ ?_ ?_ (fun _ k hm => hWZ _ _ hm hpZ)
    (fun u hu => ⟨fun hm => ?_, fun k hk => hWZ _ _ hk (hzZ hu)⟩) (fun i hi u hu hsub => ?_)
    (hzero _ ⟨isClosed_iUnion_of_finite fun k => hcompact _, ?_, ?_, ?_⟩)
  · refine hm.imp (fun h => ?_) fun h => ?_
    · refine hmember (fun s => (hsmall s).1) (fun j hj => shiftedFamily_exp φ γ hj) ?_ hu h
      intro j hj x hx v
      rw [shiftedFamily_self]
      exact D.band_ne_first hj hx v
    · refine hmember (fun s => (hsmall s).2) (fun j hj => fractionalFamily_exp δ hj) ?_ hu h
      intro j hj x hx v
      rw [fractionalFamily_self]
      exact D.second.curve.band_ne D.second.strands D.second.frame D.second.injective D.second.gap
        D.second.slots hj (hx.trans (by norm_num)) v
  · refine (mk_torusParam x.2.2).symm.trans ?_
    rw [← mk_comp_perm e]
    exact congrArg _ (funext fun k => (hΨ0 _).symm)
  · rw [D.firstCorner_smallIndex hX hη x]
    refine (mk_comp_perm e _).symm.trans ?_
    exact congrArg _ (funext fun k => (hΨ1 _).symm)
  · refine (mk_torusParam (D.generators hX hη wt (.inl x)).2.2).symm.trans ?_
    rw [← mk_comp_perm e]
    exact congrArg _ (funext fun k => (hΨ2 _).symm)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    exact hzoff u hu i hi
  · -- the escapes
    by_cases hum : u ∈ ⋃ k, W (e.symm k)
    swap
    · exact hum (hsub (mem_connectedComponentIn hu))
    obtain ⟨j, hj⟩ := hUW hum
    set A := IsTwistedSystem.families F φ γ δ i with hA
    have hA' : A = shiftedFamily F φ γ ∨ A = fractionalFamily F δ := by
      rcases hi with rfl | rfl
      exacts [Or.inl rfl, Or.inr rfl]
    rcases eq_or_ne j F.μ with rfl | hjμ
    · obtain ⟨u', hu', h1, h2⟩ := hesc m a c φ δ D (hc.trans_le (min_le_left _ _))
        (circleSet A) (hA'.imp (congrArg circleSet) (congrArg circleSet)) u (hWμ _ rfl hj) hu
      obtain ⟨j', hj'⟩ := hUW (hsub hu')
      rcases eq_or_ne j' F.μ with rfl | hj'μ
      exacts [h1 (hWμ _ rfl hj'), h2 (hWhalf j' hj'μ hj')]
    · obtain ⟨s, v, hv, rfl⟩ := hW' j hjμ u hj
      obtain ⟨f, hf⟩ : ∃ f : ℝ, ∀ w : ℝ, |w| ≤ 1 / 2 →
          (F.band j (s, w) ∈ circleSet A ↔ w = f) := by
        rcases hA' with h | h <;> rw [h]
        · refine ⟨_, fun w hw => band_mem_circleSet_iff (shiftHeight_spec φ).2.1
            (fun r => (hsmall r).1) (fun i hi => shiftedFamily_exp φ γ hi) hjμ (fun x hx v => ?_)
            s hw⟩
          rw [shiftedFamily_self]
          exact D.band_ne_first hjμ hx v
        · refine ⟨_, fun w hw => band_mem_circleSet_iff translateHeight_spec.2.1
            (fun r => (hsmall r).2) (fun i hi => fractionalFamily_exp δ hi) hjμ (fun x hx v => ?_)
            s hw⟩
          rw [fractionalFamily_self]
          exact D.second.curve.band_ne D.second.strands D.second.frame D.second.injective
            D.second.gap D.second.slots hjμ (hx.trans (by norm_num)) v
      obtain ⟨w, hw, hmem⟩ := exists_fibre_escape hv hf hu
      obtain ⟨j', hj'⟩ := hUW (hsub hmem)
      rw [huniq hjμ hw.le hj'] at hj'
      obtain ⟨s', v', hv', he'⟩ := hW' j hjμ _ hj'
      have e2 := ((F.isBand j).injective (s', v') (s, w) (hv'.trans (by norm_num))
        (hw.trans_lt (by norm_num)) he').1
      simp only at e2
      rw [e2, hw] at hv'
      exact lt_irrefl _ hv'
  · exact disjoint_left.2 fun u hu => let ⟨j, hj⟩ := hUW hu; hWZ j u hj
  · intro s θ hθ hm
    obtain ⟨j, hj⟩ := hUW hm
    rcases eq_or_ne j F.μ with rfl | hjμ
    · exact band_notMem_stripRegion D.first.frame hG hr₀.2 D.cornerHeight_spec.1.1 hθ
        (hWμ _ rfl hj)
    · obtain ⟨s', v', hv', he'⟩ := hW' j hjμ _ hj
      exact hjμ (F.band_disjoint j F.μ _ _ (hv'.trans (by norm_num))
        (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩) he')
  · intro j hj
    obtain ⟨L, R, hLR, hK⟩ := hWj j hj
    have hout : ∀ s : ℝ, R - 2 * π < s → s < L → ∀ v : ℝ, |v| ≤ 1 / 2 →
        F.band j (s, v) ∉ ⋃ k, W (e.symm k) := by
      intro s h1 h2 v hv hm
      obtain ⟨j', hj'⟩ := hUW hm
      rw [huniq hj hv hj'] at hj'
      obtain ⟨⟨s', v'⟩, ⟨⟨h3, h4⟩, hv'⟩, he'⟩ := hK hj'
      obtain ⟨-, l, hl⟩ := (F.isBand j).injective (s', v') (s, v)
        ((abs_lt.2 hv').trans (by norm_num)) (hv.trans_lt (by norm_num)) he'
      simp only at hl h3 h4
      have k1 : (0 : ℝ) < ((l : ℤ) : ℝ) ∨ ((l : ℤ) : ℝ) ≤ 0 := lt_or_ge _ _
      rcases k1 with k1 | k1
      · have : (1 : ℤ) ≤ l := by exact_mod_cast k1
        have : (1 : ℝ) ≤ l := by exact_mod_cast this
        nlinarith [Real.pi_pos]
      · rcases k1.eq_or_lt with k2 | k2
        · rw [k2, zero_mul] at hl
          linarith
        · have : l ≤ (-1 : ℤ) := by
            have : l < 0 := by exact_mod_cast k2
            omega
          have : (l : ℝ) ≤ -1 := by exact_mod_cast this
          nlinarith [Real.pi_pos]
    refine ⟨(L + R) / 2 - π / 2, fun v hv => ⟨hout _ ?_ ?_ v hv, ?_⟩⟩
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
    · have := (F.isBand j).periodic_int (-1) ((L + R) / 2 - π / 2 + π) v
      rw [← this]
      exact hout _ (by push_cast; linarith [Real.pi_pos]) (by push_cast; linarith [Real.pi_pos]) v
        hv

section Band

variable [T2Space Y] [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] {oM : Manifold.Orientation (𝓡 2) M} {V : M × ℝ → Y}
  {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ M} {L : ℤ → ℝ → ℝ}

omit [PreconnectedSpace S] in
/-- **The band along the curve of a fractional system**, for all small widths. -/
theorem IsFractionalSystem.exists_isCurveBand (h : SurfaceCollar oY T φT oM V)
    (hφ : IsTunnelCharts T.closedTube φT)
    (D : IsFractionalSystem T φT (Diag.level V ∘ Φ) F a₀ δ₀ σ q n ε b η L γ) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∃ G, IsCurveBand T (Diag.level V ∘ Φ) q (stackedLevel n a₀ δ₀ (angleStrands σ L)) ρ G := by
  have hS := (D.strands.isAngleStrands D.frame D.injective).isSlopeLevel (a₀ := a₀)
    D.frame.pos D.frame.le_one
  obtain ⟨γ', hγ', hfeet⟩ :=
    exists_isFractionalCurve h hφ D.frame D.strands D.gap.toIsSlotGap D.slots
  refine SurgeryFormula.exists_isCurveBand h hφ hS fun x hx =>
    disjoint_left.1 hfeet ⟨_, mem_range_self (Circle.exp (x / q)), ?_⟩ hx
  rw [hγ'.apply_eq, hS.torusLoop_exp,
    mul_div_cancel₀ _ (by exact_mod_cast D.strands.pos.ne' : (q : ℝ) ≠ 0)]

end Band

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
