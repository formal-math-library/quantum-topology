/-
The points and tuples of the steps of the move of the basepoint, and the product in given regions.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductReference
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductSum

/-!
# Steps of the move

A step has at every tunnel the top crossings of three waves and at the meridian the vertices of
one region.  So with flat discs and classes at the meridian the triangle sum at its first two
tuples is the third, once the small triangle is counted an odd number of times.

## Main definitions

* `KnotFloer.SurgeryFormula.moveTuple`: the tops with a point at the meridian.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.notMem_translates`: points beside the cluster.
* `KnotFloer.SurgeryFormula.band_mem_tripleOutside`: points of the band of the meridian.
* `KnotFloer.SurgeryFormula.MoveRegions.triangleSum_eq_single`: the labelled product in given
  regions.
* `KnotFloer.SurgeryFormula.MoveRegions.triangleSum_eq`: the product in given regions.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (wave periodic_wave abs_wave_le topPoint)
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}
  {F : WindingFrame S (t + 1)}

/-- The tuple of the top crossings of two waves at the tunnels with `p` at the meridian. -/
def moveTuple (F : WindingFrame S (t + 1)) (v v' : ℝ × ℝ) (p : S) :
    SymmetricProductSpace S (t + 1) :=
  SymmetricProductSpace.mk (update (fun k => topPoint F.band v v' k) F.μ p)

/-- The other points of the tops with a point at the meridian. -/
theorem points_moveTuple (F : WindingFrame S (t + 1)) (v v' : ℝ × ℝ) (p : S) :
    SymmetricProductSpace.points (moveTuple F v v' p) =
      p ::ₘ ((Finset.univ.erase F.μ).val.map fun k => topPoint F.band v v' k) := by
  classical
  rw [moveTuple, SymmetricProductSpace.points_mk, ← Fin.univ_val_map,
    ← Finset.insert_erase (Finset.mem_univ F.μ), Finset.insert_val_of_notMem (by simp),
    Multiset.map_cons, update_self, Finset.insert_erase (Finset.mem_univ F.μ)]
  exact congrArg _ (Multiset.map_congr rfl fun k hk =>
    update_of_ne (Finset.mem_erase.1 (Finset.mem_def.2 hk)).1 _ _)

/-- A point of the band of the meridian on a family of waves and a graph is on the graph. -/
theorem eq_height_of_mem_waveFamily {v : ℝ × ℝ} (hv : |v.1| + |v.2| ≤ 1 / 2) {h : ℝ → ℝ}
    (hper : Periodic h (2 * π)) (hb : ∀ s, |h s| < 1) {s r : ℝ} (hr : |r| < 1)
    (hm : F.band F.μ (s, r) ∈ circleSet (waveFamily F v (graphCircle (F.band F.μ) h))) :
    r = h s := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 hm
  rcases eq_or_ne j F.μ with rfl | hjμ
  · rw [waveFamily_self] at hj
    exact ((F.isBand F.μ).mem_range_graphCircle_iff hper hb hr).1 hj
  · obtain ⟨u, hu⟩ := hj
    obtain ⟨x, rfl⟩ := Circle.exp_surjective u
    rw [waveFamily_exp _ _ hjμ] at hu
    exact absurd (F.band_disjoint j F.μ _ _
      (((abs_wave_le v x).trans hv).trans_lt (by norm_num)) hr hu) hjμ

/-- The bands of the tunnels miss the band of the meridian. -/
theorem band_notMem_wave {v : ℝ × ℝ} (hv : |v.1| + |v.2| ≤ 1 / 2) (γ : Circle → S)
    {k : Fin (t + 1)} (hk : k ≠ F.μ) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    F.band F.μ p ∉ range (waveFamily F v γ k) := by
  rintro ⟨u, hu⟩
  obtain ⟨x, rfl⟩ := Circle.exp_surjective u
  rw [waveFamily_exp _ _ hk] at hu
  exact hk (F.band_disjoint k F.μ _ _ (((abs_wave_le v x).trans hv).trans_lt (by norm_num)) hp hu)

/-- **Points of the band of the meridian** off a family and two graphs are out of the tunnels. -/
theorem band_mem_tripleOutside {A : Fin (t + 1) → Circle → S} {vb vc : ℝ × ℝ}
    (hvb : |vb.1| + |vb.2| ≤ 1 / 2) (hvc : |vc.1| + |vc.2| ≤ 1 / 2) {f g : ℝ → ℝ}
    (hfp : Periodic f (2 * π)) (hgp : Periodic g (2 * π)) (hfb : ∀ s, |f s| < 1)
    (hgb : ∀ s, |g s| < 1) {s r : ℝ} (hr : |r| < 1) (hf : r ≠ f s) (hg : r ≠ g s)
    (hA : F.band F.μ (s, r) ∉ circleSet A) :
    F.band F.μ (s, r) ∈ tripleOutside F A (waveFamily F vb (graphCircle (F.band F.μ) f))
      (waveFamily F vc (graphCircle (F.band F.μ) g)) := by
  refine ⟨?_, fun j hj x hx e => hj (F.band_disjoint j F.μ _ _ ?_ hr e)⟩
  · rintro ((h | h) | h)
    exacts [hA h, hf (eq_height_of_mem_waveFamily hvb hfp hfb hr h),
      hg (eq_height_of_mem_waveFamily hvc hgp hgb hr h)]
  · rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith [abs_nonneg x.2]

section Twisted

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ}
  {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}

/-- **Beside the cluster** the middle of the band misses the translates. -/
theorem IsTwistedSystem.notMem_translates
    (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ) {s θ : ℝ} (hθ : |θ| ≤ 1 / 4)
    (hs : ∀ k : ℤ, s - (F.s₀ + π) + k * (2 * π) ∉ Ioo 0 (b + ε * q - F.s₀)) :
    F.band F.μ (s, θ) ∉ circleSet (fractionalFamily F δ) := by
  rw [← waveFamily_translate]
  intro hm
  obtain ⟨i, hi⟩ := mem_iUnion.1 hm
  rcases eq_or_ne i F.μ with rfl | hiμ
  · rw [waveFamily_self] at hi
    obtain ⟨j, hj⟩ := (D.second.curve.band_mem_middle_iff D.second.strands D.second.frame
      D.second.injective (hθ.trans (by norm_num))).1 hi
    refine hs (-(j / q - a - 1)) ?_
    rw [hj, twistLevel_offset (b + c) F.s₀ j hθ]
    have := D.strandOffset_mem j
    push_cast
    constructor <;> linarith
  · exact band_notMem_wave (by norm_num) δ hiμ (hθ.trans_lt (by norm_num)) hi

end Twisted

variable [RiemannSurface S] [Nonempty S] [PreconnectedSpace S] {va vb vc : ℝ × ℝ}
  {γa γb γc : Circle → S} {A B C : Fin (t + 1) → Circle → S} {N m : ℕ}

/-- **The labelled product in given regions.**  With flat discs and classes at the meridian, the
sum at the first two tuples of the vertices is the third, for a first point out of the regions and
an odd count of the small triangle; its label counts which of the other two points lie inside the
region at the meridian. -/
theorem MoveRegions.triangleSum_eq_single (R : MoveRegions A B C)
    (h : IsMoveTriple F va vb vc γa γb γc)
    (hA_def : A = waveFamily F va γa) (hB_def : B = waveFamily F vb γb)
    (hC_def : C = waveFamily F vc γc)
    (hband : ∀ k, k ≠ F.μ → R.K k ⊆ F.band k '' {p | |p.2| ≤ 1 / 4 ∧
      p.2 ∈ uIcc (wave va p.1) (wave vb p.1) ∧ p.2 ∈ uIcc (wave vb p.1) (wave vc p.1)})
    (hμ : ∀ k, k ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → F.band k p ∉ R.K F.μ)
    (htop : ∀ k, k ≠ F.μ → R.Ψ k Complex.I = topPoint F.band va vc k)
    {x : Gen A B} {y : Gen B C} {z₀ : Gen A C}
    (hx : x.1 = SymmetricProductSpace.mk fun k => R.Ψ k (-Complex.I))
    (hy : y.1 = SymmetricProductSpace.mk fun k => R.Ψ k (-1))
    (hz : z₀.1 = SymmetricProductSpace.mk fun k => R.Ψ k Complex.I)
    (hflat : HasFlatDiscs F A C z₀) {T : Set S} {w : Fin 3 → S} {ℓ : Fin 3 → ℤ}
    (hw : ∀ i, w i ∈ tripleOutside F A B C) (hw₀ : w 0 ∉ R.K F.μ)
    (hℓ : ∀ i, i ≠ 0 → ℓ i = 0 ∧ w i ∉ R.K F.μ ∨
      ℓ i = 1 ∧ ∃ z : ℂ, ‖z‖ < 1 ∧ R.Ψ F.μ z = w i)
    (hT : ∀ p ∈ T, p ∈ tripleOutside F A B C ∧ p ∉ R.K F.μ)
    (hP : HasMeridianClasses F B C (w 0) T y)
    {K : ℂ → ∀ q : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) q}
    (hnn : ∀ (z : Gen A C) (s : Triangle A B C K x y z) (p : S),
      p ∉ circleSet A ∪ circleSet B ∪ circleSet C → ∀ n, IsTriangleMultiplicity p s.1.1 n → 0 ≤ n)
    (hodd : Odd (Nat.card {s : Triangle A B C K x y z₀ //
      ∀ p ∈ R.testSet, IsTriangleMultiplicity p s.1.1 0}))
    (q : Gen A C) [Decidable (q = z₀)] :
    triangleSum (twistedValue N m) A B C w K x y q =
      if q = z₀ then AddMonoidAlgebra.single (((ℓ 2 - ℓ 1 : ℤ)) : ZMod m) 1 else 0 := by
  obtain ⟨x', y', z', ψ₀, f₀, ex, ey, ez, hμ₀, hf₀, hzero, hone⟩ := R.exists_reference
    (hA_def ▸ h.first.isCurveFamily) (hB_def ▸ h.first.isCurveFamily')
    (hC_def ▸ h.second.isCurveFamily')
  obtain rfl : x' = x := Subtype.ext (ex.trans hx.symm)
  obtain rfl : y' = y := Subtype.ext (ey.trans hy.symm)
  obtain rfl : z' = z₀ := Subtype.ext (ez.trans hz.symm)
  have hout : ∀ p ∈ tripleOutside F A B C, p ∉ R.K F.μ → f₀ p = 0 := fun p hp hpμ => by
    refine hzero p hp.1 fun k hk => ?_
    rcases eq_or_ne k F.μ with rfl | hkμ
    · exact hpμ hk
    obtain ⟨u, ⟨hu, -⟩, rfl⟩ := hband k hkμ hk
    refine hp.2 k hkμ (u.1, 2 * u.2) ?_ (by simp [tunnelBand])
    rw [abs_mul, abs_two]
    linarith
  have hval : ∀ i, i ≠ 0 → f₀ (w i) = ℓ i := fun i hi => by
    rcases hℓ i hi with ⟨e, h'⟩ | ⟨e, z, hz1, hz2⟩
    · rw [e, hout _ (hw i) h']
    · rw [e, ← hz2, hone _ z hz1 (hz2 ▸ (hw i).1)]
  rw [h.triangleSum_eq_single hA_def hB_def hC_def hw (fun p hp => (hT p hp).1)
    (fun k hk => by
      rw [hz, ← htop k hk]
      exact SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩)
    hflat (fun n => ?_) hμ₀ hf₀ (hout _ (hw 0) hw₀)
    (fun p hp => hout p (hT p hp).1 (hT p hp).2)
    (fun k hk s r hr ha hb hc hsep => ?_) (fun p hp => ⟨hp.2, hzero p hp.2 fun k hk =>
      hp.1 (mem_iUnion.2 ⟨k, hk⟩)⟩) hnn hodd q, hval 1 (by decide), hval 2 (by decide)]
  · obtain ⟨_, _, hg, hμg, hgj, hgT⟩ := hP n
    exact hasSpliceClasses_of_periodic (hA_def ▸ h.first.isCurveFamily)
      (hB_def ▸ h.first.isCurveFamily') (hA_def ▸ hB_def ▸ h.first.crosses_families) x' hg hμg
      hgj hgT
  have hr1 : |r| < 1 := hr.trans (by norm_num)
  refine hzero _ ?_ fun i hi => ?_
  · rw [hA_def, hB_def, hC_def]
    rintro ((hm | hm) | hm) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    · exact ha (eq_wave_of_mem_waveFamily (h.first.small.trans (by norm_num)) h.first.misses hk
        hr.le hi).2
    · exact hb (eq_wave_of_mem_waveFamily (h.first.small'.trans (by norm_num)) h.first.misses' hk
        hr.le hi).2
    · exact hc (eq_wave_of_mem_waveFamily (h.second.small'.trans (by norm_num)) h.second.misses'
        hk hr.le hi).2
  rcases eq_or_ne i F.μ with rfl | hiμ
  · exact hμ k hk (s, r) hr.le hi
  obtain ⟨u, ⟨hu, hu1, hu2⟩, e⟩ := hband i hiμ hi
  obtain rfl := F.band_disjoint i k u (s, r) (hu.trans_lt (by norm_num)) hr1 e
  obtain ⟨e2, l, hl⟩ := (F.isBand i).injective u (s, r) (hu.trans_lt (by norm_num)) hr1 e
  simp only at e2 hl
  have hper : ∀ v, wave v u.1 = wave v s := fun v => by
    rw [show u.1 = s + l * (2 * π) by linarith, (periodic_wave v).int_mul l]
  rw [e2, hper, hper] at hu1 hu2
  exact hsep.elim (fun e => e hu1) fun e => e hu2

/-- **The product in given regions**: with all points out of the regions it has no label. -/
theorem MoveRegions.triangleSum_eq (R : MoveRegions A B C) (h : IsMoveTriple F va vb vc γa γb γc)
    (hA_def : A = waveFamily F va γa) (hB_def : B = waveFamily F vb γb)
    (hC_def : C = waveFamily F vc γc)
    (hband : ∀ k, k ≠ F.μ → R.K k ⊆ F.band k '' {p | |p.2| ≤ 1 / 4 ∧
      p.2 ∈ uIcc (wave va p.1) (wave vb p.1) ∧ p.2 ∈ uIcc (wave vb p.1) (wave vc p.1)})
    (hμ : ∀ k, k ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → F.band k p ∉ R.K F.μ)
    (htop : ∀ k, k ≠ F.μ → R.Ψ k Complex.I = topPoint F.band va vc k)
    {x : Gen A B} {y : Gen B C} {z₀ : Gen A C}
    (hx : x.1 = SymmetricProductSpace.mk fun k => R.Ψ k (-Complex.I))
    (hy : y.1 = SymmetricProductSpace.mk fun k => R.Ψ k (-1))
    (hz : z₀.1 = SymmetricProductSpace.mk fun k => R.Ψ k Complex.I)
    (hflat : HasFlatDiscs F A C z₀) {T : Set S} {w : Fin 3 → S}
    (hw : ∀ i, w i ∈ tripleOutside F A B C ∧ w i ∉ R.K F.μ)
    (hT : ∀ p ∈ T, p ∈ tripleOutside F A B C ∧ p ∉ R.K F.μ)
    (hP : HasMeridianClasses F B C (w 0) T y)
    {K : ℂ → ∀ q : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) q}
    (hnn : ∀ (z : Gen A C) (s : Triangle A B C K x y z) (p : S),
      p ∉ circleSet A ∪ circleSet B ∪ circleSet C → ∀ n, IsTriangleMultiplicity p s.1.1 n → 0 ≤ n)
    (hodd : Odd (Nat.card {s : Triangle A B C K x y z₀ //
      ∀ p ∈ R.testSet, IsTriangleMultiplicity p s.1.1 0}))
    (q : Gen A C) [Decidable (q = z₀)] :
    triangleSum (twistedValue N m) A B C w K x y q = if q = z₀ then 1 else 0 := by
  rw [R.triangleSum_eq_single h hA_def hB_def hC_def hband hμ htop hx hy hz hflat (ℓ := 0)
    (fun i => (hw i).1) (hw 0).2 (fun i _ => Or.inl ⟨rfl, (hw i).2⟩) hT hP hnn hodd q]
  simp [AddMonoidAlgebra.one_def]

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
