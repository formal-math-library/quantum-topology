/-
The signed differential of a balanced diagram squares to zero.
-/
import Canon.Lemmas.FurtherNotions.SuturedPaths.BrokenPairs
import Canon.Lemmas.FurtherNotions.SuturedPaths.Groups
import Canon.Lemmas.Sutured.CountedSpinc

/-!
# The square of the differential

The signed counts of a balanced diagram are weighted counts of its capped diagram, where the signed
broken pairs over every class cancel at regular paths.  So at generic paths the differential squares
to zero, on all generators and on those of one `Spin^c` structure (Juhász, *Holomorphic discs and
sutured manifolds*, p.18).

## Main results

* `FurtherNotions.SuturedPaths.holdsForGenericPath_signedDifferential_comp_self`: the square.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace
open FarFloer FarFloer.Based

noncomputable section

namespace FurtherNotions.SuturedPaths

/-- Weights multiplicative on the orbits keep the sum over the broken pairs zero. -/
theorem sum_orbitCount_mul_orbitCount_eq_zero {B : BasedDiagram} [Fintype B.Generator]
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin B.d → ℂ) (SymmetricProductSpace B.Surface B.d))}
    (o : CoherentOrientation 𝒥 (Based.TR.lowerTorus B) (Based.TR.upperTorus B))
    (r : ∀ x y : B.Generator, WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
      (x : SymmetricProductSpace B.Surface B.d) (y : SymmetricProductSpace B.Surface B.d) → ℤˣ)
    {J : EndomorphismPath 𝓘(ℝ, Fin B.d → ℂ) (SymmetricProductSpace B.Surface B.d)}
    (hfin : ∀ x y : B.Generator, Finite (HatOrbit J x y))
    (hmul : ∀ (x y z : B.Generator) (s : HatOrbit J x y) (t : HatOrbit J y z),
      r x z (juxtapose s.1.1 t.1.1) = r x y s.1.1 * r y z t.1.1)
    (hpairs : ∀ (x v : B.Generator)
      (χ : WhitneyClass (Based.TR.lowerTorus B) (Based.TR.upperTorus B) x.1 v.1),
      ∑ᶠ t : {t : Σ y : B.Generator, HatOrbit J x y × HatOrbit J y v //
          juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
        o.diskSign (x := x) (y := t.1.1) J t.1.2.1.1.1 t.1.2.1.2.1 *
          o.diskSign (x := t.1.1) (y := v) J t.1.2.2.1.1 t.1.2.2.2.1 = 0)
    (x v : B.Generator) : ∑ y, orbitCount o r J x y * orbitCount o r J y v = 0 := by
  refine Signs.sum_finsum_mul_finsum_eq_zero (χ := WhitneyClass (Based.TR.lowerTorus B)
    (Based.TR.upperTorus B) x.1 v.1) _ _
    (fun y (s : HatOrbit J x y) (t : HatOrbit J y v) => juxtapose s.1.1 t.1.1) fun χ => ?_
  refine Eq.trans (finsum_congr (g := fun t : {t : Σ y : B.Generator,
      HatOrbit J x y × HatOrbit J y v // juxtapose t.2.1.1.1 t.2.2.1.1 = χ} => (r x v χ : ℤ) *
        (o.diskSign (x := x) (y := t.1.1) J t.1.2.1.1.1 t.1.2.1.2.1 *
          o.diskSign (x := t.1.1) (y := v) J t.1.2.2.1.1 t.1.2.2.2.1)) ?_) ?_
  · rintro ⟨⟨y, s, t⟩, hst⟩
    have e : r x v χ = r x y s.1.1 * r y v t.1.1 := hst ▸ hmul x y v s t
    rw [e, Units.val_mul]
    ring
  · rw [← mul_finsum, hpairs x v χ, mul_zero]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}

/-- The differential squares to zero on generators closed under the counted classes when the counts
do. -/
theorem signedDifferential_comp_self [Fintype D.Generator] {or : T.Orientations} {J : T.Path}
    (h : ∀ x v, ∑ y, or.signedCount J.1 x y (D.IsCounted x y) *
      or.signedCount J.1 y v (D.IsCounted y v) = 0) {G : Set D.Generator}
    (hG : ∀ x y φ, D.IsCounted x y φ → (x ∈ G ↔ y ∈ G)) :
    or.signedDifferential J.1 D.IsCounted G ∘ₗ or.signedDifferential J.1 D.IsCounted G = 0 := by
  classical
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun v => ?_)
  have hd : ∀ a b : ↥G, or.signedDifferential J.1 D.IsCounted G (Finsupp.single a 1) b =
      or.signedCount J.1 a.1 b (D.IsCounted a b) := fun a b => by
    rw [CoherentOrientation.signedDifferential, Finsupp.linearCombination_single, one_smul,
      FarFloer.finsum_single_apply]
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply,
    Finsupp.coe_zero, Pi.zero_apply]
  rw [← Finsupp.univ_sum_single (or.signedDifferential J.1 D.IsCounted G (Finsupp.single x 1)),
    map_sum, Finsupp.finsetSum_apply]
  refine (Finset.sum_congr rfl fun y _ => ?_).trans
    ((sum_subtype_eq G (fun y => or.signedCount J.1 x y (D.IsCounted x y) *
      or.signedCount J.1 y v (D.IsCounted y v)) fun y hy => ?_).trans (h x v))
  · rw [← mul_one (or.signedDifferential J.1 D.IsCounted G (Finsupp.single x 1) y),
      ← Finsupp.smul_single', map_smul, Finsupp.smul_apply, hd, hd, smul_eq_mul]
  · rw [show or.signedCount J.1 x y (D.IsCounted x y) = 0 from
      finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun hφ => hy ((hG _ _ φ hφ).1 x.2), zero_mul]

/-- **The differential squares to zero** at generic paths, on all generators and on those of each
`Spin^c` structure. -/
theorem holdsForGenericPath_signedDifferential_comp_self (hD : D.IsAdmissible)
    (or : T.Orientations) :
    T.HoldsForGenericPath fun J =>
      or.signedDifferential J.1 D.IsCounted univ ∘ₗ or.signedDifferential J.1 D.IsCounted univ = 0 ∧
      ∀ s, or.signedDifferential J.1 D.IsCounted {x | D.IsGeneratorSpinc x s} ∘ₗ
        or.signedDifferential J.1 D.IsCounted {x | D.IsGeneratorSpinc x s} = 0 := by
  have := FarFloer.Sutured.finite_generator (D := D)
  have := Fintype.ofFinite D.Generator
  suffices h : T.HoldsForGenericPath fun J => ∀ x v, ∑ y,
      or.signedCount J.1 x y (D.IsCounted x y) * or.signedCount J.1 y v (D.IsCounted y v) = 0 from
    h.mono fun J hJ => ⟨signedDifferential_comp_self hJ fun _ _ _ _ => Iff.rfl,
      fun s => signedDifferential_comp_self hJ fun _ _ _ hφ => hφ.isGeneratorSpinc_iff s⟩
  rcases Nat.eq_zero_or_pos D.size with hs | hs
  · refine SurfaceFloerData.holdsForGenericPath_of_forall fun J x v =>
      Finset.sum_eq_zero fun y _ => ?_
    rw [show or.signedCount J.1 x y (D.IsCounted x y) = 0 from finsum_eq_zero_of_forall_eq_zero
      fun φ => if_neg (D.not_isCounted_of_size_eq_zero hs x y φ), zero_mul]
  obtain ⟨K, hK, hV, hout⟩ := D.exists_compact_inner T
  obtain ⟨C⟩ := D.exists_capping hK
  obtain ⟨o', r, hmul, hw⟩ := exists_weightedSystem C hs hK hV hout or
  obtain ⟨A, hAp, hA, hgen⟩ := exists_cappedData C hK hV hs
  have hp : (2 : ENNReal) < 4 := Orientation.two_lt_four
  have hp' : (4 : ENNReal) ≠ ⊤ := Orientation.four_ne_top
  have : Finite (cappedDiagram C hs).Generator := (cappedDiagram C hs).finite_generator
  have := Fintype.ofFinite (cappedDiagram C hs).Generator
  refine hgen _ _ (holdsForGenericPath_isHatRegular A hp hp') fun J J₁ he hr₁ x v => ?_
  have hr := isHatRegular_congr he hr₁
  have hfin := finite_hatOrbit A hp hp' (isAdmissible_cappedDiagram C hs hD) (hAp J) hr
  have hsum := sum_orbitCount_mul_orbitCount_eq_zero o' r hfin
    (fun x y z s t => hmul x y z _ _ (hasRepInImage_hatOrbit C hs hA (hAp J) s)
      (hasRepInImage_hatOrbit C hs hA (hAp J) t))
    (finsum_hatOrbitPairs_eq_zero A (fun _ h => isTamedPath A.toNearlySymmetricData h) o' hp hp'
      (hAp J) hr) (C.generatorEquiv x) (C.generatorEquiv v)
  simp only [signedCount_eq_orbitCount C hs or o' r hK hV hout hw J hfin]
  exact (C.generatorEquiv.sum_comp fun y =>
    orbitCount o' r (C.pushPath J.1) (C.generatorEquiv x) y *
      orbitCount o' r (C.pushPath J.1) y (C.generatorEquiv v)).trans hsum

end FurtherNotions.SuturedPaths
