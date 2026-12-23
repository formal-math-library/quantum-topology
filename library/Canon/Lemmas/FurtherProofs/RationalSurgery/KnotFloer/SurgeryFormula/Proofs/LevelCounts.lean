/-
The counts of the classes of one level at regular data.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.KnotFloer.SurgeryFormula.LevelTriangles
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.Proofs.ClassParity

/-!
# The counts of one level at regular data

Let `w` be the basepoint of three families of a multi-diagram and `z` a further point, such that
nowhere negative multi-periodic domains that vanish at both are zero and that two selected classes
of index zero between three generators have one multiplicity at `w`.  Then the selected classes of
index zero have bounded multiplicities at both points and their triangles bounded energy.  So
where bounded energy gives bounded charts the selected rigid triangles are finitely many, the
configurations over a selected class of index one are evenly many, and at regular paths and a
regular family the counts have the properties that the map of the level needs.

## Main results

* `FloerAnalysis.Surgery.LevelTriangles.nonneg_discs_of_path`: holomorphic discs at `w`.
* `FloerAnalysis.Surgery.LevelTriangles.finite_selected`, `natCast_card_glue_eq_zero`: the
  triangles of index zero and the configurations over index one.
* `FloerAnalysis.Surgery.LevelTriangles.hasCounts_of_regular`: the counts.
-/

noncomputable section

open Set Metric HeegaardFloer FloerAnalysis FurtherProofs.RationalSurgery.FloerAnalysis
open scoped Manifold ContDiff ENNReal NNReal

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.LevelTriangles

open _root_.FloerAnalysis.Surgery.LevelTriangles
open FurtherProofs.RationalSurgery

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) (i₀ : Fin D.k)

include Δ in
/-- A holomorphic disc of two families is non-negative at a basepoint. -/
theorem nonneg_discs_of_path {i j : Fin n} (hij : i ≠ j)
    {P : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P)
    (x y : D.Generator i j) (o : MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk
      (range ∘ D.curve i) (range ∘ D.curve j) P x.1 y.1) (m : ℤ)
    (hm : IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) (D.w i₀) o.1.1 m) :
    0 ≤ m := by
  obtain ⟨φ, O, u, hu, rfl⟩ := o
  obtain ⟨hV, -, hBV, -⟩ := Δ.data_conditions
  refine hasClassMultiplicity_nonneg
    (fun k => (isCompact_range ((D.isCurveFamily_curve i).continuous k)).isClosed)
    (fun k => (isCompact_range ((D.isCurveFamily_curve j).continuous k)).isClosed)
    (Δ.pairData i j hij).meetsEveryRegion hV hBV hP.2.1 hu ?_ hm
  exact fun h => (mem_iUnion.1 h).elim fun k hk => hk.elim
    (D.notMem_circle (D.w_notMem_familySet i₀) i k) (D.notMem_circle (D.w_notMem_familySet i₀) j k)

variable [Subsingleton (Fin D.k)] {i j l : Fin n} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin n → Fin n → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  (hJij : Δ.IsRegularPath p i j hij (J i j)) (hJjl : Δ.IsRegularPath p j l hjl (J j l))
  (hJil : Δ.IsRegularPath p i l hil (J i l))
  (hfred : ∀ T, 1 ≤ T → HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p)
  (hindex : ∀ T, 1 ≤ T → HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p)
  {K : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  (hK : Δ.IsRegularFamily p J i j l K)
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun q : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ)
    (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a)) e)
  (hcharts : D.HasBoundedCharts i j l G e (J i j) (J j l) (J i l) K 1)
  {z : D.Surface} (hz : z ∉ ⋃ a, familySet D.curve a)
  (hpos : ∀ φ, D.IsMultiPeriodicDomain φ → φ z = 0 →
    (∀ q ∉ ⋃ a, familySet D.curve a, 0 ≤ φ q) → ∀ q ∉ ⋃ a, familySet D.curve a, φ q = 0)
  {A : SymmetricProductSpace D.Surface D.d → ℤ} {t : ℤ}
  (hrigid : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
    (ψ ψ' : D.TriClass x y v) (m m' k k' : ℤ),
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ' 0 →
    IsTriangleMultiplicity (D.w i₀) ψ m → IsTriangleMultiplicity (D.w i₀) ψ' m' →
    IsTriangleMultiplicity z ψ k → IsTriangleMultiplicity z ψ' k' →
    k - m = k' - m' → m = m')

omit [Subsingleton (Fin D.k)] in
include hK hz in
/-- A triangle of the family is non-negative at `w` and at `z`. -/
theorem nonneg_selected {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    {ψ : D.TriClass x y v} (hne : (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ).Nonempty) (m : ℤ)
    (hm : IsTriangleMultiplicity (D.w i₀) ψ m ∨ IsTriangleMultiplicity z ψ m) : 0 ≤ m := by
  obtain ⟨-, T, -, hfam⟩ := hK
  obtain ⟨u, hu⟩ := hne
  rcases hm with h | h
  exacts [(Δ.multiplicity_nonneg_of_triangle hfam hu (D.w_notMem_familySet i₀) h).1,
    (Δ.multiplicity_nonneg_of_triangle hfam hu hz h).1]

include hij hjl hil hJij hJjl hJil hK hz hpos in
/-- The selected classes with one bound at `w` have bounded energy. -/
theorem exists_energy_bound_selected (x : D.Generator i j) (y : D.Generator j l)
    (v : D.Generator i l) (b : ℕ) :
    ∃ E : ℝ≥0, ∀ ψ : D.TriClass x y v,
      selection (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) (D.w i₀) z A t
        x.1 y.1 v.1 ψ →
      (∀ k, IsTriangleMultiplicity (D.w i₀) ψ k → k ≤ (b : ℤ)) →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ,
        energy G (ball 0 1) (diskExtension u) ≤ E := by
  obtain ⟨-, T, -, hfam⟩ := hK
  obtain ⟨E, hE⟩ := Δ.exists_energy_bound_triangle_at hij hjl hil hJij.path hJjl.path hJil.path
    hfam G (fun _ : Unit => z) (fun _ => hz) (fun φ hφ h0 hn => hpos φ hφ (h0 ()) hn)
    x y v (b + (t - A v.1).toNat)
  refine ⟨E, fun ψ hs hb u hu => hE ψ (fun m k hk => ?_) (fun _ k hk => ?_) u hu⟩
  · rw [Subsingleton.elim m i₀] at hk
    exact (hb k hk).trans (by omega)
  · obtain ⟨m, k', hm, hk', hd⟩ := hs
    have hmn := hb m hm
    have := (existsUnique_isTriangleMultiplicity (D.notMem_circle hz i) (D.notMem_circle hz j)
      (D.notMem_circle hz l) ψ).unique hk hk'
    omega

include hij hjl hil hp hp' hJij hJjl hJil hfred hindex hK he hcharts hz hpos hrigid in
/-- **The selected rigid triangles are finitely many.** -/
theorem finite_selected (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) :
    Finite (MinusTriangle.SelectedTriangles (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) K
      (selection (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) (D.w i₀) z A t)
      x.1 y.1 v.1) := by
  obtain ⟨hreg, T, hT, hfam⟩ := id hK
  have hw := D.w_notMem_familySet i₀
  obtain ⟨b, hb⟩ : ∃ b : ℕ, ∀ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      selection (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) (D.w i₀) z A t
        x.1 y.1 v.1 ψ →
      ∀ k, IsTriangleMultiplicity (D.w i₀) ψ k → k ≤ (b : ℤ) := by
    by_cases h : ∃ ψ : D.TriClass x y v,
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
        selection (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) (D.w i₀) z A t
          x.1 y.1 v.1 ψ
    · obtain ⟨ψ₀, hψ₀, m₀, k₀, hm₀, hk₀, hd₀⟩ := h
      refine ⟨m₀.toNat, fun ψ hψ hs k hk => ?_⟩
      obtain ⟨m, k', hm, hk', hd⟩ := hs
      have := (existsUnique_isTriangleMultiplicity (D.notMem_circle hw i) (D.notMem_circle hw j)
        (D.notMem_circle hw l) ψ).unique hk hm
      have := hrigid x y v ψ ψ₀ m m₀ k' k₀ hψ hψ₀ hm hm₀ hk' hk₀ (hd.trans hd₀.symm)
      omega
    · exact ⟨0, fun ψ hψ hs => (h ⟨ψ, hψ, hs⟩).elim⟩
  obtain ⟨E, hE⟩ := exists_energy_bound_selected Δ i₀ hij hjl hil hJij hJjl hJil hK G hz hpos
    (A := A) (t := t) x y v b
  exact Δ.finite_rigidTriangles_of_energy hij hjl hil hJij.path hJjl.path hJil.path hfam G he
    hcharts (hJij.hasPositiveIndex hp hp') (hJjl.hasPositiveIndex hp hp')
    (hJil.hasPositiveIndex hp hp')
    (fun _ _ _ _ _ hne hμ =>
      Δ.index_nonneg_of_mem_regular hij hjl hil hindex hK hJij hJjl hJil hne hμ)
    zero_le_one x y v (fun ψ => selection (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) (D.w i₀) z A t x.1 y.1 v.1 ψ) b E
    (fun ψ h _ hs m k hk => hb ψ h hs k (by rwa [Subsingleton.elim m i₀] at hk))
    (fun ψ h hs => hE ψ hs (hb ψ h hs))
    fun ψ h => Δ.discreteTopology_triangleModuli (J := ⟨K, hfam⟩) hij hjl hil hJij.path hJjl.path
      hJil.path he hp hp' (Δ.hasTriangleCoefficients hij hjl _ _ _ T) (hfred T hT) (hindex T hT)
      hreg h

variable
  (hfirst : ∀ (x x' : D.Generator i j)
    (φ : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x.1 x'.1) (m k : ℤ),
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i) (range ∘ D.curve j)
      (D.w i₀) φ m →
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i) (range ∘ D.curve j) z φ k →
      k = m)
  (hlevel : ∀ (v' v : D.Generator i l)
    (φ : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) v'.1 v.1) (m k : ℤ),
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i) (range ∘ D.curve l)
      (D.w i₀) φ m →
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i) (range ∘ D.curve l) z φ k →
      k - m = A v'.1 - A v.1)
  (htheta : ∀ (y y' : D.Generator j l)
    (φ : WhitneyClass (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) y.1 y'.1) (m k : ℤ),
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve j) (range ∘ D.curve l)
      (D.w i₀) φ m →
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve j) (range ∘ D.curve l) z φ k →
      k = m)
  (hfin : (∀ x x' : D.Generator i j, Finite (MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk (range ∘ D.curve i) (range ∘ D.curve j) (J i j) x.1 x'.1)) ∧
    (∀ y y' : D.Generator j l, Finite (MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk (range ∘ D.curve j) (range ∘ D.curve l) (J j l) y.1 y'.1)) ∧
    ∀ v v' : D.Generator i l, Finite (MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk (range ∘ D.curve i) (range ∘ D.curve l) (J i l) v.1 v'.1))

include hij hjl hil hp hp' hJij hJjl hJil hfred hindex hK he hcharts hz hpos hrigid hfirst hlevel
  htheta hfin in
/-- **The configurations over a selected class of index one are evenly many.** -/
theorem natCast_card_glue_eq_zero (x : D.Generator i j) (y : D.Generator j l)
    (v : D.Generator i l) (ψ : D.TriClass x y v)
    (hψ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 1)
    (hs : selection (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) (D.w i₀) z A t
      x.1 y.1 v.1 ψ) :
    (Nat.card {u // MinusTriangle.glue (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      (J i j) (J j l) (J i l) K x y v u = ψ} : ZMod 2) = 0 := by
  have ht := finite_selected Δ i₀ hij hjl hil hp hp' hJij hJjl hJil hfred hindex hK G he hcharts
    hz hpos (A := A) (t := t) hrigid
  obtain ⟨hd₁, hd₂, hd₃⟩ := hfin
  set P := selection (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) (D.w i₀) z A t
  have : Finite (MinusTriangle.SelectedConfigurations (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) (J i j) (J j l) (J i l) K P x y v) := by
    have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
    have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
    have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
    infer_instance
  have hw' : (∀ k, D.w i₀ ∉ (range ∘ D.curve i) k) ∧ (∀ k, D.w i₀ ∉ (range ∘ D.curve j) k) ∧
      ∀ k, D.w i₀ ∉ (range ∘ D.curve l) k :=
    ⟨D.notMem_circle (D.w_notMem_familySet i₀) i, D.notMem_circle (D.w_notMem_familySet i₀) j,
      D.notMem_circle (D.w_notMem_familySet i₀) l⟩
  have hz' : (∀ k, z ∉ (range ∘ D.curve i) k) ∧ (∀ k, z ∉ (range ∘ D.curve j) k) ∧
      ∀ k, z ∉ (range ∘ D.curve l) k :=
    ⟨D.notMem_circle hz i, D.notMem_circle hz j, D.notMem_circle hz l⟩
  have : Finite {u // MinusTriangle.glue (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) (J i j) (J j l) (J i l) K x y v u = ψ} := by
    refine finite_coe_iff.2 ((finite_range (MinusTriangle.forgetSelection (P := P) (x := x)
      (y := y) (v := v))).subset ?_)
    rintro ((⟨x', o, u⟩ | ⟨y', o, u⟩) | ⟨v', u, o⟩) (hg : _ = ψ)
    · exact ⟨.inl (.inl ⟨x', o, u, (selection_spliceFirst hw' hz'
        (hfirst x x' o.1.1) u.1.1).1 ((congrArg (P x.1 y.1 v.1) hg).mpr hs)⟩), rfl⟩
    · exact ⟨.inl (.inr ⟨y', o, u, (selection_spliceSecond hw' hz'
        (htheta y y' o.1.1) u.1.1).1 ((congrArg (P x.1 y.1 v.1) hg).mpr hs)⟩), rfl⟩
    · exact ⟨.inr ⟨v', ⟨u, (selection_spliceThird hw' hz'
        (hlevel v' v o.1.1) u.1.1).1 ((congrArg (P x.1 y.1 v.1) hg).mpr hs)⟩, o⟩, rfl⟩
  obtain ⟨-, T, -, hfam⟩ := id hK
  obtain ⟨m, hm, -⟩ := existsUnique_isTriangleMultiplicity hw'.1 hw'.2.1 hw'.2.2 ψ
  have hb : ∀ (m' : Fin D.k) k, IsTriangleMultiplicity (D.w m') ψ k → k ≤ (m.toNat : ℤ) :=
    fun m' k hk => by
      rw [Subsingleton.elim m' i₀] at hk
      exact ((existsUnique_isTriangleMultiplicity hw'.1 hw'.2.1 hw'.2.2 ψ).unique hk hm).trans_le
        (Int.self_le_toNat m)
  obtain ⟨E, hE⟩ := Δ.exists_energy_bound_class hij hjl hil hJij.path hJjl.path hJil.path hfam G ψ
  exact @MultiAnalyticData.natCast_card_glue_eq_zero n _ Δ i j l p _ hij hjl hil hp hp' J hJij
    hJjl hJil hfred hindex K hK W _ _ _ e he x y v ψ hψ this
    fun u hu => hcharts x y v (fun _ => ψ) u m.toNat E hu (fun _ => ⟨1, le_rfl, hψ⟩) (fun _ => hb)
      fun k => hE (u k) (hu k)

include hij hjl hil hp hp' hJij hJjl hJil hfred hindex hK he hcharts hz hpos hrigid hfirst hlevel
  htheta hfin in
/-- **The counts of one level at regular data.** -/
theorem hasCounts_of_regular {θ : D.Generator j l}
    (hcycle : minusDifferential (range ∘ D.curve j) (range ∘ D.curve l)
      (fun _ : Fin 1 => D.w i₀) (J j l) (Finsupp.single θ 1) = 0) :
    HasCounts (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) (D.w i₀) z A t
      (J i j) (J j l) (J i l) K θ where
  level_first := hfirst
  level := hlevel
  level_theta := htheta
  finite_discs := hfin
  nonneg_discs := ⟨nonneg_discs_of_path Δ i₀ hij hJij.path,
    nonneg_discs_of_path Δ i₀ hjl hJjl.path, nonneg_discs_of_path Δ i₀ hil hJil.path⟩
  finite_triangles := finite_selected Δ i₀ hij hjl hil hp hp' hJij hJjl hJil hfred hindex hK G he
    hcharts hz hpos hrigid
  nonneg _ _ _ u m hm := nonneg_selected Δ i₀ hK hz ⟨u.1.2, u.1.2.2⟩ m hm
  even := natCast_card_glue_eq_zero Δ i₀ hij hjl hil hp hp' hJij hJjl hJil hfred hindex hK G he
    hcharts hz hpos hrigid hfirst hlevel htheta hfin
  cycle := hcycle

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.LevelTriangles
