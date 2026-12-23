import Canon.Lemmas.FloerTheory.InfinityLarge.Field.Proofs.SelectedLeibniz
import Canon.Lemmas.FloerTheory.InfinityLarge.Field.TriangularMap
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.LensSpace.Integral.Proofs.WindingTriangular
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.KnotFloer.SurgeryFormula.Proofs.WindingDegree

/-!
# The middle classes at `U = 1` over a field

On a middle class of a winding diagram the signed selected triangles of each multiplicity at `w`
commute with the signed discs, have one degree, none below the hook, and on the hook one triangle
beside each generator and steps elsewhere.  So over any field they give at `U = 1` a bijection of
the folded complexes: a middle class has as many towers as the knot's manifold (Ozsváth and Szabó,
*Holomorphic disks and knot invariants*, Theorem 4.4, with signs).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityLarge.exists_bijective_signed_middle_class`: the
  bijection.
* `FurtherProofs.DInvariant.FloerTheory.InfinityLarge.finrank_signed_middle_class`: the folded
  homologies agree.
-/

noncomputable section

open scoped Manifold ContDiff Real ENNReal

open Set Function Module HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.GradedTower

open FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame
  FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame

open FarFloer.ContactIndependence (TriangleOrientation)

namespace FurtherProofs.DInvariant.FloerTheory.InfinityLarge

open _root_.FloerTheory _root_.FloerTheory.InfinityLarge

open FurtherProofs.DInvariant

/-- Signed counts of discs are graded by a function that grades all classes. -/
theorem isGradedBy_cast_signedDiscs {N : ℕ} {D : MultiDiagram N} {i j : Fin N}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (os : CoherentOrientation 𝒥 (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)))
    (P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) (q : D.Surface)
    (k : Type*) [Field k] {G : Type*} {ι : G → D.Generator i j} {M : G → ℤ}
    (hnn : ∀ (x y : D.Generator i j) (t : MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk
      (range ∘ D.curve i) (range ∘ D.curve j) P x.1 y.1) n,
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i) (range ∘ D.curve j) q
        t.1.1 n → 0 ≤ n)
    (hM : ∀ (x y : G) (φ : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (ι x).1 (ι y).1) (μ n : ℤ),
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ μ →
        IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) q φ n → μ - 2 * n = M x - M y) :
    IsGradedBy (fun x y n => (TriangleLevels.signedDiscs os P q (ι x) (ι y) n : k)) M := by
  refine ⟨fun x y n hn => ?_, fun x y n hne => ?_⟩
  · rw [show TriangleLevels.signedDiscs os P q (ι x) (ι y) n = 0 from
      DiscLevels.weightCount_of_neg (fun x y t n => hnn x y t n) _ _ hn, Int.cast_zero]
  · have hd : TriangleLevels.signedDiscs os P q (ι x) (ι y) n ≠ 0 := fun h => hne (by simp [h])
    obtain ⟨t⟩ := DiscLevels.nonempty_of_weightCount_ne_zero hd
    have := hM x y t.1.1.1 1 n t.1.1.2 t.2
    omega

/-- Casting integral counts to a field respects their composites. -/
theorem convolve_cast {k : Type*} [Field k] {G G' G'' : Type*} [Finite G'] (c : G → G' → ℤ → ℤ)
    (d : G' → G'' → ℤ → ℤ) (x : G) (z : G'') (n : ℤ) :
    FlavourLevels.convolve (fun a b n => (c a b n : k)) (fun a b n => (d a b n : k)) x z n =
      ((FlavourLevels.convolve c d x z n : ℤ) : k) := by
  have := Fintype.ofFinite G'
  simp [FlavourLevels.convolve, finsum_eq_sum_of_fintype]

/-- Composites with counts that stay in a part of the middle generators are those over the part. -/
theorem convolve_cast_subtype {k : Type*} [Field k] {G G' G'' : Type*} [Finite G'] {P : G' → Prop}
    {c : G → G' → ℤ → ℤ} {d : G' → G'' → ℤ → ℤ} {x : G} {z : G''} {n : ℤ}
    (hP : ∀ y i, c x y i ≠ 0 → P y) :
    FlavourLevels.convolve (fun a (b : {y // P y}) n => (c a b.1 n : k))
        (fun (b : {y // P y}) w n => (d b.1 w n : k)) x z n =
      ((FlavourLevels.convolve c d x z n : ℤ) : k) := by
  classical
  have := Fintype.ofFinite G'
  simp only [FlavourLevels.convolve, finsum_eq_sum_of_fintype, Int.cast_sum, Int.cast_mul]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter P)) fun y _ hy =>
    Finset.sum_eq_zero fun i _ => ?_]
  · exact (Finset.sum_subtype (p := P) (Finset.univ.filter P) (fun y => by simp)
      fun y => ∑ i ∈ Finset.Icc 0 n, (c x y i : k) * (d y z (n - i) : k)).symm
  · by_contra h
    exact hy (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hP y i fun e => h (by simp [e])⟩)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {Hb H : Fin d → ℝ → ℝ} {a b : ℕ} {t : ℤ}
  (Δ : MultiAnalyticData (F.tripleW a b)) (hz : F.zPoint ∈ Δ.marked)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin 3 → Fin 3 → ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  (hJ01 : Δ.IsRegularPath p 0 1 (by decide) (J 0 1))
  (hJ12 : Δ.IsRegularPath p 1 2 (by decide) (J 1 2))
  (hJ02 : Δ.IsRegularPath p 0 2 (by decide) (J 0 2))
  {K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  (hK : Δ.IsRegularFamily p J 0 1 2 K)
  {oab : CoherentOrientation {P : (F.tripleW a b).PathOn |
      (Δ.pairData 0 1 (show (0 : Fin 3) ≠ 1 by decide)).IsPath P}
    (torus (range ∘ (F.tripleW a b).curve 0)) (torus (range ∘ (F.tripleW a b).curve 1))}
  {obc : CoherentOrientation {P : (F.tripleW a b).PathOn |
      (Δ.pairData 1 2 (show (1 : Fin 3) ≠ 2 by decide)).IsPath P}
    (torus (range ∘ (F.tripleW a b).curve 1)) (torus (range ∘ (F.tripleW a b).curve 2))}
  {oac : CoherentOrientation {P : (F.tripleW a b).PathOn |
      (Δ.pairData 0 2 (show (0 : Fin 3) ≠ 2 by decide)).IsPath P}
    (torus (range ∘ (F.tripleW a b).curve 0)) (torus (range ∘ (F.tripleW a b).curve 2))}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin (F.tripleW a b).d → ℂ)
    (SymmetricProductSpace (F.tripleW a b).Surface (F.tripleW a b).d))}
  {G : Set ((F.tripleW a b).Generator 0 1)}
  (o : TriangleOrientation oab obc oac (J 0 1) (J 1 2) (J 0 2) 𝒦 G) (hK𝒦 : K ∈ 𝒦)
  (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
    (fun _ => id) F.map Hb H)
  (hcnt : F.HasMinusCounts a b (F.coreGrading Hb) t (J 0 1) (J 1 2) (J 0 2) K
    (F.thetaGenerator a b))
  (hθ : ∀ (y : (F.tripleW a b).Generator 1 2) n,
    TriangleLevels.signedDiscs obc (J 1 2) F.wPoint (F.thetaGenerator a b) y n = 0)
  (hnull : ∀ f : S → ℤ, IsPeriodicDomain univ (circleSet F.lower)
    (circleSet (F.winding a b)) (range (F.tripleZ a b).w) f →
      ∀ q ∉ circleSet F.lower ∪ circleSet (F.winding a b), f q = 0)
  (hone : ∀ (r : ℝ) (hr : |r| ≤ 1 / 4) (hr0 : r ≠ 0) (σ : Fin d → Circle) (k : ℕ),
    IsCrossingTuple (range ∘ F.lower) F.core σ → k ≤ a + b →
    ((r = -(1 / 4) ∧ a ≤ k) ∨ (r = 1 / 4 ∧ k ≤ a)) →
    ∀ (x : (F.tripleAt a b hr hr0).Generator 0 1) (y : (F.tripleAt a b hr hr0).Generator 1 2)
      (v : (F.tripleAt a b hr hr0).Generator 0 2),
      x.1 = SymmetricProductSpace.mk (fun j =>
        F.winding a b j (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j)) →
      y.1 = F.theta a b → v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) →
      (trianglesVanishingAt (F.tripleAt a b hr hr0) 0 1 2 K x.1 y.1 v.1
        (F.diagTestPoints a b σ k hr hr0)).ncard = 1)
  {Q K' : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  (hfar : HS.IsFarData F.lower F.core Q K' circ lo hi ch q) (hHK : Disjoint F.halfBands K')
  (hwQ : F.band F.μ (F.s₀, -(3 / 4)) ∈ Q) (hzQ : F.band F.μ (F.s₀, 3 / 4) ∈ Q)
  (hadm : IsAdmissibleDiagram univ F.lower F.core {F.band F.μ (F.s₀, -(3 / 4))} ∧
    IsAdmissibleDiagram univ F.lower F.core {F.band F.μ (F.s₀, 3 / 4)})
  {L : Type*} {lab : (F.tripleW a b).Generator 0 1 → L} {l : L}
  (hlab : ∀ x y, Nonempty (WhitneyClass (torus (range ∘ F.lower))
    (torus (range ∘ F.winding a b)) x.1 y.1) → lab y = lab x)
  (E : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) ≃ {x // lab x ∈ ({l} : Set L)})
  (hE : ∀ v, ∃ (σ : Fin d → Circle) (k : ℕ), IsCrossingTuple (range ∘ F.lower) F.core σ ∧
    v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) ∧ k ≤ a + b ∧
    t = (k : ℤ) - a - baseTurns F.s₀ F.μ Hb σ ∧
    (E v).1.1 = SymmetricProductSpace.mk fun j => F.winding a b j
      (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j))
  {M : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) → ℤ}
  (hM : ∀ (v v' : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)))
    (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.core)) v.1 v'.1) (μ n : ℤ),
    IsMaslovIndex (range ∘ F.lower) (range ∘ F.core) φ μ →
      IsClassMultiplicity (range ∘ F.lower) (range ∘ F.core) F.wPoint φ n →
        μ - 2 * n = M v - M v')
  (k : Type*) [Field k]

include Δ hz hp hp' hJ01 hJ12 hJ02 hK o hK𝒦 hW hcnt hθ hnull hone hfar hHK hwQ hzQ hadm hlab E hE hM

/-- **A middle class at `U = 1` over a field**: a bijection that carries the signed folded
differential of the class to that of the diagram of the knot's manifold. -/
theorem exists_bijective_signed_middle_class :
    ∃ g : ({x // lab x ∈ ({l} : Set L)} →₀ k) →ₗ[k]
        (↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) →₀ k), Bijective g ∧
      g ∘ₗ foldedDifferential (fun (x y : {x // lab x ∈ ({l} : Set L)}) n =>
          (TriangleLevels.signedDiscs oab (J 0 1) F.wPoint x.1 y.1 n : k)) =
        foldedDifferential (fun (v v' : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))) n =>
          (TriangleLevels.signedDiscs oac (J 0 2) F.wPoint v v' n : k)) ∘ₗ g := by
  classical
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  obtain ⟨hw, hz'⟩ := points_notMem_circles (F := F) (a := a) (b := b)
  obtain ⟨-, T, -, hfam⟩ := id hK
  have : Finite ((F.tripleW a b).Generator 0 1) := ((F.tripleW a b).pair 0 1 h01).finite_generator
  have : Finite ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) :=
    ((F.tripleW a b).pair 0 2 h02).finite_generator
  have := Fintype.ofFinite ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))
  have := Fintype.ofFinite ((F.tripleW a b).Generator 0 1)
  have : Fintype {x // lab x ∈ ({l} : Set L)} := Fintype.ofEquiv _ E
  let Sel := F.levelSelection a b (F.coreGrading Hb) t
  let f₀ : (F.tripleW a b).Generator 0 1 →
      ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) → ℤ → ℤ := fun x v n =>
    selectedSignedTriangles o Sel K F.wPoint x (F.thetaGenerator a b) v n
  let hk := fun v : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) =>
    (((F.coreGrading Hb v.1 - t).toNat : ℕ) : ℤ)
  -- a count that is not zero has a selected triangle
  have hsel : ∀ (x : (F.tripleW a b).Generator 0 1)
      (v : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))) (n : ℤ), f₀ x v n ≠ 0 →
      ∃ u : MinusTriangle.SelectedTriangles (range ∘ F.lower)
      (range ∘ F.winding a b) (range ∘ F.core) K Sel x.1 (F.theta a b) v.1,
      IsTriangleMultiplicity F.wPoint u.1.1.1 n := fun x v n hn =>
    exists_of_selectedWeightCount_ne_zero hn
  -- those of the hook are those of the column and of the row
  have hcard : ∀ x v, Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ F.lower)
        (range ∘ F.winding a b) (range ∘ F.core) K Sel x.1 (F.theta a b) v.1 //
          IsTriangleMultiplicity F.wPoint u.1.1.1 (hk v)} =
      if F.coreGrading Hb v.1 ≤ t then
        Nat.card ((F.tripleW a b).TrianglePoints
          (F.columnSelection a b (fun v => F.coreGrading Hb v.1) t) 0
          ((F.tripleW a b).ModuliPoints K) x (F.thetaGenerator a b) v)
      else Nat.card ((F.tripleZ a b).TrianglePoints
          (F.rowSelection a b (fun v => F.coreGrading Hb v.1) t) 0
          ((F.tripleW a b).ModuliPoints K) x (F.thetaGenerator a b) v) := fun x v => by
    split_ifs with hle
    · rw [show hk v = 0 from congrArg Nat.cast
        (Int.toNat_of_nonpos (show F.coreGrading Hb v.1 - t ≤ 0 by omega))]
      exact natCard_selected_eq_column (A := F.coreGrading Hb) (θ := F.thetaGenerator a b) x v
    · rw [show hk v = F.coreGrading Hb v.1 - t from Int.toNat_of_nonneg (by omega)]
      exact natCard_selected_eq_row (A := F.coreGrading Hb) (θ := F.thetaGenerator a b) x v
  -- beside each generator a unit
  have hdiag : ∀ x : {x // lab x ∈ ({l} : Set L)},
      IsUnit (f₀ x.1 (E.symm x) (hk (E.symm x))) := fun x => by
    obtain ⟨hs, ⟨u⟩⟩ := Nat.card_eq_one_iff_unique.1 ((hcard x.1 (E.symm x)).trans
      (FarFloer.LensSpace.natCard_selected_diag E hE Δ hfam hW hz hnull hone x))
    have : Unique {u : MinusTriangle.SelectedTriangles (range ∘ F.lower)
        (range ∘ F.winding a b) (range ∘ F.core) K Sel x.1.1 (F.theta a b) (E.symm x).1 //
          IsTriangleMultiplicity F.wPoint u.1.1.1 (hk (E.symm x))} := uniqueOfSubsingleton u
    show IsUnit (∑ᶠ w : {u : MinusTriangle.SelectedTriangles (range ∘ F.lower)
        (range ∘ F.winding a b) (range ∘ F.core) K Sel x.1.1 (F.theta a b) (E.symm x).1 //
          IsTriangleMultiplicity F.wPoint u.1.1.1 (hk (E.symm x))},
      o.triangleSign (x := x.1) (y := F.thetaGenerator a b) (v := E.symm x) K w.1.1.1.1 w.1.1.2.1)
    rw [finsum_unique]
    exact Int.isUnit_iff.2 (FarFloer.Signs.triangleSign_eq_one_or o
      (FarFloer.Signs.exists_hasTriangleSign_of_isRegularFamily Δ h01 h12 h02 hp hp'
        hJ01 hJ12 hJ02 hK o hK𝒦
        (x := x.1) (y := F.thetaGenerator a b) (v := E.symm x)
        (default : {u : MinusTriangle.SelectedTriangles (range ∘ F.lower)
          (range ∘ F.winding a b) (range ∘ F.core) K Sel x.1.1 (F.theta a b) (E.symm x).1 //
            IsTriangleMultiplicity F.wPoint u.1.1.1 (hk (E.symm x))}).1.1.1.2
        (default : {u : MinusTriangle.SelectedTriangles (range ∘ F.lower)
          (range ∘ F.winding a b) (range ∘ F.core) K Sel x.1.1 (F.theta a b) (E.symm x).1 //
            IsTriangleMultiplicity F.wPoint u.1.1.1 (hk (E.symm x))}).1.1.2.2))
  have hex : ∀ x : {x // lab x ∈ ({l} : Set L)},
      ∃ (v : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))) (ψ : _),
        F.levelSelection a b (F.coreGrading Hb) t x.1.1 (F.theta a b) v.1 ψ := fun x => by
    obtain ⟨u, -⟩ := hsel x.1 _ _ (hdiag x).ne_zero
    exact ⟨_, _, u.2⟩
  obtain ⟨Mx, hdeg, hrel⟩ := exists_classDegree hW E hE hM hex
  refine exists_bijective_folded_of_triangular (MX := Mx) (M := M)
    (isGradedBy_cast_signedDiscs oab (J 0 1) F.wPoint k hcnt.nonneg_discs.1 hrel)
    (isGradedBy_cast_signedDiscs oac (J 0 2) F.wPoint k (ι := id) hcnt.nonneg_discs.2.2 hM)
    (fun x v n => (f₀ x.1 v n : k)) hk (c₀ := 0) (fun x v n hn => ?_) (fun x v n hn => ?_)
    (fun x v n hn => ?_) (fun x v n => ?_) E.symm (fun x => ?_)
    (fun x y => F.JoinsBelow Hb a b t (E.symm x) (E.symm y) ∨
      F.JoinsAbove Hb a b t (E.symm x) (E.symm y)) (fun x y hxy hne => ?_)
    (FarFloer.LensSpace.not_transGen_joins E hfar hHK hwQ hzQ hadm)
  · -- none at a negative multiplicity
    by_contra h
    obtain ⟨u, hu⟩ := hsel x.1 v n fun e => h (by simp [e])
    exact absurd (hcnt.nonneg x.1 (F.thetaGenerator a b) v u n (Or.inl hu)) (not_le.2 hn)
  · -- none below the hook
    obtain ⟨u, hu⟩ := hsel x.1 v n fun e => hn (by simp [e])
    obtain ⟨m, nz, hm, hnz, he⟩ := u.2
    obtain rfl := (existsUnique_isTriangleMultiplicity hw.1 hw.2.1 hw.2.2 _).unique hm hu
    have := hcnt.nonneg x.1 (F.thetaGenerator a b) v u m (Or.inl hu)
    have := hcnt.nonneg x.1 (F.thetaGenerator a b) v u nz (Or.inr hnz)
    simp only [hk]
    omega
  · -- one degree
    obtain ⟨u, hu⟩ := hsel x.1 v n fun e => hn (by simp [e])
    have := hdeg x v u.1.1.1 0 n u.2 u.1.1.2 hu
    omega
  · -- a chain map
    have h := convolve_selectedSignedTriangles_comm Δ h01 h12 h02 hp hp' hJ01 hJ12 hJ02 hK rfl
      ⟨0, one_pos⟩ o hK𝒦 Sel (hcnt.selectedEnds hw hz' F.isCurveFamily_lower
        (F.isCurveFamily_winding a b) F.isCurveFamily_core (F.crosses_lower_winding a b)
        (F.crosses_winding_core a b) F.crosses_lower_core) hθ x.1 v n
    refine (convolve_cast_subtype (P := fun y => lab y ∈ ({l} : Set L))
      (c := fun (a : {x // lab x ∈ ({l} : Set L)}) => TriangleLevels.signedDiscs oab (J 0 1)
        F.wPoint a.1) (d := f₀) (x := x) fun y i hne => ?_).trans ?_
    · obtain ⟨w⟩ := DiscLevels.nonempty_of_weightCount_ne_zero hne
      exact (hlab x.1 y ⟨w.1.1.1⟩).trans x.2
    · exact (congrArg (Int.cast : ℤ → k) h).trans (convolve_cast
        (fun (a : {x // lab x ∈ ({l} : Set L)}) => f₀ a.1)
        (TriangleLevels.signedDiscs oac (J 0 2) F.wPoint) x v n).symm
  · exact ((hdiag x).map (Int.castRingHom k)).ne_zero
  · -- steps
    obtain ⟨u, hu⟩ := hsel x.1 (E.symm y) (hk (E.symm y)) fun e => hne (by simp [e])
    refine FarFloer.LensSpace.joins_of_nonempty_selected E hE Δ hfam hW hxy ?_
    have hpos : 0 < Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ F.lower)
        (range ∘ F.winding a b) (range ∘ F.core) K Sel x.1.1 (F.theta a b) (E.symm y).1 //
          IsTriangleMultiplicity F.wPoint u.1.1.1 (hk (E.symm y))} := by
      have : Nonempty {u : MinusTriangle.SelectedTriangles (range ∘ F.lower)
          (range ∘ F.winding a b) (range ∘ F.core) K Sel x.1.1 (F.theta a b) (E.symm y).1 //
            IsTriangleMultiplicity F.wPoint u.1.1.1 (hk (E.symm y))} := ⟨⟨u, hu⟩⟩
      have : Finite (MinusTriangle.SelectedTriangles (range ∘ F.lower) (range ∘ F.winding a b)
          (range ∘ F.core) K Sel x.1.1 (F.theta a b) (E.symm y).1) :=
        hcnt.finite_triangles x.1 (F.thetaGenerator a b) (E.symm y)
      exact Nat.card_pos
    rw [hcard] at hpos
    split_ifs at hpos ⊢
    exacts [(Nat.card_pos_iff.1 hpos).1, (Nat.card_pos_iff.1 hpos).1]

/-- **The folded homology of a middle class over a field** is that of the knot's manifold: the
kernels have one dimension and so have the ranges. -/
theorem finrank_signed_middle_class :
    finrank k (LinearMap.range (foldedDifferential fun (x y : {x // lab x ∈ ({l} : Set L)}) n =>
        (TriangleLevels.signedDiscs oab (J 0 1) F.wPoint x.1 y.1 n : k))) =
      finrank k (LinearMap.range (foldedDifferential
        fun (v v' : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))) n =>
          (TriangleLevels.signedDiscs oac (J 0 2) F.wPoint v v' n : k))) ∧
    finrank k (LinearMap.ker (foldedDifferential fun (x y : {x // lab x ∈ ({l} : Set L)}) n =>
        (TriangleLevels.signedDiscs oab (J 0 1) F.wPoint x.1 y.1 n : k))) =
      finrank k (LinearMap.ker (foldedDifferential
        fun (v v' : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))) n =>
          (TriangleLevels.signedDiscs oac (J 0 2) F.wPoint v v' n : k))) := by
  have : Finite ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) :=
    ((F.tripleW a b).pair 0 2 (by decide)).finite_generator
  have := Fintype.ofFinite ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))
  have : Fintype {x // lab x ∈ ({l} : Set L)} := Fintype.ofEquiv _ E
  obtain ⟨g, hg, hgd⟩ := exists_bijective_signed_middle_class Δ hz hp hp' hJ01 hJ12 hJ02 hK o hK𝒦
    hW hcnt hθ hnull hone hfar hHK hwQ hzQ hadm hlab E hE hM k
  exact finrank_folded_eq_of_bijective hg hgd

end FurtherProofs.DInvariant.FloerTheory.InfinityLarge

end
