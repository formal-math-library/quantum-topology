import Canon.Lemmas.FloerAnalysis.SURG.WindingAdmissible
import Canon.Lemmas.FloerAnalysis.SURG.WindingSelection
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.KnotFloer.SurgeryFormula.TriangleDegrees
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.KnotFloer.SurgeryFormula.WindingLargeMap

/-!
# The degree of the selected triangles

Two selected classes of triangles from a generator of the winding diagram through the
distinguished point have no jump across the wound longitude outside the band.  A periodic class
of the winding family and the cores makes their jumps across the translates equal, and keeps index
and multiplicity at `w`; so a grading of the knot's diagram gives both one degree.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame.selected_degree_eq`: the degree.
* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame.exists_classDegree`: it grades the
  classes of discs. -/

noncomputable section

open scoped Manifold ContDiff Real

open Set Function HeegaardFloer Manifold3 KnotFloer
  FurtherProofs.DInvariant.KnotFloer.SurgeryFormula

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery _root_.FloerAnalysis.Surgery.WindingFrame

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {Hb H : Fin d → ℝ → ℝ} {a b : ℕ} {t : ℤ}

/-- **One degree.**  Selected classes from the generator with `k` full turns over `σ` through the
distinguished point have one value of the grading at the third corner plus the index less twice
the multiplicity at `w`. -/
theorem selected_degree_eq
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H)
    {σ : Fin d → Circle} (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) {k : ℕ}
    (hk : k ≤ a + b) (ht : t = (k : ℤ) - a - baseTurns F.s₀ F.μ Hb σ)
    {x : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.winding a b))}
    (hx : x.1 = SymmetricProductSpace.mk fun j =>
      F.winding a b j (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j))
    {M : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) → ℤ}
    (hM : ∀ (v v' : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)))
      (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.core)) v.1 v'.1) (μ n : ℤ),
      IsMaslovIndex (range ∘ F.lower) (range ∘ F.core) φ μ →
        IsClassMultiplicity (range ∘ F.lower) (range ∘ F.core) F.wPoint φ n →
          μ - 2 * n = M v - M v')
    {v v' : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))}
    {ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.winding a b))
      (torus (range ∘ F.core)) x.1 (F.theta a b) v.1}
    {ψ' : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.winding a b))
      (torus (range ∘ F.core)) x.1 (F.theta a b) v'.1}
    (hs : F.levelSelection a b (F.coreGrading Hb) t x.1 (F.theta a b) v.1 ψ)
    (hs' : F.levelSelection a b (F.coreGrading Hb) t x.1 (F.theta a b) v'.1 ψ')
    {μ μ' : ℤ}
    (hμ : IsTriangleIndex (range ∘ F.lower) (range ∘ F.winding a b) (range ∘ F.core) ψ μ)
    (hμ' : IsTriangleIndex (range ∘ F.lower) (range ∘ F.winding a b) (range ∘ F.core) ψ' μ')
    {m m' : ℤ} (hm : IsTriangleMultiplicity F.wPoint ψ m)
    (hm' : IsTriangleMultiplicity F.wPoint ψ' m') :
    M v + μ - 2 * m = M v' + μ' - 2 * m' := by
  classical
  obtain ⟨⟨hw₁, hw₂, hw₃⟩, -⟩ := points_notMem_circles (F := F) (a := a) (b := b)
  have hθ := F.theta_mem a b
  obtain ⟨f, hf⟩ := HS.exists_isTriangleMultiplicities ψ
  obtain ⟨f', hf'⟩ := HS.exists_isTriangleMultiplicities ψ'
  obtain ⟨n₁, n₂, hn₁, hn₂, hd⟩ := hs
  obtain ⟨n₁', n₂', hn₁', hn₂', hd'⟩ := hs'
  obtain ⟨-, -, hzero⟩ := selected_spec hW hσ hk hx v.2 hf hn₁ hn₂ (hd.trans (by rw [ht]))
  obtain ⟨-, -, hzero'⟩ := selected_spec hW hσ hk hx v'.2 hf' hn₁' hn₂' (hd'.trans (by rw [ht]))
  have e : f F.wPoint = m :=
    (existsUnique_isTriangleMultiplicity hw₁ hw₂ hw₃ ψ).unique (hf _ hw₁ hw₂ hw₃) hm
  have e' : f' F.wPoint = m' :=
    (existsUnique_isTriangleMultiplicity hw₁ hw₂ hw₃ ψ').unique (hf' _ hw₁ hw₂ hw₃) hm'
  obtain ⟨θ₁, hθ₁, hoff⟩ := F.exists_cutAngle a b
  have hcore := F.winding_notMem_core (a := a) (b := b) (Ioo_subset_Icc_self hθ₁)
  simp only [circleSet, mem_iUnion, not_exists] at hoff hcore
  choose s hs₁ hs₂ using fun j => HS.exists_angle_notMem_two F.isCurveFamily_lower
    (F.isCurveFamily_winding a b) F.isCurveFamily_core
    (Duality.crosses_symm (F.crosses_lower_winding a b)) (F.crosses_winding_core a b) j
  choose j hj using fun i => HS.exists_hasJump_second F.isCurveFamily_lower
    (F.isCurveFamily_winding a b) F.isCurveFamily_core hf (k := i) (hs₁ i) (hs₂ i)
  choose j' hj' using fun i => HS.exists_hasJump_second F.isCurveFamily_lower
    (F.isCurveFamily_winding a b) F.isCurveFamily_core hf' (k := i) (hs₁ i) (hs₂ i)
  set N : Fin d → ℤ := fun i => if i = F.μ then 0 else j i - j' i with hN
  -- a class with the jumps of the first one across every circle of the winding family
  obtain ⟨ψ'', f'', hμ'', hf'', hw'', hjump⟩ : ∃ (ψ'' : TriangleClass (torus (range ∘ F.lower))
      (torus (range ∘ F.winding a b)) (torus (range ∘ F.core)) x.1 (F.theta a b) v'.1)
      (f'' : S → ℤ),
      IsTriangleIndex (range ∘ F.lower) (range ∘ F.winding a b) (range ∘ F.core) ψ'' μ' ∧
      HS.IsTriangleMultiplicities F.lower (F.winding a b) F.core ψ'' f'' ∧
      f'' F.wPoint = m' ∧
      HasJump f'' (F.winding a b F.μ) θ₁ 0 ∧
      ∀ i, i ≠ F.μ → HasJump f'' (F.winding a b i) (s i) (j i) := by
    by_cases h0 : N = 0
    · refine ⟨ψ', f', hμ', hf', e', hzero' θ₁ (Ioo_subset_Icc_self hθ₁)
        (by simpa [circleSet] using hoff), fun i hi => ?_⟩
      have := congrFun h0 i
      simp only [hN, if_neg hi, Pi.zero_apply, sub_eq_zero] at this
      rw [this]
      exact hj' i
    obtain ⟨φ, g, hφ, hg, hgw, hgj⟩ :=
      F.exists_periodicClass (a := a) (b := b) hθ (n := N) (if_pos rfl)
    refine ⟨spliceSecond φ ψ', fun p => g p + f' p, ?_, fun p h₁ h₂ h₃ => ?_, ?_, ?_,
      fun i hi => ?_⟩
    · have := Polygon.isTriangleIndex_spliceSecond F.isCurveFamily_lower
        (F.isCurveFamily_winding a b) F.isCurveFamily_core (F.crosses_lower_winding a b)
        (F.crosses_winding_core a b) F.crosses_lower_core hφ hμ'
      rwa [zero_add] at this
    · refine isTriangleMultiplicity_spliceSecond h₁ h₂ h₃ ((hg p ?_ _).2 rfl) (hf' p h₁ h₂ h₃)
      simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
      exact ⟨h₂, h₃⟩
    · show g F.wPoint + f' F.wPoint = m'
      rw [hgw, e', zero_add]
    · have h := (hgj F.μ θ₁ hcore).add
        (hzero' θ₁ (Ioo_subset_Icc_self hθ₁) (by simpa [circleSet] using hoff))
      simp only [hN, if_pos rfl, add_zero] at h
      exact h
    · have h := (hgj i (s i) (hs₂ i)).add (hj' i)
      simp only [hN, if_neg hi, sub_add_cancel] at h
      exact h
  have := degree_eq_of_hasJump F.isCurveFamily_lower (F.isCurveFamily_winding a b)
    F.isCurveFamily_core (F.crosses_lower_winding a b) (F.crosses_winding_core a b)
    F.crosses_lower_core x.2.1 x.2.2 hθ.1 hθ.2 v.2.1 v.2.2 v'.2.1 v'.2.2 hw₁ hw₂ hw₃
    (g₀ := M v) (g := M v') (fun φ μ n h₁ h₂ => (hM v v' φ μ n h₁ h₂).symm) hμ hμ'' hf hf''
    fun i => ?_
  · rw [e, hw''] at this
    exact this.symm
  rcases eq_or_ne i F.μ with rfl | hi
  · exact ⟨θ₁, 0, hoff, hcore, hjump.1,
      hzero θ₁ (Ioo_subset_Icc_self hθ₁) (by simpa [circleSet] using hoff)⟩
  · exact ⟨s i, j i, hs₁ i, hs₂ i, hjump.2 i hi, hj i⟩

variable {L : Type*} {lab : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.winding a b)) → L} {l : L}
  (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
    (fun _ => id) F.map Hb H)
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

include hW E hE hM

/-- **The degree of a class.**  Where every generator of the class has a selected triangle class,
the degree of these classes grades the class relatively at `w`. -/
theorem exists_classDegree
    (hex : ∀ x : {x // lab x ∈ ({l} : Set L)},
      ∃ (v : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))) (ψ : _),
        F.levelSelection a b (F.coreGrading Hb) t x.1.1 (F.theta a b) v.1 ψ) :
    ∃ Mx : {x // lab x ∈ ({l} : Set L)} → ℤ,
      (∀ x (v : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))) ψ μ m,
        F.levelSelection a b (F.coreGrading Hb) t x.1.1 (F.theta a b) v.1 ψ →
        IsTriangleIndex (range ∘ F.lower) (range ∘ F.winding a b) (range ∘ F.core) ψ μ →
        IsTriangleMultiplicity F.wPoint ψ m → M v + μ - 2 * m = Mx x) ∧
      ∀ (x y : {x // lab x ∈ ({l} : Set L)})
        (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.winding a b)) x.1.1 y.1.1)
        (μ n : ℤ), IsMaslovIndex (range ∘ F.lower) (range ∘ F.winding a b) φ μ →
          IsClassMultiplicity (range ∘ F.lower) (range ∘ F.winding a b) F.wPoint φ n →
            μ - 2 * n = Mx x - Mx y := by
  obtain ⟨⟨hw₁, hw₂, hw₃⟩, hz₁, hz₂, hz₃⟩ := points_notMem_circles (F := F) (a := a) (b := b)
  choose v₀ ψ₀ hs₀ using hex
  choose μ₀ hμ₀ _ using fun x : {x // lab x ∈ ({l} : Set L)} =>
    Polygon.existsUnique_isTriangleIndex F.isCurveFamily_lower (F.isCurveFamily_winding a b)
      F.isCurveFamily_core (F.crosses_lower_winding a b) (F.crosses_winding_core a b)
      F.crosses_lower_core (ψ₀ x)
  choose m₀ hm₀ _ using fun x : {x // lab x ∈ ({l} : Set L)} =>
    existsUnique_isTriangleMultiplicity hw₁ hw₂ hw₃ (ψ₀ x)
  have hdeg : ∀ (x : {x // lab x ∈ ({l} : Set L)})
      (v : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))) ψ μ m,
      F.levelSelection a b (F.coreGrading Hb) t x.1.1 (F.theta a b) v.1 ψ →
      IsTriangleIndex (range ∘ F.lower) (range ∘ F.winding a b) (range ∘ F.core) ψ μ →
      IsTriangleMultiplicity F.wPoint ψ m →
      M v + μ - 2 * m = M (v₀ x) + μ₀ x - 2 * m₀ x := by
    intro x v ψ μ m hs hμ hm
    obtain ⟨σ, k, hσ, -, hk, ht, hx⟩ := hE (E.symm x)
    rw [E.apply_symm_apply] at hx
    exact selected_degree_eq hW hσ hk ht hx hM hs (hs₀ x) hμ (hμ₀ x) hm (hm₀ x)
  refine ⟨fun x => M (v₀ x) + μ₀ x - 2 * m₀ x, hdeg, fun x y φ μ n hμ hn => ?_⟩
  obtain ⟨nz, hnz, -⟩ := existsUnique_isTriangleMultiplicity hz₁ hz₂ hz₃ (ψ₀ y)
  have hnφ : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ F.lower)
      (range ∘ F.winding a b) F.zPoint φ n :=
    (F.hasClassMultiplicity_wPoint_iff a b (x := x.1) (y := y.1) φ n).1 hn
  have hsel : F.levelSelection a b (F.coreGrading Hb) t x.1.1 (F.theta a b) (v₀ y).1
      (spliceFirst φ (ψ₀ y)) := by
    refine (LevelTriangles.selection_iff ⟨hw₁, hw₂, hw₃⟩ ⟨hz₁, hz₂, hz₃⟩
      (isTriangleMultiplicity_spliceFirst hw₁ hw₂ hw₃ hn (hm₀ y))
      (isTriangleMultiplicity_spliceFirst hz₁ hz₂ hz₃ hnφ hnz)).2 ?_
    rw [add_sub_add_left_eq_sub]
    exact (LevelTriangles.selection_iff ⟨hw₁, hw₂, hw₃⟩ ⟨hz₁, hz₂, hz₃⟩ (hm₀ y) hnz).1 (hs₀ y)
  have := hdeg x (v₀ y) _ _ _ hsel (Polygon.isTriangleIndex_spliceFirst F.isCurveFamily_lower
    (F.isCurveFamily_winding a b) F.isCurveFamily_core (F.crosses_lower_winding a b)
    (F.crosses_winding_core a b) F.crosses_lower_core hμ (hμ₀ y))
    (isTriangleMultiplicity_spliceFirst hw₁ hw₂ hw₃ hn (hm₀ y))
  dsimp only
  omega

end FurtherProofs.DInvariant.FloerAnalysis.Surgery.WindingFrame
