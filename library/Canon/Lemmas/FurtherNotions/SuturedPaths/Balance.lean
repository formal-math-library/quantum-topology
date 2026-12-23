/-
The signs of continuation balance on a based diagram.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.Continuation.ConstantDisc
import Canon.Lemmas.FloerApplications.Based.CONT.Continuation.ConstantMember
import Canon.Lemmas.FloerApplications.Based.CONT.Continuation.Ends
import Canon.Lemmas.FloerApplications.Based.CONT.Continuation.Finiteness
import Canon.Lemmas.FloerApplications.Based.CONT.RegularFamily
import Canon.Lemmas.FloerAnalysis.GLUB.OrientedEnds
import Canon.Lemmas.FurtherNotions.SuturedPaths.SignedMembers

/-!
# Balanced signs on a based diagram

Let a family of paths of the data of an admissible based diagram join two paths that are regular
for the hat complex and be regular at its solutions that are not constant, in the classes that
avoid the basepoints.  Then the orbits of index one of both paths and the solutions of index zero
are finite in number, the latter have the sign `1` or `-1`, and over every class the signed broken
pairs of the two kinds have the same sum, for every coherent system of orientations (Ozsváth and
Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, p.52).

## Main results

* `FurtherNotions.SuturedPaths.RegularJoining.finite_hatOrbit_left`, `finite_hatOrbit_right`,
  `finite_hatMember`: finiteness.
* `FurtherNotions.SuturedPaths.RegularJoining.memberSign_eq_one_or`: the signs of the solutions.
* `FurtherNotions.SuturedPaths.RegularJoining.finsum_pairs_eq`: the balance.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.TR
open FloerAnalysis.GLUB (stripCurve IsSplicedAt)
open FarFloer FarFloer.Based FarFloer.Signs

noncomputable section

namespace FurtherNotions.SuturedPaths

variable {D : BasedDiagram}

/-- The classes of Whitney discs between two generators. -/
private abbrev Cls (x y : D.Generator) : Type :=
  WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    (x : SymmetricProductSpace D.Surface D.d) (y : SymmetricProductSpace D.Surface D.d)

/-- The classes of a given index that avoid the basepoints. -/
abbrev Avoids {x y : D.Generator} (μ : ℤ)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) (y : SymmetricProductSpace D.Surface D.d)) : Prop :=
  IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ

/-- The orbits of discs of `J` from `x` to `y` of index one that avoid the basepoints. -/
abbrev HatOrbit
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (x y : D.Generator) : Type :=
  Σ φ : {φ : Cls x y // Avoids 1 φ},
    ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ.1)

/-- The solutions of a family from `x` to `y` of index zero that avoid the basepoints. -/
abbrev HatMember
    (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (x y : D.Generator) : Type :=
  Σ φ : {φ : Cls x y // Avoids 0 φ},
    ↥(discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ.1)

/-- Juxtaposed classes that avoid the basepoints avoid them, and their indices add. -/
theorem avoids_juxtapose {x y z : D.Generator} {μ ν : ℤ} {φ : Cls x y} {ψ : Cls y z}
    (hφ : Avoids μ φ) (hψ : Avoids ν ψ) : Avoids (μ + ν) (juxtapose φ ψ) :=
  ⟨((isWFree_juxtapose_iff (fun i => D.w_notMem i) x.2 y.2 z.2 φ ψ).1 hφ.1).2 hψ.1,
    (isMaslovIndex_juxtapose D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2 y.2 z.2
      hφ.2 hψ.2 _).2 rfl⟩

/-- Finitely many classes with finitely many points each have finitely many points. -/
theorem finite_sigma_of_classes {ι α : Type*} {Q : ι → Prop} {N : ι → Set α}
    (hcls : {i | Q i ∧ (N i).Nonempty}.Finite) (hpts : ∀ i, Q i → (N i).Finite) :
    Finite (Σ i : {i // Q i}, N i.1) := by
  have := hcls.to_subtype
  have (i : {i | Q i ∧ (N i).Nonempty}) : Finite (N i.1) := (hpts i.1 i.2.1).to_subtype
  refine Finite.of_injective (β := Σ i : {i | Q i ∧ (N i).Nonempty}, N i.1)
    (fun t => ⟨⟨t.1.1, t.1.2, t.2.1, t.2.2⟩, t.2⟩) ?_
  rintro ⟨⟨i, hi⟩, a⟩ ⟨⟨j, hj⟩, b⟩ h
  cases h
  rfl

/-- The sign of a disc is `1`, `-1` or `0`. -/
theorem diskSign_eq_one_or_or_zero
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (o : CoherentOrientation 𝒥 (Based.TR.lowerTorus D) (Based.TR.upperTorus D))
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    {a b : D.Generator} (φ : Cls a b)
    (O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) :
    o.diskSign (x := a) (y := b) J φ O = 1 ∨ o.diskSign (x := a) (y := b) J φ O = -1 ∨
      o.diskSign (x := a) (y := b) J φ O = 0 := by
  unfold CoherentOrientation.diskSign
  split_ifs <;> simp

/-- A half line with a direction has a direction other than zero. -/
theorem ne_zero_of_eventually_isDirectedAt {M : Type*} [TopologicalSpace M]
    {C : Set (Set M × (M → ℝ))} (hC : GLUB.IsOrientingFamily C) {γ : ℝ → M} {σ : ℤ}
    (h : ∀ᶠ s in atTop, GLUB.IsDirectedAt C γ σ s) : σ ≠ 0 := by
  rintro rfl
  obtain ⟨s, hs⟩ := h.exists
  obtain ⟨c, hc, hsc⟩ := hC.exists_mem (γ s)
  obtain ⟨δ, hδ, hm⟩ := hs c hc hsc
  have hlt := hm (show s - δ / 2 ∈ Ioo (s - δ) (s + δ) from ⟨by linarith, by linarith⟩)
    (show s ∈ Ioo (s - δ) (s + δ) from ⟨by linarith, by linarith⟩) (by linarith)
  simp at hlt

/-- Two kinds of ends whose signs add up to zero. -/
theorem finsum_eq_of_finsum_sumElim {α₀ α₁ β₀ β₁ : Type*} [Finite α₀] [Finite α₁]
    (e₀ : α₀ ≃ β₀) (e₁ : α₁ ≃ β₁) (f₀ : β₀ → ℤ) (f₁ : β₁ → ℤ)
    (h : ∑ᶠ i, Sum.elim (fun i => f₀ (e₀ i)) (fun i => -f₁ (e₁ i)) i = 0) :
    ∑ᶠ t, f₀ t = ∑ᶠ t, f₁ t := by
  have := Fintype.ofFinite α₀
  have := Fintype.ofFinite α₁
  rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib] at h
  rw [← finsum_comp_equiv e₀, ← finsum_comp_equiv e₁, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype]
  omega

variable {A : Based.AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

variable (A p J₀ J₁ K) in
/-- A family of paths of the data of an admissible diagram between two paths regular for the hat
complex, regular at its solutions in the classes that avoid the basepoints. -/
structure RegularJoining : Prop where
  /-- The diagram is admissible. -/
  admissible : D.IsAdmissible
  /-- The exponent is larger than two. -/
  two_lt : 2 < p
  /-- The exponent is finite. -/
  ne_top : p ≠ ⊤
  /-- The family joins the two paths. -/
  joins : IsPathJoining K J₀ J₁ 1
  /-- It consists of paths of the data. -/
  isPath : ∀ t, A.IsPath (K t)
  /-- The first path is regular. -/
  regular₀ : D.IsHatRegular p J₀
  /-- The second path is regular. -/
  regular₁ : D.IsHatRegular p J₁
  /-- The family is regular at its solutions that are not constant. -/
  regular : ∀ (x y : D.Generator) (φ : Cls x y),
    IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
    ∀ u ∈ discs K (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 φ,
      (∃ c c', u c ≠ u c') →
        IsRegularMember p K (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 u

namespace RegularJoining

variable (H : RegularJoining A p J₀ J₁ K)
include H

/-- The first path is a path of the data. -/
theorem isPath₀ : A.IsPath J₀ := H.joins.eq_bot (-1) le_rfl ▸ H.isPath (-1)

/-- The second path is a path of the data. -/
theorem isPath₁ : A.IsPath J₁ := H.joins.eq_top 1 le_rfl ▸ H.isPath 1

/-- Every solution in a class that avoids the basepoints is regular. -/
theorem isRegularMember {x y : D.Generator} {φ : Cls x y}
    (hφ : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ) :
    IsRegularMember p K (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 u :=
  Based.Continuation.isRegularMember_of_nonconstant
    (Based.Continuation.isRegularMember_const A.toNearlySymmetricData H.two_lt H.ne_top H.joins
      H.isPath x) hu (H.regular x y φ hφ u hu)

/-- The kernels at the solutions have the dimension of the index. -/
theorem finrank_ker {x y : D.Generator} {φ : Cls x y}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ discs K (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 φ) {n : ℕ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ n)
    (Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d)
    (Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ)
    (V : Set ((ℝ × ℝ) × (Fin D.d → ℂ)))
    (W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)) (ρ R : ℝ)
    (hc : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    (ξ : StripSections D.d p) (hξ : IsSectionOf Φ ρ ξ u)
    (hs : Function.Surjective (fderiv ℝ (equation Φ K) ξ)) :
    FiniteDimensional ℝ (fderiv ℝ (equation (p := p) Φ K) ξ).ker ∧
      Module.finrank ℝ (fderiv ℝ (equation (p := p) Φ K) ξ).ker = n :=
  (Based.Continuation.finrank_ker_of_surjective H.joins H.isPath H.two_lt H.ne_top hu hc hξ hs
    hμ).imp_right Nat.cast_inj.1

/-- Discs that are not constant have index at least one at the first path. -/
theorem one_le_index₀ (a b : SymmetricProductSpace D.Surface D.d)
    (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a b)
    (hf : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ψ)
    (u) (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) a b ψ) (hn : ∃ c c', u c ≠ u c') (μ : ℤ)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ) : 1 ≤ μ :=
  one_le_index A (x := ⟨a, (ends_mem_tori hu.2.choose).1⟩)
    (y := ⟨b, (ends_mem_tori hu.2.choose).2⟩) H.two_lt H.ne_top H.isPath₀ H.regular₀ hf hu hn hμ

/-- Discs that are not constant have index at least one at the second path. -/
theorem one_le_index₁ (a b : SymmetricProductSpace D.Surface D.d)
    (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a b)
    (hf : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ψ)
    (u) (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) a b ψ) (hn : ∃ c c', u c ≠ u c') (μ : ℤ)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ) : 1 ≤ μ :=
  one_le_index A (x := ⟨a, (ends_mem_tori hu.2.choose).1⟩)
    (y := ⟨b, (ends_mem_tori hu.2.choose).2⟩) H.two_lt H.ne_top H.isPath₁ H.regular₁ hf hu hn hμ

/-- Solutions have index at least zero. -/
theorem index_nonneg (a b : SymmetricProductSpace D.Surface D.d)
    (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a b)
    (hf : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ψ)
    (u) (hu : u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a b ψ) (μ : ℤ)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ) : 0 ≤ μ := by
  set x : D.Generator := ⟨a, (ends_mem_tori hu.2.choose).1⟩
  set y : D.Generator := ⟨b, (ends_mem_tori hu.2.choose).2⟩
  have hreg := H.isRegularMember (x := x) (y := y) hf hu
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, -⟩ := id hreg
  have hs := Based.Continuation.surjective_fderiv_equation_of_isRegularMember (x := x) (y := y)
    H.joins H.isPath H.two_lt H.ne_top hu hreg hc hξ
  exact (Based.Continuation.finrank_ker_of_surjective (x := x) (y := y) H.joins H.isPath H.two_lt
    H.ne_top hu hc hξ hs hμ).2 ▸ Int.natCast_nonneg _

/-- **Finitely many orbits of the first path.** -/
theorem finite_hatOrbit_left (x y : D.Generator) : Finite (HatOrbit J₀ x y) :=
  finite_sigma_of_classes ((finite_classes A H.isPath₀ H.admissible x y 1).subset
      fun _ hφ => ⟨hφ.1.1, hφ.1.2, hφ.2⟩)
    fun _ hφ => finite_unparametrizedModuli A H.two_lt H.ne_top H.isPath₀
      H.regular₀ hφ.1 hφ.2

/-- **Finitely many orbits of the second path.** -/
theorem finite_hatOrbit_right (x y : D.Generator) : Finite (HatOrbit J₁ x y) :=
  finite_sigma_of_classes ((finite_classes A H.isPath₁ H.admissible x y 1).subset
      fun _ hφ => ⟨hφ.1.1, hφ.1.2, hφ.2⟩)
    fun _ hφ => finite_unparametrizedModuli A H.two_lt H.ne_top H.isPath₁
      H.regular₁ hφ.1 hφ.2

/-- **Finitely many solutions of index zero.** -/
theorem finite_hatMember (x y : D.Generator) : Finite (HatMember K x y) :=
  finite_sigma_of_classes
    ((Based.Continuation.finite_classes_of_isAdmissible A H.joins H.isPath H.admissible x y).subset
      fun _ hφ => ⟨hφ.1.1, hφ.2⟩)
    fun _ hφ => Based.Continuation.finite_discs_of_index_zero A H.joins H.isPath H.one_le_index₀
      H.one_le_index₁ H.index_nonneg hφ.1 hφ.2 fun u =>
        Based.Continuation.exists_chart_of_isRegularMember H.joins H.isPath H.two_lt H.ne_top u
          (H.isRegularMember hφ.1 u.2) fun Φ Ψ V W ρ R hc ξ hξ hs =>
            H.finrank_ker u.2 (n := 0) hφ.2 Φ Ψ V W ρ R hc ξ hξ hs

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  (h𝒥 : ∀ J, A.IsPath J → J ∈ 𝒥)
  (o : CoherentOrientation 𝒥 (Based.TR.lowerTorus D) (Based.TR.upperTorus D))
include h𝒥

/-- **The solutions of index zero have the sign `1` or `-1`.** -/
theorem memberSign_eq_one_or {x y : D.Generator} (t : HatMember K x y) :
    memberSign (a := x) (b := y) o K t.1.1 t.2.1 = 1 ∨
      memberSign (a := x) (b := y) o K t.1.1 t.2.1 = -1 := by
  obtain ⟨F, hF⟩ := FloerAnalysis.Orientation.exists_framedTori D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses
    (fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp
  exact SuturedPaths.memberSign_eq_one_or (h𝒥 _ (isPath_complexPath _ H.isPath₀)) hF
    (isStraightJoining _ H.joins H.isPath) H.joins H.isPath H.two_lt H.ne_top t.2.2
    (H.isRegularMember t.1.2.1 t.2.2) t.1.2.2

/-- **The signed broken pairs over each class balance.** -/
theorem finsum_pairs_eq (x v : D.Generator) (χ : Cls x v) :
    ∑ᶠ t : {t : Σ y, HatOrbit J₀ x y × HatMember K y v // juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
        o.diskSign (x := x) (y := t.1.1) J₀ t.1.2.1.1.1 t.1.2.1.2.1 *
          memberSign (a := t.1.1) (b := v) o K t.1.2.2.1.1 t.1.2.2.2.1 =
      ∑ᶠ t : {t : Σ y, HatMember K x y × HatOrbit J₁ y v // juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
        memberSign (a := x) (b := t.1.1) o K t.1.2.1.1.1 t.1.2.1.2.1 *
          o.diskSign (x := t.1.1) (y := v) J₁ t.1.2.2.1.1 t.1.2.2.2.1 := by
  classical
  set ιL := {t : Σ y, HatOrbit J₀ x y × HatMember K y v // juxtapose t.2.1.1.1 t.2.2.1.1 = χ}
  set ιR := {t : Σ y, HatMember K x y × HatOrbit J₁ y v // juxtapose t.2.1.1.1 t.2.2.1.1 = χ}
  by_cases hχ : Avoids 1 χ
  swap
  · have : IsEmpty ιL := ⟨fun t => hχ (t.2 ▸ avoids_juxtapose t.1.2.1.1.2 t.1.2.2.1.2)⟩
    have : IsEmpty ιR := ⟨fun t => hχ (t.2 ▸ avoids_juxtapose t.1.2.1.1.2 t.1.2.2.1.2)⟩
    rw [finsum_of_isEmpty, finsum_of_isEmpty]
  have : Finite D.Generator := D.finite_generator
  have := H.finite_hatOrbit_left
  have := H.finite_hatOrbit_right
  have := H.finite_hatMember
  have : Finite ιL := Subtype.finite
  have : Finite ιR := Subtype.finite
  obtain ⟨N, e, Tg⟩ := A.toNearlySymmetricData.exists_isStripTarget
  have he := Tg.isClosedEmbedding.isEmbedding
  obtain ⟨F, hF⟩ := FloerAnalysis.Orientation.exists_framedTori D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses
    (fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp
  have hI := h𝒥 _ (isPath_complexPath _ H.isPath₀)
  have hS := isStraightJoining _ H.joins H.isPath
  have hline : ∀ u : discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 v.1 χ,
      ∃ Φ : OpenPartialHomeomorph
        (discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 v.1 χ) ℝ,
        u ∈ Φ.source := fun u => by
    obtain ⟨Φ, hΦ⟩ := Based.Continuation.exists_chart_of_isRegularMember H.joins H.isPath H.two_lt
      H.ne_top u (H.isRegularMember hχ.1 u.2) fun Φ Ψ V W ρ R hc ξ hξ hs =>
        H.finrank_ker u.2 (n := 1) hχ.2 Φ Ψ V W ρ R hc ξ hξ hs
    exact ⟨Φ.trans ((EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique
      (Fin 1) ℝ ℝ)).toHomeomorph.toOpenPartialHomeomorph, by simp [hΦ]⟩
  have hpos : ∀ {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      A.IsPath J → ∀ (a b : SymmetricProductSpace D.Surface D.d)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a b),
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) a b ψ,
        ∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) ψ n → 0 ≤ n :=
    fun hJ _ _ _ _ hu i _ hn =>
      Based.GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu (D.w_notMem i) hn
  have hposK : ∀ (a b : SymmetricProductSpace D.Surface D.d)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a b),
      ∀ u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) a b ψ,
        ∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) ψ n → 0 ≤ n := by
    intro a b ψ u hu i n hn
    obtain ⟨f, hf, hf0⟩ := exists_nonneg_isDomain_continuation A.toNearlySymmetricData H.isPath hu
    rw [(hf _ (D.w_notMem i) n).1 hn]
    exact hf0 _ (D.w_notMem i)
  -- the pairs in the two shapes
  let E₀ : (Σ (y : D.Generator) (φ : {φ : Cls x y // Avoids 1 φ})
      (ψ : {ψ : Cls y v // Avoids 0 ψ ∧ juxtapose φ.1 ψ = χ}),
      ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ.1) ×
      ↥(discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 v.1 ψ.1)) ≃ ιL :=
    { toFun := fun s => ⟨⟨s.1, ⟨s.2.1, s.2.2.2.1⟩, ⟨s.2.2.1.1, s.2.2.1.2.1⟩, s.2.2.2.2⟩,
        s.2.2.1.2.2⟩
      invFun := fun t => ⟨t.1.1, t.1.2.1.1, ⟨t.1.2.2.1.1, t.1.2.2.1.2, t.2⟩, t.1.2.1.2,
        t.1.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let E₁ : (Σ (y : D.Generator) (φ : {φ : Cls x y // Avoids 0 φ})
      (ψ : {ψ : Cls y v // Avoids 1 ψ ∧ juxtapose φ.1 ψ = χ}),
      ↥(discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 φ.1) ×
      ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) y.1 v.1 ψ.1)) ≃ ιR :=
    { toFun := fun s => ⟨⟨s.1, ⟨s.2.1, s.2.2.2.1⟩, ⟨s.2.2.1.1, s.2.2.1.2.1⟩, s.2.2.2.2⟩,
        s.2.2.1.2.2⟩
      invFun := fun t => ⟨t.1.1, t.1.2.1.1, ⟨t.1.2.2.1.1, t.1.2.2.1.2, t.2⟩, t.1.2.1.2,
        t.1.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  choose r₀ hr₀ hO₀ using fun i : ιL => i.1.2.1.2.2
  choose r₁ hr₁ hO₁ using fun i : ιR => i.1.2.2.2.2
  have hdisc₀ := fun i : ιL => isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A H.isPath₀
    (hr₀ i).2.choose (hr₀ i).2.choose_spec.2
  have hdisc₁ := fun i : ιR => isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A H.isPath₁
    (hr₁ i).2.choose (hr₁ i).2.choose_spec.2
  have hregd₀ := fun i : ιL => isRegularDisc_of_isMaslovIndex A H.isPath₀ H.regular₀
    i.1.2.1.1.2.1 i.1.2.1.1.2.2 one_ne_zero (hr₀ i)
  have hregd₁ := fun i : ιR => isRegularDisc_of_isMaslovIndex A H.isPath₁ H.regular₁
    i.1.2.2.1.2.1 i.1.2.2.1.2.2 one_ne_zero (hr₁ i)
  have hI' := hasDiscIndex A (p := p) H.two_lt H.ne_top
  choose Φ₀ hΦ₀c hΦ₀ hex₀ hu₀ using fun i : ιL =>
    Based.Continuation.exists_gluing_disc_member H.joins H.isPath H.two_lt H.ne_top hI' he
      i.1.2.1.1.2.2 i.2 (hr₀ i) (hdisc₀ i).1 (hdisc₀ i).2 (hregd₀ i) i.1.2.2.2.2
      (H.isRegularMember i.1.2.2.1.2.1 i.1.2.2.2.2) i.1.2.2.1.2.2
  choose Φ₁ hΦ₁c hΦ₁ hex₁ hu₁ using fun i : ιR =>
    Based.Continuation.exists_gluing_member_disc H.joins H.isPath H.two_lt H.ne_top hI' he
      i.1.2.2.1.2.2 i.2 i.1.2.1.2.2 (H.isRegularMember i.1.2.1.1.2.1 i.1.2.1.2.2)
      i.1.2.1.1.2.2 (hr₁ i) (hdisc₁ i).1 (hdisc₁ i).2 (hregd₁ i)
  obtain ⟨l, T₀, hl, hl₀, hl₁⟩ := Based.Continuation.exists_isEndSystem_of_class (J₀ := J₀)
    (J₁ := J₁) (K := K) (Q := fun _ _ φ => IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ)
    (fun {_ _ ψ} hp hu hf i => GLUA.isWFree_of_juxtaposeChain (fun i => D.w_notMem i) hp hf
      (fun i => by
        obtain ⟨u, h | h | h⟩ := hu i
        exacts [hpos H.isPath₀ _ _ _ u h, hposK _ _ _ u h, hpos H.isPath₁ _ _ _ u h]) i)
    H.one_le_index₀ H.one_le_index₁ H.index_nonneg he χ hχ hline
    (Finite.of_equiv _ E₀.symm) (Finite.of_equiv _ E₁.symm)
    (fun u => Based.Continuation.exists_subseq_chain_of_class A H.joins H.isPath Tg hχ.1 u)
    (r₀ := fun i => r₀ (E₀ i)) (r₁ := fun i => r₁ (E₁ i))
    (fun i => hr₀ (E₀ i)) (fun i => hO₀ (E₀ i)) (fun i => hr₁ (E₁ i)) (fun i => hO₁ (E₁ i))
    (fun i => hΦ₀c (E₀ i)) (fun i => hΦ₀ (E₀ i)) (fun i => hex₀ (E₀ i)) (fun i => hu₀ (E₀ i))
    (fun i => hΦ₁c (E₁ i)) (fun i => hΦ₁ (E₁ i)) (fun i => hex₁ (E₁ i)) (fun i => hu₁ (E₁ i))
  have := secondCountableTopology_symmetricProduct D
  have hC : GLUB.IsOrientingFamily (positiveCoordinates (a := x) (a' := v) o p K χ) :=
    isOrientingFamily_based hI hF hS H.joins H.isPath H.two_lt H.ne_top
      (fun u hu => H.isRegularMember hχ.1 hu) hχ.2
  let σ₀ : ιL → ℤ := fun t => o.diskSign (x := x) (y := t.1.1) J₀ t.1.2.1.1.1 t.1.2.1.2.1 *
    memberSign (a := t.1.1) (b := v) o K t.1.2.2.1.1 t.1.2.2.2.1
  let σ₁ : ιR → ℤ := fun t => memberSign (a := x) (b := t.1.1) o K t.1.2.1.1.1 t.1.2.1.2.1 *
    o.diskSign (x := t.1.1) (y := v) J₁ t.1.2.2.1.1 t.1.2.2.2.1
  have hend : ∀ i, ∀ᶠ s in atTop, GLUB.IsDirectedAt
      (positiveCoordinates (a := x) (a' := v) o p K χ) (l i)
      (Sum.elim (fun i => σ₀ (E₀ i)) (fun i => -σ₁ (E₁ i)) i) s := by
    intro i
    have hc : ContinuousOn (l i) (Ioi 0) := hl.continuousOn i
    have hi : InjOn (l i) (Ioi 0) := fun s hs t ht hst => (hl.inj i i s t hs ht hst).2
    rcases i with i | i <;> filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    · exact isDirectedAt_disc_member (T₀ := T₀) hI hF hS H.joins H.isPath
        H.two_lt H.ne_top he hC (E₀ i).2 hc hi (h𝒥 _ H.isPath₀)
        (fun c hc => h𝒥 _ (A.toNearlySymmetricData.isPath_scaledPath H.isPath₀ hc))
        (E₀ i).1.2.1.1.2.2 (E₀ i).1.2.2.1.2.2 (hr₀ _) (E₀ i).1.2.1.2.2
        ((hO₀ (E₀ i)).symm ▸ (⟨0, by simp, fun z z' h =>
          congrArg (r₀ (E₀ i)) (Subtype.ext (by simpa using h.symm))⟩ :
            IsTranslate (r₀ (E₀ i)) (r₀ (E₀ i))))
        (hdisc₀ _).1 (hdisc₀ _).2 (hregd₀ _) (E₀ i).1.2.2.2.2
        (H.isRegularMember (E₀ i).1.2.2.1.2.1 (E₀ i).1.2.2.2.2)
        (fun ε hε => (hl₀ i ε hε).mono fun _ h => h.1) hs
    · exact isDirectedAt_member_disc (T₀ := T₀) hI hF hS H.joins H.isPath
        H.two_lt H.ne_top he hC (E₁ i).2 hc hi (h𝒥 _ H.isPath₁)
        (fun c hc => h𝒥 _ (A.toNearlySymmetricData.isPath_scaledPath H.isPath₁ hc))
        (E₁ i).1.2.1.1.2.2 (E₁ i).1.2.2.1.2.2 (E₁ i).1.2.1.2.2
        (H.isRegularMember (E₁ i).1.2.1.1.2.1 (E₁ i).1.2.1.2.2) (hr₁ _) (E₁ i).1.2.2.2.2
        ((hO₁ (E₁ i)).symm ▸ (⟨0, by simp, fun z z' h =>
          congrArg (r₁ (E₁ i)) (Subtype.ext (by simpa using h.symm))⟩ :
            IsTranslate (r₁ (E₁ i)) (r₁ (E₁ i))))
        (hdisc₁ _).1 (hdisc₁ _).2 (hregd₁ _)
        (fun ε hε => (hl₁ i ε hε).mono fun _ h => h.1) hs
  have := Finite.of_equiv _ E₀.symm
  have := Finite.of_equiv _ E₁.symm
  refine finsum_eq_of_finsum_sumElim E₀ E₁ σ₀ σ₁ (hl.sum_sign_eq_zero hline hC ?_ hend)
  intro i
  have h0 := ne_zero_of_eventually_isDirectedAt hC (hend i)
  rcases i with i | i
  · rcases diskSign_eq_one_or_or_zero o J₀ (E₀ i).1.2.1.1.1 (E₀ i).1.2.1.2.1 with h | h | h <;>
      rcases H.memberSign_eq_one_or h𝒥 o (E₀ i).1.2.2 with h' | h' <;>
        simp [σ₀, h, h'] at h0 ⊢
  · rcases diskSign_eq_one_or_or_zero o J₁ (E₁ i).1.2.2.1.1 (E₁ i).1.2.2.2.1 with h' | h' | h' <;>
      rcases H.memberSign_eq_one_or h𝒥 o (E₁ i).1.2.1 with h | h <;>
        simp [σ₁, h, h'] at h0 ⊢

end RegularJoining

end FurtherNotions.SuturedPaths
