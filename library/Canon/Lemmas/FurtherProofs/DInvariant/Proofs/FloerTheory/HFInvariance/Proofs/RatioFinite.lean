import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Proofs.RatioTwist

/-!
# Finitely many systems up to ratio one

The ratio of two systems of orientations multiplies under juxtaposition and sees the domain of a
class up to a constant.  The domains of the classes from a generator to itself form a lattice in
the functions on the finitely many regions, so finitely many classes decide the ratio over all
classes, and up to ratio one there are finitely many systems (Ozsváth and Szabó, *Holomorphic
disks and topological invariants for closed three-manifolds*, §3.6 and §4.2).

## Main results

* `FurtherProofs.DInvariant.HeegaardFloer.exists_finite_classes_ratio_one`: finitely many classes
  decide the ratio.
* `FurtherProofs.DInvariant.HeegaardFloer.exists_finite_key_systems`: finitely many systems up to
  ratio one. -/

open scoped Manifold ContDiff

open Set Function FloerAnalysis FloerAnalysis.Degeneration FloerAnalysis.Orientation

noncomputable section

namespace FurtherProofs.DInvariant.HeegaardFloer

open _root_.HeegaardFloer

variable (D : PointedDiagram)

/-- Domains with the same values at marked points meeting every region agree off the circles. -/
private theorem eqOn_offCurves {A : AnalyticData D} {l : ℕ} {w : Fin l → D.Surface}
    (hw : range w = A.marked) {x y x' y' : D.Generator} {φ : Cls D.lower D.upper x y}
    {ψ : Cls D.lower D.upper x' y'} {f g : D.Surface → ℤ}
    (hf : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hg : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ g)
    (h : ∀ i, g (w i) = f (w i)) :
    ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), g q = f q := fun q hq => by
  obtain ⟨z, hz, hzq⟩ := A.meetsEveryRegion q (by rwa [offCurves_eq] at hq)
  obtain ⟨i, rfl⟩ : z ∈ range w := hw.symm ▸ hz
  rw [← offCurves_eq] at hzq
  have hl := fun i => (D.isClosed_circles i).1
  have hu := fun i => (D.isClosed_circles i).2
  rw [← hf.eq_of_mem_connectedComponentIn hl hu hq hzq,
    ← hg.eq_of_mem_connectedComponentIn hl hu hq hzq, h i]

/-- **Finitely many classes decide the ratio**: systems with ratio one over each have ratio one
over every class. -/
theorem exists_finite_classes_ratio_one :
    ∃ T : Set (Σ q : D.Generator × D.Generator, Cls D.lower D.upper q.1 q.2), T.Finite ∧
      ∀ o o' : TamedOrientations D,
        (∀ p ∈ T, HasSignRatio (x := p.1.1) (y := p.1.2) o o' p.2 1) →
          ∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y), HasSignRatio o o' φ 1 := by
  classical
  have : Finite D.Generator := D.finite_generator
  obtain ⟨A⟩ := Diag.nonempty_analyticData D
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  let s : D.Generator → Set (Fin l → ℤ) := fun x => {v | ∃ (φ : Cls D.lower D.upper x x)
    (f : D.Surface → ℤ), FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧ f ∘ w = v}
  choose t hts hspan using fun x => (Submodule.fg_span_iff_fg_span_finset_subset (R := ℤ) (s x)).1
    (IsNoetherian.noetherian _)
  choose lift flift hlift hliftw using fun x => fun v : t x => hts x v.2
  let P := {q : D.Generator × D.Generator // Nonempty (Cls D.lower D.upper q.1 q.2)}
  let φ₀ : ∀ q : P, Cls D.lower D.upper q.1.1 q.1.2 := fun q => q.2.some
  refine ⟨range (fun p : Σ x, t x => (⟨(p.1, p.1), lift p.1 p.2⟩ :
      Σ q : D.Generator × D.Generator, Cls D.lower D.upper q.1 q.2)) ∪
    range (fun q : P => ⟨q.1, φ₀ q⟩), (finite_range _).union (finite_range _), fun o o' hT => ?_⟩
  obtain ⟨χ, hr, hmul, hdom⟩ := SignedStages.exists_tamedRatioCharacter o o'
  have hχT : ∀ p ∈ (range (fun p : Σ x, t x => (⟨(p.1, p.1), lift p.1 p.2⟩ :
      Σ q : D.Generator × D.Generator, Cls D.lower D.upper q.1 q.2)) ∪
      range (fun q : P => ⟨q.1, φ₀ q⟩)), χ (x := p.1.1) (y := p.1.2) p.2 = 1 := fun p hp =>
    SignedStages.hasSignRatio_tamed_unique (hr _ _ p.2) (hT p hp)
  -- loops of a zero domain have ratio one
  have hzero : ∀ (x : D.Generator) (φ : Cls D.lower D.upper x x) (f : D.Surface → ℤ),
      FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      (∀ i, f (w i) = 0) → χ (x := x) (y := x) φ = 1 := fun x φ f hf hf0 => by
    have h := hdom φ (juxtapose φ φ) f (f + f) 0 hf (isDomain_juxtapose x.2 x.2 x.2 hf hf)
      fun q hq => by
        rw [eqOn_offCurves D hw hf (isDomain_juxtapose x.2 x.2 x.2 hf hf)
          (fun i => by simp [hf0 i]) q hq, add_zero]
    rw [hmul] at h
    exact mul_eq_left.1 h
  have hinv : ∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y),
      ∃ η : Cls D.lower D.upper y x, χ (x := x) (y := y) φ * χ (x := y) (y := x) η = 1 ∧
        ∀ f, FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
          FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) η (-f) := fun x y φ => by
    obtain ⟨η, -, -, hη, -⟩ :=
      exists_inverse_class D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2 y.2 φ
    obtain ⟨f, hf⟩ := exists_isDomain φ
    refine ⟨η, ?_, hη⟩
    rw [← hmul]
    exact hzero x _ _ (isDomain_juxtapose x.2 y.2 x.2 hf (hη f hf)) fun i => by simp
  -- every value of a loop is that of a loop of ratio one
  have hgood : ∀ (x : D.Generator), ∀ v ∈ s x, ∃ (φ : Cls D.lower D.upper x x)
      (f : D.Surface → ℤ), FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
      f ∘ w = v ∧
      χ (x := x) (y := x) φ = 1 := fun x v hv => by
    have hv' : v ∈ AddSubgroup.closure (t x : Set (Fin l → ℤ)) := by
      rw [← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup, ← hspan x]
      exact Submodule.subset_span hv
    clear hv
    induction hv' using AddSubgroup.closure_induction with
    | mem u hu =>
      exact ⟨lift x ⟨u, hu⟩, _, hlift x ⟨u, hu⟩, hliftw x ⟨u, hu⟩,
        hχT ⟨(x, x), lift x ⟨u, hu⟩⟩ (Or.inl ⟨⟨x, ⟨u, hu⟩⟩, rfl⟩)⟩
    | zero =>
      let c : Cls D.lower D.upper x x :=
        (HeegaardFloer.WhitneyPath.classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _)
      obtain ⟨η, -, hη⟩ := hinv x x c
      obtain ⟨f, hf⟩ := exists_isDomain c
      exact ⟨juxtapose c η, _, isDomain_juxtapose x.2 x.2 x.2 hf (hη f hf),
        funext fun i => by simp,
        hzero x _ _ (isDomain_juxtapose x.2 x.2 x.2 hf (hη f hf)) fun i => by simp⟩
    | add u u' _ _ hu hu' =>
      obtain ⟨φ, f, hf, hfu, h1⟩ := hu
      obtain ⟨ψ, g, hg, hgu, h1'⟩ := hu'
      exact ⟨juxtapose φ ψ, f + g, isDomain_juxtapose x.2 x.2 x.2 hf hg,
        by rw [← hfu, ← hgu]; rfl, by rw [hmul, h1, h1', one_mul]⟩
    | neg u _ hu =>
      obtain ⟨φ, f, hf, hfu, h1⟩ := hu
      obtain ⟨η, hη1, hη⟩ := hinv x x φ
      exact ⟨η, -f, hη f hf, by rw [← hfu]; rfl, by rwa [h1, one_mul] at hη1⟩
  intro x y φ
  let q : P := ⟨(x, y), ⟨φ⟩⟩
  obtain ⟨η, hη1, hη⟩ := hinv x y (φ₀ q)
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨f₀, hf₀⟩ := exists_isDomain (φ₀ q)
  have hd := isDomain_juxtapose x.2 y.2 x.2 hf (hη f₀ hf₀)
  obtain ⟨ψ, g, hg, hgw, hψ⟩ := hgood x _ ⟨_, _, hd, rfl⟩
  have h1 : χ (x := x) (y := x) (juxtapose φ η) = χ (x := x) (y := x) ψ :=
    hdom ψ (juxtapose φ η) g _ 0 hg hd fun p hp => by
      rw [eqOn_offCurves D hw hg hd (fun i => (congrFun hgw i).symm) p hp, add_zero]
  rw [hmul, hψ, ← hη1] at h1
  have h2 : χ (x := x) (y := y) φ = 1 :=
    (mul_right_cancel h1).trans (hχT ⟨(x, y), φ₀ q⟩ (Or.inr ⟨q, rfl⟩))
  exact h2 ▸ hr x y φ

/-- **Up to ratio one there are finitely many systems for tamed paths.** -/
theorem exists_finite_key_systems :
    ∃ (ι : Type) (key : TamedOrientations D → ι), Finite ι ∧
      ∀ o o', key o = key o' →
        ∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y), HasSignRatio o o' φ 1 := by
  classical
  obtain ⟨T, hT, h⟩ := exists_finite_classes_ratio_one D
  obtain ⟨F₀, hF₀⟩ := exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    D.contMDiff_lower D.contMDiff_upper
  obtain ⟨o₀⟩ := nonempty_coherentOrientation hF₀
    (P := {J | IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}) fun _ hJ => hJ
  choose χ hr using fun o => fun p : T =>
    exists_hasSignRatio_tamed o₀ o (x := p.1.1.1) (y := p.1.1.2) p.1.2
  have : Finite T := hT.to_subtype
  refine ⟨T → ℤˣ, χ, inferInstance, fun o o' hoo => h o o' fun p hp => ?_⟩
  have := SignedStages.hasSignRatio_mul (hr o ⟨p, hp⟩) (hr o' ⟨p, hp⟩)
  rwa [congrFun hoo ⟨p, hp⟩, Int.units_mul_self] at this

end FurtherProofs.DInvariant.HeegaardFloer

end
