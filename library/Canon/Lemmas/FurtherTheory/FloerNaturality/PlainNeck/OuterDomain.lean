/-
The multiplicities of the discs of a model at the old points.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.LowDomains
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckClasses

/-!
# Multiplicities at the old points

The collapse of the model of a long neck onto the surface shows the multiplicities of a disc at the
old points away from the neck.  So discs of two models with the same collapse have the same
multiplicities there.  A class of the model with the multiplicities of a class of the diagram at the
old points has its index.

## Main definitions

* `FurtherTheory.FloerNaturality.collapseTuple`: the collapse on the symmetric product.

## Main results

* `FurtherTheory.FloerNaturality.hasWindingAt_collapseTuple`: the multiplicities after the collapse.
* `FurtherTheory.FloerNaturality.domain_oldMap_eq`: discs with the same collapse.
* `FurtherTheory.FloerNaturality.isModelDomain_of_eq_outside`: the index.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab

section Collapse

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {c c₀ : BoundaryCoordinates X 1} {l : ℝ}

/-- The collapse of the model of a long neck on the symmetric product. -/
def collapseTuple (hsh : IsShrunkCoordinate c c₀ l) (hl : 4 * l ≤ 1) (d : ℕ) :
    C(SymmetricProductSpace (ModelSurface c) d, SymmetricProductSpace X d) :=
  ⟨SymmetricProductSpace.map (modelCollapse c c₀), continuousOn_univ.1
    ((continuousOn_map isOpen_univ (continuous_modelCollapse hsh hl).continuousOn).mono
      fun _ _ _ _ => mem_univ _)⟩

/-- The collapse on the symmetric product maps the points. -/
theorem collapseTuple_apply (hsh : IsShrunkCoordinate c c₀ l) (hl : 4 * l ≤ 1) {d : ℕ}
    (y : SymmetricProductSpace (ModelSurface c) d) :
    collapseTuple hsh hl d y = SymmetricProductSpace.map (modelCollapse c c₀) y :=
  rfl

end Collapse

/-- A disc has no point off the curves on the boundary. -/
theorem notMem_points_of_isWhitneyDisk {X : Type*} [TopologicalSpace X] {d : ℕ}
    {a b : Fin d → Set X} {x y : SymmetricProductSpace X d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X d)} {p : X} (ha : ∀ i, p ∉ a i)
    (hb : ∀ i, p ∉ b i) (hu : IsWhitneyDisk (torus a) (torus b) x y u) {z : closedBall (0 : ℂ) 1}
    (hz : ‖(z : ℂ)‖ = 1) : p ∉ points (u z) := by
  rcases le_total 0 (z : ℂ).re with hre | hre
  exacts [notMem_points_of_mem_torus ha (hu.2.2.1 z hz hre),
    notMem_points_of_mem_torus hb (hu.2.2.2 z hz hre)]

variable {D : PointedDiagram} {c c' c₀ : BoundaryCoordinates D.Surface 1} {l l' : ℝ}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {hc' : (c'.coord 0).target = ball 0 4}
  {hdis' : Disjoint (c'.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}

/-- A point outside the disc of radius two is an old point off the shrunk disc. -/
theorem notMem_source_of_notMem_disc (hsh : IsShrunkCoordinate c c₀ l) (hl : 4 * l ≤ 1)
    {q : D.Surface} (hq : q ∉ (c₀.coord 0).symm '' closedBall 0 2) : q ∉ (c.coord 0).source :=
  fun hs => by
    obtain ⟨hs₀, hlt⟩ := (hsh.mem_source q).1 hs
    exact hq ⟨_, mem_closedBall_zero_iff.2 (hlt.le.trans (hl.trans one_le_two)),
        (c₀.coord 0).left_inv hs₀⟩

/-- **The multiplicities after the collapse.**  At the old points away from the neck the collapse of
a disc of the model has its multiplicities. -/
theorem hasWindingAt_collapseTuple (hsh : IsShrunkCoordinate c c₀ l) (hl : 4 * l ≤ 1)
    {x y : SymmetricProductSpace (ModelSurface c) (D.d + 1)}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hu : IsWhitneyDisk (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper)) x y u) {g : ModelSurface c → ℤ}
    (hg : IsDomain (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper)
      (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper)) x y) g)
    {q : D.Surface} (hq : q ∉ (c₀.coord 0).symm '' closedBall 0 2)
    (hqc : q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) :
    HasWindingAt q ((collapseTuple hsh hl (D.d + 1)).comp u) (g (oldMap c q)) := by
  obtain ⟨hqo, hqoff⟩ := oldMap_mem_offCurves_model (hc := hc) (hdis := hdis)
    (notMem_source_of_notMem_disc hsh hl hq) hqc
  obtain ⟨hqa, hqb⟩ := notMem_of_mem_offCurves hqoff
  have hw := (CLS.hasClassMultiplicity_iff_hasWindingAt (S :=
    (modelDiagram D c hc hdis).Surface) hqa hqb hu).1 ((hg _ hqoff _).2 rfl)
  refine hasWindingAt_comp (F := collapseTuple hsh hl (D.d + 1)) (f := modelCollapse c c₀) (R := 0)
    (fun s => by simp [collapseTuple_apply, points_map]) (Multiset.notMem_zero q)
    (fun a => modelCollapse_eq_iff hsh hl hq) (continuous_modelCollapse hsh hl).continuousAt ?_
    (fun z hz => notMem_points_of_isWhitneyDisk hqa hqb hu hz) hw
  filter_upwards [((oldMap c).isOpen_image_of_subset_source
    ((oldMap c).open_source.inter (isClosed_disc hsh.target₀ (by norm_num)).isOpen_compl)
    inter_subset_left).mem_nhds ⟨q, ⟨hqo, hq⟩, rfl⟩] with a ⟨p, ⟨hp, hpK⟩, hpa⟩
  rw [← hpa, modelCollapse_oldMap hp, (squashDisc_eq_iff hpK).2 rfl, chartAt_oldMap c hqo,
    OpenPartialHomeomorph.trans_apply, (oldMap c).left_inv hp]

/-- **Discs with the same collapse** on two models have the same multiplicities at the old points
away from the neck. -/
theorem domain_oldMap_eq (hsh : IsShrunkCoordinate c c₀ l) (hl : 4 * l ≤ 1)
    (hsh' : IsShrunkCoordinate c' c₀ l') (hl' : 4 * l' ≤ 1)
    {x y : SymmetricProductSpace (ModelSurface c) (D.d + 1)}
    {x' y' : SymmetricProductSpace (ModelSurface c') (D.d + 1)}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c') (D.d + 1))}
    (hu : IsWhitneyDisk (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper)) x y u)
    (hu' : IsWhitneyDisk (torus (range ∘ (modelDiagram D c' hc' hdis').lower))
      (torus (range ∘ (modelDiagram D c' hc' hdis').upper)) x' y' u')
    (heq : ∀ z, SymmetricProductSpace.map (modelCollapse c c₀) (u z) =
      SymmetricProductSpace.map (modelCollapse c' c₀) (u' z))
    {g : ModelSurface c → ℤ} {g' : ModelSurface c' → ℤ}
    (hg : IsDomain (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper)
      (Quot.mk _ ⟨u, hu⟩ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper)) x y) g)
    (hg' : IsDomain (range ∘ (modelDiagram D c' hc' hdis').lower)
      (range ∘ (modelDiagram D c' hc' hdis').upper)
      (Quot.mk _ ⟨u', hu'⟩ : WhitneyClass (torus (range ∘ (modelDiagram D c' hc' hdis').lower))
        (torus (range ∘ (modelDiagram D c' hc' hdis').upper)) x' y') g')
    {q : D.Surface} (hq : q ∉ (c₀.coord 0).symm '' closedBall 0 2)
    (hqc : q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) :
    g (oldMap c q) = g' (oldMap c' q) := by
  have h : (collapseTuple hsh hl (D.d + 1)).comp u = (collapseTuple hsh' hl' (D.d + 1)).comp u' :=
    ContinuousMap.ext heq
  exact (hasWindingAt_collapseTuple hsh hl hu hg hq hqc).unique
    (h ▸ hasWindingAt_collapseTuple hsh' hl' hu' hg' hq hqc)

/-- A function constant on the regions that is equal to another one outside the disc of radius two
of a coordinate in one region is equal to it in the disc. -/
theorem eq_of_eq_outside (h₀ : (c₀.coord 0).target = ball 0 4)
    (hdis₀ : Disjoint (c₀.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
    {f f' : D.Surface → ℤ}
    (hf : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p, f q = f p)
    (hf' : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p, f' q = f' p)
    (h : ∀ q ∉ (c₀.coord 0).symm '' closedBall 0 2,
      q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) → f q = f' q) :
    EqOn f f' (offCurves (range ∘ D.lower) (range ∘ D.upper)) := by
  intro q hq
  by_cases hqK : q ∈ (c₀.coord 0).symm '' closedBall 0 2
  swap
  · exact h q hqK hq
  have h3 : (3 : ℂ) ∈ (c₀.coord 0).target := by rw [h₀]; norm_num
  have hp := (c₀.coord 0).map_target h3
  have hpK : (c₀.coord 0).symm 3 ∉ (c₀.coord 0).symm '' closedBall 0 2 := fun ⟨v, hv, he⟩ => by
    have hv' : v ∈ (c₀.coord 0).target := h₀ ▸ closedBall_subset_ball (by norm_num) hv
    rw [(c₀.coord 0).symm.injOn hv' h3 he] at hv
    norm_num at hv
  obtain ⟨v, hv, rfl⟩ := hqK
  have hqs := (c₀.coord 0).map_target (h₀.symm ▸ closedBall_subset_ball (by norm_num) hv)
  rw [eq_point_of_mem_coord (hc := h₀) (hdis := hdis₀) hf hqs,
    eq_point_of_mem_coord (hc := h₀) (hdis := hdis₀) hf' hqs,
    ← eq_point_of_mem_coord (hc := h₀) (hdis := hdis₀) hf hp,
    ← eq_point_of_mem_coord (hc := h₀) (hdis := hdis₀) hf' hp]
  exact h _ hpK (mem_offCurves_of_mem_coord (hc := h₀) (hdis := hdis₀) hp)

/-- Domains with constants added that are equal away from the neck are equal, and so are the indices
with what the constants add. -/
theorem index_add_eq_of_eq_outside (h₀ : (c₀.coord 0).target = ball 0 4)
    (hdis₀ : Disjoint (c₀.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
    {x y : D.Generator}
    {φ φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {f f' : D.Surface → ℤ} {μ μ' m m' : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hμ' : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ' μ')
    (hf' : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f')
    (h : ∀ q ∉ (c₀.coord 0).symm '' closedBall 0 2,
      q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) → f q + m = f' q + m') :
    (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q + m = f' q + m') ∧
      μ + 2 * m * D.k = μ' + 2 * m' * D.k := by
  have hreg : ∀ {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
      {f : D.Surface → ℤ}, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f → ∀ m : ℤ,
      ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
        ∀ q ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p,
          f q + m = f p + m :=
    fun hf m p hp q hq => congrArg (· + m) (hf.eq_of_mem_connectedComponentIn
      (fun i => (D.isClosed_circles i).1) (fun i => (D.isClosed_circles i).2) hp hq)
  have heq := eq_of_eq_outside h₀ hdis₀ (hreg hf m) (hreg hf' m') h
  refine ⟨heq, ?_⟩
  rw [D.isMaslovIndex_eq_add hμ hμ' hf hf' (n := m - m') fun q hq => by linarith [heq hq]]
  ring

/-- **The index is seen away from the neck.**  A class of the model with the multiplicities of a
class of the diagram at the old points away from the neck has its index, and its domain continues
that of the class of the diagram. -/
theorem isModelDomain_of_eq_outside (hsh : IsShrunkCoordinate c c₀ l) (hl : 4 * l ≤ 1)
    (hdis₀ : Disjoint (c₀.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
    {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {ψ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper))
      (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1}
    {f : D.Surface → ℤ} {g : ModelSurface c → ℤ} {μ ν : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hν : IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) ψ ν)
    (hg : IsDomain (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) ψ g)
    (h : ∀ q ∉ (c₀.coord 0).symm '' closedBall 0 2,
      q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) → g (oldMap c q) = f q) :
    IsModelDomain D c f g ∧ ν = μ := by
  obtain ⟨φ₁, f₁, μ₁, m, hf₁, hμ₁, hν₁, hfg⟩ := exists_class_add (x := x) (y := y) hν hg
  obtain ⟨heq, hμm⟩ := index_add_eq_of_eq_outside hsh.target₀ hdis₀ (m := 0) (m' := m) hμ hf hμ₁ hf₁
    fun q hq hqc => by
      rw [add_zero, ← h q hq hqc]
      exact hfg.old q (oldMap_mem_offCurves_model (hc := hc) (hdis := hdis)
        (notMem_source_of_notMem_disc hsh hl hq) hqc).1 hqc
  simp only [add_zero, mul_zero, zero_mul] at heq hμm
  exact ⟨⟨fun p hp hpc => (hfg.old p hp hpc).trans (heq p hpc).symm,
    fun t ht htc => (hfg.new t ht htc).trans (heq _ (mem_offCurves_of_mem_coord (hc := hc)
      (hdis := hdis) (c.point_mem 0))).symm⟩, hν₁.trans hμm.symm⟩

/-- Classes of two models with the same multiplicities at the old points away from the neck have the
same index. -/
theorem index_eq_of_eq_outside (hsh : IsShrunkCoordinate c c₀ l) (hl : 4 * l ≤ 1)
    (hsh' : IsShrunkCoordinate c' c₀ l') (hl' : 4 * l' ≤ 1)
    (hdis₀ : Disjoint (c₀.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
    {x y : D.Generator}
    {ψ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper))
      (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1}
    {ψ' : WhitneyClass (torus (range ∘ (modelDiagram D c' hc' hdis').lower))
      (torus (range ∘ (modelDiagram D c' hc' hdis').upper))
      (modelGenerator hc' hdis' x).1 (modelGenerator hc' hdis' y).1}
    {g : ModelSurface c → ℤ} {g' : ModelSurface c' → ℤ} {ν ν' : ℤ}
    (hν : IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) ψ ν)
    (hg : IsDomain (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) ψ g)
    (hν' : IsMaslovIndex (range ∘ (modelDiagram D c' hc' hdis').lower)
      (range ∘ (modelDiagram D c' hc' hdis').upper) ψ' ν')
    (hg' : IsDomain (range ∘ (modelDiagram D c' hc' hdis').lower)
      (range ∘ (modelDiagram D c' hc' hdis').upper) ψ' g')
    (h : ∀ q ∉ (c₀.coord 0).symm '' closedBall 0 2,
      q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) → g (oldMap c q) = g' (oldMap c' q)) :
    ν = ν' := by
  obtain ⟨φ₁, f₁, μ₁, m, hf₁, hμ₁, rfl, hfg⟩ := exists_class_add (x := x) (y := y) hν hg
  obtain ⟨φ₂, f₂, μ₂, m', hf₂, hμ₂, rfl, hfg'⟩ := exists_class_add (x := x) (y := y) hν' hg'
  refine (index_add_eq_of_eq_outside hsh.target₀ hdis₀ hμ₁ hf₁ hμ₂ hf₂ fun q hq hqc => ?_).2
  rw [← hfg.old q (oldMap_mem_offCurves_model (hc := hc) (hdis := hdis)
      (notMem_source_of_notMem_disc hsh hl hq) hqc).1 hqc, h q hq hqc]
  exact hfg'.old q (oldMap_mem_offCurves_model (hc := hc') (hdis := hdis')
    (notMem_source_of_notMem_disc hsh' hl' hq) hqc).1 hqc

end FurtherTheory.FloerNaturality

end
