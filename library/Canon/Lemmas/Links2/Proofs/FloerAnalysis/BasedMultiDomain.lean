import Canon.Lemmas.FloerApplications.Based.TRI.MultiDiagramDomains
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.MultiDomain

/-!
# Domains with prescribed vertices in a based multi-diagram

The domains that belong to a combination of generators of a based multi-diagram, whose circles need
not be `genus + k - 1` in number, are the official domains whose end points are the vertices of the
combination.

## Main results

* `Published2.Links.MultiDomain.isMultiDomain_iff`: official domains by alternating sums.
* `Published2.Links.MultiDomain.isDomainRelation_based_iff`: the two notions agree.
-/

noncomputable section

namespace Published2.Links.MultiDomain

open FloerAnalysis HeegaardFloer CurveFamily Metric Set Published2.Domains

/-- Only the two families of a crossing go through it. -/
theorem eq_or_eq {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] {d n : ℕ} {c : Fin n → Fin d → Circle → S} {i j : Fin n} {p : S} {κ : ℂ}
    {δ : ℝ} {Ψ : OpenPartialHomeomorph S ℂ} (h : IsCrossingData c i j p κ δ Ψ) (l : Fin n)
    (hl : p ∈ familySet c l) : l = i ∨ l = j := by
  by_contra! hc
  refine ((h.side l).2 p hl ⟨mem_chart_source ℂ p, by simpa using h.delta_pos⟩).1 ?_
  rw [crossSide, if_neg hc.1, if_neg hc.2]

/-- The official domains in a multi-diagram of transverse curves, by the alternating sums over the
pencils at the crossings.  The values of the function `N` on the curves, which are zero for an
official domain, do not matter. -/
theorem isMultiDomain_iff {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {d n : ℕ} {c : Fin n → Fin d → Circle → S} (hc : ∀ l, IsCurveFamily (c l))
    (hx : ∀ l l', l ≠ l' → Crosses (c l) (c l'))
    (htri : ∀ l₁ l₂ l₃, l₁ ≠ l₂ → l₂ ≠ l₃ → l₁ ≠ l₃ → ∀ k₁ k₂ k₃,
      range (c l₁ k₁) ∩ range (c l₂ k₂) ∩ range (c l₃ k₃) = ∅) {w : Set S}
    (hw : ∀ p ∈ w, p ∉ ⋃ l, familySet c l) {v : Fin n → S → ℤ}
    (hv : ∀ l, ∀ p ∉ familySet c l ∩ ⋃ l' ∈ {l' | l' ≠ l}, familySet c l', v l p = 0) {N : S → ℤ} :
    IsMultiDomain (familySet c) w v ((⋃ l, familySet c l)ᶜ.indicator N) ↔
      ContinuousOn N (⋃ l, familySet c l)ᶜ ∧ (∀ p ∈ w, N p = 0) ∧
      ∀ i j p κ δ Ψ, i ≠ j → IsCrossingData c i j p κ δ Ψ → pencilSum N p κ = -v i p := by
  have := ChartedSpace.locallyConnectedSpace ℂ S
  have hC : IsClosed (⋃ l, familySet c l) := isClosed_iUnion_of_finite (isClosed_familySet hc)
  have hcont : (∀ p ∉ ⋃ l, familySet c l, ∀ q ∈ connectedComponentIn (⋃ l, familySet c l)ᶜ p,
      N q = N p) ↔ ContinuousOn N (⋃ l, familySet c l)ᶜ :=
    ⟨continuousOn_of_forall_connectedComponentIn hC.isOpen_compl, eq_of_continuousOn⟩
  rw [isMultiDomain_indicator_iff hw, hcont]
  refine and_congr_right fun hN => and_congr_right fun _ =>
    ⟨fun h i j p κ δ Ψ hij hd => ?_, fun h i => ⟨hv i, fun p hp => ?_⟩⟩
  · have htwo := eq_or_eq hd
    have hzero {η : ℝ} (hη : η = 1 ∨ η = -1)
        (hp : ∀ l, p ∈ familySet c l → η * crossSide i j l ≤ 0) : pencilSum N p κ = 0 :=
      pencilSum_eq_zero hN hd.side hd.delta_pos hd.delta_le hd.kappa_small hd.kappa_ne_zero
        (isClosed_familySet hc) hη hp
    by_cases hpi : p ∈ familySet c i
    · by_cases hpj : p ∈ familySet c j
      · obtain ⟨χ, hχ, hL, e⟩ := exists_chart hc hx hij hd hpi hpj
        obtain ⟨χ', hχ', hL', e'⟩ := (h i).2 p ⟨hpi, mem_biUnion hij.symm hpj⟩
        rw [e N hN, e', endpoint_eq (by rw [familySet_union]; exact hcont.2 hN) hχ' hχ hL' hL]
        ring
      · rw [hzero (.inl rfl) fun l hl => ?_, hv i p fun hp => ?_, neg_zero]
        · obtain ⟨l, hl, hpl⟩ := mem_iUnion₂.1 hp.2
          exact hpj ((htwo l hpl).resolve_left hl ▸ hpl)
        · rw [(htwo l hl).resolve_right fun e => hpj (e ▸ hl), crossSide, if_pos rfl]
          norm_num
    · rw [hzero (.inr rfl) fun l hl => ?_, hv i p fun hp => hpi hp.1, neg_zero]
      rw [(htwo l hl).resolve_left fun e => hpi (e ▸ hl), crossSide, if_neg hij.symm, if_pos rfl]
      norm_num
  · obtain ⟨hpi, hp⟩ := hp
    obtain ⟨j, hji : j ≠ i, hpj⟩ := mem_iUnion₂.1 hp
    obtain ⟨κ, δ, Ψ, hd⟩ := exists_isCrossingData hc hx (fun l₁ l₂ l₃ h₁ h₂ h₃ x hx₁ hx₂ hx₃ => by
      obtain ⟨k₁, hk₁⟩ := mem_iUnion.1 hx₁
      obtain ⟨k₂, hk₂⟩ := mem_iUnion.1 hx₂
      obtain ⟨k₃, hk₃⟩ := mem_iUnion.1 hx₃
      exact (htri l₁ l₂ l₃ h₁ h₂ h₃ k₁ k₂ k₃).le ⟨⟨hk₁, hk₂⟩, hk₃⟩) hji.symm hpi hpj
    obtain ⟨χ, hχ, hL, e⟩ := exists_chart hc hx hji.symm hd hpi hpj
    have h1 := h i j p κ δ Ψ hji.symm hd
    rw [e N hN] at h1
    exact ⟨χ, hχ, hL, by linarith⟩

open Classical in
/-- The end points on the curves of the family `l` of the boundary of a domain whose vertices are
the combination `r` of the tuples `x g`, where the families `e g` meet: a tuple counts as an end
point on its second family and with the opposite sign on its first. -/
def vertexChain {S : Type*} [TopologicalSpace S] {d n : ℕ} {G : Type*} (e : G → Fin n × Fin n)
    (x : G → SymmetricProductSpace S d) (r : G →₀ ℤ) (l : Fin n) (p : S) : ℤ :=
  r.sum fun g m => m * (((if (e g).2 = l then 1 else 0) - if (e g).1 = l then 1 else 0) *
    (SymmetricProductSpace.points (x g)).count p)

/-- For the multi-diagrams of link Floer homology these are the same end points. -/
theorem endpoints_eq {n : ℕ} (D : MultiDiagram n)
    (r : (Σ q : Fin n × Fin n, D.Generator q.1 q.2) →₀ ℤ) :
    endpoints D r = vertexChain Sigma.fst (fun g => g.2.1) r :=
  rfl

section

variable {S : Type*} [TopologicalSpace S] {d n : ℕ} {c : Fin n → Fin d → Circle → S} {G : Type*}
  {e : G → Fin n × Fin n} {x : G → SymmetricProductSpace S d} {r : G →₀ ℤ} {p : S}

theorem mem_familySet_of_mem_points {s : SymmetricProductSpace S d} {l : Fin n}
    (hs : s ∈ torus (range ∘ c l)) (hp : p ∈ SymmetricProductSpace.points s) :
    p ∈ familySet c l := by
  obtain ⟨P, hP, rfl⟩ := hs
  obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hp
  exact mem_iUnion.2 ⟨k, hP k⟩

variable (hx : ∀ g, x g ∈ torus (range ∘ c (e g).1) ∧ x g ∈ torus (range ∘ c (e g).2))
include hx

/-- There are end points only where the family crosses another one. -/
theorem vertexChain_eq_zero {l : Fin n}
    (hp : p ∉ familySet c l ∩ ⋃ l' ∈ {l' | l' ≠ l}, familySet c l') :
    vertexChain e x r l p = 0 := by
  classical
  refine Finset.sum_eq_zero fun g _ => ?_
  dsimp only
  by_cases h : p ∈ SymmetricProductSpace.points (x g)
  · have h₁ := mem_familySet_of_mem_points (hx g).1 h
    have h₂ := mem_familySet_of_mem_points (hx g).2 h
    split_ifs with h₃ h₄ h₄
    · simp
    · exact absurd ⟨h₃ ▸ h₂, mem_biUnion h₄ h₁⟩ hp
    · exact absurd ⟨h₄ ▸ h₁, mem_biUnion h₃ h₂⟩ hp
    · simp
  · simp [Multiset.count_eq_zero_of_notMem h]

/-- Where only two families pass, the weight of the vertices gives the end points on the first. -/
theorem linearCombination_crossSide {i j : Fin n} (hij : i ≠ j)
    (hp : ∀ l, p ∈ familySet c l → l = i ∨ l = j) :
    Finsupp.linearCombination ℤ
      (fun g => (crossSide i j (e g).2 - crossSide i j (e g).1) * symCount p (x g)) r =
      2 * -vertexChain e x r i p := by
  classical
  rw [vertexChain, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
    ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [symCount_eq]
  by_cases h : p ∈ SymmetricProductSpace.points (x g)
  · rcases hp _ (mem_familySet_of_mem_points (hx g).1 h) with m₁ | m₁ <;>
      rcases hp _ (mem_familySet_of_mem_points (hx g).2 h) with m₂ | m₂ <;>
      simp [m₁, m₂, crossSide, hij.symm] <;> ring
  · simp [Multiset.count_eq_zero_of_notMem h]

end

/-- **Domains with prescribed vertices** in a based multi-diagram are the official domains whose end
points are those vertices.  The official ones have the value zero on the curves, where the values of
`N` do not matter. -/
theorem isDomainRelation_based_iff {n : ℕ} (D : FarFloer.Based.MultiDiagram n)
    (r : (Σ q : Fin n × Fin n, D.Generator q.1 q.2) →₀ ℤ) (N : D.Surface → ℤ) :
    D.IsDomainRelation r N ↔ IsMultiDomain (familySet D.curve) (range D.w)
      (vertexChain Sigma.fst (fun g => g.2.1) r) ((⋃ l, familySet D.curve l)ᶜ.indicator N) := by
  have hg (g : Σ q : Fin n × Fin n, D.Generator q.1 q.2) := g.2.2
  have e {i j p κ δ Ψ} (hij : i ≠ j) (h : IsCrossingData D.curve i j p κ δ Ψ) :=
    linearCombination_crossSide (r := r) hg hij (eq_or_eq h)
  rw [isMultiDomain_iff D.isCurveFamily_curve D.transverse D.no_triple_point
    (forall_mem_range.2 D.w_notMem_familySet) fun l p hp => vertexChain_eq_zero hg hp]
  exact ⟨fun h => ⟨h.1, forall_mem_range.2 h.2, fun i j p κ δ Ψ hij hd =>
      mul_left_cancel₀ two_ne_zero ((h.3 i j p κ δ Ψ hij hd).trans (e hij hd))⟩,
    fun h => ⟨h.1, forall_mem_range.1 h.2.1, fun i j p κ δ Ψ hij hd =>
      (congrArg (2 * ·) (h.2.2 i j p κ δ Ψ hij hd)).trans (e hij hd).symm⟩⟩

end Published2.Links.MultiDomain
