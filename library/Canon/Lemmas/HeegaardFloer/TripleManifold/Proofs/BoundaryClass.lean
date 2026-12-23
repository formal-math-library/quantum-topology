/-
Classes that vanish on the boundary of the four-manifold of a Heegaard triple.
-/
import Canon.Lemmas.FloerTheory.CobordismDegree.MeridianClass
import Canon.Lemmas.FloerTheory.CobordismDegree.SplittingTorsion
import Canon.Lemmas.HeegaardFloer.TripleManifold.Proofs.Domain
import Canon.Lemmas.HeegaardFloer.TripleManifold.VertexFibre
import Canon.Lemmas.NegativeDefiniteFilling.Components.Cohomology
import Canon.Lemmas.RelativeCohomology.TripleExact

/-!
# Classes that vanish on the boundary of the four-manifold of a Heegaard triple

A triply periodic domain with boundary in two of the three families of circles closes up to a
two-cycle in a boundary component of the four-manifold.  A cocycle which is zero on all these cycles
is torsion on the boundary.  If it is zero there rationally, it comes from a relative class.

## Main results

All names are in the namespace `FloerAnalysis.TripleManifold`.

* `exists_map_id_eq_of_map_fibre_eq_zero`: lifts to relative classes.
* `exists_zsmul_mem_of_forall_isDomainCycle`: torsion on the boundary components.
-/

open Set Topology Function AlgebraicTopology HeegaardFloer SingularSimplex SingularCochain
open FloerTheory.AbsoluteGrading FloerTheory.CobordismDegree Bruschlinsky FundamentalGroup
open TopologicalSpace (Opens)

noncomputable section

namespace FloerAnalysis.TripleManifold

section Fibres

variable {S : Type} [TopologicalSpace S] {d : ℕ} {ι : Fin 3 → S → Manifold3.handlebody d}
  {X : Type} [TopologicalSpace X] {h : Space ι ≃ₜ X}

/-- **A class which is zero on the fibres over the vertices** comes from a class relative to their
union, the boundary. -/
theorem exists_map_id_eq_of_map_fibre_eq_zero {T : Set X}
    (hT : ∀ x, x ∈ T ↔ ∃ m, shadow h x = vertex m) {n : ℕ}
    (c : relativeCohomology ℚ X ℚ (∅ : Set X) (n + 1))
    (h0 : ∀ m, relativeCohomology.map ℚ ℚ (n + 1) (fibreIncl h m) (mapsTo_empty _ _) c =
      (0 : relativeCohomology ℚ (Fibre h m) ℚ ∅ (n + 1))) :
    ∃ w : relativeCohomology ℚ X ℚ T (n + 1), relativeCohomology.map ℚ ℚ (n + 1)
      (ContinuousMap.id X) (mapsTo_empty _ _) w = c := by
  have hs : Continuous fun x : T => shadow h x := (continuous_shadow h).comp continuous_subtype_val
  let U : Fin 3 → Opens T := fun m => ⟨{x | shadow h x = vertex m}, by
    have h1 : {x : T | shadow h x = vertex m} =
        ({x : T | shadow h x = vertex (m + 1)} ∪ {x : T | shadow h x = vertex (m + 2)})ᶜ := by
      ext x
      obtain ⟨k, hk⟩ := (hT x).1 x.2
      simp only [mem_ofPred_eq, mem_compl_iff, mem_union, hk, vertex_injective.eq_iff]
      omega
    rw [h1]
    exact ((isClosed_eq hs continuous_const).union (isClosed_eq hs continuous_const)).isOpen_compl⟩
  refine relativeCohomology.exists_map_id_eq_of_map_restrict_eq_zero ℚ ℚ (n + 1) (mapsTo_empty _ _)
    (fun _ hx => hx) c ((bijective_piecesRestrict (U := U) (fun i j hij => disjoint_left.2
      fun x hx hx' => hij (vertex_injective (hx.symm.trans hx'))) (fun x => (hT x).1 x.2) _ n).1
        (funext fun m => ?_))
  let f : C(U m, Fibre h m) := ⟨fun x => ⟨x.1, x.2⟩, by fun_prop⟩
  refine Eq.trans ?_ ((congrArg (relativeCohomology.map ℚ ℚ (n + 1) f (mapsTo_empty _ _))
    (h0 m)).trans (map_zero _))
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

end Fibres

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S} {ι : Fin 3 → S → Manifold3.handlebody d}
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
  {h : Space ι ≃ₜ X}

/-- A sum over the three families, with the coefficients zero for one of them. -/
private theorem sum_rotate {M N : Type*} [AddCommMonoid N] (m : Fin 3) (F : Fin 3 → M → N)
    (x y o : M) (ho : F m o = 0) :
    ∑ l, F l ((![o, x, y] : Fin 3 → M) (l - m)) = F (1 + m) x + F (2 + m) y := by
  rw [← Equiv.sum_comp (Equiv.addRight m), Fin.sum_univ_three]
  simp only [Equiv.coe_addRight, add_sub_cancel_right, zero_add, sub_self]
  show F m o + F (1 + m) x + F (2 + m) y = _
  rw [ho, zero_add]

/-- **A cocycle is torsion on the boundary component over a vertex**, if it is zero on the
two-cycles of the relations among the circles of two of the three families. -/
theorem exists_zsmul_mem_of_forall_isDomainCycle (hT : IsPointedTriple a b c z)
    (hι : ∀ i, IsHandlebodyOf (![a, b, c] i) (ι i)) {φ : singularCochain X ℤ 2}
    (hφ : singularCoboundary ℤ X ℤ 2 φ = 0)
    (h0 : ∀ {ja jb jc : Fin d → ℤ} {ζ : singularChain X 2}, ja = 0 ∨ jb = 0 ∨ jc = 0 →
      (∀ w : H1 S, ∑ i, ja i * degree (circleMap (hT.2.1.1 i)) w +
        ∑ i, jb i * degree (circleMap (hT.2.2.1.1 i)) w +
          ∑ i, jc i * degree (circleMap (hT.2.2.2.1.1 i)) w = 0) →
      IsDomainCycle h a b c ja jb jc ζ → Finsupp.linearCombination ℤ φ ζ = 0) (m : Fin 3) :
    ∃ n : ℤ, n ≠ 0 ∧ n • singularCochainMap ℤ ℤ 2 (fibreIncl h m) φ ∈
      singularCoboundariesB ℤ (Fibre h m) ℤ 2 := by
  have : CompactSpace S := hT.1.compactSpace
  have : Nonempty S := ⟨z⟩
  have hG : ∀ i, IsAttachingFamily ((![a, b, c] : Fin 3 → Fin d → Circle → S) i) z := fun i => by
    fin_cases i
    exacts [hT.2.1, hT.2.2.1, hT.2.2.2.1]
  let g : Fin 3 → Fin d → C(Circle, S) := fun i k => circleMap ((hG i).1 k)
  have h1 : 1 + m ≠ m := by omega
  have h2 : 2 + m ≠ m := by omega
  have h12 : 1 + m ≠ 2 + m := by omega
  have hdisc : ∀ {i : Fin 3} (hi : i ≠ m) k, ∃ F : Metric.closedBall (0 : ℂ) 1 → Fibre h m,
      Continuous F ∧ range F ⊆ range (fibreSlice h hi) ∧
        ∀ (w : Metric.closedBall (0 : ℂ) 1) (u : Circle), (w : ℂ) = u →
          F w = fibreLevel h m (g i k u) := fun {i} hi k => by
    obtain ⟨F, hF, -, hFg⟩ := (hι i).bounds k
    exact ⟨fibreSlice h hi ∘ F, (fibreSlice h hi).continuous.comp hF.continuous,
      range_comp_subset_range _ _, fun w u hw =>
        (congrArg (fibreSlice h hi) (hFg w u hw)).trans (fibreSlice_apply h hi _)⟩
  obtain ⟨va, hva⟩ := exists_dual_maps (hG (1 + m))
  obtain ⟨vb, hvb⟩ := exists_dual_maps (hG (2 + m))
  refine exists_zsmul_mem_singularCoboundaries (isHeegaardSplitting (fun i => (hι i).isEmbedding)
    (fun i => (hι i).mem_range_iff) h12 h1 h2) (ι := fibreLevel h m)
    (isEmbedding_fibreLevel (fun i => (hι i).isEmbedding) m) (range_fibreLevel h12 h1 h2) hT.1
    (hdisc h1) (hdisc h2) hva hvb (by rw [← singularCochainMap_singularCoboundary, hφ, map_zero])
    fun ja jb p u hu v hv hj hp hud hvd => ?_
  let j : Fin 3 → Fin d → ℤ := fun l => (![0, ja, jb] : Fin 3 → Fin d → ℤ) (l - m)
  have hsum : ∀ {N : Type} [AddCommMonoid N] (F : Fin 3 → (Fin d → ℤ) → N), F m 0 = 0 →
      ∑ l, F l (j l) = F (1 + m) ja + F (2 + m) jb := fun F hF => sum_rotate m F ja jb 0 hF
  let U : Fin 3 → singularChain X 2 := fun l =>
    singularChainPush 2 (fibreIncl h m) ((![0, u, v] : Fin 3 → singularChain (Fibre h m) 2) (l - m))
  have hU : ∀ l, U l ∈ singularChainsIn X (part h {l}) 2 ∧ singularChainBoundary X 2 (U l) =
      ∑ k, j l k • loopChain ((level h ⟨vertex m, vertex_mem m⟩).comp (g l k)) := fun l => by
    obtain ⟨l, rfl⟩ : ∃ l', l = l' + m := ⟨l - m, (sub_add_cancel l m).symm⟩
    simp only [U, j, add_sub_cancel_right, singularChainBoundary_singularChainPush]
    have h3 : ∀ {i : Fin 3} (hi : i ≠ m) {J : Fin d → ℤ} {u : singularChain (Fibre h m) 2},
        u ∈ singularChainsIn (Fibre h m) (range (fibreSlice h hi)) 2 →
        singularChainBoundary (Fibre h m) 2 u =
          ∑ k, J k • loopChain ((fibreLevel h m).comp (g i k)) →
        singularChainPush 2 (fibreIncl h m) u ∈ singularChainsIn X (part h {i}) 2 ∧
          singularChainPush 1 (fibreIncl h m) (singularChainBoundary (Fibre h m) 2 u) =
            ∑ k, J k • loopChain ((level h ⟨vertex m, vertex_mem m⟩).comp (g i k)) :=
      fun {i} hi J u hu hud => ⟨singularChainPush_mem_singularChainsIn 2 (fibreIncl h m) (by
        rintro _ ⟨x, rfl⟩
        exact Or.inr (mem_iUnion₂.2 ⟨i, rfl, _, rfl⟩)) hu, by
        rw [hud, IsCobordismMap.singularChainPush_sum_loopChain]
        rfl⟩
    fin_cases l
    · exact ⟨by simp, by simp⟩
    · exact h3 h1 hu hud
    · exact h3 h2 hv hvd
  have h3 := h0 (by
      have h4 : j m = 0 := by simp [j]
      fin_cases m
      exacts [Or.inl h4, Or.inr (Or.inl h4), Or.inr (Or.inr h4)]) (fun w => by
      have h5 := hsum (fun l J => ∑ k, J k * degree (g l k) w) (by simp)
      rw [Fin.sum_univ_three] at h5
      exact h5.trans (hj w))
    (isDomainCycle_level (h := h) ⟨vertex m, vertex_mem m⟩ (g := g) (j := j) (p := p)
      (hp.trans (hsum (fun l J => ∑ k, J k • loopChain (g l k)) (by simp)).symm)
      (fun l => (hU l).1) fun l => (hU l).2)
  have h6 : ∑ l, U l = singularChainPush 2 (fibreIncl h m) u +
      singularChainPush 2 (fibreIncl h m) v :=
    sum_rotate m (fun _ => singularChainPush 2 (fibreIncl h m)) u v 0 (map_zero _)
  rw [h6] at h3
  rw [linearCombination_singularCochainMap_eq (R := ℤ), map_sub, map_add, ← singularChainPush_comp]
  exact h3

end FloerAnalysis.TripleManifold

end
