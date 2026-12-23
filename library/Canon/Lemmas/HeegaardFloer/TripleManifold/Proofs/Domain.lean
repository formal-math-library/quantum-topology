/-
Triply periodic domains as two-cycles of the four-manifold of a Heegaard triple.
-/
import Canon.Lemmas.EulerStructure.DifferenceClass.SplittingExact
import Canon.Lemmas.FloerTheory.CobordismDegree.ClosedDomain
import Canon.Lemmas.HeegaardFloer.CobordismMap.Proofs.LinkTriple
import Canon.Lemmas.HeegaardFloer.TripleManifold.Wall

/-!
# Triply periodic domains in the four-manifold of a Heegaard triple

A triply periodic domain of a pointed Heegaard triple gives a two-cycle of the four-manifold: a
chain of the surface, closed by chains in the three pieces where the circles bound.  Each piece
moves to a handlebody, which has no two-cycles but boundaries, so the class of the cycle depends on
the boundary of the domain only.  Over the last vertex the circles of the first two families bound
in the fibre, and those of the third one bound in the wall, the part of the manifold over the
median.

## Main definitions

* `FloerAnalysis.TripleManifold.IsDomainCycle h a b c ja jb jc ζ`: the two-cycles of a domain.
* `FloerAnalysis.TripleManifold.wall h`: the part over the median with the last handlebody.

## Main results

* `FloerAnalysis.TripleManifold.IsDomainCycle.linearCombination_eq`: their classes are equal.
* `FloerAnalysis.TripleManifold.exists_isDomainCycle`: the two-cycle over the last vertex.
-/

open Set Topology Function AlgebraicTopology HeegaardFloer SpinorCocycle
open FloerTheory.AbsoluteGrading FloerTheory.CobordismDegree
open scoped unitInterval

noncomputable section

namespace FloerAnalysis.TripleManifold

variable {S : Type} [TopologicalSpace S] {d : ℕ} {ι : Fin 3 → S → Manifold3.handlebody d}
  {X : Type} [TopologicalSpace X] {h : Space ι ≃ₜ X}

/-! ### Chains with boundary in the circles -/

/-- Circles that bound discs in a handlebody bound in it over each point of its side. -/
theorem exists_chain_slice {i : Fin 3} (t : side i) {g : Fin d → C(Circle, S)}
    (hg : IsHandlebodyOf (fun k => g k) (ι i)) (j : Fin d → ℤ) :
    ∃ u ∈ singularChainsIn X (range (slice h t)) 2,
      singularChainBoundary X 2 u = ∑ k, j k • loopChain ((level h ⟨t, t.2.1⟩).comp (g k)) :=
  exists_boundary_eq_sum_of_discs (fun k => by
    obtain ⟨F, hF, -, hFg⟩ := hg.bounds k
    exact ⟨slice h t ∘ F, (slice h t).continuous.comp hF.continuous, range_comp_subset_range _ _,
      fun w u hw => (congrArg (slice h t) (hFg w u hw)).trans (slice_apply h t _)⟩) j

/-- The cylinders over circles along a path in the triangle. -/
theorem exists_chain_cylinder (γ : C(I, triangle)) (g : Fin d → C(Circle, S)) (j : Fin d → ℤ) :
    ∃ u ∈ singularChainsIn X (range fun q : I × S => base h (γ q.1, q.2)) 2,
      singularChainBoundary X 2 u = ∑ k, j k • loopChain ((level h (γ 1)).comp (g k)) -
        ∑ k, j k • loopChain ((level h (γ 0)).comp (g k)) := by
  let F : C(I × S, X) := (base h).comp (γ.prodMap (ContinuousMap.id S))
  have h0 : singularChainBoundary S 1 (∑ k, j k • loopChain (g k)) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [map_smul, singularChainBoundary_loopChain, smul_zero]
  refine ⟨prismOperator F 1 (∑ k, j k • loopChain (g k)), prismOperator_mem_singularChainsIn F 1
    (S := univ) (fun p _ s => mem_range_self (f := fun q : I × S => base h (γ q.1, q.2)) (s, p))
    ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _), ?_⟩
  rw [singularChainBoundary_prismOperator_succ F 0, h0, map_zero, sub_zero,
    IsCobordismMap.singularChainPush_sum_loopChain, IsCobordismMap.singularChainPush_sum_loopChain]
  rfl

/-- Circles over two points of the triangle are homologous. -/
theorem exists_chain_level (t t' : triangle) (g : Fin d → C(Circle, S)) (j : Fin d → ℤ) :
    ∃ u ∈ singularChainsIn X (range (base h)) 2,
      singularChainBoundary X 2 u = ∑ k, j k • loopChain ((level h t).comp (g k)) -
        ∑ k, j k • loopChain ((level h t').comp (g k)) := by
  have key : ∀ t : triangle, ∃ u ∈ singularChainsIn X (range (base h)) 2,
      singularChainBoundary X 2 u =
        ∑ k, j k • loopChain ((level h ⟨vertex 2, vertex_mem 2⟩).comp (g k)) -
          ∑ k, j k • loopChain ((level h t).comp (g k)) := fun t => by
    obtain ⟨u, hu, hd⟩ := exists_chain_cylinder (h := h)
      ((toVertex 2).comp ⟨fun s => (s, t), by fun_prop⟩) g j
    refine ⟨u, singularChainsIn_mono (by rintro _ ⟨q, rfl⟩; exact ⟨_, rfl⟩) 2 hu, hd.trans ?_⟩
    rw [show (toVertex 2).comp ⟨fun s => (s, t), by fun_prop⟩ 0 = t from toVertex_zero 2 t,
      show (toVertex 2).comp ⟨fun s => (s, t), by fun_prop⟩ 1 = ⟨vertex 2, vertex_mem 2⟩ from
        Subtype.ext (toVertex_one 2 t)]
  obtain ⟨u, hu, hd⟩ := key t
  obtain ⟨u', hu', hd'⟩ := key t'
  exact ⟨u' - u, Submodule.sub_mem _ hu' hu, by rw [map_sub, hd, hd', sub_sub_sub_cancel_left]⟩

/-- The part of the manifold over the median, with the last handlebody at its end. -/
def wall (h : Space ι ≃ₜ X) : Set X :=
  range (fun q : I × S => base h (median q.1, q.2)) ∪ range (slice h ⟨median 1, median_one_mem⟩)

/-- Circles that bound discs in the last handlebody bound in the wall. -/
theorem exists_chain_wall {g : Fin d → C(Circle, S)} (hg : IsHandlebodyOf (fun k => g k) (ι 2))
    (j : Fin d → ℤ) : ∃ u ∈ singularChainsIn X (wall h) 2,
      singularChainBoundary X 2 u = ∑ k, j k • loopChain ((edge h).comp (g k)) := by
  obtain ⟨u, hu, hud⟩ := exists_chain_slice (h := h) ⟨median 1, median_one_mem⟩ hg j
  obtain ⟨v, hv, hvd⟩ := exists_chain_cylinder (h := h) median g j
  refine ⟨u - v, Submodule.sub_mem _ (singularChainsIn_mono subset_union_right 2 hu)
    (singularChainsIn_mono subset_union_left 2 hv), ?_⟩
  rw [map_sub, hud, hvd, median_zero]
  exact sub_sub_cancel _ _

/-! ### The two-cycle of a domain -/

/-- **A cocycle is zero on the two-cycles of a piece**: the piece moves to a handlebody. -/
theorem linearCombination_eq_zero_of_mem_part [CompactSpace S] [Nonempty S] [T2Space X]
    (hι : ∀ i, IsEmbedding (ι i)) {φ : singularCochain X ℤ 2}
    (hφ : singularCoboundary ℤ X ℤ 2 φ = 0) {i : Fin 3} {b : singularChain X 2}
    (hb : b ∈ singularChainsIn X (part h {i}) 2) (hd : singularChainBoundary X 2 b = 0) :
    Finsupp.linearCombination ℤ φ b = 0 := by
  obtain ⟨b, rfl⟩ := hb
  let v : C(part h {i}, X) := (ContinuousMap.id X).restrict _
  change singularChainBoundary X 2 (singularChainPush 2 v b) = 0 at hd
  show Finsupp.linearCombination ℤ φ (singularChainPush 2 v b) = 0
  have hd' : singularChainBoundary (part h {i}) 2 b = 0 := by
    refine singularChainPush_injective _ (f := v) Subtype.val_injective ?_
    rw [← singularChainBoundary_singularChainPush, hd, map_zero]
  have hi : i ≠ i + 1 := by omega
  have : Nonempty X := ⟨edge h (Classical.arbitrary S)⟩
  obtain ⟨K, hK, hK', hK₀, hKi⟩ := exists_contraction (h := h) (fun i => (hι i).injective) (i + 1)
  obtain ⟨F, hF, hF₀, hFi⟩ := exists_retraction h hι i
  have hsub : part h {i} ⊆ part h {i + 1}ᶜ :=
    union_subset_union_right _ (biUnion_subset_biUnion_left fun k hk => by
      rw [mem_singleton_iff.1 hk]
      exact hi)
  let G : C(I × part h {i}, X) := ⟨fun z => K (z.1, z.2), hK.comp_continuous (by fun_prop)
    fun z => ⟨mem_univ _, hsub z.2.2⟩⟩
  let F' : C(part h {i}, Manifold3.handlebody d) := ⟨fun x => F x, hF.domRestrict⟩
  have h1 : homotopySlice G 1 = (slice h (vertexSide hi)).comp F' := ContinuousMap.ext fun x => by
    obtain ⟨x, hx⟩ := x
    rcases hx with ⟨q, rfl⟩ | hx
    · exact (hK₀ q).trans ((slice_apply h (vertexSide hi) _).symm.trans
        (congrArg (slice h (vertexSide hi)) (hF₀ q).symm))
    · obtain ⟨k, rfl, q, rfl⟩ := mem_iUnion₂.1 hx
      exact (hKi hi q).trans (congrArg (slice h (vertexSide hi)) (hFi q).symm)
  have h0 : homotopySlice G 0 = v := ContinuousMap.ext fun x => (hK' x (hsub x.2)).1
  obtain ⟨η, hη⟩ := exists_primitive_on_handlebody (Homeomorph.Set.univ (Manifold3.handlebody d))
    (β := singularCochainMap ℤ ℤ 2 (slice h (vertexSide hi)) φ)
    (by rw [← singularCochainMap_singularCoboundary, hφ, map_zero])
  have h2 := linearCombination_push_eq_of_homotopy G hφ hd'
  rw [h0, h1, singularChainPush_comp, ← linearCombination_singularCochainMap_eq (R := ℤ),
    ← funext fun ρ => hη ρ fun _ => mem_univ _, linearCombination_singularCoboundary_eq (R := ℤ),
    singularChainBoundary_singularChainPush, hd', map_zero, map_zero] at h2
  exact h2.symm

/-- The two-cycle `ζ` is a chain of the surface with boundary `∑ ja i • a i + ∑ jb i • b i +
∑ jc i • c i`, closed by chains in the three pieces.  The circles of each family lie over one point
of the triangle. -/
def IsDomainCycle [ChartedSpace (EuclideanHalfSpace 4) X] (h : Space ι ≃ₜ X)
    (a b c : Fin d → Circle → S) (ja jb jc : Fin d → ℤ) (ζ : singularChain X 2) : Prop :=
  ∃ t₀ t₁ t₂ : triangle, IsCobordismMap.IsClosedDomain (range (base h)) (part h {0}) (part h {1})
    (part h {2}) (fun i => level h t₀ ∘ a i) (fun i => level h t₁ ∘ b i)
    (fun i => level h t₂ ∘ c i) ja jb jc ζ

/-- The two-cycles of a domain are cycles. -/
theorem IsDomainCycle.boundary_eq_zero [ChartedSpace (EuclideanHalfSpace 4) X]
    {a b c : Fin d → Circle → S} {ja jb jc : Fin d → ℤ} {ζ : singularChain X 2}
    (hζ : IsDomainCycle h a b c ja jb jc ζ) : singularChainBoundary X 2 ζ = 0 := by
  obtain ⟨-, -, -, p, -, u, -, v, -, w, -, -, -, -, hd, rfl⟩ := hζ
  rw [map_sub, hd, sub_self]

/-- **The two-cycles of a domain have the same class**: a cocycle has one value on them. -/
theorem IsDomainCycle.linearCombination_eq [ChartedSpace (EuclideanHalfSpace 4) X] [CompactSpace S]
    [Nonempty S] [T2Space X] (hι : ∀ i, IsEmbedding (ι i)) {a b c : Fin d → C(Circle, S)}
    {ja jb jc : Fin d → ℤ} {ζ ζ' : singularChain X 2}
    (hζ : IsDomainCycle h (fun i => a i) (fun i => b i) (fun i => c i) ja jb jc ζ)
    (hζ' : IsDomainCycle h (fun i => a i) (fun i => b i) (fun i => c i) ja jb jc ζ')
    {φ : singularCochain X ℤ 2} (hφ : singularCoboundary ℤ X ℤ 2 φ = 0) :
    Finsupp.linearCombination ℤ φ ζ = Finsupp.linearCombination ℤ φ ζ' := by
  obtain ⟨t₀, t₁, t₂, p, hp, u, hu, v, hv, w, hw, hud, hvd, hwd, hpd, rfl⟩ := hζ
  obtain ⟨t₀', t₁', t₂', p', hp', u', hu', v', hv', w', hw', hud', hvd', hwd', hpd', rfl⟩ := hζ'
  have hs : ∀ {g : Fin d → C(Circle, S)} {j : Fin d → ℤ} {t : triangle} {x : singularChain X 1},
      IsCobordismMap.IsCurveSum (fun i => level h t ∘ g i) j x →
        x = ∑ k, j k • loopChain ((level h t).comp (g k)) := fun {g j t x} hx =>
    hx.eq (IsCobordismMap.isCurveSum_sum (fun k => (level h t).comp (g k)) j)
  have hF : ∀ i, range (base h) ⊆ part h {i} := fun i => subset_union_left
  obtain ⟨x, hx, hxd⟩ := exists_chain_level (h := h) t₀ t₀' a ja
  obtain ⟨y, hy, hyd⟩ := exists_chain_level (h := h) t₁ t₁' b jb
  obtain ⟨z, hz, hzd⟩ := exists_chain_level (h := h) t₂ t₂' c jc
  rw [← hs hud, ← hs hud'] at hxd
  rw [← hs hvd, ← hs hvd'] at hyd
  rw [← hs hwd, ← hs hwd'] at hzd
  have key : ∀ {i : Fin 3} {u u' x : singularChain X 2}, u ∈ singularChainsIn X (part h {i}) 2 →
      u' ∈ singularChainsIn X (part h {i}) 2 → x ∈ singularChainsIn X (range (base h)) 2 →
        singularChainBoundary X 2 x = singularChainBoundary X 2 u - singularChainBoundary X 2 u' →
          Finsupp.linearCombination ℤ φ u - Finsupp.linearCombination ℤ φ u' =
            Finsupp.linearCombination ℤ φ x := fun {i u u' x} hu hu' hx hd => by
    rw [← map_sub, ← sub_eq_zero, ← map_sub]
    exact linearCombination_eq_zero_of_mem_part hι hφ (i := i) (Submodule.sub_mem _
      (Submodule.sub_mem _ hu hu') (singularChainsIn_mono (hF i) 2 hx)) (by
        rw [map_sub, map_sub, hd, sub_self])
  have h1 := key hu hu' hx hxd
  have h2 := key hv hv' hy hyd
  have h3 := key hw hw' hz hzd
  have h4 := key (i := 0) (singularChainsIn_mono (hF 0) 2 hp) (singularChainsIn_mono (hF 0) 2 hp')
    (Submodule.add_mem _ (Submodule.add_mem _ hx hy) hz) (by
      rw [hpd, hpd', map_add, map_add, map_add, map_add, map_add, map_add, hxd, hyd, hzd]
      abel)
  simp only [map_add, map_sub] at h4 ⊢
  linarith

/-- The two-cycle over a point of the triangle. -/
theorem isDomainCycle_level [ChartedSpace (EuclideanHalfSpace 4) X] (t : triangle)
    {g : Fin 3 → Fin d → C(Circle, S)} {j : Fin 3 → Fin d → ℤ} {p : singularChain S 2}
    (hp : singularChainBoundary S 2 p = ∑ i, ∑ k, j i k • loopChain (g i k))
    {u : Fin 3 → singularChain X 2} (hu : ∀ i, u i ∈ singularChainsIn X (part h {i}) 2)
    (hd : ∀ i, singularChainBoundary X 2 (u i) =
      ∑ k, j i k • loopChain ((level h t).comp (g i k))) :
    IsDomainCycle h (fun k => g 0 k) (fun k => g 1 k) (fun k => g 2 k) (j 0) (j 1) (j 2)
      (singularChainPush 2 (level h t) p - ∑ i, u i) := by
  have hs : ∀ i, IsCobordismMap.IsCurveSum (fun k => level h t ∘ g i k) (j i)
      (singularChainBoundary X 2 (u i)) := fun i =>
    hd i ▸ IsCobordismMap.isCurveSum_sum (fun k => (level h t).comp (g i k)) (j i)
  refine ⟨t, t, t, _, singularChainPush_mem_singularChainsIn_of_forall 2 (level h t)
    (fun q => mem_range_self (f := base h) (t, q)) p,
    u 0, hu 0, u 1, hu 1, u 2, hu 2, hs 0, hs 1, hs 2, ?_, by rw [Fin.sum_univ_three]⟩
  rw [← Fin.sum_univ_three, map_sum, singularChainBoundary_singularChainPush, hp, map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (IsCobordismMap.singularChainPush_sum_loopChain _ _ _).trans (hd i).symm

/-- **The two-cycle of a triply periodic domain over the last vertex**: the third chain lies in the
wall. -/
theorem exists_isDomainCycle [ChartedSpace (EuclideanHalfSpace 4) X] [ChartedSpace ℂ S]
    [RiemannSurface S] {a b c : Fin d → Circle → S} {z : S} (hT : IsPointedTriple a b c z)
    (hι : ∀ i, IsHandlebodyOf (![a, b, c] i) (ι i)) {P : S → ℤ} {ja jb jc : Fin d → ℤ}
    (hP : HasPeriodicBoundary a b c z P ja jb jc) :
    ∃ (p : singularChain S 2), ∃ u ∈ singularChainsIn X (range (wing h (i := 0) (by decide))) 2,
      ∃ v ∈ singularChainsIn X (range (wing h (i := 1) (by decide))) 2,
      ∃ w ∈ singularChainsIn X (wall h) 2, singularChainBoundary X 2 w =
          ∑ k, jc k • loopChain ((edge h).comp (circleMap (hT.2.2.2.1.1 k))) ∧
        IsDomainCycle h a b c ja jb jc (singularChainPush 2 (edge h) p - (u + v + w)) := by
  obtain ⟨p, hp⟩ := exists_boundary_eq_of_hasPeriodicBoundary hT hP
  obtain ⟨u, hu, hud⟩ := exists_chain_slice (h := h) (vertexSide (i := 0) (j := 2) (by decide))
    (g := fun k => circleMap (hT.2.1.1 k)) (hι 0) ja
  obtain ⟨v, hv, hvd⟩ := exists_chain_slice (h := h) (vertexSide (i := 1) (j := 2) (by decide))
    (g := fun k => circleMap (hT.2.2.1.1 k)) (hι 1) jb
  obtain ⟨w, hw, hwd⟩ := exists_chain_wall (h := h) (g := fun k => circleMap (hT.2.2.2.1.1 k))
    (hι 2) jc
  have hslice : ∀ {i : Fin 3} (t : side i), range (slice h t) ⊆ part h {i} := by
    rintro i t _ ⟨x, rfl⟩
    exact Or.inr (mem_iUnion₂.2 ⟨i, rfl, _, rfl⟩)
  have key := isDomainCycle_level (h := h) ⟨vertex 2, vertex_mem 2⟩
    (g := ![fun k => circleMap (hT.2.1.1 k), fun k => circleMap (hT.2.2.1.1 k),
      fun k => circleMap (hT.2.2.2.1.1 k)]) (j := ![ja, jb, jc]) (p := p) (u := ![u, v, w])
    (by
      rw [hp, Fin.sum_univ_three, add_assoc]
      rfl) (fun i => by
      fin_cases i
      · exact singularChainsIn_mono (hslice _) 2 hu
      · exact singularChainsIn_mono (hslice _) 2 hv
      · exact singularChainsIn_mono (union_subset (by rintro _ ⟨q, rfl⟩; exact Or.inl ⟨_, rfl⟩)
          (hslice _)) 2 hw) (fun i => by
      fin_cases i
      exacts [hud, hvd, hwd])
  rw [Fin.sum_univ_three] at key
  exact ⟨p, u, hu, v, hv, w, hw, hwd, key⟩

end FloerAnalysis.TripleManifold

end
