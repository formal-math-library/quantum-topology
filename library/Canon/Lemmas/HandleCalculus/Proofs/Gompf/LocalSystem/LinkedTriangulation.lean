/-
Triangulations of a closed four-manifold with enough minimal cycles about which turns are counted.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.LocalSystem.FineTriangulation
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.LocalSystem.LinkedCycle
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.LocalSystem.Torus
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.LocalSystem.Winding
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Tetrahedra
import Canon.Lemmas.Topology.ConnectedBetween

/-!
# Triangulations with turns about enough minimal cycles

A connected closed four-manifold has a smooth triangulation such that each cochain of triangles
which is odd on some cycle is odd on a minimal cycle about which the turns are counted by a cochain
modulo two.  For this a torus in a small ball is joined to the cycle: its two coordinates extend to
the complement of a compact part of the ball, their winding cochains are cocycles there whose cup
product is odd on the torus, and the triangulation is fine enough for a minimal cycle near both on
which the given cochain and the cup product are odd.  Two disjoint balls off the skeleton of another
triangulation suffice for all cochains.

## Main definitions

* `HandleCalculus.Gompf.IsTurnCochain`: the cochain counts the turns about a set.

## Main results

* `HandleCalculus.Gompf.exists_linkedTriangulation`.
-/

open Finsupp Set Filter Topology
open EulerVect (carrier mem_simplex_iff_carrier_subset)
open HandleCalculus.Wall (ClosedFour)
open SpineCalculus.Singular (ofSimplices chainsIn)
open Canon (SingularSimplex TwistedChains EdgeTwist chainBoundary twistedWithin)
open scoped Manifold ContDiff Matrix

noncomputable section

namespace HandleCalculus.Gompf

/-- **Turns about a set.**  The cochain `c` modulo two counts the turns about the set `P` in an open
neighbourhood `V`: off `P` its coboundary is `ε` times the cup product of the winding cochains of
`u` and `v`, and it is one on each circle about `P` in a chart in which `P` is flat. -/
structure IsTurnCochain {X : Type} [TopologicalSpace X] (P : Set X) {V : Set X} (u v : C(V, Circle))
    (ε : ZMod 2) (c : SingularSimplex X 1 → ZMod 2) : Prop where
  isOpen : IsOpen V
  subset : P ⊆ V
  face_one : ∀ σ : SingularSimplex X 2, range σ ⊆ V \ P →
    c (σ.face 1) = c (σ.face 2) + c (σ.face 0) + ε * cupTwo (windingOn u) (windingOn v) σ
  turn : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : C(E × ℂ, X)},
    IsOpenEmbedding j → range j ⊆ V → (∀ p, j p ∈ P ↔ p.2 = 0) →
      ∀ {p : E × ℂ}, p.2 ≠ 0 → c (j.comp (turn p)) = 1

section

variable {X : Type} [TopologicalSpace X] {T : TriangulationB X}

/-- The winding cochain of a restricted map. -/
theorem windingOn_comp_inclusion {V O : Set X} (h : V ⊆ O) (v : C(O, Circle))
    {e : SingularSimplex X 1} (he : range e ⊆ V) :
    windingOn (v.comp (.inclusion h)) e = windingOn v e := by
  let e' : SingularSimplex V 1 := ⟨fun s => ⟨e s, he ⟨s, rfl⟩⟩, by fun_prop⟩
  exact (windingOn_comp (v.comp (.inclusion h)) e').trans
    (windingOn_comp v ((ContinuousMap.inclusion h).comp e')).symm

/-- The cup product of the winding cochains of restricted maps. -/
theorem cupTwo_comp_inclusion {V O : Set X} (h : V ⊆ O) (u v : C(O, Circle))
    {σ : SingularSimplex X 2} (hσ : range σ ⊆ V) :
    cupTwo (windingOn (u.comp (.inclusion h))) (windingOn (v.comp (.inclusion h))) σ =
      cupTwo (windingOn u) (windingOn v) σ := by
  have hf : ∀ i, range (σ.face i) ⊆ V := fun i => (range_comp_subset_range _ σ).trans hσ
  rw [cupTwo, cupTwo, windingOn_comp_inclusion h u (hf 2), windingOn_comp_inclusion h v (hf 0)]

/-- Small sets which meet a given set lie in a given neighbourhood of its closure. -/
theorem eventually_smallSets_of_closure_subset {K G : Set X} (hG : IsOpen G) (h : closure K ⊆ G)
    (x : X) : ∀ᶠ S in (𝓝 x).smallSets, (S ∩ K).Nonempty → S ⊆ G := by
  by_cases hx : x ∈ closure K
  · filter_upwards [eventually_smallSets_subset.2 (hG.mem_nhds (h hx))] with S hS _ using hS
  · filter_upwards [eventually_smallSets_subset.2 (isClosed_closure.isOpen_compl.mem_nhds hx)]
      with S hS hSK
    obtain ⟨y, hyS, hyK⟩ := hSK
    exact absurd (subset_closure hyK) (hS hyS)

/-- **Cycles in a skeleton.**  If a cochain is odd on a cycle of triangles, but not on the boundary
of a tetrahedron, then it is odd on a cycle whose triangles lie in the carriers of points of the
two-dimensional skeleton of a given second triangulation. -/
theorem exists_cycle_near_skeleton (T' : TriangulationB X) {o y : T.Simplex 2 → ZMod 2}
    (ho : ∀ τ : T.Simplex 3,
      (fun s : T.Simplex 2 => if s.1 ⊆ τ.1 then (1 : ZMod 2) else 0) ⬝ᵥ o = 0)
    (hy : y ᵥ* incidence T = 0) (hyo : y ⬝ᵥ o ≠ 0) :
    ∃ y' : T.Simplex 2 → ZMod 2, y' ᵥ* incidence T = 0 ∧ y' ⬝ᵥ o ≠ 0 ∧
      ∀ s, y' s ≠ 0 → ∃ x ∈ skeleton T' 3, s.1 ⊆ carrier T x := by
  let ℒ := constantSystem X
  obtain ⟨yf, rfl⟩ : ∃ yf : T.Simplex 2 →₀ ZMod 2, ⇑yf = y :=
    ⟨Finsupp.equivFunOnFinite.symm y, rfl⟩
  have hyf : yf ∈ ℒ.simplexCycles T 2 :=
    DFunLike.coe_injective ((simplexBdry_constantSystem yf).trans hy)
  have huniv : ∀ {k : ℕ} (w : TwistedChains X (ZMod 2) k),
      w ∈ chainsIn (ZMod 2) (ZMod 2) {univ} k := fun w σ _ =>
    ⟨_, mem_singleton _, subset_univ _⟩
  have hcar : ∀ (T : TriangulationB X), ∀ x ∈ univ, ∃ t ∈ T.faces, T.carrier t ⊆ univ ∧
      x ∈ T.carrier t := fun T x _ => ⟨_, EulerVect.carrier_mem_faces x, subset_univ _,
    mem_simplex_iff_carrier_subset.2 subset_rfl⟩
  obtain ⟨c, hc, -, w, -, hw⟩ := ℒ.exists_add_bdry_eq T' (hcar T')
    (ℒ.ofSimplices_mem_cycles T hyf) (huniv _)
  have hcyc : chainBoundary X (ZMod 2) 1 (ofSimplices T' (ZMod 2) (ZMod 2) 2 c) = 0 := by
    rw [← bdry_constantSystem]
    exact ℒ.ofSimplices_mem_cycles T' hc
  have hmem : ofSimplices T' (ZMod 2) (ZMod 2) 2 c ∈
      twistedWithin (ZMod 2) (nearNhd T (skeleton T' 3)) 2 := by
    rw [← sum_single c, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [SpineCalculus.Singular.ofSimplices_single]
    refine single_mem_supported _ _ (Subset.trans ?_ subset_nearNhd)
    rintro _ ⟨p, rfl⟩
    exact (Finset.card_le_card (mem_simplex_iff_carrier_subset.1
      (SpineCalculus.Singular.toSingular_mem_carrier T' s p))).trans_eq s.2.2
  obtain ⟨c', hc', hcS, w', -, hw'⟩ := exists_eq_ofSimplices_add hcyc hmem
  obtain ⟨d, -, hd⟩ := ℒ.exists_simplexBdry_eq T (hcar T) (c := yf - c')
    (huniv (w + w')) (by
      rw [map_sub, hw, hw', map_add, bdry_constantSystem, bdry_constantSystem]
      abel)
  have hod : ⇑(ℒ.simplexBdry T 2 d) ⬝ᵥ o = 0 := by
    clear hd
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, Finsupp.coe_add, add_dotProduct, hx, hy, add_zero]
    | single τ u =>
      rw [← mul_zero u, ← ho τ, ← smul_eq_mul, ← smul_dotProduct]
      refine congrArg (· ⬝ᵥ o) (funext fun s => (simplexBdry_single_apply τ u s).trans ?_)
      rw [Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  refine ⟨c', (simplexBdry_constantSystem c').symm.trans (by rw [hc']; rfl), fun h => hyo ?_, hcS⟩
  rw [hd, Finsupp.coe_sub, sub_dotProduct, h, sub_zero] at hod
  exact hod

end

variable {N : ClosedFour} {T : TriangulationB N.carrier}

/-- Not all points are in the two-dimensional skeleton. -/
theorem exists_notMem_skeleton [Nonempty N.carrier] (hT : T.IsOfClass (𝓡∂ 4) ∞) :
    ∃ x, x ∉ skeleton T 3 := by
  have key : ∀ m ≤ 4, ∃ x, m ≤ (carrier T x).card := fun m => by
    induction m with
    | zero => exact fun _ => ⟨Classical.arbitrary _, Nat.zero_le _⟩
    | succ m ih =>
      intro hm
      obtain ⟨x, hx⟩ := ih (by omega)
      by_contra! h
      have hxm : (carrier T x).card = m := by have := h x; omega
      have h0 := (EulerVect.carrier_nonempty (T := T) x).card_pos
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      obtain ⟨l, hl⟩ : ∃ l, k + (l + 1) = 4 := ⟨3 - k, by omega⟩
      obtain ⟨φ, -, h1, h2, -⟩ := exists_isCellTube_simplex hT
        ⟨carrier T x, EulerVect.carrier_mem_faces x, hxm⟩ hl isOpen_univ fun _ _ => mem_univ _
      obtain ⟨w, hw⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin (l + 1)))
      have h3 := Finset.card_lt_card ((h1 (0, w)).ssubset_of_not_subset fun h3 =>
        hw ((h2 (0, w)).1 (mem_simplex_iff_carrier_subset.2 h3)))
      have h4 := h (φ (0, w))
      simp only at h3
      omega
  obtain ⟨x, hx⟩ := key 4 le_rfl
  exact ⟨x, fun h : _ ≤ 3 => by omega⟩

/-- **The cycles near the complement of an open set.**  A connected closed four-manifold has for
each nonempty open set `O` two maps of a part to the circle such that in each fine triangulation the
following holds: if a cochain is odd on a cycle of triangles which lie in carriers of points off
`O`, then it is odd on a minimal cycle about which the turns are counted by a cochain. -/
theorem exists_forall_isTurnCochain (N : ClosedFour) [ConnectedSpace N.carrier] {O : Set N.carrier}
    (hO : IsOpen O) (hne : O.Nonempty) : ∃ p : Set N.carrier → Prop, (∀ s t, s ⊆ t → p t → p s) ∧
      (∀ x, ∀ᶠ S in (𝓝 x).smallSets, p S) ∧ ∀ T : TriangulationB N.carrier, T.IsOfClass (𝓡∂ 4) ∞ →
        (∀ s ∈ T.faces, p (T.simplex s)) → ∀ {o y : T.Simplex 2 → ZMod 2}, y ᵥ* incidence T = 0 →
          (∀ s, y s ≠ 0 → ∃ x ∉ O, s.1 ⊆ carrier T x) → y ⬝ᵥ o ≠ 0 → ∃ z : T.Simplex 2 → ZMod 2,
            IsMinimalCycle (LinearMap.ker (Matrix.vecMulLinear (incidence T))) z ∧ z ⬝ᵥ o = 1 ∧
              ∃ (V : Set N.carrier) (u v : C(V, Circle)) (ε : ZMod 2)
                (c : SingularSimplex N.carrier 1 → ZMod 2), IsTurnCochain (cycleBody z) u v ε c ∧
                  ∑ s, z s * cupTwo (windingOn u) (windingOn v) s.toSingular = 1 := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 4) N.carrier
  obtain ⟨L, u, v, t, hL, hLO, hLc, hu, hv⟩ := exists_torus N hO hne
  obtain ⟨a, ha, hat, ha1⟩ := exists_cupTwo_windingOn u v t hu hv
  let C : Set N.carrier := Oᶜ ∪ range fun p => (t p : N.carrier)
  have hC : IsCompact C := hO.isClosed_compl.isCompact.union
    (isCompact_range (continuous_subtype_val.comp t.continuous))
  have hCL : C ⊆ Lᶜ := union_subset (compl_subset_compl.2 hLO) (range_subset_iff.2 fun p => (t p).2)
  have hLo : IsOpen Lᶜ := hL.isClosed.isOpen_compl
  obtain ⟨A, hA, hAc, hCA, hAL⟩ := hLc.isPreconnected.exists_between hLo hC hCL
  obtain ⟨W, hW, hAW, hWL⟩ := normal_exists_closure_subset isClosed_closure hLo hAL
  refine ⟨fun S => ((S ∩ C).Nonempty → S ⊆ A) ∧ ((S ∩ A).Nonempty → S ⊆ W) ∧
    ((S ∩ W).Nonempty → S ⊆ Lᶜ), fun s t hst h => ⟨fun h' => hst.trans (h.1 (h'.mono ?_)),
      fun h' => hst.trans (h.2.1 (h'.mono ?_)), fun h' => hst.trans (h.2.2 (h'.mono ?_))⟩,
    fun x => ?_, fun T hT hp o y hy hyO ho => ?_⟩
  · exact inter_subset_inter_left _ hst
  · exact inter_subset_inter_left _ hst
  · exact inter_subset_inter_left _ hst
  · have hCA' := hC.isClosed.closure_eq.trans_subset hCA
    exact (eventually_smallSets_of_closure_subset hA hCA' x).and
      ((eventually_smallSets_of_closure_subset hW hAW x).and
        (eventually_smallSets_of_closure_subset hLo hWL x))
  · have hyA : ∀ s, y s ≠ 0 → T.simplex s.1 ⊆ A := fun s hs => by
      obtain ⟨x, hx, hsx⟩ := hyO s hs
      refine Subset.trans (fun q hq => mem_simplex_iff_carrier_subset.2
        ((mem_simplex_iff_carrier_subset.1 hq).trans hsx)) ((hp _ (EulerVect.carrier_mem_faces x)).1
          ⟨x, mem_simplex_iff_carrier_subset.2 subset_rfl, .inl hx⟩)
    obtain ⟨z, hz, hzo, hzL, hz1⟩ := exists_isMinimalCycle_linked hT hA hAc
      (fun t ht => (hp t ht).1) (fun t ht => (hp t ht).2.1) (fun t ht => (hp t ht).2.2)
      (fun σ => windingOn_face u) (fun σ => windingOn_face v) ha
      (Canon.twistedWithin_mono subset_union_right hat) ha1 hy hyA ho
    obtain ⟨ε, c, hc, hc1⟩ := exists_linkCochain hT (fun y => LinearMap.mem_ker) hz hzL
      (fun σ => windingOn_face u) (fun σ => windingOn_face v) hz1
    have hV := nearNhd_subset_closedStar.trans hzL
    refine ⟨z, hz, hzo, nearNhd T (cycleBody z), u.comp (.inclusion hV), v.comp (.inclusion hV), ε,
      c, ⟨isOpen_nearNhd, subset_nearNhd, fun σ hσ => ?_, hc1⟩,
      hz1 ▸ Finset.sum_congr rfl fun s _ => ?_⟩
    · rw [cupTwo_comp_inclusion hV u v (hσ.trans sdiff_subset)]
      exact hc σ hσ
    · by_cases hs : z s = 0
      · rw [hs, zero_mul, zero_mul]
      · rw [cupTwo_comp_inclusion hV]
        rintro _ ⟨q, rfl⟩
        exact subset_nearNhd ⟨s, hs, mem_simplex_iff_carrier_subset.1
          (SpineCalculus.Singular.toSingular_mem_carrier T s q)⟩

/-- **Triangulations with turns about enough minimal cycles.**  A connected closed four-manifold has
a smooth triangulation such that each cochain of triangles which is odd on a cycle is odd on a
minimal cycle about which the turns are counted by a cochain modulo two. -/
theorem exists_linkedTriangulation (N : ClosedFour) [ConnectedSpace N.carrier] :
    ∃ T : TriangulationB N.carrier, T.IsOfClass (𝓡∂ 4) ∞ ∧
      ∀ {o y : T.Simplex 2 → ZMod 2}, y ᵥ* incidence T = 0 → y ⬝ᵥ o ≠ 0 →
        ∃ z : T.Simplex 2 → ZMod 2,
          IsMinimalCycle (LinearMap.ker (Matrix.vecMulLinear (incidence T))) z ∧ z ⬝ᵥ o = 1 ∧
            ∃ (V : Set N.carrier) (u v : C(V, Circle)) (ε : ZMod 2)
              (c : SingularSimplex N.carrier 1 → ZMod 2), IsTurnCochain (cycleBody z) u v ε c ∧
                ∑ s, z s * cupTwo (windingOn u) (windingOn v) s.toSingular = 1 := by
  obtain ⟨T₀, hT₀, -⟩ := exists_isOfClass_forall_simplex (I := 𝓡∂ 4) (M := N.carrier)
    (p := fun _ => True) (fun _ _ _ _ => trivial) fun x => ⟨_, univ_mem, trivial⟩
  -- two disjoint open sets off the skeleton
  obtain ⟨L, u, v, t, -, -, -, hu, -⟩ := exists_torus N isOpen_univ univ_nonempty
  have : Nontrivial N.carrier := ⟨t (1, 1), t (-1, 1), fun h => Circle.neg_ne_self 1 <|
    (hu (-1, 1)).symm.trans ((congrArg u (Subtype.ext h.symm)).trans (hu (1, 1)))⟩
  have hS := (isClosed_skeleton T₀ 3).isOpen_compl
  obtain ⟨x₁, hx₁⟩ := exists_notMem_skeleton hT₀
  obtain ⟨x₂, hx₂, hne⟩ := (𝓝[≠] x₁).nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds (hS.mem_nhds hx₁)) self_mem_nhdsWithin)
  obtain ⟨O₁, O₂, h1, h2, hx1, hx2, hd⟩ := t2_separation (Ne.symm hne)
  obtain ⟨p₁, hp₁, hl₁, H₁⟩ := exists_forall_isTurnCochain N (h1.inter hS) ⟨x₁, hx1, hx₁⟩
  obtain ⟨p₂, hp₂, hl₂, H₂⟩ := exists_forall_isTurnCochain N h2 ⟨x₂, hx2⟩
  obtain ⟨T, hT, hp⟩ := exists_isOfClass_forall_simplex (I := 𝓡∂ 4) (M := N.carrier)
    (p := fun S => p₁ S ∧ p₂ S) (fun s t h h' => ⟨hp₁ s t h h'.1, hp₂ s t h h'.2⟩) fun x => by
      obtain ⟨U, hU, h⟩ := eventually_smallSets.1 ((hl₁ x).and (hl₂ x))
      exact ⟨U, hU, h U subset_rfl⟩
  refine ⟨T, hT, fun {o y} hy hyo => ?_⟩
  by_cases ho : ∀ τ : T.Simplex 3,
      (fun s : T.Simplex 2 => if s.1 ⊆ τ.1 then (1 : ZMod 2) else 0) ⬝ᵥ o = 0
  · obtain ⟨y', hy', hyo', hyS⟩ := exists_cycle_near_skeleton T₀ ho hy hyo
    exact H₁ T hT (fun s hs => (hp s hs).1) hy' (fun s hs => (hyS s hs).imp fun x hx =>
      ⟨fun h => h.2 hx.1, hx.2⟩) hyo'
  · push Not at ho
    obtain ⟨τ, hτ⟩ := ho
    obtain ⟨x, hx⟩ := EulerVect.exists_carrier_eq (T := T) τ.2.1
    have hs : ∀ s : T.Simplex 2, (if s.1 ⊆ τ.1 then (1 : ZMod 2) else 0) ≠ 0 → s.1 ⊆ carrier T x :=
      fun s hs => (by_contra fun h => hs (if_neg h) : s.1 ⊆ τ.1).trans hx.ge
    by_cases hxO : x ∈ O₂
    · exact H₁ T hT (fun s hs => (hp s hs).1) (boundary_vecMul_incidence τ)
        (fun s h => ⟨x, fun h' => disjoint_left.1 hd h'.1 hxO, hs s h⟩) hτ
    · exact H₂ T hT (fun s hs => (hp s hs).2) (boundary_vecMul_incidence τ)
        (fun s h => ⟨x, hxO, hs s h⟩) hτ

end HandleCalculus.Gompf
