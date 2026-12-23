/-
The collapses of BF theory on boundary fields with disjoint supports.
-/
import Canon.FieldTheory.BVBFV.BoundaryOperator
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList

/-!
# Collapses on boundary fields with disjoint supports

Outside a subgraph of non-abelian BF theory that collapses at the part of the boundary in the
`A`-representation there are only fields `B`.  So all its fields `A` are joined to fields `B`.
At the bulk vertices there are half as many of these, and no vertex is joined to itself: at least
two boundary fields take part, if they have one letter each.  If moreover they have disjoint
supports, the integrand vanishes near the collapse.

## Main result

* `FurtherProofs.perturbativeBoundaryOperator_eq_zero_of_disjoint`: the perturbation of the
  boundary operator gives zero on such fields.
-/

open Filter MeasureTheory Module BVBFV
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs

variable {ι 𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {n : ℕ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {G : GaugeData n M N} {S : List (G.variables ι).Point} {k' : ℕ}

/-- Near every point the form of one of the two variables vanishes. -/
private def AreDisjoint (x x' : (G.variables ι).Point) : Prop :=
  ∀ y, (∀ᶠ z in 𝓝 y, (boundaryForm (l := [x]) 0 z).2 = 0) ∨
    ∀ᶠ z in 𝓝 y, (boundaryForm (l := [x']) 0 z).2 = 0

/-- The form of a face with two disjoint boundary fields is zero. -/
private theorem boundaryFaceForm_eq_zero {V : Interaction n M ι} {τ : Fin (k' + 1) → V.Monomial}
    {P : HalfEdge V G τ S → Option (HalfEdge V G τ S)} (oN : Manifold.Orientation (𝓡 n) N)
    (inA : Bool) (hS : S.Pairwise AreDisjoint) (hc : 1 < boundaryCount G S) :
    boundaryFaceForm V G S τ P oN inA = 0 := by
  funext y
  have hlim (q : ℕ) (v : Fin q → EuclideanSpace ℝ (Fin n))
      (u : ConfigurationVector n k' (boundaryCount G S)) :
      limUnder (𝓝[>] 0) (fun t => boundaryFaceIntegrand V G S τ P y v t u) = 0 := by
    have hz (c : Fin (boundaryCount G S))
        (h : ∀ᶠ z in 𝓝 y,
          (boundaryForm (l := [S.get ((boundaryPositions G S).get c)]) 0 z).2 = 0) :
        ∀ᶠ t in 𝓝[>] 0, (0 : ℝ) = boundaryFaceIntegrand V G S τ P y v t u := by
      have hy : Tendsto (fun t => (collapsePoints G y t (0, u)).2 c) (𝓝[>] 0) (𝓝 y) := by
        have h0 : Continuous fun t : ℝ => extChartAt (𝓡 n) y y + (0 + t • u.2 c) := by fun_prop
        have h1 := (continuousAt_extChartAt_symm (I := 𝓡 n) y).tendsto.comp
          (h0.tendsto' 0 _ (by simp))
        rw [extChartAt_to_inv] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      filter_upwards [hy.eventually h] with t ht
      refine (BVBFV.wedgeValue_eq_zero_of_mem (List.mem_map.2 ⟨_, List.mem_append.2 (Or.inl
        (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨c, List.mem_finRange c, rfl⟩)))),
        Sigma.ext rfl (heq_of_eq (ContinuousAlternatingMap.ext fun w => ?_))⟩) _).symm
      exact DFunLike.congr_fun ht _
    have hlt : (boundaryPositions G S).get ⟨0, one_pos.trans hc⟩ <
        (boundaryPositions G S).get ⟨1, hc⟩ :=
      List.pairwise_iff_get.1 ((List.pairwise_lt_finRange _).filter _) _ _ (Fin.mk_lt_mk.2 one_pos)
    rcases List.pairwise_iff_get.1 hS _ _ hlt y with h | h <;>
      exact (tendsto_const_nhds.congr' (hz _ h)).limUnder_eq
  unfold boundaryFaceForm
  classical
  refine ite_eq_right_iff.2 fun _ => ?_
  simp only [hlim, integral_zero, mul_zero]
  have h0 : ∃ β : EuclideanSpace ℝ (Fin n) [⋀^Fin (boundaryFaceDegree V G S τ P)]→L[ℝ] ℝ,
    ∀ v, β v = 0 := ⟨0, fun _ => rfl⟩
  exact (dif_pos h0).trans (ContinuousAlternatingMap.ext h0.choose_spec)

/-- A subgraph that collapses at the `A`-part has at least two boundary fields, if these have one
letter each. -/
private theorem one_lt_boundaryCount [Fintype ι] {b : Basis ι ℝ 𝔤} {τ : Fin (k' + 1) → ι × ι × ι}
    {P : HalfEdge (Interaction.bf n M b) G τ S → Option (HalfEdge (Interaction.bf n M b) G τ S)}
    (hP : IsCollapsedGraph (Interaction.bf n M b) G τ S true P)
    (hS : ∀ c, ∃ j, blockAt G S c = (true, [j])) : 1 < boundaryCount G S := by
  have hl (c : Fin (boundaryCount G S)) : (blockAt G S c).2.length = 1 := by
    obtain ⟨j, hj⟩ := hS c
    rw [hj, List.length_singleton]
  -- the places of a `B` and of an `A`
  let e : Fin (k' + 1) ⊕ Fin (boundaryCount G S) → HalfEdge (Interaction.bf n M b) G τ S :=
    Sum.elim (fun v => Sum.inl ⟨v, (0 : Fin 3)⟩) fun c =>
      Sum.inr ⟨c, ⟨0, one_pos.trans_eq (hl c).symm⟩⟩
  let h (s : Fin (k' + 1) × Fin 2) : HalfEdge (Interaction.bf n M b) G τ S :=
    Sum.inl ⟨s.1, (s.2.succ : Fin 3)⟩
  have hT (s) : ∃ x, x ≠ Sum.inl s.1 ∧ P (h s) = some (e x) := by
    obtain ⟨i, hi⟩ : ∃ i, (h s).field = Sum.inl i := by
      obtain ⟨v, p⟩ := s
      fin_cases p <;> exact ⟨_, rfl⟩
    rcases hh : P (h s) with _ | h'
    · obtain ⟨j, hj⟩ := hP.2 _ hh
      exact absurd (hi.symm.trans hj) Sum.inl_ne_inr
    obtain ⟨hf, hv⟩ := (hP.1 _ _ hh).2
    obtain ⟨j, hj⟩ : ∃ j, h'.field = Sum.inr j := by
      rcases hf with ⟨j, -, hj⟩ | ⟨j, hj, -⟩
      · exact ⟨j, hj⟩
      · exact absurd (hi.symm.trans hj) Sum.inl_ne_inr
    clear hh hf
    rcases h' with ⟨v, p⟩ | ⟨c, p⟩
    · refine ⟨Sum.inl v, fun h => hv _ _ rfl rfl (Sum.inl_injective h).symm, ?_⟩
      clear hv
      revert p
      show ∀ p : Fin 3, _
      intro p
      fin_cases p
      · exact fun _ => rfl
      · exact fun h => absurd h Sum.inl_ne_inr
      · exact fun h => absurd h Sum.inl_ne_inr
    · exact ⟨Sum.inr c, Sum.inr_ne_inl, congrArg (fun p => some (Sum.inr (Sigma.mk c p)))
        (Fin.ext (Nat.lt_one_iff.1 (p.2.trans_eq (hl c))))⟩
  choose T hT hPT using hT
  have hinj : Function.Injective T := by
    intro s s' hs
    have h1 := hPT s
    rw [hs] at h1
    have h2 := Sum.inl_injective (Option.some_injective _
      ((hP.1 _ _ h1).1.symm.trans (hP.1 _ _ (hPT s')).1))
    obtain ⟨v, p⟩ := s
    obtain ⟨v', p'⟩ := s'
    obtain ⟨rfl, h3⟩ := Sigma.mk.inj h2
    exact congrArg (Prod.mk v) (Fin.succ_injective _ (eq_of_heq h3))
  have hcard := Fintype.card_le_of_injective T hinj
  by_contra hc
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum] at hcard
  obtain rfl : k' = 0 := by omega
  have hr (p : Fin 2) : ∃ c, T (0, p) = Sum.inr c := by
    rcases hx : T (0, p) with v | c
    · exact absurd (hx.trans (congrArg _ (Subsingleton.elim (α := Fin 1) _ _))) (hT (0, p))
    · exact ⟨c, rfl⟩
  choose c hr using hr
  have := Fintype.card_le_of_injective c fun p p' hp =>
    (Prod.mk.inj (hinj ((hr p).trans ((congrArg _ hp).trans (hr p').symm)))).2
  simp only [Fintype.card_fin] at this
  exact hc this

variable [T2Space N] [CompactSpace N]

/-- The form zero in the place of a collapse gives zero. -/
private theorem collapsedValue_zero {oN : Manifold.Orientation (𝓡 n) N} {inA : Bool} {J : List ι}
    {q : ℕ} {F : List (G.variables ι).Point → StateRing}
    (hF : ∀ (c : (G.variables ι).Index) (l : List (G.variables ι).Point), F (⟨c, 0⟩ :: l) = 0)
    (l : List (G.variables ι).Point) : collapsedValue G oN inA J q 0 F l = 0 := by
  have h0 (r : StateRing) : constantCoefficient ((Manifold.integral (𝓡 n) oN
      (0 : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) : ℝ) : ℂ) 0 * r = 0 := by
    have h : Manifold.integral (𝓡 n) oN
        (0 : (y : N) → TangentSpace (𝓡 n) y [⋀^Fin q]→L[ℝ] ℝ) = 0 := by
      unfold Manifold.integral
      split_ifs
      · exact finsum_eq_zero_of_forall_eq_zero fun c =>
          integral_eq_zero_of_ae (.of_forall fun y => smul_zero _)
      · rfl
    simp [h, constantCoefficient, hbarMonomial]
  unfold collapsedValue
  split_ifs
  · exact hF _ _
  · rfl
  · refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
    simp only [Pi.zero_apply, ite_self]
    exact h0 _
  · exact h0 _

/-- **No collapses on boundary fields with disjoint supports.**  Where the whole boundary is in the
`A`-representation the perturbation of the boundary operator of non-abelian BF theory gives zero on
boundary fields of one letter with disjoint supports. -/
theorem perturbativeBoundaryOperator_eq_zero_of_disjoint [Fintype ι] (b : Basis ι ℝ 𝔤)
    (G : GaugeData n M N) (hG : G.aPart = Set.univ) (oN : Manifold.Orientation (𝓡 n) N) {m : ℕ}
    (i : Fin m → ι) (q : Fin m → ℕ) (α : ∀ a, sideForms n N G.aPart (q a))
    (hα : ∀ a a', a ≠ a' → ∀ y, (∀ᶠ z in 𝓝 y, (α a).1 z = 0) ∨ ∀ᶠ z in 𝓝 y, (α a').1 z = 0)
    (F : List (G.variables ι).Point → StateRing)
    (hF : ∀ (c : (G.variables ι).Index) (l : List (G.variables ι).Point), F (⟨c, 0⟩ :: l) = 0) :
    perturbativeBoundaryOperator (Interaction.bf n M b) G oN F (List.ofFn fun a =>
      (⟨Sum.inr (true, ⟨[i a], List.cons_ne_nil _ _⟩, q a), α a⟩ : (G.variables ι).Point)) = 0 := by
  classical
  set l : List (G.variables ι).Point := List.ofFn fun a =>
    (⟨Sum.inr (true, ⟨[i a], List.cons_ne_nil _ _⟩, q a), α a⟩ : (G.variables ι).Point)
  have h (k' : ℕ) : collapseTerm (Interaction.bf n M b) G oN k' F l = 0 := by
    refine Finset.sum_eq_zero fun inA _ => Finset.sum_eq_zero fun A _ =>
      Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun P hP => mul_eq_zero_of_right _ ?_
    have hP := (Finset.mem_filter.1 hP).2
    have hA := (List.filter_sublist (p := fun a => decide (a ∈ A))
      (l := List.finRange l.length)).map l.get
    rw [List.map_get_finRange] at hA
    refine (congrArg (fun σ => collapsedValue G oN inA _ _ σ F _) ?_).trans
      (collapsedValue_zero hF _)
    rcases inA
    · exact funext fun y => if_neg fun h => h.1 (hG ▸ Set.mem_univ y)
    · refine boundaryFaceForm_eq_zero oN true
        ((List.pairwise_ofFn.2 fun a a' h y => hα a a' h.ne y).sublist hA)
        (one_lt_boundaryCount hP fun c => ?_)
      obtain ⟨a, ha⟩ := List.mem_ofFn.1
        (hA.subset (List.get_mem _ ((boundaryPositions G _).get c)))
      exact ⟨i a, by rw [blockAt, ← ha]; rfl⟩
  ext1 K
  simp [perturbativeBoundaryOperator, h]

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
