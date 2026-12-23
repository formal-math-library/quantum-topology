import Canon.Lemmas.AlgebraicTopology.KanRealization.Product
import Canon.Lemmas.Links2.CoherentDiagram.Chain
import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate

/-!
# The realisation of the nerve of the paths is the cube

For a finite linear order `J` the map `chainMap i j` from the nerve of the paths from `i` to `j` to
the singular simplices of the cube is adjoint to a homeomorphism of the realisation with the cube.

* `cubeHomeomorph i j`: this homeomorphism.
-/

universe v

open CategoryTheory Opposite Simplicial

namespace Published2.TopologicalThickening

variable {J : Type v} [LinearOrder J]

/-- The subsets of a chain of paths. -/
def chainSets {i j : J} {n : ℕ} (σ : ComposableArrows (SimplicialThickening.Path i j) n)
    (r : Fin (n + 1)) : Set J :=
  (σ.obj r).I

theorem monotone_chainSets {i j : J} {n : ℕ}
    (σ : ComposableArrows (SimplicialThickening.Path i j) n) : Monotone (chainSets σ) :=
  fun _ _ h => (σ.map (homOfLE h)).1.1.1

private theorem hom_subsingleton {i j : J} (p q : SimplicialThickening.Path i j) :
    Subsingleton (p ⟶ q) :=
  ⟨fun _ _ => InducedCategory.hom_ext (Subsingleton.elim _ _)⟩

theorem eq_of_chainSets_eq {i j : J} {n : ℕ}
    {σ τ : ComposableArrows (SimplicialThickening.Path i j) n} (h : chainSets σ = chainSets τ) :
    σ = τ :=
  CategoryTheory.Functor.ext (fun r => SimplicialThickening.Path.ext (congrFun h r)) fun _ _ _ =>
    (hom_subsingleton _ _).elim _ _

/-- The subsets of a nondegenerate simplex are different. -/
theorem strictMono_chainSets {i j : SimplicialThickening J} {n : ℕ}
    (σ : (i ⟶[SSet.{v}] j).nonDegenerate n) :
    StrictMono (chainSets (i := i.as) (j := j.as) σ.1) := by
  let F : SimplicialThickening.Path i.as j.as ⥤ Set J :=
    { obj p := p.I
      map f := f.1 }
  have hF : ∀ d : SimplexCategoryᵒᵖ, Function.Injective ((nerveMap F).app d) := by
    intro d σ τ h
    refine eq_of_chainSets_eq (funext fun r => ?_)
    exact congrArg (fun s : ComposableArrows (Set J) d.unop.len => s.obj r) h
  have : ∀ d, Mono ((nerveMap F).app d) := fun d => (mono_iff_injective _).2 (hF d)
  have : Mono (nerveMap F) := NatTrans.mono_of_mono_app _
  have h := (SSet.nonDegenerate_iff_of_mono (nerveMap F) σ.1).2 σ.2
  exact (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).1 h

/-- Chains with positive weights are determined by the weights of the elements. -/
theorem chain_unique {α : Type*} [PartialOrder α] [Fintype α] {k k' : ℕ} {c : Fin (k + 1) → α}
    {c' : Fin (k' + 1) → α} (hc : StrictMono c) (hc' : StrictMono c') {w : stdSimplex ℝ (Fin (k + 1))}
    {w' : stdSimplex ℝ (Fin (k' + 1))} (hw : ∀ r, 0 < w r) (hw' : ∀ r, 0 < w' r)
    (h : stdSimplex.map c w = stdSimplex.map c' w') : ∃ hk : k = k', hk ▸ c = c' ∧ hk ▸ w = w' := by
  classical
  have hpos : ∀ {m : ℕ} (d : Fin (m + 1) → α) (v : stdSimplex ℝ (Fin (m + 1))), (∀ r, 0 < v r) →
      ∀ a, (0 < stdSimplex.map d v a ↔ a ∈ Set.range d) := by
    intro m d v hv a
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
      Finset.sum_pos_iff_of_nonneg fun j _ => stdSimplex.zero_le v j]
    exact ⟨fun ⟨j, hj, _⟩ => ⟨j, (Finset.mem_filter.1 hj).2⟩,
      fun ⟨j, hj⟩ => ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩, hv j⟩⟩
  have hrange : Set.range c = Set.range c' := by
    ext a
    rw [← hpos c w hw, ← hpos c' w' hw', h]
  have hk : k = k' := by
    have := congrArg Nat.card (congrArg Set.Elem hrange)
    rw [Nat.card_range_of_injective hc.injective, Nat.card_range_of_injective hc'.injective] at this
    simpa using this
  subst hk
  obtain rfl : c = c' := (hc.range_inj hc').1 hrange
  have key : ∀ v : stdSimplex ℝ (Fin (k + 1)), ∀ r, stdSimplex.map c v (c r) = v r := by
    intro v r
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    exact (Finset.sum_congr (by ext; simp [hc.injective.eq_iff]) fun _ _ => rfl).trans
      (Finset.sum_singleton _ r)
  exact ⟨rfl, rfl, stdSimplex.ext (funext fun r => by rw [← key w, ← key w', h])⟩

/-- The weight of the members of a chain that contain a set is the least value on this set. -/
theorem exists_sum_eq [Finite J] {i j : J} {n : ℕ}
    (σ : ComposableArrows (SimplicialThickening.Path i j) n) (x : stdSimplex ℝ (Fin (n + 1)))
    {B : Set J} (hB : B.Nonempty) :
    ∃ b ∈ B, (∀ r, B ⊆ chainSets σ r ↔ b ∈ chainSets σ r) ∧
      ∀ b' ∈ B, (Cube.ofChain σ x).1 b ≤ (Cube.ofChain σ x).1 b' := by
  classical
  obtain ⟨b, hb, hmin⟩ := Set.exists_min_image B
    (fun b => (Finset.univ.filter fun r => b ∈ chainSets σ r).card) (Set.toFinite B) hB
  have hle : ∀ b' ∈ B, ∀ r, b ∈ chainSets σ r → b' ∈ chainSets σ r := by
    intro b' hb' r hr
    by_contra hr'
    refine (hmin b' hb').not_gt (Finset.card_lt_card ⟨fun s hs => ?_, fun h => hr' ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      rcases le_total s r with h | h
      · exact absurd (monotone_chainSets σ h hs) hr'
      · exact monotone_chainSets σ h hr
    · simpa using h (by simpa using hr)
  refine ⟨b, hb, fun r => ⟨fun h => h hb, fun h b' hb' => hle b' hb' r h⟩, fun b' hb' => ?_⟩
  refine Subtype.coe_le_coe.1 ((Cube.coe_ofChain σ x b).trans_le (le_of_le_of_eq ?_
    (Cube.coe_ofChain σ x b').symm))
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) fun r _ _ => stdSimplex.zero_le x r
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hle b' hb' r (Finset.mem_filter.1 hr).2⟩

/-- A point of the cube determines the weights of the members of its chains. -/
theorem map_chainSets_eq [Finite J] [Fintype (Set J)] {i j : J} {n m : ℕ}
    (σ : ComposableArrows (SimplicialThickening.Path i j) n) (x : stdSimplex ℝ (Fin (n + 1)))
    (τ : ComposableArrows (SimplicialThickening.Path i j) m) (y : stdSimplex ℝ (Fin (m + 1)))
    (h : Cube.ofChain σ x = Cube.ofChain τ y) :
    stdSimplex.map (chainSets σ) x = stdSimplex.map (chainSets τ) y := by
  classical
  refine stdSimplex.ext (SSet.eq_of_sum_le_eq (α := (Set J)ᵒᵈ) fun B => ?_)
  refine (SSet.sum_le_map (α := (Set J)ᵒᵈ) (chainSets σ) x B).trans
    (Eq.trans ?_ (SSet.sum_le_map (α := (Set J)ᵒᵈ) (chainSets τ) y B).symm)
  rcases Set.eq_empty_or_nonempty (OrderDual.ofDual B) with hB | hB
  · have hle : ∀ A : (Set J)ᵒᵈ, A ≤ B := fun A => hB.trans_subset (Set.empty_subset _)
    exact (Finset.sum_congr (Finset.filter_true_of_mem fun r _ => hle (chainSets σ r))
      fun _ _ => rfl).trans ((stdSimplex.sum_eq_one x).trans ((stdSimplex.sum_eq_one y).symm.trans
        (Finset.sum_congr (Finset.filter_true_of_mem fun r _ => hle (chainSets τ r))
          fun _ _ => rfl).symm))
  · obtain ⟨b, hb, hσ, hmin⟩ := exists_sum_eq σ x hB
    obtain ⟨b', hb', hτ, hmin'⟩ := exists_sum_eq τ y hB
    have e : (Cube.ofChain σ x).1 b = (Cube.ofChain τ y).1 b' :=
      le_antisymm ((hmin b' hb').trans_eq (by rw [h])) ((hmin' b hb).trans_eq (by rw [h]))
    have e' := congrArg Subtype.val e
    rw [Cube.coe_ofChain, Cube.coe_ofChain] at e'
    exact (Finset.sum_congr (Finset.filter_congr fun r _ => hσ r) fun _ _ => rfl).trans
      (e'.trans (Finset.sum_congr (Finset.filter_congr fun r _ => (hτ r).symm) fun _ _ => rfl))

/-- The sum of the last differences of a sequence. -/
theorem sum_filter_le_sub {n : ℕ} (f : Fin (n + 2) → ℝ) (a : Fin (n + 1)) :
    ∑ r with a ≤ r, (f r.succ - f r.castSucc) = f (Fin.last _) - f a.castSucc := by
  induction a using Fin.reverseInduction with
  | last =>
    rw [show (Finset.univ.filter (Fin.last n ≤ ·)) = {Fin.last n} by ext; simp [Fin.last_le_iff],
      Finset.sum_singleton, Fin.succ_last]
  | cast a ih =>
    have h : Finset.univ.filter (a.castSucc ≤ ·) =
        insert a.castSucc (Finset.univ.filter (a.succ ≤ ·)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
        Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      omega
    rw [h, Finset.sum_insert (by simp), ih]
    simp

/-- Every point of the cube lies in the simplex of a chain. -/
theorem exists_ofChain [Finite J] {i j : J} (p : Cube i j) :
    ∃ (n : ℕ) (σ : ComposableArrows (SimplicialThickening.Path i j) n)
      (x : stdSimplex ℝ (Fin (n + 1))), Cube.ofChain σ x = p := by
  classical
  have := Fintype.ofFinite J
  let u : J → ℝ := fun k => 1 - p.1 k
  let B : Finset ℝ := (Finset.univ.image u).filter (· < 1)
  have hu : ∀ k, 0 ≤ u k := fun k => sub_nonneg.2 (p.1 k).2.2
  have hi : u i = 0 := by simp [u, p.2.1]
  have hj : u j = 0 := by simp [u, p.2.2.1]
  have hB : (0 : ℝ) ∈ B := by simp only [B, Finset.mem_filter, Finset.mem_image]; exact ⟨⟨i, by simp, hi⟩, one_pos⟩
  obtain ⟨n, hn⟩ : ∃ n, B.card = n + 1 := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero_of_mem hB)
  let T := B.orderEmbOfFin hn
  have hT : ∀ r, T r ∈ B := fun r => B.orderEmbOfFin_mem hn r
  have hT0 : ∀ r, 0 ≤ T r := fun r => by
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (Finset.mem_filter.1 (hT r)).1
    exact hk ▸ hu k
  have hT1 : ∀ r, T r < 1 := fun r => (Finset.mem_filter.1 (hT r)).2
  have hTr : ∀ b ∈ B, ∃ r, T r = b := fun b hb => by
    have := B.range_orderEmbOfFin hn
    exact this.symm.subset hb
  have hne : ∀ {k r}, u k ≤ T r → p.1 k ≠ 0 := fun {k r} hk h =>
    hk.not_gt ((hT1 r).trans_eq (by simp [u, h]))
  let σ : ComposableArrows (SimplicialThickening.Path i j) n :=
    { obj r := ⟨{k | u k ≤ T r}, by simpa [hi] using hT0 r, by simpa [hj] using hT0 r,
        fun k hk => (p.2.2.2 k (hne hk)).1, fun k hk => (p.2.2.2 k (hne hk)).2⟩
      map {r s} h := ⟨⟨⟨fun k hk => hk.trans (T.monotone (leOfHom h))⟩⟩⟩ }
  let f : Fin (n + 2) → ℝ := Fin.snoc T 1
  have hf : ∀ a : Fin (n + 1), f a.castSucc = T a := fun a => Fin.snoc_castSucc _ _ _
  have hf1 : f (Fin.last _) = 1 := Fin.snoc_last _ _
  obtain ⟨z, hz⟩ := hTr 0 hB
  have hz0 : z = 0 := by
    refine le_antisymm ?_ (Fin.zero_le z)
    exact T.le_iff_le.1 (hz.trans_le (hT0 0))
  let x : stdSimplex ℝ (Fin (n + 1)) := ⟨fun r => f r.succ - f r.castSucc, fun r => by
      rw [sub_nonneg, hf]
      refine Fin.lastCases ?_ (fun r => ?_) r
      · rw [Fin.succ_last, hf1]
        exact (hT1 _).le
      · rw [Fin.succ_castSucc, hf]
        exact T.monotone (Fin.castSucc_le_succ r), by
      have := sum_filter_le_sub f 0
      rw [Finset.filter_true_of_mem fun r _ => Fin.zero_le r] at this
      rw [this, hf1, hf, ← hz0, hz, sub_zero]⟩
  refine ⟨n, σ, x, Subtype.ext (funext fun k => Subtype.ext ?_)⟩
  rw [Cube.coe_ofChain]
  change ∑ r with u k ≤ T r, (f r.succ - f r.castSucc) = _
  by_cases hk : u k < 1
  · obtain ⟨a, ha⟩ := hTr (u k) (Finset.mem_filter.2 ⟨Finset.mem_image_of_mem u (Finset.mem_univ k), hk⟩)
    simp only [← ha, T.le_iff_le]
    rw [sum_filter_le_sub, hf, hf1, ha, sub_sub_cancel]
  · rw [Finset.filter_false_of_mem fun r _ h => hk (h.trans_lt (hT1 r)), Finset.sum_empty]
    exact le_antisymm (p.1 k).2.1 (sub_nonneg.1 ((sub_nonneg.2 (not_lt.1 hk)).trans_eq (by simp [u])))

/-- The map from the realisation of the nerve of the paths to the cube. -/
noncomputable def realize (i j : SimplicialThickening J) :
    |(i ⟶[SSet.{v}] j)| ⟶ TopCat.of (Cube i.as j.as) :=
  (sSetTopAdj.homEquiv _ _).symm (chainMap i j)

theorem realize_simplexMap (i j : SimplicialThickening J) {n : ℕ} (σ : (i ⟶[SSet.{v}] j) _⦋n⦌)
    (x : stdSimplex ℝ (Fin (n + 1))) : realize i j (SSet.simplexMap σ x) = Cube.ofChain σ x := by
  rw [← SSet.toSSetObjEquiv_homEquiv, realize, Equiv.apply_symm_apply]
  rfl

theorem injective_realize [Finite J] (i j : SimplicialThickening J) :
    Function.Injective (realize i j) := by
  have := Fintype.ofFinite (Set J)
  intro a b hab
  obtain ⟨σ, x, hx, ha⟩ := SSet.exists_cell a
  obtain ⟨τ, y, hy, hb⟩ := SSet.exists_cell b
  generalize SSet.cellDim a = n at σ x hx ha
  generalize SSet.cellDim b = m at τ y hy hb
  subst ha hb
  rw [realize_simplexMap, realize_simplexMap] at hab
  obtain ⟨hk, hc, hw⟩ := chain_unique (strictMono_chainSets σ) (strictMono_chainSets τ) hx hy
    (map_chainSets_eq _ _ _ _ hab)
  have hnm : n = m := hk
  subst hnm
  obtain rfl : x = y := hw
  obtain rfl : σ = τ := Subtype.ext (eq_of_chainSets_eq hc)
  rfl

theorem surjective_realize [Finite J] (i j : SimplicialThickening J) :
    Function.Surjective (realize i j) := by
  intro p
  obtain ⟨n, σ, x, rfl⟩ := exists_ofChain (i := i.as) (j := j.as) p
  exact ⟨SSet.simplexMap (X := (i ⟶[SSet.{v}] j)) σ x, realize_simplexMap i j σ x⟩

theorem compactSpace_realization [Finite J] (i j : SimplicialThickening J) :
    CompactSpace |(i ⟶[SSet.{v}] j)| := by
  have : Finite (Σ n, (i ⟶[SSet.{v}] j).nonDegenerate n) := by
    refine Finite.of_injective (β := Set (Set J)) (fun p => Set.range (chainSets p.2.1)) ?_
    rintro ⟨n, σ⟩ ⟨m, τ⟩ h
    have hnm : n = m := by
      have := congrArg Nat.card (congrArg Set.Elem h)
      rw [Nat.card_range_of_injective (strictMono_chainSets σ).injective,
        Nat.card_range_of_injective (strictMono_chainSets τ).injective] at this
      simpa using this
    subst hnm
    obtain rfl : σ = τ := Subtype.ext (eq_of_chainSets_eq
      (((strictMono_chainSets σ).range_inj (strictMono_chainSets τ)).1 h))
    rfl
  refine ⟨?_⟩
  have h : Set.univ = ⋃ p : Σ n, (i ⟶[SSet.{v}] j).nonDegenerate n,
      Set.range (SSet.simplexMap p.2.1) := by
    refine (Set.eq_univ_of_forall fun x => ?_).symm
    obtain ⟨σ, y, -, hy⟩ := SSet.exists_cell x
    exact Set.mem_iUnion.2 ⟨⟨_, σ⟩, y, hy⟩
  rw [h]
  exact isCompact_iUnion fun p => isCompact_range (SSet.simplexMap p.2.1).continuous

/-- For a finite linear order the realisation of the nerve of the paths is the cube. -/
noncomputable def cubeHomeomorph [Finite J] (i j : SimplicialThickening J) :
    |(i ⟶[SSet.{v}] j)| ≃ₜ Cube i.as j.as :=
  have := compactSpace_realization i j
  have : T2Space (Cube i.as j.as) := inferInstanceAs (T2Space (Subtype _))
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (realize i j) ⟨injective_realize i j, surjective_realize i j⟩)
    (realize i j).hom.continuous

theorem cubeHomeomorph_simplexMap [Finite J] (i j : SimplicialThickening J) {n : ℕ}
    (σ : (i ⟶[SSet.{v}] j) _⦋n⦌) (x : stdSimplex ℝ (Fin (n + 1))) :
    cubeHomeomorph i j (SSet.simplexMap σ x) = Cube.ofChain σ x :=
  realize_simplexMap i j σ x

end Published2.TopologicalThickening
