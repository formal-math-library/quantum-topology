/-
Grid homology: the tilde version in explicit form, the versions with variables set to zero as
homology of quotient complexes, finite generation.
-/
import Canon.Grid.Homology
import Canon.Lemmas.Grid.BlockedBoundary
import Canon.Lemmas.Homology.Subquotient
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Grid homology: the complex of grid states, quotients by variables

Let `G` be a grid diagram.

* `Grid.Diagram.nonempty_blockedHomology_univ_linearEquiv`: with all variables set to zero, grid
  homology is the homology of the free module on the grid states with the differential counting
  the empty rectangles that contain no `O` and no `X`.
* `Grid.Diagram.nonempty_blockedHomology_linearEquiv_mapQ`: with the variables of a set `Z` of
  columns set to zero, grid homology is the homology of the quotient of the complex with no
  variable set to zero by the multiples of the variables of `Z`.
* `Grid.Diagram.finite_gridHomology`: over a Noetherian ring, each grid homology group is
  finitely generated.
-/

namespace Grid

namespace Diagram

variable {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k]

/-- **The tilde complex.**  With all variables set to zero, the grid homology group of bidegree
`(d, s)` is the homology of the free module on the grid states with the differential counting the
empty rectangles that contain no `X` and no `O`: the cycles among the combinations of the states
`x` with `M(x) = d` and `A(x) = s`, modulo the boundaries of the combinations of the states with
`M(x) = d + 1` and `A(x) = s`. -/
theorem nonempty_blockedHomology_univ_linearEquiv (S : EmptyRectB n → ℤˣ) (d : ℤ)
    (s : G.Component → ℚ) :
    Nonempty (G.blockedHomology k S Finset.univ d s ≃ₗ[k]
      cyclesModBoundaries
        (Finsupp.linearCombination k fun x : Equiv.Perm (Fin n) =>
          ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n =>
            r.src = x ∧ (∀ i, r.rect.chain (i, G.X i) = 0) ∧ ∀ i, r.rect.chain (i, G.O i) = 0),
            Finsupp.single r.tgt (((S r : ℤ) : k)))
        (Finsupp.supported k k {x : Equiv.Perm (Fin n) | G.maslov x = d ∧ G.alexander x = s})
        (Finsupp.supported k k
          {x : Equiv.Perm (Fin n) | G.maslov x = d + 1 ∧ G.alexander x = s})) := by
  classical
  let J : (Equiv.Perm (Fin n) →₀ k) →ₗ[k] ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :=
    Finsupp.lmapDomain k k fun x : Equiv.Perm (Fin n) => (x, (0 : Fin n → ℕ))
  have hJ1 : ∀ (x : Equiv.Perm (Fin n)) (c : k),
      J (Finsupp.single x c) = Finsupp.single (x, 0) c := fun x c => Finsupp.mapDomain_single
  have hJ : Function.Injective J :=
    Finsupp.mapDomain_injective fun x y h => (Prod.mk.inj h).1
  have hcomm : ∀ w, G.blockedBoundary k S Finset.univ (J w) =
      J (Finsupp.linearCombination k (fun x : Equiv.Perm (Fin n) =>
        ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n =>
          r.src = x ∧ (∀ i, r.rect.chain (i, G.X i) = 0) ∧ ∀ i, r.rect.chain (i, G.O i) = 0),
          Finsupp.single r.tgt (((S r : ℤ) : k))) w) := by
    intro w
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
    | single x c =>
      rw [hJ1, blockedBoundary_single, Finsupp.linearCombination_single, Finset.smul_sum, map_sum]
      refine Finset.sum_congr (by ext r; simp) fun r hr => ?_
      obtain ⟨-, -, hO⟩ := (Finset.mem_filter.1 hr).2
      have h0 : G.rectExponent r.rect = 0 :=
        funext fun i => G.rectExponent_eq_zero (hO i)
      rw [h0, add_zero, Finsupp.smul_single, smul_eq_mul, hJ1]
  have hset : ∀ d' : ℤ, (fun x : Equiv.Perm (Fin n) => (x, (0 : Fin n → ℕ))) ''
      {x | G.maslov x = d' ∧ G.alexander x = s} =
      {g | (∀ i ∈ (Finset.univ : Finset (Fin n)), g.2 i = 0) ∧ G.generatorDegree g = (d', s)} := by
    intro d'
    ext ⟨x, m⟩
    simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.mk.injEq, Finset.mem_univ, forall_true_left]
    constructor
    · rintro ⟨y, ⟨hM, hA⟩, rfl, rfl⟩
      exact ⟨fun _ => rfl, by rw [G.generatorDegree_zero, hM, hA]⟩
    · rintro ⟨h0, hdeg⟩
      have hm : m = 0 := funext h0
      subst hm
      rw [G.generatorDegree_zero] at hdeg
      exact ⟨x, ⟨(Prod.ext_iff.1 hdeg).1, (Prod.ext_iff.1 hdeg).2⟩, rfl, rfl⟩
  have key := Submodule.nonempty_subquotient_linearEquiv_of_injective
    (G.blockedBoundary k S Finset.univ) _ J hJ hcomm
    (Finsupp.supported k k {x : Equiv.Perm (Fin n) | G.maslov x = d ∧ G.alexander x = s})
    (Finsupp.supported k k {x : Equiv.Perm (Fin n) | G.maslov x = d + 1 ∧ G.alexander x = s})
  rw [Finsupp.lmapDomain_supported, Finsupp.lmapDomain_supported, hset, hset] at key
  obtain ⟨e⟩ := key
  exact ⟨e.symm⟩

/-- The span of the generators `U^m x` in which a variable of a column of `Z` occurs is stable
under the blocked differentials. -/
theorem supported_variable_le_comap (S : EmptyRectB n → ℤˣ) (Z Z' : Finset (Fin n)) :
    Finsupp.supported k k {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | ∃ i ∈ Z, g.2 i ≠ 0} ≤
      (Finsupp.supported k k
        {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | ∃ i ∈ Z, g.2 i ≠ 0}).comap
          (G.blockedBoundary k S Z') := by
  intro u hu
  rw [Submodule.mem_comap]
  refine Finsupp.map_mem_of_single_mem (G.blockedBoundary k S Z') _ _ (fun g hg => ?_) hu
  rw [blockedBoundary_single]
  refine Submodule.sum_mem _ fun r _ => Finsupp.single_mem_supported k _ ?_
  obtain ⟨i, hi, hne⟩ := hg
  refine ⟨i, hi, ?_⟩
  simp only [Pi.add_apply]
  omega

/-- **Setting variables to zero, as a quotient.**  The grid homology group of bidegree `(d, s)`
in which the variables of the columns in `Z` are set to zero is the homology, in that bidegree,
of the quotient of the complex with no variable set to zero by the span of the generators `U^m x`
in which a variable of `Z` occurs: the cycles of the induced differential among the classes of
the combinations of generators of bidegree `(d, s)`, modulo the boundaries of the classes of the
combinations of generators of bidegree `(d + 1, s)`. -/
theorem nonempty_blockedHomology_linearEquiv_mapQ (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n))
    (d : ℤ) (s : G.Component → ℚ) :
    Nonempty (G.blockedHomology k S Z d s ≃ₗ[k]
      cyclesModBoundaries
        (Submodule.mapQ _ _ (G.blockedBoundary k S ∅) (G.supported_variable_le_comap k S Z ∅))
        ((G.gradedPiece k ∅ d s).map (Submodule.mkQ (Finsupp.supported k k
          {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | ∃ i ∈ Z, g.2 i ≠ 0})))
        ((G.gradedPiece k ∅ (d + 1) s).map (Submodule.mkQ (Finsupp.supported k k
          {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | ∃ i ∈ Z, g.2 i ≠ 0})))) := by
  classical
  set T : Set (Equiv.Perm (Fin n) × (Fin n → ℕ)) := {g | ∀ i ∈ Z, g.2 i = 0} with hT
  set Tc : Set (Equiv.Perm (Fin n) × (Fin n → ℕ)) := {g | ∃ i ∈ Z, g.2 i ≠ 0} with hTc
  have hTTc : ∀ g, g ∈ T ↔ g ∉ Tc := by
    intro g
    simp only [hT, hTc, Set.mem_ofPred_eq, not_exists, not_and, not_not]
  let π : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
      ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :=
    (Finsupp.supported k k T).subtype ∘ₗ Finsupp.restrictDom k k T
  have hπ : ∀ (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k)
      (g : Equiv.Perm (Fin n) × (Fin n → ℕ)), π v g = if g ∈ T then v g else 0 := fun v g => rfl
  have hπF : ∀ v, π v ∈ Finsupp.supported k k T := fun v => (Finsupp.restrictDom k k T v).2
  have hπU : ∀ v, v - π v ∈ Finsupp.supported k k Tc := by
    intro v g hg
    rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.sub_apply, hπ] at hg
    by_contra hgc
    rw [if_pos ((hTTc g).2 hgc), sub_self] at hg
    exact hg rfl
  have hFU : ∀ v ∈ Finsupp.supported k k T, v ∈ Finsupp.supported k k Tc → v = 0 := by
    intro v hv hv'
    ext g
    by_contra hg
    have hgs : g ∈ v.support := Finsupp.mem_support_iff.2 hg
    exact (hTTc g).1 (hv hgs) (hv' hgs)
  have hπP : ∀ (D : Set (Equiv.Perm (Fin n) × (Fin n → ℕ))),
      ∀ v ∈ Finsupp.supported k k D, π v ∈ Finsupp.supported k k D := by
    intro D v hv g hg
    refine hv ?_
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hg ⊢
    intro h0
    apply hg
    rw [hπ, h0, ite_self]
  have hpos : ∀ (r : EmptyRectB n) (i : Fin n), r.rect.chain (i, G.O i) ≠ 0 →
      G.rectExponent r.rect i ≠ 0 := by
    intro r i hne h0
    have h1 := G.rectExponent_cast r.rect i
    rw [h0] at h1
    exact hne h1.symm
  have h1 : ∀ v ∈ Finsupp.supported k k T,
      G.blockedBoundary k S ∅ v - G.blockedBoundary k S Z v ∈ Finsupp.supported k k Tc := by
    intro v hv
    refine Finsupp.map_mem_of_single_mem (G.blockedBoundary k S ∅ - G.blockedBoundary k S Z) T _
      (fun g hg => ?_) hv
    rw [LinearMap.sub_apply, blockedBoundary_single, blockedBoundary_single]
    have hsub : Finset.univ.filter (fun r : EmptyRectB n => r.src = g.1 ∧
        (∀ i, r.rect.chain (i, G.X i) = 0) ∧ ∀ i ∈ Z, r.rect.chain (i, G.O i) = 0) ⊆
        Finset.univ.filter (fun r : EmptyRectB n => r.src = g.1 ∧
          (∀ i, r.rect.chain (i, G.X i) = 0) ∧
            ∀ i ∈ (∅ : Finset (Fin n)), r.rect.chain (i, G.O i) = 0) := by
      intro r hr
      rw [Finset.mem_filter] at hr ⊢
      exact ⟨hr.1, hr.2.1, hr.2.2.1, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    refine Submodule.sum_mem _ fun r hr => Finsupp.single_mem_supported k _ ?_
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hr
    obtain ⟨⟨-, hsrc, hX, -⟩, hnot⟩ := hr
    have hex : ∃ i ∈ Z, r.rect.chain (i, G.O i) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hnot ⟨Finset.mem_univ r, hsrc, hX, hcon⟩
    obtain ⟨i, hi, hne⟩ := hex
    refine ⟨i, hi, ?_⟩
    have := hpos r i hne
    simp only [Pi.add_apply]
    omega
  have h2 : ∀ v ∈ Finsupp.supported k k T,
      G.blockedBoundary k S Z v ∈ Finsupp.supported k k T := by
    intro v hv
    refine Finsupp.map_mem_of_single_mem (G.blockedBoundary k S Z) T _ (fun g hg => ?_) hv
    rw [blockedBoundary_single]
    refine Submodule.sum_mem _ fun r hr => Finsupp.single_mem_supported k _ ?_
    obtain ⟨-, -, hO⟩ := (Finset.mem_filter.1 hr).2
    intro i hi
    simp only [Pi.add_apply]
    rw [hg i hi, G.rectExponent_eq_zero (hO i hi)]
  have h3 : ∀ u ∈ Finsupp.supported k k Tc,
      G.blockedBoundary k S ∅ u ∈ Finsupp.supported k k Tc :=
    fun u hu => G.supported_variable_le_comap k S Z ∅ hu
  have hpiece : ∀ d' : ℤ, G.gradedPiece k ∅ d' s ⊓ Finsupp.supported k k T =
      G.gradedPiece k Z d' s := by
    intro d'
    unfold gradedPiece
    rw [← Finsupp.supported_inter]
    congr 1
    ext g
    simp only [hT, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.notMem_empty, false_imp_iff,
      implies_true, true_and]
    exact and_comm
  have key := Submodule.nonempty_subquotient_linearEquiv_of_retraction
    (G.blockedBoundary k S ∅) (G.blockedBoundary k S Z) π
    (Finsupp.supported k k T) (Finsupp.supported k k Tc)
    (G.gradedPiece k ∅ d s) (G.gradedPiece k ∅ (d + 1) s) hπF hπU hFU
    (hπP _) (hπP _) h1 h2 h3
  rw [hpiece, hpiece] at key
  obtain ⟨e₁⟩ := key
  obtain ⟨e₂⟩ := Submodule.nonempty_subquotient_linearEquiv_mapQ (G.blockedBoundary k S ∅)
    (Finsupp.supported k k Tc) (G.gradedPiece k ∅ d s) (G.gradedPiece k ∅ (d + 1) s)
    (G.supported_variable_le_comap k S Z ∅)
  exact ⟨e₁.trans e₂⟩

/-- There are finitely many generators `U^m x` of a given bidegree: the Maslov grading bounds the
total exponent. -/
theorem finite_setOf_generatorDegree_eq (d : ℤ) (s : G.Component → ℚ) :
    {g : Equiv.Perm (Fin n) × (Fin n → ℕ) | G.generatorDegree g = (d, s)}.Finite := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ x : Equiv.Perm (Fin n), (G.maslov x - d).natAbs ≤ B :=
    ⟨Finset.univ.sup fun x : Equiv.Perm (Fin n) => (G.maslov x - d).natAbs, fun x =>
      Finset.le_sup (f := fun x : Equiv.Perm (Fin n) => (G.maslov x - d).natAbs)
        (Finset.mem_univ x)⟩
  refine Set.Finite.subset (Set.Finite.prod (Set.finite_univ (α := Equiv.Perm (Fin n)))
    (Set.Finite.pi' fun _ : Fin n => Set.finite_Iic B)) ?_
  rintro ⟨x, m⟩ hg
  refine ⟨Set.mem_univ _, fun i => ?_⟩
  have h1 : G.maslov x - 2 * ∑ j, (m j : ℤ) = d := congrArg Prod.fst hg
  have h2 := hB x
  have h3 : (m i : ℤ) ≤ ∑ j, (m j : ℤ) :=
    Finset.single_le_sum (f := fun j => (m j : ℤ)) (fun j _ => Int.natCast_nonneg _)
      (Finset.mem_univ i)
  change m i ≤ B
  omega

/-- **Each grid homology group is finitely generated** over a Noetherian ring of coefficients:
there are finitely many generators in each bidegree. -/
theorem finite_gridHomology [IsNoetherianRing k] (S : EmptyRectB n → ℤˣ) (Z : Finset (Fin n))
    (d : ℤ) (s : G.Component → ℚ) : Module.Finite k (G.gridHomology k S Z d s) := by
  classical
  have hfin : {g : Equiv.Perm (Fin n) × (Fin n → ℕ) |
      (∀ i ∈ Z, g.2 i = 0) ∧ G.generatorDegree g = (d, s)}.Finite :=
    (G.finite_setOf_generatorDegree_eq d s).subset fun g hg => hg.2
  have : Finite ↥{g : Equiv.Perm (Fin n) × (Fin n → ℕ) |
      (∀ i ∈ Z, g.2 i = 0) ∧ G.generatorDegree g = (d, s)} := hfin
  have h1 : Module.Finite k ↥(G.gradedPiece k Z d s) :=
    Module.Finite.equiv (Finsupp.supportedEquivFinsupp _).symm
  have h2 : IsNoetherian k ↥(G.gradedPiece k Z d s) :=
    isNoetherian_of_isNoetherianRing_of_finite k ↥(G.gradedPiece k Z d s)
  have h3 : IsNoetherian k ↥(LinearMap.ker (G.gridBoundary k S Z) ⊓ G.gradedPiece k Z d s) :=
    isNoetherian_of_le inf_le_right
  change Module.Finite k (cyclesModBoundaries (G.gridBoundary k S Z) (G.gradedPiece k Z d s)
    (G.gradedPiece k Z (d + 1) s))
  infer_instance

end Diagram

end Grid
