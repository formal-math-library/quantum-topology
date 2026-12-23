import Canon.Lemmas.Combinatorics.FinePattern.Subdivision
import Canon.Lemmas.GroupTheory.RightAngledCoxeter.FreeInvolutions
import Canon.Lemmas.GroupTheory.RightAngledCoxeter.Tree
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Abelian subgroups of right-angled Coxeter groups

Killing one generator `v` exhibits the Coxeter group inside a semidirect product whose kernel is
a free product of groups of order two, one for each coset of the subgroup of the link of `v`. By
the action of a `ℤ²` on the tree of that free product and induction on a finite support, some
nontrivial element of it is conjugate to an element supported in the common neighbours of two
nonadjacent vertices; so there is no `ℤ²` without induced squares. The same induction shows that
an element of infinite order is conjugate to no other power of itself up to sign.

## Main results

* `SimpleGraph.exists_conj_inter_of_coxeterRetraction_conj`: malnormality of the link subgroups.
* `SimpleGraph.exists_isConj_common_neighbours`: where the `ℤ²` are.
* `SimpleGraph.not_zpow_independent_of_commute`: no `ℤ²` without induced squares.
* `SimpleGraph.natAbs_eq_of_isConj_zpow`: no Baumslag–Solitar relations.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

open SemidirectProduct

namespace SimpleGraph

variable {V : Type*} (D : SimpleGraph V)

/-- The elements whose retraction away from `v` is supported in the link of `v`. -/
noncomputable def linkSubgroup (v : V) : Subgroup D.coxeterMatrix.Group :=
  (D.coxeterRetraction (D.neighborSet v)).eqLocus (D.coxeterRetraction {v}ᶜ)

/-- The cosets which index the free factors of the kernel of the retraction away from `v`. -/
abbrev LinkCosets (v : V) : Type _ := D.coxeterMatrix.Group ⧸ D.linkSubgroup v

/-- The free product of groups of order two on the cosets of the link subgroup. -/
abbrev LinkFactor (v : V) : Type _ := (⊥ : SimpleGraph (D.LinkCosets v)).coxeterMatrix.Group

/-- The graph without edges on the cosets is invariant. -/
theorem linkInvariant (v : V) :
    CoxeterExtension.IsInvariant D.coxeterMatrix.Group (⊥ : SimpleGraph (D.LinkCosets v)) :=
  fun _ _ _ h => False.elim h

/-- The action on the free product through the permutations of the cosets. -/
noncomputable abbrev linkAction (v : V) : D.coxeterMatrix.Group →* MulAut (D.LinkFactor v) :=
  CoxeterExtension.autHom (D.linkInvariant v)

/-- The action sends the factor of a coset to the factor of its translate. -/
theorem linkAction_simple (v : V) (g : D.coxeterMatrix.Group) (i : D.LinkCosets v) :
    D.linkAction v g ((⊥ : SimpleGraph (D.LinkCosets v)).coxeterMatrix.toCoxeterSystem.simple i) =
      (⊥ : SimpleGraph (D.LinkCosets v)).coxeterMatrix.toCoxeterSystem.simple (g • i) :=
  CoxeterExtension.autHom_simple _ g i

variable {D} in
/-- The retraction to the link of `v` does not see the retraction away from `v`. -/
theorem coxeterRetraction_neighborSet_compl (v : V) (x : D.coxeterMatrix.Group) :
    D.coxeterRetraction (D.neighborSet v) (D.coxeterRetraction {v}ᶜ x) =
      D.coxeterRetraction (D.neighborSet v) x := by
  rw [coxeterRetraction_coxeterRetraction, Set.inter_eq_left.2]
  exact fun w hw => (D.ne_of_adj hw).symm

variable {D} in
/-- Membership of the link subgroup, as a support condition. -/
theorem mem_linkSubgroup_iff {v : V} {x : D.coxeterMatrix.Group} :
    x ∈ D.linkSubgroup v ↔ D.coxeterRetraction (D.neighborSet v) (D.coxeterRetraction {v}ᶜ x) =
      D.coxeterRetraction {v}ᶜ x := by
  rw [coxeterRetraction_neighborSet_compl]
  rfl

open Classical in
/-- The map to the semidirect product: the generator `v` goes to the factor of the trivial coset,
the other generators to themselves. -/
noncomputable def splitVertex (v : V) :
    D.coxeterMatrix.Group →* D.LinkFactor v ⋊[D.linkAction v] D.coxeterMatrix.Group :=
  D.coxeterLift (fun w => if w = v then
      inl ((⊥ : SimpleGraph (D.LinkCosets v)).coxeterMatrix.toCoxeterSystem.simple
        (QuotientGroup.mk 1))
    else inr (D.coxeterMatrix.toCoxeterSystem.simple w))
    (fun w => by
      split_ifs <;> rw [← map_mul, CoxeterSystem.simple_mul_simple_self, map_one])
    (fun w w' h => by
      have key : ∀ u, D.Adj v u → Commute
          (inl ((⊥ : SimpleGraph (D.LinkCosets v)).coxeterMatrix.toCoxeterSystem.simple
            (QuotientGroup.mk 1)) : D.LinkFactor v ⋊[D.linkAction v] D.coxeterMatrix.Group)
          (inr (D.coxeterMatrix.toCoxeterSystem.simple u)) := by
        intro u hu
        have hmem : D.coxeterMatrix.toCoxeterSystem.simple u ∈ D.linkSubgroup v := by
          rw [mem_linkSubgroup_iff, coxeterRetraction_simple_of_mem _ (show u ∈ ({v}ᶜ : Set V) from
            (D.ne_of_adj hu).symm), coxeterRetraction_simple_of_mem _ (show u ∈ D.neighborSet v
                from hu)]
        have hfix : D.coxeterMatrix.toCoxeterSystem.simple u • (QuotientGroup.mk 1 : D.LinkCosets
            v) = QuotientGroup.mk 1 := by
          rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
          exact QuotientGroup.eq.2 (by simpa using inv_mem hmem)
        refine SemidirectProduct.ext ?_ (by simp)
        simp only [mul_left, right_inl, left_inr, left_inl, right_inr, map_one, mul_one, one_mul,
          linkAction_simple, hfix]
      split_ifs with hw hw'
      · exact Commute.refl _
      · exact key _ (hw ▸ h)
      · exact (key _ (by subst w'; exact h.symm)).symm
      · exact (D.commute_simple h).map _)

/-- The second coordinate of the splitting is the retraction away from `v`. -/
theorem splitVertex_right (v : V) (x : D.coxeterMatrix.Group) :
    (D.splitVertex v x).right = D.coxeterRetraction {v}ᶜ x := by
  suffices rightHom.comp (D.splitVertex v) = D.coxeterRetraction {v}ᶜ from
    DFunLike.congr_fun this x
  refine D.coxeterMatrix.toCoxeterSystem.ext_simple fun w => ?_
  by_cases hw : w = v
  · simp [splitVertex, hw, coxeterRetraction_simple_of_notMem]
  · simp [splitVertex, hw, coxeterRetraction_simple_of_mem]

/-- An element supported away from `v` goes to itself. -/
theorem splitVertex_of_eq_self {v : V} {x : D.coxeterMatrix.Group}
    (hx : D.coxeterRetraction {v}ᶜ x = x) : D.splitVertex v x = inr x := by
  suffices (D.splitVertex v).comp (D.coxeterRetraction {v}ᶜ) =
      inr.comp (D.coxeterRetraction {v}ᶜ) by
    simpa [hx] using DFunLike.congr_fun this x
  refine D.coxeterMatrix.toCoxeterSystem.ext_simple fun w => ?_
  by_cases hw : w = v
  · simp [hw, coxeterRetraction_simple_of_notMem]
  · simp [splitVertex, hw, coxeterRetraction_simple_of_mem]

/-- An element killed by the retraction away from `v` goes to the free product. -/
theorem splitVertex_of_eq_one {v : V} {x : D.coxeterMatrix.Group}
    (hx : D.coxeterRetraction {v}ᶜ x = 1) : D.splitVertex v x = inl (D.splitVertex v x).left :=
  SemidirectProduct.ext (by simp) (by simp [splitVertex_right, hx])

/-- The generator of a vertex commutes with the elements supported in its link. -/
theorem commute_simple_coxeterRetraction_neighborSet (v : V) (y : D.coxeterMatrix.Group) :
    Commute (D.coxeterMatrix.toCoxeterSystem.simple v) (D.coxeterRetraction (D.neighborSet v) y) :=
        by
  induction y using D.coxeterMatrix.toCoxeterSystem.simple_induction_left with
  | one => simp
  | mul_simple_left y w ih =>
    rw [map_mul]
    refine Commute.mul_right ?_ ih
    by_cases hw : w ∈ D.neighborSet v
    · rw [coxeterRetraction_simple_of_mem _ hw]; exact D.commute_simple hw
    · rw [coxeterRetraction_simple_of_notMem _ hw]; exact Commute.one_right _

/-- The splitting has a left inverse, which is the retraction away from `v` on the second factor
and maps the first into its kernel: the factor of a coset `g` goes to the conjugate of `v` by the
retraction of `g`. -/
theorem exists_leftInverse_splitVertex (v : V) :
    ∃ Θ : D.LinkFactor v ⋊[D.linkAction v] D.coxeterMatrix.Group →* D.coxeterMatrix.Group,
      (∀ x, Θ (D.splitVertex v x) = x) ∧ (∀ x, Θ (inr x) = D.coxeterRetraction {v}ᶜ x) ∧
        ∀ n, D.coxeterRetraction {v}ᶜ (Θ (inl n)) = 1 := by
  classical
  let ρ := D.coxeterRetraction {v}ᶜ
  let conjGen : D.LinkCosets v → D.coxeterMatrix.Group :=
    Quotient.lift (fun g => ρ g * D.coxeterMatrix.toCoxeterSystem.simple v * (ρ g)⁻¹) fun g g' hgg'
        => by
      have hmem : g⁻¹ * g' ∈ D.linkSubgroup v := QuotientGroup.leftRel_apply.1 hgg'
      have hc := D.commute_simple_coxeterRetraction_neighborSet v
      have e : ρ g' = ρ g * D.coxeterRetraction (D.neighborSet v) (g⁻¹ * g') := by
        rw [show D.coxeterRetraction (D.neighborSet v) (g⁻¹ * g') = ρ (g⁻¹ * g') from hmem,
          map_mul, map_inv, mul_inv_cancel_left]
      change ρ g * D.coxeterMatrix.toCoxeterSystem.simple v * (ρ g)⁻¹ = ρ g' *
          D.coxeterMatrix.toCoxeterSystem.simple v * (ρ g')⁻¹
      have hcc := (hc (g⁻¹ * g')).eq
      rw [e, mul_inv_rev]
      generalize D.coxeterRetraction (D.neighborSet v) (g⁻¹ * g') = r at hcc ⊢
      rw [mul_assoc (ρ g) r, ← hcc]
      group
  let Ψ : D.LinkFactor v →* D.coxeterMatrix.Group :=
    (⊥ : SimpleGraph (D.LinkCosets v)).coxeterLift conjGen
      (fun i => i.inductionOn' fun g => by
        change ρ g * D.coxeterMatrix.toCoxeterSystem.simple v * (ρ g)⁻¹ * (ρ g *
            D.coxeterMatrix.toCoxeterSystem.simple v * (ρ g)⁻¹) = 1
        simp [mul_assoc, CoxeterSystem.simple_mul_simple_cancel_left])
      (fun _ _ h => h.elim)
  have hΨ : ∀ g, Ψ.comp (D.linkAction v g).toMonoidHom =
      (MulAut.conj (ρ g)).toMonoidHom.comp Ψ := fun g =>
    (⊥ : SimpleGraph (D.LinkCosets v)).coxeterMatrix.toCoxeterSystem.ext_simple fun i => by
      induction i using Quotient.inductionOn' with
      | h y =>
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, linkAction_simple,
          Ψ, coxeterLift_simple, MulAut.conj_apply]
        change ρ (g * y) * D.coxeterMatrix.toCoxeterSystem.simple v * (ρ (g * y))⁻¹ = ρ g * (ρ y *
            D.coxeterMatrix.toCoxeterSystem.simple v * (ρ y)⁻¹) * (ρ g)⁻¹
        simp [mul_assoc]
  have key : (SemidirectProduct.lift Ψ ρ hΨ).comp (D.splitVertex v) = MonoidHom.id _ :=
    D.coxeterMatrix.toCoxeterSystem.ext_simple fun w => by
      by_cases hw : w = v
      · subst hw
        simp [splitVertex, Ψ, conjGen]
      · simp [splitVertex, hw, ρ, coxeterRetraction_simple_of_mem]
  have hker : (D.coxeterRetraction {v}ᶜ).comp Ψ = 1 :=
    (⊥ : SimpleGraph (D.LinkCosets v)).coxeterMatrix.toCoxeterSystem.ext_simple fun i => by
      induction i using Quotient.inductionOn' with
      | h y =>
        simp only [MonoidHom.comp_apply, Ψ, coxeterLift_simple, MonoidHom.one_apply]
        change D.coxeterRetraction {v}ᶜ (ρ y * D.coxeterMatrix.toCoxeterSystem.simple v * (ρ y)⁻¹)
            = 1
        simp [coxeterRetraction_simple_of_notMem]
  exact ⟨SemidirectProduct.lift Ψ ρ hΨ, DFunLike.congr_fun key,
    SemidirectProduct.lift_inr Ψ ρ hΨ, fun n => by
      rw [SemidirectProduct.lift_inl]; exact DFunLike.congr_fun hker n⟩

/-- The splitting is injective. -/
theorem splitVertex_injective (v : V) : Function.Injective (D.splitVertex v) := by
  obtain ⟨Θ, hΘ, -, -⟩ := D.exists_leftInverse_splitVertex v
  exact Function.LeftInverse.injective hΘ

variable {D} in
/-- Without induced squares the common neighbours of two distinct nonadjacent vertices are
pairwise adjacent. -/
theorem SquareFree.isClique_inter (hD : D.SquareFree) {u w : V} (huw : u ≠ w) (h : ¬D.Adj u w) :
    D.IsClique (D.neighborSet u ∩ D.neighborSet w) :=
  fun _ ha _ hb hab => (hD ha.1 ha.2.symm hb.2 hb.1.symm huw hab).resolve_left h

variable {D}

/-- If an element supported away from `u` commutes with a nontrivial
element that retracts to the identity away from `u`, a positive power of it is conjugate into the
subgroup of the link of `u`. -/
theorem exists_pow_conj_link_of_commute {u : V} {x n : D.coxeterMatrix.Group}
    (hx : D.coxeterRetraction {u}ᶜ x = x) (hn : D.coxeterRetraction {u}ᶜ n = 1) (hne : n ≠ 1)
    (hxn : Commute x n) :
    ∃ (m : ℕ) (g : D.coxeterMatrix.Group), 0 < m ∧
      D.coxeterRetraction (D.neighborSet u) (g⁻¹ * x ^ m * g) = g⁻¹ * x ^ m * g := by
  classical
  set N := (D.splitVertex u n).left
  have hfix : D.linkAction u x N = N := by
    have := congrArg SemidirectProduct.left (hxn.map (D.splitVertex u)).eq
    simpa [N, splitVertex_of_eq_self D hx, splitVertex_right, hn] using this
  obtain ⟨U, hU, g₀, hg₀⟩ := exists_finset_image_eq_of_isConj
    (⊥ : SimpleGraph (D.LinkCosets u)) (D.linkInvariant u) (p := x) (a := N)
    (by rw [show CoxeterExtension.autHom (D.linkInvariant u) x N = N from hfix])
  obtain ⟨i, hi⟩ : U.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    rw [Finset.coe_empty, coxeterRetraction_empty] at hg₀
    have : N = 1 := by
      calc N = g₀ * (g₀⁻¹ * N * g₀) * g₀⁻¹ := by group
        _ = 1 := by rw [← hg₀]; group
    exact hne (D.splitVertex_injective u (by
      rw [splitVertex_of_eq_one D hn, show (D.splitVertex u n).left = 1 from this, map_one,
        map_one]))
  obtain ⟨m, hm, hmi⟩ := exists_pow_smul_eq_of_image_eq (MulAction.injective x) hU hi
  induction i using Quotient.inductionOn' with
  | h g =>
    have hmem : g⁻¹ * (x ^ m * g) ∈ D.linkSubgroup u := QuotientGroup.eq.1 hmi.symm
    have he : D.coxeterRetraction {u}ᶜ (g⁻¹ * (x ^ m * g)) =
        (D.coxeterRetraction {u}ᶜ g)⁻¹ * x ^ m * D.coxeterRetraction {u}ᶜ g := by
      simp [hx, mul_assoc]
    rw [mem_linkSubgroup_iff, he] at hmem
    exact ⟨m, _, hm, hmem⟩

/-- The subgroup of a link is malnormal up to the common neighbours of two vertices: if a further
element of the subgroup of the other vertices conjugates `x` back into the subgroup of the link of
`v`, a power of `x` is conjugate into the subgroup of the common neighbours of `v` and a vertex
not adjacent to it. -/
theorem exists_conj_inter_of_coxeterRetraction_conj {v : V}
    {x h : D.coxeterMatrix.Group} (hx : D.coxeterRetraction (D.neighborSet v) x = x)
    (hc : D.coxeterRetraction (D.neighborSet v) (h⁻¹ * x * h) = h⁻¹ * x * h)
    (hv : D.coxeterRetraction {v}ᶜ h = h)
    (hh : D.coxeterRetraction (D.neighborSet v) h ≠ h) :
    ∃ (u : V) (m : ℕ) (k : D.coxeterMatrix.Group), v ≠ u ∧ ¬D.Adj v u ∧ 0 < m ∧
      D.coxeterRetraction (D.neighborSet v ∩ D.neighborSet u) (k⁻¹ * x ^ m * k) =
        k⁻¹ * x ^ m * k := by
  classical
  set J := D.neighborSet v
  obtain ⟨F, hF⟩ := D.exists_finset_coxeterRetraction_eq_self h
  replace hF : D.coxeterRetraction (↑(F.erase v) ∪ J) h = h := by
    refine coxeterRetraction_eq_self_of_subset ?_ (coxeterRetraction_inter_eq_self hF hv)
    exact fun w hw => Or.inl (by simpa [and_comm] using hw)
  suffices ∀ F : Finset V, v ∉ F → ∀ h, D.coxeterRetraction (↑F ∪ J) h = h →
      D.coxeterRetraction J (h⁻¹ * x * h) = h⁻¹ * x * h → D.coxeterRetraction J h ≠ h →
      ∃ (u : V) (m : ℕ) (k : D.coxeterMatrix.Group), v ≠ u ∧ ¬D.Adj v u ∧ 0 < m ∧
        D.coxeterRetraction (J ∩ D.neighborSet u) (k⁻¹ * x ^ m * k) = k⁻¹ * x ^ m * k from
    this _ (F.notMem_erase v) h hF hc hh
  clear! h F
  intro F
  induction F using Finset.induction with
  | empty =>
    intro _ h hF _ hh
    simp only [Finset.coe_empty, Set.empty_union] at hF
    exact absurd hF hh
  | insert u F hu ih =>
    intro hvF h hF hc hh
    simp only [Finset.mem_insert, not_or] at hvF
    by_cases huJ : u ∈ J
    · refine ih hvF.2 h (coxeterRetraction_eq_self_of_subset ?_ hF) hc hh
      intro w hw
      simp only [Finset.coe_insert, Set.mem_union, Set.mem_insert_iff] at hw ⊢
      rcases hw with (rfl | hw) | hw
      exacts [Or.inr huJ, Or.inl hw, Or.inr hw]
    set h' := D.coxeterRetraction (↑F ∪ J) h with hh'
    have hu' : D.coxeterRetraction {u}ᶜ h = h' := by
      conv_lhs => rw [← hF, coxeterRetraction_coxeterRetraction]
      rw [hh']
      congr 2
      ext w
      simp only [Finset.coe_insert, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff,
        Set.mem_union, Set.mem_insert_iff]
      constructor
      · rintro ⟨h1, (h2 | h2) | h2⟩
        exacts [absurd h2 h1, Or.inl h2, Or.inr h2]
      · rintro (h2 | h2)
        · exact ⟨fun e => hu (e ▸ h2), Or.inl (Or.inr h2)⟩
        · exact ⟨fun e => huJ (e ▸ h2), Or.inr h2⟩
    have hxu : D.coxeterRetraction {u}ᶜ x = x :=
      coxeterRetraction_eq_self_of_subset (fun w hw => by rintro rfl; exact huJ hw) hx
    have hconj : h'⁻¹ * x * h' = h⁻¹ * x * h := by
      have : D.coxeterRetraction {u}ᶜ (h⁻¹ * x * h) = h⁻¹ * x * h :=
        coxeterRetraction_eq_self_of_subset (fun w hw => by rintro rfl; exact huJ hw) hc
      rwa [map_mul, map_mul, map_inv, hxu, hu'] at this
    by_cases hJ : D.coxeterRetraction J h' = h'
    swap
    · exact ih hvF.2 h' (by rw [hh', coxeterRetraction_coxeterRetraction, Set.inter_self])
        (by rw [hconj, hc]) hJ
    set n := h * h'⁻¹ with hn
    have hnx : Commute x n := by
      have e : x = n⁻¹ * x * n := by
        calc x = h' * (h'⁻¹ * x * h') * h'⁻¹ := by group
          _ = n⁻¹ * x * n := by rw [hconj, hn]; group
      change x * n = n * x
      nth_rw 2 [e]
      group
    have hn1 : D.coxeterRetraction {u}ᶜ n = 1 := by
      have : D.coxeterRetraction {u}ᶜ h' = h' :=
        coxeterRetraction_eq_self_of_subset (fun w hw => by rintro rfl; exact huJ hw) hJ
      rw [hn, map_mul, map_inv, this, hu', mul_inv_cancel]
    have hne : n ≠ 1 := fun e => hh (by rw [mul_inv_eq_one.1 e]; exact hJ)
    obtain ⟨m, g, hm, hg⟩ := exists_pow_conj_link_of_commute hxu hn1 hne hnx
    obtain ⟨k, hk⟩ := exists_coxeterRetraction_conj_inter
      (by rw [map_pow, hx] : D.coxeterRetraction J (x ^ m) = x ^ m) hg
    exact ⟨u, m, k, fun e => hvF.1 e, huJ, hm, hk⟩

/-- Retracting away from `v` removes `v` from a support. -/
theorem coxeterRetraction_compl_of_insert [DecidableEq V] {v : V} {S : Finset V}
    {y : D.coxeterMatrix.Group} (hy : D.coxeterRetraction ↑(insert v S) y = y) :
    D.coxeterRetraction ↑S (D.coxeterRetraction {v}ᶜ y) = D.coxeterRetraction {v}ᶜ y := by
  conv_lhs => rw [← hy]
  conv_rhs => rw [← hy]
  simp only [coxeterRetraction_coxeterRetraction, Finset.coe_insert]
  congr 2
  ext w
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff,
    Set.mem_insert_iff, Finset.mem_coe]
  exact ⟨And.right, fun hw => ⟨hw.2.resolve_left hw.1, hw⟩⟩

/-- **Where the `ℤ²` are.** If two commuting elements of a right-angled Coxeter group satisfy no
relation between their powers, a product of their powers is conjugate to an element of infinite
order supported in the common neighbours of two distinct nonadjacent vertices. -/
theorem exists_isConj_common_neighbours {a b : D.coxeterMatrix.Group} (hab : Commute a b)
    (hind : ∀ i j : ℤ, a ^ i * b ^ j = 1 → i = 0 ∧ j = 0) :
    ∃ (i j : ℤ) (u w : V) (e : D.coxeterMatrix.Group), u ≠ w ∧ ¬D.Adj u w ∧
      ¬IsOfFinOrder e ∧ D.coxeterRetraction (D.neighborSet u ∩ D.neighborSet w) e = e ∧
        IsConj e (a ^ i * b ^ j) := by
  classical
  obtain ⟨U, hU⟩ := D.exists_finset_coxeterRetraction_eq_self a
  obtain ⟨U', hU'⟩ := D.exists_finset_coxeterRetraction_eq_self b
  replace hU : D.coxeterRetraction ↑(U ∪ U') a = a :=
    coxeterRetraction_eq_self_of_subset (by simp) hU
  replace hU' : D.coxeterRetraction ↑(U ∪ U') b = b :=
    coxeterRetraction_eq_self_of_subset (by simp) hU'
  generalize U ∪ U' = S at hU hU'
  clear U U'
  induction S using Finset.induction generalizing a b with
  | empty =>
    rw [Finset.coe_empty, coxeterRetraction_empty] at hU
    have := hind 1 0 (by simp [← hU])
    omega
  | insert v S hv ih =>
    set ρ := D.coxeterRetraction {v}ᶜ with hρ
    obtain ⟨Θ, hΘ, hΘr, hΘl⟩ := D.exists_leftInverse_splitVertex v
    let z : Multiplicative (ℤ × ℤ) →* D.coxeterMatrix.Group :=
      MonoidHom.mk' (fun q => a ^ q.toAdd.1 * b ^ q.toAdd.2) fun q q' => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
        exact (hab.zpow_zpow _ _).mul_mul_mul_comm _ _
    let z₂ : Multiplicative (ℤ × ℤ) →* D.coxeterMatrix.Group :=
      MonoidHom.mk' (fun q => z q * z q) fun q q' => by
        rw [map_mul]
        exact ((Commute.all q' q).map z).mul_mul_mul_comm _ _
    have hz₂ : ∀ q, ∃ i j : ℤ, z₂ q = a ^ i * b ^ j ∧ (z₂ q = 1 → q = 1) := fun q => by
      refine ⟨(q * q).toAdd.1, (q * q).toAdd.2, (map_mul z q q).symm, fun h => ?_⟩
      have := hind _ _ ((map_mul z q q).trans h)
      simp only [toAdd_mul, Prod.fst_add, Prod.snd_add] at this
      exact Multiplicative.toAdd.injective (Prod.ext (by simp; omega) (by simp; omega))
    rcases exists_fixed_vertex_or_fixed_pair (D.linkInvariant v) ((D.splitVertex v).comp z₂)
      (fun q => by
        change (⊥ : SimpleGraph (D.LinkCosets v)).parity (D.splitVertex v (z q * z q)).left = 1
        rw [map_mul, mul_left, map_mul, parity_autHom, Int.units_mul_self]) with
      ⟨g, hg⟩ | ⟨q, g, hq, hg, i, j, hij, hi, hj⟩
    · -- the whole group is conjugate to its retraction
      set k := Θ (inl g)
      have hk : ∀ q, k⁻¹ * z₂ q * k = ρ (z₂ q) := fun q => by
        have := congrArg Θ (hg q)
        rwa [map_mul, map_mul, map_inv, MonoidHom.comp_apply, hΘ, hΘr, splitVertex_right,
          coxeterRetraction_coxeterRetraction, Set.inter_self] at this
      have hS : ∀ q, D.coxeterRetraction ↑S (ρ (z₂ q)) = ρ (z₂ q) := fun q =>
        coxeterRetraction_compl_of_insert (by
          change D.coxeterRetraction _
              (a ^ q.toAdd.1 * b ^ q.toAdd.2 * (a ^ q.toAdd.1 * b ^ q.toAdd.2)) =
            a ^ q.toAdd.1 * b ^ q.toAdd.2 * (a ^ q.toAdd.1 * b ^ q.toAdd.2)
          rw [map_mul, map_mul, map_zpow, map_zpow, hU, hU'])
      obtain ⟨i, j, u, w, e, hne, hadj, he, heL, hconj⟩ := ih
        (a := ρ (z₂ (.ofAdd (1, 0)))) (b := ρ (z₂ (.ofAdd (0, 1))))
        ((((Commute.all _ _).map z₂).map ρ))
        (fun i j h => by
          simp only [← map_zpow, ← map_mul] at h
          rw [← hk] at h
          obtain ⟨-, -, -, h1⟩ := hz₂ ((Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) ^ i *
            (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))) ^ j)
          have := congrArg Multiplicative.toAdd
            (h1 (by rwa [← conj_eq_one_iff (a := k⁻¹), inv_inv]))
          simpa [Prod.ext_iff] using this)
        (hS _) (hS _)
      simp only [← map_zpow, ← map_mul] at hconj
      rw [← hk] at hconj
      obtain ⟨i', j', heq, -⟩ := hz₂ ((Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) ^ i *
        (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))) ^ j)
      refine ⟨i', j', u, w, e, hne, hadj, he, heL, hconj.trans (isConj_iff.2 ⟨k, ?_⟩)⟩
      rw [← heq]; group
    · -- an element fixing two cosets
      set k := Θ (inl g)
      set x := ρ (z₂ q)
      have hk : k⁻¹ * z₂ q * k = x := by
        have := congrArg Θ hg
        rwa [map_mul, map_mul, map_inv, MonoidHom.comp_apply, hΘ, hΘr, splitVertex_right,
          coxeterRetraction_coxeterRetraction, Set.inter_self] at this
      have hρρ : ∀ y, ρ (ρ y) = ρ y := fun y => by
        simp [ρ, coxeterRetraction_coxeterRetraction]
      rw [MonoidHom.comp_apply, splitVertex_right] at hi hj
      induction i using Quotient.inductionOn' with
      | h g₁ =>
      induction j using Quotient.inductionOn' with
      | h g₂ =>
      have hfix : ∀ y, x • (QuotientGroup.mk y : D.LinkCosets v) = QuotientGroup.mk y →
          D.coxeterRetraction (D.neighborSet v) ((ρ y)⁻¹ * x * ρ y) = (ρ y)⁻¹ * x * ρ y := by
        intro y hy
        have hmem : y⁻¹ * (x * y) ∈ D.linkSubgroup v := QuotientGroup.eq.1 hy.symm
        have he : ρ (y⁻¹ * (x * y)) = (ρ y)⁻¹ * x * ρ y := by
          simp [x, hρρ, mul_assoc]
        rwa [mem_linkSubgroup_iff, he] at hmem
      have hne : D.coxeterRetraction (D.neighborSet v) ((ρ g₁)⁻¹ * ρ g₂) ≠
          (ρ g₁)⁻¹ * ρ g₂ := fun e => hij (QuotientGroup.eq.2 (mem_linkSubgroup_iff.2 (by
            rwa [map_mul, map_inv])))
      obtain ⟨u, m, l, hvu, hadj, hm, hl⟩ := exists_conj_inter_of_coxeterRetraction_conj
        (hfix g₁ hi)
        (by
          have e : ((ρ g₁)⁻¹ * ρ g₂)⁻¹ * ((ρ g₁)⁻¹ * x * ρ g₁) * ((ρ g₁)⁻¹ * ρ g₂) =
              (ρ g₂)⁻¹ * x * ρ g₂ := by group
          rw [e]; exact hfix g₂ hj)
        (by rw [map_mul, map_inv, hρρ, hρρ]) hne
      set e := l⁻¹ * ((ρ g₁)⁻¹ * x * ρ g₁) ^ m * l
      obtain ⟨i, j, heq, -⟩ := hz₂ (q ^ m)
      have hconj : IsConj e (z₂ (q ^ m)) := by
        have h1 : IsConj ((ρ g₁)⁻¹ * x * ρ g₁) (z₂ q) :=
          isConj_iff.2 ⟨k * ρ g₁, by rw [← hk]; group⟩
        rw [map_pow]
        exact (isConj_iff.2 ⟨l, by simp only [e]; group⟩ : IsConj e _).trans (h1.pow m)
      refine ⟨i, j, v, u, e, hvu, hadj, fun hfin => ?_, hl, heq ▸ hconj⟩
      obtain ⟨c, hc⟩ := isConj_iff.1 hconj
      obtain ⟨n, hn, hn1⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
      obtain ⟨-, -, -, h1⟩ := hz₂ (q ^ (m * n))
      refine hq (IsMulTorsionFree.pow_left_injective (Nat.mul_ne_zero hm.ne' hn.ne')
        ((h1 ?_).trans (one_pow _).symm))
      rw [pow_mul, map_pow, ← hc, conj_pow, hn1, mul_one, mul_inv_cancel]

/-- **No `ℤ²`.** In the right-angled Coxeter group of a graph without induced squares, two
commuting elements satisfy a nontrivial relation between their powers. -/
theorem not_zpow_independent_of_commute (hD : D.SquareFree)
    {a b : D.coxeterMatrix.Group} (hab : Commute a b) :
    ¬∀ i j : ℤ, a ^ i * b ^ j = 1 → i = 0 ∧ j = 0 := by
  intro hind
  obtain ⟨-, -, u, w, e, hne, hadj, he, heL, -⟩ := exists_isConj_common_neighbours hab hind
  refine he (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, ?_⟩)
  rw [pow_two]
  exact mul_self_eq_one_of_isClique (hD.isClique_inter hne hadj) heL

/-- **No Baumslag–Solitar relations.** If two nonzero powers of an element of infinite order of a
right-angled Coxeter group are conjugate, their exponents agree up to sign. -/
theorem natAbs_eq_of_isConj_zpow {c : D.coxeterMatrix.Group} (hc : ¬IsOfFinOrder c) {p q : ℤ}
    (hp : p ≠ 0) (hq : q ≠ 0) (h : IsConj (c ^ p) (c ^ q)) : p.natAbs = q.natAbs := by
  classical
  obtain ⟨d, hd⟩ := isConj_iff.1 h
  obtain ⟨U, hU⟩ := D.exists_finset_coxeterRetraction_eq_self c
  obtain ⟨U', hU'⟩ := D.exists_finset_coxeterRetraction_eq_self d
  replace hU : D.coxeterRetraction ↑(U ∪ U') c = c :=
    coxeterRetraction_eq_self_of_subset (by simp) hU
  replace hU' : D.coxeterRetraction ↑(U ∪ U') d = d :=
    coxeterRetraction_eq_self_of_subset (by simp) hU'
  generalize U ∪ U' = S at hU hU'
  clear U U' h
  induction S using Finset.induction generalizing c d with
  | empty =>
    rw [Finset.coe_empty, coxeterRetraction_empty] at hU
    exact absurd (hU ▸ IsOfFinOrder.one) hc
  | insert v S hv ih =>
    set ρ := D.coxeterRetraction {v}ᶜ
    have hS : ∀ y, D.coxeterRetraction ↑(insert v S) y = y →
        D.coxeterRetraction ↑S (ρ y) = ρ y := fun y => coxeterRetraction_compl_of_insert
    by_cases hfin : IsOfFinOrder (ρ c)
    swap
    · exact ih hfin (d := ρ d) (by rw [← map_zpow, ← map_inv, ← map_mul, ← map_mul, hd, map_zpow])
        (hS c hU) (hS d hU')
    obtain ⟨k, hk, hkc⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    rw [← map_pow] at hkc
    set C := (D.splitVertex v (c ^ k)).left
    have hC : D.splitVertex v (c ^ k) = inl C := splitVertex_of_eq_one D hkc
    have hCinf : ∀ n : ℤ, C ^ n = 1 → n = 0 := fun n hn => by
      by_contra hn0
      refine hc (isOfFinOrder_iff_zpow_eq_one.2 ⟨k * n, by positivity, ?_⟩)
      refine D.splitVertex_injective v ?_
      rw [zpow_mul, zpow_natCast, map_zpow, hC, ← map_zpow, hn, map_one, map_one]
    set δ := D.splitVertex v d
    let ψ : MulAut (D.LinkFactor v) := MulAut.conj δ.left * D.linkAction v δ.right
    refine natAbs_eq_of_parity_map_zpow_bot hCinf ψ (fun y => ?_) hp hq ?_
    · simp only [ψ, MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv]
      rw [mul_inv_cancel_comm]
      exact parity_autHom _ _ _ _
    · have hd' : d * (c ^ k) ^ p * d⁻¹ = (c ^ k) ^ q := by
        rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm, zpow_mul, mul_comm _ q, zpow_mul,
          ← conj_zpow, hd]
      have := congrArg (D.splitVertex v) hd'
      rw [map_mul, map_mul, map_inv, map_zpow, map_zpow, hC, ← map_zpow, ← map_zpow] at this
      have e : δ * inl (C ^ p) * δ⁻¹ = inl (ψ (C ^ p)) := by
        generalize C ^ p = X
        exact SemidirectProduct.ext (by simp [ψ, mul_assoc]) (by simp)
      exact inl_inj.1 (e.symm.trans this)

end SimpleGraph
