/-
Fibre classes and the kinds of vertices of a tree of tori.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Malnormal
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Elementary
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.FibreUnique
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.VertexClasses
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Kinds

/-!
# The fibre classes at the vertices of a tree of tori

A hyperbolic vertex of a tree of tori and a Klein vertex have no fibre class, a Seifert vertex has
one.  An element different from the identity that fixes two neighbours of a vertex is a power of the
fibre when the vertex is Seifert, and there is no such element when the vertex is hyperbolic.  So,
when the fibres of neighbours have no common power, an element fixes only vertices that are near to
each other, and the fibre classes of the group are known by large subgroups of their stabilisers.

## Main results

* `UniversalPairing.IsLatticeVertex.eq_of_smul_eq`: different cusps have no common element.
* `UniversalPairing.IsSeifertVertex.mk_eq_mk`: the common elements of two boundary tori.
* `UniversalPairing.IsTorusTree.isFibreTree`: the tree of a least family of tori.
-/

open Function SimpleGraph MulAction Hyperbolic Hyperbolic.HalfSpaceModel
open LowDimensionalTopology.SeifertBordered LowDimensionalTopology.Splitting

namespace UniversalPairing

variable {X V : Type*} [Group X] [MulAction X V] {T : SimpleGraph V} {v w w' : V} {g t : X}

/-- A group without fibre classes, up to isomorphism. -/
theorem isEmpty_fibreClass_congr {G H : Type*} [Group G] [Group H] (e : H ≃* G)
    (hG : IsEmpty (FibreClass G)) : IsEmpty (FibreClass H) :=
  ⟨fun c => hG.false ⟨_, (isFibreClass_map_equiv_iff e).2 c.2⟩⟩

/-- The group of a hyperbolic piece has no fibre class. -/
theorem IsLatticeVertex.isEmpty_fibreClass (hv : IsLatticeVertex X T v) :
    IsEmpty (FibreClass (stabilizer X v)) := by
  obtain ⟨ρ, c, hρ, hΓ, -⟩ := hv
  exact isEmpty_fibreClass_congr (MonoidHom.ofInjective hρ)
    (isEmpty_fibreClass_of_discrete hΓ.free hΓ.finite_le)

/-- Different cusps have no common element. -/
theorem IsLatticeVertex.eq_of_smul_eq (hv : IsLatticeVertex X T v) (hw : T.Adj v w)
    (hw' : T.Adj v w') (hg : g ≠ 1) (hgv : g • v = v) (hgw : g • w = w) (hgw' : g • w' = w') :
    w = w' := by
  obtain ⟨ρ, c, hρ, hΓ, h1, h2, h3, -⟩ := hv
  obtain ⟨k, hk1, hk⟩ := h1 w hw
  have hne : ∀ {x : stabilizer X v}, x ≠ 1 → ρ x ≠ 1 := fun hx h =>
    hx (hρ (h.trans (map_one ρ).symm))
  let g' : stabilizer X v := ⟨g, hgv⟩
  have hg' : g' ≠ 1 := fun h => hg (congrArg Subtype.val h)
  have h4 : ∀ {u}, T.Adj v u → g • u = u → cuspPoint (c u) ∈ fixedBoundary (ρ g') :=
    fun hu hgu => by rw [mem_fixedBoundary, h2 _ hu g', hgu]
  have h5 := fixedBoundary_eq_of_mem hΓ.free hΓ.finite_le ⟨g', rfl⟩ ⟨k, rfl⟩ (hne hg') (hne hk1)
    (h4 hw hgw) (hk ▸ rfl)
  have h6 := h4 hw' hgw'
  rw [h5, hk] at h6
  exact (h3 w' w hw' hw h6).symm

/-- The group of a Seifert piece has one fibre class. -/
theorem IsSeifertVertex.subsingleton_fibreClass (hv : IsSeifertVertex T v t) :
    Subsingleton (FibreClass (stabilizer X v)) := by
  obtain ⟨ε, g, r, n, α, β, e, a, hL, -⟩ := hv
  refine ⟨fun c d => Subtype.ext (PowerClass.map_injective (f := e.toMonoidHom) e.injective ?_)⟩
  rw [(isFibreClass_iff_of_bordered hL).1 ((isFibreClass_map_equiv_iff e).2 c.2),
    (isFibreClass_iff_of_bordered hL).1 ((isFibreClass_map_equiv_iff e).2 d.2)]

/-- The common elements of two boundary tori of a Seifert piece are powers of the fibre. -/
theorem IsSeifertVertex.mk_eq_mk (hv : IsSeifertVertex T v t) (hw : T.Adj v w) (hw' : T.Adj v w')
    (hne : w ≠ w') (hg : g ≠ 1) (hgv : g • v = v) (hgw : g • w = w) (hgw' : g • w' = w') :
    PowerClass.mk g = .mk t := by
  obtain ⟨ε, γ, r, n, α, β, e, a, hL, -, rfl, -, hper, -, hall⟩ := hv
  obtain ⟨j, k, rfl⟩ := hall w hw
  obtain ⟨j', k', rfl⟩ := hall w' hw'
  let g' : stabilizer X v := ⟨g, hgv⟩
  have hmem : ∀ {j} {k : stabilizer X v}, g • (k : X) • a j = (k : X) • a j →
      e (k⁻¹ * g' * k) ∈ peripheralSubgroup j := fun {j k} h => (hper j _).1 (by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, mul_smul, mul_smul, h, Subgroup.coe_inv, inv_smul_smul])
  obtain ⟨p, q, hpq⟩ := mem_peripheralSubgroup.1 (hmem hgw)
  obtain rfl : p = 0 := by
    by_contra hp
    have h1 := hmem hgw'
    have h2 : e (k'⁻¹ * g' * k') =
        e (k'⁻¹ * k) * (periph j ^ p * fibre ^ q) * (e (k'⁻¹ * k))⁻¹ := by
      rw [hpq, ← map_inv, ← map_mul, ← map_mul]
      congr 1
      group
    rw [h2] at h1
    obtain ⟨rfl, h3⟩ := eq_and_mem_of_conj_periph hL hp h1
    have h4 := (hper _ _).2 h3
    rw [Subgroup.coe_mul, mul_smul, Subgroup.coe_inv, inv_smul_eq_iff] at h4
    exact hne h4
  rw [zpow_zero, one_mul] at hpq
  have h5 : g' = k * e.symm fibre ^ q * k⁻¹ := by
    rw [← map_zpow, hpq, e.symm_apply_apply]
    group
  have h6 : PowerClass.mk (e g') = .mk fibre := by
    have hq : q ≠ 0 := fun hq => hg (congrArg Subtype.val (by rw [h5, hq]; simp : g' = 1))
    have h7 : e k ∈ stabilizer _ (PowerClass.mk (fibre : BorderedGroup ε γ n α β)) := by
      rw [stabilizer_mk_fibre]
      trivial
    rw [h5, map_mul, map_mul, map_inv, ← PowerClass.smul_mk, map_zpow, e.apply_symm_apply,
      PowerClass.mk_zpow _ hq]
    exact h7
  have h8 := congrArg (PowerClass.map ((stabilizer X v).subtype.comp e.symm.toMonoidHom)) h6
  simpa using h8

/-- The edges of a tree of tori have commutative groups. -/
theorem IsTorusTree.isCommutativeTree (hT : IsTorusTree X T) : IsCommutativeTree X T where
  isTree := hT.isTree
  adj_smul g _ _ h := hT.smul_adj g h
  commute a b hab g k h1 h2 h3 h4 := by
    obtain ⟨e⟩ := hT.edge hab
    have h := mul_comm (e ⟨g, h1, h2⟩) (e ⟨k, h3, h4⟩)
    rw [← map_mul, ← map_mul] at h
    exact congrArg Subtype.val (e.injective h)

/-- An element of infinite order that is not the identity. -/
theorem IsTorusTree.not_isOfFinOrder (hT : IsTorusTree X T) (hg : g ≠ 1) : ¬ IsOfFinOrder g :=
  fun h => hg (hT.torsionFree g h)

/-- The group of a twisted line bundle over the Klein bottle has no fibre class. -/
theorem IsKleinVertex.isEmpty_fibreClass (hT : IsTorusTree X T) (hv : IsKleinVertex X T v) :
    IsEmpty (FibreClass (stabilizer X v)) := by
  obtain ⟨k, b, hk, hb, hkb, hall, -⟩ := hv
  have key : ∀ a : stabilizer X v, (a : X) • (a : X) • b = b := fun a => by
    have ha : (a : X) • v = v := a.2
    have h1 : ∀ {u}, T.Adj v u → T.Adj v ((a : X) • u) := fun h => by
      have := hT.smul_adj (a : X) h
      rwa [ha] at this
    rcases hall _ (h1 hb) with h | h
    · rw [h, h]
    · rcases hall _ (h1 (h1 hb)) with h' | h'
      · exact h'
      · have h2 : (a : X) • b = b := smul_left_cancel (a : X) (h'.trans h.symm)
        rw [h2, h2]
  refine isEmpty_fibreClass_of_commute_sq fun a a' => Subtype.ext ?_
  exact hT.isCommutativeTree.commute hb _ _ (a * a).2 (by rw [Subgroup.coe_mul, mul_smul, key])
    (a' * a').2 (by rw [Subgroup.coe_mul, mul_smul, key])

/-- **The tree of a least family of tori.**  Let every vertex be hyperbolic, Seifert or Klein, no
two neighbours Klein, and let the fibres of two Seifert vertices that are neighbours, or the two
neighbours of one Klein vertex, have no common power.  Then each vertex has at most one fibre class,
and an element different from the identity fixes only vertices at distance at most `4`. -/
theorem IsTorusTree.isFibreTree (hT : IsTorusTree X T)
    (hV : ∀ v, IsLatticeVertex X T v ∨ (∃ t : X, IsSeifertVertex T v t) ∨ IsKleinVertex X T v)
    (hSS : ∀ ⦃v w⦄ ⦃t t' : X⦄, T.Adj v w → IsSeifertVertex T v t → IsSeifertVertex T w t' →
      PowerClass.mk t ≠ .mk t')
    (hKK : ∀ ⦃v w⦄, T.Adj v w → IsKleinVertex X T v → ¬ IsKleinVertex X T w)
    (hSKS : ∀ ⦃v w w'⦄ ⦃t t' : X⦄, IsKleinVertex X T v → T.Adj v w → T.Adj v w' → w ≠ w' →
      IsSeifertVertex T w t → IsSeifertVertex T w' t' → PowerClass.mk t ≠ .mk t') :
    IsFibreTree X T where
  toIsCommutativeTree := hT.isCommutativeTree
  noInversion g _ _ h := hT.smul_ne g h
  subsingleton v := by
    rcases hV v with h | ⟨t, h⟩ | h
    · have := h.isEmpty_fibreClass
      infer_instance
    · exact h.subsingleton_fibreClass
    · have := h.isEmpty_fibreClass hT
      infer_instance
  exists_dist_le := by
    refine ⟨4, fun g hg x y hx hy => ?_⟩
    by_contra hlt
    have hg1 : g ≠ 1 := fun h => hg (by rw [h]; exact IsOfFinOrder.one)
    have hex : ∀ i : ℕ, i ≤ 5 → ∃ z, Between T x y z ∧ T.dist x z = i := fun i hi =>
      exists_between hT.isTree x y (by omega)
    have : Nonempty V := ⟨x⟩
    choose! p hp hpd using hex
    have hfix : ∀ i ≤ 5, g • p i = p i := fun i hi =>
      smul_eq_of_between hT.isTree (fun g _ _ h => hT.smul_adj g h) hx hy (hp i hi)
    have hadj : ∀ i < 5, T.Adj (p i) (p (i + 1)) := fun i hi => by
      have h := (hp i hi.le).dist_eq hT.isTree (hp (i + 1) hi) (by
        rw [hpd i hi.le, hpd (i + 1) hi]; omega)
      rw [hpd i hi.le, hpd (i + 1) hi] at h
      exact dist_eq_one_iff_adj.1 (by omega)
    have hne : ∀ i < 4, p i ≠ p (i + 2) := fun i hi h => by
      have h' := congrArg (T.dist x) h
      rw [hpd i (by omega), hpd (i + 2) (by omega)] at h'
      omega
    -- the kinds of the inner vertices
    have hkind : ∀ i < 4, (∃ t, IsSeifertVertex T (p (i + 1)) t ∧ PowerClass.mk g = .mk t) ∨
        IsKleinVertex X T (p (i + 1)) := fun i hi => by
      have h1 := (hadj i (by omega)).symm
      have h2 := hadj (i + 1) (by omega)
      rcases hV (p (i + 1)) with h | ⟨t, h⟩ | h
      · exact absurd (h.eq_of_smul_eq h1 h2 hg1 (hfix _ (by omega)) (hfix _ (by omega))
          (hfix _ (by omega))) (hne i hi)
      · exact .inl ⟨t, h, h.mk_eq_mk h1 h2 (hne i hi) hg1 (hfix _ (by omega)) (hfix _ (by omega))
          (hfix _ (by omega))⟩
      · exact .inr h
    -- a Seifert vertex comes next to a Klein vertex, which ends the path
    have key : ∀ i < 2, ∀ t, IsSeifertVertex T (p (i + 1)) t → PowerClass.mk g = .mk t → False :=
      fun i hi t h1 h2 => by
        rcases hkind (i + 1) (by omega) with ⟨t', h3, h4⟩ | h3
        · exact hSS (hadj (i + 1) (by omega)) h1 h3 (h2.symm.trans h4)
        · rcases hkind (i + 2) (by omega) with ⟨t', h4, h5⟩ | h4
          · exact hSKS h3 (hadj (i + 1) (by omega)).symm (hadj (i + 2) (by omega))
              (hne (i + 1) (by omega)) h1 h4 (h2.symm.trans h5)
          · exact hKK (hadj (i + 2) (by omega)) h3 h4
    rcases hkind 0 (by omega) with ⟨t, h1, h2⟩ | h1
    · exact key 0 (by omega) t h1 h2
    · rcases hkind 1 (by omega) with ⟨t, h3, h4⟩ | h3
      · exact key 1 (by omega) t h3 h4
      · exact hKK (hadj 1 (by omega)) h1 h3

end UniversalPairing
