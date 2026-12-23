/-
The vertices of a tree of tori that are fixed by the fibre of a Seifert vertex.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.CuspVertex
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.KleinNormal
import Canon.Lemmas.FurtherProofs.UniversalPairing.VisibleTorus.Character

/-!
# The vertices fixed by the fibre of a Seifert vertex

In the tree of a least family of tori the fibre of a Seifert vertex fixes the neighbours of this
vertex, and its powers fix no cusp vertex but these.

## Main results

* `UniversalPairing.IsSeifertVertex.smul`: translates of Seifert vertices.
* `UniversalPairing.IsSeifertVertex.smul_ne`: cusp vertices are no Seifert vertices.
* `UniversalPairing.IsSeifertVertex.adj_of_zpow_smul_eq`: the fixed cusp vertices are neighbours.
-/

open Function SimpleGraph MulAction LowDimensionalTopology.SeifertBordered LowDimensionalTopology.Splitting

namespace UniversalPairing

variable {X V : Type*} [Group X] [MulAction X V] {T : SimpleGraph V} {v w : V} {t : X}

/-- A translate of a Seifert vertex is a Seifert vertex. -/
theorem IsSeifertVertex.smul (hT : IsTorusTree X T) (hv : IsSeifertVertex T v t) (g : X) :
    IsSeifertVertex T (g • v) (g * t * g⁻¹) := by
  obtain ⟨ε, γ, r, n, α, β, e, a, hL, hco, rfl, h1, h2, h3, h4⟩ := hv
  let s : stabilizer X v ≃* stabilizer X (g • v) := stabilizerEquivStabilizer rfl
  have hs : ∀ x, (s x : X) = g * x * g⁻¹ := stabilizerEquivStabilizer_apply rfl
  have hs' : ∀ x, (s.symm x : X) = g⁻¹ * x * g := fun x =>
    (stabilizerEquivStabilizer_symm_apply rfl x).trans (by simp)
  refine ⟨ε, γ, r, n, α, β, s.symm.trans e, fun j => g • a j, hL, hco, hs _,
    fun j => hT.smul_adj g (h1 j), fun j k => ?_, fun j j' k h => h3 j j' (s.symm k) ?_,
    fun w hw => ?_⟩
  · rw [MulEquiv.trans_apply, ← h2, hs', mul_smul, mul_smul, inv_smul_eq_iff]
  · rw [hs', mul_smul, mul_smul, h, inv_smul_smul]
  · obtain ⟨j, k, hk⟩ := h4 (g⁻¹ • w) (by
      have := hT.smul_adj g⁻¹ hw
      rwa [inv_smul_smul] at this)
    exact ⟨j, s k, by rw [hs, mul_smul, mul_smul, inv_smul_smul, hk, smul_inv_smul]⟩

/-- A cusp vertex is not in the orbit of a Seifert vertex. -/
theorem IsSeifertVertex.smul_ne (hT : IsTorusTree X T) (hv : IsSeifertVertex T v t)
    (hw : IsCuspVertex X T w) (g : X) : g • v ≠ w := by
  rintro rfl
  have hv' := hv.smul hT g
  obtain ⟨a, ha⟩ : ∃ a, T.Adj (g • v) a := by
    obtain ⟨ε, γ, r, n, α, β, e, a, hL, -, -, ha, -⟩ := hv'
    exact ⟨_, ha ⟨0, hL.bordered⟩⟩
  obtain ⟨k, hk, hka⟩ : ∃ k : X, k • g • v = g • v ∧ k • a ≠ a := by
    by_contra! hall
    obtain ⟨k, l, hk, hl, hkl⟩ := hv'.exists_not_commute
    exact hkl (hT.isCommutativeTree.commute ha k l hk (hall k hk) hl (hall l hl))
  have ha' : T.Adj (g • v) (k • a) := by
    have := hT.smul_adj k ha
    rwa [hk] at this
  exact hka (hw.eq_of_smul_eq ha' ha hv'.ne_one hv'.smul_eq (hv'.exists_generator ha').2.1
    (hv'.exists_generator ha).2.1)

/-- **The cusp vertices that are fixed by a power of the fibre** of a Seifert vertex are its
neighbours, when the fibres of neighbouring Seifert vertices, and of the neighbours of a Klein
vertex, have no common power. -/
theorem IsSeifertVertex.adj_of_zpow_smul_eq (hT : IsTorusTree X T)
    (hV : ∀ v, IsCuspVertex X T v ∨ (∃ t : X, IsSeifertVertex T v t) ∨ IsKleinVertex X T v)
    (hSS : ∀ ⦃v w⦄ ⦃t t' : X⦄, T.Adj v w → IsSeifertVertex T v t → IsSeifertVertex T w t' →
      PowerClass.mk t ≠ .mk t')
    (hSKS : ∀ ⦃v w w'⦄ ⦃t t' : X⦄, IsKleinVertex X T v → T.Adj v w → T.Adj v w' → w ≠ w' →
      IsSeifertVertex T w t → IsSeifertVertex T w' t' → PowerClass.mk t ≠ .mk t')
    (hv : IsSeifertVertex T v t) (hw : IsCuspVertex X T w) {m : ℤ} (hm : m ≠ 0)
    (htw : t ^ m • w = w) : T.Adj v w := by
  have : Nonempty V := ⟨v⟩
  have h1 : t ^ m ≠ 1 := fun h => hT.not_isOfFinOrder hv.ne_one
    (isOfFinOrder_iff_zpow_eq_one.2 ⟨m, hm, h⟩)
  have hmk : PowerClass.mk (t ^ m) = .mk t := PowerClass.mk_zpow t hm
  have htv : t ^ m • v = v :=
    mem_stabilizer_iff.1 (zpow_mem (mem_stabilizer_iff.2 hv.smul_eq) m)
  -- the path from the Seifert vertex to the cusp vertex
  have hex : ∀ i : ℕ, i ≤ T.dist v w → ∃ z, Between T v w z ∧ T.dist v z = i := fun i hi =>
    exists_between hT.isTree v w hi
  choose! p hp hpd using hex
  have hfix : ∀ i ≤ T.dist v w, t ^ m • p i = p i := fun i hi =>
    smul_eq_of_between hT.isTree (fun g _ _ h => hT.smul_adj g h) htv htw (hp i hi)
  have hadj : ∀ i < T.dist v w, T.Adj (p i) (p (i + 1)) := fun i hi => by
    have h := (hp i hi.le).dist_eq hT.isTree (hp (i + 1) hi) (by
      rw [hpd i hi.le, hpd (i + 1) hi]; omega)
    rw [hpd i hi.le, hpd (i + 1) hi] at h
    exact dist_eq_one_iff_adj.1 (by omega)
  have hne : ∀ i, i + 2 ≤ T.dist v w → p i ≠ p (i + 2) := fun i hi h => by
    have h' := congrArg (T.dist v) h
    rw [hpd i (by omega), hpd (i + 2) hi] at h'
    omega
  have hp0 : p 0 = v := (hT.isTree.connected.dist_eq_zero_iff.1 (hpd 0 (Nat.zero_le _))).symm
  have hpw : p (T.dist v w) = w := hT.isTree.connected.dist_eq_zero_iff.1 (by
    have h1 : _ + _ = _ := hp _ le_rfl
    have h2 := hpd _ le_rfl
    omega)
  have h0 : T.dist v w ≠ 0 := fun h0 =>
    hv.smul_ne hT hw 1 (by rw [one_smul]; exact hT.isTree.connected.dist_eq_zero_iff.1 h0)
  by_contra hvw
  have h2 : 2 ≤ T.dist v w := by
    have : T.dist v w ≠ 1 := fun h => hvw (dist_eq_one_iff_adj.1 h)
    omega
  -- the kind of the next vertex
  have ha := hadj 0 (by omega)
  have ha' := hadj 1 (by omega)
  have hn := hne 0 h2
  have hf := hfix 1 (by omega)
  have hf' := hfix 2 h2
  rw [hp0] at ha hn
  rcases hV (p 1) with hb | ⟨t', hb⟩ | hb
  · exact hn (hb.eq_of_smul_eq ha.symm ha' h1 hf htv hf')
  · exact hSS ha hv hb (hmk.symm.trans (hb.mk_eq_mk ha.symm ha' hn h1 hf htv hf'))
  · obtain ⟨⟨g, -, hgv, -⟩, -⟩ := hb.exists_swap hT ha.symm ha' hn
    have hs := hv.smul hT g
    rw [hgv] at hs
    have h3 : 3 ≤ T.dist v w := by
      have : T.dist v w ≠ 2 := fun h => hv.smul_ne hT hw g (by rw [hgv, ← hpw, h])
      omega
    exact hSKS hb ha.symm ha' hn hv hs (hmk.symm.trans (hs.mk_eq_mk ha'.symm (hadj 2 (by omega))
      (hne 1 (by omega)) h1 hf' hf (hfix 3 h3)))

end UniversalPairing
