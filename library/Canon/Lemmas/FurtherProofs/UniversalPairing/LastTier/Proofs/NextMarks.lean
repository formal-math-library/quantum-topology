/-
The solid pieces and fibre classes next to a torus of a closed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Kinds
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.EdgeClasses
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.FlatsMeet
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.SurfaceTori

/-!
# The marks next to a torus

The fundamental group of a closed three-manifold acts on a tree of tori.  A mark is next to a torus
when it is a solid piece that contains the group of the torus, or a fibre class with a member in
this group.  There are at most two such marks.

## Main definitions

* `UniversalPairing.Mark.IsNextTo`: the marks next to a torus.

## Main results

* `UniversalPairing.IsTorusTree.eq_or_of_isNextTo`: there are at most two of them.
-/

open Function SimpleGraph MulAction

namespace UniversalPairing

section Tree

variable {X V : Type*} [Group X] [MulAction X V] {T : SimpleGraph V} {u v w a b : V}
  {E : Subgroup X}

variable (hT : IsTorusTree X T)
  (hV : ∀ v, IsLatticeVertex X T v ∨ (∃ t : X, IsSeifertVertex T v t) ∨ IsKleinVertex X T v)
  (hKK : ∀ ⦃v w⦄, T.Adj v w → IsKleinVertex X T v → ¬ IsKleinVertex X T w)
  (hE : IsTorusGroup E)
include hV hE

/-- A torus group fixes two neighbours of a vertex only if this is a Klein vertex. -/
theorem IsTorusGroup.isKleinVertex (ha : T.Adj v a) (hb : T.Adj v b) (hab : a ≠ b)
    (hEv : E ≤ stabilizer X v) (hEa : E ≤ stabilizer X a) (hEb : E ≤ stabilizer X b) :
    IsKleinVertex X T v := by
  obtain ⟨x, hx, y, hy, hx1, hy1, hne⟩ := hE.exists_ne
  rcases hV v with h | ⟨t, h⟩ | h
  · exact (hab (h.eq_of_smul_eq ha hb hx1 (hEv hx) (hEa hx) (hEb hx))).elim
  · exact (hne ((h.mk_eq_mk ha hb hab hx1 (hEv hx) (hEa hx) (hEb hx)).trans
      (h.mk_eq_mk ha hb hab hy1 (hEv hy) (hEa hy) (hEb hy)).symm)).elim
  · exact h

include hT hKK

/-- A vertex that is fixed by the group of an edge is an end of the edge, or it is next to an end
that is a Klein vertex. -/
theorem IsTorusGroup.eq_or_of_dist (hvw : T.Adj v w) (hd : T.dist v u = T.dist w u + 1)
    (hEv : E ≤ stabilizer X v) (hEw : E ≤ stabilizer X w) (hEu : E ≤ stabilizer X u) :
    u = w ∨ IsKleinVertex X T w ∧ T.Adj w u := by
  rcases eq_or_ne w u with rfl | hwu
  · exact .inl rfl
  obtain ⟨a, ha, hda, hfix⟩ := hT.exists_adj hwu
  have hEa : E ≤ stabilizer X a := fun g hg => hfix g (hEw hg) (hEu hg)
  have hw : IsKleinVertex X T w := hE.isKleinVertex hV hvw.symm ha (by
    rintro rfl
    omega) hEw hEv hEa
  rcases eq_or_ne a u with rfl | hau
  · exact .inr ⟨hw, ha⟩
  obtain ⟨b, hb, hdb, hfix'⟩ := hT.exists_adj hau
  refine (hKK ha hw (hE.isKleinVertex hV ha.symm hb ?_ hEa hEw fun g hg =>
    hfix' g (hEa hg) (hEu hg))).elim
  rintro rfl
  omega

omit hT hV hE in
/-- At most two vertices near an edge are no Klein vertices. -/
theorem exists_pair_of_adj (hvw : T.Adj v w) : ∃ p q : V, ∀ x, ¬ IsKleinVertex X T x →
    (x = w ∨ IsKleinVertex X T w ∧ T.Adj w x) ∨ (x = v ∨ IsKleinVertex X T v ∧ T.Adj v x) →
      x = p ∨ x = q := by
  have key : ∀ {v w}, T.Adj v w → IsKleinVertex X T w → ∃ p q : V, ∀ x, ¬ IsKleinVertex X T x →
      (x = w ∨ IsKleinVertex X T w ∧ T.Adj w x) ∨ (x = v ∨ IsKleinVertex X T v ∧ T.Adj v x) →
        x = p ∨ x = q := fun {v w} hvw hw => by
    obtain ⟨k, b, -, -, -, hall, -⟩ := id hw
    refine ⟨b, k • b, fun x hx h => ?_⟩
    rcases h with (rfl | ⟨-, h⟩) | (rfl | ⟨h, -⟩)
    exacts [(hx hw).elim, hall _ h, hall _ hvw.symm, (hKK hvw h hw).elim]
  by_cases hw : IsKleinVertex X T w
  · exact key hvw hw
  by_cases hv : IsKleinVertex X T v
  · exact (key hvw.symm hv).imp fun p => .imp fun q h x hx hx' => h x hx hx'.symm
  · exact ⟨w, v, fun x _ h => h.imp (fun h => h.resolve_right fun h => hw h.1)
      fun h => h.resolve_right fun h => hv h.1⟩

/-- **Torus groups with members of two fibres** fix an edge. -/
theorem IsTorusGroup.exists_adj_of_mk_ne {x y t s : X} (hx : x ∈ E) (hy : y ∈ E)
    (hu : IsSeifertVertex T u t) (hw : IsSeifertVertex T w s) (hxt : PowerClass.mk x = .mk t)
    (hys : PowerClass.mk y = .mk s) (hne : PowerClass.mk t ≠ .mk s) :
    ∃ a b, T.Adj a b ∧ E ≤ stabilizer X a ∧ E ≤ stabilizer X b := by
  have htf : ∀ {z : X}, z ≠ 1 → ∀ {m : ℤ}, z ^ m = 1 → m = 0 := fun hz m h => by
    by_contra hm
    exact hz (hT.torsionFree _ (isOfFinOrder_iff_zpow_eq_one.2 ⟨m, hm, h⟩))
  obtain ⟨a, b, hab, h1, h2⟩ := exists_adj_meets_of_commute hV hT hu hw hne hxt hys
    (hE.commute hx hy)
  rw [← hxt, PowerClass.meets_mk] at h1
  rw [← hys, PowerClass.meets_mk] at h2
  obtain ⟨m, hm, hxm⟩ := h1
  obtain ⟨n, hn, hyn⟩ := h2
  rw [← hxt, ← hys, ← PowerClass.mk_zpow x hm, ← PowerClass.mk_zpow y hn] at hne
  have hx1 : x ^ m ≠ 1 := fun h => hT.mk_ne_mk_one hu.ne_one (by
    rw [← hxt, ← PowerClass.mk_zpow x hm, h])
  have hy1 : y ^ n ≠ 1 := fun h => hT.mk_ne_mk_one hw.ne_one (by
    rw [← hys, ← PowerClass.mk_zpow y hn, h])
  have hxy := hE.commute (zpow_mem hx m) (zpow_mem hy n)
  replace hx := zpow_mem hx m
  replace hy := zpow_mem hy n
  generalize x ^ m = x at *
  generalize y ^ n = y at *
  -- a product that is in no fibre class
  have hinj : Injective fun k : ℕ => PowerClass.mk (x * y ^ k) := fun k l h => by
    obtain ⟨p, q, hp, hq, e⟩ := PowerClass.mk_eq_mk.1 h
    rw [(hxy.pow_right k).mul_zpow, (hxy.pow_right l).mul_zpow, ← zpow_natCast, ← zpow_natCast,
      ← zpow_mul, ← zpow_mul, ← eq_mul_inv_iff_mul_eq, mul_assoc, ← zpow_neg, ← zpow_add,
      ← inv_mul_eq_iff_eq_mul, ← zpow_neg, ← zpow_add] at e
    by_cases hpq : -q + p = 0
    · rw [hpq, zpow_zero] at e
      have h1 := htf hy1 e.symm
      have h2 : p = q := by omega
      subst h2
      have h3 : ((l : ℤ) - k) * p = 0 := by linarith
      have h4 := (mul_eq_zero.1 h3).resolve_right hp
      omega
    · refine (hne (PowerClass.mk_eq_mk.2 ⟨_, _, hpq, fun h => hpq ?_, e⟩)).elim
      rw [h, zpow_zero] at e
      exact htf hx1 e
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ v t, IsSeifertVertex T v t → PowerClass.mk (x * y ^ k) ≠ .mk t := by
    by_contra! h
    refine Set.infinite_of_injective_forall_mem hinj (fun k => ?_)
      (finite_fibres_meets hV hT hKK hab)
    exact ⟨h k, x * y ^ k, mul_mem hxm (pow_mem hyn k), rfl⟩
  obtain ⟨Q, hQ, hEQ⟩ := exists_isFlat (s := (E : Set X)) (fun g hg k hk => hE.commute hg hk)
    fun z hz => hE.not_isCyclic (isCyclic_of_injective (Subgroup.inclusion hz)
      (Subgroup.inclusion_injective hz))
  have hl : x * y ^ k ≠ 1 := fun h => by
    have h1 : x ^ (1 : ℤ) = y ^ (-k : ℤ) := by
      rw [zpow_one, zpow_neg, zpow_natCast, eq_inv_of_mul_eq_one_left h]
    refine hne (PowerClass.mk_eq_mk.2 ⟨_, _, one_ne_zero, fun h => hx1 ?_, h1⟩)
    rwa [h, zpow_zero, zpow_one] at h1
  have hQE := hT.eq_of_isFlat hV hKK hl hk hQ (hT.isFlat hV hKK hab)
    (hEQ (mul_mem hx (pow_mem hy k))) (mul_mem hxm (pow_mem hyn k))
  exact ⟨a, b, hab, fun g hg => (hQE.le (hEQ hg)).1, fun g hg => (hQE.le (hEQ hg)).2⟩

end Tree

section Marks

variable {Γ V : Type} [Group Γ] [MulAction Γ V] {T : SimpleGraph V} {v w : V} {E : Subgroup Γ}
  {m m' : Mark Γ}

/-- **The marks next to a torus**: the solid pieces that contain its group, and the fibre classes
with a member in this group. -/
def Mark.IsNextTo (E : Subgroup Γ) : Mark Γ → Prop
  | fibre c _ => c.Meets E
  | rigid K _ => E ≤ K
  | torus _ _ => False

/-- The mark of a vertex of a tree of tori. -/
def Mark.IsAtVertex (T : SimpleGraph V) (v : V) : Mark Γ → Prop
  | fibre c _ => ∃ t, IsSeifertVertex T v t ∧ c = .mk t
  | rigid K _ => IsLatticeVertex Γ T v ∧ stabilizer Γ v = K
  | torus _ _ => False

/-- A vertex has one mark. -/
theorem Mark.IsAtVertex.eq (h : m.IsAtVertex T v) (h' : m'.IsAtVertex T v) : m = m' := by
  have key : ∀ {t}, IsLatticeVertex Γ T v → ¬ IsSeifertVertex T v t := fun h h' =>
    h'.ne_one (h.eq_one_of_isFibreOf h'.isFibreOf)
  cases m <;> cases m'
  all_goals first | exact h.elim | exact h'.elim | skip
  · obtain ⟨t, ht, rfl⟩ := h
    obtain ⟨t', ht', rfl⟩ := h'
    congr 1
    exact ht.mk_eq ht'
  · obtain ⟨t, ht, -⟩ := h
    exact (key h'.1 ht).elim
  · obtain ⟨t, ht, -⟩ := h'
    exact (key h.1 ht).elim
  · obtain ⟨-, rfl⟩ := h
    obtain ⟨-, rfl⟩ := h'
    rfl

variable (hT : IsTorusTree Γ T)
include hT

/-- A vertex with a mark is no Klein vertex. -/
theorem Mark.IsAtVertex.not_isKleinVertex (h : m.IsAtVertex T v) : ¬ IsKleinVertex Γ T v :=
  fun hv => by
    cases m with
    | fibre c hc =>
      obtain ⟨t, ht, -⟩ := h
      refine (hv.isEmpty_fibreClass hT).false ⟨.mk ⟨t, ht.smul_eq⟩, ?_⟩
      exact ht.isFibreClass_iff.2 rfl
    | rigid K hK =>
      obtain ⟨t, ht, h'⟩ := hv.exists_isFibreOf hT
      exact ht (h.1.eq_one_of_isFibreOf h')
    | torus => exact h

variable
  (hV : ∀ v, IsLatticeVertex Γ T v ∨ (∃ t : Γ, IsSeifertVertex T v t) ∨ IsKleinVertex Γ T v)
  (hKK : ∀ ⦃v w⦄, T.Adj v w → IsKleinVertex Γ T v → ¬ IsKleinVertex Γ T w)
  (hE : IsTorusGroup E)
include hV hKK hE

/-- The marks next to a torus belong to the ends of its edge, or to the neighbours of an end that is
a Klein vertex. -/
theorem IsTorusGroup.exists_isAtVertex (hvw : T.Adj v w) (hEv : E ≤ stabilizer Γ v)
    (hEw : E ≤ stabilizer Γ w) (hm : m.IsNextTo E) : ∃ x, m.IsAtVertex T x ∧
      ((x = w ∨ IsKleinVertex Γ T w ∧ T.Adj w x) ∨ (x = v ∨ IsKleinVertex Γ T v ∧ T.Adj v x)) := by
  have hdist : ∀ u, T.dist v u = T.dist w u + 1 ∨ T.dist w u = T.dist v u + 1 := fun u => by
    have h1 := hT.isTree.dist_ne_of_adj u hvw
    have h2 := hvw.diff_dist_adj (u := u)
    rw [dist_comm (u := u) (v := v), dist_comm (u := u) (v := w)] at h1 h2
    omega
  cases m with
  | fibre c hc =>
    obtain ⟨u, t, hu, rfl⟩ := (hT.isFibreClass_iff hV hKK).1 hc
    obtain ⟨g, ⟨hgE, hgu⟩, hg⟩ := PowerClass.Meets.exists_mem_inf (L := stabilizer Γ u) hm
      ⟨t, hu.smul_eq, rfl⟩
    rcases hdist u with hd | hd
    · obtain ⟨x, s, hx, e, h⟩ := exists_isSeifertVertex_of_dist hV hT hKK hu hvw hd hg (hEv hgE)
        (hEw hgE) hgu
      exact ⟨x, ⟨s, hx, e⟩, .inl h⟩
    · obtain ⟨x, s, hx, e, h⟩ := exists_isSeifertVertex_of_dist hV hT hKK hu hvw.symm hd hg
        (hEw hgE) (hEv hgE) hgu
      exact ⟨x, ⟨s, hx, e⟩, .inr h⟩
  | rigid K hK =>
    obtain ⟨u, hu, rfl⟩ := (hT.isSolidPiece_iff hV).1 hK
    refine ⟨u, ⟨hu, rfl⟩, (hdist u).imp (fun hd => ?_) fun hd => ?_⟩
    · exact hE.eq_or_of_dist hT hV hKK hvw hd hEv hEw hm
    · exact hE.eq_or_of_dist hT hV hKK hvw.symm hd hEw hEv hm
  | torus => exact hm.elim

/-- A torus with two different marks next to it is an edge. -/
theorem IsTorusGroup.exists_adj_of_isNextTo (hm : m.IsNextTo E) (hm' : m'.IsNextTo E)
    (hne : m ≠ m') : ∃ a b, T.Adj a b ∧ E ≤ stabilizer Γ a ∧ E ≤ stabilizer Γ b := by
  have key : ∀ {K : Subgroup Γ}, IsSolidPiece K → E ≤ K →
      ∃ a b, T.Adj a b ∧ E ≤ stabilizer Γ a ∧ E ≤ stabilizer Γ b := fun hK h => by
    obtain ⟨u, hu, rfl⟩ := (hT.isSolidPiece_iff hV).1 hK
    obtain ⟨b, hb, h'⟩ := hu.exists_adj hT h (fun x hx y hy => hE.commute hx hy)
      (hE.not_isCyclic)
    exact ⟨u, b, hb, h, h'⟩
  cases m with
  | rigid K hK => exact key hK hm
  | torus => exact hm.elim
  | fibre c hc =>
    cases m' with
    | rigid K hK => exact key hK hm'
    | torus => exact hm'.elim
    | fibre d hd =>
      obtain ⟨u, t, hu, rfl⟩ := (hT.isFibreClass_iff hV hKK).1 hc
      obtain ⟨w, s, hw, rfl⟩ := (hT.isFibreClass_iff hV hKK).1 hd
      obtain ⟨x, hx, hxt⟩ := hm
      obtain ⟨y, hy, hys⟩ := hm'
      exact hE.exists_adj_of_mk_ne hT hV hKK hx hy hu hw hxt hys fun h => hne (by simp only [h])

/-- **There are at most two marks next to a torus.** -/
theorem IsTorusTree.eq_or_of_isNextTo {m₁ m₂ m₃ : Mark Γ} (h₁ : m₁.IsNextTo E)
    (h₂ : m₂.IsNextTo E) (h₃ : m₃.IsNextTo E) : m₁ = m₂ ∨ m₃ = m₁ ∨ m₃ = m₂ := by
  by_cases h12 : m₁ = m₂
  · exact .inl h12
  obtain ⟨a, b, hab, hEa, hEb⟩ := hE.exists_adj_of_isNextTo hT hV hKK h₁ h₂ h12
  obtain ⟨p, q, hpq⟩ := exists_pair_of_adj hKK hab
  have key : ∀ {m : Mark Γ}, m.IsNextTo E → m.IsAtVertex T p ∨ m.IsAtVertex T q := fun hm => by
    obtain ⟨x, hx, h⟩ := hE.exists_isAtVertex hT hV hKK hab hEa hEb hm
    rcases hpq x (hx.not_isKleinVertex hT) h with rfl | rfl
    exacts [.inl hx, .inr hx]
  rcases key h₁ with h | h <;> rcases key h₂ with h' | h' <;> rcases key h₃ with h'' | h''
  all_goals first | exact (h12 (h.eq h')).elim | exact .inr (.inl (h''.eq h)) |
    exact .inr (.inr (h''.eq h'))

end Marks

end UniversalPairing
