/-
The marks at a torus that are seen in the boundary of a part.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.EdgeSides
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.MarkPartners
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.VisibleTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Proofs.Crossing

/-!
# Marks at a torus and the boundary of a part

A closed three-manifold is the union of a part and its mirror image.  An outer piece of the part
lies at a component of the boundary that is no torus, and it is bounded by tori.  At most one of the
marks next to such a torus is visible in the component: the mark of the piece on the side of the
component.  The torus itself is not visible there if it is a mark.

## Main definitions

* `UniversalPairing.Mark.IsBeside`: the marks next to a torus, and the torus.

## Main results

* `UniversalPairing.IsCuspVertex.not_isLarge`: what keeps the class of an element of a torus.
* `UniversalPairing.Mark.IsBeside.of_footprint_eq`: these marks are known by their footprints.
* `UniversalPairing.IsSeamMap.isAtVertex_of_isVisibleIn`: the marks at a torus that are visible in a
  component of the boundary.
* `UniversalPairing.IsSeamMap.nearFootprint_eq_of_leaf`: those at a torus of the boundary.
-/

open Function SimpleGraph MulAction Canon.TreeSplitting
open scoped commutatorElement

namespace UniversalPairing

/-- **The classes of the elements of an edge at a cusp vertex** are kept by few elements of its
group. -/
theorem IsCuspVertex.not_isLarge {G V : Type*} [Group G] [MulAction G V] {T : SimpleGraph V}
    (hT : IsTorusTree G T) {a b : V} (ha : IsCuspVertex G T a) (hab : T.Adj a b) {g : G}
    (hg : g ≠ 1) (hga : g • a = a) (hgb : g • b = b) :
    ¬ IsLarge (stabilizer G (PowerClass.mk g) ⊓ stabilizer G a) := by
  rintro ⟨x, hx, y, hy, z, hz, t, ht, hne⟩
  obtain ⟨m, hm, hxy⟩ := PowerClass.exists_commute_zpow (pow_mem hx.1 2) (pow_mem hy.1 2)
  obtain ⟨n, hn, hzt⟩ := PowerClass.exists_commute_zpow (pow_mem hz.1 2) (pow_mem ht.1 2)
  have hmn : g ^ (m * n) ≠ 1 := fun h => hT.mk_ne_mk_one hg (by
    rw [← PowerClass.mk_zpow g (mul_ne_zero hm hn), h])
  have key : ∀ {x y : G}, x ∈ stabilizer G a → y ∈ stabilizer G a →
      Commute ⁅x ^ 2, y ^ 2⁆ (g ^ (m * n)) → ⁅x ^ 2, y ^ 2⁆ • a = a ∧ ⁅x ^ 2, y ^ 2⁆ • b = b :=
    fun {x y} hx hy h => by
      have h1 : ⁅x ^ 2, y ^ 2⁆ ∈ stabilizer G a :=
        mul_mem (mul_mem (mul_mem (pow_mem hx 2) (pow_mem hy 2)) (inv_mem (pow_mem hx 2)))
          (inv_mem (pow_mem hy 2))
      have h2 := hT.smul_adj ⁅x ^ 2, y ^ 2⁆ hab
      rw [mem_stabilizer_iff.1 h1] at h2
      have h3 : g ^ (m * n) ∈ stabilizer G b := zpow_mem hgb _
      refine ⟨h1, ha.eq_of_smul_eq h2 hab hmn (zpow_mem (K := stabilizer G a) hga _) ?_ h3⟩
      rw [smul_smul, ← h.eq, mul_smul, mem_stabilizer_iff.1 h3]
  obtain ⟨h1, h2⟩ := key hx.2 hy.2 (by
    rw [zpow_mul]
    exact hxy.zpow_right n)
  obtain ⟨h3, h4⟩ := key hz.2 ht.2 (by
    rw [mul_comm, zpow_mul]
    exact hzt.zpow_right m)
  exact hne (hT.isCommutativeTree.commute hab _ _ h1 h2 h3 h4)

variable {G Γ V U N : Type} {Q E : Type} [Group G] [Group Γ] [MulAction G V] [MulAction Γ U]
  [MulAction Γ Q] [MulAction G E] [MulAction Γ N]

/-- **The marks beside a torus**: those next to it, and the torus itself. -/
def Mark.IsBeside (T : Subgroup Γ) (m : Mark Γ) : Prop :=
  m.IsNextTo T ∨ m.IsAt T

/-- A footprint tells whether its mark is beside a torus. -/
theorem Mark.IsBeside.of_footprint_eq {Γ' : Type} [Group Γ'] {f : G →* Γ} {f' : G →* Γ'}
    (hf' : Injective f') {L : Subgroup G} (hL : IsFlat (L.map f)) {m : Mark Γ} {m' : Mark Γ'}
    (h : m'.footprint f' = m.footprint f) (hm : m'.IsBeside (L.map f')) :
    m.IsBeside (L.map f) := by
  obtain ⟨h1, h2, h3⟩ := Footprint.ext_iff.1 h
  have hc : m'.colour = m.colour :=
    (colour_toFootprint m').symm.trans (h1.trans (colour_toFootprint m))
  match m, m', hc with
  | fibre c _, fibre c' _, _ =>
    obtain ⟨_, ⟨l, hl, rfl⟩, e⟩ := hm.elim id id
    exact .inl ⟨f l, ⟨l, hl, rfl⟩, h2.subset e⟩
  | rigid K _, rigid K' _, _ =>
    replace hm : L.map f' ≤ K' := hm.resolve_right id
    exact .inl (Subgroup.map_le_iff_le_comap.2 ((Subgroup.map_le_iff_le_comap.1 hm).trans h3.le))
  | torus A hA, torus A' _, _ =>
    obtain rfl : A' = L.map f' := hm.resolve_left id
    have h4 : L.map f ≤ A := Subgroup.map_le_iff_le_comap.2
      ((Subgroup.comap_map_eq_self_of_injective hf' L).ge.trans h3.le)
    refine .inr (le_antisymm (fun x hx => ?_) h4)
    rw [← hL.centralizer_eq]
    exact fun y hy => hA.commute (h4 hy) hx

namespace IsSeamMap

variable {f : G →* Γ} {T : SimpleGraph V} {R : SimpleGraph U} {u : V → V → U} {r : V → Q}
  {κ : U → Q} {S : SimpleGraph N} {o : N} {ε : E → N} {τ : E → V}
  (hS : IsSeamMap f T r S o ε τ) (h : IsSideMap f T R u r κ) (hT : IsTorusTree G T)
  (hR : IsTorusTree Γ R) {a b : V} (hab : T.Adj a b)
  (hV : ∀ v, IsLatticeVertex Γ R v ∨ (∃ t : Γ, IsSeifertVertex R v t) ∨ IsKleinVertex Γ R v)
  (hK : ¬ IsKleinVertex Γ R (u a b))
include hS h hT hR hab hV hK

/-- **The marks at a torus that are visible in the boundary.**  The other part at the component `e`
of the boundary is a mirror image, and the component belongs to the outer vertex `a`.  If a mark
beside the torus from `a` to `b` is visible in the component, then it is the mark of the piece on
the side of `a`. -/
theorem isAtVertex_of_isVisibleIn (ha : IsCuspVertex G T a) {e : E} (he : τ e = a)
    (hea : stabilizer G e ≤ stabilizer G a) {f' : G →* Γ} {ε' : E → N}
    (hf' : IsVertexModel S (ε e) f' ε') (he' : ε' e = o) (hff' : ∀ x ∈ stabilizer G e, f' x = f x)
    {x y : G} (hx : x • a = a) (hy : y • a = a) (hxy : ¬ Commute x y) {m : Mark Γ}
    (hm : m.IsBeside ((stabilizer G a ⊓ stabilizer G b).map f))
    (hme : m.IsVisibleIn ((stabilizer G e).map f)) : m.IsAtVertex R (u a b) := by
  have key : ∀ {l : G}, l ≠ 1 → l ∈ stabilizer G a ⊓ stabilizer G b → f l ∈ (stabilizer G e).map f →
      ∃ t : Γ, IsSeifertVertex R (u a b) t ∧ PowerClass.mk (f l) = .mk t := fun hl hlE hle =>
    hS.exists_isSeifertVertex_of_smul_eq h hT hR hab hV hK he hf' he' hff' hx hy hxy hl hlE.1 hlE.2
      ((Subgroup.mem_map_iff_mem hS.injective).1 hle)
  cases m with
  | fibre c hc =>
    replace hm : c.Meets ((stabilizer G a ⊓ stabilizer G b).map f) := hm.elim id id
    rcases hme with hme | hme
    · obtain ⟨_, ⟨⟨l, hl, rfl⟩, hle⟩, rfl⟩ := hm.exists_mem_inf hme
      obtain ⟨t, ht, h1⟩ := key (fun h1 => hc.ne_one (by rw [h1, map_one])) hl hle
      exact ⟨t, ht, h1⟩
    · obtain ⟨_, ⟨l, hl, rfl⟩, rfl⟩ := hm
      refine (ha.not_isLarge hT hab (g := l) (fun h1 => hc.ne_one ?_) hl.1 hl.2 ?_).elim
      · rw [h1, map_one]
      · refine (isLarge_map_iff hS.injective).1 (hme.mono ?_)
        rintro _ ⟨hg, z, hz, rfl⟩
        exact ⟨z, ⟨(PowerClass.comap_stabilizer_map hS.injective (.mk l)).le hg, hea hz⟩, rfl⟩
  | rigid K hK' =>
    obtain ⟨w, hw, rfl⟩ := (hR.isSolidPiece_iff hV).1 hK'
    obtain ⟨_, ⟨hg, g, hge, rfl⟩, _, ⟨hk, k, hke, rfl⟩, hgk⟩ := hme
    obtain rfl := hS.eq_of_not_commute h hR hab hV hK (w := w)
      ((h.stabilizer_eq hab).le.trans (hm.resolve_right id)) he hg hk
      (by rw [← hS.smul_edge, hge]) (by rw [← hS.smul_edge, hke]) hgk
    exact ⟨hw, rfl⟩
  | torus A hA =>
    obtain rfl : A = (stabilizer G a ⊓ stabilizer G b).map f := hm.resolve_left id
    obtain ⟨⟨_, ⟨l, hl, rfl⟩, hle⟩, hl1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hme
    obtain ⟨t, ht, h1⟩ := key (fun h1 => hl1 (Subtype.ext ((congrArg f h1).trans (map_one f)))) hl
      hle
    exact (hA.not_meets _ ht.isFibreClass ⟨_, ⟨l, hl, rfl⟩, h1⟩).elim

/-- **The marks at a torus of the boundary** that are visible in this torus.  The two sides of the
torus are mirror images.  So there is only one such mark, and it is the mark next to the torus. -/
theorem nearFootprint_eq_of_leaf
    (hKK : ∀ ⦃v w⦄, R.Adj v w → IsKleinVertex Γ R v → ¬ IsKleinVertex Γ R w)
    (hleaf : ∀ c, T.Adj a c → c = b) {e : E} (he : ∀ e', τ e' = a ↔ e' = e)
    (hmir : ∀ e, ∃ (f' : G →* Γ) (ε' : E → N), IsVertexModel S (ε e) f' ε' ∧ ε' e = o ∧
      ∀ x ∈ stabilizer G e, f' x = f x) (hK' : ¬ IsKleinVertex Γ R (u b a)) {x y : G}
    (hx : x • b = b) (hy : y • b = b) (hxy : ¬ Commute x y)
    (ha : ∀ x ∈ stabilizer G a, ∀ y ∈ stabilizer G a, Commute x y)
    (hea : stabilizer G e ≤ stabilizer G a) {m : Mark Γ}
    (hm : m.IsBeside ((stabilizer G a ⊓ stabilizer G b).map f))
    (hme : m.IsVisibleIn ((stabilizer G e).map f)) :
    nearFootprint f R u (a, b) = m.footprint f := by
  have hadj : PreservesAdj G T := fun g _ _ => hT.smul_adj g
  have hE : IsTorusGroup ((stabilizer G a ⊓ stabilizer G b).map f) :=
    (isTorusGroup_map_iff hS.injective).2 (hT.isTorusGroup hab)
  -- a hyperbolic piece behind the torus is not visible
  have hend : ∀ {t}, IsEndFootprint f R u (a, b) t → ∃ s : Γ, IsSeifertVertex R (u a b) s := by
    rintro _ ⟨hv, m, hm, rfl⟩
    cases m with
    | fibre c hc => exact hm.imp fun _ => And.left
    | rigid K hK =>
      obtain ⟨g, hg, k, hk, hgk⟩ := hv
      have key {g : G} (hg : f g ∈ K) : g • a = a :=
        h.smul_eq_of_region hR.isTree hT.isTree hadj hab (by
          rw [← h.region_side hab, ← h.smul_region, show f g • u a b = u a b from hm.2.ge hg])
      exact (hgk (ha g (key hg) k (key hk))).elim
    | torus => exact hm.elim
  -- a class on one of the two sides has a member in the torus
  have hfib : ∀ {a b} {s : Γ}, T.Adj a b → IsSeifertVertex R (u a b) s →
      s ∈ (stabilizer G a ⊓ stabilizer G b).map f := fun hab hs =>
    (h.stabilizer_eq hab).le ⟨hs.smul_eq, hs.smul_eq_of_adj (h.adj hab)⟩
  cases m with
  | fibre c hc =>
    replace hm : c.Meets ((stabilizer G a ⊓ stabilizer G b).map f) := hm.elim id id
    have hvis : ((Mark.fibre c hc).footprint f).IsVisible := by
      obtain ⟨_, ⟨l, -, rfl⟩, hl⟩ := hm
      exact .inl ⟨l, hl⟩
    have key : (Mark.fibre c hc).IsAtVertex R (u a b) →
        nearFootprint f R u (a, b) = (Mark.fibre c hc).footprint f := fun h1 =>
      IsEndFootprint.nearFootprint_eq ⟨hvis, _, h1, rfl⟩
    obtain ⟨p, hp, (rfl | h1) | rfl | h1⟩ := hE.exists_isAtVertex hR hV hKK (h.adj hab)
      ((h.stabilizer_eq hab).ge.trans inf_le_left) ((h.stabilizer_eq hab).ge.trans inf_le_right)
      (m := .fibre c hc) hm
    · by_cases h1 : ∃ t, IsEndFootprint f R u (a, b) t
      · obtain ⟨t, ht⟩ := h1
        obtain ⟨s, hs⟩ := hend ht
        obtain ⟨s', hs', e1⟩ := hS.exists_isSeifertVertex_of_leaf h hT hR hab hV hleaf he hmir hK'
          hx hy hxy hs
        obtain ⟨t', ht', rfl⟩ := hp
        exact key ⟨s, hs, (ht'.mk_eq hs').trans e1.symm⟩
      · have h2 : ∃ t, IsEndFootprint f R u (a, b).swap t ∧ t.colour = 0 :=
          ⟨_, ⟨hvis, _, hp, rfl⟩, rfl⟩
        rw [nearFootprint, dif_neg h1, dif_pos h2]
        exact h2.choose_spec.1.eq ⟨hvis, _, hp, rfl⟩
    · exact (hK' h1.1).elim
    · exact key hp
    · exact (hK h1.1).elim
  | rigid K hK' =>
    obtain ⟨_, ⟨-, g, hge, rfl⟩, _, ⟨-, k, hke, rfl⟩, hgk⟩ := hme
    exact (hgk ((ha g (hea hge) k (hea hke)).map f)).elim
  | torus A hA =>
    obtain rfl : A = (stabilizer G a ⊓ stabilizer G b).map f := hm.resolve_left id
    have h1 : ¬ ∃ t, IsEndFootprint f R u (a, b) t := fun ⟨t, ht⟩ => by
      obtain ⟨s, hs⟩ := hend ht
      exact hA.not_meets _ hs.isFibreClass ⟨s, hfib hab hs, rfl⟩
    have h2 : ¬ ∃ t, IsEndFootprint f R u (a, b).swap t ∧ t.colour = 0 := by
      rintro ⟨_, ⟨-, m, hm', rfl⟩, h0⟩
      cases m with
      | fibre c hc =>
        obtain ⟨s, hs, -⟩ := hm'
        exact hA.not_meets _ hs.isFibreClass
          ⟨s, inf_comm (stabilizer G a) _ ▸ hfib hab.symm hs, rfl⟩
      | rigid K hK => exact one_ne_zero h0
      | torus => exact hm'
    have h3 : stabilizer G (a, b) =
        ((stabilizer G a ⊓ stabilizer G b).map f).comap f := by
      rw [Subgroup.comap_map_eq_self_of_injective hS.injective]
      ext g
      exact Prod.ext_iff
    rw [nearFootprint, dif_neg h1, dif_neg h2]
    exact Footprint.ext rfl (congrArg SetLike.coe h3) h3

end IsSeamMap

end UniversalPairing
