/-
The fibres at the neighbours of a Klein vertex of a tree of tori.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.FibreKinds

/-!
# The neighbours of a Klein vertex

The fibre of a Seifert vertex is unique up to powers.  The group of a Klein vertex exchanges its two
neighbours.  If these are Seifert vertices with one fibre, then a power of the fibre spans a normal
subgroup of the group of the Klein vertex.

## Main results

* `UniversalPairing.IsSeifertVertex.mk_eq`: the fibre of a Seifert vertex.
* `UniversalPairing.IsKleinVertex.exists_normal`: the normal subgroup.
-/

open Function MulAction Set SimpleGraph
open LowDimensionalTopology.SeifertBordered

namespace UniversalPairing

variable {X V : Type*} [Group X] [MulAction X V] {T : SimpleGraph V} {s v w : V} {t t' g : X}

/-- The fibre of a Seifert vertex is a member of the fibre class of the vertex group. -/
theorem IsSeifertVertex.exists_fibreClass (h : IsSeifertVertex T v t) :
    ∃ c : FibreClass (stabilizer X v), c.1.map (stabilizer X v).subtype = .mk t := by
  obtain ⟨ε, g, r, n, α, β, e, a, hL, -, rfl, -⟩ := h
  exact ⟨⟨.map e.symm.toMonoidHom (.mk fibre),
    (isFibreClass_map_equiv_iff e.symm).2 ((isFibreClass_iff_of_bordered hL).2 rfl)⟩, rfl⟩

/-- **The fibre of a Seifert vertex** is unique up to powers. -/
theorem IsSeifertVertex.mk_eq (h : IsSeifertVertex T v t) (h' : IsSeifertVertex T v t') :
    PowerClass.mk t = .mk t' := by
  obtain ⟨c, hc⟩ := h.exists_fibreClass
  obtain ⟨c', hc'⟩ := h'.exists_fibreClass
  have := h.subsingleton_fibreClass
  rw [← hc, ← hc', Subsingleton.elim c c']

/-- The fibre of a Seifert vertex fixes it. -/
theorem IsSeifertVertex.smul_eq (h : IsSeifertVertex T v t) : t • v = v := by
  obtain ⟨ε, g, r, n, α, β, e, a, -, -, rfl, -⟩ := h
  exact (e.symm fibre).2

/-- The fibre of a Seifert vertex is not the identity. -/
theorem IsSeifertVertex.ne_one (h : IsSeifertVertex T v t) : t ≠ 1 := by
  rintro rfl
  obtain ⟨c, hc⟩ := h.exists_fibreClass
  refine c.2.ne_one (PowerClass.map_injective (stabilizer X v).subtype_injective ?_)
  rw [hc, PowerClass.map_mk, map_one]

/-- The group of a Seifert vertex is not commutative. -/
theorem IsSeifertVertex.exists_not_commute (h : IsSeifertVertex T v t) :
    ∃ a b : X, a • v = v ∧ b • v = v ∧ ¬ Commute a b := by
  obtain ⟨c, -⟩ := h.exists_fibreClass
  obtain ⟨a, -, b, -, hab⟩ := c.2.isLarge.exists_not_commute
  exact ⟨_, _, (a * a).2, (b * b).2, fun h => hab (Subtype.ext h)⟩

/-- Two vertices of a tree have at most one common neighbour. -/
theorem eq_of_common_neighbours (hT : T.IsTree) {s' : V} (hne : v ≠ w) (hv : T.Adj s v)
    (hw : T.Adj s w) (hv' : T.Adj s' v) (hw' : T.Adj s' w) : s = s' := by
  have hp : ∀ {s} (hv : T.Adj s v) (hw : T.Adj s w), (Walk.cons hv.symm (.cons hw .nil)).IsPath :=
    fun hv hw => by simp [hne, hv.ne', hw.ne]
  have h := congrArg (fun p : T.Path v w => p.1.getVert 1)
    ((hT.isAcyclic.subsingleton_path v w).elim ⟨_, hp hv hw⟩ ⟨_, hp hv' hw'⟩)
  simpa using h

/-- The two neighbours of a Klein vertex are exchanged. -/
theorem IsKleinVertex.exists_swap (hT : IsTorusTree X T) (h : IsKleinVertex X T s)
    (hv : T.Adj s v) (hw : T.Adj s w) (hne : v ≠ w) :
    (∃ g : X, g • s = s ∧ g • v = w ∧ g • w = v) ∧ ∀ c, T.Adj s c → c = v ∨ c = w := by
  obtain ⟨k, b, hk, hb, hkb, hall, -⟩ := h
  have hkk : k • k • b = b := by
    have h1 := hT.smul_adj k (hT.smul_adj k hb)
    rw [hk, hk] at h1
    exact (hall _ h1).resolve_right fun h => hkb (smul_left_cancel k h)
  rcases hall v hv with rfl | rfl <;> rcases hall w hw with rfl | rfl
  · exact absurd rfl hne
  · exact ⟨⟨k, hk, rfl, hkk⟩, hall⟩
  · exact ⟨⟨k, hk, hkk, rfl⟩, fun c hc => (hall c hc).symm⟩
  · exact absurd rfl hne

/-- The group of a Klein vertex has an element whose centraliser is not commutative. -/
theorem IsKleinVertex.exists_commute (hT : IsTorusTree X T) (h : IsKleinVertex X T v) :
    ∃ a x y : stabilizer X v, a ≠ 1 ∧ Commute a x ∧ Commute a y ∧ ¬ Commute x y := by
  obtain ⟨k, b, hk, hb, hkb, hall, x, hx, hxb, hxk⟩ := h
  have hkk : k • k • b = b := by
    have h1 := hT.smul_adj k (hT.smul_adj k hb)
    rw [hk, hk] at h1
    exact (hall _ h1).resolve_right fun h => hkb (smul_left_cancel k h)
  refine ⟨⟨k, hk⟩ * ⟨k, hk⟩, ⟨x, hx⟩, ⟨k, hk⟩, fun h1 => hkb ?_, Subtype.ext ?_,
    (Commute.refl _).mul_left (Commute.refl _), fun h => hxk (congrArg Subtype.val h)⟩
  · have h2 : k = 1 := hT.torsionFree k (isOfFinOrder_iff_pow_eq_one.2
      ⟨2, two_pos, by rw [pow_two]; exact congrArg Subtype.val h1⟩)
    rw [h2, one_smul]
  · exact hT.isCommutativeTree.commute hb (k * k) x (by rw [mul_smul, hk, hk])
      (by rw [mul_smul, hkk]) hx hxb

/-- **One fibre on both sides of a Klein vertex** has a power that spans a normal subgroup of the
group of the vertex. -/
theorem IsKleinVertex.exists_normal (hT : IsTorusTree X T) (h : IsKleinVertex X T s)
    (hv : T.Adj s v) (hw : T.Adj s w) (hne : v ≠ w) (ht : t • v = v) (ht' : t' • w = w)
    (ht1 : t ≠ 1) (e : PowerClass.mk t = .mk t')
    (hconj : ∀ g : X, g • v = w → PowerClass.mk (g * t * g⁻¹) = .mk t') :
    ∃ a : X, a ≠ 1 ∧ PowerClass.mk a = .mk t ∧ a • s = s ∧ a • v = v ∧ a • w = w ∧
      ∀ g, g • s = s → g * a * g⁻¹ = a ∨ g * a * g⁻¹ = a⁻¹ := by
  obtain ⟨⟨g, hgs, hgv, hgw⟩, hall⟩ := h.exists_swap hT hv hw hne
  obtain ⟨m, n, hm, hn, hmn⟩ := PowerClass.mk_eq_mk.1 e
  have hpow : ∀ {x : X} {i : ℤ}, x ≠ 1 → x ^ i = 1 → i = 0 := fun {x i} hx h => by
    by_contra hi
    exact hT.not_isOfFinOrder hx (isOfFinOrder_iff_zpow_eq_one.2 ⟨i, hi, h⟩)
  have hfix : ∀ {x : X} {y : V} {i : ℤ}, x • y = y → x ^ i • y = y := fun {x y i} h =>
    mem_stabilizer_iff.1 (zpow_mem (mem_stabilizer_iff.2 h) i)
  set a := t ^ m with ha
  have hav : a • v = v := hfix ht
  have haw : a • w = w := by rw [hmn]; exact hfix ht'
  have has : a • s = s := eq_of_common_neighbours hT.isTree hne
    (by have := hT.smul_adj a hv; rwa [hav] at this)
    (by have := hT.smul_adj a hw; rwa [haw] at this) hv hw
  have ha1 : a ≠ 1 := fun h => hm (hpow ht1 h)
  have hcomm := fun {x y : X} => hT.isCommutativeTree.commute hv x y
  -- the conjugate by the exchange
  set b := g * a * g⁻¹ with hb
  have hbs : b • s = s := by
    rw [hb, mul_smul, mul_smul, inv_smul_eq_iff.2 hgs.symm, has, hgs]
  have hbv : b • v = v := by
    rw [hb, mul_smul, mul_smul, inv_smul_eq_iff.2 hgw.symm, haw, hgw]
  have hba : g * b * g⁻¹ = a := by
    have := hcomm (x := g * g) (y := a) (by rw [mul_smul, hgs, hgs]) (by rw [mul_smul, hgv, hgw])
      has hav
    rw [hb, show g * (g * a * g⁻¹) * g⁻¹ = g * g * a * (g * g)⁻¹ by group, this.eq]
    group
  have hab : b = a ∨ b = a⁻¹ := by
    have h1 : PowerClass.mk b = .mk a := by
      rw [hb, ← PowerClass.smul_mk, ha, PowerClass.mk_zpow _ hm, PowerClass.smul_mk, hconj g hgv, e]
    obtain ⟨p, q, hp, hq, hpq⟩ := PowerClass.mk_eq_mk.1 h1
    have h2 : a ^ p = b ^ q := by
      have := congrArg (fun x => g * x * g⁻¹) hpq
      simpa only [← conj_zpow, hba, ← hb] using this
    have h3 : p * p = q * q := sub_eq_zero.1 (hpow ha1 (by
      rw [zpow_sub, zpow_mul, h2, ← zpow_mul, mul_comm q p, zpow_mul, hpq, ← zpow_mul,
        mul_inv_cancel]))
    have hc : Commute b a := hcomm hbs hbv has hav
    have hroot : ∀ {x : X}, x ^ p = 1 → x = 1 := fun {x} hx => by
      by_contra hx1
      exact hp (hpow hx1 hx)
    rcases mul_self_eq_mul_self_iff.1 h3 with rfl | rfl
    · left
      rw [← mul_inv_eq_one]
      exact hroot (by rw [hc.inv_right.mul_zpow, hpq, inv_zpow, mul_inv_cancel])
    · right
      rw [← mul_eq_one_iff_eq_inv]
      exact hroot (by rw [hc.mul_zpow, hpq]; group)
  refine ⟨a, ha1, PowerClass.mk_zpow _ hm, has, hav, haw, fun l hl => ?_⟩
  rcases hall (l • v) (by have := hT.smul_adj l hv; rwa [hl] at this) with h1 | h1
  · exact .inl (by rw [(hcomm hl h1 has hav).eq, mul_inv_cancel_right])
  · have h2 : Commute (g⁻¹ * l) a := hcomm (by rw [mul_smul, hl, inv_smul_eq_iff, hgs])
      (by rw [mul_smul, h1, inv_smul_eq_iff, hgv]) has hav
    rwa [show l * a * l⁻¹ = g * ((g⁻¹ * l) * a * (g⁻¹ * l)⁻¹) * g⁻¹ by group, h2.eq,
      mul_inv_cancel_right]

end UniversalPairing
