/-
Fibre classes next to the tori at the boundary of a three-manifold.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.EdgeClasses
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.CuspVertex
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.KleinMatching

/-!
# Classes next to tori

A group acts on a tree of tori.  An element of the group of an edge at a cusp vertex has a common
power with its conjugate.  Then the conjugation keeps the group of the edge, or the other end is a
Seifert vertex and the element has a common power with the fibre.

## Main results

* `UniversalPairing.IsTorusTree.stabilizer_smul_eq_or`: the two cases.
-/

open Function MulAction

namespace UniversalPairing

variable {X : Type} {V : Type*} [Group X] [MulAction X V] {T : SimpleGraph V} {a b : V} {τ : X}

/-- **An element of a torus at a cusp vertex and its conjugates.** -/
theorem IsTorusTree.stabilizer_smul_eq_or (hT : IsTorusTree X T)
    (hV : ∀ v, IsCuspVertex X T v ∨ (∃ t : X, IsSeifertVertex T v t) ∨ IsKleinVertex X T v)
    (ha : IsCuspVertex X T a) (hab : T.Adj a b) (hτ : τ ≠ 1) (hτa : τ • a = a) (hτb : τ • b = b)
    {x : X} (hx : PowerClass.mk (x * τ * x⁻¹) = .mk τ) :
    stabilizer X (x • (a, b)) = stabilizer X (a, b) ∨
      ∃ t, IsSeifertVertex T b t ∧ PowerClass.mk τ = .mk t := by
  obtain ⟨m, n, -, hn, hmn⟩ := PowerClass.mk_eq_mk.1 hx
  -- a common power, which fixes both edges
  have hfix : ∀ {v : V} (i : ℤ), τ • v = v → τ ^ i • v = v := fun i h =>
    mem_stabilizer_iff.1 (zpow_mem (mem_stabilizer_iff.2 h) i)
  have hfix' : ∀ {v : V}, τ • v = v → τ ^ n • x • v = x • v := fun h => by
    rw [← hmn, conj_zpow, mul_smul, mul_smul, inv_smul_smul, hfix m h]
  have hσ : τ ^ n ≠ 1 := fun h => hT.not_isOfFinOrder hτ (isOfFinOrder_iff_zpow_eq_one.2 ⟨n, hn, h⟩)
  have hmk : PowerClass.mk (τ ^ n) = .mk τ := PowerClass.mk_zpow _ hn
  have hcusp : ∀ (y : X) {u w : V} {g : X}, T.Adj (y • a) u → T.Adj (y • a) w → g ≠ 1 →
      g • y • a = y • a → g • u = u → g • w = w → u = w := fun y {u w g} hu hw hg h1 h2 h3 => by
    have hc : ∀ {v : V}, g • v = v → (y⁻¹ * g * y) • y⁻¹ • v = y⁻¹ • v := fun h => by
      rw [mul_smul, mul_smul, smul_inv_smul, h]
    have hu' := hT.smul_adj y⁻¹ hu
    have hw' := hT.smul_adj y⁻¹ hw
    rw [inv_smul_smul] at hu' hw'
    refine smul_left_cancel y⁻¹ (ha.eq_of_smul_eq hu' hw' (fun h => hg ?_) ?_ (hc h2) (hc h3))
    · rwa [mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right] at h
    · simpa only [inv_smul_smul] using hc h1
  set σ := τ ^ n
  have hσa : σ • a = a := hfix n hτa
  have hσb : σ • b = b := hfix n hτb
  have hxab := hT.smul_adj x hab
  rcases eq_or_ne a (x • a) with h1 | h1
  · rw [← h1] at hxab
    have h2 := ha.eq_of_smul_eq hab hxab hσ hσa hσb (hfix' hτb)
    exact .inl (by rw [Prod.smul_mk, ← h1, ← h2])
  obtain ⟨c, hc, hdc, hfc⟩ := hT.exists_adj h1
  obtain rfl : b = c := ha.eq_of_smul_eq hab hc hσ hσa hσb (hfc σ hσa (hfix' hτa))
  rcases eq_or_ne b (x • a) with h2 | h2
  · have h3 : a = x • b := hcusp x (h2 ▸ hab.symm) hxab hσ (hfix' hτa) hσa (hfix' hτb)
    exact absurd h3.symm (hT.smul_ne x hab h2.symm)
  obtain ⟨c, hc, hdc', hfc⟩ := hT.exists_adj h2
  have hσc := hfc σ hσb (hfix' hτa)
  have hac : a ≠ c := fun h => by
    rw [← h] at hdc'
    omega
  rcases hV b with hb | ⟨t, hb⟩ | hb
  · exact absurd (hb.eq_of_smul_eq hab.symm hc hσ hσb hσa hσc) hac
  · exact .inr ⟨t, hb, hmk.symm.trans (hb.mk_eq_mk hab.symm hc hac hσ hσb hσa hσc)⟩
  obtain ⟨k, hk, hka, hall, -⟩ := hb.exists_exchange hT.smul_adj hab.symm
  obtain rfl : c = k • a := (hall c hc).resolve_left hac.symm
  rcases eq_or_ne (k • a) (x • a) with h3 | h3
  · -- the other edge at a Klein vertex
    have h4 : b = x • b := hcusp k hc.symm (h3 ▸ hxab) hσ hσc hσb (hfix' hτb)
    left
    rw [Prod.smul_mk, ← h3, ← h4]
    ext g
    have h5 : g • b = b → (g • k • a = k • a ↔ g • a = a) := fun hg => by
      have key : ∀ {u}, T.Adj b u → g • u = a ∨ g • u = k • a := fun h => hall _ <| by
        have := hT.smul_adj g h
        rwa [hg] at this
      exact ⟨fun h => (key hab.symm).resolve_right fun h' =>
          hka (smul_left_cancel g (h.trans h'.symm)),
        fun h => (key hc).resolve_left fun h' => hka (smul_left_cancel g (h'.trans h.symm))⟩
    rw [mem_stabilizer_iff, mem_stabilizer_iff, Prod.smul_mk, Prod.smul_mk, Prod.mk.injEq,
      Prod.mk.injEq]
    exact and_congr_left h5
  · obtain ⟨e, he, hde, hfe⟩ := hT.exists_adj h3
    have h4 : b = e := hcusp k hc.symm he hσ hσc hσb (hfe σ hσc (hfix' hτa))
    rw [← h4] at hde
    omega

end UniversalPairing
