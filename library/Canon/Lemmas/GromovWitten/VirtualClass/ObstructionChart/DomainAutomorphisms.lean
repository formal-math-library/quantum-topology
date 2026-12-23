/-
The automorphisms of the stable maps in the invariant chart of a graph.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.Examples.GenericFibre
import Canon.Lemmas.GromovWitten.VirtualClass.GraphAutomorphismCount
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.GraphDomain
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.OrbitCount

/-!
# The automorphisms in the invariant chart of a graph

The automorphisms of the stable map of a zero of the residues are made of the symmetries of the
graph that fix it and of the automorphisms of the vectors at the vertices.

## Main results

* `GromovWitten.FixedMaps.cardAut_graphDomainMap`: the number of automorphisms.
* `GromovWitten.FixedMaps.finsum_cardAut_div`: how often the zeros cover the stable maps.
-/

open StableMappingClass.Moduli GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d a b e : ℕ} {Γ : FixedGraph g d 0 a b e} {hd : 0 < d}

/-- The automorphisms of a stable map, as permutations, are as many as those of its class. -/
theorem StableMap.cardAut_toModuli {n : ℕ} (f : StableMap g n d) :
    f.toModuli.cardAut = Nat.card f.automorphisms :=
  Nat.card_congr (Equiv.ofBijective (fun e => ⟨e.1.toEquiv, e.1, e.2, rfl⟩)
    ⟨fun _ _ h => Subtype.ext (biholomorph_toEquiv_injective (congrArg Subtype.val h)),
      fun ⟨_, e, he, h⟩ => ⟨⟨e, he⟩, Subtype.ext h⟩⟩)

/-- **The number of automorphisms** of the stable map of a zero of the residues: the number of the
symmetries of the graph that fix it, times the numbers of automorphisms of the vectors at the
vertices. -/
theorem cardAut_graphDomainMap (y : graphDomain Γ hd) :
    ((StableMap.toSmallModuli g 0 d).symm (graphDomainMap Γ hd y)).cardAut =
      Nat.card (MulAction.stabilizer (symmetryGroup Γ) y) * ∏ v, (y.1.1 v).stabilizerCard := by
  obtain ⟨t, ht⟩ := y.2
  obtain ⟨f, hf⟩ := exists_isChartMap (discPartHomeomorph Γ hd ⟨_, ht⟩)
  obtain ⟨x, hx⟩ := (StableMap.toSmallModuli g 0 d).surjective (graphDomainMap Γ hd y)
  have h1 := hf.graphDomainMap_eq.symm.trans (graphDomainMap_smul t y)
  rw [← hx, ← StableMap.toSmallModuli_smul, EmbeddingLike.apply_eq_iff_eq] at h1
  have h2 : f.toModuli.cardAut = x.cardAut := h1 ▸ StableMap.Moduli.cardAut_gl_smul _ x
  rw [← hx, Homeomorph.symm_apply_apply, ← h2, StableMap.cardAut_toModuli, hf.card_automorphisms]
  refine congrArg₂ _ (Nat.card_congr (Equiv.subtypeEquivRight fun s => ?_))
    (Finset.prod_congr rfl fun v _ => CurveBundle.Total.stabilizerCard_smul (Units.ne_zero _) _)
  have h3 : Function.Injective (toGraphDomain (Γ := Γ) (hd := hd)) := fun _ _ h =>
    Subtype.ext (congrArg (fun y : graphDomain Γ hd => y.1) h)
  refine (Homeomorph.symm_apply_eq _).symm.trans (h3.eq_iff.symm.trans ?_)
  rw [← smul_toGraphDomain]
  change s • t • y = t • y ↔ s • y = y
  rw [smul_comm, smul_left_cancel_iff]

instance : Finite (symmetryGroup Γ) := by
  refine Nat.finite_of_card_ne_zero ?_
  rw [card_symmetryGroup]
  have : Nonempty {ρ // IsRenumbering ρ Γ ![] Γ ![]} := ⟨⟨1, .one⟩⟩
  exact mul_ne_zero Nat.card_pos.ne' (Finset.prod_ne_zero_iff.2 fun k _ => (Γ.degree_pos k).ne')

/-- A vector has an automorphism, and only finitely many. -/
theorem _root_.GromovWitten.CurveBundle.Total.stabilizerCard_pos {g n : ℕ} {ι : Type} {w : ι → ℕ}
    {V : CurveBundle g n w} (hg : 2 < 2 * g + n) (x : V.Total) : 0 < x.stabilizerCard := by
  obtain ⟨C, v, rfl⟩ := x.exists_mk
  have := StableMappingClass.Recon.finite_automorphisms hg C
  have : Finite (V.stabilizer v) := Finite.of_injective (β := automorphisms C)
    (fun e => ⟨e.1.toEquiv, e.1, e.2.choose, rfl⟩)
    fun _ _ h => Subtype.ext (biholomorph_toEquiv_injective (congrArg Subtype.val h))
  have : Nonempty (V.stabilizer v) := ⟨⟨biholRefl C.carrier, isNodalIso_refl C, V.map_refl C v⟩⟩
  exact Nat.card_pos

/-- **The zeros of the residues cover the stable maps** as often as the graph has symmetries, when
zeros and maps are counted with one over the numbers of their automorphisms. -/
theorem finsum_cardAut_div (y : graphDomain Γ hd) :
    ∑ᶠ z ∈ graphDomainMap Γ hd ⁻¹' {graphDomainMap Γ hd y},
      (((StableMap.toSmallModuli g 0 d).symm (graphDomainMap Γ hd y)).cardAut : ℚ) /
        ((∏ v, (z.1.1 v).stabilizerCard : ℕ) : ℚ) = Nat.card (symmetryGroup Γ) := by
  refine (finsum_mem_congr (Set.ext fun z => eq_comm.trans graphDomainMap_eq_iff)
    fun z hz => ?_).trans (finsum_card_stabilizer y)
  rw [graphDomainMap_eq_iff.2 hz, cardAut_graphDomainMap, Nat.cast_mul, mul_div_cancel_right₀]
  exact Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun v _ =>
    (CurveBundle.Total.stabilizerCard_pos (two_lt_numPoints Γ ![] v) _).ne')

end GromovWitten.FixedMaps
