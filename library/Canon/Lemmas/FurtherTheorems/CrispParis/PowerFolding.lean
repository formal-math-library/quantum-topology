import Canon.Lemmas.Checks.GraphGroup
import Canon.Lemmas.Coxeter.TitsConjecture.Faithfulness
import Canon.Lemmas.Coxeter.TitsConjecture.Folding
import Mathlib.SetTheory.Cardinal.Order

/-!
# Faithfulness for arbitrary powers of the Artin generators

The step of Crisp and Paris on squares works for every power of a twist whose exponent is at least
two in absolute value, so their argument bounds the relations between powers `σ_s ^ m_s` of the
Artin generators with exponents `m_s ≥ 2` that may depend on `s`. The Artin group of a finite
Coxeter matrix acts on a free group through a small type graph folded onto it, in which every vertex
gets a pendant neighbour; the loop there shows that a power of a generator acts nontrivially.

## Main results

* `FurtherTheorems.CrispParis.injective_of_folding_pow`: a homomorphism that sends generators to powers
  of products of twists is injective.
* `FurtherTheorems.CrispParis.injective_of_apply_eq_pow`: so is one from the right-angled Artin group
  of the commutation graph that sends generators to powers of the Artin generators.
-/

open CoxeterMatrix

namespace FurtherTheorems.CrispParis

section Folded

variable {S W H : Type*} [LinearOrder W] [Group H] (G : SimpleGraph W) [DecidableRel G.Adj]

/-- Let every index `s` of a Coxeter matrix stand for a list of pairwise non-adjacent vertices of
`G`. Suppose that different lists are disjoint, that every vertex of `s` has a neighbour among those
of `t` when the entry of `s, t` is not `2`, and that some vertex has exactly the first one of the
list of `s` as a neighbour in this list. Then a homomorphism from a group whose generators commute
at the entries `2` is injective if it sends the generator at `s` to a power, of exponent at least
`2`, of the product of the twists at the vertices of `s`. -/
theorem injective_of_folding_pow (M : CoxeterMatrix S) (m : S → ℕ) (hm : ∀ s, 2 ≤ m s)
    (L : S → List W) (g : S → H) (hgen : Subgroup.closure (Set.range g) = ⊤)
    (hcomm : ∀ s t, M s t = 2 → Commute (g s) (g t))
    (hnd : ∀ s, (L s).Nodup) (hpw : ∀ s, (L s).Pairwise fun u v => ¬G.Adj u v)
    (hdisj : ∀ s t v, v ∈ L s → v ∈ L t → s = t)
    (hnb : ∀ s t, s ≠ t → M s t ≠ 2 → ∀ v ∈ L s, ∃ u ∈ L t, G.Adj v u)
    (hbase : ∀ s, ∃ v rest ω, L s = v :: rest ∧ G.Adj ω v ∧ ∀ u ∈ rest, ¬G.Adj ω u)
    (φ : H →* MulAut (FreeGroup (W ⊕ W × W)))
    (hφ : ∀ s, φ (g s) = ((L s).map (Tits.twist G · 1)).prod ^ m s) :
    Function.Injective φ := by
  let toPerm : MulAut (FreeGroup (W ⊕ W × W)) →* Equiv.Perm (FreeGroup (W ⊕ W × W)) :=
    MulAut.toPerm _
  have hpow : ∀ t x, ∀ n : ℤ,
      toPerm.comp φ (g t ^ n) x = ((L t).map (Tits.twist G · (m t * n))).prod x := fun t x n => by
    rw [MonoidHom.comp_apply, map_zpow φ, hφ, ← zpow_natCast, ← zpow_mul,
      Tits.twistProd_zpow G _ _ (hpw t)]
    rfl
  have hmn : ∀ t, ∀ n : ℤ, n ≠ 0 → 2 ≤ (m t * n).natAbs := fun t n hn => by
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact (hm t).trans (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.2 hn))
  refine Function.Injective.of_comp (f := toPerm) ?_
  rw [← MonoidHom.coe_comp]
  refine TitsConjecture.injective_of_squares (C := fun s t => M s t = 2)
    (Sq := fun s x => ∃ v ∈ L s, CrispParis.HasSquare (Sum.inl v) x) hgen hcomm ?_ ?_
  · intro s t x n hn hx ⟨v, hv, hsq⟩
    rw [hpow] at hsq
    rcases Tits.twistProd_step G (hmn t n hn) (L t) (hnd t) (fun u hu h => hx ⟨u, hu, h⟩) v hsq
      with hvt | ⟨hadj, hsq'⟩
    · exact Or.inl (hdisj s t v hv hvt)
    · refine or_iff_not_imp_left.2 fun hst => ⟨by_contra fun h2 => ?_, v, hv, hsq'⟩
      obtain ⟨u, hu, hvu⟩ := hnb s t hst h2 v hv
      exact hadj u hu hvu
  · intro t
    obtain ⟨v, rest, ω, hL, hωv, hrest⟩ := hbase t
    refine ⟨Tits.α ω, fun s ⟨u, _, h⟩ => CrispParis.not_hasSquare_of _ _ h,
      fun n hn => ⟨v, ?_, ?_⟩⟩
    · rw [hL]
      exact List.mem_cons_self
    · rw [hpow, hL, List.map_cons, List.prod_cons, MulAut.mul_apply,
        Tits.twistProd_α_of_not_adj G _ rest hrest]
      exact Tits.hasSquare_twist_α G (hmn t n hn) hωv

end Folded

/-- A homomorphism from the right-angled Artin group of the commutation graph of a finite Coxeter
matrix to its Artin group is injective if it sends the generator at `s` to the power `m s` of the
Artin generator at `s`, for exponents `m s ≥ 2`. -/
theorem injective_of_apply_eq_pow {S : Type*} [Finite S] (M : CoxeterMatrix S) (m : S → ℕ)
    (hm : ∀ s, 2 ≤ m s) (f : M.commutationGraph.RightAngledArtinGroup →* M.BraidGroup)
    (hf : ∀ s, f (M.commutationGraph.artinGenerator s) = M.braidGenerator s ^ m s) :
    Function.Injective f := by
  classical
  obtain ⟨N, hN0, hN⟩ := M.exists_foldWidth_dvd
  -- the folded graph, with a pendant vertex `(v, true)` attached to every vertex `(v, false)`
  let W := (S × Fin N) × Bool
  let G : SimpleGraph W :=
    { Adj := fun p q => (p.2 = false ∧ q.2 = false ∧ (M.foldGraph N).Adj p.1 q.1) ∨
        (p.1 = q.1 ∧ p.2 ≠ q.2)
      symm := ⟨fun p q h => h.imp (fun h => ⟨h.2.1, h.1, h.2.2.symm⟩)
        fun h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun p h => h.elim (fun h => (M.foldGraph N).irrefl h.2.2) fun h => h.2 rfl⟩ }
  let : LinearOrder W := linearOrderOfSTO WellOrderingRel
  let σ : S × Fin N → MulAut (FreeGroup (W ⊕ W × W)) := fun v => Tits.twist G (v, false) 1
  have hrel : M.BraidRelationsHold fun s => (List.ofFn fun i => σ (s, i)).prod :=
    M.braidRelationsHold_foldProd σ hN
      (fun u v h => Tits.twist_commute G (by
        rintro (⟨-, -, h'⟩ | ⟨-, h'⟩)
        exacts [h h', h' rfl]))
      (fun u v h => Tits.twist_braid G (Or.inl ⟨rfl, rfl, h⟩))
  let L : S → List W := fun s => List.ofFn fun i : Fin N => ((s, i), false)
  have hL : ∀ s v, v ∈ L s → ∃ i, ((s, i), false) = v := fun s v h => List.mem_ofFn.1 h
  have hgen : Subgroup.closure (Set.range M.commutationGraph.artinGenerator) = ⊤ :=
    PresentedGroup.closure_range_of _
  refine Function.Injective.of_comp (f := BraidGroup.lift (M := M) _ hrel) ?_
  rw [← MonoidHom.coe_comp]
  refine injective_of_folding_pow G M m hm L M.commutationGraph.artinGenerator hgen
    (fun s t h => Checks.GraphGroup.commute_of_adj (G := M.commutationGraph) h)
    (fun s => List.nodup_ofFn.2 fun i j h => congrArg (fun p : W => p.1.2) h) (fun s => ?_)
    (fun s t v hs ht => ?_) (fun s t hst h2 v hv => ?_) (fun s => ?_) _ fun s => ?_
  · refine List.pairwise_of_forall_mem_list fun u hu v hv => ?_
    obtain ⟨i, rfl⟩ := hL s u hu
    obtain ⟨j, rfl⟩ := hL s v hv
    rintro (⟨-, -, h'⟩ | ⟨-, h'⟩)
    exacts [h'.1 rfl, h' rfl]
  · obtain ⟨i, rfl⟩ := hL s v hs
    obtain ⟨j, hj⟩ := hL t _ ht
    exact (congrArg (fun p : W => p.1.1) hj).symm
  · obtain ⟨i, rfl⟩ := hL s v hv
    obtain ⟨j, hj⟩ := M.foldGraph_exists_adj hst h2 (hN s t hst h2) i
    exact ⟨((t, j), false), List.mem_ofFn.2 ⟨j, rfl⟩, Or.inl ⟨rfl, rfl, hj⟩⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0.ne'
    refine ⟨((s, 0), false), List.ofFn fun i : Fin k => ((s, i.succ), false), ((s, 0), true),
      List.ofFn_succ .., Or.inr ⟨rfl, by simp⟩, fun u hu => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hu
    rintro (⟨h', -, -⟩ | ⟨h', -⟩)
    · exact Bool.false_ne_true h'.symm
    · exact Fin.succ_ne_zero i (congrArg Prod.snd h').symm
  · rw [MonoidHom.comp_apply, hf, map_pow, List.map_ofFn]
    exact congrArg (· ^ m s) (BraidGroup.lift_braidGenerator _ hrel s)

end FurtherTheorems.CrispParis
