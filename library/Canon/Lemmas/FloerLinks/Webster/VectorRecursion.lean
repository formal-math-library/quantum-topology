import Canon.Lemmas.FloerLinks.Webster.CupCapRows

/-!
# The recursion of the vectors of Stendhal triples

Webster defines the vector of a Stendhal triple by induction on its strands from the left: a red
strand tensors the vector so far with a highest weight vector, a black strand applies an `F_i`.
`FoamCat.Webster.projectiveVector` is the one family of vectors with these two rules that begins
with `1`.

## Main results

* `KLR.StendhalTriple.exists_addStrand_eq`
* `FoamCat.Webster.eq_projectiveVector_iff`
-/

universe u

open CategoryTheory

open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace KLR.StendhalTriple

open FloerLinks.Webster

variable {I : Type u} {l : ℕ} {ls : Fin l → I → ℕ}

/-- A triple whose last strand is black comes from the triple of the other strands. -/
theorem exists_addStrand_eq {ν : Multiset I} (hν : ν ≠ 0) (t : StendhalTriple ls ν)
    (ht : ∀ m, (t.kappa m : ℕ) < Multiset.card ν) :
    ∃ (i : I) (ν₀ : Multiset I) (h : ν₀ + {i} = ν) (s : StendhalTriple ls ν₀),
      h ▸ s.addStrand i = t := by
  have h0 : 0 < Multiset.card ν := Multiset.card_pos.2 hν
  obtain ⟨i, hi⟩ : ∃ i, t.seq.1 ⟨Multiset.card ν - 1, by omega⟩ = i := ⟨_, rfl⟩
  obtain ⟨ν₀, rfl⟩ : ∃ ν₀, ν = ν₀ + {i} := by
    have hmem : i ∈ ν := by
      have h := Multiset.mem_map_of_mem t.seq.1
        (Finset.mem_univ_val (⟨Multiset.card ν - 1, by omega⟩ : Fin (Multiset.card ν)))
      rwa [t.seq.2, hi] at h
    obtain ⟨ν₀, h⟩ := Multiset.exists_cons_of_mem hmem
    exact ⟨ν₀, by rw [h, add_comm, Multiset.singleton_add]⟩
  have hcard : Multiset.card (ν₀ + {i}) = Multiset.card ν₀ + 1 := by
    rw [Multiset.card_add, Multiset.card_singleton]
  have hlist : List.ofFn t.seq.1 =
      (List.ofFn fun a : Fin (Multiset.card ν₀) => t.seq.1 (KLRAlgebra.posLeft ν₀ {i} a)) ++
        [i] := by
    refine List.ext_getElem (by simp) fun c h₁ h₂ => ?_
    rw [List.length_ofFn] at h₁
    rw [List.getElem_append]
    simp only [List.length_ofFn, List.getElem_ofFn]
    split_ifs with hc
    · rfl
    · rw [List.getElem_singleton]
      exact Eq.trans (congrArg t.seq.1 (Fin.ext (by
        change c = Multiset.card (ν₀ + {i}) - 1
        omega))) hi
  have hseq : (Finset.univ : Finset (Fin (Multiset.card ν₀))).val.map
      (fun a => t.seq.1 (KLRAlgebra.posLeft ν₀ {i} a)) = ν₀ := by
    have h := t.seq.2
    rw [Fin.univ_val_map, hlist, ← Multiset.coe_add, Multiset.coe_singleton] at h
    rw [Fin.univ_val_map]
    exact add_right_cancel h
  let s : StendhalTriple ls ν₀ := ⟨⟨_, hseq⟩, ⟨fun m => ⟨t.kappa m, (ht m).trans_eq hcard⟩,
    fun m m' h => t.kappa.monotone h⟩⟩
  exact ⟨i, ν₀, rfl, s, StendhalTriple.ext
    (Subtype.ext (List.ofFn_injective ((ofFn_addStrand_seq i s).trans hlist.symm)))
    (OrderHom.ext _ _ (funext fun m => rfl))⟩

end KLR.StendhalTriple

namespace FoamCat.Webster

open KLR QuantumGroup FloerLinks.Webster

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsFiniteType}
  {hN : C.IsNormalized} {w : List I} {q : ℤ[T;T⁻¹]ˣ} (col : Colouring C hC hN q w)

/-- **The vectors of the Stendhal triples are those of the source's induction.**  They are the one
family of vectors that begins with `1` where there are no strands, in which a red strand added on
the right tensors the vector with the highest weight vector of its end, and a black strand with
label `i` added on the right applies `F_i` to it. -/
theorem eq_projectiveVector_iff
    (p : ∀ (n : ℕ) (r : Fin n → (I → ℕ) × Bool) (ν : Multiset I),
      StendhalTriple (labels C w r) ν → (RibbonDiagramB.obj (rowObj col.obj r)).obj.V) :
    (∀ n r ν t, p n r ν t = projectiveVector col r t) ↔
      (∀ r t, p 0 r 0 t = (1 : ℤ[T;T⁻¹])) ∧
      (∀ n r ν t, p (n + 1) r ν (t.addRed (labels C w r)) =
        rowPush col r (col.signedVec (r (Fin.last n)) ⊗ₜ[ℤ[T;T⁻¹]] p n (Fin.init r) ν t)) ∧
      ∀ n r ν t i, p n r (ν + {i}) (t.addStrand i) =
        (RibbonDiagramB.obj (rowObj col.obj r)).obj.ρ (RestrictedUq.F
          (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] q i 1) (p n r ν t) := by
  have h1 : ∀ (r : Fin 0 → (I → ℕ) × Bool) (t : StendhalTriple (labels C w r) 0),
      projectiveVector col r t = (1 : ℤ[T;T⁻¹]) := fun r t => (if_pos rfl).trans rfl
  have h2 : ∀ n (r : Fin n → (I → ℕ) × Bool) ν (t : StendhalTriple (labels C w r) ν) i,
      projectiveVector col r (t.addStrand i) =
        (RibbonDiagramB.obj (rowObj col.obj r)).obj.ρ (RestrictedUq.F
          (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] q i 1)
          (projectiveVector col r t) := fun n r ν t i => by
    cases n with
    | zero =>
      refine (if_neg fun h => ?_).trans (show _ = RestrictedUq.trivialRep
        (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] q _ _ by
          rw [RestrictedUq.trivialRep_F, if_neg one_ne_zero]; rfl)
      rw [kappaOrCard_addStrand, if_neg (lt_irrefl 0)] at h
      omega
    | succ n => exact projectiveVector_addStrand col r i t
  refine ⟨fun h => ⟨fun r t => by rw [h, h1], fun n r ν t => ?_, fun n r ν t i => by
    rw [h, h, h2]⟩, fun ⟨h0, hred, hblack⟩ => ?_⟩
  · rw [h, h]
    exact projectiveVector_addRed col r t
  · have key : ∀ n (r : Fin n → (I → ℕ) × Bool),
        (∀ ν (t : StendhalTriple (labels C w r) ν), (∃ m, (t.kappa m : ℕ) = Multiset.card ν) →
          p n r ν t = projectiveVector col r t) →
        (∀ t : StendhalTriple (labels C w r) 0, p n r 0 t = projectiveVector col r t) →
        ∀ ν t, p n r ν t = projectiveVector col r t := fun n r hr hz ν => by
      induction ν using Multiset.strongInductionOn with
      | _ ν ih =>
        intro t
        by_cases hν : ν = 0
        · subst hν
          exact hz t
        by_cases hk : ∃ m, (t.kappa m : ℕ) = Multiset.card ν
        · exact hr ν t hk
        obtain ⟨i, ν₀, rfl, s, rfl⟩ := t.exists_addStrand_eq hν fun m =>
          (Nat.le_of_lt_succ (t.kappa m).isLt).lt_of_ne fun e => hk ⟨m, e⟩
        rw [hblack, h2, ih ν₀ (Multiset.lt_iff_cons_le.2 ⟨i, by
          rw [← Multiset.singleton_add, add_comm]⟩)]
    intro n
    induction n with
    | zero =>
      exact fun r => key 0 r (fun ν t ⟨m, _⟩ => m.elim0) fun t => (h0 r t).trans (h1 r t).symm
    | succ n ih =>
      intro r
      have hr : ∀ ν (t : StendhalTriple (labels C w r) ν),
          (∃ m, (t.kappa m : ℕ) = Multiset.card ν) →
            p (n + 1) r ν t = projectiveVector col r t := fun ν t ⟨m, hm⟩ => by
        obtain ⟨s, rfl⟩ := StendhalTriple.exists_addRed_eq (lam := labels C w r) (t := t) <|
          Fin.last_le_iff.1 <| (Fin.ext hm : t.kappa m = Fin.last _).ge.trans
            (t.kappa.monotone (Fin.le_last m))
        exact (hred n r ν s).trans ((congrArg (fun x => rowPush col r (_ ⊗ₜ[ℤ[T;T⁻¹]] x))
          (ih (Fin.init r) ν s)).trans (projectiveVector_addRed col r s).symm)
      exact key (n + 1) r hr fun t =>
        hr 0 t ⟨0, Nat.le_zero.1 (Nat.le_of_lt_succ (t.kappa 0).isLt)⟩

end FoamCat.Webster

end
