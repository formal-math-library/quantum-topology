import Canon.Lemmas.KLR.StrandEmbedding

/-!
# Adding a black strand on the left of all strands

The map of Stendhal triples that puts a new black strand to the left of all red and black strands,
as a strand embedding. Unlike the strand added at the far right it sends every triple to a
violated one when there is a red strand.
-/

universe u

namespace KLR


open KLRAlgebra (Seq lo hi)

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

namespace StendhalTriple

/-- The triple `(ji, κ + 1)` obtained from `s = (i, κ)` when a black strand with label `j` is added
on the left of all strands: `j` is put at the start of the sequence of labels, and each red
strand has the new black strand and those it had before on its left. -/
def addLeft (j : I) (s : StendhalTriple lam ν) : StendhalTriple lam (ν + {j}) where
  seq := ⟨fun c => Fin.append (fun _ : Fin 1 => j) (fun b => s.seq b)
      (Fin.cast (by rw [Multiset.card_add, Multiset.card_singleton, add_comm]) c), by
    have hc : Multiset.card (ν + {j}) = 1 + Multiset.card ν := by
      rw [Multiset.card_add, Multiset.card_singleton, add_comm]
    have h : (fun c : Fin (Multiset.card (ν + {j})) =>
        Fin.append (fun _ : Fin 1 => j) (fun b => s.seq b) (Fin.cast hc c)) =
        Fin.append (fun _ : Fin 1 => j) (fun b => s.seq b) ∘ (finCongr hc) := rfl
    have h1 : (Finset.univ : Finset (Fin (Multiset.card ν))).val.map (fun b => s.seq b) = ν :=
      s.seq.2
    rw [h, ← Multiset.map_map, Multiset.map_univ_val_equiv, Fin.univ_val_map,
      List.ofFn_fin_append, ← Multiset.coe_add, ← Fin.univ_val_map (fun b => s.seq b), h1,
      add_comm]
    rfl⟩
  kappa := ⟨fun m => ⟨s.kappa m + 1, by
    have h := (s.kappa m).isLt
    rw [Multiset.card_add, Multiset.card_singleton]
    omega⟩, fun _ _ h => Nat.succ_le_succ (s.kappa.monotone h)⟩

/-- The old strands keep their labels. -/
theorem addLeft_seq (j : I) (s : StendhalTriple lam ν) (a : Fin (Multiset.card ν)) :
    (s.addLeft j).seq ⟨a + 1, by rw [Multiset.card_add, Multiset.card_singleton]; omega⟩ =
      s.seq a := by
  have hc : Multiset.card (ν + {j}) = 1 + Multiset.card ν := by
    rw [Multiset.card_add, Multiset.card_singleton, add_comm]
  have h : Fin.cast hc ⟨a + 1, by rw [Multiset.card_add, Multiset.card_singleton]; omega⟩ =
      Fin.natAdd 1 a := Fin.ext (Nat.add_comm _ _)
  exact (congrArg (Fin.append (fun _ : Fin 1 => j) (fun b => s.seq b)) h).trans
    (Fin.append_right _ _ a)

/-- Different triples stay different when a strand is added. -/
theorem addLeft_injective (j : I) :
    Function.Injective (addLeft j : StendhalTriple lam ν → StendhalTriple lam (ν + {j})) := by
  intro s t h
  refine StendhalTriple.ext (Seq.ext fun a => ?_)
    (OrderHom.ext _ _ (funext fun m => Fin.ext ?_))
  · rw [← addLeft_seq j s a, ← addLeft_seq j t a, h]
  · exact Nat.succ_injective (congrArg (fun u : StendhalTriple lam (ν + {j}) => (u.kappa m : ℕ)) h)

/-- Adding a strand commutes with the exchange of two neighbouring old strands. -/
theorem addLeft_seq_swap (j : I) (s : StendhalTriple lam ν) (a : Fin (Multiset.card ν - 1)) :
    ((s.swap a).addLeft j).seq = (s.addLeft j).seq.swap
      ⟨a + 1, by have := a.isLt; rw [Multiset.card_add, Multiset.card_singleton]; omega⟩ := by
  have hc : Multiset.card (ν + {j}) = 1 + Multiset.card ν := by
    rw [Multiset.card_add, Multiset.card_singleton, add_comm]
  have hπ : Function.Injective (fun b : Fin (Multiset.card ν) =>
      (⟨b + 1, by rw [Multiset.card_add, Multiset.card_singleton]; omega⟩ :
        Fin (Multiset.card (ν + {j})))) := fun b b' h =>
    Fin.ext (Nat.succ_injective (congrArg Fin.val h))
  refine Seq.ext fun c => ?_
  rw [KLRAlgebra.Seq.swap_apply]
  by_cases h0 : (c : ℕ) = 0
  · have h1 : ∀ u : StendhalTriple lam ν, (u.addLeft j).seq c = j := fun u =>
      (congrArg (Fin.append (fun _ : Fin 1 => j) (fun b => u.seq b))
        (show Fin.cast hc c = Fin.castAdd (Multiset.card ν) 0 from Fin.ext h0)).trans
        (Fin.append_left _ _ 0)
    have h2 : Equiv.swap (lo (⟨a + 1, by
        have := a.isLt; rw [Multiset.card_add, Multiset.card_singleton]; omega⟩ :
          Fin (Multiset.card (ν + {j}) - 1)))
        (hi ⟨a + 1, by have := a.isLt; rw [Multiset.card_add, Multiset.card_singleton]; omega⟩)
        c = c :=
      Equiv.swap_apply_of_ne_of_ne
        (fun h => by have := congrArg Fin.val h; simp [lo] at this; omega)
        (fun h => by have := congrArg Fin.val h; simp [hi] at this; omega)
    rw [h2, h1, h1]
  · obtain ⟨b, rfl⟩ : ∃ b : Fin (Multiset.card ν), c =
        ⟨b + 1, by rw [Multiset.card_add, Multiset.card_singleton]; omega⟩ := by
      have h1 := c.isLt
      have h2 : Multiset.card (ν + {j}) = Multiset.card ν + 1 := by
        rw [Multiset.card_add, Multiset.card_singleton]
      exact ⟨⟨c - 1, by omega⟩, Fin.ext (by simp; omega)⟩
    have h3 := hπ.swap_apply (lo a) (hi a) b
    exact (addLeft_seq j (s.swap a) b).trans
      ((KLRAlgebra.Seq.swap_apply a s.seq b).trans
        ((addLeft_seq j s _).symm.trans (congrArg (s.addLeft j).seq h3.symm)))

/-- A step across a red strand stays a step across the same red strand. -/
theorem Step.addLeft {s t : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t) (j : I) :
    (s.addLeft j).Step m (t.addLeft j) := by
  refine ⟨?_, congrArg Nat.succ h.2.1, fun m' hm' => ?_⟩
  · have h1 : t = ⟨s.seq, t.kappa⟩ := StendhalTriple.ext h.1 rfl
    rw [h1]
    rfl
  · exact Fin.ext (congrArg Nat.succ (congrArg Fin.val (h.2.2 m' hm')))

end StendhalTriple

/-- The triples and the black strands of `ν` among those of `ν + {j}`, when a black strand with
label `j` is added on the left of all strands: a triple `s` goes to `s.addLeft j`, and the
black strands keep their positions, moved up by one. -/
def StrandEmbedding.addLeft (j : I) : StrandEmbedding lam ν (ν + {j}) :=
  Subtype.mk (StendhalTriple.addLeft j,
      fun a => ⟨a + 1, by rw [Multiset.card_add, Multiset.card_singleton]; omega⟩)
    ⟨StendhalTriple.addLeft_injective j,
      fun _ _ h => Fin.ext (Nat.succ_injective (congrArg Fin.val h)), fun _ => rfl,
      StendhalTriple.addLeft_seq j,
      fun _ _ h m => fun h' => h m (Nat.succ_injective h'),
      fun s a b hb => by
        rw [show b = ⟨a + 1, by
          have := a.isLt; rw [Multiset.card_add, Multiset.card_singleton]; omega⟩ from Fin.ext hb]
        exact StendhalTriple.addLeft_seq_swap j s a,
      fun _ _ => rfl, fun _ _ _ h => h.addLeft j, fun _ _ _ _ => rfl,
      fun _ _ => ⟨⟨0, by rw [Multiset.card_add, Multiset.card_singleton]; omega⟩,
        fun _ => Nat.succ_pos _⟩⟩


end KLR
