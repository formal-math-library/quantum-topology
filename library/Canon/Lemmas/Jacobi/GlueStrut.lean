import Canon.Jacobi.Glue
import Canon.Lemmas.Jacobi.GlueInto
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.TangleIso
import Mathlib.Data.Fin.Tuple.Embedding

/-!
# The strut glued into two struts

A diagram with one site, no trivalent vertex and two legs is the strut. A strut can be glued into
two struts in twelve ways; in eight of them its legs go to legs of different struts, and a single
strut results; in the other four a circle closes, and the gluing is not counted. So the sum of
all ways of gluing a strut into two struts is eight times the strut.
-/

/-- A sum over the injective maps from a set of two elements is a sum over the ordered pairs of
distinct elements. -/
theorem Fintype.sum_embedding_fin_two {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (F : (Fin 2 ↪ α) → M) :
    ∑ φ, F φ = ∑ a, ∑ b, if h : a ≠ b then F (Function.Embedding.embFinTwo h) else 0 := by
  rw [← Fintype.sum_prod_type'
    (f := fun a b => if h : a ≠ b then F (Function.Embedding.embFinTwo h) else 0)]
  refine Finset.sum_of_injOn (fun φ : Fin 2 ↪ α => (φ 0, φ 1)) ?_ (fun _ _ => Finset.mem_univ _)
    ?_ ?_
  · intro φ _ ψ _ h
    ext i
    fin_cases i
    exacts [congrArg Prod.fst h, congrArg Prod.snd h]
  · rintro ⟨a, b⟩ - hab
    by_cases h : a ≠ b
    · exact absurd ⟨Function.Embedding.embFinTwo h, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
        hab
    · exact dif_neg h
  · intro φ _
    rw [dif_pos (φ.injective.ne (by decide))]
    congr 1
    ext i
    fin_cases i <;> rfl

namespace Jacobi

namespace SmallDiagram

/-- A diagram with one site, no trivalent vertex and two legs is identified with the strut,
whatever the kind of the site. -/
theorem iso_strut_of_card (κ : Unit → SiteKind) (D : TangleDiagram Unit)
    (hV : Fintype.card D.V = 0) (hL : Fintype.card D.L = 2) : TangleDiagram.Iso κ strut D := by
  have : IsEmpty D.V := Fintype.card_eq_zero_iff.mp hV
  have hmem : ∀ l : D.L, l ∈ D.legs () := fun l => (D.legs_cover l).elim fun _ hl => hl
  have hlen : (D.legs ()).length = 2 := by
    rw [← List.toFinset_card_of_nodup (D.legs_nodup ()), ← hL, ← Finset.card_univ]
    exact congrArg Finset.card
      (Finset.eq_univ_iff_forall.mpr fun l => List.mem_toFinset.mpr (hmem l))
  obtain ⟨x, y, hxy⟩ := List.length_eq_two.mp hlen
  have hne : x ≠ y := by
    have := D.legs_nodup ()
    rw [hxy] at this
    simpa using this
  have hbij : Function.Bijective (![x, y] : Fin 2 → D.L) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [hL]⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  refine TangleDiagram.Iso.of_pair (Equiv.equivOfIsEmpty Empty D.V) (Equiv.ofBijective _ hbij)
    ?_ fun s => SiteKind.SameLegs.of_eq _ hxy
  rintro (⟨v, _⟩ | i)
  · exact v.elim
  · have hp := D.graph.pair_ne (Sum.inr (![x, y] i))
    rcases hq : D.graph.pair (Sum.inr (![x, y] i)) with ⟨v, _⟩ | l
    · exact (IsEmpty.false v).elim
    · obtain ⟨j, rfl⟩ := hbij.2 l
      rw [hq] at hp
      have hji : j ≠ i := fun h => hp (by rw [h])
      change D.graph.pair (Sum.inr (![x, y] i)) = Sum.inr (![x, y] (Equiv.swap 0 1 i))
      rw [hq]
      fin_cases i <;> fin_cases j <;> simp_all

/-- The way of gluing the two legs of the strut to two legs `a` and `b` of the two chords side
by side. -/
def strutInto (a b : Fin 4) (h : a ≠ b) : strut.L ↪ parallelChords.L :=
  Function.Embedding.embFinTwo h

/-- The strut can be glued to the legs `a` and `b` of two struts exactly when these are legs of
different struts: otherwise a circle closes. -/
theorem glueAdmissible_strutInto_iff : ∀ (a b : Fin 4) (h : a ≠ b),
    strut.GlueAdmissible parallelChords (strutInto a b h) ↔ (a : ℕ) / 2 ≠ (b : ℕ) / 2 := by
  decide

/-- The sum of all ways of gluing a strut into two struts is eight times the strut: eight of the
twelve ways give a diagram, each time a strut. -/
theorem diffOp_strut_parallelChords (k : Type*) [CommRing k] (κ : Unit → SiteKind) :
    strut.diffOp k κ () parallelChords = 8 • TangleSpace.of k κ strut := by
  unfold TangleDiagram.diffOp
  refine (Finset.sum_congr rfl fun φ _ =>
    (?_ : _ = if strut.GlueAdmissible parallelChords φ then TangleSpace.of k κ strut else 0)).trans
    ?_
  · by_cases h : strut.GlueAdmissible parallelChords φ
    · have hφ : ∀ l, φ l ∈ parallelChords.legs () := fun l =>
        (parallelChords.legs_cover (φ l)).elim fun _ hl => hl
      have hL := TangleDiagram.card_L_glueInto strut parallelChords φ h
      have h2 : Fintype.card strut.L = 2 := rfl
      have h4 : Fintype.card parallelChords.L = 4 := rfl
      rw [dif_pos ⟨hφ, h⟩, if_pos h]
      exact TangleSpace.of_iso (k := k) (iso_strut_of_card κ _
        ((TangleDiagram.card_V_glueInto strut parallelChords φ h).trans rfl) (by omega))
    · rw [dif_neg fun h' => h h'.2, if_neg h]
  · have hterm : ∀ a b : Fin 4,
        (if h : a ≠ b then
          (if strut.GlueAdmissible parallelChords (strutInto a b h) then TangleSpace.of k κ strut
            else 0) else 0)
          = (if (a : ℕ) / 2 ≠ (b : ℕ) / 2 then 1 else 0) • TangleSpace.of k κ strut := by
      intro a b
      by_cases h : a ≠ b
      · rw [dif_pos h, ite_smul, one_smul, zero_smul]
        exact if_congr (glueAdmissible_strutInto_iff a b h) rfl rfl
      · rw [dif_neg h, if_neg, zero_smul]
        exact fun h' => h fun hab => h' (by rw [hab])
    refine (Fintype.sum_embedding_fin_two (α := Fin 4) _).trans ?_
    refine (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm a b).trans ?_
    simp only [← Finset.sum_smul]
    exact congrArg (· • TangleSpace.of k κ strut)
      (by decide : (∑ a : Fin 4, ∑ b : Fin 4, if (a : ℕ) / 2 ≠ (b : ℕ) / 2 then 1 else 0) = 8)

end SmallDiagram

end Jacobi
