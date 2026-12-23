/-
Classes of marks along arcs that fall.
-/
import Canon.Lemmas.FoamCategories.Comparison.ContractMarks
import Canon.Lemmas.FoamCategories.Comparison.FactorMorphic
import Mathlib.Data.List.Sort

/-!
# Classes of marks along arcs that fall

Arcs that each lead from a higher mark to a lower one, no mark at the top of two or at the bottom
of two, cut the marks into chains.  Each chain has one lowest and one highest mark, and the arcs
can be left out, each chain becoming one mark.

* `FoamCat.ColouredKR.exists_arcClasses`: **the lowest marks of the chains**.
* `FoamCat.ColouredKR.sameTotal_contract_of_height`: **the exclusion along the chains**.
-/

namespace FoamCat.ColouredKR

open MvPolynomial

/-- **The classes along falling pairs**: each mark goes to the lowest of its chain, constantly on
pairs, and the highest marks correspond to the lowest ones. -/
theorem exists_arcClasses {M : Type} [Fintype M] (A : List (M × M)) (ht : M → ℕ)
    (hht : ∀ p ∈ A, ht p.2 < ht p.1) (hhi : (A.map Prod.fst).Nodup)
    (hlo : (A.map Prod.snd).Nodup) :
    ∃ π : M → {x // x ∉ A.map Prod.fst}, (∀ y, π y.1 = y) ∧ (∀ p ∈ A, π p.1 = π p.2) ∧
      (∀ {T : Type} (f : M → T), (∀ p ∈ A, f p.1 = f p.2) → ∀ x, f (π x).1 = f x) ∧
      Function.Bijective fun t : {x // x ∉ A.map Prod.snd} => π t.1 := by
  classical
  let step : M → M := fun x => if h : ∃ y, (x, y) ∈ A then h.choose else x
  have hstep : ∀ p ∈ A, step p.1 = p.2 := fun p hp => by
    have h : ∃ y, (p.1, y) ∈ A := ⟨p.2, hp⟩
    simp only [step, dif_pos h]
    exact congrArg Prod.snd (List.inj_on_of_nodup_map hhi h.choose_spec hp rfl :)
  have hfix : ∀ x, x ∉ A.map Prod.fst → step x = x := fun x hx =>
    dif_neg fun ⟨y, hy⟩ => hx (List.mem_map.2 ⟨_, hy, rfl⟩)
  have hfall : ∀ j x, ht x ≤ j → step^[j] x ∉ A.map Prod.fst := by
    intro j
    induction j with
    | zero =>
      rintro x hx hmem
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hmem
      have := hht p hp
      omega
    | succ j ih =>
      intro x hx
      rw [Function.iterate_succ_apply]
      by_cases hmem : x ∈ A.map Prod.fst
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hmem
        rw [hstep p hp]
        exact ih _ (by have := hht p hp; omega)
      · rw [hfix x hmem, Function.iterate_fixed (hfix x hmem)]
        exact hmem
  let H := Finset.univ.sup ht
  have hH : ∀ x, ht x ≤ H := fun x => Finset.le_sup (Finset.mem_univ x)
  let π : M → {x // x ∉ A.map Prod.fst} := fun x => ⟨step^[H] x, hfall H x (hH x)⟩
  have hsec : ∀ y, π y.1 = y := fun y =>
    Subtype.ext (Function.iterate_fixed (hfix _ y.2) H)
  have hmerge : ∀ p ∈ A, π p.1 = π p.2 := fun p hp => Subtype.ext <| by
    change step^[H] p.1 = step^[H] p.2
    rw [← hstep p hp, ← Function.iterate_succ_apply, Function.iterate_succ_apply']
    exact (hfix _ (hfall H p.1 (hH _))).symm
  have hinv : ∀ {T : Type} (f : M → T), (∀ p ∈ A, f p.1 = f p.2) → ∀ x, f (π x).1 = f x := by
    intro T f hf x
    have h1 : ∀ x, f (step x) = f x := fun x => by
      by_cases hmem : x ∈ A.map Prod.fst
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hmem
        rw [hstep p hp, hf p hp]
      · rw [hfix x hmem]
    change f (step^[H] x) = f x
    induction H with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', h1, ih]
  refine ⟨π, hsec, hmerge, hinv, (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun y => ?_, ?_⟩⟩
  · obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun x => π x = y) ht
      ⟨y.1, by simp [hsec]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hmax
    refine ⟨⟨x, fun hmem => ?_⟩, hx⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hmem
    have := hmax p.1 ((hmerge p hp).trans hx)
    have := hht p hp
    omega
  · have card : ∀ l : List M, l.Nodup → Fintype.card {x // x ∉ l} = Fintype.card M - l.length :=
      fun l hl => by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype,
        show (Finset.univ.filter fun x => x ∈ l) = l.toFinset by ext; simp,
        List.toFinset_card_of_nodup hl]
    rw [card _ hlo, card _ hhi, List.length_map, List.length_map]

variable {K : Type} [Field K] [CharZero K] {P Q : Type} {colP : P → ℕ} {colQ : Q → ℕ}

/-- **Arcs along which a height falls can be left out**, each class becoming one mark. -/
theorem sameTotal_contract_of_height {N : ℕ} (L : List (Bool × Arc colP)) (π : P → Q) (s : Q → P)
    (ht : P → ℕ) (hsec : ∀ y, π (s y) = y) (hmerge : ∀ A ∈ L, π A.2.1.1 = π A.2.1.2)
    (hht : ∀ A ∈ L, ht (keptMark A) < ht (goneMark A)) (hnd : (L.map goneMark).Nodup)
    (hcomplete : ∀ x, x ∈ L.map goneMark ∨ s (π x) = x) (hdisj : ∀ y, s y ∉ L.map goneMark)
    (hπ : ∀ p, colQ (π p) = colP p) (F : List (Factor K (Σ p, Fin (colP p))))
    (hF : ∀ G ∈ F, ∃ w, G.IsMorphic MarkedWeb.varDegree ((N : ℤ) + 1) w) :
    SameTotal MarkedWeb.varDegree MarkedWeb.varDegree ((N : ℤ) + 1)
      (listFamily (L.map (fun A => A.2.factor K N) ++ F))
      (listFamily (F.map (Factor.map · (pushHom K π hπ).toRingHom))) := by
  classical
  let r : Bool × Arc colP → Bool × Arc colP → Prop := fun A B => ht (goneMark B) ≤ ht (goneMark A)
  have : Std.Total r := ⟨fun A B => le_total _ _⟩
  have : IsTrans _ r := ⟨fun A B C h₁ h₂ => le_trans h₂ h₁⟩
  have hperm : (L.insertionSort r).Perm L := List.perm_insertionSort r L
  have hnd' := (hperm.map goneMark).nodup_iff.2 hnd
  have hC : Contracts (L.insertionSort r) π s := by
    refine ⟨hsec, fun A hA => hmerge A (hperm.mem_iff.1 hA),
      fun A hA e => (hht A (hperm.mem_iff.1 hA)).ne (congrArg ht e).symm, ?_, fun x => ?_,
      fun y => ?_⟩
    · refine ((List.pairwise_insertionSort r L).and (List.pairwise_map.1 hnd')).imp_of_mem ?_
      intro A B _ hB h
      refine ⟨fun e => h.2 e.symm, fun e => ?_⟩
      have h₁ := hht B (hperm.mem_iff.1 hB)
      rw [e] at h₁
      exact absurd h₁ (not_lt.2 h.1)
    · rw [(hperm.map goneMark).mem_iff]
      exact hcomplete x
    · rw [(hperm.map goneMark).mem_iff]
      exact hdisj y
  refine SameTotal.trans (sameTotal_perm ((hperm.symm.map _).append_right F) fun G hG => ?_)
    (sameTotal_contract _ π s hC hπ F)
  rcases List.mem_append.1 hG with hG | hG
  · obtain ⟨A, -, rfl⟩ := List.mem_map.1 hG
    exact ⟨_, Arc.isMorphic_factor N A.2⟩
  · exact hF G hG

end FoamCat.ColouredKR
