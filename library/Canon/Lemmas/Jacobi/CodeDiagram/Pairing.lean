import Canon.Lemmas.Jacobi.CodeDiagram.Basic
import Canon.Lemmas.Jacobi.Fuse
import Canon.Lemmas.Jacobi.TangleIso

/-!
# Diagrams of pairings on several sites and diagrams of Gauss codes

A fixed-point-free involution `τ` of a finite set of legs, listed in any order along the sites,
gives a diagram without trivalent vertices on the sites (`Jacobi.pairingFamily`). The diagram of a
Gauss code is the case of the places of the code (`Jacobi.codeTangle`), and every diagram of a
pairing is identified with the diagram of the code read along its legs, for any naming of the legs
by letters that gives the two ends of each edge the same letter
(`Jacobi.pairingFamily_iso_codeTangle`). Hence the class of the diagram of a Gauss code depends
only on the chord diagram of the code (`Jacobi.of_codeTangle_rotate_map`).
-/

noncomputable section

namespace Jacobi

open ChordDiagram TangleDiagram

section pairingFamily

variable {S L : Type} [Fintype L] [DecidableEq L]

/-- The diagram without trivalent vertices on the sites `S` with legs `L`, in which the leg `l` is
joined by an edge to the leg `τ l` and the legs of the site `s` are met in the order of the list
`ls s`. -/
def pairingFamily (τ : L → L) (hτ : Function.Involutive τ) (hτ' : ∀ x, τ x ≠ x)
    (ls : S → List L) (hnd : ∀ s, (ls s).Nodup)
    (hdj : ∀ s t, s ≠ t → (ls s).Disjoint (ls t)) (hcov : ∀ x, ∃ s, x ∈ ls s) :
    TangleDiagram S where
  V := Fin 0
  L := L
  graph :=
    { pair := (pairingFun_involutive hτ).toPerm
      pair_pair := pairingFun_involutive hτ
      pair_ne := by
        rintro (⟨v, _⟩ | i)
        · exact v.elim0
        · exact fun hx => hτ' i (Sum.inr_injective hx) }
  legs := ls
  legs_nodup := hnd
  legs_disjoint := hdj
  legs_cover := hcov
  linked_leg := fun v => v.elim0

theorem pairingFamily_congr {τ : L → L} (hτ : Function.Involutive τ) (hτ' : ∀ x, τ x ≠ x)
    {ls ls' : S → List L} (h : ls = ls') (hnd : ∀ s, (ls s).Nodup)
    (hdj : ∀ s t, s ≠ t → (ls s).Disjoint (ls t)) (hcov : ∀ x, ∃ s, x ∈ ls s)
    (hnd' : ∀ s, (ls' s).Nodup) (hdj' : ∀ s t, s ≠ t → (ls' s).Disjoint (ls' t))
    (hcov' : ∀ x, ∃ s, x ∈ ls' s) :
    pairingFamily τ hτ hτ' ls hnd hdj hcov = pairingFamily τ hτ hτ' ls' hnd' hdj' hcov' := by
  subst h
  rfl

end pairingFamily

variable {n : ℕ}

/-- The diagram of a Gauss code as a diagram on the sites `Fin n`: the diagram of the pairing of
the places of the code. -/
def codeTangle (w : Fin n → List ℕ) (hw : IsCode w) : TangleDiagram (Fin n) :=
  pairingFamily (codePartner w) (codePartner_involutive hw) (codePartner_ne hw) (codePlaces w)
    (codePlaces_nodup w) (codePlaces_disjoint w) (fun p => ⟨p.1, mem_codePlaces.mpr rfl⟩)

theorem toSupport_codeTangle (w : Fin n → List ℕ) (hw : IsCode w) :
    (codeTangle w hw).toSupport = ListedDiagram.ofCode w hw :=
  rfl

theorem codeTangle_congr {w w' : Fin n → List ℕ} (h : w = w') (hw : IsCode w) (hw' : IsCode w') :
    codeTangle w hw = codeTangle w' hw' := by
  subst h
  rfl

/-- A diagram of a pairing is the diagram of the Gauss code read along its legs, for every naming
of the legs by letters that gives the two ends of each edge the same letter. -/
theorem pairingFamily_iso_codeTangle {L : Type} [Fintype L] [DecidableEq L] {τ : L → L}
    (hτ : Function.Involutive τ) (hτ' : ∀ x, τ x ≠ x) (ls : Fin n → List L)
    (hnd : ∀ s, (ls s).Nodup) (hdj : ∀ s t, s ≠ t → (ls s).Disjoint (ls t))
    (hcov : ∀ x, ∃ s, x ∈ ls s) (c : L → ℕ) (hc : ∀ x, c (τ x) = c x)
    (hv : IsCode fun s => (ls s).map c) (κ : Fin n → SiteKind) :
    Iso κ (pairingFamily τ hτ hτ' ls hnd hdj hcov) (codeTangle (fun s => (ls s).map c) hv) := by
  -- the leg at a place of the code
  have hlen : ∀ s, ((ls s).map c).length = (ls s).length := fun s => List.length_map c
  let h : (Σ s : Fin n, Fin ((ls s).map c).length) → L := fun p =>
    (ls p.1)[(p.2 : ℕ)]'(lt_of_lt_of_eq p.2.2 (hlen p.1))
  have hinj : Function.Injective h := by
    rintro ⟨s, i⟩ ⟨t, j⟩ hij
    have hs : h ⟨s, i⟩ ∈ ls s := List.getElem_mem _
    have ht : h ⟨t, j⟩ ∈ ls t := List.getElem_mem _
    have hst : s = t := by
      by_contra hne
      exact hdj s t hne hs (hij ▸ ht)
    subst hst
    have : (i : ℕ) = j := (hnd s).getElem_inj_iff.mp hij
    rw [Fin.ext this]
  have hsurj : Function.Surjective h := by
    intro x
    obtain ⟨s, hs⟩ := hcov x
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    exact ⟨⟨s, ⟨i, lt_of_lt_of_eq hi (hlen s).symm⟩⟩, rfl⟩
  let g : L ≃ Σ s : Fin n, Fin ((ls s).map c).length := (Equiv.ofBijective h ⟨hinj, hsurj⟩).symm
  have hg : ∀ p, g (h p) = p := fun p => (Equiv.ofBijective h ⟨hinj, hsurj⟩).symm_apply_apply p
  have hg' : ∀ x, h (g x) = x := fun x => (Equiv.ofBijective h ⟨hinj, hsurj⟩).apply_symm_apply x
  have hletter : ∀ x, placeLetter (fun s => (ls s).map c) (g x) = c x := by
    intro x
    have h1 : placeLetter (fun s => (ls s).map c) (g x) = c (h (g x)) := by
      unfold placeLetter
      simp only [h, List.get_eq_getElem, List.getElem_map]
    rw [h1, hg']
  refine Iso.of_pair (D := pairingFamily τ hτ hτ' ls hnd hdj hcov)
    (E := codeTangle (fun s => (ls s).map c) hv) (Equiv.refl (Fin 0)) g ?_ ?_
  · rintro (⟨v, _⟩ | (x : L))
    · exact v.elim0
    · change Sum.inr (codePartner (fun s => (ls s).map c) (g x)) = Sum.inr (g (τ x))
      congr 1
      refine (codePartner_spec hv (g x) _).mpr ⟨fun e => hτ' x (g.injective e), ?_⟩
      rw [hletter, hletter, hc]
  · intro s
    refine SiteKind.SameLegs.of_eq _ ?_
    change codePlaces (fun s => (ls s).map c) s = (ls s).map g
    unfold codePlaces
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_map, List.getElem_finRange]
      have h3 : i < (ls s).length := by simpa using h2
      exact (hg ⟨s, ⟨i, lt_of_lt_of_eq h3 (hlen s).symm⟩⟩).symm

/-- The diagrams of two Gauss codes that differ by rotations of the words and a renaming of the
letters have the same class. -/
theorem of_codeTangle_rotate_map (k : Type*) [CommRing k] {w : Fin n → List ℕ} (hw : IsCode w)
    (r : Fin n → ℕ) (f : ℕ → ℕ) (hv : IsCode fun c => ((w c).rotate (r c)).map f) :
    TangleSpace.of k (fun _ : Fin n => SiteKind.circle)
        (codeTangle (fun c => ((w c).rotate (r c)).map f) hv)
      = TangleSpace.of k _ (codeTangle w hw) := by
  have hnd : ∀ s, ((codePlaces w s).rotate (r s)).Nodup := fun s =>
    List.nodup_rotate.mpr (codePlaces_nodup w s)
  have hdj : ∀ s t, s ≠ t → ((codePlaces w s).rotate (r s)).Disjoint
      ((codePlaces w t).rotate (r t)) := fun s t hst p hp hp' =>
    codePlaces_disjoint w s t hst (List.mem_rotate.mp hp) (List.mem_rotate.mp hp')
  have hcov : ∀ p : Σ c : Fin n, Fin (w c).length, ∃ s, p ∈ (codePlaces w s).rotate (r s) :=
    fun p => ⟨p.1, List.mem_rotate.mpr (mem_codePlaces.mpr rfl)⟩
  have hword : (fun s => ((codePlaces w s).rotate (r s)).map (f ∘ placeLetter w))
      = fun c => ((w c).rotate (r c)).map f := by
    funext s
    rw [← List.map_map, List.map_rotate, map_placeLetter_codePlaces]
  have hv' : IsCode fun s => ((codePlaces w s).rotate (r s)).map (f ∘ placeLetter w) := by
    rw [hword]
    exact hv
  have h2 : Iso (fun _ : Fin n => SiteKind.circle) (codeTangle w hw)
      (pairingFamily (codePartner w) (codePartner_involutive hw) (codePartner_ne hw)
        (fun s => (codePlaces w s).rotate (r s)) hnd hdj hcov) := by
    refine Iso.of_pair (D := codeTangle w hw) (Equiv.refl (Fin 0)) (Equiv.refl _) ?_ ?_
    · rintro (⟨v, _⟩ | i)
      · exact v.elim0
      · rfl
    · intro s
      change ((codePlaces w s).rotate (r s)) ~r (codePlaces w s).map (Equiv.refl _)
      rw [Equiv.coe_refl, List.map_id]
      exact List.IsRotated.symm ⟨r s, rfl⟩
  have h3 := pairingFamily_iso_codeTangle (codePartner_involutive hw) (codePartner_ne hw)
    (fun s => (codePlaces w s).rotate (r s)) hnd hdj hcov (f ∘ placeLetter w)
    (fun x => congrArg f ((codePartner_spec hw x _).mp rfl).2) hv'
    (fun _ : Fin n => SiteKind.circle)
  rw [codeTangle_congr hword.symm hv hv', TangleSpace.of_iso h3, TangleSpace.of_iso h2]

end Jacobi

end
