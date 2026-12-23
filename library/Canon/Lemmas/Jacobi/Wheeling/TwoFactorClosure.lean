import Canon.Jacobi.StrandAlgebra
import Canon.Lemmas.Jacobi.Wheeling.AllColours
import Canon.Lemmas.Jacobi.Wheeling.SymmetrizationProduct
import Canon.Lemmas.Jacobi.Wheeling.TwoFactorSites
import Canon.Lemmas.Jacobi.Wheeling.WheelingProduct

/-!
# The wheeled symmetrization of two factors that share a colour

Let two open diagrams with `m` colours share one colour `c` only. Once the strands are closed to
circles, the wheeled symmetrization carries their product to the product of their images: at `c`
the two sides differ by link relators at the other colours, which die on circles, and at the
other colours one of the factors has no legs.

## Main statements

* `Jacobi.closeStrands_wheeledSymmetrization_mul`.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram

/-- **The wheeled symmetrization of two factors that share a colour.** Let the legs of `A` have
colours in `insert c P` and those of `B` in `insert c Q`, with `P` and `Q` disjoint and without
`c`. Then, on circles, the wheeled symmetrization of `A * B` is the product of the wheeled
symmetrizations. -/
theorem closeStrands_wheeledSymmetrization_mul (k : Type*) [Field k] [CharZero k] {m : ℕ}
    (c : Fin m) {P Q : Finset (Fin m)} (hcP : c ∉ P) (hcQ : c ∉ Q) (hPQ : Disjoint P Q)
    {A B : TangleSpace k (colourKinds m)}
    (hA : A ∈ legsOnly k (colourKinds m) ↑(insert c P))
    (hB : B ∈ legsOnly k (colourKinds m) ↑(insert c Q)) :
    closeStrands k (fun _ : Fin m => SiteKind.interval) (fun _ => SiteKind.circle)
        (fun _ => Or.inr ⟨rfl, rfl⟩) (wheeledSymmetrization k m (A * B)) =
      closeStrands k (fun _ : Fin m => SiteKind.interval) (fun _ => SiteKind.circle)
        (fun _ => Or.inr ⟨rfl, rfl⟩)
        (wheeledSymmetrization k m A * wheeledSymmetrization k m B) := by
  classical
  have hκ₀ : Fact (∀ s, colourKinds m s = SiteKind.interval ∨
      colourKinds m s = SiteKind.asterisk) := ⟨colourKinds_free m⟩
  have hκ₁ : Fact (∀ s, (fun _ : Fin m => SiteKind.interval) s = SiteKind.interval ∨
      (fun _ : Fin m => SiteKind.interval) s = SiteKind.asterisk) := ⟨fun _ => Or.inl rfl⟩
  set κc := Function.update (colourKinds m) c SiteKind.interval
  have hc : κc c = SiteKind.interval := Function.update_self _ _ _
  have hκc : ∀ s, s ≠ c → κc s = colourKinds m s := fun s hs => Function.update_of_ne hs _ _
  have hκcf : Fact (∀ s, κc s = SiteKind.interval ∨ κc s = SiteKind.asterisk) := ⟨fun s => by
    by_cases hs : s = c
    · exact Or.inl (hs ▸ hc)
    · exact Or.inr (hκc s hs)⟩
  set others := (List.finRange m).erase c
  have hnd : others.Nodup := (List.nodup_finRange m).erase c
  have hmem : ∀ {s}, s ∈ others ↔ s ≠ c := fun {s} =>
    (List.nodup_finRange m).mem_erase_iff.trans ⟨fun h => h.1, fun h => ⟨h, List.mem_finRange s⟩⟩
  have hperm : (List.finRange m).Perm (others ++ [c]) :=
    (List.perm_cons_erase (List.mem_finRange c)).trans (List.perm_append_singleton c others).symm
  have hperm' : (List.finRange m).Perm (c :: others) :=
    List.perm_cons_erase (List.mem_finRange c)
  have h' : ∀ s ∈ others, κc s = SiteKind.asterisk ∧ SiteKind.interval = SiteKind.interval :=
    fun s hs => ⟨hκc s (hmem.mp hs), rfl⟩
  have hκ' : ∀ t, t ∉ others → SiteKind.interval = κc t := fun t ht => by
    have htc : t = c := by
      by_contra h0
      exact ht (hmem.mpr h0)
    exact (htc ▸ hc).symm
  set W := wheelingOver k (colourKinds m) others fun _ _ => Or.inl rfl with hW
  set Φ := (symmetrizationAt k c (colourKinds m) κc (Or.inl ⟨rfl, hc⟩) hκc).comp
    (wheelingMap k c (κ := colourKinds m) (Or.inl rfl)) with hΦ
  set Sym := symmetrization k others κc (fun _ : Fin m => SiteKind.interval) hnd h' hκ' with hSym
  have hΨ : ∀ x, wheeledSymmetrization k m x = Sym (Φ (W x)) := fun x => by
    rw [wheeledSymmetrization, LinearMap.comp_apply,
      wheelingOver_perm (κ := colourKinds m) hperm' _ (fun _ _ => Or.inl rfl),
      symmetrization_eq_comp_symmetrizationAt hperm _ _ _ hnd rfl hc hκc h' hκ']
    rfl
  have hdis : ∀ s ∈ others, s ∉ (↑(insert c P) : Set (Fin m)) ∨
      s ∉ (↑(insert c Q) : Set (Fin m)) := by
    intro s hs
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, hmem.mp hs, false_or]
    by_cases hsP : s ∈ P
    · exact Or.inr (Finset.disjoint_left.mp hPQ hsP)
    · exact Or.inl hsP
  have hWA : W A ∈ legsOnly k (colourKinds m) ↑(insert c P) := wheelingOver_mem_legsOnly _ _ hA
  have hWB : W B ∈ legsOnly k (colourKinds m) ↑(insert c Q) := wheelingOver_mem_legsOnly _ _ hB
  have hWmul : W (A * B) = W A * W B := wheelingOver_mul others _ hdis hA hB
  have hΦA : Φ (W A) ∈ legsOnly k κc ↑(insert c P) :=
    symmetrizationAt_mem_legsOnly rfl hc hκc (wheelingMap_mem_legsOnly _ hWA)
  have hΦB : Φ (W B) ∈ legsOnly k κc ↑(insert c Q) :=
    symmetrizationAt_mem_legsOnly rfl hc hκc (wheelingMap_mem_legsOnly _ hWB)
  have hmul : Sym (Φ (W A) * Φ (W B)) = wheeledSymmetrization k m A * wheeledSymmetrization k m B :=
    (symmetrization_mul hnd h' hκ' hdis hΦA hΦB).trans
      (congrArg₂ (fun a b : TangleSpace k (fun _ : Fin m => SiteKind.interval) => a * b)
        (hΨ A).symm (hΨ B).symm)
  have hmem' : Φ (W A * W B) - Φ (W A) * Φ (W B)
      ∈ ⨆ p ∈ P ∪ Q, linkRelators (k := k) κc p :=
    symmetrizationAt_wheelingMap_mul_sub_mem (κT := colourKinds m) (fun _ => rfl) hc hκc hcP hcQ hPQ hWA hWB
  have hle : (⨆ p ∈ P ∪ Q, linkRelators (k := k) κc p) ≤ LinearMap.ker
      ((closeStrands k (fun _ : Fin m => SiteKind.interval) (fun _ => SiteKind.circle)
        fun _ => Or.inr ⟨rfl, rfl⟩).comp Sym) := by
    refine iSup₂_le fun p hp X hX => ?_
    have hpc : p ≠ c := fun h0 => (Finset.mem_union.mp (h0 ▸ hp)).elim hcP hcQ
    exact closeStrands_symmetrization_eq_zero_of_mem_linkRelators hnd h' hκ'
      (κ' := fun _ : Fin m => SiteKind.circle) (fun _ => Or.inr ⟨rfl, rfl⟩) (hmem.mpr hpc) rfl
      hX
  have hzero := LinearMap.mem_ker.mp (hle hmem')
  rw [LinearMap.comp_apply, map_sub, map_sub, sub_eq_zero, hmul] at hzero
  rw [hΨ (A * B), hWmul]
  exact hzero

end Jacobi

end
