/-
Counts of discs exist.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Kinds

/-!
# Counts of a kind of discs exist

When the rigid discs at each chord are finitely many up to the symmetries, one of each class can be
listed.

## Main results

* `KnotContact.DiscKind.nonempty_count`
-/

noncomputable section

namespace KnotContact.DiscKind

variable {X Y : Type} (𝒟 : DiscKind X Y)

/-- There is a count when the rigid discs at each chord are finitely many up to the symmetries and
each has a sign and classes. -/
theorem nonempty_count
    (hfin : ∀ a, ∃ s : Finset 𝒟.Disc, ∀ D, 𝒟.IsRigid D → 𝒟.top D = a → ∃ E ∈ s, 𝒟.IsSame E D)
    (hsign : ∀ D, 𝒟.IsRigid D → ∃ σ, 𝒟.HasSign D σ)
    (harcs : ∀ D, 𝒟.IsRigid D → ∃ β m, 𝒟.HasArcs D β m) : Nonempty 𝒟.Count := by
  classical
  have hs := HalfMap.isMoved_equivalence 𝒟.scalings
  -- the classes of rigid discs at a chord
  let R (a : X) : Setoid {D : 𝒟.Disc // 𝒟.IsRigid D ∧ 𝒟.top D = a} :=
    ⟨fun D E => 𝒟.IsSame D.1 E.1, fun _ => hs.refl _, hs.symm, hs.trans⟩
  have hR (a) : Finite (Quotient (R a)) := by
    obtain ⟨s, hs'⟩ := hfin a
    choose E hEs hE using fun q : Quotient (R a) => hs' q.out.1 q.out.2.1 q.out.2.2
    refine Finite.of_injective (fun q => (⟨E q, hEs q⟩ : s)) fun q q' h => ?_
    have h1 : E q = E q' := congrArg Subtype.val h
    exact Quotient.out_equiv_out.1 (hs.trans (hs.symm (h1 ▸ hE q)) (hE q'))
  choose σ hσ using hsign
  choose β m hm using harcs
  exact ⟨{
    index a := Quotient (R a)
    fintype _ := Fintype.ofFinite _
    disc q := q.out.1
    sign q := σ q.out.1 q.out.2.1
    arc q := β q.out.1 q.out.2.1
    fibre q := m q.out.1 q.out.2.1
    top_eq q := q.out.2.2
    isRigid q := q.out.2.1
    hasSign q := hσ _ _
    hasArcs q := hm _ _
    injective {a} q q' h := (Quotient.out_equiv_out (s := R a)).1 h
    exists_isSame D hD :=
      ⟨⟦⟨D, hD, rfl⟩⟧, Quotient.mk_out (s := R (𝒟.top D)) ⟨D, hD, rfl⟩⟩ }⟩

end KnotContact.DiscKind

end
