import Canon.Lemmas.Jacobi.Wheeling.ModulePlumbing
import Canon.Lemmas.Jacobi.Wheeling.SiteRestrict

/-!
# The module form of the Wheeling theorem on a strand, from an identity up to link relators

The product formula for `χ ∘ ∂_Ω` and the action of open diagrams, for the symmetrization of a
plain colour onto a strand in the presence of colours with link relations, follows from the same
formula for plain colours, read in a space of diagrams on a larger set of sites and up to the
link relators at a colour: the link relators come back to link relators on the original sites,
and these vanish once the link relations are imposed.

## Main statements

* `Jacobi.symmetrizationAt_wheelingMap_union_of_sub_mem_linkRelators`: the product formula on a
  strand with link relations at other colours, from the formula up to link relators.
-/

noncomputable section

namespace Jacobi

open TangleSpace

variable {k : Type*} [Field k] [CharZero k] {S T : Type} [DecidableEq S] [DecidableEq T]

/-- Let `a` be a plain colour of the sites `T` and `p` another colour, plain in the kinds `κ₀`
and with link relations in the kinds `κ₀'`, which otherwise differ from `κ₀` only in that some
plain colours carry link relations; let `κ₁` and `κ₁'` be these kinds with `a` made a strand.
Let the diagrams on `T` of kinds `κ₁` be read on a larger set of sites `S`. If, for every open
diagram `b` and every `w`, the difference of `χ (∂_Ω (b ⊔ w))` and the product of `χ (∂_Ω b)`,
placed on the strand, with `χ (∂_Ω w)` lies, on the sites `S`, in the span of the link relators
at the colour `p`, then for the kinds with link relations `χ ∘ ∂_Ω` at `a` carries the disjoint
union of `b` and `u` to the connected sum along the strand of the closure of `χ (∂_Ω b)` with
`χ (∂_Ω u)`. -/
theorem symmetrizationAt_wheelingMap_union_of_sub_mem_linkRelators
    {κ : S → SiteKind} [Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]
    {κ₀ κ₁ κ₀' κ₁' : T → SiteKind}
    [Fact (∀ t, κ₁ t = SiteKind.interval ∨ κ₁ t = SiteKind.asterisk)]
    {e : T → S} {r : S → Option T} (h : Function.IsPartialInv e r) (he : ∀ t, κ (e t) = κ₁ t)
    {a p : T} (ha : κ₀ a = SiteKind.asterisk) (ha₁ : κ₁ a = SiteKind.interval)
    (hκ₁ : ∀ t, t ≠ a → κ₁ t = κ₀ t)
    (ha' : κ₀' a = SiteKind.asterisk) (ha₁' : κ₁' a = SiteKind.interval)
    (hκ₁' : ∀ t, t ≠ a → κ₁' t = κ₀' t)
    (hlink₀ : ∀ t, κ₀' t = κ₀ t ∨
      (κ₀ t = SiteKind.asterisk ∧ κ₀' t = SiteKind.circledAsterisk))
    (hlink₁ : ∀ t, κ₁' t = κ₁ t ∨
      (κ₁ t = SiteKind.asterisk ∧ κ₁' t = SiteKind.circledAsterisk))
    (hp : κ₁ p = SiteKind.asterisk) (hp' : κ₁' p = SiteKind.circledAsterisk)
    (hz : κ (e a) = SiteKind.interval)
    (hgen : ∀ (b : OpenSpace k) (w : TangleSpace k κ₀),
      embedSites k κ₁ κ h he
            (symmetrizationAt k a κ₀ κ₁ (Or.inl ⟨ha, ha₁⟩) hκ₁
              (wheelingMap k a (Or.inl ha) (union k κ₀ a (Or.inl ha) b w)))
          - placeAt k κ (e a) hz
              (symmetrizationAt k () (fun _ : Unit => SiteKind.asterisk)
                (fun _ : Unit => SiteKind.interval) (Or.inl ⟨rfl, rfl⟩)
                (fun t ht => absurd (Subsingleton.elim t ()) ht)
                (wheelingMap k () (Or.inl rfl) b)) *
            embedSites k κ₁ κ h he
              (symmetrizationAt k a κ₀ κ₁ (Or.inl ⟨ha, ha₁⟩) hκ₁
                (wheelingMap k a (Or.inl ha) w))
        ∈ linkRelators κ (e p))
    (b : OpenSpace k) (u : TangleSpace k κ₀') :
    symmetrizationAt k a κ₀' κ₁' (Or.inl ⟨ha', ha₁'⟩) hκ₁'
        (wheelingMap k a (Or.inl ha') (union k κ₀' a (Or.inl ha') b u)) =
      connSum k κ₁' a (Or.inl ha₁')
        (symmetrizationAt k () (fun _ : Unit => SiteKind.asterisk)
          (fun _ : Unit => SiteKind.circle) (Or.inr ⟨Or.inl rfl, rfl⟩)
          (fun t ht => absurd (Subsingleton.elim t ()) ht) (wheelingMap k () (Or.inl rfl) b))
        (symmetrizationAt k a κ₀' κ₁' (Or.inl ⟨ha', ha₁'⟩) hκ₁'
          (wheelingMap k a (Or.inl ha') u)) := by
  obtain ⟨w, rfl⟩ := toLinked_surjective κ₀ κ₀' hlink₀ u
  -- the closure of `χ (∂_Ω b)` on a strand is `χ (∂_Ω b)` on the circle
  have hclose := closeIntervalAt_symmetrizationAt (k := k) (s := ())
    (κ := fun _ : Unit => SiteKind.asterisk) (κ₁ := fun _ : Unit => SiteKind.interval)
    (κ' := fun _ : Unit => SiteKind.circle) rfl rfl rfl
    (fun t ht => absurd (Subsingleton.elim t ()) ht)
    (fun t ht => absurd (Subsingleton.elim t ()) ht)
    (fun t ht => absurd (Subsingleton.elim t ()) ht) (wheelingMap k () (Or.inl rfl) b)
  -- the difference of the two sides, for plain colours, is a link relator at `p`
  have hmem : symmetrizationAt k a κ₀ κ₁ (Or.inl ⟨ha, ha₁⟩) hκ₁
        (wheelingMap k a (Or.inl ha) (union k κ₀ a (Or.inl ha) b w))
      - connSum k κ₁ a (Or.inl ha₁)
        (symmetrizationAt k () (fun _ : Unit => SiteKind.asterisk)
          (fun _ : Unit => SiteKind.circle) (Or.inr ⟨Or.inl rfl, rfl⟩)
          (fun t ht => absurd (Subsingleton.elim t ()) ht) (wheelingMap k () (Or.inl rfl) b))
        (symmetrizationAt k a κ₀ κ₁ (Or.inl ⟨ha, ha₁⟩) hκ₁ (wheelingMap k a (Or.inl ha) w))
      ∈ linkRelators κ₁ p := by
    have hres := restrictSites_mem_linkRelators h.injective he p (Or.inl hp) (hgen b w)
    rwa [← embedSites_placeAt k κ₁ κ h he a ha₁ hz, ← embedSites_mul, ← map_sub,
      restrictSites_embedSites, ← connSum_closeIntervalAt_eq_placeAt_mul, hclose] at hres
  have hzero := toLinked_eq_zero_of_mem_linkRelators κ₁ κ₁' hlink₁ p hp' hmem
  rw [map_sub, sub_eq_zero,
    toLinked_symmetrizationAt hlink₀ hlink₁ (Or.inl ⟨ha, ha₁⟩) hκ₁ (Or.inl ⟨ha', ha₁'⟩) hκ₁',
    toLinked_wheelingMap κ₀ κ₀' hlink₀ a (Or.inl ha) (Or.inl ha'),
    toLinked_union κ₀ κ₀' hlink₀ a (Or.inl ha) (Or.inl ha'),
    toLinked_connSum κ₁ κ₁' hlink₁ a (Or.inl ha₁) (Or.inl ha₁'),
    toLinked_symmetrizationAt hlink₀ hlink₁ (Or.inl ⟨ha, ha₁⟩) hκ₁ (Or.inl ⟨ha', ha₁'⟩) hκ₁',
    toLinked_wheelingMap κ₀ κ₀' hlink₀ a (Or.inl ha) (Or.inl ha')] at hzero
  exact hzero

end Jacobi

end
