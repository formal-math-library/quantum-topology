/-
The Kauffman, Dubrovnik and HOMFLY-PT polynomials are constant along chains of Reidemeister
moves through planar codes.
-/
import Canon.LinkPoly.Kauffman
import Canon.LinkPoly.Homfly
import Canon.Lemmas.LinkPoly.HomflyMove
import Canon.Lemmas.Diagram.PlanarChain
import Canon.Lemmas.LinkPoly.KauffmanPlanarForm

/-!
# Link polynomials along chains of moves through planar codes

The Kauffman polynomial and its Dubrovnik form are defined on an oriented diagram `D` as
`a ^ (-w(D)) * Λ(D)`, where `w` is the writhe and `Λ` is an invariant of regular isotopy of
unoriented diagrams which a curl multiplies by `a` or by `a⁻¹`.  The power of `a` makes up for
the curls, so these functions take the same value on two oriented codes that are joined by a
chain of relabellings and oriented Reidemeister moves all of whose members are planar
(`Diagram.PD.PlanarChain`).

* `LinkPoly.eq_of_planarChain_of_regular`: the common argument, for any function `Λ` that is
  invariant under relabellings and under the second and third moves and is multiplied by
  `a` and `a⁻¹` by the curls.
* `LinkPoly.IsKauffmanF.eq_of_planarChain`, `LinkPoly.IsDubrovnikF.eq_of_planarChain`,
  `LinkPoly.IsHomflyPT.eq_of_planarChain`: the Kauffman polynomial, its Dubrovnik form and the
  HOMFLY-PT polynomial are constant along chains through planar codes.
-/

namespace LinkPoly

open Diagram

variable {R : Type*} [CommRing R] {a : Rˣ} {z : R}

/-- Let `Λ` be a function on unoriented codes that takes the same value on planar codes which
differ by a relabelling or by a second or third Reidemeister move, and that is multiplied by `a`
when a positive curl is added and by `a⁻¹` when a negative curl is added.  Then a function `F`
on oriented codes which is `a ^ (-w(D)) * Λ(D)` on every planar code `D` with writhe `w(D)`
takes the same value on both sides of a relabelling or of an oriented Reidemeister move between
planar codes. -/
theorem eq_of_isPlanarStep_of_regular {Λ : PD → R} {F : (Σ D : PD, D.Orientation) → R}
    (hinv : ∀ D D' : PD, D.IsPlanar → D'.IsPlanar →
      (D.Iso D' ∨ D.IsOmega2 D' ∨ D.IsOmega3 D') → Λ D = Λ D')
    (hpos : ∀ D D' : PD, D.IsPlanar → D'.IsPlanar → D.AddsCurl true D' → Λ D' = a * Λ D)
    (hneg : ∀ D D' : PD, D.IsPlanar → D'.IsPlanar → D.AddsCurl false D' →
      Λ D' = (a⁻¹ : Rˣ) * Λ D)
    (hF : ∀ (D : PD) (o : D.Orientation), D.IsPlanar →
      F ⟨D, o⟩ = (a ^ (-D.writhe o) : Rˣ) * Λ D)
    {X Y : Σ D : PD, D.Orientation} (hXY : PD.IsPlanarStep X Y) : F X = F Y := by
  have hmove : ∀ {τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool}
      {X Y : Σ D : PD, D.Orientation}, X.1.IsPlanar → Y.1.IsPlanar →
      PD.IsOrientedMove τ X Y → F X = F Y := by
    intro τ X Y hX hY h
    obtain ⟨D, o⟩ := X
    obtain ⟨D', o'⟩ := Y
    rw [hF D o hX, hF D' o' hY]
    rcases τ with ⟨ccw, firstOver⟩ | ⟨parallel, firstPositive⟩ | ⟨tm, tb, mb⟩
    · have hc := PD.IsOrientedMove.addsCurl h
      have hw := PD.IsOrientedMove.writhe_curl h
      dsimp only at hc hw
      rw [hw]
      cases hp : (ccw != firstOver)
      · rw [hp] at hc
        rw [hneg D D' hX hY hc, if_neg Bool.false_ne_true, ← mul_assoc, ← Units.val_mul,
          ← zpow_neg_one, ← zpow_add]
        congr 3
        ring
      · rw [hp] at hc
        rw [hpos D D' hX hY hc, if_pos rfl, ← mul_assoc, ← Units.val_mul]
        nth_rewrite 3 [← zpow_one a]
        rw [← zpow_add]
        congr 3
        ring
    · have hb := PD.IsOrientedMove.addsBigon h
      have hw := PD.IsOrientedMove.writhe_bigon h
      dsimp only at hb hw
      rw [hw, hinv D D' hX hY (Or.inr (Or.inl ⟨Or.inl hb, h.2⟩))]
    · have ht := PD.IsOrientedMove.flipsTriangle h
      have hw := PD.writhe_eq_of_isOrientedMove_triangle h
      dsimp only at ht hw
      rw [hw, hinv D D' hX hY (Or.inr (Or.inr (Or.inl ht)))]
  obtain ⟨hX, hY, hiso | ⟨τ, hm | hm⟩⟩ := hXY
  · obtain ⟨D, o⟩ := X
    obtain ⟨D', o'⟩ := Y
    rw [hF D o hX, hF D' o' hY, PD.IsoCarrying.writhe_eq hiso,
      hinv D D' hX hY (Or.inl hiso.iso)]
  · exact hmove hX hY hm
  · exact (hmove hY hX hm).symm

/-- A function on oriented codes of the form `a ^ (-w(D)) * Λ(D)`, for a function `Λ` as in
`LinkPoly.eq_of_isPlanarStep_of_regular`, takes the same value on two oriented codes that are
joined by a chain of relabellings and oriented Reidemeister moves through planar codes. -/
theorem eq_of_planarChain_of_regular {Λ : PD → R} {F : (Σ D : PD, D.Orientation) → R}
    (hinv : ∀ D D' : PD, D.IsPlanar → D'.IsPlanar →
      (D.Iso D' ∨ D.IsOmega2 D' ∨ D.IsOmega3 D') → Λ D = Λ D')
    (hpos : ∀ D D' : PD, D.IsPlanar → D'.IsPlanar → D.AddsCurl true D' → Λ D' = a * Λ D)
    (hneg : ∀ D D' : PD, D.IsPlanar → D'.IsPlanar → D.AddsCurl false D' →
      Λ D' = (a⁻¹ : Rˣ) * Λ D)
    (hF : ∀ (D : PD) (o : D.Orientation), D.IsPlanar →
      F ⟨D, o⟩ = (a ^ (-D.writhe o) : Rˣ) * Λ D)
    {X Y : Σ D : PD, D.Orientation} (hXY : PD.PlanarChain X Y) : F X = F Y :=
  PD.PlanarChain.rel (R := fun X Y => F X = F Y) (fun _ => rfl) (fun _ _ _ => Eq.trans)
    (fun _ _ => eq_of_isPlanarStep_of_regular hinv hpos hneg hF) hXY

/-- The Dubrovnik form of the Kauffman polynomial takes the same value on two oriented codes
that are joined by a chain of relabellings and oriented Reidemeister moves through planar
codes. -/
theorem IsDubrovnikF.eq_of_planarChain {F : (Σ D : PD, D.Orientation) → R}
    (h : IsDubrovnikF a z F) {X Y : Σ D : PD, D.Orientation} (hXY : PD.PlanarChain X Y) :
    F X = F Y := by
  obtain ⟨Λ, hΛ, hF⟩ := h.planarForm
  obtain ⟨hinv, -, -, hpos, hneg, -⟩ := hΛ.planarForm
  exact eq_of_planarChain_of_regular hinv hpos hneg hF hXY

/-- The Kauffman polynomial takes the same value on two oriented codes that are joined by a
chain of relabellings and oriented Reidemeister moves through planar codes. -/
theorem IsKauffmanF.eq_of_planarChain {F : (Σ D : PD, D.Orientation) → R}
    (h : IsKauffmanF a z F) {X Y : Σ D : PD, D.Orientation} (hXY : PD.PlanarChain X Y) :
    F X = F Y := by
  obtain ⟨Λ, hΛ, hF⟩ := h.planarForm
  obtain ⟨hinv, -, hpos, hneg, -⟩ := hΛ.planarForm
  exact eq_of_planarChain_of_regular hinv hpos hneg hF hXY

/-- The HOMFLY-PT polynomial takes the same value on two oriented codes that are joined by a
chain of relabellings and oriented Reidemeister moves through planar codes. -/
theorem IsHomflyPT.eq_of_planarChain {P : (Σ D : PD, D.Orientation) → R}
    (h : IsHomflyPT a z P) {X Y : Σ D : PD, D.Orientation} (hXY : PD.PlanarChain X Y) :
    P X = P Y := by
  refine PD.PlanarChain.rel (R := fun X Y => P X = P Y) (fun _ => rfl) (fun _ _ _ => Eq.trans)
    (fun X Y hs => ?_) hXY
  obtain ⟨-, -, hiso | ⟨τ, hm | hm⟩⟩ := hs
  · exact h.invariant X Y Fact.out Fact.out (Or.inl hiso)
  · exact h.eq_of_isOrientedMove hm
  · exact (h.eq_of_isOrientedMove hm).symm

end LinkPoly
