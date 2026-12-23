/-
The category of Kirby tangles and the Kirby tangles in the cube.
-/
import Canon.Lemmas.Kirby.DiskValue.ClassValue
import Canon.Lemmas.Kirby.DiskValue.Invariance
import Canon.Lemmas.Kirby.EmbeddedTangle.Deformation
import Canon.Lemmas.Kirby.EmbeddedTangle.Diagrams
import Canon.Lemmas.Kirby.EmbeddedTangle.DrawnClass
import Canon.Lemmas.Kirby.EmbeddedTangle.ShownDrawn

/-!
# The morphisms of the category of Kirby tangles

The morphisms of `KirbyTangleCat` are classes of diagrams.  Here they are compared with the Kirby
tangles in the cube, that is, with embedded framed curves and disks.

## Main results

* `Kirby.EmbeddedTangle.twoDeformation_iff_twoEquivalent`: diagrams are related by 2-deformations
  exactly when they draw 2-equivalent Kirby tangles.
* `Kirby.EmbeddedTangle.exists_hom_eq_iff_twoEquivalent`: the morphisms are the Kirby tangles in the
  cube up to 2-equivalence, and composition and tensor product are the two juxtapositions.
-/

open CategoryTheory MonoidalCategory StatementNotions

namespace Kirby

open KirbyTangleCat CubeTangle DiskValue FurtherNotions FurtherNotions.KirbyPlug

attribute [local instance] KirbyValue.rightRigidCategory

/-- Diagrams in the class of one Kirby tangle have the same morphism. -/
theorem CubeTangle.HasClass.homMk_eq {X Y : Finset ℝ} {K : CubeTangle X Y} {k l : ℕ}
    {D D' : KirbyDiagram k l} (h : HasClass D K) (h' : HasClass D' K) : homMk D = homMk D' := by
  have key {E : KirbyDiagram k l} (hE : HasClass E K) :
      HasVal (handles KirbyValue.isRibbon_twist kirbyRings 0) K.toKirbyTangle.toFramedTangleB
        K.disks (homMk E) := by
    obtain ⟨K₀, h₀, hv⟩ := exists_hasClass_hasVal (handles KirbyValue.isRibbon_twist kirbyRings 0) E
      h.card_eq.1 h.card_eq.2 K.bottom.mem_Ioo K.top.mem_Ioo
    exact (TwoEquivalent.hasVal_iff (h₀.twoEquivalent hE)).1 hv
  exact HasVal.unique (key h) (key h')

/-- **Two diagrams are related by 2-deformations exactly when the Kirby tangles that they draw are
2-equivalent.** -/
theorem EmbeddedTangle.twoDeformation_iff_twoEquivalent {k l : ℕ} {D D' : KirbyDiagram k l}
    {K K' : EmbeddedTangle k l} (h : Draws D K.toKirbyTangle) (h' : Draws D' K'.toKirbyTangle) :
    KirbyDiagram.TwoDeformation D D' ↔ K.TwoEquivalent K' :=
  ⟨fun t => ((related_of_twoDeformation t).hasClass_iff.1 (hasClass_of_draws h)).twoEquivalent
      (hasClass_of_draws h'),
    fun e => Quotient.exact ((hasClass_of_draws h).homMk_eq
      ((hasClass_of_draws h').of_twoEquivalent e.symm))⟩

/-- **The morphisms of the category of Kirby tangles are the Kirby tangles in the cube up to
2-equivalence.**  Every Kirby tangle from `E_k` to `E_l` has a morphism from `k` to `l`, and two of
them have the same one exactly when they are 2-equivalent.  Every diagram draws a Kirby tangle, and
its class is the morphism of each Kirby tangle that it draws.  Composition is vertical
juxtaposition, and the tensor product is horizontal juxtaposition. -/
theorem EmbeddedTangle.exists_hom_eq_iff_twoEquivalent :
    ∃ hom : ∀ {k l : ℕ}, EmbeddedTangle k l → (KirbyTangleCat.mk k ⟶ KirbyTangleCat.mk l),
      (∀ {k l : ℕ} (K K' : EmbeddedTangle k l), hom K = hom K' ↔ K.TwoEquivalent K') ∧
      (∀ {k l : ℕ} (D : KirbyDiagram k l),
        (∃ K : EmbeddedTangle k l, Draws D K.toKirbyTangle) ∧
          ∀ K : EmbeddedTangle k l, Draws D K.toKirbyTangle → hom K = homMk D) ∧
      (∀ {k l m : ℕ} (K : EmbeddedTangle k l) (K' : EmbeddedTangle l m),
        (∃ K'', K.IsStack K' K'') ∧ ∀ K'', K.IsStack K' K'' →
          hom K'' = KirbyTangleCat.category.comp (hom K) (hom K')) ∧
      ∀ {k l k' l' : ℕ} (K : EmbeddedTangle k l) (K' : EmbeddedTangle k' l'),
        (∃ K'' : EmbeddedTangle (k + k') (l + l'), K.IsBeside K' K'') ∧
          ∀ K'' : EmbeddedTangle (k + k') (l + l'), K.IsBeside K' K'' →
            hom K'' = KirbyTangleCat.monoidalCategory.tensorHom (hom K) (hom K') := by
  have card (k : ℕ) : (endPoints k).card = k := Ends.card_standard k
  have mem (k : ℕ) : ∀ x ∈ endPoints k, x ∈ Set.Ioo (0 : ℝ) 1 := (Ends.standard k).mem_Ioo
  have hD {k l : ℕ} (K : EmbeddedTangle k l) : ∃ D : KirbyDiagram k l, HasClass D K := by
    have h := exists_diagram K
    rwa [card, card] at h
  choose D hD using @hD
  have key {k l : ℕ} {E : KirbyDiagram k l} {K : EmbeddedTangle k l} (h : HasClass E K) :
      homMk (D K) = homMk E := (hD K).homMk_eq h
  refine ⟨fun K => homMk (D K), fun K K' => ⟨fun h =>
    ((related_of_twoDeformation (Quotient.exact h)).hasClass_iff.1 (hD K)).twoEquivalent (hD K'),
    fun h => key ((hD K').of_twoEquivalent h.symm)⟩,
    fun E => ⟨?_, fun K h => key (hasClass_of_draws h)⟩,
    fun K K' => ⟨exists_isStack K K', fun K'' h => key ((hD K).stack (hD K') h)⟩,
    fun K K' => ⟨exists_isBeside K K' (mem _) (mem _) (by simp only [card]) (by simp only [card]),
      fun K'' h => key ((hD K).beside (hD K') h (card _) (card _))⟩⟩
  obtain ⟨K, h, -⟩ := exists_draws_hasClass E (card _) (card _)
    fun x hx => (Finset.mem_union.1 hx).elim (mem _ x) (mem _ x)
  exact ⟨K, h⟩

end Kirby
