import Canon.Lemmas.LanglandsTheory.Kashiwara.OfScheme
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.PulledSupport
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.LocusCrystals
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Devissage

/-!
# Maps of supported crystals over open parts

Let a crystal on a prestack in groupoids be supported in a cut-out locus which is covered by another
prestack.  Its maps over a part of the prestack are the maps of the pullbacks over the inverse image
of this part.

## Main results

* `SatakeTheory.CoversLocus.restrict`: covers of a locus over a part.
* `SatakeTheory.CoversLocus.bijective_restriction_iff`: restriction of maps to a part.
* `SatakeTheory.CoversLocus.isZero_restriction`: parts that do not meet the locus.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  LanglandsTheory LanglandsStatement
open LanglandsTheory.Kashiwara (CutOut zeroCrystals)

namespace SatakeTheory

/-- In a square of functors the maps between two objects are seen along one side as along the
opposite one, if the other two sides are bijective on maps. -/
theorem bijective_map_iff_of_comp_eq {A B C D : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] {F : A ⥤ B} {G : B ⥤ D} {F' : A ⥤ C} {G' : C ⥤ D} (h : F ⋙ G = F' ⋙ G') {M N : A}
    (hG : Function.Bijective (G.map : (F.obj M ⟶ F.obj N) → _))
    (hF' : Function.Bijective (F'.map : (M ⟶ N) → _)) :
    Function.Bijective (F.map : (M ⟶ N) → _) ↔
      Function.Bijective (G'.map : (F'.obj M ⟶ F'.obj N) → _) := by
  have h₁ : Function.Bijective ((F ⋙ G).map : (M ⟶ N) → _) ↔
      Function.Bijective (F.map : (M ⟶ N) → _) := hG.of_comp_iff' _
  have h₂ : Function.Bijective ((F' ⋙ G').map : (M ⟶ N) → _) ↔
      Function.Bijective (G'.map : (F'.obj M ⟶ F'.obj N) → _) :=
    Function.Bijective.of_comp_iff _ hF'
  rw [← h₁, h, h₂]

variable {k : Type u} [Field k] {E' E P : ClassicalPrestack k}
  {Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory} {Ψ : E'.toBasedCategory ⥤ᵇ E.toBasedCategory}
  {S O : Set P.obj} (hΦ : CoversLocus Φ S) {L : ObjectProperty P.obj}
  {hL : ∀ {a b : P.obj}, (a ⟶ b) → L a → L b} (hΨ : ∀ x, L (Φ.obj (Ψ.obj x)))
  (hex : ∀ b : E.obj, IsReduced (E.p.obj b) → L (Φ.obj b) → ∃ x, Ψ.obj x = b)

include hΦ hex in
/-- **Covers of a locus over a part** of a prestack. -/
theorem CoversLocus.restrict :
    CoversLocus (restrictPointsLift (hP := hL) (Ψ.comp Φ) hΨ)
      ((restrictPointsι P L hL).obj ⁻¹' S) where
  mem b hb := hΦ.mem (Ψ.obj b) ((Ψ.w_obj b).symm ▸ hb)
  exists_smooth a ha hred p := by
    obtain ⟨b, m, hm, hp⟩ := hΦ.exists_smooth a.obj ha hred p
    have : _root_.IsReduced (P.p.obj a.obj) := hred
    have : _root_.IsReduced (P.p.obj (Φ.obj b)) := by
      algebraize [(P.p.map m).hom.toRingHom]
      exact isReduced_of_smooth (P.p.obj a.obj) _
    obtain ⟨x, rfl⟩ := hex b (Φ.w_obj b ▸ this) (hL m a.property)
    exact ⟨x, ObjectProperty.homMk m, hm, hp⟩

variable [CharZero k]

/-- Pullbacks of crystals vanish where the crystals do. -/
theorem crystalPullback_mem_zeroCrystals {D : E.toBasedCategory ⥤ᵇ P.toBasedCategory}
    {N : HoCrystals P} (hN : N.as.as ∈ zeroCrystals P O) :
    ((hoPullback D).obj N).as.as ∈ zeroCrystals E (D.obj ⁻¹' O) :=
  Kashiwara.mem_zeroCrystals_of_forall_homologyVanishes _ fun y hy n =>
    (OneLabel.homologyVanishes_crystalPullback_iff D N y n).2
      (homologyVanishes_of_mem_zeroCrystals hN ((classicalPointAt_dgPointsMap D y).symm ▸ hy) n)

/-- Crystals are zero along a morphism to points where they vanish. -/
theorem isZero_hoPullback_of_forall_mem {D : E.toBasedCategory ⥤ᵇ P.toBasedCategory}
    {N : HoCrystals P} (hN : N.as.as ∈ zeroCrystals P O)
    (h : ∀ a, _root_.IsReduced (E.p.obj a) → D.obj a ∈ O) : IsZero ((hoPullback D).obj N) :=
  (Tori.isZero_iff_forall_homologyVanishes _).2 fun y n =>
    (OneLabel.homologyVanishes_crystalPullback_iff _ N y n).2
      (homologyVanishes_of_mem_zeroCrystals hN ((classicalPointAt_dgPointsMap _ y).symm ▸
        h _ (Kashiwara.isReduced_obj_classicalPointAt _)) n)

variable (hcut : CutOut P S O)

include hcut in
omit [CharZero k] in
/-- The points of a prestack that have no points of a cut-out locus under them lie in the
complementary locus. -/
theorem _root_.LanglandsTheory.Kashiwara.CutOut.mem_open {a : P.obj}
    (ha : _root_.IsReduced (P.p.obj a)) (h : ∀ b, (a ⟶ b) → _root_.IsReduced (P.p.obj b) →
      Nontrivial (P.p.obj b) → b ∉ S) : a ∈ O := by
  obtain ⟨t, ht⟩ := hcut a ha
  refine (ht a (𝟙 a) ha).2.2 (by_contra fun hne => ?_)
  rw [P.p.map_id] at hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨R, g, hR, hR', hg⟩ : ∃ (R : CommAlgCat k) (g : P.p.obj a ⟶ R), _root_.IsReduced R ∧
      Nontrivial R ∧ ∀ x ∈ t, g.hom x = 0 :=
    ⟨CommAlgCat.of k ((P.p.obj a : Type u) ⧸ m), CommAlgCat.ofHom (Ideal.Quotient.mkₐ k m),
      inferInstanceAs (_root_.IsReduced ((P.p.obj a : Type u) ⧸ m)),
      Ideal.Quotient.nontrivial_iff.2 hm.ne_top, fun x hx =>
        Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span ⟨x, hx, rfl⟩))⟩
  obtain ⟨b, φ, hφ⟩ := P.exists_lift a g
  obtain rfl := IsHomLift.codomain_eq P.p g φ
  have h' : P.p.map φ = g := by simpa using IsHomLift.fac' P.p g φ
  exact h b φ hR hR' ((ht b φ hR).1.2 (h' ▸ hg))

include hcut hΦ in
/-- Crystals supported in a locus are zero over a part that does not meet it. -/
theorem CoversLocus.isZero_restriction {N : HoCrystals P} (hN : N.as.as ∈ zeroCrystals P O)
    (h : ∀ b, L (Φ.obj b) → Subsingleton (E.p.obj b)) :
    IsZero ((hoPullback (restrictPointsι P L hL)).obj N) :=
  isZero_hoPullback_of_forall_mem hN fun a ha => hcut.mem_open ha fun b φ hb _ hbS => by
    obtain ⟨b', m, -, q, -⟩ := hΦ.exists_smooth b hbS hb (Classical.arbitrary _)
    have := h b' (hL m (hL φ a.property))
    rw [← Φ.w_obj] at this
    exact (PrimeSpectrum.isEmpty_iff_subsingleton.2 this).false q

variable
  (hff : ∀ a b : E.obj, IsReduced (E.p.obj b) → Function.Bijective (Φ.map : (a ⟶ b) → _))
  (hff' : ∀ a b : E'.obj, IsReduced (E'.p.obj b) → Function.Bijective (Ψ.map : (a ⟶ b) → _))
  {N : HoCrystals P} (hN : N.as.as ∈ zeroCrystals P O)

include hΦ hex hcut hff hff' hN

/-- **Maps of a supported crystal over a part** are the maps of its pullback over the inverse
image. -/
theorem CoversLocus.bijective_hoPullback_map_part
    (J : HoCrystals (restrictPoints P L hL)) :
    Function.Bijective ((hoPullback (restrictPointsLift (hP := hL) (Ψ.comp Φ) hΨ)).map :
      ((hoPullback (restrictPointsι P L hL)).obj N ⟶ J) → _) :=
  (hΦ.restrict hΨ hex).bijective_hoPullback_map
    (fun a b hb => bijective_map_restrictPointsLift (Φ := Ψ.comp Φ) (fun a b hb =>
      (hff _ _ ((Ψ.w_obj b).symm ▸ hb)).comp (hff' a b hb)) hΨ a b hb)
    (hcut.preimage (restrictPointsι P L hL)) (crystalPullback_mem_zeroCrystals hN)

omit hΦ hex hcut hff hff' hN in
/-- Restriction to a part and to the locus, in either order. -/
theorem hoPullback_restrictPointsι_comp :
    hoPullback (restrictPointsι P L hL) ⋙
        hoPullback (restrictPointsLift (hP := hL) (Ψ.comp Φ) hΨ) = hoPullback Φ ⋙ hoPullback Ψ :=
  (hoPullback_comp (restrictPointsLift (hP := hL) (Ψ.comp Φ) hΨ) (restrictPointsι P L hL)).trans
    (hoPullback_comp Ψ Φ).symm

include hΨ in
/-- **Restriction of maps of a supported crystal** to a part is bijective if it is so on the
locus. -/
theorem CoversLocus.bijective_restriction_iff (J : HoCrystals P) :
    Function.Bijective ((hoPullback (restrictPointsι P L hL)).map : (N ⟶ J) → _) ↔
      Function.Bijective ((hoPullback Ψ).map :
        ((hoPullback Φ).obj N ⟶ (hoPullback Φ).obj J) → _) :=
  bijective_map_iff_of_comp_eq (hoPullback_restrictPointsι_comp hΨ)
    (hΦ.bijective_hoPullback_map_part hΨ hex hcut hff hff' hN _)
    (hΦ.bijective_hoPullback_map hff hcut hN)

end SatakeTheory

end
