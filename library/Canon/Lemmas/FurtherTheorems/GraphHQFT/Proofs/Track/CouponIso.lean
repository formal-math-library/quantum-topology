/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Series
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Track.BordismRefl
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Track.CouponTracks

/-!
# Colourings with other tracks of the coupons are isomorphic

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.Colouring.couponTracksIso`: the isomorphism of a colouring with
  the same one for other tracks of the coupons.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT FieldTheoryResults.SurgeryHQFT
open FurtherTheory.GraphHQFT

universe w w' v' v u

noncomputable section

namespace TensorCat.GroupAction

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (T : GroupAction G C) {a b c d : G}

/-- The isomorphism of the unit, moved by a product. -/
theorem moveIso_isoId_heq (hb : b = 1) (h : c * d = a * b) (X : C) :
    (T.moveIso h ((T.isoId hb).app X).symm).hom ≍ (T.γ c d).inv.app X := by
  subst hb
  obtain rfl : c * d = a := by simpa using h
  have h₁ := T.compIso_moveIso h ((T.isoId rfl).app X).symm rfl h.symm
  rw [T.compIso_one] at h₁
  have h₂ : T.moveIso h ((T.isoId rfl).app X).symm = T.splitIso rfl X :=
    T.compIso_left_inj rfl (Iso.refl _) (by
      rw [h₁, T.compIso_splitIso]
      ext
      simp [isoId, congrIso])
  rw [h₂]
  simp [splitIso, mulIso, congrIso]

end TensorCat.GroupAction

namespace FurtherTheorems.GraphHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)

section Row

variable {ι : Type} (V : ι → C)

theorem cons_heq_rowMoveIso (g : G) {a : G × ι} {r : List (G × ι)} {A A' R R' : C}
    {θ : A' ≅ (S.action.F g).obj A} {Θ : R' ≅ (S.action.F g).obj R}
    (hA : A = (S.action.F a.1).obj (V a.2)) (hA' : A' = (S.action.F (g * a.1)).obj (V a.2))
    (hθ : θ.hom ≍ (S.action.γ g a.1).inv.app (V a.2)) (hR : R = rowObj S V r)
    (hR' : R' = rowObj S V (r.map (moveLabel g))) (hΘ : Θ.hom ≍ (rowMoveIso S V g r).hom) :
    A ⊗ R = rowObj S V (a :: r) ∧ A' ⊗ R' = rowObj S V ((a :: r).map (moveLabel g)) ∧
      ((θ ⊗ᵢ Θ) ≪≫ Functor.Monoidal.μIso (S.action.F g) A R).hom ≍
        (rowMoveIso S V g (a :: r)).hom := by
  subst hA hA' hR hR'
  obtain rfl : θ = ((S.action.γ g a.1).app (V a.2)).symm := Iso.ext (eq_of_heq hθ)
  obtain rfl : Θ = rowMoveIso S V g r := Iso.ext (eq_of_heq hΘ)
  exact ⟨rfl, rfl, .rfl⟩

/-- A row of moved strands as a tensor product of a family. -/
theorem tensorIso_heq_rowMoveIso (g : G) : ∀ {n : ℕ} {Y Y' : Fin n → C} {l : Fin n → G × ι}
    (θ : ∀ i, Y' i ≅ (S.action.F g).obj (Y i))
    (_ : ∀ i, Y i = (S.action.F (l i).1).obj (V (l i).2))
    (_ : ∀ i, Y' i = (S.action.F (g * (l i).1)).obj (V (l i).2))
    (_ : ∀ i, (θ i).hom ≍ (S.action.γ g (l i).1).inv.app (V (l i).2)),
    FurtherTheory.GraphHQFT.tensorObj Y = rowObj S V (List.ofFn l) ∧
      FurtherTheory.GraphHQFT.tensorObj Y' = rowObj S V ((List.ofFn l).map (moveLabel g)) ∧
        (FurtherTheory.GraphHQFT.tensorIso (S.action.F g) rfl θ).hom ≍
          (rowMoveIso S V g (List.ofFn l)).hom
  | 0, _, _, _, _, _, _, _ => ⟨rfl, rfl, .rfl⟩
  | n + 1, Y, Y', l, θ, hY, hY', hθ => by
    obtain ⟨h₁, h₂, h₃⟩ := tensorIso_heq_rowMoveIso g (l := fun i => l i.succ) (fun i => θ i.succ)
      (fun i => hY i.succ) (fun i => hY' i.succ) fun i => hθ i.succ
    rw [List.ofFn_succ]
    exact cons_heq_rowMoveIso S V g (hY 0) (hY' 0) (hθ 0) h₁ h₂ h₃

variable {S V} in
theorem comp_eq_of_movedHom_heq {g g' : G} (hg : g' = g) {r r' : List (G × ι)}
    {f : rowObj S V r ⟶ rowObj S V r'} {A A' B B' : C} {m : A ⟶ A'} {n : B ⟶ B'}
    {θ : A ≅ (S.action.F g').obj B} {θ' : A' ≅ (S.action.F g').obj B'}
    (h : B = rowObj S V r ∧ A = rowObj S V (r.map (moveLabel g')) ∧
      θ.hom ≍ (rowMoveIso S V g' r).hom)
    (h' : B' = rowObj S V r' ∧ A' = rowObj S V (r'.map (moveLabel g')) ∧
      θ'.hom ≍ (rowMoveIso S V g' r').hom) (hm : m ≍ movedHom S g f) (hn : n ≍ f) :
    m ≫ θ'.hom = θ.hom ≫ (S.action.F g').map n := by
  obtain ⟨rfl, rfl, h⟩ := h
  obtain ⟨rfl, rfl, h'⟩ := h'
  subst hg
  obtain rfl := eq_of_heq hm
  obtain rfl := eq_of_heq hn
  rw [eq_of_heq h, eq_of_heq h', movedHom]
  simp

end Row

variable {S} {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}
  {W : HQFT.Cobordism.{0} 2}

namespace CutGraph.Colouring

open UprightGraph.Refinement

variable {Γ : CutGraph W} {g : C(↥Γ.supportᶜ, X)} (u : Γ.Colouring S φ g)
  (T : ∀ c, Path x (g (Γ.couponBase c)))

theorem withCouponTracks_hom_heq (c : Fin Γ.coupons) :
    (u.withCouponTracks T).toUpright.hom c ≍ movedHom S (u.couponElem T c) (u.hom c) :=
  (toUpright_hom_heq _ c).trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))

/-- **The colouring with other tracks of the coupons** is isomorphic to the colouring. -/
def couponTracksIso : (refl Γ.toUpright).ColouringIso agree_refl
    (u.withCouponTracks T).toUpright u.toUpright where
  iso r := ((S.action.isoId (arcElem_refl (Γ := Γ.toUpright) (g := Γ.uprightMap g) φ (r := r)
    (u.toUpright.track r))).app (u.colour r)).symm
  hom_comp c := by
    have hg : (refl Γ.toUpright).couponElem (agree_refl (g := Γ.uprightMap g)) φ (c := c)
        (.mk (T c)) (.mk (u.couponTrack c)) = u.couponElem T c :=
      (congrArg (between φ (.mk (T c)) · _) (couponClass_refl (Γ := Γ.toUpright)
        (g := Γ.uprightMap g) c)).trans
        (congrArg (quot φ · _) (Path.Homotopic.Quotient.trans_refl _))
    have h₁ r := arcElem_refl (Γ := Γ.toUpright) (g := Γ.uprightMap g) φ (u.toUpright.track r)
    have he top (i : Fin (Γ.size c)) := (refl Γ.toUpright).elem_mul_arcElem
      (agree_refl (g := Γ.uprightMap g)) φ top c i (.mk (T c)) (.mk (u.couponTrack c))
        (u.toUpright.track _) (u.toUpright.track _)
    have key top {r}
        (hr : List.ofFn (fun i : Fin (Γ.size c) => u.toUpright.label top ⟨c, i⟩) = r) :=
      hr ▸ tensorIso_heq_rowMoveIso S u.colour _
        (l := fun i : Fin (Γ.size c) => u.toUpright.label top ⟨c, i⟩)
        (fun i => S.action.moveIso (he top i).symm
          ((S.action.isoId (h₁ (Γ.legStrand top ⟨c, i⟩))).app _).symm) (fun _ => rfl)
        (fun i => congrArg (fun a => (S.action.F a).obj _) ((mul_one _).symm.trans
          ((congrArg (_ * ·) (h₁ (Γ.legStrand top ⟨c, i⟩)).symm).trans (he top i))))
        fun i => S.action.moveIso_isoId_heq _ _ _
    exact comp_eq_of_movedHom_heq hg (key false (u.ofFn_label_false c))
      (key true (u.ofFn_label_true c)) (u.withCouponTracks_hom_heq T c) (u.toUpright_hom_heq c)
  hom_inserted c hc := (hc ⟨c, rfl⟩).elim

end CutGraph.Colouring

end FurtherTheorems.GraphHQFT

end
