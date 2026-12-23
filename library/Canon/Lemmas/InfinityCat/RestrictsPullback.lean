import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.TorsorSlice
import Canon.Lemmas.DerivedGeometry.MappingPrestack.SieveTransport
import Canon.Lemmas.InfinityCat.LocalAlongLifts
import Canon.Lemmas.InfinityCat.LocallyContractibleFibres
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Restriction of maps into strict fibre products

Restriction along a monomorphism `j` over the base is a trivial fibration on maps into the strict
fibre product of `φ : W ⟶ S` and `p : X ⟶ S` when it is one on maps into `W`, `S` and `X` and `φ`
is a left fibration, and on maps into a left fibration that is a trivial fibration over one with
this property, and on maps into a homotopy retract over the base of such a target.

## Main results

* `InfinityCat.LeftLocalization.Restricts.pullback`: fibre products.
* `InfinityCat.LeftLocalization.Restricts.of_trivialFibration`: trivial fibrations.
* `InfinityCat.LeftLocalization.Restricts.of_homotopyRetract`: homotopy retracts over the base.
-/

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat.LeftLocalization

variable {B : SSet.{u + 1}} {K K' W S V : Over B} {j : K ⟶ K'} [Mono j.left]

/-- Maps into a strict fibre product along a left fibration descend with maps into the factors and
the base. -/
theorem Restricts.pullback (φ : W ⟶ S) (hφ : leftFibrations φ.left) (hW : leftFibrations W.hom)
    (hS : leftFibrations S.hom) {X : SSet.{u + 1}} (p : X ⟶ S.left) (hjW : Restricts j W)
    (hjS : Restricts j S) (hjX : Restricts j (Over.mk (p ≫ S.hom))) :
    Restricts j (Over.mk (pullback.snd φ.left p ≫ p ≫ S.hom)) := by
  let f : Over.mk (pullback.snd φ.left p ≫ p ≫ S.hom) ⟶ Over.mk (p ≫ S.hom) :=
    Over.homMk (pullback.snd φ.left p) rfl
  refine Restricts.of_lifts f (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (IsPullback.of_hasPullback φ.left p) hφ) hjX fun b => ?_
  let b' : K' ⟶ S := Over.homMk (b.left ≫ p) ((Category.assoc _ _ _).trans (Over.w b))
  refine (restricts_over_pullback_iff (W := Over.mk φ.left) (p := p) _).2
    (Restricts.of_arrowIso ?_ (Restricts.lift hW hS φ hφ hjW hjS b'))
  exact Arrow.isoMk (Over.isoMk (Iso.refl _) (by simp [b']))
    (Over.isoMk (Iso.refl _) (by simp [b'])) (by ext1; simp)

/-- Maps into a trivial fibration descend with maps into its target. -/
theorem Restricts.of_trivialFibration (f : V ⟶ W) (hf : leftFibrations f.left)
    (hf' : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp f.left) (hjW : Restricts j W) :
    Restricts j V :=
  Restricts.of_lifts f hf hjW fun _ => restricts_of_rlp _ hf'

/-- Maps into a homotopy retract over the base of a left fibration descend with maps into that
left fibration. -/
theorem Restricts.of_homotopyRetract (hV : leftFibrations V.hom) (f : V ⟶ W) (g : W ⟶ V)
    (H : V.left ⊗ Δ[1] ⟶ V.left) (hH : H ≫ V.hom = fst _ _ ≫ V.hom) (hH₀ : ι₀ ≫ H = 𝟙 _)
    (hH₁ : ι₁ ≫ H = f.left ≫ g.left) (hjW : Restricts j W) : Restricts j V := by
  intro A C a ha
  have : Mono a := ha
  refine hasLiftingProperty_restr j V a fun u v hu hv huv => ?_
  have : Mono (K'.left ◁ a) := ⟨fun p q h => CartesianMonoidalCategory.hom_ext _ _
    (by simpa using h =≫ fst _ _) ((cancel_mono a).1 (by simpa using h =≫ snd _ _))⟩
  have : Mono (j.left ▷ C) := ⟨fun p q h => CartesianMonoidalCategory.hom_ext _ _
    ((cancel_mono j.left).1 (by simpa using h =≫ fst _ _)) (by simpa using h =≫ snd _ _)⟩
  -- the extension in the larger left fibration, pushed back
  obtain ⟨x, hx, hxu, hxv⟩ := exists_extension (hjW a ha) (u ≫ f.left) (v ≫ f.left)
    (by rw [Category.assoc, Over.w]; exact hu) (by rw [Category.assoc, Over.w]; exact hv)
    (by rw [← Category.assoc, huv, Category.assoc])
  -- the given data glued
  let L : (K'.left ⊗ C : SSet.{u + 1}).Subcomplex := Subcomplex.range (K'.left ◁ a)
  let R : (K'.left ⊗ C : SSet.{u + 1}).Subcomplex := Subcomplex.range (j.left ▷ C)
  obtain ⟨w, hwL, hwR⟩ := exists_glue L R (L ⊔ R) le_rfl
    (inv (Subcomplex.toRange (K'.left ◁ a)) ≫ u) (inv (Subcomplex.toRange (j.left ▷ C)) ≫ v)
    (fun d x hL hR => by
      obtain ⟨⟨y, p⟩, rfl⟩ := hL
      obtain ⟨⟨x, q⟩, hx⟩ := hR
      have h₁ : j.left.app d x = y := congrArg Prod.fst hx
      have h₂ : q = a.app d p := congrArg Prod.snd hx
      subst h₁ h₂
      refine (congrArg (u.app d) (congrArg (fun φ => φ.app d (j.left.app d x, p))
        (IsIso.hom_inv_id (Subcomplex.toRange (K'.left ◁ a))))).trans ?_
      refine (congrArg (fun φ => φ.app d (x, p)) huv).trans ?_
      exact (congrArg (v.app d) (congrArg (fun φ => φ.app d (x, a.app d p))
        (IsIso.hom_inv_id (Subcomplex.toRange (j.left ▷ C))))).symm)
  let toL : K'.left ⊗ A ⟶ (L ⊔ R : (K'.left ⊗ C : SSet.{u + 1}).Subcomplex) :=
    Subcomplex.toRange (K'.left ◁ a) ≫ Subcomplex.homOfLE (le_sup_left : L ≤ L ⊔ R)
  let toR : K.left ⊗ C ⟶ (L ⊔ R : (K'.left ⊗ C : SSet.{u + 1}).Subcomplex) :=
    Subcomplex.toRange (j.left ▷ C) ≫ Subcomplex.homOfLE (le_sup_right : R ≤ L ⊔ R)
  have hwu : toL ≫ w = u := by
    ext d x
    exact (hwL d _ _ ⟨x, rfl⟩).trans (congrArg (fun φ => u.app d (φ.app d x))
      (IsIso.hom_inv_id (Subcomplex.toRange (K'.left ◁ a))))
  have hwv : toR ≫ w = v := by
    ext d x
    exact (hwR d _ _ ⟨x, rfl⟩).trans (congrArg (fun φ => v.app d (φ.app d x))
      (IsIso.hom_inv_id (Subcomplex.toRange (j.left ▷ C))))
  have hext : ∀ {Z : SSet.{u + 1}}
      (p q : (L ⊔ R : (K'.left ⊗ C : SSet.{u + 1}).Subcomplex).toSSet ⟶ Z),
      toL ≫ p = toL ≫ q → toR ≫ p = toR ≫ q → p = q := fun p q hp hq => by
    ext d ⟨z, hz⟩
    rcases hz with hz | hz
    · obtain ⟨y, rfl⟩ := hz
      exact congrArg (fun φ => φ.app d y) hp
    · obtain ⟨y, rfl⟩ := hz
      exact congrArg (fun φ => φ.app d y) hq
  have hw : w ≫ V.hom = (L ⊔ R).ι ≫ fst _ _ ≫ K'.hom := hext _ _
    (by
      rw [reassoc_of% hwu, hu]
      exact (whiskerLeft_fst_assoc _ _ _).symm)
    (by
      rw [reassoc_of% hwv, hv, ← Over.w j]
      exact (whiskerRight_fst_assoc _ _ _).symm)
  have hwx : (L ⊔ R).ι ≫ x ≫ g.left = w ≫ f.left ≫ g.left := hext _ _
    (by
      rw [reassoc_of% hwu, ← Category.assoc u, ← hxu, Category.assoc]
      rfl)
    (by
      rw [reassoc_of% hwv, ← Category.assoc v, ← hxv, Category.assoc]
      rfl)
  -- deform it along the homotopy
  obtain ⟨M, hM, hMw, -⟩ := hV.exists_homotopy_lift_one_of_const (L ⊔ R).ι (fst _ _ ≫ K'.hom)
    ((w ▷ Δ[1]) ≫ H) (x ≫ g.left)
    (by rw [Category.assoc, hH, whiskerRight_fst_assoc, hw])
    (by rw [Category.assoc, Over.w, hx])
    (by rw [hwx, ι₁_comp_assoc, hH₁])
  have hres : (L ⊔ R).ι ≫ ι₀ ≫ M = w := by
    rw [← ι₀_comp_assoc, hMw, ι₀_comp_assoc, hH₀, Category.comp_id]
  refine ⟨ι₀ ≫ M, by rw [Category.assoc, hM, ι₀_fst_assoc], ?_, ?_⟩
  · exact (congrArg (toL ≫ ·) hres).trans hwu
  · exact (congrArg (toR ≫ ·) hres).trans hwv

end InfinityCat.LeftLocalization

end
