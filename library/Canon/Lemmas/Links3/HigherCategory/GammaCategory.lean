import Canon.Lemmas.Links3.HigherCategory.SumDiagram
import Canon.Published3.HigherCategory.GammaCategory

/-!
# The Segal condition for the Γ-category of a symmetric monoidal category

The pointed maps from a finite pointed set to sets with fewer elements identify the sum diagrams
over it with families of sum diagrams over these sets.

## Main results

* `Published3.SumDiagrams.isEquivalence_pi'_map`: the case of the maps to a set with one element
  besides the base point.
* `Published3.SumDiagrams.isEquivalence_prod'_map`: the case of a wedge of two pointed sets.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.SumDiagrams

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  {A : FinitePointed}

/-- The value of the image of a sum diagram under a pointed map at an element is the value at the
only element over it. -/
def mapValueIso {B : FinitePointed} (f : A ⟶ B) {a : A.obj.X} {b : B.obj.X} (ha hb)
    (h : ∀ x, f.hom.toFun x = b ↔ x = a) : SumDiagram.map C f ⋙ value C B b hb ≅ value C A a ha :=
  have hS : (single b hb).preimage f = single a ha := Subtype.ext (Set.ext h)
  have hf : ∀ {X Y : SumDiagram C A} (g : X ⟶ Y) {S T : UnbasedSet A} (h : S = T),
      g.app S ≫ eqToHom (congrArg Y.obj h) = eqToHom (congrArg X.obj h) ≫ g.app T := by
    rintro X Y g S _ rfl
    simp
  NatIso.ofComponents (fun X => eqToIso (congrArg X.obj hS)) fun g => hf g hS

/-- The maps to a set with one element besides the base point identify the sum diagrams over a
finite pointed set with the families of sum diagrams over that set. -/
theorem isEquivalence_pi'_map {ι : Type} (e : ι ≃ {a // a ≠ A.obj.point}) {B : FinitePointed}
    {b : B.obj.X} (hb : b ≠ B.obj.point) (h : ∀ x ≠ B.obj.point, x = b) (f : ι → (A ⟶ B))
    (hf : ∀ i x, (f i).hom.toFun x = b ↔ x = (e i).1) :
    (Functor.pi' fun i => SumDiagram.map C (f i)).IsEquivalence := by
  have := isEquivalence_value C hb h
  have := isEquivalence_pi'_value C A e
  have i : (Functor.pi' fun i => SumDiagram.map C (f i)) ⋙ Functor.pi (fun _ => value C B b hb) ≅
      Functor.pi' fun i => value C A (e i).1 (e i).2 :=
    NatIso.ofComponents
      (fun X => Pi.isoMk fun i => (mapValueIso C (f i) (e i).2 hb (hf i)).app X)
      fun g => funext fun i => (mapValueIso C (f i) (e i).2 hb (hf i)).hom.naturality g
  have := Functor.isEquivalence_of_iso i.symm
  exact Functor.isEquivalence_of_comp_right _ (Functor.pi fun _ => value C B b hb)

/-- Sum diagrams over a union of two pointed sets that have only the base point in common are pairs
of sum diagrams. -/
theorem isEquivalence_prod'_map {A B D : FinitePointed} (f : D ⟶ A) (g : D ⟶ B)
    (i : {a // a ≠ A.obj.point} ⊕ {b // b ≠ B.obj.point} ≃ {d // d ≠ D.obj.point})
    (hf : ∀ a d, f.hom.toFun d = a.1 ↔ d = (i (.inl a)).1)
    (hg : ∀ b d, g.hom.toFun d = b.1 ↔ d = (i (.inr b)).1) :
    ((SumDiagram.map C f).prod' (SumDiagram.map C g)).IsEquivalence := by
  let p (a : {a // a ≠ A.obj.point}) := mapValueIso C f (i (.inl a)).2 a.2 (hf a)
  let q (b : {b // b ≠ B.obj.point}) := mapValueIso C g (i (.inr b)).2 b.2 (hg b)
  refine
    { faithful := ⟨fun {X Y u v} h => ?_⟩
      full := ⟨fun {X Y} w => ?_⟩
      essSurj := ⟨fun X => ?_⟩ }
  · refine hom_ext fun d hd => ?_
    obtain ⟨s, hs⟩ := i.surjective ⟨d, hd⟩
    obtain rfl : (i s).1 = d := congrArg Subtype.val hs
    obtain a | b := s
    · refine (cancel_epi ((p a).hom.app X)).1 (((p a).hom.naturality u).symm.trans ?_)
      exact (congrArg (fun k => (value C A a.1 a.2).map k ≫ (p a).hom.app Y)
        (congrArg Prod.fst h)).trans ((p a).hom.naturality v)
    · refine (cancel_epi ((q b).hom.app X)).1 (((q b).hom.naturality u).symm.trans ?_)
      exact (congrArg (fun k => (value C B b.1 b.2).map k ≫ (q b).hom.app Y)
        (congrArg Prod.snd h)).trans ((q b).hom.naturality v)
  · let P (d : {d // d ≠ D.obj.point}) : Type _ := X.obj (single d.1 d.2) ⟶ Y.obj (single d.1 d.2)
    let r (s) : P (i s) := Sum.rec (motive := fun s => P (i s))
      (fun a => (p a).inv.app X ≫ w.1.app (single a.1 a.2) ≫ (p a).hom.app Y)
      (fun b => (q b).inv.app X ≫ w.2.app (single b.1 b.2) ≫ (q b).hom.app Y) s
    obtain ⟨u, hu⟩ := exists_hom fun d hd => Equiv.piCongrLeft P i r ⟨d, hd⟩
    have hu' (s) : u.app (single (i s).1 (i s).2) = r s :=
      (hu _ _).trans (Equiv.piCongrLeft_apply_apply P i r s)
    refine ⟨u, Prod.ext (hom_ext fun a ha => ?_) (hom_ext fun b hb => ?_)⟩
    · refine (cancel_mono ((p ⟨a, ha⟩).hom.app Y)).1 (((p ⟨a, ha⟩).hom.naturality u).trans ?_)
      exact (congrArg ((p ⟨a, ha⟩).hom.app X ≫ ·) (hu' (.inl ⟨a, ha⟩))).trans
        (Iso.hom_inv_id_app_assoc _ _ _)
    · refine (cancel_mono ((q ⟨b, hb⟩).hom.app Y)).1 (((q ⟨b, hb⟩).hom.naturality u).trans ?_)
      exact (congrArg ((q ⟨b, hb⟩).hom.app X ≫ ·) (hu' (.inr ⟨b, hb⟩))).trans
        (Iso.hom_inv_id_app_assoc _ _ _)
  · classical
    let VA := Functor.pi' fun a : {a // a ≠ A.obj.point} => value C A a.1 a.2
    let VB := Functor.pi' fun b : {b // b ≠ B.obj.point} => value C B b.1 b.2
    have : VA.IsEquivalence := isEquivalence_pi'_value C A (Equiv.refl _)
    have : VB.IsEquivalence := isEquivalence_pi'_value C B (Equiv.refl _)
    let r (s : {a // a ≠ A.obj.point} ⊕ {b // b ≠ B.obj.point}) : C :=
      s.elim (fun a => X.1.obj (single a.1 a.2)) fun b => X.2.obj (single b.1 b.2)
    obtain ⟨W, hW⟩ := exists_iso (A := D) fun d =>
      if h : d ≠ D.obj.point then r (i.symm ⟨d, h⟩) else 𝟙_ C
    have e (s) : W.obj (single (i s).1 (i s).2) ≅ r s := (hW _ (i s).2).some ≪≫ eqToIso (by
      rw [dif_pos (i s).2, Subtype.coe_eta, i.symm_apply_apply])
    exact ⟨W, ⟨Iso.prod
      (VA.preimageIso (Pi.isoMk fun a => (p a).app W ≪≫ e (.inl a)))
      (VB.preimageIso (Pi.isoMk fun b => (q b).app W ≪≫ e (.inr b)))⟩⟩

end Published3.SumDiagrams
