import Canon.HigherFusion.FusionTwo.Classification.Multifusion
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Extension
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.RightAdjoint
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Support
import Canon.TensorCat.Dominant

/-!
# Transparent endomorphisms of a unit are retracts of central ones

A transparent endomorphism `b` of the unit of a linear Gray category has a natural family of
2-morphisms `b ⊗ x ⟶ x ⊗ b` that is the identity at the unit.  It makes `b` a retract of the cofree
central endomorphism on `b`.

## Main results

* `exists_retract_of_mugerCenter`: transparent endomorphisms are retracts of central ones.
* `exists_faithful_isDominant_lift_eval`: the central endomorphisms of a multifusion 2-category are
  faithful and dominant over the Müger centre of the endomorphisms of the unit.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat ShortProofs.HigherFusion.WittBimodule
  TensorCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j l m : ι}

/-- The exchange of the right action is natural. -/
theorem squareComm_swapRight (b : D.EndUnit i) {x y : D.hom i j} {f g : x ⟶ y} (θ : f ⟶ g) :
    SquareComm (D.swapRight b f) (D.swapRight b g) θ θ := by
  have h := congrArg cell (D.interchange_natural_right b θ)
  simp at h
  apply eq_of_cell
  simpa using h

/-- The exchange of the right action is monoidal. -/
theorem pasteNat_swapRight (b : D.EndUnit i) {x y z : D.hom i j} (f : x ⟶ y) (g : y ⟶ z) :
    pasteNat (D.swapRight b f) (D.swapRight b g) = D.swapRight b (f ≫ g) := by
  refine Iso.ext (eq_of_cell ?_)
  simp [pasteNat, cross_comp_right]

/-- A transparent endomorphism of a unit exchanges with the others by either interchange. -/
theorem crossInv_of_mugerCenter {b : D.EndUnit i} (hb : mugerCenter (D.EndUnit i) b)
    (c : D.EndUnit i) : crossInv D (arr c) (arr b) = cross D (arr b) (arr c) := by
  rw [← CentralEnd.cell_braiding_hom, ← CentralEnd.cell_braiding_inv]
  exact congrArg cell ((Iso.comp_hom_eq_id _).1 (hb c trivial))

/-- **There is a natural family that is the identity at the unit.** -/
theorem exists_family_of_mugerCenter (hD : IsFiniteSemisimpleTwoCategory (D.hom l l).Obj k)
    {b : D.EndUnit l} (hb : mugerCenter (D.EndUnit l) b) :
    ∃ v : families b b, cell (v.1 (D.unit l)) = idCell (arr b) := by
  obtain ⟨v, hv, hv'⟩ := exists_natural_extension (B := D.hom l l) (o := D.unit l)
    (Z := fun x => (D.actRight x).obj b) (Z' := fun x => (D.actLeft x).obj b)
    (fun f => D.swapRight b f) (fun f => D.swapLeft b f) (squareComm_swapRight b)
    (swapLeft_laws D b).1 (pasteNat_swapRight b) (swapLeft_laws D b).2
    (ν := eqToHom (eq_of_arr (by simp))) (fun c => by
      unfold LegsComm
      apply eq_of_cell
      simp [crossInv_of_mugerCenter hb]) (fun x => by
      obtain ⟨F, G, S, R, h⟩ := exists_support hD x (D.unit l)
      exact ⟨F, G, S, R, h, fun g => whiskerLeft_eq_id h g (hD.hasAdjoints g).1⟩)
  let v' (x : D.hom l l) : ((D.right x).map _ _).obj b ⟶
      (D.actLeft (D.tensor (D.unit l) x)).obj b :=
    castCell (v x) (by simp) (by simp [D.unit_tensor])
  have hv₁ (x : D.hom l l) : cell (v' x) = cell (v x) := cell_castCell _ _ _
  refine ⟨⟨v', fun x x' f => ?_⟩, ?_⟩
  · have h := hv x x' f
    unfold LegsComm at h ⊢
    apply eq_of_cell
    simpa [hv₁] using congrArg cell h
  · change cell (v' (D.unit l)) = _
    rw [hv₁, hv', cell_eqToHom]
    simp

/-- **A transparent endomorphism of a unit is a retract of a central one.** -/
theorem exists_retract_of_mugerCenter [IsAlgClosed k]
    (hD : ∀ i j, IsFiniteSemisimpleTwoCategory (D.hom i j).Obj k) (hd : D.HasDuals)
    {b : D.EndUnit l} (hb : mugerCenter (D.EndUnit l) b) :
    ∃ (z : D.CentralEnd) (s : b ⟶ z.app l) (r : z.app l ⟶ b), s ≫ r = 𝟙 b := by
  obtain ⟨z, r, -, hz⟩ := exists_cofree b hD hd
  obtain ⟨v, hv⟩ := exists_family_of_mugerCenter (hD l l) hb
  obtain ⟨s, hs⟩ := (hz l b).2 v
  refine ⟨z, s, r, eq_of_cell ?_⟩
  have h : ((D.right (D.unit l)).map _ _).map s ≫ centralMap z r (D.unit l) = v.1 (D.unit l) :=
    congrFun (congrArg Subtype.val hs) (D.unit l)
  have h' := (congrArg cell h).trans hv
  simp [CentralEnd.cell_halfBraiding_unit] at h'
  refine (cell_comp_eq s r).trans ((congrArg (vcomp _) ?_).trans h')
  exact ((cell_comp_eq (𝟙 _) r).symm.trans (congrArg cell (Category.id_comp r))).symm

/-- **The central endomorphisms are dominant in the Müger centre.** -/
theorem isDominant_lift_eval [IsAlgClosed k]
    (hD : ∀ i j, IsFiniteSemisimpleTwoCategory (D.hom i j).Obj k) (hd : D.HasDuals)
    (h : ∀ z : D.CentralEnd,
      mugerCenter (D.EndUnit l) ((LinearGrayCat.CentralEnd.eval (D := D) l).obj z)) :
    IsDominant ((mugerCenter (D.EndUnit l)).lift (LinearGrayCat.CentralEnd.eval l) h) := by
  intro b _
  obtain ⟨z, s, r, hsr⟩ := exists_retract_of_mugerCenter hD hd b.property
  refine ⟨z, ObjectProperty.homMk s, ?_⟩
  have : IsSplitMono (ObjectProperty.homMk s :
      b ⟶ ((mugerCenter (D.EndUnit l)).lift (LinearGrayCat.CentralEnd.eval l) h).obj z) :=
    IsSplitMono.mk' ⟨ObjectProperty.homMk r, by ext; exact hsr⟩
  infer_instance

/-- **The central endomorphisms of a multifusion 2-category are faithful and dominant over the Müger
centre of the endomorphisms of the unit.** -/
theorem exists_faithful_isDominant_lift_eval [IsAlgClosed k] (C : LinearGrayCat.{w, u} k (Fin 1))
    (hC : C.IsMultifusion) : ∃ h : ∀ z : C.CentralEnd,
      mugerCenter (C.EndUnit 0) ((LinearGrayCat.CentralEnd.eval (D := C) 0).obj z),
      ((mugerCenter (C.EndUnit 0)).lift (LinearGrayCat.CentralEnd.eval 0) h).Faithful ∧
        IsDominant ((mugerCenter (C.EndUnit 0)).lift (LinearGrayCat.CentralEnd.eval 0) h) := by
  refine ⟨fun z => z.mugerCenter_app 0, ⟨fun {z z'} f g hfg => CentralEnd.hom_ext fun i => ?_⟩,
    isDominant_lift_eval (fun i j => ?_) hC.hasDuals _⟩
  · obtain rfl := Subsingleton.elim i 0
    exact congrArg (fun t => t.hom) hfg
  · obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    exact hC.isFiniteSemisimpleTwoCategory

end FurtherProofs.MultifusionClassification
