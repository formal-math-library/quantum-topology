import Canon.Lemmas.FoundationalLemmas.PrespectrumSuspension
import Canon.AlgebraicTopology.StableHomotopy.SuspensionSpectrum
import Canon.Lemmas.StableHomotopy.LevelHomotopy
import Mathlib.Topology.Homotopy.Equiv

/-!
# The suspension prespectrum of a space and the homotopy category of spectra

`Prespectrum.suspensionSpectrum X` is the suspension spectrum of `X` with a disjoint base point,
in the category of sequential spectra; the one-point space gives the sphere spectrum. Homotopy
equivalences of spaces give weak equivalences of spectra, so the functor descends to `ho S`.

## Main results

* `suspensionSpectrumIso`: `Σ^∞ X ≅ Σ^∞ (X₊)`, natural in `X`.
* `suspensionSpectrumPointIso`: `Σ^∞` of a point is the sphere spectrum.
* `weakEquivalences_suspensionSpectrumMap`: homotopy equivalences go to weak equivalences.
-/

universe u

open CategoryTheory Topology
open scoped unitInterval

noncomputable section

namespace FoundationalLemmas.Straightening

variable (X : Type u) [TopologicalSpace X] {Y : Type u} [TopologicalSpace Y]

/-- The added base point of `X₊`. -/
abbrev addedPoint : X ⊕ PUnit.{u + 1} := Sum.inr PUnit.unit

omit [TopologicalSpace X] in
/-- A point of `I^n × X₊` is collapsed by the prespectrum exactly if it is collapsed in
`S^n ∧ X₊`. -/
theorem isCollapsed_iff {n : ℕ} (p : (Fin n → I) × (X ⊕ PUnit.{u + 1})) :
    Prespectrum.IsCollapsed X p ↔
      p ∈ SequentialSpectrum.smashSphereCollapsed n (X ⊕ PUnit.{u + 1}) (addedPoint X) := by
  obtain ⟨s, x | x⟩ := p <;>
    simp [Prespectrum.IsCollapsed, SequentialSpectrum.smashSphereCollapsed, addedPoint]

/-- The `n`-th space of `Σ^∞ X` is `S^n ∧ X₊`. -/
def suspensionSpaceHomeomorph (n : ℕ) :
    Prespectrum.suspensionSpace X n ≃ₜ
      SequentialSpectrum.SmashSphere n (X ⊕ PUnit.{u + 1}) (addedPoint X) where
  toFun := Quot.lift
    (fun q => (SequentialSpectrum.SmashSphere.mk q.1 q.2 :
      SequentialSpectrum.SmashSphere n (X ⊕ PUnit.{u + 1}) (addedPoint X)))
    fun p q h => Quotient.sound (Or.inr ⟨(isCollapsed_iff X p).1 h.1, (isCollapsed_iff X q).1 h.2⟩)
  invFun q := Quotient.liftOn q (Quot.mk _) fun p p' h => h.elim (fun e => e ▸ rfl) fun e =>
    Quot.sound ⟨(isCollapsed_iff X p).2 e.1, (isCollapsed_iff X p').2 e.2⟩
  left_inv := Quot.ind fun _ => rfl
  right_inv := Quotient.ind fun _ => rfl
  continuous_toFun := isQuotientMap_quot_mk.continuous_iff.2 continuous_quotient_mk'
  continuous_invFun := continuous_quot_mk.quotient_lift _

/-- `Σ^∞ X`, as a sequential spectrum, is the suspension spectrum of `X₊`. -/
def suspensionSpectrumIso :
    toSequentialSpectrum.obj (Prespectrum.suspensionSpectrum X) ≅
      SequentialSpectrum.suspensionSpectrum (X ⊕ PUnit.{u + 1}) (addedPoint X) where
  hom :=
    { app := fun n => ⟨suspensionSpaceHomeomorph X n, (suspensionSpaceHomeomorph X n).continuous⟩
      app_base := fun _ => Quotient.sound (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩)
      app_structMap := fun _ _ => Quot.ind fun _ => rfl }
  inv :=
    { app := fun n => ⟨(suspensionSpaceHomeomorph X n).symm,
        (suspensionSpaceHomeomorph X n).symm.continuous⟩
      app_base := fun _ => Quot.sound ⟨Or.inr rfl, Or.inr rfl⟩
      app_structMap := fun _ _ => Quotient.ind fun _ => rfl }
  hom_inv_id := SequentialSpectrum.hom_ext fun _ => Quot.ind fun _ => rfl
  inv_hom_id := SequentialSpectrum.hom_ext fun _ => Quotient.ind fun _ => rfl

variable {X}

/-- `f₊ : X₊ → Y₊`. -/
def plusMap (f : C(X, Y)) : C(X ⊕ PUnit.{u + 1}, Y ⊕ PUnit.{u + 1}) :=
  ⟨Sum.map f id, f.continuous.sumMap continuous_id⟩

/-- The identification of `Σ^∞ X` with `Σ^∞ (X₊)` is natural in continuous maps. -/
theorem suspensionSpectrumIso_hom_naturality (f : C(X, Y)) :
    toSequentialSpectrum.map (Prespectrum.suspensionSpectrumMap f) ≫
        (suspensionSpectrumIso Y).hom =
      (suspensionSpectrumIso X).hom ≫
        SequentialSpectrum.suspensionSpectrumMap (plusMap f) rfl :=
  SequentialSpectrum.hom_ext fun _ => Quot.ind fun _ => rfl

/-- The based homeomorphism `(pt)₊ = S⁰`. -/
def pointPlusHomeomorph : PUnit.{u + 1} ⊕ PUnit.{u + 1} ≃ₜ ULift.{u} Bool where
  toFun := Sum.elim (fun _ => ⟨true⟩) fun _ => ⟨false⟩
  invFun b := bif b.down then Sum.inl PUnit.unit else Sum.inr PUnit.unit
  left_inv := by rintro (x | x) <;> rfl
  right_inv := by rintro ⟨_ | _⟩ <;> rfl
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- `Σ^∞` of the one-point space is the sphere spectrum. -/
def suspensionSpectrumPointIso :
    toSequentialSpectrum.obj (Prespectrum.suspensionSpectrum PUnit.{u + 1}) ≅
      SequentialSpectrum.sphereSpectrum.{u} :=
  suspensionSpectrumIso PUnit.{u + 1} ≪≫
    { hom := SequentialSpectrum.suspensionSpectrumMap
        ⟨pointPlusHomeomorph, pointPlusHomeomorph.continuous⟩ rfl
      inv := SequentialSpectrum.suspensionSpectrumMap
        ⟨pointPlusHomeomorph.symm, pointPlusHomeomorph.symm.continuous⟩ rfl
      hom_inv_id := SequentialSpectrum.hom_ext fun _ => Quotient.ind fun q => by
        obtain ⟨_, x | x⟩ := q <;> rfl
      inv_hom_id := SequentialSpectrum.hom_ext fun _ => Quotient.ind fun q => by
        obtain ⟨_, ⟨_ | _⟩⟩ := q <;> rfl }

/-- Homotopic maps of spaces give the same maps on the homotopy groups of suspension spectra. -/
theorem homotopyGroupMap_suspensionSpectrumMap_eq {f g : C(X, Y)} (h : f.Homotopic g) (p : ℤ) :
    SequentialSpectrum.Hom.homotopyGroupMap
        (toSequentialSpectrum.map (Prespectrum.suspensionSpectrumMap f)) p =
      SequentialSpectrum.Hom.homotopyGroupMap
        (toSequentialSpectrum.map (Prespectrum.suspensionSpectrumMap g)) p := by
  obtain ⟨H⟩ := h
  let F (n : ℕ) : Prespectrum.suspensionSpace X n × I → Prespectrum.suspensionSpace Y n :=
    fun z => Quot.lift
      (fun q => Quot.mk _ (q.1, Sum.map (fun x => H (z.2, x)) id q.2))
      (fun q q' hq => Quot.sound
        ⟨hq.1.imp id fun h => by simpa only [Sum.isRight_map] using h,
          hq.2.imp id fun h => by simpa only [Sum.isRight_map] using h⟩) z.1
  have hF (n : ℕ) : Continuous (F n) := by
    refine isQuotientMap_quot_mk.continuous_lift_prod_left ?_
    refine continuous_quot_mk.comp ((continuous_fst.comp continuous_fst).prodMk ?_)
    have hG : Continuous fun w : (X ⊕ PUnit.{u + 1}) × I =>
        (Sum.map (fun x => H (w.2, x)) id w.1 : Y ⊕ PUnit.{u + 1}) :=
      (((H.continuous.comp continuous_swap).sumMap continuous_fst).comp
        Homeomorph.sumProdDistrib.continuous).congr fun w => by
          obtain ⟨x | x, t⟩ := w <;> rfl
    exact hG.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  exact SequentialSpectrum.homotopyGroupMap_eq_of_levelHomotopy
    (fun n => ⟨F n, hF n⟩)
    (fun n => Quot.ind fun q => congrArg (fun w => Quot.mk _ (q.1, Sum.map w id q.2))
      (funext H.apply_zero))
    (fun n => Quot.ind fun q => congrArg (fun w => Quot.mk _ (q.1, Sum.map w id q.2))
      (funext H.apply_one))
    (fun _ _ => rfl) p

/-- A homotopy equivalence of spaces gives a weak equivalence of suspension spectra. -/
theorem weakEquivalences_suspensionSpectrumMap (e : ContinuousMap.HomotopyEquiv X Y) :
    SequentialSpectrum.weakEquivalences
      (toSequentialSpectrum.map (Prespectrum.suspensionSpectrumMap e.toFun)) := by
  intro p
  have key {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (a : C(A, B)) (b : C(B, A))
      (h : (b.comp a).Homotopic (ContinuousMap.id A))
      (x : (toSequentialSpectrum.obj (Prespectrum.suspensionSpectrum A)).homotopyGroup p) :
      SequentialSpectrum.Hom.homotopyGroupMap
          (toSequentialSpectrum.map (Prespectrum.suspensionSpectrumMap b)) p
        (SequentialSpectrum.Hom.homotopyGroupMap
          (toSequentialSpectrum.map (Prespectrum.suspensionSpectrumMap a)) p x) = x := by
    have hc : toSequentialSpectrum.map (Prespectrum.suspensionSpectrumMap (b.comp a)) =
        toSequentialSpectrum.map (Prespectrum.suspensionSpectrumMap a) ≫
          toSequentialSpectrum.map (Prespectrum.suspensionSpectrumMap b) :=
      SequentialSpectrum.hom_ext fun _ => Quot.ind fun ⟨_, y⟩ => by cases y <;> rfl
    have hi : toSequentialSpectrum.map (Prespectrum.suspensionSpectrumMap (ContinuousMap.id A)) =
        𝟙 (toSequentialSpectrum.obj (Prespectrum.suspensionSpectrum A)) :=
      SequentialSpectrum.hom_ext fun _ => Quot.ind fun ⟨_, y⟩ => by cases y <;> rfl
    have := DFunLike.congr_fun (homotopyGroupMap_suspensionSpectrumMap_eq h p) x
    rw [hc, hi, SequentialSpectrum.Hom.homotopyGroupMap_comp,
      SequentialSpectrum.Hom.homotopyGroupMap_id] at this
    exact this
  exact ⟨Function.LeftInverse.injective (key e.toFun e.invFun e.left_inv),
    Function.RightInverse.surjective (key e.invFun e.toFun e.right_inv)⟩

/-- Composed with `S ⥤ ho S`, the suspension spectrum functor inverts homotopy equivalences. -/
theorem isIso_toHomotopyCategory_suspensionSpectrumFunctor_map {X Y : TopCat.{u}}
    (e : ContinuousMap.HomotopyEquiv X Y) :
    IsIso ((Prespectrum.suspensionSpectrumFunctor ⋙ toSequentialSpectrum ⋙
      SequentialSpectrum.toHomotopyCategory).map (TopCat.ofHom e.toFun)) :=
  MorphismProperty.Q_inverts SequentialSpectrum.weakEquivalences _
    (weakEquivalences_suspensionSpectrumMap e)

end FoundationalLemmas.Straightening
