/-
The action, the projection and the composition of graphs are smooth.
-/
import Canon.Lemmas.LanglandsSatake.Convolution.GraphFactorSmooth

/-!
# The maps of graphs are smooth

The action `(Γ, V) ↦ Γ ∘ V` of graphs on windows, the lattice `Γ ↦ Γ ∘ Λ₀` of a graph and the
composition of graphs are products over the representations of smooth maps, so they are smooth
everywhere.

## Main results

* `LanglandsSatake.smooth_graphAct`, `LanglandsSatake.smooth_graphLattice`,
  `LanglandsSatake.smooth_graphComp`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement

universe v u

namespace LanglandsSatake

section Products

attribute [local simp] prod.lift_fst prod.lift_fst_assoc prod.lift_snd prod.lift_snd_assoc
  prod.map_fst prod.map_fst_assoc prod.map_snd prod.map_snd_assoc

variable {D : Type u} [Category.{v} D] [HasFiniteProducts D] (W : MorphismProperty D)
  [W.IsMultiplicative] [W.IsStableUnderBaseChange] [W.RespectsIso]

/-- A product with a fixed factor is a base change. -/
theorem isPullback_prod_map_left {X Y : D} (f : X ⟶ Y) (Z : D) :
    IsPullback (prod.fst : X ⨯ Z ⟶ X) (prod.map f (𝟙 Z)) f (prod.fst : Y ⨯ Z ⟶ Y) :=
  IsPullback.of_isLimit' ⟨(prod.map_fst f (𝟙 Z)).symm⟩ (PullbackCone.IsLimit.mk _
    (fun s => prod.lift s.fst (s.snd ≫ prod.snd)) (fun _ => prod.lift_fst _ _)
    (fun s => by
      ext
      · rw [Category.assoc, prod.map_fst, prod.lift_fst_assoc, s.condition]
      · rw [Category.assoc, prod.map_snd, Category.comp_id, prod.lift_snd])
    fun s m h₁ h₂ => by
      ext
      · rw [prod.lift_fst, h₁]
      · rw [prod.lift_snd, ← h₂, Category.assoc, prod.map_snd, Category.comp_id])

/-- Products of two maps of a class stable under base change and composition are in the class. -/
theorem prod_map_mem {X Y X' Y' : D} {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : W f) (hg : W g) :
    W (prod.map f g) := by
  have h₁ : W (prod.map f (𝟙 X')) :=
    W.of_isPullback (isPullback_prod_map_left f X') hf
  have h₂ : W (prod.map g (𝟙 Y)) := W.of_isPullback (isPullback_prod_map_left g Y) hg
  have h₃ : W (prod.map (𝟙 Y) g) := by
    rw [show prod.map (𝟙 Y) g =
      (prod.braiding Y X').hom ≫ prod.map g (𝟙 Y) ≫ (prod.braiding Y' Y).hom by ext <;> simp]
    rwa [W.cancel_left_of_respectsIso, W.cancel_right_of_respectsIso]
  rw [show prod.map f g = prod.map f (𝟙 X') ≫ prod.map (𝟙 Y) g by ext <;> simp]
  exact W.comp_mem _ _ h₁ h₃

/-- A finite product of maps of such a class is in the class. -/
theorem pi_map_mem : ∀ {n : ℕ} {X Y : Fin n → D} (f : ∀ i, X i ⟶ Y i),
    (∀ i, W (f i)) → W (Limits.Pi.map f) := by
  intro n
  induction n with
  | zero =>
    intro X Y f _
    have : IsIso (Limits.Pi.map f) := ⟨Pi.lift fun i => i.elim0,
      Pi.hom_ext _ _ fun i => i.elim0, Pi.hom_ext _ _ fun i => i.elim0⟩
    exact W.of_isIso _
  | succ n ih =>
    intro X Y f hf
    let e (Z : Fin (n + 1) → D) : ∏ᶜ Z ≅ Z 0 ⨯ ∏ᶜ fun i : Fin n => Z i.succ :=
      { hom := prod.lift (Pi.π Z 0) (Pi.lift fun i => Pi.π Z i.succ)
        inv := Pi.lift (Fin.cases prod.fst fun i => prod.snd ≫ Pi.π _ i)
        hom_inv_id := Pi.hom_ext _ _ fun i => by
          rw [Category.assoc, Pi.lift_π, Category.id_comp]
          cases i using Fin.cases with
          | zero => simp
          | succ i => simp
        inv_hom_id := by
          ext i
          · simp
          · simp }
    have h : Limits.Pi.map f ≫ (e Y).hom =
        (e X).hom ≫ prod.map (f 0) (Limits.Pi.map fun i : Fin n => f i.succ) := by
      ext i
      · simp [e]
      · simp [e]
    exact (W.arrow_mk_iso_iff (Arrow.isoMk (e X) (e Y) h.symm)).2
      (prod_map_mem W (hf 0) (ih (fun i => f i.succ) fun i => hf i.succ))

/-- The pairs of a product are the product of the pairs. -/
theorem isIso_pi_lift_prod_map {n : ℕ} (X Y : Fin n → D) :
    IsIso (Pi.lift fun j => prod.map (Pi.π X j) (Pi.π Y j)) := by
  refine ⟨prod.lift (Limits.Pi.map fun j => (prod.fst : X j ⨯ Y j ⟶ X j))
    (Limits.Pi.map fun j => (prod.snd : X j ⨯ Y j ⟶ Y j)), ?_, ?_⟩
  · ext j
    · simp
    · simp
  · refine Pi.hom_ext _ _ fun j => ?_
    ext
    · simp
    · simp

/-- A family of maps after the pairs is the product of the maps after the pairs. -/
theorem pi_lift_prod_map_comp {n : ℕ} {X Y Z : Fin n → D} (f : ∀ j, X j ⨯ Y j ⟶ Z j) :
    (Pi.lift fun j => prod.map (Pi.π X j) (Pi.π Y j) ≫ f j) =
      (Pi.lift fun j => prod.map (Pi.π X j) (Pi.π Y j)) ≫ Limits.Pi.map f :=
  Pi.hom_ext _ _ fun j => by simp

/-- A product of maps at second components given factor by factor. -/
theorem prod_lift_id_comp_pi_lift {n : ℕ} {X Y Z : Fin n → D} (f : ∀ j, X j ⨯ Y j ⟶ Z j)
    (o : ∏ᶜ X ⟶ ∏ᶜ Y) (o' : ∀ j, X j ⟶ Y j) (h : ∀ j, o ≫ Pi.π Y j = Pi.π X j ≫ o' j) :
    prod.lift (𝟙 _) o ≫ (Pi.lift fun j => prod.map (Pi.π X j) (Pi.π Y j) ≫ f j) =
      Limits.Pi.map fun j => prod.lift (𝟙 _) (o' j) ≫ f j :=
  Pi.hom_ext _ _ fun j => by
    simp [h, prod.comp_lift_assoc]

end Products

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- An isomorphism over a base is smooth. -/
theorem smooth_left_of_isIso {X Y : Over (Spec (CommRingCat.of k))} (e : X ⟶ Y) [IsIso e] :
    Smooth e.left :=
  have : IsIso e.left := inferInstanceAs (IsIso ((Over.forget _).map e))
  inferInstance

/-- A finite product of smooth maps over a base is smooth. -/
theorem smooth_pi_map {n : ℕ} {X Y : Fin n → Over (Spec (CommRingCat.of k))}
    (f : ∀ i, X i ⟶ Y i) (hf : ∀ i, Smooth (f i).left) : Smooth (Limits.Pi.map f).left := by
  have := isMultiplicative_smooth.{u}
  let W : MorphismProperty (Over (Spec (CommRingCat.of k))) :=
    MorphismProperty.inverseImage @Smooth.{u} (Over.forget _)
  have : W.IsMultiplicative :=
    { id_mem := fun X => inferInstanceAs (Smooth (𝟙 X.left))
      comp_mem := fun f g hf hg => MorphismProperty.comp_mem @Smooth.{u} f.left g.left hf hg }
  have : W.IsStableUnderBaseChange :=
    ⟨fun {X Y Y' S f g f' g'} sq hf => MorphismProperty.of_isPullback (P := @Smooth.{u})
      (sq.map (Over.forget _)) hf⟩
  have : W.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact pi_map_mem W f hf

/-- **The action of graphs on windows is smooth.** -/
theorem smooth_graphAct (a b : ℕ) : Smooth (graphAct ρ a b).left := by
  have := isIso_pi_lift_prod_map (fun j => graphFactor k (ρ.Slots j a) (ρ.Slots j b))
    (fun j => latticeFactor k (ρ.Slots j a))
  have he : graphAct ρ a b =
      Pi.lift (fun j => prod.map (Pi.π (fun j => graphFactor k (ρ.Slots j a) (ρ.Slots j b)) j)
        (Pi.π (fun j => latticeFactor k (ρ.Slots j a)) j)) ≫
      Limits.Pi.map fun j => imageHom k (ρ.Slots j a) (ρ.Slots j b) :=
    pi_lift_prod_map_comp fun j => imageHom k (ρ.Slots j a) (ρ.Slots j b)
  have hf : ∀ j, Smooth (imageHom k (ρ.Slots j a) (ρ.Slots j b)).left := fun j => by
    have : Smooth (latticeFactor k (ρ.Slots j a)).hom := by
      have := isZariskiLocalAtSource_smooth.{u}
      exact IsZariskiLocalAtSource.sigmaDesc (P := @Smooth.{u}) fun d =>
        Grassmannian.smooth_toBase k (ρ.Slots j a) d
    have h := smooth_map_imageHom (κ := ρ.Slots j b) (𝟙 (latticeFactor k (ρ.Slots j a)))
    rwa [prod.map_id_id, Category.id_comp] at h
  rw [he, Over.comp_left]
  exact MorphismProperty.comp_mem @Smooth.{u} _ _ (smooth_left_of_isIso _) (smooth_pi_map _ hf)

/-- **The lattice of a graph is a smooth map.** -/
theorem smooth_graphLattice (a b : ℕ) : Smooth (graphLattice ρ a b).left := by
  let pt := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))
  have hid : pt.hom = 𝟙 _ := Spec.map_id _
  let t (X : Over (Spec (CommRingCat.of k))) : X ⟶ pt :=
    Over.homMk X.hom ((congrArg (X.hom ≫ ·) hid).trans (Category.comp_id _))
  have huniq : ∀ {X : Over (Spec (CommRingCat.of k))} (s : X ⟶ pt), s = t X := fun s =>
    Over.OverMorphism.ext
      (((Category.comp_id _).symm.trans (congrArg (s.left ≫ ·) hid.symm)).trans (Over.w s))
  have : Smooth pt.hom := hid ▸ inferInstance
  let p (j : Fin ρ.count) : pt ⟶ latticeFactor k (ρ.Slots j a) :=
    ρ.loopPoint a 1 ≫ Pi.π (fun j => latticeFactor k (ρ.Slots j a)) j
  let q (j : Fin ρ.count) :
      graphFactor k (ρ.Slots j a) (ρ.Slots j b) ⟶ latticeFactor k (ρ.Slots j b) :=
    prod.lift (𝟙 _) (t _) ≫ prod.map (𝟙 _) (p j) ≫ imageHom k (ρ.Slots j a) (ρ.Slots j b)
  have he : graphLattice ρ a b = Limits.Pi.map q := by
    refine (prod_lift_id_comp_pi_lift (fun j => imageHom k (ρ.Slots j a) (ρ.Slots j b))
      (originMap ρ (graphAmbient ρ a b) a) (fun j => t _ ≫ p j) fun j => ?_).trans ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (· ≫ p j) ((huniq _).trans
        (huniq (Pi.π (fun j => graphFactor k (ρ.Slots j a) (ρ.Slots j b)) j ≫ t _)).symm)).trans
        (Category.assoc _ _ _))
    · exact congrArg Limits.Pi.map (funext fun j => by
        simp only [q, prod.lift_map_assoc, Category.id_comp])
  have hf : ∀ j, Smooth (q j).left := fun j => by
    have := smooth_map_imageHom (κ := ρ.Slots j b) (p j)
    have : IsIso (prod.lift (𝟙 (graphFactor k (ρ.Slots j a) (ρ.Slots j b))) (t _)) :=
      ⟨prod.fst, prod.lift_fst _ _, prod.hom_ext
        ((Category.assoc _ _ _).trans ((congrArg (prod.fst ≫ ·) (prod.lift_fst _ _)).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm)))
        ((huniq _).trans (huniq _).symm)⟩
    show Smooth (prod.lift (𝟙 _) (t _) ≫ (prod.map (𝟙 _) (p j) ≫ imageHom k _ _)).left
    rw [Over.comp_left]
    exact MorphismProperty.comp_mem @Smooth.{u} _ _ (smooth_left_of_isIso _) ‹_›
  rw [he]
  exact smooth_pi_map q hf

/-- **The composition of graphs is smooth.** -/
theorem smooth_graphComp (a b c : ℕ) : Smooth (graphComp ρ a b c).left := by
  have := isIso_pi_lift_prod_map (fun j => graphFactor k (ρ.Slots j b) (ρ.Slots j c))
    (fun j => graphFactor k (ρ.Slots j a) (ρ.Slots j b))
  have he : graphComp ρ a b c =
      Pi.lift (fun j => prod.map (Pi.π (fun j => graphFactor k (ρ.Slots j b) (ρ.Slots j c)) j)
        (Pi.π (fun j => graphFactor k (ρ.Slots j a) (ρ.Slots j b)) j)) ≫
      Limits.Pi.map fun j => compHom k (ρ.Slots j a) (ρ.Slots j b) (ρ.Slots j c) :=
    pi_lift_prod_map_comp fun j => compHom k (ρ.Slots j a) (ρ.Slots j b) (ρ.Slots j c)
  rw [he, Over.comp_left]
  exact MorphismProperty.comp_mem @Smooth.{u} _ _ (smooth_left_of_isIso _)
    (smooth_pi_map _ fun j => smooth_compHom)

end LanglandsSatake
