import Canon.AlgebraicTopology.Quasicategory.Limit.ConeSpaceMap
import Canon.Lemmas.InfinityCat.Representability.ConeLifting
import Canon.Lemmas.InfinityCat.Representability.ConeLiftingCells
import Canon.Lemmas.InfinityCat.UnderObjects
import Canon.Lemmas.SSet.HomSpaceNerve

/-!
# Functors with an initial element preserve limits

Let `F : D ⟶ S` be a map of quasicategories and `o` an object of `S` of which every object of `S`
is the colimit of a constant diagram.  If `o / F` has a strongly initial vertex then `F` carries
limit cones to limit cones.  For a cone `w` over the image of a diagram, with apex the colimit
`A` of a constant diagram at `o`, the maps of cones from `w` to the image of a limit cone `c` are
lifted to the slice under that diagram, starting at the colimit cocone; over the objects of `D`
they are then families of lifts of `c` to `o / F`, which extend as lifts of limit cones do, and
the colimit cocone, being initial in the slice, extends the rest.

See more: Lurie, *Higher topos theory*, Proposition 5.1.3.2.

## Main results

* `InfinityCat.isLimitCone_coneSpaceMap_of_liftsCone`: preservation of a cone whose lifts extend.
* `InfinityCat.isLimitCone_coneSpaceMap_of_isStronglyInitial`: the preservation.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Opposite

namespace InfinityCat

variable {D S K W W' Z : SSet.{u}} {F : D ⟶ S} {o : S _⦋0⦌}

/-- The cylinder of the image of a family of cones. -/
theorem coneSpaceCylinder_comp_coneSpaceMap {p : K ⟶ D} (F : D ⟶ S) (f : Z ⟶ coneSpace p) :
    coneSpaceCylinder (f ≫ coneSpaceMap F p) = coneSpaceCylinder f ≫ F := by
  have e : (f ≫ coneSpaceMap F p) ≫ pullback.fst _ _ =
      (f ≫ pullback.fst _ _) ≫ (ihom K).map ((ihom Δ[1]).map F) :=
    (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (pullback.lift_fst _ _ _)).trans
      (Category.assoc _ _ _).symm)
  refine (congrArg (fun g => CartesianMonoidalCategory.lift (snd (K ⊗ Z) Δ[1]) (fst (K ⊗ Z) Δ[1]) ≫
    uncurry (uncurry g)) e).trans ?_
  refine (congrArg (CartesianMonoidalCategory.lift (snd (K ⊗ Z) Δ[1]) (fst (K ⊗ Z) Δ[1]) ≫ ·)
    ((congrArg uncurry (uncurry_natural_right _ _)).trans (uncurry_natural_right _ _))).trans ?_
  exact (Category.assoc _ _ _).symm

/-- The cylinder of the image of a cone. -/
private theorem coneCylinder_coneSpaceMap {p : K ⟶ D} (F : D ⟶ S) (c : (coneSpace p) _⦋0⦌) :
    coneCylinder ((coneSpaceMap F p).app _ c) = coneCylinder c ≫ F := by
  rw [coneCylinder, coneCylinder, Category.assoc, ← coneSpaceCylinder_comp_coneSpaceMap,
    SSet.yonedaEquiv_symm_comp]

/-- The parameter moved to the first factor. -/
noncomputable abbrev parameterFirst (L K W : SSet.{u}) : K ⊗ (L ⊗ W) ⟶ L ⊗ (K ⊗ W) :=
  CartesianMonoidalCategory.lift (snd _ _ ≫ fst _ _)
    (CartesianMonoidalCategory.lift (fst _ _) (snd _ _ ≫ snd _ _))

/-- The parameter moved to the first factor of a cylinder. -/
noncomputable abbrev cylinderParameterFirst (L K W : SSet.{u}) :
    (K ⊗ (L ⊗ W)) ⊗ Δ[1] ⟶ L ⊗ ((K ⊗ W) ⊗ Δ[1]) :=
  CartesianMonoidalCategory.lift (fst _ _ ≫ snd _ _ ≫ fst _ _)
    (CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _ ≫ snd _ _))
      (snd _ _))

/-- The parameter of a cylinder moved back. -/
noncomputable abbrev cylinderParameterBack (L K W : SSet.{u}) :
    L ⊗ ((K ⊗ W) ⊗ Δ[1]) ⟶ (K ⊗ (L ⊗ W)) ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (snd _ _ ≫ fst _ _ ≫ fst _ _)
      (CartesianMonoidalCategory.lift (fst _ _) (snd _ _ ≫ fst _ _ ≫ snd _ _)))
    (snd _ _ ≫ snd _ _)

variable {L : SSet.{u}} {q : L ⟶ S}

/-- A family of objects under `o` parametrised by `L`, as a map to the slice under the constant
diagram at `o`. -/
noncomputable def toConstSlice (hq : q = SSet.const o) (ψ : L ⊗ W ⟶ underObjects F o) (g : W ⟶ D)
    (hψ : ψ ≫ underObjects.base F o = snd L W ≫ g) : W ⟶ altSlice q :=
  altSlice.lift (underObjects.homotopy ψ) (g ≫ F)
    (by rw [(underObjects.homotopy_ends ψ).1, hq, comp_const])
    (by rw [(underObjects.homotopy_ends ψ).2, hψ, Category.assoc])

/-- The family lies over the image of its objects. -/
theorem toConstSlice_forget (hq : q = SSet.const o) (ψ : L ⊗ W ⟶ underObjects F o) (g : W ⟶ D)
    (hψ : ψ ≫ underObjects.base F o = snd L W ≫ g) :
    toConstSlice hq ψ g hψ ≫ altSlice.forget q = g ≫ F :=
  altSlice.lift_forget' _ _ _ _

/-- Restriction of a family. -/
theorem comp_toConstSlice (hq : q = SSet.const o) (i : W' ⟶ W) (ψ : L ⊗ W ⟶ underObjects F o)
    (g : W ⟶ D) (hψ : ψ ≫ underObjects.base F o = snd L W ≫ g) :
    i ≫ toConstSlice hq ψ g hψ = toConstSlice hq (L ◁ i ≫ ψ) (i ≫ g)
      (by rw [Category.assoc, hψ, whiskerLeft_snd_assoc]) := by
  rw [toConstSlice, altSlice.comp_lift]
  unfold toConstSlice
  congr 1

/-- Families with equal images in the slice are equal. -/
theorem eq_of_toConstSlice_eq (hq : q = SSet.const o) {ψ ψ' : L ⊗ W ⟶ underObjects F o}
    {g : W ⟶ D} {hψ : ψ ≫ underObjects.base F o = snd L W ≫ g}
    {hψ' : ψ' ≫ underObjects.base F o = snd L W ≫ g}
    (h : toConstSlice hq ψ g hψ = toConstSlice hq ψ' g hψ') : ψ = ψ' :=
  underObjects.hom_ext (hψ.trans hψ'.symm) (altSlice.eq_of_lift_eq h).1

/-- Every map to the slice over the image of `g` is such a family. -/
theorem exists_toConstSlice_eq (hq : q = SSet.const o) (Φ : W ⟶ altSlice q) (g : W ⟶ D)
    (hΦ : Φ ≫ altSlice.forget q = g ≫ F) :
    ∃ (ψ : L ⊗ W ⟶ underObjects F o) (hψ : ψ ≫ underObjects.base F o = snd L W ≫ g),
      toConstSlice hq ψ g hψ = Φ := by
  obtain ⟨G, v, h₀, h₁, rfl⟩ := altSlice.exists_lift_eq Φ
  rw [altSlice.lift_forget'] at hΦ
  subst hΦ
  refine ⟨underObjects.mk (snd L W ≫ g) G (by rw [h₀, hq, comp_const])
    (by rw [h₁, Category.assoc]), underObjects.mk_base _ _ _ _, ?_⟩
  unfold toConstSlice
  congr 1
  exact underObjects.homotopy_mk _ _ _ _

/-- **A functor whose elements lift a cone carries it to a limit cone.**  If the lifts of a cone
`c` to `o / F` extend from simplicial subsets and every object of `S` is the colimit of a constant
diagram at `o`, the image of `c` under `F` is a limit cone. -/
theorem isLimitCone_coneSpaceMap_of_liftsCone [Quasicategory S]
    (hgen : ∀ x : S _⦋0⦌, ∃ (L : SSet.{u}) (h : L ⊗ Δ[1] ⟶ S),
      ι₀ ≫ h = SSet.const o ∧ IsColimitCocone h x)
    {p : K ⟶ D} {c : (coneSpace p) _⦋0⦌}
    (hlift : ∀ {B : SSet.{u}} (A : B.Subcomplex), LiftsCone (underObjects.base F o) c A) :
    IsLimitCone ((coneSpaceMap F p).app _ c) := by
  let c' := (coneSpaceMap F p).app _ c
  intro w
  rw [trivialFibrations_toUnit_iff_boundary]
  intro n s
  -- the maps of cones on the boundary, as a family of cones on the cylinder
  let sw : ∀ Z : SSet.{u}, Z ⊗ Δ[1] ⟶ Δ[1] ⊗ Z := fun Z =>
    CartesianMonoidalCategory.lift (snd _ _) (fst _ _)
  have hsw₀ : ∀ Z : SSet.{u}, ι₀ ≫ sw Z = CartesianMonoidalCategory.lift
      (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Z) := fun Z => by ext d z <;> rfl
  have hsw₁ : ∀ Z : SSet.{u}, ι₁ ≫ sw Z = CartesianMonoidalCategory.lift
      (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Z) := fun Z => by ext d z <;> rfl
  let Γ : (∂Δ[n] : SSet.{u}) ⊗ Δ[1] ⟶ coneSpace (p ≫ F) := sw _ ≫ homSpaceCylinder s
  have hΓ₀ : ι₀ ≫ Γ = SSet.const w := by
    rw [reassoc_of% hsw₀, lift_const_zero_homSpaceCylinder]
  have hΓ₁ : ι₁ ≫ Γ = SSet.const c' := by
    rw [reassoc_of% hsw₁, lift_const_one_homSpaceCylinder]
  -- the colimit cocone whose apex is the apex of `w`
  obtain ⟨L, h, hh₀, hh₁, hT⟩ := hgen (coneApex w)
  let q : L ⟶ S := ι₀ ≫ h
  let T : (altSlice q) _⦋0⦌ := altSlice.coconeVertex h (coneApex w) hh₁
  have hTf : (altSlice.forget q).app _ T = coneApex w :=
    SSet.yonedaEquiv_const (coneApex w)
  have hf : leftFibrations (altSlice.forget q) := altSlice.leftFibrations_forget q
  let bot : ∀ {W V : SSet.{u}}, ((⊥ : W.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ V :=
    fun {_ _} => fst _ _ ≫ Subcomplex.isInitialBot.to _
  have hbot : ∀ {W V : SSet.{u}} (a b : ((⊥ : W.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ V), a = b :=
    fun a b => by
      rw [← cylinderOf_pathsOf a, ← cylinderOf_pathsOf b]
      exact congrArg cylinderOf (Subcomplex.isInitialBot.hom_ext _ _)
  have hbot' : ∀ {W V : SSet.{u}}
      (a b : (((⊥ : W.Subcomplex) : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ V), a = b :=
    fun a b => by
      rw [← cylinderOf_pathsOf a, ← cylinderOf_pathsOf b]
      exact congrArg cylinderOf (hbot _ _)
  let A : (Δ[n] : SSet.{u}).Subcomplex := ∂Δ[n]
  -- lifts to the slice of the cone `w`, of the apexes and of the diagram
  obtain ⟨e, hef, -, he₀⟩ := hf.exists_homotopy_lift (⊥ : K.Subcomplex).ι (coneCylinder w) bot
    (SSet.const T) (hbot _ _) (by rw [const_comp, hTf, ι₀_coneCylinder])
    (Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨aA, haAf, -, haA₀⟩ := hf.exists_homotopy_lift
    (⊥ : (A : SSet.{u}).Subcomplex).ι (Γ ≫ pullback.snd _ _) bot (SSet.const T) (hbot _ _)
    (by rw [const_comp, hTf, reassoc_of% hΓ₀]; exact (const_comp _ _).symm)
    (Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨E, hEf, -, hE₀⟩ := hf.exists_homotopy_lift (⊥ : (K ⊗ Δ[n]).Subcomplex).ι
    (fst _ _ ≫ fst K Δ[n] ≫ p ≫ F) bot (fst K Δ[n] ≫ ι₁ ≫ e) (hbot _ _)
    (by rw [Category.assoc, Category.assoc, hef, ι₁_coneCylinder, ι₀_fst_assoc])
    (Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨Q, hQf, hQs₀, hQs₁, hQ₀, -⟩ := hf.exists_lift_square
    (⊥ : (K ⊗ (A : SSet.{u})).Subcomplex)
    (squareToFamily K (A : SSet.{u}) ≫ coneSpaceCylinder Γ) (fst _ _ ≫ bot)
    (snd K _ ▷ Δ[1] ≫ aA) ((K ◁ A.ι) ▷ Δ[1] ≫ E) (fst K _ ▷ Δ[1] ≫ e) (hbot' _ _)
    (by
      rw [Category.assoc, haAf, ι₀_whiskerRight_squareToFamily_assoc, ι₀_coneSpaceCylinder,
        ← Category.assoc _ (snd K ((A : SSet.{u}) ⊗ Δ[1]))]
      congr 1)
    (by
      rw [Category.assoc, hEf, ι₁_whiskerRight_squareToFamily_assoc, ι₁_coneSpaceCylinder]
      simp only [← Category.assoc]
      congr 1)
    (by rw [Category.assoc, hef, ι₀_squareToFamily_assoc, ← coneSpaceCylinder_comp, hΓ₀,
      coneSpaceCylinder_const])
    (hbot _ _) (hbot _ _) (hbot _ _)
    (by rw [ι₀_comp_assoc, haA₀, comp_const, ι₀_comp_assoc, he₀, comp_const])
    (by rw [ι₀_comp_assoc, hE₀, whiskerLeft_fst_assoc, ι₁_comp_assoc])
  -- at the end of the limit cone these are families of objects under `o`
  have ha₁ : (ι₁ ≫ aA) ≫ altSlice.forget q = SSet.const (coneApex c) ≫ F := by
    rw [Category.assoc, haAf, reassoc_of% hΓ₁, const_comp]
    exact (congrArg SSet.const (coneApex_coneSpaceMap F p c)).trans (const_comp _ _).symm
  have hL₁ : (ι₁ ≫ Q) ≫ altSlice.forget q = (fst K _ ▷ Δ[1] ≫ coneCylinder c) ≫ F := by
    rw [Category.assoc, hQf, ι₁_squareToFamily_assoc, ← coneSpaceCylinder_comp, hΓ₁,
      coneSpaceCylinder_const, coneCylinder_coneSpaceMap, Category.assoc]
  have ht₁ : (ι₁ ≫ E) ≫ altSlice.forget q = (fst K Δ[n] ≫ p) ≫ F := by
    rw [Category.assoc, hEf, ι₁_fst_assoc, Category.assoc]
  obtain ⟨ψa, hψa, hΦa⟩ := exists_toConstSlice_eq hh₀ (ι₁ ≫ aA) _ ha₁
  obtain ⟨ψL, hψL, hΦL⟩ := exists_toConstSlice_eq hh₀ (ι₁ ≫ Q) _ hL₁
  obtain ⟨ψt, hψt, hΦt⟩ := exists_toConstSlice_eq hh₀ (ι₁ ≫ E) _ ht₁
  have hLψ₀ : L ◁ ι₀ ≫ ψL = L ◁ snd K _ ≫ ψa := by
    refine eq_of_toConstSlice_eq hh₀ (g := SSet.const (coneApex c))
      (hψ := by
        rw [Category.assoc, hψL, whiskerLeft_snd_assoc, ι₀_comp_assoc, ι₀_coneCylinder,
          comp_const, comp_const])
      (hψ' := by rw [Category.assoc, hψa, whiskerLeft_snd_assoc, comp_const, comp_const]) ?_
    have e₁ := comp_toConstSlice hh₀ ι₀ ψL _ hψL
    have e₂ := comp_toConstSlice hh₀ (snd K (A : SSet.{u})) ψa _ hψa
    rw [hΦL] at e₁
    rw [hΦa] at e₂
    simp only [ι₀_comp_assoc, ι₀_coneCylinder, comp_const] at e₁ e₂
    rw [← e₁, ← e₂, ← ι₁_comp_assoc, ← ι₁_comp_assoc (snd K _), hQs₀]
  have hLψ₁ : L ◁ ι₁ ≫ ψL = L ◁ (K ◁ A.ι) ≫ ψt := by
    refine eq_of_toConstSlice_eq hh₀ (g := fst K _ ≫ p)
      (hψ := by
        rw [Category.assoc, hψL, whiskerLeft_snd_assoc, ι₁_comp_assoc, ι₁_coneCylinder])
      (hψ' := by
        rw [Category.assoc, hψt, whiskerLeft_snd_assoc, whiskerLeft_fst_assoc]) ?_
    have e₁ := comp_toConstSlice hh₀ ι₁ ψL _ hψL
    have e₂ := comp_toConstSlice hh₀ (K ◁ A.ι) ψt _ hψt
    rw [hΦL] at e₁
    rw [hΦt] at e₂
    simp only [ι₁_comp_assoc, ι₁_coneCylinder, whiskerLeft_fst_assoc] at e₁ e₂
    rw [← e₁, ← e₂, ← ι₁_comp_assoc, ← ι₁_comp_assoc (K ◁ A.ι), hQs₁]
  let A' : (L ⊗ Δ[n]).Subcomplex := A.preimage (snd L Δ[n])
  let r : (A' : SSet.{u}) ⟶ L ⊗ (A : SSet.{u}) :=
    CartesianMonoidalCategory.lift (A'.ι ≫ fst _ _) (Subcomplex.lift (A'.ι ≫ snd _ _) (by
      rintro d _ ⟨z, rfl⟩
      exact z.2))
  let r' : L ⊗ (A : SSet.{u}) ⟶ (A' : SSet.{u}) := Subcomplex.lift (L ◁ A.ι) (by
    rintro d _ ⟨z, rfl⟩
    exact z.2.2)
  have hr' : r' ≫ r = 𝟙 _ := by ext d z <;> rfl
  -- which extend, as lifts of a limit cone do
  obtain ⟨a', L', ha'A, ha'π, hL'A, hL'π, hL'₀, hL'₁⟩ :=
    hlift A' (r ≫ ψa)
      ((K ◁ r) ▷ Δ[1] ≫ cylinderParameterFirst L K _ ≫ ψL) (parameterFirst L K _ ≫ ψt)
      (by rw [Category.assoc, hψa, comp_const, comp_const])
      (by
        rw [Category.assoc, Category.assoc, hψL]
        simp only [← Category.assoc]
        congr 1)
      (by
        rw [ι₀_comp_assoc, ← Category.assoc ι₀, show ι₀ ≫ cylinderParameterFirst L K (A : SSet.{u}) =
            parameterFirst L K _ ≫ L ◁ ι₀ from by ext d ⟨k, l, z⟩ <;> rfl,
          Category.assoc, hLψ₀]
        simp only [← Category.assoc]
        congr 1)
      (by
        rw [ι₁_comp_assoc, ← Category.assoc ι₁, show ι₁ ≫ cylinderParameterFirst L K (A : SSet.{u}) =
            parameterFirst L K _ ≫ L ◁ ι₁ from by ext d ⟨k, l, z⟩ <;> rfl,
          Category.assoc, hLψ₁]
        simp only [← Category.assoc]
        congr 1)
      (by rw [Category.assoc, hψt, lift_snd_assoc, lift_fst_assoc])
  have ha'F : a' ≫ underObjects.base F o =
      snd L Δ[n] ≫ (SSet.const (coneApex c) : (Δ[n] : SSet.{u}) ⟶ D) := by rw [ha'π, comp_const]
  have hL'F : (cylinderParameterBack L K Δ[n] ≫ L') ≫ underObjects.base F o =
      snd L _ ≫ fst K Δ[n] ▷ Δ[1] ≫ coneCylinder c := by
    rw [Category.assoc, hL'π]
    simp only [← Category.assoc]
    congr 1
  let a₁ := toConstSlice hh₀ a' _ ha'F
  let L₁ := toConstSlice hh₀ _ _ hL'F
  have ha₁A : A.ι ≫ a₁ = ι₁ ≫ aA := by
    rw [comp_toConstSlice, ← hΦa]
    congr 1
    rw [← Subcomplex.lift_ι (L ◁ A.ι) (by rintro d _ ⟨z, rfl⟩; exact z.2.2 :
        Subcomplex.range (L ◁ A.ι) ≤ A'), Category.assoc, ha'A, ← Category.assoc, hr',
      Category.id_comp]
  have hL₁A : (K ◁ A.ι) ▷ Δ[1] ≫ L₁ = ι₁ ≫ Q := by
    rw [comp_toConstSlice, ← hΦL]
    congr 1
    · rw [← Category.assoc (L ◁ ((K ◁ A.ι) ▷ Δ[1])),
        show L ◁ ((K ◁ A.ι) ▷ Δ[1]) ≫ cylinderParameterBack L K Δ[n] =
          cylinderParameterBack L K (A : SSet.{u}) ≫ (K ◁ r') ▷ Δ[1] ≫ (K ◁ A'.ι) ▷ Δ[1] from by
            ext d ⟨l, ⟨k, z⟩, t⟩ <;> rfl, Category.assoc, Category.assoc, hL'A,
        ← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp, hr',
        MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp,
        ← Category.assoc, show cylinderParameterBack L K (A : SSet.{u}) ≫
          cylinderParameterFirst L K _ = 𝟙 _ from by ext d ⟨l, ⟨k, z⟩, t⟩ <;> rfl,
        Category.id_comp]
  have hL₁₀ : ι₀ ≫ L₁ = snd K Δ[n] ≫ a₁ := by
    rw [comp_toConstSlice, comp_toConstSlice]
    congr 1
    · rw [← Category.assoc (L ◁ ι₀), show L ◁ ι₀ ≫ cylinderParameterBack L K Δ[n] =
          CartesianMonoidalCategory.lift (snd _ _ ≫ fst _ _)
            (CartesianMonoidalCategory.lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫ ι₀ from by
        ext d ⟨l, k, z⟩ <;> rfl, Category.assoc, hL'₀, lift_snd_assoc]
      rfl
    · rw [ι₀_comp_assoc, ι₀_coneCylinder, comp_const, comp_const]
  have hL₁₁ : ι₁ ≫ L₁ = ι₁ ≫ E := by
    rw [comp_toConstSlice, ← hΦt]
    congr 1
    · rw [← Category.assoc (L ◁ ι₁), show L ◁ ι₁ ≫ cylinderParameterBack L K Δ[n] =
          CartesianMonoidalCategory.lift (snd _ _ ≫ fst _ _)
            (CartesianMonoidalCategory.lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫ ι₁ from by
        ext d ⟨l, k, z⟩ <;> rfl, Category.assoc, hL'₁, ← Category.assoc]
      refine (congrArg (· ≫ ψt) ?_).trans (Category.id_comp ψt)
      ext d ⟨l, k, z⟩ <;> rfl
    · rw [ι₁_comp_assoc, ι₁_coneCylinder]
  -- the colimit cocone extends the rest
  obtain ⟨a, ha₀, ha₁', haA⟩ := hT.exists_extension_ends (S := A) aA (SSet.const T) a₁
    (by rw [haA₀, comp_const]) ha₁A.symm fun m b _ => const_app_zero T _
  let V : (K ⊗ Δ[n]).Subcomplex := A.preimage (snd K Δ[n])
  let t : (V : SSet.{u}) ⟶ K ⊗ (A : SSet.{u}) :=
    CartesianMonoidalCategory.lift (V.ι ≫ fst _ _) (Subcomplex.lift (V.ι ≫ snd _ _) (by
      rintro d _ ⟨z, rfl⟩
      exact z.2))
  have hVt : t ≫ K ◁ A.ι = V.ι := by ext d z <;> rfl
  obtain ⟨R, hRs₀, hRs₁, hR₀, hR₁, hRV⟩ := hT.exists_extension_square (S := V)
    ((t ▷ Δ[1]) ▷ Δ[1] ≫ Q) (snd K Δ[n] ▷ Δ[1] ≫ a) E (fst K Δ[n] ▷ Δ[1] ≫ e) L₁
    (by
      rw [← comp_whiskerRight_assoc, ι₀_comp, comp_whiskerRight_assoc, hQs₀, ← haA,
        ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← hVt]
      simp only [Category.assoc, whiskerLeft_snd])
    (by
      rw [← comp_whiskerRight_assoc, ι₁_comp, comp_whiskerRight_assoc, hQs₁,
        ← comp_whiskerRight_assoc, hVt])
    (by
      rw [ι₀_comp_assoc, hQ₀, ← hVt, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
        Category.assoc, whiskerLeft_fst])
    (by rw [ι₁_comp_assoc, ← hL₁A, ← comp_whiskerRight_assoc, hVt])
    (by rw [ι₀_comp_assoc, ha₀, comp_const, ι₀_comp_assoc, he₀, comp_const])
    (by rw [hE₀, ι₁_comp_assoc])
    (by rw [ι₁_comp_assoc, ha₁', hL₁₀])
    hL₁₁.symm
    fun m b _ => by
      rw [ι₀_comp_assoc, he₀, comp_const]
      exact const_app_zero T _
  -- its image is the extension of the maps of cones
  obtain ⟨J, hJ, hJv⟩ := exists_coneSpaceCylinder_eq (p := p ≫ F)
    (familyToSquare K Δ[n] ≫ R ≫ altSlice.forget q) (a ≫ altSlice.forget q)
    (by
      rw [ι₀_familyToSquare_assoc, reassoc_of% hRs₀, ← Category.assoc _ (snd K _ ▷ Δ[1])]
      congr 1)
    (by
      rw [ι₁_familyToSquare_assoc, reassoc_of% hRs₁, hEf]
      simp only [← Category.assoc]
      congr 1)
  have hJ₀ : ι₀ ≫ J = SSet.const w := by
    refine coneSpace_hom_ext ?_ ?_
    · rw [coneSpaceCylinder_comp, hJ, whiskerLeft_ι₀_familyToSquare_assoc, reassoc_of% hR₀, hef,
        coneSpaceCylinder_const]
    · rw [Category.assoc, hJv, reassoc_of% ha₀, const_comp, hTf]
      exact (const_comp _ _).symm
  have hJ₁ : ι₁ ≫ J = SSet.const c' := by
    refine coneSpace_hom_ext ?_ ?_
    · rw [coneSpaceCylinder_comp, hJ, whiskerLeft_ι₁_familyToSquare_assoc, reassoc_of% hR₁,
        toConstSlice_forget, coneSpaceCylinder_const, coneCylinder_coneSpaceMap, Category.assoc]
    · rw [Category.assoc, hJv, reassoc_of% ha₁', toConstSlice_forget, const_comp]
      refine Eq.trans ?_ (const_comp _ _).symm
      exact congrArg SSet.const (coneApex_coneSpaceMap F p c).symm
  have hJA : A.ι ▷ Δ[1] ≫ J = Γ := by
    refine coneSpace_hom_ext ?_ ?_
    · rw [coneSpaceCylinder_comp, hJ, ← Category.assoc ((K ◁ (A.ι ▷ Δ[1])) ▷ Δ[1]),
        show (K ◁ (A.ι ▷ Δ[1])) ▷ Δ[1] ≫ familyToSquare K Δ[n] =
          familyToSquare K (A : SSet.{u}) ≫ ((K ◁ A.ι) ▷ Δ[1]) ▷ Δ[1] from by
            ext d ⟨⟨k, z, i⟩, t⟩ <;> rfl,
        Category.assoc, ← Subcomplex.lift_ι (K ◁ A.ι) (by rintro d _ ⟨z, rfl⟩; exact z.2.2 :
          Subcomplex.range (K ◁ A.ι) ≤ V), comp_whiskerRight, comp_whiskerRight,
        Category.assoc, reassoc_of% hRV, ← comp_whiskerRight_assoc, ← comp_whiskerRight,
        show Subcomplex.lift (K ◁ A.ι) (by rintro d _ ⟨z, rfl⟩; exact z.2.2 :
          Subcomplex.range (K ◁ A.ι) ≤ V) ≫ t = 𝟙 _ from by ext d z <;> rfl,
        id_whiskerRight, id_whiskerRight, Category.id_comp, hQf, ← Category.assoc,
        show familyToSquare K (A : SSet.{u}) ≫ squareToFamily K _ = 𝟙 _ from by
          ext d ⟨⟨k, z, i⟩, t⟩ <;> rfl, Category.id_comp]
    · rw [Category.assoc, hJv, reassoc_of% haA, haAf]
  let ws : ∀ Z : SSet.{u}, Δ[1] ⊗ Z ⟶ Z ⊗ Δ[1] := fun Z =>
    CartesianMonoidalCategory.lift (snd _ _) (fst _ _)
  obtain ⟨d, hd⟩ := exists_homSpaceCylinder_eq (x := w) (y := c') (ws Δ[n] ≫ J)
    (by
      rw [← hJ₀, ← Category.assoc]
      congr 1)
    (by
      rw [← hJ₁, ← Category.assoc]
      congr 1)
  refine ⟨d, homSpaceCylinder_injective ?_⟩
  rw [homSpaceCylinder_comp, hd]
  calc Δ[1] ◁ A.ι ≫ ws Δ[n] ≫ J = ws (A : SSet.{u}) ≫ A.ι ▷ Δ[1] ≫ J := by
        rw [← Category.assoc, ← Category.assoc]
        congr 1
    _ = ws (A : SSet.{u}) ≫ sw _ ≫ homSpaceCylinder s := by rw [hJA]
    _ = homSpaceCylinder s := by
        rw [← Category.assoc, lift_snd_fst_comp_lift_snd_fst_eq_id, Category.id_comp]

/-- **A functor with an initial element preserves limits.**  If `o / F` has a strongly initial
vertex and every object of `S` is the colimit of a constant diagram at `o`, the image of a limit
cone under `F` is a limit cone. -/
theorem isLimitCone_coneSpaceMap_of_isStronglyInitial [Quasicategory D] [Quasicategory S]
    {u : (underObjects F o) _⦋0⦌} (hu : IsStronglyInitial u)
    (hgen : ∀ x : S _⦋0⦌, ∃ (L : SSet.{u}) (h : L ⊗ Δ[1] ⟶ S),
      ι₀ ≫ h = SSet.const o ∧ IsColimitCocone h x)
    {p : K ⟶ D} {c : (coneSpace p) _⦋0⦌} (hc : IsLimitCone c) :
    IsLimitCone ((coneSpaceMap F p).app _ c) := by
  have := quasicategory_coneSpace p
  exact isLimitCone_coneSpaceMap_of_liftsCone hgen fun A =>
    exists_lift_cone (underObjects.leftFibrations_base F o) hu
      ((isStronglyFinal_iff_isHomTerminal c).2 hc) A

end InfinityCat
