import Canon.Lemmas.FurtherTheory.OblomkovRozansky.StrictRetract
import Canon.MatrixFactorization.Equivariant.Pullback
import Canon.MatrixFactorization.Equivariant.Push
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# The derived quotient is right adjoint to the pullback

Along a projection that forgets a copy of the Borel subgroup, the vectors of a factorization map to
the derived quotient of its pullback as constants along the fibre, and the forms of a derived
quotient, evaluated on the source, map its pullback to the factorization.  These are the unit and
the counit of an adjunction, also up to homotopy.

## Main results

* `FurtherTheory.pullbackPushAdjunction`: the adjunction.
* `FurtherTheory.pullbackHomotopyPushAdjunction`: the same on the homotopy categories.
-/

noncomputable section

open CategoryTheory MatrixFactorization

namespace FurtherTheory

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
  {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ} (P : BorelSpace.Projection S' S)

section Constants

variable {W : Type} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (EquivGroup G n ℓ) W)

/-- A vector as a constant form of degree zero on the fibre. -/
def fibreConstant : W →ₗ[ℂ] P.fibreModule (P.toMorphism.pullRep ρ) where
  toFun v := ⟨fun V _ => if V = ∅ then v else 0, fun _ => const_mem_regularMaps _,
    fun c => funext fun V => funext fun y => by
      have e : P.toMorphism.pullRep ρ (strongIncl G n (ℓ + 1) (copyTorus G P.copy c)) = 1 :=
        (congrArg ρ (restrictHom_copyTorus P.copy c)).trans (map_one ρ)
      rw [BorelSpace.Projection.torusAction, e]
      by_cases h : V = ∅ <;> simp [h]⟩
  map_add' v w := Subtype.ext (funext fun V => funext fun _ => by
    show (if V = ∅ then v + w else 0) = (if V = ∅ then v else 0) + if V = ∅ then w else 0
    by_cases h : V = ∅ <;> simp [h])
  map_smul' c v := Subtype.ext (funext fun V => funext fun _ => by
    show (if V = ∅ then c • v else 0) = c • if V = ∅ then v else 0
    by_cases h : V = ∅ <;> simp [h])

/-- A form on the target is pulled back to the source by constants along the fibre. -/
theorem flattenFibre_fibreConstant (m : Finset (Root n ℓ) → S.Point → W) :
    P.flattenFibre (P.toMorphism.pullRep ρ) (fun U x => fibreConstant P ρ (m U x)) =
      P.toMorphism.comap m := by
  funext T z
  obtain ⟨U, V, rfl⟩ : ∃ U V, Root.join P.copy U V = T := ⟨_, _, Root.join_parts P.copy T⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := P.equiv.symm.surjective z
  rw [P.flatten_apply_join]
  by_cases hV : V = ∅
  · subst hV
    have hj : Root.join P.copy U (∅ : Finset (Root n 1)) =
        U.map (Root.mapCopy P.toMorphism.copies) := by
      rw [Root.join, Finset.map_empty, Finset.union_empty]
      rfl
    have hs : Root.joinSign P.copy U (∅ : Finset (Root n 1)) = 1 := by
      simp [Root.joinSign]
    rw [hj, BorelSpace.Morphism.comap, Forms.comap_apply_map, hs, one_smul]
    exact congrArg (m U) (congrArg Prod.fst (P.equiv.apply_symm_apply (x, y))).symm
  · rw [BorelSpace.Morphism.comap, Forms.comap_apply_of_forall_ne]
    · exact (congrArg _ (if_neg hV)).trans (smul_zero _)
    · intro U' h
      obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 hV
      have hm := (Root.inner_mem_join P.copy (U := U)).2 hb
      rw [h] at hm
      obtain ⟨a, -, ha⟩ := Finset.mem_map.1 hm
      exact Root.outer_ne_inner P.copy a b ha

theorem fibreRep_fibreConstant (h : EquivGroup G n ℓ) (v : W) :
    P.fibreRep (P.toMorphism.pullRep ρ) h (fibreConstant P ρ v) = fibreConstant P ρ (ρ h v) :=
  Subtype.ext (funext fun V => funext fun y => by
    show ((h.2.2.2 : ℂ)⁻¹ ^ V.card) •
      ρ (restrictHom G n (Fin.succAboveOrderEmb P.copy) (extendHom G n P.copy h))
        (if V = ∅ then v else 0) = if V = ∅ then ρ h v else 0
    rw [restrictHom_extendHom]
    by_cases h : V = ∅ <;> simp [h])

variable (σ : W →ₗ[ℂ] W)
  (hσ : ∀ h w, σ (P.toMorphism.pullRep ρ h w) = P.toMorphism.pullRep ρ h (σ w))

theorem fibreSign_fibreConstant (v : W) :
    P.fibreSign (P.toMorphism.pullRep ρ) σ hσ (fibreConstant P ρ v) = fibreConstant P ρ (σ v) :=
  Subtype.ext (funext fun V => funext fun y => by
    show (-1 : ℂ) ^ V.card • σ (if V = ∅ then v else 0) = if V = ∅ then σ v else 0
    by_cases h : V = ∅ <;> simp [h])

theorem isHomogeneous_fibreConstant :
    S.IsHomogeneous ρ σ (P.fibreRep (P.toMorphism.pullRep ρ))
      (P.fibreSign (P.toMorphism.pullRep ρ) σ hσ) 0 (Forms.single ∅ fun _ => fibreConstant P ρ) :=
  BorelSpace.isHomogeneous_single_empty (fun _ => const_mem_regularMaps _)
    (fun _ v => by simpa using fibreSign_fibreConstant P ρ σ hσ v)
    fun s _ v => by rw [fibreRep_fibreConstant, zpow_zero, one_smul]

theorem flattenFibre_act_fibreConstant (hσσ : ∀ w, σ (σ w) = w)
    (m : Finset (Root n ℓ) → S.Point → W) :
    P.flattenFibre (P.toMorphism.pullRep ρ)
      (S.act σ (P.fibreSign (P.toMorphism.pullRep ρ) σ hσ)
        (Forms.single ∅ fun _ => fibreConstant P ρ) m) = P.toMorphism.comap m := by
  rw [← flattenFibre_fibreConstant P ρ m,
    BorelSpace.act_single_empty_of_even hσσ fun _ => fibreSign_fibreConstant P ρ σ hσ]

end Constants

section Evaluation

variable {W : Type} [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ (EquivGroup G n (ℓ + 1)) W) (σ : W →ₗ[ℂ] W)
  (hσ : ∀ h w, σ (ρ h w) = ρ h (σ w))

/-- The evaluation of the invariant forms on the fibre. -/
def evalField : S'.Field (P.fibreModule ρ) W := fun T z =>
  { toFun := fun w => P.fibreConst ρ w T z
    map_add' := fun v w => by rw [BorelSpace.Projection.fibreConst_add]; rfl
    map_smul' := fun c w => by rw [BorelSpace.Projection.fibreConst_smul]; rfl }

theorem isHomogeneous_evalField :
    S'.IsHomogeneous (P.toMorphism.pullRep (P.fibreRep ρ)) (P.fibreSign ρ σ hσ) ρ σ 0
      (evalField P ρ) where
  regular T w := BorelSpace.Projection.fibreConst_mem w T
  parity T z w := by
    obtain ⟨U, V, rfl⟩ : ∃ U V, Root.join P.copy U V = T := ⟨_, _, Root.join_parts P.copy T⟩
    obtain ⟨⟨x, y⟩, rfl⟩ := P.equiv.symm.surjective z
    show σ (P.fibreConst ρ w _ _) = _ • P.fibreConst ρ (P.fibreSign ρ σ hσ w) _ _
    rw [BorelSpace.Projection.fibreConst_join, BorelSpace.Projection.fibreConst_join]
    by_cases h : U = ∅
    · subst h
      rw [if_pos rfl, if_pos rfl, Root.card_join]
      simp [smul_smul, ← mul_pow]
    · rw [if_neg h, if_neg h, map_zero, smul_zero]
  equivariant s T z w := by
    have hs : s = extendStrong G n P.copy (restrictStrong G n (Fin.succAboveOrderEmb P.copy) s) *
        copyTorus G P.copy (s.2.1 P.copy) := by
      refine Prod.ext (by simp [extendStrong, restrictStrong, copyTorus])
        (Prod.ext (funext fun k => ?_) (by simp [extendStrong, restrictStrong, copyTorus]))
      cases k using Fin.succAboveCases P.copy <;> simp [extendStrong, restrictStrong, copyTorus]
    have e : P.fibreConst ρ (P.toMorphism.pullRep (P.fibreRep ρ) (strongIncl G n (ℓ + 1) s) w) =
        S'.formRep ρ s (P.fibreConst ρ w) := by
      have hr : P.toMorphism.pullRep (P.fibreRep ρ) (strongIncl G n (ℓ + 1) s) =
          P.fibreRep ρ (strongIncl G n ℓ (restrictStrong G n (Fin.succAboveOrderEmb P.copy) s)) :=
        congrArg (P.fibreRep ρ) (restrictHom_strongIncl _ s)
      rw [hr, BorelSpace.Projection.fibreConst_fibreRep]
      conv_rhs => rw [hs]
      conv_lhs => rw [← BorelSpace.Projection.fibreConst_invariant w (s.2.1 P.copy)]
      funext T
      simp only [BorelSpace.formRep, map_mul, Units.val_mul, Module.End.mul_apply, map_smul,
        smul_smul]
    show P.fibreConst ρ (P.toMorphism.pullRep (P.fibreRep ρ) (strongIncl G n (ℓ + 1) s) w) T _ =
      _ • ρ _ (P.fibreConst ρ w T z)
    rw [e]
    simp [BorelSpace.formRep]

theorem act_evalField_const (w : P.fibreModule ρ) :
    S'.act (P.fibreSign ρ σ hσ) σ (evalField P ρ) (Forms.single ∅ fun _ => w) =
      P.fibreConst ρ w :=
  funext fun T => funext fun z => BorelSpace.act_single_const w T z

/-- The evaluation of a form on the target with values in forms on the fibre. -/
theorem act_evalField_comap {m : Finset (Root n ℓ) → S.Point → P.fibreModule ρ}
    (hm : m ∈ S.cochains (P.fibreModule ρ)) (hσσ : ∀ w, σ (σ w) = w) :
    S'.act (P.fibreSign ρ σ hσ) σ (evalField P ρ) (P.toMorphism.comap m) = P.flattenFibre ρ m := by
  refine BorelSpace.cochains_induction (P := fun m => S'.act (P.fibreSign ρ σ hσ) σ (evalField P ρ)
    (P.toMorphism.comap m) = P.flattenFibre ρ m) hm ?_ (fun a b _ _ ea eb => ?_) fun α hα w => ?_
  · have h : P.toMorphism.comap (0 : Finset (Root n ℓ) → S.Point → P.fibreModule ρ) = 0 :=
      map_zero (AddMonoidHom.mk' P.toMorphism.comap (Forms.comap_add P.toMorphism.toFun))
    rw [h, BorelSpace.act_zero]
    exact (map_zero (AddMonoidHom.mk' _ (P.flattenFibre_add ρ))).symm
  · rw [P.flattenFibre_add, ← ea, ← eb, ← BorelSpace.act_add]
    exact congrArg _ (Forms.comap_add _ a b)
  · have h : P.toMorphism.comap (Forms.scalarMul α (Forms.single ∅ fun _ => w)) =
        Forms.scalarMul (P.toMorphism.comap α) (Forms.single ∅ fun _ => w) := by
      rw [← P.toMorphism.comap_single_empty w]
      exact Forms.comap_mul P.toMorphism.toFun (Root.mapCopy_strictMono _) _ _ α _
    rw [h, BorelSpace.act_scalarMul ?_ (isHomogeneous_evalField P ρ σ hσ).parity,
      Forms.parityTwist_zero, act_evalField_const, P.flattenFibre_scalarMul]
    exact fun w => Subtype.ext (funext fun V => funext fun y => by
      simp [hσσ, smul_smul, ← mul_pow])

end Evaluation

variable {F : S.Point → ℂ}

/-- On flattened forms a pushed map acts as the map. -/
theorem flattenFibre_act_push_map
    {X Y : MixedFactorization S' fun z => F (P.toMorphism.toFun z)} (f : X ⟶ Y)
    {m : Finset (Root n ℓ) → S.Point → P.fibreModule X.rep}
    (hm : m ∈ S.cochains (P.fibreModule X.rep)) :
    P.flattenFibre Y.rep
        (S.act (P.push.obj X).sign (P.push.obj Y).sign (P.push.map f).field m) =
      S'.act X.sign Y.sign f.field (P.flattenFibre X.rep m) :=
  BorelSpace.Projection.flatten_act_pushField X.sign_rep Y.sign_rep X.sign_sign
    (P.isFibreOperator_act X.sign_sign f.homogeneous) hm

/-- The constants along the fibre, as a map of factorizations. -/
def pushUnit (X : MixedFactorization S F) :
    X ⟶ P.push.obj (P.toMorphism.pullback.obj X) where
  field := Forms.single ∅ fun _ => fibreConstant P X.rep
  homogeneous := isHomogeneous_fibreConstant P X.rep X.sign (P.toMorphism.pullbackObj X).sign_rep
  comm m hm := P.flattenFibre_injective (P.toMorphism.pullbackObj X).rep <| by
    have hX := (P.toMorphism.pullbackObj X).sign_rep
    have ha := flattenFibre_act_fibreConstant P X.rep X.sign hX X.sign_sign
    refine (ha _).trans (Eq.trans ?_ (P.flatten_total (P.toMorphism.pullbackObj X)
      (BorelSpace.act_mem_cochains
        (isHomogeneous_fibreConstant P X.rep X.sign hX).regular hm)).symm)
    exact (P.toMorphism.comap_totalOp X.rational _ _ hm).symm.trans
      (congrArg (P.toMorphism.pullbackObj X).total (ha m).symm)

/-- The evaluation of the forms of a derived quotient, as a map of factorizations. -/
def pushCounit (Y : MixedFactorization S' fun z => F (P.toMorphism.toFun z)) :
    P.toMorphism.pullback.obj (P.push.obj Y) ⟶ Y where
  field := evalField P Y.rep
  homogeneous := isHomogeneous_evalField P Y.rep Y.sign Y.sign_rep
  comm := by
    let X := P.toMorphism.pullbackObj (P.pushObj Y)
    have he := isHomogeneous_evalField P Y.rep Y.sign Y.sign_rep
    refine EquivariantFactorization.comm_of_const X.rational Y.rational X.sign_sign Y.sign_sign
      he.regular he.parity X.homogeneous.parity Y.homogeneous.parity
      fun (w : P.fibreModule Y.rep) => ?_
    have hw := BorelSpace.const_mem_cochains (S := S) w
    have ht : X.total (Forms.single ∅ fun _ => w) =
        P.toMorphism.comap ((P.pushObj Y).total (Forms.single ∅ fun _ => w)) :=
      (congrArg X.total (P.toMorphism.comap_single_empty w).symm).trans
        (P.toMorphism.comap_totalOp (P.pushObj Y).rational _ _ hw)
    refine (congrArg _ ht).trans ((act_evalField_comap P Y.rep Y.sign Y.sign_rep
      ((P.pushObj Y).total_mem_cochains hw) Y.sign_sign).trans ((P.flatten_total Y hw).trans ?_))
    exact congrArg Y.total (act_evalField_const P Y.rep Y.sign Y.sign_rep w).symm

section Act

variable {T : BorelSpace G R₀ n ℓ} {E : T.Point → ℂ} {X Y Z : MixedFactorization T E}

/-- The action of a map of factorizations on forms. -/
abbrev actMap (f : X ⟶ Y) (m : Finset (Root n ℓ) → T.Point → X.carrier) :
    Finset (Root n ℓ) → T.Point → Y.carrier :=
  T.act X.sign Y.sign f.field m

theorem actMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (m : Finset (Root n ℓ) → T.Point → X.carrier) :
    actMap (f ≫ g) m = actMap g (actMap f m) := by
  rw [actMap, EquivariantFactorization.comp_field, BorelSpace.act_compField Y.sign_sign]

theorem actMap_id (m : Finset (Root n ℓ) → T.Point → X.carrier) : actMap (𝟙 X) m = m := by
  rw [actMap, EquivariantFactorization.id_field, BorelSpace.act_idField X.sign_sign]

theorem actMap_mem_cochains (f : X ⟶ Y) {m : Finset (Root n ℓ) → T.Point → X.carrier}
    (hm : m ∈ T.cochains X.carrier) : actMap f m ∈ T.cochains Y.carrier :=
  BorelSpace.act_mem_cochains f.homogeneous.regular hm

theorem hom_ext_of_const {f g : X ⟶ Y}
    (h : ∀ v, actMap f (Forms.single ∅ fun _ => v) = actMap g (Forms.single ∅ fun _ => v)) :
    f = g :=
  EquivariantFactorization.Hom.ext (BorelSpace.field_ext_of_const h)

end Act

theorem flattenFibre_actMap_pushUnit (X : MixedFactorization S F)
    (m : Finset (Root n ℓ) → S.Point → X.carrier) :
    P.flattenFibre (P.toMorphism.pullbackObj X).rep (actMap (pushUnit P X) m) =
      P.toMorphism.comap m :=
  flattenFibre_act_fibreConstant P X.rep X.sign (P.toMorphism.pullbackObj X).sign_rep X.sign_sign m

theorem actMap_pushCounit_comap (Y : MixedFactorization S' fun z => F (P.toMorphism.toFun z))
    {m : Finset (Root n ℓ) → S.Point → P.fibreModule Y.rep}
    (hm : m ∈ S.cochains (P.fibreModule Y.rep)) :
    actMap (pushCounit P Y) (P.toMorphism.comap m) = P.flattenFibre Y.rep m :=
  act_evalField_comap P Y.rep Y.sign Y.sign_rep hm Y.sign_sign

theorem pushUnit_naturality {X Y : MixedFactorization S F} (f : X ⟶ Y) :
    f ≫ pushUnit P Y = pushUnit P X ≫ P.push.map (P.toMorphism.pullback.map f) := by
  refine hom_ext_of_const fun (v : X.carrier) =>
    P.flattenFibre_injective (P.toMorphism.pullbackObj Y).rep ?_
  have hv := BorelSpace.const_mem_cochains (S := S) v
  refine (congrArg (P.flattenFibre _) (actMap_comp f (pushUnit P Y) _)).trans
    ((flattenFibre_actMap_pushUnit P Y _).trans (Eq.trans ?_ (congrArg (P.flattenFibre _)
      (actMap_comp (pushUnit P X) (P.push.map (P.toMorphism.pullbackMap f)) _)).symm))
  refine Eq.trans ?_ (flattenFibre_act_push_map P (P.toMorphism.pullbackMap f)
    (actMap_mem_cochains (pushUnit P X) hv)).symm
  exact (P.toMorphism.act_comap _ _ _ _).symm.trans
    (congrArg _ (flattenFibre_actMap_pushUnit P X _).symm)

theorem pushCounit_naturality
    {X Y : MixedFactorization S' fun z => F (P.toMorphism.toFun z)} (f : X ⟶ Y) :
    P.toMorphism.pullback.map (P.push.map f) ≫ pushCounit P Y = pushCounit P X ≫ f := by
  refine hom_ext_of_const fun (w : P.fibreModule X.rep) => ?_
  have hw := BorelSpace.const_mem_cochains (S := S) w
  refine (actMap_comp (P.toMorphism.pullbackMap (P.push.map f)) (pushCounit P Y) _).trans
    (Eq.trans ?_ (actMap_comp (pushCounit P X) f _).symm)
  refine (congrArg _ ((congrArg _ (P.toMorphism.comap_single_empty w).symm).trans
    (P.toMorphism.act_comap _ _ _ _))).trans ?_
  refine (actMap_pushCounit_comap P Y (actMap_mem_cochains (P.push.map f) hw)).trans ?_
  exact (flattenFibre_act_push_map P f hw).trans
    (congrArg _ (act_evalField_const P X.rep X.sign X.sign_rep w).symm)

/-- The derived quotient along a projection is right adjoint to the pullback. -/
def pullbackPushAdjunction (F : S.Point → ℂ) : P.toMorphism.pullback (F := F) ⊣ P.push where
  unit := { app := pushUnit P, naturality := fun _ _ => pushUnit_naturality P }
  counit := { app := pushCounit P, naturality := fun _ _ => pushCounit_naturality P }
  left_triangle_components X := by
    refine hom_ext_of_const fun (v : X.carrier) => ?_
    have hv := BorelSpace.const_mem_cochains (S := S) v
    refine (actMap_comp (P.toMorphism.pullbackMap (pushUnit P X))
      (pushCounit P (P.toMorphism.pullbackObj X)) _).trans
      (Eq.trans ?_ (actMap_id (X := P.toMorphism.pullbackObj X) _).symm)
    refine (congrArg _ ((congrArg _ (P.toMorphism.comap_single_empty v).symm).trans
      (P.toMorphism.act_comap _ _ _ _))).trans ?_
    refine (actMap_pushCounit_comap P (P.toMorphism.pullbackObj X)
      (actMap_mem_cochains (pushUnit P X) hv)).trans ?_
    exact (flattenFibre_actMap_pushUnit P X _).trans (P.toMorphism.comap_single_empty v)
  right_triangle_components Y := by
    refine hom_ext_of_const fun (w : P.fibreModule Y.rep) => P.flattenFibre_injective Y.rep ?_
    have hw := BorelSpace.const_mem_cochains (S := S) w
    refine (congrArg (P.flattenFibre _) (actMap_comp (pushUnit P (P.pushObj Y))
      (P.push.map (pushCounit P Y)) _)).trans
      (Eq.trans ?_ (congrArg (P.flattenFibre _) (actMap_id (X := P.pushObj Y) _)).symm)
    refine (flattenFibre_act_push_map P (pushCounit P Y)
      (actMap_mem_cochains (pushUnit P (P.pushObj Y)) hw)).trans ?_
    exact (congrArg _ (flattenFibre_actMap_pushUnit P (P.pushObj Y) _)).trans
      (actMap_pushCounit_comap P Y hw)

section Quotient

open CategoryTheory.Quotient (functor lift natTransLift)

variable {C D : Type*} [Category C] [Category D] {r : HomRel C} {s : HomRel D} {L : C ⥤ D}
  {R : D ⥤ C}

/-- An adjunction of functors that respect relations on the maps, on the quotient categories. -/
def quotientAdjunction (adj : L ⊣ R)
    (hL : ∀ (x y : C) (f g : x ⟶ y), r f g → (L ⋙ functor s).map f = (L ⋙ functor s).map g)
    (hR : ∀ (x y : D) (f g : x ⟶ y), s f g → (R ⋙ functor r).map f = (R ⋙ functor r).map g) :
    lift r (L ⋙ functor s) hL ⊣ lift s (R ⋙ functor r) hR where
  unit := natTransLift r
    { app := fun X => (functor r).map (adj.unit.app X)
      naturality := fun _ _ f => ((functor r).map_comp _ _).symm.trans
        ((congrArg (functor r).map (adj.unit.naturality f)).trans ((functor r).map_comp _ _)) }
  counit := natTransLift s
    { app := fun X => (functor s).map (adj.counit.app X)
      naturality := fun _ _ f => ((functor s).map_comp _ _).symm.trans
        ((congrArg (functor s).map (adj.counit.naturality f)).trans ((functor s).map_comp _ _)) }
  left_triangle_components X := ((functor s).map_comp _ _).symm.trans
    ((congrArg (functor s).map (adj.left_triangle_components X.as)).trans ((functor s).map_id _))
  right_triangle_components Y := ((functor r).map_comp _ _).symm.trans
    ((congrArg (functor r).map (adj.right_triangle_components Y.as)).trans ((functor r).map_id _))

end Quotient

/-- The derived quotient along a projection is right adjoint to the pullback up to homotopy. -/
def pullbackHomotopyPushAdjunction (F : S.Point → ℂ) :
    P.toMorphism.pullbackHomotopy (F := F) ⊣ P.pushHomotopy :=
  quotientAdjunction (pullbackPushAdjunction P F) _ _

end FurtherTheory
