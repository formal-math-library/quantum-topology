import Canon.FurtherTheory.OblomkovRozansky.Shift
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.EquationKoszul
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.LeadingEquivalence

/-!
# The cone of a map of factorizations

A map of factorizations is an isomorphism up to homotopy exactly if the differential of its cone,
without corrections, has a contraction.

## Main definitions

* `FurtherNotions.OblomkovRozansky.mapCone`: the cone of a map.

## Main results

* `FurtherNotions.OblomkovRozansky.isIso_of_mapCone`: a contraction gives an inverse up to homotopy.
* `FurtherNotions.OblomkovRozansky.exists_contracted_of_isIso`: an inverse up to homotopy gives a
  contraction.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace FurtherTheory
open FurtherTheory.EquivariantSplitting
open FurtherTheory.Equation hiding map_smul

namespace FurtherNotions.OblomkovRozansky

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {X Y : MixedFactorization S F}

/-- The character by which the differentials of a factorization scale. -/
def degreeTwist : TwistCharacter R₀ n ℓ where
  char := (MonoidHom.snd ℂˣ ℂˣ).comp ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _))
  regular := Algebra.subset_adjoin (Or.inr (by simp))
  rootSubgroup_eq_one _ _ := rfl

variable (X) in
/-- The action on the shift of a factorization. -/
abbrev shiftRep : Representation ℂ (EquivGroup G n ℓ) X.carrier :=
  twistRep (degreeTwist (R₀ := R₀)) X.rep

variable (X) in
/-- The shift of a factorization. -/
@[reducible]
def shifted : MixedFactorization S F where
  carrier := X.carrier
  rep := shiftRep X
  rational := isRationalRep_twistRep X.rational
  sign := (-1 : ℂ) ^ 1 • X.sign
  sign_sign w := by simp [X.sign_sign]
  sign_rep h w := by simp [twistRep_apply, X.sign_rep]
  diff := X.diff
  homogeneous := isHomogeneous_pow_smul 1 (X.homogeneous.twist S)
  filtered := by
    obtain ⟨N, Φ, h0, hN, ha, hr, hs, hd⟩ := (X.twist degreeTwist).filtered
    exact ⟨N, Φ, h0, hN, ha, hr, fun k w hw => Submodule.smul_mem _ _ (hs k w hw), hd⟩
  total_total := by
    rw [totalOp_pow_smul]
    exact (X.twist degreeTwist).total_total

/-- The total operator of the shift is that of the factorization. -/
theorem cochainTotal_shifted (m : S.cochains X.carrier) :
    cochainTotal (shifted X) m = cochainTotal X m :=
  Subtype.ext ((congrFun (totalOp_pow_smul 1 _) _).trans
    (EquivariantFactorization.twist_total degreeTwist _))

/-- The sign of the total degree for the parity of the shift is the opposite of that for the
factorization. -/
theorem signC_pow_smul (m : S.cochains X.carrier) :
    signC ((-1 : ℂ) ^ 1 • X.sign) m = -signC X.sign m := by
  rw [pow_one, neg_one_smul, signC_neg]

/-- On cochains with values in the shift the torus acts as on those with values in the
factorization, times its last scaling parameter. -/
theorem weightC_shiftRep (s : StrongGroup G n ℓ) (m : S.cochains X.carrier) :
    weightC (shiftRep X) s m = (s.2.2.2 : ℂ) • weightC X.rep s m :=
  Subtype.ext (funext fun _ => funext fun _ => smul_comm _ (s.2.2.2 : ℂ) _)

/-- The shift of a factorization is a rational representation with the sign of a parity grading. -/
theorem isParityRep_shifted (X : MixedFactorization S F) :
    IsParityRep R₀ (shiftRep X) ((-1 : ℂ) ^ 1 • X.sign) :=
  isParityRep_rep (shifted X)

/-- The sign of the total degree is a map of degree one from the shift. -/
theorem isFormMap_signC : IsFormMap ⊤ 1 (shiftRep X) ((-1 : ℂ) ^ 1 • X.sign) X.rep
    X.sign (signC (S := S) X.sign) where
  map_ext a m := by
    rw [signC_extC, zpow_one]
    module
  map_mul g m := (mulC_signC g m).symm
  map_sign m := by
    rw [signC_pow_smul, map_neg, zpow_one]
    module
  map_weight s _ m := by
    rw [weightC_shiftRep, LinearMap.map_smul, signC_weightC X.sign_rep, zpow_one]

/-- The total operator anticommutes with the sign of the total degree. -/
theorem cochainTotal_signC (m : S.cochains X.carrier) :
    cochainTotal X (signC X.sign m) = -signC X.sign (cochainTotal X m) :=
  totalC_signC (isParityRep_rep X) _ X.homogeneous.parity m

/-- A map, as an operator of degree one on the shift. -/
def coneOperator (f : X ⟶ Y) : S.cochains X.carrier →ₗ[ℂ] S.cochains Y.carrier :=
  cochainMap f ∘ₗ signC X.sign

/-- The operator of a map is linear over the forms and has degree one from the shift of the source
to the target. -/
theorem isFormMap_coneOperator (f : X ⟶ Y) : IsFormMap ⊤ 1 (shiftRep X)
    ((-1 : ℂ) ^ 1 • X.sign) Y.rep Y.sign (coneOperator f) :=
  (isFormMap_cochainMap f).comp isFormMap_signC

/-- The operator of a map anticommutes with the total operators. -/
theorem coneOperator_cochainTotal (f : X ⟶ Y) (m : S.cochains X.carrier) :
    coneOperator f (cochainTotal X m) = -cochainTotal Y (coneOperator f m) := by
  rw [coneOperator, LinearMap.comp_apply, LinearMap.comp_apply, ← cochainMap_cochainTotal,
    cochainTotal_signC, map_neg, neg_neg]

/-- The field of the operator of a map is homogeneous of degree one from the shift of the source to
the target. -/
theorem isHomogeneous_coneOperator (f : X ⟶ Y) :
    S.IsHomogeneous (shiftRep X) ((-1 : ℂ) ^ 1 • X.sign) Y.rep Y.sign 1
      (operatorField (coneOperator f)) :=
  isHomogeneous_of_for (isHomogeneousFor_operatorField (isParityRep_shifted X)
    (isParityRep_rep Y) (isFormMap_coneOperator f)).1

/-- The field of the operator of a map acts on cochains as this operator. -/
theorem act_coneOperator (f : X ⟶ Y) (m : S.cochains X.carrier) :
    S.act ((-1 : ℂ) ^ 1 • X.sign) Y.sign (operatorField (coneOperator f)) m.1 =
      (coneOperator f m).1 :=
  (isHomogeneousFor_operatorField (isParityRep_shifted X) (isParityRep_rep Y)
    (isFormMap_coneOperator f)).2 m

/-- On constants the field of the operator of a map anticommutes with the total operators of the
shift and of the target. -/
theorem act_total_coneOperator (f : X ⟶ Y) (v : X.carrier) :
    S.act ((-1 : ℂ) ^ 1 • X.sign) Y.sign (operatorField (coneOperator f))
        ((shifted X).total (Forms.single ∅ fun _ => v)) +
      Y.total (S.act ((-1 : ℂ) ^ 1 • X.sign) Y.sign (operatorField (coneOperator f))
        (Forms.single ∅ fun _ => v)) = 0 := by
  have h₁ : (shifted X).total (Forms.single ∅ fun _ => v) = (cochainTotal X (constC v)).1 :=
    congrArg Subtype.val (cochainTotal_shifted (constC v))
  have h₂ : coneOperator f (cochainTotal X (constC v)) +
      cochainTotal Y (coneOperator f (constC v)) = 0 := by
    rw [coneOperator_cochainTotal, neg_add_cancel]
  rw [h₁, act_coneOperator]
  exact (congrArg (_ + Y.total ·) (act_coneOperator f (constC v))).trans (congrArg Subtype.val h₂)

/-- The cone of a map of factorizations. -/
def mapCone (f : X ⟶ Y) : MixedFactorization S F :=
  cone (X := shifted X) (operatorField (coneOperator (X := X) f))
    (isHomogeneous_coneOperator (X := X) f) (act_total_coneOperator (X := X) f)

/-- The projection of the cone to the source. -/
def coneFst (f : X ⟶ Y) : (mapCone f).carrier →ₗ[ℂ] X.carrier :=
  LinearMap.fst ℂ X.carrier Y.carrier

/-- The projection of the cone to the target. -/
def coneSnd (f : X ⟶ Y) : (mapCone f).carrier →ₗ[ℂ] Y.carrier :=
  LinearMap.snd ℂ X.carrier Y.carrier

/-- The inclusion of the source in the cone. -/
def coneInl (f : X ⟶ Y) : X.carrier →ₗ[ℂ] (mapCone f).carrier :=
  LinearMap.inl ℂ X.carrier Y.carrier

/-- The inclusion of the target in the cone. -/
def coneInr (f : X ⟶ Y) : Y.carrier →ₗ[ℂ] (mapCone f).carrier :=
  LinearMap.inr ℂ X.carrier Y.carrier

/-- The total operator of the cone is that of the source in the first component, and the operator of
the map plus the total operator of the target in the second one. -/
theorem coe_cochainTotal_mapCone (f : X ⟶ Y) (m : S.cochains (mapCone f).carrier) :
    (cochainTotal (mapCone f) m).1 = fun T z => ((cochainTotal X (valueC (coneFst f) m)).1 T z,
      (coneOperator f (valueC (coneFst f) m) + cochainTotal Y (valueC (coneSnd f) m)).1 T z) := by
  have h := totalOp_coneField (X := shifted X) (isHomogeneous_coneOperator (X := X) f)
    (valueC (coneFst f) m).2 (valueC (coneSnd f) m).2
  refine h.trans (funext fun T => funext fun z => Prod.ext ?_ ?_)
  · exact congrFun₂ (congrArg Subtype.val (cochainTotal_shifted (valueC (coneFst f) m))) T z
  · exact congrArg (· + _) (congrFun₂ (act_coneOperator f (valueC (coneFst f) m)) T z)

/-- The projection of the cone to the source commutes with the total operators. -/
theorem fst_cochainTotal_mapCone (f : X ⟶ Y) (m : S.cochains (mapCone f).carrier) :
    valueC (coneFst f) (cochainTotal (mapCone f) m) = cochainTotal X (valueC (coneFst f) m) :=
  Subtype.ext (funext fun T => funext fun z =>
    congrArg Prod.fst (congrFun₂ (coe_cochainTotal_mapCone f m) T z))

/-- In the target the total operator of the cone is the operator of the map plus the total operator
of the target. -/
theorem snd_cochainTotal_mapCone (f : X ⟶ Y) (m : S.cochains (mapCone f).carrier) :
    valueC (coneSnd f) (cochainTotal (mapCone f) m) =
      coneOperator f (valueC (coneFst f) m) + cochainTotal Y (valueC (coneSnd f) m) :=
  Subtype.ext (funext fun T => funext fun z =>
    congrArg Prod.snd (congrFun₂ (coe_cochainTotal_mapCone f m) T z))

/-- The inclusion of the target in the cone commutes with the total operators. -/
theorem inr_cochainTotal_mapCone (f : X ⟶ Y) (m : S.cochains Y.carrier) :
    cochainTotal (mapCone f) (valueC (coneInr f) m) = valueC (coneInr f) (cochainTotal Y m) := by
  have h₁ : valueC (coneFst f) (valueC (S := S) (coneInr f) m) = 0 := rfl
  have h₂ : valueC (coneSnd f) (valueC (S := S) (coneInr f) m) = m := rfl
  refine pair_ext ((fst_cochainTotal_mapCone f _).trans ?_)
    ((snd_cochainTotal_mapCone f _).trans ?_)
  · rw [h₁, map_zero]
    rfl
  · rw [h₁, h₂, map_zero, zero_add]
    rfl

/-- On the source the total operator of the cone is the total operator of the source plus the
operator of the map. -/
theorem inl_cochainTotal_mapCone (f : X ⟶ Y) (m : S.cochains X.carrier) :
    cochainTotal (mapCone f) (valueC (coneInl f) m) =
      valueC (coneInl f) (cochainTotal X m) + valueC (coneInr f) (coneOperator f m) := by
  have h₁ : valueC (coneFst f) (valueC (S := S) (coneInl f) m) = m := rfl
  have h₂ : valueC (coneSnd f) (valueC (S := S) (coneInl f) m) = 0 := rfl
  refine pair_ext ((fst_cochainTotal_mapCone f _).trans ?_)
    ((snd_cochainTotal_mapCone f _).trans ?_)
  · rw [h₁]
    exact Subtype.ext (funext fun _ => funext fun _ => (add_zero _).symm)
  · rw [h₁, h₂, map_zero, add_zero]
    exact Subtype.ext (funext fun _ => funext fun _ => (zero_add _).symm)

/-- The differential of the cone, without corrections. -/
theorem diff_mapCone_empty (f : X ⟶ Y) (z : S.Point) (v : (mapCone f).carrier) :
    (mapCone f).diff ∅ z v = (X.diff ∅ z (coneFst f v),
      f.field ∅ z (X.sign (coneFst f v)) + Y.diff ∅ z (coneSnd f v)) := by
  have h := congrFun₂ (act_coneOperator f (constC (coneFst f v))) ∅ z
  rw [act_apply_empty, coe_constC, Forms.single_apply_self] at h
  have h' : (coneOperator f (constC (coneFst f v))).1 ∅ z =
      f.field ∅ z (X.sign (coneFst f v)) := by
    refine (act_apply_empty X.sign Y.sign f.field _ z).trans (congrArg _ ?_)
    simp [Forms.totalSign, Forms.single_apply_self]
  exact Prod.ext rfl (congrArg (· + _) (h.trans h'))

/-- A map of degree `-1` for the shift is one for the factorization. -/
theorem isFormMap_of_shifted {A : Module.End ℂ (S.cochains X.carrier)} (hA : IsFormMap ⊤ (-1)
    (shiftRep X) ((-1 : ℂ) ^ 1 • X.sign) (shiftRep X) ((-1 : ℂ) ^ 1 • X.sign) A) :
    IsFormMap ⊤ (-1) X.rep X.sign X.rep X.sign A where
  toIsFormLinear := hA.toIsFormLinear
  map_sign m := by
    have h := hA.map_sign m
    rw [signC_pow_smul, signC_pow_smul, map_neg, smul_neg, neg_inj] at h
    exact h
  map_weight s hs m := by
    have h := hA.map_weight s hs m
    rw [weightC_shiftRep, weightC_shiftRep, LinearMap.map_smul, smul_comm] at h
    exact smul_right_injective _ (Units.ne_zero s.2.2.2) h

variable (S F) in
/-- The factorization on the zero space. -/
def zeroFactorization : MixedFactorization S F where
  carrier := PUnit
  rep := 1
  rational v := const_mem_regularMaps v
  sign := LinearMap.id
  sign_sign _ := rfl
  sign_rep _ _ := rfl
  diff _ _ := 0
  homogeneous := ⟨fun _ _ => Submodule.zero_mem _, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  filtered := ⟨0, fun _ => ⊤, rfl, Subsingleton.elim _ _, fun _ _ _ => le_rfl,
    fun _ _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ _ => trivial⟩
  total_total _ _ := Subsingleton.elim (α := Finset (Root n ℓ) → S.Point → PUnit) _ _

/-- A factorization whose differential has a contraction, without corrections, has one with
corrections. -/
theorem exists_contraction (hF : F ∈ S.ring) {K : S.Point → Module.End ℂ X.carrier}
    (hK : IsPointwise X (-1) K) (h : ∀ z, contracted X K z = 0) :
    ∃ κ : Module.End ℂ (S.cochains X.carrier), IsFormMap ⊤ (-1) X.rep X.sign X.rep X.sign κ ∧
      ∀ m, cochainTotal X (κ m) + κ (cochainTotal X m) = m := by
  let Z := zeroFactorization S F
  let i : Z.carrier →ₗ[ℂ] X.carrier := 0
  have hi : S.IsHomogeneous Z.rep Z.sign X.rep X.sign 0 (Forms.single ∅ fun _ => i) :=
    isHomogeneous_single_empty (fun _ => Submodule.zero_mem _) (fun _ _ => by simp [i])
      fun _ _ _ => by simp [i]
  have h0 : ∀ m, S.act Z.sign X.sign (Forms.single ∅ fun _ => i) m = 0 := fun m => by
    obtain rfl : m = 0 := Subsingleton.elim (α := Finset (Root n ℓ) → S.Point → PUnit) _ _
    exact congrArg Subtype.val (map_zero (actC (S := S) Z.sign X.sign _ hi.regular))
  let f : Z ⟶ X := ⟨Forms.single ∅ fun _ => i, hi, fun m _ => by
    rw [h0, h0]
    exact (congrArg Subtype.val (map_zero (cochainTotal X))).symm⟩
  let q : MixedFactorization S F ⥤ _ :=
    CategoryTheory.Quotient.functor EquivariantFactorization.homotopic
  have hf : IsIso (q.map f) :=
    isIso_of_contracted hF (i := i) rfl (fun _ _ _ => rfl) hK (fun z _ => map_zero (K z))
      fun z v => ⟨0, by rw [h, map_zero]; rfl⟩
  obtain ⟨g, hg⟩ := q.map_surjective (inv (q.map f))
  have e : q.map (𝟙 X) = q.map (g ≫ f) := by
    rw [q.map_comp, hg, IsIso.inv_hom_id, q.map_id]
  obtain ⟨κ, hκ, e⟩ :=
    (homotopic_iff _ _).1 ((CategoryTheory.Quotient.functor_map_eq_iff _ _ _).1 e)
  refine ⟨κ, hκ, fun m => (e m).symm.trans ?_⟩
  rw [cochainMap_comp, show cochainMap f (cochainMap g m) = 0 from Subtype.ext (h0 _), sub_zero]
  exact Subtype.ext (act_idField X.sign_sign m.1)

/-- An inverse up to homotopy, from the blocks of a contraction of the cone. -/
theorem isIso_of_blocks (f : X ⟶ Y) {a : Module.End ℂ (S.cochains X.carrier)}
    {b : S.cochains Y.carrier →ₗ[ℂ] S.cochains X.carrier} {d : Module.End ℂ (S.cochains Y.carrier)}
    (ha : IsFormMap ⊤ (-1) X.rep X.sign X.rep X.sign a)
    (hb : IsFormMap ⊤ (-1) Y.rep Y.sign (shiftRep X) ((-1 : ℂ) ^ 1 • X.sign) b)
    (hd : IsFormMap ⊤ (-1) Y.rep Y.sign Y.rep Y.sign d)
    (h₁ : ∀ m, cochainTotal X (a m) + (a (cochainTotal X m) + b (coneOperator f m)) = m)
    (h₂ : ∀ m, cochainTotal X (b m) + b (cochainTotal Y m) = 0)
    (h₃ : ∀ m, coneOperator f (b m) + cochainTotal Y (d m) + d (cochainTotal Y m) = m) :
    IsIso ((CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).map f) := by
  let g : Y ⟶ X := homOfCochainMap (signC X.sign ∘ₗ b) (isFormMap_signC.comp hb) fun m => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, cochainTotal_signC,
      eq_neg_of_add_eq_zero_left (h₂ m), map_neg, neg_neg]
  let q : MixedFactorization S F ⥤ _ :=
    CategoryTheory.Quotient.functor EquivariantFactorization.homotopic
  have hid : ∀ (Z : MixedFactorization S F) m, cochainMap (𝟙 Z) m = m := fun Z m =>
    Subtype.ext (act_idField Z.sign_sign m.1)
  refine ⟨q.map g, ?_, ?_⟩
  · rw [← Functor.map_comp, ← q.map_id]
    refine (CategoryTheory.Quotient.sound _ ((homotopic_iff _ _).2 ⟨a, ha, fun m => ?_⟩)).symm
    have hs : ∀ m, a (signC X.sign m) = -signC X.sign (a m) := fun m => by
      rw [ha.map_sign, zpow_neg_one, inv_neg_one]
      module
    have h := congrArg (signC X.sign) (h₁ (signC X.sign m))
    simp only [coneOperator, LinearMap.comp_apply, hs, map_neg, cochainTotal_signC, neg_neg,
      map_add, signC_signC X.sign_sign] at h
    rw [cochainMap_comp, cochainMap_homOfCochainMap, hid, sub_eq_iff_eq_add, add_assoc]
    exact h.symm
  · rw [← Functor.map_comp, ← q.map_id]
    refine (CategoryTheory.Quotient.sound _ ((homotopic_iff _ _).2 ⟨d, hd, fun m => ?_⟩)).symm
    rw [cochainMap_comp, cochainMap_homOfCochainMap, hid, sub_eq_iff_eq_add', ← add_assoc]
    exact (h₃ m).symm

/-- A map of factorizations is an isomorphism up to homotopy if its cone has a contraction without
corrections. -/
theorem isIso_of_mapCone (hF : F ∈ S.ring) (f : X ⟶ Y)
    {K : S.Point → Module.End ℂ (mapCone f).carrier} (hK : IsPointwise (mapCone f) (-1) K)
    (h : ∀ z, contracted (mapCone f) K z = 0) :
    IsIso ((CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).map f) := by
  obtain ⟨κ, hκ, e⟩ := exists_contraction hF hK h
  let C := mapCone f
  have p₁ : IsFormMap ⊤ 0 C.rep C.sign (shiftRep X) ((-1 : ℂ) ^ 1 • X.sign)
      (valueC (S := S) (coneFst f)) := isFormMap_valueC (fun _ _ => rfl) fun _ => rfl
  have p₂ : IsFormMap ⊤ 0 C.rep C.sign Y.rep Y.sign (valueC (S := S) (coneSnd f)) :=
    isFormMap_valueC (fun _ _ => rfl) fun _ => rfl
  have i₁ : IsFormMap ⊤ 0 (shiftRep X) ((-1 : ℂ) ^ 1 • X.sign) C.rep C.sign
      (valueC (S := S) (coneInl f)) :=
    isFormMap_valueC (fun h _ => Prod.ext rfl (map_zero (Y.rep h)).symm)
      fun _ => Prod.ext rfl (map_zero Y.sign).symm
  have i₂ : IsFormMap ⊤ 0 Y.rep Y.sign C.rep C.sign (valueC (S := S) (coneInr f)) :=
    isFormMap_valueC (fun h _ => Prod.ext (map_zero (shiftRep X h)).symm rfl)
      fun _ => Prod.ext (map_zero ((-1 : ℂ) ^ 1 • X.sign)).symm rfl
  refine isIso_of_blocks f (isFormMap_of_shifted (p₁.comp (hκ.comp i₁))) (p₁.comp (hκ.comp i₂))
    (p₂.comp (hκ.comp i₂)) (fun m => ?_) (fun m => ?_) fun m => ?_
  · have h := congrArg (valueC (coneFst f)) (e (valueC (coneInl f) m))
    rw [inl_cochainTotal_mapCone, map_add, fst_cochainTotal_mapCone, map_add κ, map_add] at h
    exact h
  · have h := congrArg (valueC (coneFst f)) (e (valueC (coneInr f) m))
    rw [inr_cochainTotal_mapCone, map_add, fst_cochainTotal_mapCone] at h
    exact h
  · have h := congrArg (valueC (coneSnd f)) (e (valueC (coneInr f) m))
    rw [inr_cochainTotal_mapCone, map_add, snd_cochainTotal_mapCone] at h
    exact h

/-- A homotopy from the identity, without corrections. -/
theorem exists_homotopy_empty {g : X ⟶ X} (h : EquivariantFactorization.homotopic (𝟙 X) g) :
    ∃ k, IsPointwise X (-1) k ∧ ∀ z, contracted X k z = g.field ∅ z := by
  obtain ⟨k, hk, e⟩ := h
  refine ⟨k ∅, ⟨hk.regular ∅, fun z v => by simpa using hk.parity ∅ z v, fun s z v => by
    simpa using hk.equivariant s ∅ z v⟩, fun z => LinearMap.ext fun v => ?_⟩
  have h := congrFun (congrFun (e _ (const_mem_cochains v)) ∅) z
  have h₁ : S.act X.sign X.sign (EquivariantFactorization.Hom.field (𝟙 X) - g.field)
      (Forms.single ∅ fun _ => v) ∅ z = v - g.field ∅ z v := by
    rw [act_apply_empty, Forms.single_apply_self]
    exact congrArg (· - _) (id_field_empty X z v)
  have h₂ : X.total (S.act X.sign X.sign k (Forms.single ∅ fun _ => v)) ∅ z +
      S.act X.sign X.sign k (X.total (Forms.single ∅ fun _ => v)) ∅ z =
        X.diff ∅ z (k ∅ z v) + k ∅ z (X.diff ∅ z v) := by
    rw [total_apply_empty, act_apply_empty, act_apply_empty, total_apply_empty,
      Forms.single_apply_self]
  have h₃ : v - g.field ∅ z v = X.diff ∅ z (k ∅ z v) + k ∅ z (X.diff ∅ z v) :=
    h₁.symm.trans (h.trans h₂)
  show v - (X.diff ∅ z (k ∅ z v) + k ∅ z (X.diff ∅ z v)) = _
  rw [← h₃, sub_sub_cancel]

/-- A factorization with the leading differential of the cone of an isomorphism has a
contraction. -/
theorem exists_contracted_of_isIso {f : X ⟶ Y}
    (hf : IsIso ((CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).map f))
    {C : MixedFactorization S F} (θ : C.carrier ≃ₗ[ℂ] X.carrier × Y.carrier) {ε : ℂ}
    (hε : ε * ε = 1) (hd : ∀ z v, θ (C.diff ∅ z v) = (X.diff ∅ z (θ v).1,
      ε • f.field ∅ z (X.sign (θ v).1) + Y.diff ∅ z (θ v).2))
    (hs : ∀ v, θ (C.sign v) = (-X.sign (θ v).1, Y.sign (θ v).2))
    (hr : ∀ s v, θ (C.rep (strongIncl G n ℓ s) v) = ((s.2.2.2 : ℂ) • X.rep (strongIncl G n ℓ s)
      (θ v).1, Y.rep (strongIncl G n ℓ s) (θ v).2)) :
    ∃ K, IsPointwise C (-1) K ∧ ∀ z, contracted C K z = 0 := by
  let q : MixedFactorization S F ⥤ _ :=
    CategoryTheory.Quotient.functor EquivariantFactorization.homotopic
  obtain ⟨g, hg⟩ := q.map_surjective (inv (q.map f))
  have e₁ : q.map (𝟙 X) = q.map (f ≫ g) := by
    rw [q.map_comp, hg, IsIso.hom_inv_id, q.map_id]
  have e₂ : q.map (𝟙 Y) = q.map (g ≫ f) := by
    rw [q.map_comp, hg, IsIso.inv_hom_id, q.map_id]
  obtain ⟨k, hk, hk'⟩ :=
    exists_homotopy_empty ((CategoryTheory.Quotient.functor_map_eq_iff _ _ _).1 e₁)
  obtain ⟨l, hl, hl'⟩ :=
    exists_homotopy_empty ((CategoryTheory.Quotient.functor_map_eq_iff _ _ _).1 e₂)
  let K : S.Point → Module.End ℂ C.carrier := fun z => θ.symm.toLinearMap ∘ₗ
    ((k z ∘ₗ LinearMap.fst ℂ _ _ + ε • g.field ∅ z ∘ₗ Y.sign ∘ₗ LinearMap.snd ℂ _ _).prod
      (l z ∘ₗ LinearMap.snd ℂ _ _)) ∘ₗ θ.toLinearMap
  have hK : ∀ z v, θ (K z v) = (k z (θ v).1 + ε • g.field ∅ z (Y.sign (θ v).2), l z (θ v).2) :=
    fun z v => by simp [K]
  have hg' : ∀ s z w, g.field ∅ (strongIncl G n ℓ s • z) (Y.rep (strongIncl G n ℓ s) w) =
      X.rep (strongIncl G n ℓ s) (g.field ∅ z w) := fun s z w => by
    simpa using g.homogeneous.equivariant s ∅ z w
  have hK' : IsPointwise C (-1) K := by
    refine ⟨fun v => ?_, fun z v => θ.injective ?_, fun s z v => θ.injective ?_⟩
    · exact linearMap_comp_mem_regularMaps θ.symm.toLinearMap (mk_mem_regularMaps
        (add_mem (hk.regular _) (Submodule.smul_mem _ ε (g.homogeneous.regular ∅ _)))
          (hl.regular _))
    · have h₁ := hk.parity z (θ v).1
      have h₂ := hl.parity z (θ v).2
      rw [zpow_neg_one, inv_neg_one, neg_one_smul] at h₁ h₂ ⊢
      rw [hs, hK, map_neg, hK, hs, map_add, h₁, h₂, map_smul, ← sign_field_empty, Y.sign_sign]
      simp [add_comm]
    · have h₁ := hk.equivariant s z (θ v).1
      have h₂ := hl.equivariant s z (θ v).2
      rw [map_smul, hK, hr, hr, hK, map_smul, h₁, h₂, Y.sign_rep, hg']
      exact Prod.ext (by simp [smul_add, smul_smul]) rfl
  have hfs : ∀ z w, Y.sign (f.field ∅ z (X.sign w)) = f.field ∅ z w := fun z w => by
    rw [sign_field_empty, Y.sign_sign]
  have hθ : ∀ z v, θ (contracted C K z v) = θ v - (θ (C.diff ∅ z (K z v)) +
      θ (K z (C.diff ∅ z v))) := fun z v => by simp [contracted]
  have h₁ : ∀ z v, (θ (contracted C K z v)).1 = 0 := fun z v => by
    have e : (θ v).1 - (X.diff ∅ z (k z (θ v).1) + k z (X.diff ∅ z (θ v).1)) =
        g.field ∅ z (f.field ∅ z (θ v).1) :=
      (LinearMap.congr_fun (hk' z) (θ v).1).trans (comp_field_empty f g z _)
    have e' := field_diff_empty g (const_mem_regularMaps (Y.sign (θ v).2)) z
    rw [hθ, hd, hK, hK, hd]
    simp only [Prod.fst_sub, Prod.fst_add, map_add, map_smul, hfs, FurtherTheory.sign_diff_empty,
      smul_add, smul_smul, hε, one_smul, ← e, map_neg, e']
    module
  have h₂ : ∀ z v, (θ v).1 = 0 → contracted C K z v = 0 := fun z v hv => by
    have e : (θ v).2 - (Y.diff ∅ z (l z (θ v).2) + l z (Y.diff ∅ z (θ v).2)) =
        f.field ∅ z (g.field ∅ z (θ v).2) :=
      (LinearMap.congr_fun (hl' z) (θ v).2).trans (comp_field_empty g f z _)
    refine θ.injective (Prod.ext ((h₁ z v).trans (by simp)) ?_)
    rw [hθ, hd, hK, hK, hd, hv]
    simp only [map_zero, zero_add, smul_zero, map_smul, ← sign_field_empty g, Y.sign_sign,
      smul_smul, hε, one_smul, ← e, Prod.snd_sub, Prod.snd_add]
    rw [add_assoc, sub_add_cancel, sub_self]
    rfl
  obtain ⟨H, hH, -, e⟩ := exists_contracted_prod (fun _ : Unit => hK') [(), ()]
  refine ⟨H, hH, fun z => (e z).trans (LinearMap.ext fun v => ?_)⟩
  simpa using h₂ z _ (h₁ z v)

end FurtherNotions.OblomkovRozansky

end
