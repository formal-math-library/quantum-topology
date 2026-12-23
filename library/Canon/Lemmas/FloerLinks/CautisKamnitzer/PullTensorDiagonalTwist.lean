/-
The pullback tensored with a module along the diagonal, and twists.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullTensorPairing
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullTensorTwist
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistExternalProduct

/-!
# The pullback tensored with a module along the diagonal, and twists

The identification of the pullback, externally multiplied with `P` and restricted to the diagonal,
with the pullback tensored with `P` carries the twists of the three steps to the twist of the
pullback tensored with `P`.

## Main definitions and results

* `FloerLinks.externalTwistAt`
* `FloerLinks.diagonalPullTensorAt`
* `FloerLinks.diagonalPullTensorAt_twist`
-/

open CategoryTheory CategoryTheory.Linear CategoryTheory.Linear.RightModule TensorProduct
open AlgebraicGeometry AlgebraicGeometry.GradedRingDiagram DirectSum

noncomputable section

namespace FloerLinks

variable {P' Q' : Type} [Preorder P'] [Preorder Q'] {Z : GradedRingDiagram P'}
  {X : GradedRingDiagram Q'}

/-- A map out of a tensor product given by a pairing takes the values of the pairing. -/
theorem descTensor_tensorMk {k : Type} [CommRing k] {C D : Type} [SmallCategory C] [Preadditive C]
    [Linear k C] [SmallCategory D] [Preadditive D] [Linear k D] {K : PreBimodule k C D}
    [IsLinearBimodule K] {N : RightModule k C} {L : RightModule k D} (β : Pairing K N L) (A : C)
    (B : D) (x : N.obj.obj A) (y : (K.obj (Opposite.op A)).obj.obj B) :
    β.descTensor.hom.app B (tensorMk K N A B (x ⊗ₜ y)) = β.app A B x y :=
  (ConcreteCategory.congr_hom (congrArg (fun g => g.hom.app B) β.tensorProj_descTensor)
    (incl (fun A => K.obj (Opposite.op A)) N A B (x ⊗ₜ y))).trans (β.desc_app_incl A B x y)

/-- Maps out of tensor products given by pairings commute with a change of the categories if the
values of the pairings do. -/
theorem descTensor_reindex {k : Type} [CommRing k] {C C' D D' : Type} [SmallCategory C]
    [Preadditive C] [Linear k C] [SmallCategory C'] [Preadditive C'] [Linear k C']
    [SmallCategory D] [Preadditive D] [Linear k D] [SmallCategory D'] [Preadditive D']
    [Linear k D'] (e : C ⥤ C') [e.Additive] [e.Linear k] (g : D ⥤ D') [g.Additive] [g.Linear k]
    {K : PreBimodule k C D} {K' : PreBimodule k C' D'} [IsLinearBimodule K] [IsLinearBimodule K']
    (κ : K ⟶ e.op ⋙ K' ⋙ restrict g) {N : RightModule k C} {L : RightModule k D}
    {N' : RightModule k C'} {L' : RightModule k D'} (β : Pairing K N L) (β' : Pairing K' N' L')
    (f : N ⟶ (restrict e).obj N') (t : L ⟶ (restrict g).obj L')
    (h : ∀ A B x y, t.hom.app B (β.app A B x y) =
      β'.app (e.obj A) (g.obj B) (f.hom.app A x) (reindexValue e g κ A B y)) :
    β.descTensor ≫ t = ((tensorWith K).map f ≫ (tensorReindex e g κ).app N') ≫
      (restrict g).map β'.descTensor := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun B => ModuleCat.hom_ext
    (tensorValue_ext _ fun A x y => ?_)))
  refine ((congrArg _ (descTensor_tensorMk β A B x y)).trans (h A B x y)).trans ?_
  exact ((congrArg (fun v => β'.descTensor.hom.app (g.obj B) v)
    ((congrArg (((tensorReindex e g κ).app N').hom.app B) (tensorMk_map K f A B x y)).trans
      (tensorReindex_tensorMk e g κ N' A B (f.hom.app A x) y))).trans
    (descTensor_tensorMk β' _ _ _ _)).symm

/-- A component of the sum of a twist is one of the sum. -/
theorem shiftTot_apply (a : ℤ) (M : Z.Modules) (U : P') (t : Tot ((Z.twist a).obj M) U) (k : ℤ) :
    shiftTot a M U t (k - a) = t k := by
  induction t using DirectSum.induction_on with
  | zero => exact (congrArg (fun v : Tot M U => v (k - a)) (map_zero (shiftTot a M U))).trans rfl
  | add t t' ht ht' =>
    refine (congrArg (fun v : Tot M U => v (k - a)) (map_add (shiftTot a M U) t t')).trans ?_
    exact congrArg₂ (· + ·) ht ht'
  | of d x =>
    refine (congrArg (fun v : Tot M U => v (k - a)) (shiftTot_totOf a M U d x)).trans ?_
    by_cases h : d = k
    · subst h
      exact (DirectSum.of_eq_same (β := fun e : ℤ => M.obj.obj (⟨U, e⟩ : Z.Site)) _ x).trans
        (DirectSum.of_eq_same (β := fun e : ℤ => M.obj.obj (⟨U, e - a⟩ : Z.Site)) d x).symm
    · exact (DirectSum.of_eq_of_ne (β := fun e : ℤ => M.obj.obj (⟨U, e⟩ : Z.Site))
        (d - a) (k - a) x (by omega)).trans
        (DirectSum.of_eq_of_ne (β := fun e : ℤ => M.obj.obj (⟨U, e - a⟩ : Z.Site)) d k x
          (Ne.symm h)).symm

/-- A renaming of opens and weights is the function one. -/
theorem eqToHom_val {A B : Z.Site} (h : A = B) : (eqToHom h).1 = 1 := by
  subst h
  rfl

/-- Twisting by zero does not change sums of weights. -/
theorem shiftTot_zero_totMap (P : Z.Modules) (U : P') (t : Tot P U) :
    shiftTot 0 P U (totMapLin U (twistZeroFunctorIso.inv.app P) t) = t := by
  induction t using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | of d x =>
    refine ((congrArg (shiftTot 0 P U) (totMapLin_totOf _ d x)).trans
      (shiftTot_totOf 0 P U d _)).trans ?_
    refine (totOf_map_eq (sub_zero d) x _ (𝟙 _) ?_).trans
      (congrArg (totOf P U d) (ConcreteCategory.congr_hom (P.obj.map_id _) x))
    exact eqToHom_val (congrArg (Site.mk U) (sub_zero d).symm)

/-- **The external product with `P` commutes with twists of the first factor.** -/
def externalTwistAt (P : Z.Modules) (m : ℤ) :
    Z.twist m ⋙ (externalProduct Z Z).flip.obj P ⟶
      (externalProduct Z Z).flip.obj P ⋙ (Z.prod Z).twist m where
  app M := ((externalProduct Z Z).obj ((Z.twist m).obj M)).map (twistZeroFunctorIso.inv.app P) ≫
    ((externalProductTwistIso Z Z (add_zero m)).hom.app M).app P
  naturality M M' g := by
    have h₁ := ((externalProduct Z Z).map ((Z.twist m).map g)).naturality
      (twistZeroFunctorIso.inv.app P)
    have h₂ := NatTrans.congr_app
      ((externalProductTwistIso Z Z (add_zero m)).hom.naturality g) P
    exact (Category.assoc _ _ _).symm.trans (((congrArg (· ≫ _) h₁.symm).trans
      (Category.assoc _ _ _)).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm))

variable (φ : Map Z X) (m : ℤ)

/-- The pullback commutes with twists. -/
def pullTwist : X.twist m ⋙ tensorWith φ.bimodule ⟶ tensorWith φ.bimodule ⋙ Z.twist m :=
  tensorReindex (Site.shiftWeight (X := X) m) (Site.shiftWeight (X := Z) m)
    (φ.bimoduleShift m).hom

variable (P : Z.Modules) (M : X.Modules) (U : P')

/-- Sums of weights of the pullback of a twist, as those of the pullback. -/
def pullShift : Tot (pullModule φ ((X.twist m).obj M)) U →ₗ[ℂ] Tot (pullModule φ M) U :=
  shiftTot m _ U ∘ₗ totMapLin U ((pullTwist φ m).app M)

/-- Sums of weights of the pullback of a twist tensored with `P`, as those without the twist. -/
def pairShift : Tot ((φ.pullTensor P).obj ((X.twist m).obj M)) U →ₗ[ℂ]
    Tot ((φ.pullTensor P).obj M) U :=
  shiftTot m _ U ∘ₗ totMapLin U ((pullTensorTwistIso φ P m).hom.app M)

/-- It commutes with the functions. -/
theorem pullShift_smul (r : Z.ring U) (z : Tot (pullModule φ ((X.twist m).obj M)) U) :
    pullShift φ m M U (r • z) = r • pullShift φ m M U z :=
  (congrArg (shiftTot m _ U) (map_smul (totMap U ((pullTwist φ m).app M)) r z)).trans
    (shiftTot_act m _ U r _)

/-- It commutes with the functions. -/
theorem pairShift_smul (r : Z.ring U) (z : Tot ((φ.pullTensor P).obj ((X.twist m).obj M)) U) :
    pairShift φ m P M U (r • z) = r • pairShift φ m P M U z :=
  (congrArg (shiftTot m _ U)
    (map_smul (totMap U ((pullTensorTwistIso φ P m).hom.app M)) r z)).trans
    (shiftTot_act m _ U r _)

/-- Pulled back sections of a twist are pulled back sections. -/
theorem pullShift_pullTot (u : Tot ((X.twist m).obj M) (φ.base U)) :
    pullShift φ m M U (pullTot φ _ U u) = pullTot φ M U (shiftTot m M (φ.base U) u) := by
  induction u using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | add u u' hu hu' => simp only [map_add, hu, hu']
  | of e x =>
    refine ((congrArg (pullShift φ m M U) (pullTot_totOf φ _ U e x)).trans
      ((congrArg (shiftTot m _ U) (totMapLin_totOf _ e _)).trans
        (shiftTot_totOf m _ U e _))).trans ?_
    refine Eq.trans ?_ ((congrArg (pullTot φ M U) (shiftTot_totOf m M (φ.base U) e x)).trans
      (pullTot_totOf φ M U (e - m) x)).symm
    refine congrArg (totOf (pullModule φ M) U (e - m)) ?_
    refine (tensorReindex_tensorMk _ _ (φ.bimoduleShift m).hom M ⟨φ.base U, e⟩ ⟨U, e⟩ x _).trans ?_
    exact congrArg (fun q : φ.homTo (⟨φ.base U, e - m⟩ : X.Site) (⟨U, e - m⟩ : Z.Site) =>
      tensorMk φ.bimodule M ⟨φ.base U, e - m⟩ ⟨U, e - m⟩ (x ⊗ₜ q))
      (Subtype.ext (φ.coe_homToShiftIso m _ _ _))

/-- Tensors of sections of a twist are tensors of sections. -/
theorem pairShift_pairTot (u : Tot ((X.twist m).obj M) (φ.base U)) (w : Tot P U) :
    pairShift φ m P M U (φ.pairTot P U _ u w) =
      φ.pairTot P U M (shiftTot m M (φ.base U) u) w := by
  induction u using DirectSum.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']
  | of e x =>
    induction w using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | add w w' hw hw' => simp only [map_add, hw, hw']
    | of j p =>
      refine ((congrArg (pairShift φ m P M U) (φ.pairTot_totOf P U _ e j x p)).trans
        ((congrArg (shiftTot m _ U) (totMapLin_totOf _ (e + j) _)).trans
          (shiftTot_totOf m _ U (e + j) _))).trans ?_
      refine Eq.trans ?_ (congrArg (fun v => φ.pairTot P U M v (totOf P U j p))
        (shiftTot_totOf m M (φ.base U) e x)).symm
      refine (congrArg (totOf ((φ.pullTensor P).obj M) U (e + j - m))
        (pullTensorTwistIso_hom_tensorMk φ P m M _ _ x _)).trans ?_
      refine Eq.trans (φ.pairTot_eq P U M (e - m) (e + j - m) x _).symm
        (congrArg (fun v => φ.pairTot P U M (totOf M (φ.base U) (e - m) x) v) ?_)
      refine Eq.trans ?_ (φ.totOf_castSection P U e j p)
      refine (totOf_map_eq (show e + j - m - (e - m) = e + j - e by ring) _ _ (𝟙 _) ?_).trans
        (congrArg (totOf P U (e + j - e)) (ConcreteCategory.congr_hom (P.obj.map_id _) _))
      exact Map.shiftRename_coe m _ _

/-- The two comparisons respect the pairing with sections of `P`. -/
theorem pairShift_bilin (x : Tot (pullModule φ ((X.twist m).obj M)) U) (w : Tot P U) :
    pairShift φ m P M U ((φ.pullSectionPairing P ((X.twist m).obj M)).bilin U x w) =
      (φ.pullSectionPairing P M).bilin U (pullShift φ m M U x) w := by
  show pairShift φ m P M U (φ.pullPairLin P _ U x w) =
    φ.pullPairLin P M U (pullShift φ m M U x) w
  induction x using φ.pull_induction ((X.twist m).obj M) U with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | smul r u =>
    rw [φ.pullPairLin_smul_pullTot, pullShift_smul, pullShift_pullTot, φ.pullPairLin_smul_pullTot,
      pairShift_smul, pairShift_pairTot]

/-- The values of the two pairings correspond. -/
theorem pairValue_twist (A : (Z.prod Z).Site) (B : Z.Site)
    (z : (((externalProduct Z Z).obj (pullModule φ ((X.twist m).obj M))).obj P).obj.obj A)
    (y : ((Map.diagonal Z).bimodule.obj (Opposite.op A)).obj.obj B) :
    ((pullTensorTwistIso φ P m).hom.app M).hom.app B
        ((φ.pullSectionPairing P ((X.twist m).obj M)).pairValue A B z y) =
      (φ.pullSectionPairing P M).pairValue ((Site.shiftWeight m).obj A)
        ((Site.shiftWeight m).obj B)
        ((((externalProduct Z Z).flip.obj P).map ((pullTwist φ m).app M) ≫
          (externalTwistAt P m).app ((tensorWith φ.bimodule).obj M)).hom.app A z)
        (reindexValue (Site.shiftWeight (X := Z.prod Z) m) (Site.shiftWeight (X := Z) m)
          ((Map.diagonal Z).bimoduleShift m).hom A B y) := by
  let β' := φ.pullSectionPairing P ((X.twist m).obj M)
  let β := φ.pullSectionPairing P M
  let z' := (((externalProduct Z Z).flip.obj P).map ((pullTwist φ m).app M) ≫
    (externalTwistAt P m).app ((tensorWith φ.bimodule).obj M)).hom.app A z
  let y' := reindexValue (Site.shiftWeight (X := Z.prod Z) m) (Site.shiftWeight (X := Z) m)
    ((Map.diagonal Z).bimoduleShift m).hom A B y
  show ((pullTensorTwistIso φ P m).hom.app M).hom.app B (β'.pairValue A B z y) =
    β.pairValue ((Site.shiftWeight m).obj A) ((Site.shiftWeight m).obj B) z' y'
  by_cases hA : A.pos ≤ ((B.pos, B.pos) : P' × P')
  swap
  · refine ((congrArg _ (LinearMap.congr_fun (LinearMap.congr_fun
      (β'.pairValue_of_not_le hA) z) y)).trans (map_zero _)).trans
      (LinearMap.congr_fun (LinearMap.congr_fun
      (β.pairValue_of_not_le (A := (Site.shiftWeight m).obj A)
        (B := (Site.shiftWeight m).obj B) hA) _) _).symm
  refine (congrArg _ (β'.pairValue_of_le hA z y)).trans ?_
  refine Eq.trans ?_ (β.pairValue_of_le (A := (Site.shiftWeight m).obj A)
    (B := (Site.shiftWeight m).obj B) hA z' y').symm
  have hy : y'.1 = y.1 := (Map.diagonal Z).coe_homToShiftIso m A B y
  have key : pairShift φ m P M B.pos (β'.mulPair B.pos (External.pairRes _ _ hA z.1)) =
      β.mulPair B.pos (External.pairRes _ _ hA z'.1) := by
    have hz : z'.1 = External.shiftPair m 0 _ _ A.pos (External.pairTotMap (𝟙 _)
        (twistZeroFunctorIso.inv.app P) A.pos
          (External.pairTotMap ((pullTwist φ m).app M) (𝟙 P) A.pos z.1)) :=
      External.coe_shiftWeightPart (add_zero m) _ _ A _
    rw [hz]
    generalize z.1 = v
    induction v using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add v v' hv hv' => simp only [map_add, hv, hv']
    | tmul x x' =>
      rw [External.pairTotMap, External.pairTotMap, TensorProduct.map_tmul, TensorProduct.map_tmul,
        External.totMapLin_id, External.totMapLin_id, LinearMap.id_apply, LinearMap.id_apply,
        External.shiftPair_tmul, External.pairRes_tmul, External.pairRes_tmul,
        SectionPairing.mulPair_tmul, SectionPairing.mulPair_tmul, shiftTot_zero_totMap]
      refine (pairShift_bilin φ m P M B.pos _ _).trans ?_
      refine congrArg (fun v => β.bilin B.pos v _) ?_
      exact ((congrArg (shiftTot m _ B.pos) (totRes_totMap hA.1 _ x)).trans
        (shiftTot_totRes m _ hA.1 _))
  refine Eq.trans ?_ (congrArg (fun v : Tot _ B.pos => v (B.wt - m))
    ((congrArg (fun s : Z.ring B.pos => s • pairShift φ m P M B.pos
      (β'.mulPair B.pos (External.pairRes _ _ hA z.1))) hy).trans
      (pairShift_smul φ m P M B.pos y.1 _).symm |>.symm.trans
        (congrArg₂ (· • ·) hy.symm key)))
  exact ((shiftTot_apply m _ B.pos _ B.wt).trans
    (totMapLin_apply _ _ B.wt)).symm

/-- The twists of the pullback and of the external product with `P`, one after the other. -/
def externalPullTwist :
    ((externalProduct Z Z).obj (pullModule φ ((X.twist m).obj M))).obj P ⟶
      (restrict (k := ℂ) (Site.shiftWeight (X := Z.prod Z) m)).obj
        (((externalProduct Z Z).obj (pullModule φ M)).obj P) :=
  ((externalProduct Z Z).flip.obj P).map ((pullTwist φ m).app M) ≫
    (externalTwistAt P m).app ((tensorWith φ.bimodule).obj M)

/-- The maps out of the tensor products given by the two pairings commute with the twists. -/
theorem descTensor_twist :
    (φ.pullSectionPairing P ((X.twist m).obj M)).toPairing.descTensor ≫
        (pullTensorTwistIso φ P m).hom.app M =
      ((tensorWith (Map.diagonal Z).bimodule).map (externalPullTwist φ m P M) ≫
        (tensorReindex (Site.shiftWeight (X := Z.prod Z) m) (Site.shiftWeight (X := Z) m)
          ((Map.diagonal Z).bimoduleShift m).hom).app
            (((externalProduct Z Z).obj (pullModule φ M)).obj P)) ≫
      (restrict (k := ℂ) (Site.shiftWeight (X := Z) m)).map
        (φ.pullSectionPairing P M).toPairing.descTensor :=
  descTensor_reindex (Site.shiftWeight (X := Z.prod Z) m) (Site.shiftWeight (X := Z) m)
    ((Map.diagonal Z).bimoduleShift m).hom _ _ (externalPullTwist φ m P M) _
    fun A B z y => pairValue_twist φ m P M A B z y

/-- The diagonal comparison at a module, typed by the values of the external product. -/
def diagonalPullTensorAt (N : X.Modules) :
    (tensorWith (Map.diagonal Z).bimodule).obj
        (((externalProduct Z Z).obj (pullModule φ N)).obj P) ⟶ (φ.pullTensor P).obj N := by
  let h := (φ.diagonalPullTensorIso P).hom.app N
  dsimp only [Functor.comp_obj, Functor.flip_obj_obj] at h
  with_reducible_and_instances exact h

/-- The diagonal comparison at a module is the map out of the tensor product given by the
pairing. -/
theorem diagonalPullTensorAt_eq (N : X.Modules) :
    diagonalPullTensorAt φ P N = (φ.pullSectionPairing P N).toPairing.descTensor := by
  delta diagonalPullTensorAt Map.diagonalPullTensorIso SectionPairing.descTensorNatIso
    flipCompNatIso
  delta NatIso.ofComponents asIso
  with_reducible_and_instances rfl

/-- **The diagonal comparison carries the twists of the steps to the twist of the pullback tensored
with `P`.** -/
theorem diagonalPullTensorAt_twist :
    diagonalPullTensorAt φ P ((X.twist m).obj M) ≫ (pullTensorTwistIso φ P m).hom.app M =
      ((tensorWith (Map.diagonal Z).bimodule).map (externalPullTwist φ m P M) ≫
        (tensorReindex (Site.shiftWeight (X := Z.prod Z) m) (Site.shiftWeight (X := Z) m)
          ((Map.diagonal Z).bimoduleShift m).hom).app
            (((externalProduct Z Z).obj (pullModule φ M)).obj P)) ≫
      (restrict (k := ℂ) (Site.shiftWeight (X := Z) m)).map (diagonalPullTensorAt φ P M) := by
  rw [diagonalPullTensorAt_eq, diagonalPullTensorAt_eq]
  exact descTensor_twist φ m P M

end FloerLinks

end
