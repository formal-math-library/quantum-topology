import Canon.Lemmas.LanglandsSatake.Convolution.AssociatedOfComparisons
import Canon.Lemmas.LanglandsSatake.Convolution.GraphClassCategory
import Canon.Lemmas.LanglandsSatake.Convolution.MemberFamilies
import Canon.Lemmas.LanglandsSatake.Convolution.PairingOfFamilies
import Canon.Lemmas.LanglandsSatake.Convolution.SatakeMonoidal
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothAssociatorSystem
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothIdentitySections

/-!
# The convolution pairing of universal classes on the graphs

Associated families of classes of the system of smooth spaces are associated pairings, by the
values of the comparisons on sections. So in a closed realisation of universal classes of the
windows on the graphs the families of the products, extended by zero, are a convolution pairing
for the monoidal structure of the closure.

## Main results

* `LanglandsSatake.Internal.exists_isConvolutionPairing_closure`

## Implementation notes

The categories of modules on a product of spaces of the system and on the product over the field
are equal by definition but spelled differently. Families are moved between the spellings by
`HEq` along congruence lemmas proved over abstract categories, so that the two spellings of
`HasExt` are never compared by unfolding.
-/

noncomputable section

universe w v u t

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
  Opposite

open CategoryTheory.Abelian (Ext)

namespace LanglandsSatake

attribute [local instance] smooth_latticeAmbient smooth_graphAmbient smooth_graphAmbient_prod
  SheafOfModules.hasExt

section Transfer

/-! An object of a system and the same object of modules are the same term in different spellings of
a category. The lemmas below move equations between the spellings; the hypotheses that hold by
definition are found by `rfl`. -/

/-- An equation between terms moved along other spellings of them. -/
private theorem eq_of_eq_of_heq {α β : Type t} {a b : α} {a' b' : β} (h : a = b) (ha : HEq a a')
    (hb : HEq b b') : a' = b' :=
  eq_of_heq (ha.symm.trans ((heq_of_eq h).trans hb))

variable {C C' D D' : Type t} {i : Category.{v} C} {i' : Category.{v} C'} {ab : Abelian C}
  {ab' : Abelian C'} {j : Category.{v} D} {j' : Category.{v} D'}

private theorem map_heq {A : Type*} [Category A] {F : A ⥤ C} {X Y : A} {f : X ⟶ Y} (F' : A ⥤ C')
    {X' Y' : A} {f' : X' ⟶ Y'} (hf : HEq f f') (hF : HEq F F' := by rfl) (hC : C = C' := by rfl)
    (hi : HEq i i' := by rfl) (hX : X = X' := by rfl) (hY : Y = Y' := by rfl) :
    HEq (F.map f) (F'.map f') := by
  subst hC hi hF hX hY hf
  rfl

private theorem comp_map_heq {A B : Type*} [Category A] [Category B] {J : A ⥤ B} {G : B ⥤ C}
    {X Y : A} {f : X ⟶ Y} (G' : B ⥤ C') {X' Y' : B} (f' : X' ⟶ Y')
    (hf : HEq (J.map f) f' := by rfl) (hG : HEq G G' := by rfl) (hC : C = C' := by rfl)
    (hi : HEq i i' := by rfl) (hX : J.obj X = X' := by rfl) (hY : J.obj Y = Y' := by rfl) :
    HEq ((J ⋙ G).map f) (G'.map f') := by
  subst hC hi hG hX hY hf
  rfl

private theorem bifunctorObj_heq {A : Type*} [Category A] {E : A ⥤ D ⥤ C} (E' : A ⥤ D' ⥤ C')
    {X X' : A} (hE : HEq E E' := by rfl) (hD : D = D' := by rfl) (hj : HEq j j' := by rfl)
    (hC : C = C' := by rfl) (hi : HEq i i' := by rfl) (hX : X = X' := by rfl) :
    HEq (E.obj X) (E'.obj X') := by
  subst hD hj hC hi hE hX
  rfl

private theorem bifunctorFlipObj_heq {B : Type*} [Category B] {E : D ⥤ B ⥤ C}
    (E' : D' ⥤ B ⥤ C') {Y Y' : B} (hE : HEq E E' := by rfl) (hD : D = D' := by rfl)
    (hj : HEq j j' := by rfl) (hC : C = C' := by rfl) (hi : HEq i i' := by rfl)
    (hY : Y = Y' := by rfl) : HEq (E.flip.obj Y) (E'.flip.obj Y') := by
  subst hD hj hC hi hE hY
  rfl

variable [HasExt.{w} C] [HasExt.{w} C'] {X Y Z : C} {X' Y' Z' : C'}

private theorem exists_heq_family (x : ∀ n, Ext X Y n) (hC : C = C' := by rfl)
    (hi : HEq i i' := by rfl) (hab : HEq ab ab' := by rfl) (hX : HEq X X' := by rfl)
    (hY : HEq Y Y' := by rfl) : ∃ x' : ∀ n, Ext X' Y' n, HEq x x' := by
  subst hC hi hab hX hY
  exact ⟨x, HEq.rfl⟩

private theorem gradedPre_heq {f : X ⟶ Y} {f' : X' ⟶ Y'} {x : ∀ n, Ext Y Z n}
    {x' : ∀ n, Ext Y' Z' n} (hf : HEq f f') (hx : HEq x x') (hC : C = C' := by rfl)
    (hi : HEq i i' := by rfl) (hab : HEq ab ab' := by rfl) (hX : HEq X X' := by rfl)
    (hY : HEq Y Y' := by rfl) (hZ : HEq Z Z' := by rfl) :
    HEq (gradedPre f x) (gradedPre f' x') := by
  subst hC hi hab hX hY hZ hf hx
  rfl

private theorem gradedPost_heq {x : ∀ n, Ext X Y n} {x' : ∀ n, Ext X' Y' n} {g : Y ⟶ Z}
    {g' : Y' ⟶ Z'} (hx : HEq x x') (hg : HEq g g') (hC : C = C' := by rfl)
    (hi : HEq i i' := by rfl) (hab : HEq ab ab' := by rfl) (hX : HEq X X' := by rfl)
    (hY : HEq Y Y' := by rfl) (hZ : HEq Z Z' := by rfl) :
    HEq (gradedPost x g) (gradedPost x' g') := by
  subst hC hi hab hX hY hZ hx hg
  rfl

private theorem gradedComp_heq {x : ∀ n, Ext X Y n} {x' : ∀ n, Ext X' Y' n} {y : ∀ n, Ext Y Z n}
    {y' : ∀ n, Ext Y' Z' n} (hx : HEq x x') (hy : HEq y y') (hC : C = C' := by rfl)
    (hi : HEq i i' := by rfl) (hab : HEq ab ab' := by rfl) (hX : HEq X X' := by rfl)
    (hY : HEq Y Y' := by rfl) (hZ : HEq Z Z' := by rfl) :
    HEq (gradedComp x y) (gradedComp x' y') := by
  subst hC hi hab hX hY hZ hx hy
  rfl

private theorem gradedMap_heq {abD : Abelian D} {abD' : Abelian D'} [HasExt.{w} D] [HasExt.{w} D']
    {F : C ⥤ D} {F' : C' ⥤ D'} {_ : F.Additive} {_ : PreservesFiniteLimits F}
    {_ : PreservesFiniteColimits F} {_ : F'.Additive} {_ : PreservesFiniteLimits F'}
    {_ : PreservesFiniteColimits F'} {x : ∀ n, Ext X Y n} {x' : ∀ n, Ext X' Y' n}
    (hF : HEq F F') (hx : HEq x x') (hC : C = C' := by rfl) (hi : HEq i i' := by rfl)
    (hab : HEq ab ab' := by rfl) (hD : D = D' := by rfl) (hj : HEq j j' := by rfl)
    (habD : HEq abD abD' := by rfl) (hX : HEq X X' := by rfl) (hY : HEq Y Y' := by rfl) :
    HEq (gradedMap F x) (gradedMap F' x') := by
  subst hC hi hab hD hj habD hF hX hY hx
  rfl

private theorem bijOn_gradedPre_of_heq {α β : Type*} {m : β → (X ⟶ Y)} {x : ∀ n, Ext Y Z n}
    {K : Set (∀ n, Ext X Z n)} (h : Set.BijOn (fun b => gradedPre (m b) x) Set.univ K) (e : α → β)
    (he : Function.Bijective e) {m' : α → (X' ⟶ Y')} {x' : ∀ n, Ext Y' Z' n}
    {K' : Set (∀ n, Ext X' Z' n)} (hm : ∀ a, HEq (m (e a)) (m' a)) (hx : HEq x x')
    (hK : HEq K K') (hC : C = C' := by rfl) (hi : HEq i i' := by rfl)
    (hab : HEq ab ab' := by rfl) (hX : HEq X X' := by rfl) (hY : HEq Y Y' := by rfl)
    (hZ : HEq Z Z' := by rfl) : Set.BijOn (fun a => gradedPre (m' a) x') Set.univ K' := by
  subst hC hi hab hX hY hZ hx hK
  obtain rfl : (fun a => m (e a)) = m' := funext fun a => eq_of_heq (hm a)
  exact h.comp (Set.bijOn_univ.2 he)

private theorem isEven_of_heq {K : Set (∀ n, Ext X Y n)} {K' : Set (∀ n, Ext X' Y' n)}
    (hK : HEq K K') (h : ∀ x ∈ K', IsEven x) (hC : C = C' := by rfl) (hi : HEq i i' := by rfl)
    (hab : HEq ab ab' := by rfl) (hX : HEq X X' := by rfl) (hY : HEq Y Y' := by rfl) :
    ∀ x ∈ K, IsEven x := by
  subst hC hi hab hX hY hK
  exact h

end Transfer

/-- The map of external products of a system in another spelling of the category. -/
private theorem emap_heq {V : Type*} [Category V] {M : V → Type t} [∀ P, Category.{v} (M P)]
    [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
    {Φ : PullbackSystem M} {F : ExternalSystem Φ} {P Q : V} {C' : Type t} {i' : Category.{v} C'}
    (E' : M P ⥤ M Q ⥤ C') {X X' X₁ X₁' : M P} {Y Y' Y₁ Y₁' : M Q} {a : X ⟶ X'} {a' : X₁ ⟶ X₁'}
    {b : Y ⟶ Y'} {b' : Y₁ ⟶ Y₁'} (ha : HEq a a') (hb : HEq b b')
    (hE : HEq (F.ext P Q) E' := by rfl) (hC : M ((F.tensor.obj P).obj Q) = C' := by rfl)
    (hi : HEq (inferInstance : Category (M ((F.tensor.obj P).obj Q))) i' := by rfl)
    (hX : X = X₁ := by rfl) (hX' : X' = X₁' := by rfl) (hY : Y = Y₁ := by rfl)
    (hY' : Y' = Y₁' := by rfl) :
    HEq (F.emap a b) ((E'.map a').app Y₁ ≫ (E'.obj X₁').map b') := by
  subst hC hi hE hX hX' hY hY' ha hb
  rfl

/-- The families graded by codimension in another spelling of the source. -/
private theorem codimensionClasses_heq {k : Type u} [Field k]
    {Z Z' Y : Over (Spec (CommRingCat.of k))}
    [Smooth Z.hom] [Smooth Z'.hom] [Smooth Y.hom]
    [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
    [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z'))] (hZ : Z = Z') {f : Z ⟶ Y}
    {f' : Z' ⟶ Y} (hf : HEq f f') (δ : ℕ) {M M' : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (hM : M = M')
    {N : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    {N' : SheafOfModules.{u} (differentialOperatorSheaf Z')} (hN : HEq N N') :
    HEq (SetLike.coe (codimensionClasses f δ M N))
      (SetLike.coe (codimensionClasses f' δ M' N')) := by
  subst hZ hf hM hN
  rfl

variable {k : Type u} [Field k] [CharZero k]

/-- The external products of the system are those of the schemes over the field. -/
private theorem ext_eq (P Q : SmoothSpace k) :
    (smoothExternalSystem k).ext P Q = externalProduct P.toOver Q.toOver :=
  rfl

section Comparisons

variable {P U Q : SmoothSpace k}

private theorem tmap_map {Q' : SmoothSpace k} (f : P ⟶ U) (g : Q ⟶ Q') :
    ((smoothExternalSystem k).tmap f g).map = prod.map f.map g.map :=
  (prod.map_map f.map (𝟙 Q.toOver) (𝟙 U.toOver) g.map).trans
    (by rw [Category.comp_id, Category.id_comp])

set_option maxHeartbeats 1600000 in
-- the comparisons are compared with external products by unfolding the system
/-- The comparison along `f × 1` carries `m ⊠ n` to `(1 ⊗ m) ⊠ n`. -/
private theorem isPairingPullback_thetaLeft (f : P ⟶ U) (A : U.Modules) (B : Q.Modules) :
    IsPairingPullback ((smoothExternalSystem k).tmap f (𝟙 Q)).map
      (externalPairing U.toOver Q.toOver A B)
      (externalPairing P.toOver Q.toOver (transferPullback f.map A) B)
      (fun _ => transferUnitOn f.map A le_rfl)
      (fun O => restrictDSection B
        (le_of_eq rfl : (𝟙 Q.toOver : Q.toOver ⟶ Q.toOver).left ⁻¹ᵁ O ≤ O))
      (((smoothExternalSystem k).thetaLeft f B).app A) := by
  have h := (isPairingPullback_theta f (𝟙 Q) A B).comp_externalProduct_map
    (u' := fun _ => transferUnitOn f.map A le_rfl)
    (v' := fun O => restrictDSection B
      (le_of_eq rfl : (𝟙 Q.toOver : Q.toOver ⟶ Q.toOver).left ⁻¹ᵁ O ≤ O))
    (𝟙 _) (((smoothPullbackSystem k).idMap Q).app B) (fun _ _ => rfl)
    (fun O n => idMap_app_transferUnitOn Q B le_rfl n)
  rw [(externalProduct P.toOver Q.toOver).map_id, NatTrans.id_app, Category.id_comp] at h
  exact h

set_option maxHeartbeats 1600000 in
-- as for the other factor
/-- The comparison along `1 × f` carries `m ⊠ n` to `m ⊠ (1 ⊗ n)`. -/
private theorem isPairingPullback_thetaRight (f : P ⟶ U) (A : Q.Modules) (B : U.Modules) :
    IsPairingPullback ((smoothExternalSystem k).tmap (𝟙 Q) f).map
      (externalPairing Q.toOver U.toOver A B)
      (externalPairing Q.toOver P.toOver A (transferPullback f.map B))
      (fun O => restrictDSection A
        (le_of_eq rfl : (𝟙 Q.toOver : Q.toOver ⟶ Q.toOver).left ⁻¹ᵁ O ≤ O))
      (fun _ => transferUnitOn f.map B le_rfl)
      (((smoothExternalSystem k).thetaRight f A).app B) := by
  have h := (isPairingPullback_theta (𝟙 Q) f A B).comp_externalProduct_map
    (u' := fun O => restrictDSection A
      (le_of_eq rfl : (𝟙 Q.toOver : Q.toOver ⟶ Q.toOver).left ⁻¹ᵁ O ≤ O))
    (v' := fun _ => transferUnitOn f.map B le_rfl)
    (((smoothPullbackSystem k).idMap Q).app A) (𝟙 _)
    (fun O n => idMap_app_transferUnitOn Q A le_rfl n) (fun _ _ => rfl)
  rw [((externalProduct Q.toOver P.toOver).obj _).map_id, Category.comp_id] at h
  exact h

end Comparisons

section Associated

/-- The composites of two pairs of families along the two bracketings agree along a map. -/
private def AreAssociated {V : Type t} [Category.{v} V] {M : V → Type (u + 1)}
    [∀ P, Category.{u} (M P)] [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)]
    [∀ P, EnoughInjectives (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
    (N : AssociatorSystem E) {P Q R U T W : V} (μPQ : (E.tensor.obj P).obj Q ⟶ U)
    (μUR : (E.tensor.obj U).obj R ⟶ W) (μQR : (E.tensor.obj Q).obj R ⟶ T)
    (μPT : (E.tensor.obj P).obj T ⟶ W)
    (hμ : N.assocV P Q R ≫ E.tmap (𝟙 P) μQR ≫ μPT = E.tmap μPQ (𝟙 R) ≫ μUR)
    {MP : M P} {MQ : M Q} {MR : M R} {MU : M U} {MT : M T} {MW MW' : M W}
    (x : ∀ i, Abelian.Ext ((Φ.pull μPQ).obj MU) (((E.ext P Q).obj MP).obj MQ) i)
    (y : ∀ i, Abelian.Ext ((Φ.pull μUR).obj MW) (((E.ext U R).obj MU).obj MR) i)
    (x' : ∀ i, Abelian.Ext ((Φ.pull μQR).obj MT) (((E.ext Q R).obj MQ).obj MR) i)
    (y' : ∀ i, Abelian.Ext ((Φ.pull μPT).obj MW') (((E.ext P T).obj MP).obj MT) i)
    (α : MW ⟶ MW') : Prop :=
  gradedComp (gradedPre ((Φ.compMap (E.tmap μPQ (𝟙 R)) μUR _ rfl).app _)
      (gradedPost (gradedMap (Φ.pull (E.tmap μPQ (𝟙 R))) y) ((E.thetaLeft μPQ MR).app _)))
      (gradedMap ((E.ext _ R).flip.obj MR) x) =
    gradedPre ((Φ.pull (E.tmap μPQ (𝟙 R) ≫ μUR)).map α ≫
        (Φ.compMap (N.assocV P Q R) (E.tmap (𝟙 P) μQR ≫ μPT) _ hμ).app _)
      (gradedPost (gradedMap (Φ.pull (N.assocV P Q R))
        (gradedComp (gradedPre ((Φ.compMap (E.tmap (𝟙 P) μQR) μPT _ rfl).app _)
          (gradedPost (gradedMap (Φ.pull (E.tmap (𝟙 P) μQR)) y') ((E.thetaRight μQR MP).app _)))
          (gradedMap ((E.ext P _).obj MP) x')))
        (N.assocM _ _ _))

/-- **The families of the products are associated**, along the associator of the closure. -/
private theorem areAssociated_memberFamily {V : Type t} [Category.{v} V] {M : V → Type (u + 1)}
    [∀ P, Category.{u} (M P)] [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)]
    [∀ P, EnoughInjectives (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
    (N : AssociatorSystem E) {S : ℕ → ℕ → Type*} [∀ a b, Category (S a b)] (O : ℕ → ℕ → V)
    (L : ∀ a b, S a b ⥤ M (O a b)) (μ : ∀ a b c, (E.tensor.obj (O b c)).obj (O a b) ⟶ O a c)
    (K : ∀ {a b c : ℕ} (Z : S a c) (X : S b c) (Y : S a b),
      Set (∀ n, Ext ((Φ.pull (μ a b c)).obj ((L a c).obj Z))
        (((E.ext _ _).obj ((L b c).obj X)).obj ((L a b).obj Y)) n))
    (hpent : N.IsPentagon) (hpre : AssociatorSystem.IsPreStable E O L μ K)
    (hpost : AssociatorSystem.IsPostStable E O L μ K)
    {U : (N.classCategory O L μ K hpent hpre hpost).pairing.Universal}
    {C : Type*} [Category C] {R : Window.Realisation U.product C} (T : R.Closure)
    {L' : ∀ {a b : ℕ}, a ≤ b → (Window.Below R.lev (b - a) ⥤ S a b)}
    (η : ∀ {a b : ℕ} (h : a ≤ b), R.L a b ≅ L' h) {A B D : C} {a b c d : ℕ}
    (hD : a + R.gap D ≤ b) (hB : b + R.gap B ≤ c) (hA : c + R.gap A ≤ d)
    (hμ : N.assocV (O c d) (O b c) (O a b) ≫ E.tmap (𝟙 (O c d)) (μ a b c) ≫ μ a c d =
      E.tmap (μ b c d) (𝟙 (O a b)) ≫ μ a b d) :
    AreAssociated N (μ b c d) (μ a b d) (μ a b c) (μ a c d) hμ
      (N.memberFamily O L μ K hpent hpre hpost T η hB hA)
      (N.memberFamily O L μ K hpent hpre hpost T η hD (T.gap_obj_le hB hA))
      (N.memberFamily O L μ K hpent hpre hpost T η hD hB)
      (N.memberFamily O L μ K hpent hpre hpost T η (T.gap_obj_le hD hB) hA)
      ((L a d).map ((L' _).map (X := ⟨_, T.lev_obj_le_sub hD (T.gap_obj_le hB hA)⟩)
        (Y := ⟨_, T.lev_obj_le_sub (T.gap_obj_le hD hB) hA⟩)
        (ObjectProperty.homMk (T.associator A B D).hom))) :=
  N.gradedComp_memberFamily_eq O L μ K hpent hpre hpost T η hD hB hA hμ

set_option maxHeartbeats 1600000 in
-- the comparisons of the system are compared with the canonical ones
/-- **Associated families of the system are associated pairings.** -/
private theorem isAssociatedPairings_of_classes {P Q R U V W : SmoothSpace k}
    {p q r u v w : Over (Spec (CommRingCat.of k))}
    [Smooth p.hom] [Smooth q.hom] [Smooth r.hom] [Smooth u.hom] [Smooth v.hom]
    [Smooth (p ⨯ q).hom] [Smooth (q ⨯ r).hom]
    {μPQ : ((smoothExternalSystem k).tensor.obj P).obj Q ⟶ U}
    {μUR : ((smoothExternalSystem k).tensor.obj U).obj R ⟶ W}
    {μQR : ((smoothExternalSystem k).tensor.obj Q).obj R ⟶ V}
    {μPV : ((smoothExternalSystem k).tensor.obj P).obj V ⟶ W}
    (hμ : (smoothAssociatorSystem k).assocV P Q R ≫
        (smoothExternalSystem k).tmap (𝟙 P) μQR ≫ μPV =
      (smoothExternalSystem k).tmap μPQ (𝟙 R) ≫ μUR)
    {m₁ : p ⨯ q ⟶ u} {m₂ : u ⨯ r ⟶ w} {m₃ : q ⨯ r ⟶ v} {m₄ : p ⨯ v ⟶ w}
    {hm : (prod.associator p q r).hom ≫ prod.map (𝟙 p) m₃ ≫ m₄ = prod.map m₁ (𝟙 r) ≫ m₂}
    {MP : P.Modules} {MQ : Q.Modules} {MR : R.Modules} {MU : U.Modules} {MV : V.Modules}
    {MW MW' : W.Modules} {NP : SheafOfModules.{u} (differentialOperatorSheaf p)}
    {NQ : SheafOfModules.{u} (differentialOperatorSheaf q)}
    {NR : SheafOfModules.{u} (differentialOperatorSheaf r)}
    {NU : SheafOfModules.{u} (differentialOperatorSheaf u)}
    {NV : SheafOfModules.{u} (differentialOperatorSheaf v)}
    {NW NW' : SheafOfModules.{u} (differentialOperatorSheaf w)}
    {x₀ : ∀ i, Ext (((smoothPullbackSystem k).pull μPQ).obj MU)
      ((((smoothExternalSystem k).ext P Q).obj MP).obj MQ) i}
    {y₀ : ∀ i, Ext (((smoothPullbackSystem k).pull μUR).obj MW)
      ((((smoothExternalSystem k).ext U R).obj MU).obj MR) i}
    {x₁ : ∀ i, Ext (((smoothPullbackSystem k).pull μQR).obj MV)
      ((((smoothExternalSystem k).ext Q R).obj MQ).obj MR) i}
    {y₁ : ∀ i, Ext (((smoothPullbackSystem k).pull μPV).obj MW')
      ((((smoothExternalSystem k).ext P V).obj MP).obj MV) i}
    {α₀ : MW ⟶ MW'}
    {x : ∀ i, Ext ((modulePullback m₁).obj NU) (((externalProduct p q).obj NP).obj NQ) i}
    {y : ∀ i, Ext ((modulePullback m₂).obj NW) (((externalProduct u r).obj NU).obj NR) i}
    {x' : ∀ i, Ext ((modulePullback m₃).obj NV) (((externalProduct q r).obj NQ).obj NR) i}
    {y' : ∀ i, Ext ((modulePullback m₄).obj NW') (((externalProduct p v).obj NP).obj NV) i}
    {α : NW ⟶ NW'} (hx : HEq x₀ x) (hy : HEq y₀ y) (hx' : HEq x₁ x') (hy' : HEq y₁ y')
    (hα : HEq α₀ α)
    (h : AreAssociated (smoothAssociatorSystem k) μPQ μUR μQR μPV hμ x₀ y₀ x₁ y₁ α₀)
    (hP : P.toOver = p := by rfl) (hQ : Q.toOver = q := by rfl) (hR : R.toOver = r := by rfl)
    (hU : U.toOver = u := by rfl) (hV : V.toOver = v := by rfl) (hW : W.toOver = w := by rfl)
    (h₁ : HEq μPQ.map m₁ := by rfl) (h₂ : HEq μUR.map m₂ := by rfl)
    (h₃ : HEq μQR.map m₃ := by rfl) (h₄ : HEq μPV.map m₄ := by rfl)
    (eP : HEq MP NP := by rfl) (eQ : HEq MQ NQ := by rfl) (eR : HEq MR NR := by rfl)
    (eU : HEq MU NU := by rfl) (eV : HEq MV NV := by rfl) (eW : HEq MW NW := by rfl)
    (eW' : HEq MW' NW' := by rfl) :
    IsAssociatedPairings externalProduct (fun X Y => externalPairing X Y) m₁ m₂ m₃ m₄ hm x y x'
      y' α := by
  subst hP hQ hR hU hV hW eP eQ eR eU eV eW eW' hα
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq h₃
  obtain rfl := eq_of_heq h₄
  have : PreservesFiniteLimits (modulePullback (X := (P.toOver ⨯ Q.toOver) ⨯ R.toOver)
      (Y := U.toOver ⨯ R.toOver) ((smoothExternalSystem k).tmap μPQ (𝟙 R)).map) :=
    SmoothSpace.preservesFiniteLimits_pullback _
  have : PreservesFiniteColimits (modulePullback (X := (P.toOver ⨯ Q.toOver) ⨯ R.toOver)
      (Y := U.toOver ⨯ R.toOver) ((smoothExternalSystem k).tmap μPQ (𝟙 R)).map) :=
    SmoothSpace.preservesFiniteColimits_pullback _
  have : PreservesFiniteLimits (modulePullback (X := P.toOver ⨯ (Q.toOver ⨯ R.toOver))
      (Y := P.toOver ⨯ V.toOver) ((smoothExternalSystem k).tmap (𝟙 P) μQR).map) :=
    SmoothSpace.preservesFiniteLimits_pullback _
  have : PreservesFiniteColimits (modulePullback (X := P.toOver ⨯ (Q.toOver ⨯ R.toOver))
      (Y := P.toOver ⨯ V.toOver) ((smoothExternalSystem k).tmap (𝟙 P) μQR).map) :=
    SmoothSpace.preservesFiniteColimits_pullback _
  have : PreservesFiniteLimits (modulePullback (X := (P.toOver ⨯ Q.toOver) ⨯ R.toOver)
      (Y := P.toOver ⨯ (Q.toOver ⨯ R.toOver)) ((smoothAssociatorSystem k).assocV P Q R).map) :=
    SmoothSpace.preservesFiniteLimits_pullback _
  have : PreservesFiniteColimits (modulePullback (X := (P.toOver ⨯ Q.toOver) ⨯ R.toOver)
      (Y := P.toOver ⨯ (Q.toOver ⨯ R.toOver)) ((smoothAssociatorSystem k).assocV P Q R).map) :=
    SmoothSpace.preservesFiniteColimits_pullback _
  refine isAssociatedPairings_of_comparisons (tmap_map _ _) (tmap_map _ _)
    (smoothAssociatorSystem_assocV _ _ _) (isPairingPullback_thetaLeft μPQ _ _)
    (isPairingPullback_thetaRight μQR _ _) (isPullbackComposition_compMap k _ μUR rfl _)
    (isPullbackComposition_compMap k _ μPV rfl _) (isPullbackComposition_compMap k _ _ hμ _)
    (isPairingAssociator_assocM _ _ _) (eq_of_eq_of_heq h ?_ ?_)
  · refine gradedComp_heq ?_ ?_
    · refine gradedPre_heq HEq.rfl ?_
      refine gradedPost_heq ?_ HEq.rfl
      exact gradedMap_heq HEq.rfl hy
    · refine gradedMap_heq ?_ hx
      exact bifunctorFlipObj_heq _ (hE := heq_of_eq (ext_eq _ _))
  · refine gradedPre_heq HEq.rfl ?_
    refine gradedPost_heq ?_ HEq.rfl
    refine gradedMap_heq HEq.rfl ?_
    refine gradedComp_heq ?_ ?_
    · refine gradedPre_heq HEq.rfl ?_
      refine gradedPost_heq ?_ HEq.rfl
      exact gradedMap_heq HEq.rfl hy'
    · refine gradedMap_heq ?_ hx'
      exact bifunctorObj_heq _ (hE := heq_of_eq (ext_eq _ _))

end Associated

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {ρ : MatrixRealisation k H}
  {P : HopfAlgebra.BorelTorus k H X}

/-- The multiplications of the graph spaces are associative in the system. -/
private theorem assocV_comp_graphMult (a b c d : ℕ) :
    (smoothAssociatorSystem k).assocV (graphSpace ρ c d) (graphSpace ρ b c) (graphSpace ρ a b) ≫
        (smoothExternalSystem k).tmap (𝟙 _) (graphMult ρ a b c) ≫ graphMult ρ a c d =
      (smoothExternalSystem k).tmap (graphMult ρ b c d) (𝟙 _) ≫ graphMult ρ a b d :=
  SmoothSpace.hom_ext <| by
    change _ ≫ ((smoothExternalSystem k).tmap (𝟙 _) (graphMult ρ a b c)).map ≫ _ =
      ((smoothExternalSystem k).tmap (graphMult ρ b c d) (𝟙 _)).map ≫ _
    rw [smoothAssociatorSystem_assocV, tmap_map, tmap_map]
    exact (graphComp_assoc ρ a b c d).symm

variable {hpent : (smoothAssociatorSystem k).IsPentagon}
  {U : (graphClassCategory ρ P (smoothAssociatorSystem k) hpent).pairing.Universal}
  {one : ρ.SatakeCategory P} {hone : satakeLevel ρ P one = 0}
  {β : ∀ {a b : ℕ} (_ : 0 < a) (_ : a < b),
    (U.product.tensor 0 a b).flip.obj
        ((satakeMember ρ P 0 a).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩) ≅
      windowModulesInclusion ρ P a b}
  {step : ∀ (b : ℕ) (_ : 0 < b) (A : ρ.SatakeCategory P) (hA : satakeLevel ρ P A ≤ b - 0),
    U.product.prod ((satakeMember ρ P b (b + 1)).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩)
        ((satakeMember ρ P 0 b).obj ⟨A, hA⟩) ≅
      (satakeMember ρ P 0 (b + 1)).obj
        ⟨A, Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_succ b) 0)⟩}
  {step_naturality : ∀ (b : ℕ) (hb : 0 < b)
    (A B : Window.Below (satakeLevel ρ P) (b - 0)) (f : A ⟶ B),
    U.product.wl _ ((satakeMember ρ P 0 b).map f) ≫ (step b hb B.1 B.2).hom =
      (step b hb A.1 A.2).hom ≫
        (satakeMember ρ P 0 (b + 1)).map (ObjectProperty.homMk f.hom)}
  (T : (satakeRealisation ρ P U.product one hone β step step_naturality).Closure)

set_option maxHeartbeats 1600000 in
-- the families of four windows are compared with external products over the graphs
/-- **The monoidal structure of a closure has a convolution pairing**, given at the windows with
large gaps by the families of the products. -/
theorem Internal.exists_isConvolutionPairing_closure :
    letI := T.monoidalCategory
    ∃ ψ, IsConvolutionPairing ρ P ψ ∧
      ∀ A B a b c (hB : a + (satakeLevel ρ P B + 2) ≤ b) (hA : b + (satakeLevel ρ P A + 2) ≤ c),
        HEq (ψ A B a b c)
          ((smoothAssociatorSystem k).memberFamily (graphSpace ρ)
            (moduleWindowLift ρ P) (graphMult ρ)
            (@codimensionKinds _ _ _ _ _ (graphSpace ρ) (moduleWindowLift ρ P)
              (graphMult ρ) fun b => jetsDimension k H (2 * b))
            hpent (@gradedPre_mem_codimensionKinds _ _ _ _ _ (graphSpace ρ)
              (moduleWindowLift ρ P) (graphMult ρ) fun b => jetsDimension k H (2 * b))
            (@gradedPost_mem_codimensionKinds _ _ _ _ _ (graphSpace ρ) (moduleWindowLift ρ P)
              (graphMult ρ) fun b => jetsDimension k H (2 * b))
            T (L' := fun {_ _} h => memberFunctor ρ P h) (fun h => satakeMemberIso ρ P h)
            (A := A) (B := B) (a := a) (b := b) (c := c) hB hA) := by
  letI := T.monoidalCategory
  have hex : ∀ (A B : ρ.SatakeCategory P) (a b c : ℕ)
      (hB : a + (satakeLevel ρ P B + 2) ≤ b) (hA : b + (satakeLevel ρ P A + 2) ≤ c),
      ∃ x : ∀ n, Ext ((modulePullback (graphComp ρ a b c)).obj
          ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n,
        HEq ((smoothAssociatorSystem k).memberFamily (graphSpace ρ)
          (moduleWindowLift ρ P) (graphMult ρ)
          (@codimensionKinds _ _ _ _ _ (graphSpace ρ) (moduleWindowLift ρ P)
            (graphMult ρ) fun b => jetsDimension k H (2 * b))
          hpent (@gradedPre_mem_codimensionKinds _ _ _ _ _ (graphSpace ρ)
            (moduleWindowLift ρ P) (graphMult ρ) fun b => jetsDimension k H (2 * b))
          (@gradedPost_mem_codimensionKinds _ _ _ _ _ (graphSpace ρ) (moduleWindowLift ρ P)
            (graphMult ρ) fun b => jetsDimension k H (2 * b))
          T (L' := fun {_ _} h => memberFunctor ρ P h) (fun h => satakeMemberIso ρ P h)
          (A := A) (B := B) (a := a) (b := b) (c := c) hB hA) x :=
    fun A B a b c hB hA => exists_heq_family _ rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
  choose φ hφ using hex
  refine Exists.imp (fun ψ h => ⟨h.1, fun A B a b c hB hA =>
      (heq_of_eq (h.2 A B a b c hB hA)).trans (hφ A B a b c hB hA).symm⟩)
    (exists_isConvolutionPairing_of_families ρ P (fun A B a b c hB hA => T.lev_obj_le_sub hB hA) φ
    (fun A A' B B' f g a b c hB hA hB' hA' => ?_)
    (fun A B a b c hB hA Y hY hY' => ?_)
    (fun A B D a b c e hD hB hA _ _ => ?_))
  · refine eq_of_eq_of_heq
        ((smoothAssociatorSystem k).gradedPre_memberFamily (graphSpace ρ)
          (moduleWindowLift ρ P) (graphMult ρ)
          (@codimensionKinds _ _ _ _ _ (graphSpace ρ) (moduleWindowLift ρ P)
            (graphMult ρ) fun b => jetsDimension k H (2 * b))
          hpent (@gradedPre_mem_codimensionKinds _ _ _ _ _ (graphSpace ρ)
            (moduleWindowLift ρ P) (graphMult ρ) fun b => jetsDimension k H (2 * b))
          (@gradedPost_mem_codimensionKinds _ _ _ _ _ (graphSpace ρ) (moduleWindowLift ρ P)
            (graphMult ρ) fun b => jetsDimension k H (2 * b))
          T (L' := fun {_ _} h => memberFunctor ρ P h) (fun h => satakeMemberIso ρ P h)
          f g hB hA hB' hA')
        ?_ ?_
    · refine gradedPre_heq ?_ (hφ A' B' a b c hB' hA')
      refine map_heq _ ?_
      exact comp_map_heq _ _
    · refine gradedPost_heq (hφ A B a b c hB hA) ?_
      refine emap_heq _ ?_ ?_ (hE := heq_of_eq (ext_eq _ _)) <;> exact comp_map_heq _ _
  · have hY'' := (windowModules_iff (P := P) (show a ≤ c by omega)).2 ⟨hY, hY'⟩
    have hK : HEq
        (codimensionKinds (graphSpace ρ) (moduleWindowLift ρ P) (graphMult ρ)
          (fun b => jetsDimension k H (2 * b)) (⟨Y, hY''⟩ : (windowModules ρ P a c).FullSubcategory)
          ((memberFunctor ρ P (show b ≤ c by omega)).obj
            ⟨A, show satakeLevel ρ P A ≤ c - b by omega⟩)
          ((memberFunctor ρ P (show a ≤ b by omega)).obj
            ⟨B, show satakeLevel ρ P B ≤ b - a by omega⟩))
        (SetLike.coe (codimensionClasses (graphComp ρ a b c) (jetsDimension k H (2 * b))
          ((graphLift ρ a c).obj Y) (liftPair ρ P A B a b c))) :=
      codimensionClasses_heq rfl HEq.rfl _ rfl HEq.rfl
    refine bijOn_gradedPre_of_heq
      ((smoothAssociatorSystem k).bijOn_memberFamily (graphSpace ρ)
        (moduleWindowLift ρ P) (graphMult ρ)
        (@codimensionKinds _ _ _ _ _ (graphSpace ρ) (moduleWindowLift ρ P)
          (graphMult ρ) fun b => jetsDimension k H (2 * b))
        hpent (@gradedPre_mem_codimensionKinds _ _ _ _ _ (graphSpace ρ)
          (moduleWindowLift ρ P) (graphMult ρ) fun b => jetsDimension k H (2 * b))
        (@gradedPost_mem_codimensionKinds _ _ _ _ _ (graphSpace ρ) (moduleWindowLift ρ P)
          (graphMult ρ) fun b => jetsDimension k H (2 * b))
        T (L' := fun {_ _} h => memberFunctor ρ P h) (fun h => satakeMemberIso ρ P h)
        (A := A) (B := B) hB hA ⟨Y, hY''⟩
        (isEven_of_heq hK fun x hx => isEven_of_mem_codimensionClasses_graphComp ρ a b c b hx))
      (fun f : Y ⟶ StableSystem.obj (A ⊗ B).obj c =>
        (ObjectProperty.homMk f : (⟨Y, hY''⟩ : (windowModules ρ P a c).FullSubcategory) ⟶
          (memberFunctor ρ P (show a ≤ c by omega)).obj ⟨A ⊗ B, T.lev_obj_le_sub hB hA⟩))
      ⟨fun f g h => congrArg InducedCategory.Hom.hom h, fun f => ⟨f.hom, rfl⟩⟩
      (fun f => ?_) (hφ A B a b c hB hA) hK
    refine map_heq _ ?_
    exact comp_map_heq _ _
  · refine isAssociatedPairings_of_classes (assocV_comp_graphMult a b c e)
      (hφ A B b c e hB hA) (hφ (A ⊗ B) D a b e hD (T.gap_obj_le hB hA))
      (hφ B D a b c hD hB) (hφ A (B ⊗ D) a c e (T.gap_obj_le hD hB) hA) ?_
      (areAssociated_memberFamily (smoothAssociatorSystem k) (graphSpace ρ)
        (moduleWindowLift ρ P) (graphMult ρ)
        (@codimensionKinds _ _ _ _ _ (graphSpace ρ) (moduleWindowLift ρ P)
          (graphMult ρ) fun b => jetsDimension k H (2 * b))
        hpent (@gradedPre_mem_codimensionKinds _ _ _ _ _ (graphSpace ρ)
          (moduleWindowLift ρ P) (graphMult ρ) fun b => jetsDimension k H (2 * b))
        (@gradedPost_mem_codimensionKinds _ _ _ _ _ (graphSpace ρ) (moduleWindowLift ρ P)
          (graphMult ρ) fun b => jetsDimension k H (2 * b))
        T (L' := fun {_ _} h => memberFunctor ρ P h) (fun h => satakeMemberIso ρ P h)
        hD hB hA (assocV_comp_graphMult a b c e))
    exact comp_map_heq _ _

end LanglandsSatake

end
