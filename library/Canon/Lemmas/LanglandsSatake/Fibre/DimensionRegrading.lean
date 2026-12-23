import Canon.LanglandsStatement.TotalPushforward
import Canon.Lemmas.Homology.ExtExternalTotal
import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalClassUnique
import Canon.Lemmas.LanglandsStatement.Semipurity.PartVanishing

/-!
# Classes out of the structure module and the total pushforward to the point

For a smooth quasi-compact `X` the total pushforward `⊕_e ∏_n Ext^{n+e}(O_n, M)` to the point is
the total group `⊕_p Ext^p(O_X, M)`, regraded: the part of dimension `n` of a class of degree `p`
has degree `p - n`. This is natural in `M`, and the cup product by a class becomes composition
with it.

## Main definitions

* `LanglandsSatake.classesEquiv`: the comparison.

## Main results

* `LanglandsSatake.classesEquiv_map`, `LanglandsSatake.classesEquiv_cup`: naturality and cup
  products.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement
open scoped DirectSum

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  (M : SheafOfModules.{u} (differentialOperatorSheaf X))

omit [CharZero k] in
/-- The parts of two different dimensions have no extensions. -/
theorem subsingleton_ext_parts {n m : ℕ} (h : n ≠ m) (j : ℕ) :
    Subsingleton (Ext (structureModuleOfDim X n) (structureModuleOfDim X m) j) := by
  obtain ⟨U, hd, hc⟩ := Semipurity.exists_opens_compl_dimensionLocus (X := X) m
  exact subsingleton_of_forall_eq 0 (ext_eq_zero_of_disjoint_stalks hd hc
    (fun x hx => isZero_stalkAb_sectionsSupportedIn _
      fun hx' => h (dimensionLocus_unique hx' hx)) j _
    fun x hx => isZero_stalkAb_sectionsSupportedIn _ hx)

omit [CharZero k] [Smooth X.hom] in
/-- The classes out of an empty part vanish. -/
theorem subsingleton_intExt_part {n : ℕ} (h : dimensionLocus X n = ⊥) (i : ℤ) :
    Subsingleton (IntExt (structureModuleOfDim X n) M i) :=
  subsingleton_of_forall_eq 0 fun φ => funext fun m =>
    (Ext.mk₀_id_comp (φ m)).symm.trans (by
      rw [(IsZero.iff_id_eq_zero _).1 (isZero_sectionsSupportedIn _ h), Ext.mk₀_zero, Ext.zero_comp]
      rfl)

/-- The part of dimension `n` of a class of degree `p`. -/
def partClass (n p : ℕ) :
    Ext (structureModule X) M p →ₗ[k]
      IntExt (structureModuleOfDim X n) M ((n : ℤ) + ((p : ℤ) - n)) :=
  LinearMap.pi fun m =>
    (Ext.mk₀ (sectionsSupportedInι (structureModule X) (dimensionLocus X n))).precompOfLinear k M
      (show 0 + p = m.1 by have := m.2; omega)

/-- A class on the part of dimension `n` as a class out of the structure module. -/
def extendPart (n : ℕ) (e : ℤ) :
    IntExt (structureModuleOfDim X n) M ((n : ℤ) + e) →ₗ[k]
      ⨁ p, Ext (structureModule X) M p :=
  if h : 0 ≤ (n : ℤ) + e then
    DirectSum.lof k ℕ (fun p => Ext (structureModule X) M p) ((n : ℤ) + e).toNat ∘ₗ
      (Ext.mk₀ (structureModuleRetraction X n)).precompOfLinear k M (zero_add _) ∘ₗ
        LinearMap.proj
          (⟨((n : ℤ) + e).toNat, Int.toNat_of_nonneg h⟩ : { m : ℕ // (m : ℤ) = (n : ℤ) + e })
  else 0

omit [CharZero k] in
/-- `extendPart` in the degree where it lives. -/
theorem extendPart_apply {n p : ℕ} {e : ℤ} (hp : (p : ℤ) = n + e)
    (x : IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) :
    extendPart X M n e x = DirectSum.lof k ℕ (fun p => Ext (structureModule X) M p) p
      ((Ext.mk₀ (structureModuleRetraction X n)).comp (x ⟨p, hp⟩) (zero_add p)) := by
  have h : 0 ≤ (n : ℤ) + e := by omega
  obtain rfl : p = ((n : ℤ) + e).toNat := by omega
  rw [extendPart, dif_pos h]
  rfl

/-- An element of one degree and one dimension in the total pushforward. -/
def ofPart (n : ℕ) (e : ℤ) :
    IntExt (structureModuleOfDim X n) M ((n : ℤ) + e) →ₗ[k] (totalPointPushforward X).obj M :=
  (DirectSum.lof k ℤ (fun e => ∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) e) ∘ₗ
    LinearMap.single k (fun n : ℕ => IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) n

/-- An element of one degree and one dimension, spelled out. -/
theorem ofPart_apply (n : ℕ) (e : ℤ) (x : IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) :
    ofPart X M n e x = DirectSum.lof k ℤ
      (fun e => ∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) e (Pi.single n x) :=
  rfl

/-- Elements in equal degrees. -/
theorem ofPart_congr {n : ℕ} {e e' : ℤ} (he : e' = e)
    (x : IntExt (structureModuleOfDim X n) M ((n : ℤ) + e))
    (y : IntExt (structureModuleOfDim X n) M ((n : ℤ) + e'))
    (h : ∀ m, y m = x ⟨m.1, by rw [m.2, he]⟩) : ofPart X M n e' y = ofPart X M n e x := by
  subst he
  rw [show y = x from funext h]

variable [QuasiCompact X.hom]

/-- A finite set of natural numbers containing the dimensions that occur. -/
def occurringDimensions : Finset ℕ :=
  (exists_dimensionLocus_le X).choose

omit [CharZero k] in
/-- Off it the parts are empty. -/
theorem dimensionLocus_eq_bot_of_notMem {n : ℕ} (h : n ∉ occurringDimensions X) :
    dimensionLocus X n = ⊥ :=
  (exists_dimensionLocus_le X).choose_spec n h

/-- The classes out of the structure module in the total pushforward. -/
def totalOfClasses :
    (⨁ p, Ext (structureModule X) M p) →ₗ[k] (totalPointPushforward X).obj M :=
  DirectSum.toModule k ℕ _ fun p => ∑ n ∈ occurringDimensions X,
    ofPart X M n ((p : ℤ) - n) ∘ₗ partClass X M n p

/-- The classes of families of parts. -/
def classesOfParts :
    (⨁ e : ℤ, ∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) →ₗ[k]
      ⨁ p, Ext (structureModule X) M p :=
  DirectSum.toModule k ℤ _ fun e => ∑ n ∈ occurringDimensions X,
    extendPart X M n e ∘ₗ
      LinearMap.proj (φ := fun n : ℕ => IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) n

/-- The total pushforward as classes out of the structure module. -/
def classesOfTotal :
    (totalPointPushforward X).obj M →ₗ[k] ⨁ p, Ext (structureModule X) M p :=
  classesOfParts X M

/-- The sum over the degrees and the dimensions of the classes of the parts. -/
theorem classesOfTotal_lof (e : ℤ)
    (x : ∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) :
    classesOfTotal X M (DirectSum.lof k ℤ
      (fun e => ∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) e x) =
      ∑ n ∈ occurringDimensions X, extendPart X M n e (x n) := by
  refine Eq.trans (b := classesOfParts X M (DirectSum.lof k ℤ
    (fun e => ∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) e x)) rfl ?_
  rw [classesOfParts, DirectSum.toModule_lof, LinearMap.sum_apply]
  rfl

/-- A homogeneous element concentrated in one dimension, as a class. -/
theorem classesOfTotal_ofPart (n : ℕ) (e : ℤ)
    (x : IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) :
    classesOfTotal X M (ofPart X M n e x) = extendPart X M n e x := by
  rw [ofPart_apply, classesOfTotal_lof]
  refine (Finset.sum_eq_single n (fun m _ hm => ?_) fun hn => ?_).trans ?_
  · rw [Pi.single_eq_of_ne hm, map_zero]
  · have := subsingleton_intExt_part X M (dimensionLocus_eq_bot_of_notMem X hn) ((n : ℤ) + e)
    rw [Pi.single_eq_same, Subsingleton.elim x 0, map_zero]
  · rw [Pi.single_eq_same]

/-- A homogeneous element is the sum of its parts. -/
theorem sum_ofPart (e : ℤ)
    (x : ∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) :
    ∑ n ∈ occurringDimensions X, ofPart X M n e (x n) = DirectSum.lof k ℤ
      (fun e => ∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) e x := by
  refine ((map_sum (DirectSum.lof k ℤ
    (fun e => ∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) e)
    (fun n => Pi.single n (x n)) _).symm).trans (congrArg _ ?_)
  funext m
  rw [Finset.sum_apply]
  by_cases hm : m ∈ occurringDimensions X
  · exact (Finset.sum_eq_single m (fun n _ hn => Pi.single_eq_of_ne (Ne.symm hn) _)
      fun h => (h hm).elim).trans
      (Pi.single_eq_same (M := fun n : ℕ => IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) m
        (x m))
  · have := subsingleton_intExt_part X M (dimensionLocus_eq_bot_of_notMem X hm) ((m : ℤ) + e)
    exact this.elim _ _

/-- A class goes to the sum of its parts. -/
theorem totalOfClasses_lof (p : ℕ) (a : Ext (structureModule X) M p) :
    totalOfClasses X M (DirectSum.lof k ℕ _ p a) = ∑ n ∈ occurringDimensions X,
      ofPart X M n ((p : ℤ) - n) (partClass X M n p a) := by
  rw [totalOfClasses, DirectSum.toModule_lof, LinearMap.sum_apply]
  rfl

/-- The class of an element of one dimension goes back to it. -/
theorem totalOfClasses_extendPart (n : ℕ) (e : ℤ)
    (x : IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) :
    totalOfClasses X M (extendPart X M n e x) =
      ofPart X M n e x := by
  by_cases h : 0 ≤ (n : ℤ) + e
  swap
  · have : IsEmpty { m : ℕ // (m : ℤ) = (n : ℤ) + e } := ⟨fun m => h (by have := m.2; omega)⟩
    rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero]
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = n + e := ⟨_, Int.toNat_of_nonneg h⟩
  rw [extendPart_apply X M hp, totalOfClasses_lof]
  refine (Finset.sum_eq_single n (fun m _ hm => ?_) fun hn => ?_).trans ?_
  · have : partClass X M m p
        ((Ext.mk₀ (structureModuleRetraction X n)).comp (x ⟨p, hp⟩) (zero_add p)) = 0 := by
      funext l
      obtain ⟨l, hl⟩ := l
      obtain rfl : l = p := by omega
      simp [partClass, Ext.mk₀_comp_mk₀_assoc, sectionsSupportedInι_retraction_of_ne hm]
    rw [this, map_zero]
  · have := subsingleton_intExt_part X M (dimensionLocus_eq_bot_of_notMem X hn)
      ((n : ℤ) + ((p : ℤ) - n))
    rw [Subsingleton.elim (partClass X M n p _) 0, map_zero]
  · refine ofPart_congr X M (by omega) x _ fun l => ?_
    obtain ⟨l, hl⟩ := l
    obtain rfl : l = p := by omega
    simp [partClass, Ext.mk₀_comp_mk₀_assoc, sectionsSupportedInι_retraction_self]

/-- The total pushforward is a summand of the classes. -/
theorem totalOfClasses_classesOfTotal (z : (totalPointPushforward X).obj M) :
    totalOfClasses X M (classesOfTotal X M z) = z := by
  suffices h : totalOfClasses X M ∘ₗ classesOfTotal X M = LinearMap.id from
    LinearMap.congr_fun h z
  refine DirectSum.linearMap_ext k fun e => LinearMap.ext
    fun (x : ∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) => ?_
  change totalOfClasses X M (classesOfTotal X M (DirectSum.lof k ℤ
    (fun e => ∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) e x)) =
    DirectSum.lof k ℤ (fun e => ∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) e x
  rw [← sum_ofPart X M e x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [classesOfTotal_ofPart, totalOfClasses_extendPart]

/-- A class is the sum of its parts. -/
theorem classesOfTotal_totalOfClasses (a : ⨁ p, Ext (structureModule X) M p) :
    classesOfTotal X M (totalOfClasses X M a) = a := by
  suffices h : classesOfTotal X M ∘ₗ totalOfClasses X M = LinearMap.id from
    LinearMap.congr_fun h a
  refine DirectSum.linearMap_ext k fun p => LinearMap.ext fun a => ?_
  change classesOfTotal X M (totalOfClasses X M (DirectSum.lof k ℕ _ p a)) =
    DirectSum.lof k ℕ (fun p => Ext (structureModule X) M p) p a
  rw [totalOfClasses_lof, map_sum]
  refine Eq.trans ?_ ((map_sum (DirectSum.lof k ℕ (fun p => Ext (structureModule X) M p) p) _
    (occurringDimensions X)).symm.trans (congrArg _ (sum_mk₀_comp_eq (occurringDimensions X)
      (dimensionProjection X) (sum_dimensionProjection X
        fun _ => dimensionLocus_eq_bot_of_notMem X) a)))
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [classesOfTotal_ofPart, extendPart_apply X M (p := p) (by omega)]
  simp [partClass, Ext.mk₀_comp_mk₀_assoc, structureModuleRetraction_sectionsSupportedInι]

/-- **The total pushforward to the point consists of the classes out of the structure module.** -/
def classesEquiv :
    (totalPointPushforward X).obj M ≃ₗ[k] ⨁ p, Ext (structureModule X) M p :=
  LinearEquiv.ofLinearMap (classesOfTotal X M) (totalOfClasses X M)
    (LinearMap.ext (classesOfTotal_totalOfClasses X M))
    (LinearMap.ext (totalOfClasses_classesOfTotal X M))

/-- An element of the total pushforward in the degree `e` and the dimension `n`. -/
theorem classesEquiv_ofPart {n p : ℕ} {e : ℤ} (hp : (p : ℤ) = n + e)
    (x : IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) :
    classesEquiv X M (ofPart X M n e x) =
      DirectSum.lof k ℕ (fun p => Ext (structureModule X) M p) p
        ((Ext.mk₀ (structureModuleRetraction X n)).comp (x ⟨p, hp⟩) (zero_add p)) :=
  (classesOfTotal_ofPart X M n e x).trans (extendPart_apply X M hp x)

variable {M}

/-- Linear maps out of the total pushforward agree when they do on the elements of one degree and
one dimension. -/
theorem totalPointPushforward_linearMap_ext {V : Type*} [AddCommGroup V] [Module k V]
    {f g : (totalPointPushforward X).obj M →ₗ[k] V}
    (h : ∀ (n : ℕ) (e : ℤ) (p : ℕ), (p : ℤ) = n + e →
      ∀ x : IntExt (structureModuleOfDim X n) M ((n : ℤ) + e),
        f (ofPart X M n e x) =
          g (ofPart X M n e x)) : f = g := by
  refine DirectSum.linearMap_ext k fun e => LinearMap.ext
    fun (x : ∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) => ?_
  change f (DirectSum.lof k ℤ
      (fun e => ∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) e x) =
    g (DirectSum.lof k ℤ (fun e => ∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) e x)
  rw [← sum_ofPart X M e x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hne : 0 ≤ (n : ℤ) + e
  · exact h n e _ (Int.toNat_of_nonneg hne) _
  · have : IsEmpty { m : ℕ // (m : ℤ) = (n : ℤ) + e } := ⟨fun m => hne (by have := m.2; omega)⟩
    rw [Subsingleton.elim (x n) 0, map_zero, map_zero, map_zero]

/-- The comparison is natural in the module. -/
theorem classesEquiv_map {N : SheafOfModules.{u} (differentialOperatorSheaf X)} (f : M ⟶ N)
    (z : (totalPointPushforward X).obj M) :
    classesEquiv X N (((totalPointPushforward X).map f).hom z) =
      DirectSum.lmap (fun p => (Ext.mk₀ f).postcompOfLinear k _ (add_zero p))
        (classesEquiv X M z) := by
  suffices h : (classesEquiv X N).toLinearMap ∘ₗ ((totalPointPushforward X).map f).hom =
      DirectSum.lmap (fun p => (Ext.mk₀ f).postcompOfLinear k _ (add_zero p)) ∘ₗ
        (classesEquiv X M).toLinearMap from LinearMap.congr_fun h z
  refine totalPointPushforward_linearMap_ext X fun n e p hp x => ?_
  have hmap : ((totalPointPushforward X).map f).hom (ofPart X M n e x) =
      ofPart X N n e (IntExt.postcomp (k := k) _ f _ x) := by
    refine (DirectSum.lmap_lof (fun e => ((pointPushforward X e).map f).hom) e _).trans
      (congrArg (DirectSum.lof k ℤ
        (fun e => ∀ n : ℕ, IntExt (structureModuleOfDim X n) N ((n : ℤ) + e)) e) ?_)
    exact funext fun m => Pi.apply_single
      (fun n => IntExt.postcomp (k := k) (structureModuleOfDim X n) f ((n : ℤ) + e))
      (fun _ => map_zero _) n x m
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hmap,
    classesEquiv_ofPart X N hp, classesEquiv_ofPart X M hp, DirectSum.lmap_lof]
  exact congrArg _ (Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add p)).symm

omit [CharZero k] in
/-- A class commutes with the retractions to the parts. -/
theorem classOfDim_retraction {a : ℕ} (c : Ext (structureModule X) (structureModule X) a) (n : ℕ) :
    (Ext.mk₀ (structureModuleRetraction X n)).comp (classOfDim X c n) (zero_add a) =
      c.comp (Ext.mk₀ (structureModuleRetraction X n)) (add_zero a) := by
  let w := c.comp (Ext.mk₀ (structureModuleRetraction X n)) (add_zero a)
  refine Eq.trans ?_ (sum_mk₀_comp_eq (occurringDimensions X) (dimensionProjection X)
    (sum_dimensionProjection X fun _ => dimensionLocus_eq_bot_of_notMem X) w)
  simp only [← structureModuleRetraction_sectionsSupportedInι (X := X), ← Ext.mk₀_comp_mk₀]
  simp only [Ext.comp_assoc_of_second_deg_zero, classOfDim]
  rw [Finset.sum_eq_single n (fun m _ hm => ?_) fun hn => ?_]
  · have := subsingleton_ext_parts X hm a
    change Ext.comp _ ((Ext.mk₀ _).comp w (zero_add a)) _ = 0
    exact (congrArg (fun z => Ext.comp _ z _) (Subsingleton.elim _ 0)).trans (Ext.comp_zero _ _ _ _ _)
  · rw [(isZero_sectionsSupportedIn _ (dimensionLocus_eq_bot_of_notMem X hn)).eq_of_tgt
      (structureModuleRetraction X n) 0, Ext.mk₀_zero, Ext.zero_comp]

/-- **The cup product with a class is composition with it.** -/
theorem classesEquiv_cup {a : ℕ} (c : Ext (structureModule X) (structureModule X) a)
    (z : (totalPointPushforward X).obj M) :
    classesEquiv X M (((pointPushforwardCup X c).app M).hom z) =
      ExtExternal.totalPrecomp k c M (classesEquiv X M z) := by
  suffices h : (classesEquiv X M).toLinearMap ∘ₗ ((pointPushforwardCup X c).app M).hom =
      ExtExternal.totalPrecomp k c M ∘ₗ (classesEquiv X M).toLinearMap from
    LinearMap.congr_fun h z
  refine totalPointPushforward_linearMap_ext X fun n e p hp x => ?_
  have hcup : ((pointPushforwardCup X c).app M).hom (ofPart X M n e x) =
      ofPart X M n (e + a) (cupInDegree X (classOfDim X c n) _ _ (by omega) M x) := by
    refine (Functor.integerSumShiftApp_lof _ _ M e _).trans (congrArg (DirectSum.lof k ℤ
      (fun e => ∀ n : ℕ, IntExt (structureModuleOfDim X n) M ((n : ℤ) + e)) (e + a)) ?_)
    exact funext fun m => Pi.apply_single
      (fun n => cupInDegree X (classOfDim X c n) ((n : ℤ) + e) ((n : ℤ) + (e + a)) (by omega) M)
      (fun _ => map_zero _) n x m
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hcup,
    classesEquiv_ofPart X M (n := n) (p := a + p) (e := e + a) (by omega),
    classesEquiv_ofPart X M hp, ExtExternal.totalPrecomp_lof k c M _ rfl]
  refine congrArg _ ?_
  have hx : cupInDegree X (classOfDim X c n) ((n : ℤ) + e) ((n : ℤ) + (e + a)) (by omega) M x
      ⟨a + p, by push_cast; omega⟩ = (classOfDim X c n).comp (x ⟨p, hp⟩) rfl := by
    simp only [cupInDegree, LinearMap.pi_apply, dif_pos (Nat.le_add_right a p)]
    have : ∀ q (hq : q = p) (h : a + q = a + p),
        (classOfDim X c n).comp (x ⟨q, by rw [hq, hp]⟩) h =
          (classOfDim X c n).comp (x ⟨p, hp⟩) rfl := by
      rintro q rfl h
      rfl
    exact this _ (Nat.add_sub_cancel_left a p) (by omega)
  rw [hx, ← Ext.comp_assoc _ _ _ (zero_add a) rfl (show 0 + a + p = a + p by omega),
    classOfDim_retraction,
    Ext.comp_assoc_of_second_deg_zero]

end LanglandsSatake

end
