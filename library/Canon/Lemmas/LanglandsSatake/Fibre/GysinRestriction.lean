import Canon.Lemmas.LanglandsSatake.Convolution.GradedComp
import Canon.Lemmas.LanglandsSatake.Fibre.CupGysin
import Canon.Lemmas.LanglandsSatake.Fibre.FundamentalClassUnique
import Canon.Lemmas.LanglandsSatake.Semisimple.CohomologyLevel
import Canon.Lemmas.SatakeTheory.ClosedCohomology.AmbientCup

/-!
# Restriction of classes along a closed immersion of varieties

Let `g : X ⟶ Y` be a closed immersion of smooth varieties with a fundamental class `γ`. Every class
`c'` in `Ext(O_Y, O_Y)` has exactly one restriction `c` in `Ext(O_X, O_X)`, the class with
`γ ∪ c = c' ∪ γ`, and the Gysin map carries the cup products with a class on `X` to those with `c'`
exactly when that class is the restriction of `c'`.

## Main results

* `LanglandsSatake.existsUnique_restriction_of_isFundamentalClass`: the restriction of a class.
* `LanglandsSatake.pointPushforwardCup_comp_totalGysinMap_iff`: the projection formula.
* `LanglandsSatake.pointPushforwardCup_injective`: cup products determine the class.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian DerivedGeometry ClassicalLanglands
  LanglandsStatement

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Y.hom]

/-- A class on `X` moves past the projection to the components of one dimension. -/
theorem class_comp_retraction {a : ℕ} (c : Ext (structureModule X) (structureModule X) a)
    (n : ℕ) : c.comp (Ext.mk₀ (structureModuleRetraction X n)) (add_zero a) =
      (Ext.mk₀ (structureModuleRetraction X n)).comp (classOfDim X c n) (zero_add a) := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  obtain ⟨θ, hθ⟩ := exists_natTrans_app_structureModule (dimensionProjection X n)
  have hc : c.comp (Ext.mk₀ (dimensionProjection X n)) (add_zero a) =
      (Ext.mk₀ (dimensionProjection X n)).comp c (zero_add a) :=
    hθ ▸ SatakeTheory.comp_app_eq_app_comp θ c
  rw [classOfDim, Ext.mk₀_comp_mk₀_assoc, structureModuleRetraction_sectionsSupportedInι,
    ← Ext.comp_assoc_of_third_deg_zero, ← hc, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
    ← structureModuleRetraction_sectionsSupportedInι, Category.assoc,
    sectionsSupportedInι_retraction_self, Category.comp_id]

variable [CharZero k] (g : X ⟶ Y) {d a m : ℕ}
  (γ : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) d)

/-- The parts of a class on `Y` composed with a class. -/
theorem gysinClassPart_class_comp (c : Ext (structureModule Y) (structureModule Y) a)
    (h : a + d = m) (p n : ℕ) :
    gysinClassPart (c.comp γ h) p n = (classOfDim Y c p).comp (gysinClassPart γ p n) h := by
  rw [gysinClassPart, gysinClassPart, Ext.comp_assoc_of_third_deg_zero,
    ← Ext.comp_assoc _ _ _ (zero_add a) h (by omega), SatakeTheory.ι_comp_class,
    Ext.comp_assoc_of_second_deg_zero]

variable [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)]

/-- The parts of a class composed with the image of a class on `X`. -/
theorem gysinClassPart_comp_map (c : Ext (structureModule X) (structureModule X) a)
    (h : d + a = m) (p n : ℕ) :
    gysinClassPart (γ.comp (c.mapExactFunctor (pushforwardDModule g)) h) p n =
      (gysinClassPart γ p n).comp
        ((classOfDim X c n).mapExactFunctor (pushforwardDModule g)) h := by
  have hr := congrArg (fun z => Ext.mapExactFunctor (pushforwardDModule g) z)
    (class_comp_retraction c n)
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀] at hr
  rw [gysinClassPart, gysinClassPart, Ext.comp_assoc _ _ _ (zero_add d) h (by omega),
    Ext.comp_assoc_of_third_deg_zero, hr, Ext.comp_assoc_of_second_deg_zero]

/-- In each degree composition with a class carries cup products to cup products. -/
theorem gysinInDegree_cup {O : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {O' : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {π : Ext O' ((pushforwardDModule g).obj O) d} {c : Ext O O a} {c' : Ext O' O' a}
    (hc : c'.comp π (rfl : a + d = a + d) =
      π.comp (c.mapExactFunctor (pushforwardDModule g)) (add_comm d a))
    {i i' j j' : ℤ} (h₁ : i + a = i') (h₂ : i' + d = j') (h₃ : i + d = j) (h₄ : j + a = j')
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (x : IntExt O M i) :
    gysinInDegree π i' j' h₂ M (cupInDegree X c i i' h₁ M x) =
      cupInDegree Y c' j j' h₄ _ (gysinInDegree π i j h₃ M x) := by
  rw [gysinInDegree_eq g π i' j' h₂, gysinInDegree_eq g π i j h₃, cupInDegree_eq c i i' h₁,
    cupInDegree_eq c' j j' h₄]
  exact funext fun m => comp_cup_eq (pushforwardDModule g) hc (by have := m.2; omega) x

/-- **The projection formula**: the Gysin map carries cup products with the restriction of a class
to cup products with the class. -/
theorem pointPushforwardCup_comp_totalGysinMap_of_comp_eq
    {c : Ext (structureModule X) (structureModule X) a}
    {c' : Ext (structureModule Y) (structureModule Y) a}
    (h : c'.comp γ (rfl : a + d = a + d) =
      γ.comp (c.mapExactFunctor (pushforwardDModule g)) (add_comm d a)) :
    pointPushforwardCup X c ≫ totalGysinMap γ =
      totalGysinMap γ ≫ Functor.whiskerLeft (pushforwardDModule g) (pointPushforwardCup Y c') := by
  refine natTrans_integerSum_ext (H := pointPushforward X) fun e M y => ?_
  refine ((congrArg ((totalGysinMap γ).app M).hom
    (SatakeTheory.pointPushforwardCup_lof_apply X c M e y)).trans (totalGysinMap_lof g γ _ M _)).trans
      (Eq.trans ?_ ((congrArg ((pointPushforwardCup Y c').app _).hom
        (totalGysinMap_lof g γ e M y)).trans
          (SatakeTheory.pointPushforwardCup_lof_apply Y c' _ e _)).symm)
  refine congrArg _ (funext fun p => ?_)
  unfold gysinPart
  split_ifs with hp
  · have hkey := (gysinClassPart_class_comp g γ c' rfl p (p - d)).symm.trans
      ((congrArg (fun z => gysinClassPart z p (p - d)) h).trans
        (gysinClassPart_comp_map g γ c (add_comm d a) p (p - d)))
    refine gysinInDegree_cup g hkey ?_ ?_ ?_ ?_ _
    all_goals omega
  · exact (map_zero _).symm

section Parts

variable [QuasiCompact X.hom]

omit [Smooth Y.hom] [CharZero k] [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] in
/-- A class is determined by its parts. -/
theorem ext_classOfDim {c c' : Ext (structureModule X) (structureModule X) a}
    (h : ∀ n, classOfDim X c n = classOfDim X c' n) : c = c' := by
  obtain ⟨s, hs⟩ := exists_dimensionLocus_le X
  have key : ∀ z : Ext (structureModule X) (structureModule X) a, z =
      ∑ n ∈ s, (Ext.mk₀ (structureModuleRetraction X n)).comp ((classOfDim X z n).comp
        (Ext.mk₀ (sectionsSupportedInι (structureModule X) (dimensionLocus X n))) (add_zero a))
          (zero_add a) := fun z => by
    refine (sum_comp_mk₀_eq s (dimensionProjection X) (sum_dimensionProjection X hs) z).symm.trans
      (Finset.sum_congr rfl fun n _ => ?_)
    rw [← structureModuleRetraction_sectionsSupportedInι, ← Ext.mk₀_comp_mk₀,
      ← Ext.comp_assoc_of_second_deg_zero, class_comp_retraction, Ext.comp_assoc_of_third_deg_zero]
  rw [key c, key c']
  simp only [h]

omit [Smooth Y.hom] [CharZero k] [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] in
/-- The parts of a class are arbitrary. -/
theorem exists_classOfDim_eq
    (b : ∀ n, Ext (structureModuleOfDim X n) (structureModuleOfDim X n) a) :
    ∃ c : Ext (structureModule X) (structureModule X) a, ∀ n, classOfDim X c n = b n := by
  obtain ⟨s, hs⟩ := exists_dimensionLocus_le X
  let f := fun m => (Ext.mk₀ (structureModuleRetraction X m)).comp ((b m).comp
    (Ext.mk₀ (sectionsSupportedInι (structureModule X) (dimensionLocus X m))) (add_zero a))
      (zero_add a)
  have hf : ∀ n m, classOfDim X (f m) n = (Ext.mk₀ (sectionsSupportedInι (structureModule X)
      (dimensionLocus X n) ≫ structureModuleRetraction X m)).comp ((b m).comp
        (Ext.mk₀ (sectionsSupportedInι (structureModule X) (dimensionLocus X m) ≫
          structureModuleRetraction X n)) (add_zero a)) (zero_add a) := fun n m => by
    rw [classOfDim, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc,
      Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
  refine ⟨∑ m ∈ s, f m, fun n => ?_⟩
  have hn : classOfDim X (∑ m ∈ s, f m) n = ∑ m ∈ s, classOfDim X (f m) n := by
    simp only [classOfDim, finset_sum_comp, comp_finset_sum]
  rw [hn]
  by_cases h : n ∈ s
  · rw [Finset.sum_eq_single_of_mem n h fun m _ hm => by
      rw [hf, sectionsSupportedInι_retraction_of_ne hm.symm, Ext.mk₀_zero, Ext.zero_comp],
      hf, sectionsSupportedInι_retraction_self, Ext.comp_mk₀_id, Ext.mk₀_id_comp]
  · have h0 := (IsZero.iff_id_eq_zero _).1
      (isZero_sectionsSupportedIn (structureModule X) (hs n h))
    rw [← Ext.mk₀_id_comp (b n), ← Ext.mk₀_id_comp (∑ m ∈ s, classOfDim X (f m) n)]
    simp only [structureModuleOfDim, h0, Ext.mk₀_zero, Ext.zero_comp]

/-- **Cup products determine the class.** -/
theorem pointPushforwardCup_injective :
    Function.Injective (pointPushforwardCup X (a := a)) := fun c c' h => by
  refine ext_classOfDim fun n => ?_
  let M := structureModuleOfDim X n
  let y₀ : IntExt M M ((n : ℤ) + -n) :=
    fun m => (show 0 = m.1 by have := m.2; omega) ▸ Ext.mk₀ (𝟙 M)
  let y : ∀ l : ℕ, IntExt (structureModuleOfDim X l) M ((l : ℤ) + -n) := Pi.single n y₀
  have hy : y n ⟨0, by omega⟩ = Ext.mk₀ (𝟙 M) := congrFun (Pi.single_eq_same
    (M := fun l : ℕ => IntExt (structureModuleOfDim X l) M ((l : ℤ) + -n)) n y₀) _
  have key : ∀ z : Ext (structureModule X) (structureModule X) a,
      cupInDegree X (classOfDim X z n) ((n : ℤ) + -n) ((n : ℤ) + (-n + a)) (by omega) M (y n)
        ⟨a + 0, by omega⟩ = classOfDim X z n := fun z => by
    rw [SatakeTheory.cupInDegree_add _ _ _ _ _ _ 0 (by omega), hy]
    exact Ext.comp_mk₀_id _
  have hc := congrArg (fun η => (η.app M).hom (DirectSum.lof k ℤ
    (fun e => ((pointPushforward X e).obj M : Type u)) (-n) y)) h
  have hn := congrFun (congrFun (DirectSum.of_injective
    (β := fun e => ((pointPushforward X e).obj M : Type u)) _
      ((SatakeTheory.pointPushforwardCup_lof_apply X c M (-n) y).symm.trans
        (hc.trans (SatakeTheory.pointPushforwardCup_lof_apply X c' M (-n) y)))) n) ⟨a + 0, by omega⟩
  exact (key c).symm.trans (hn.trans (key c'))

variable [QuasiCompact Y.hom] [IsClosedImmersion g.left]
  (hd : ∀ n, dimensionLocus X n ≤ g.left ⁻¹ᵁ dimensionLocus Y (n + d))

omit [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)] in
include hd in
/-- A class between the structure modules is determined by its parts, in every degree. -/
theorem ext_gysinClassPart_of_degree
    {z z' : Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) m}
    (h : ∀ n, gysinClassPart z (n + d) n = gysinClassPart z' (n + d) n) : z = z' := by
  let F := pushforwardDModule g
  obtain ⟨s, hs⟩ := exists_dimensionLocus_le X
  obtain ⟨t, ht⟩ := exists_dimensionLocus_le Y
  have key : ∀ y : Ext (structureModule Y) (F.obj (structureModule X)) m, y =
      ∑ n ∈ s, ∑ p ∈ t, (Ext.mk₀ (structureModuleRetraction Y p)).comp
        ((gysinClassPart y p n).comp (Ext.mk₀ (F.map (sectionsSupportedInι (structureModule X)
          (dimensionLocus X n)))) (add_zero m)) (zero_add m) := fun y => by
    refine (sum_comp_mk₀_eq s (fun n => F.map (dimensionProjection X n))
      (by rw [← Functor.map_sum, sum_dimensionProjection X hs, F.map_id]) y).symm.trans
        (Finset.sum_congr rfl fun n _ => (sum_mk₀_comp_eq t (dimensionProjection Y)
          (sum_dimensionProjection Y ht) _).symm.trans (Finset.sum_congr rfl fun p _ => ?_))
    rw [gysinClassPart, ← structureModuleRetraction_sectionsSupportedInι,
      ← structureModuleRetraction_sectionsSupportedInι, F.map_comp,
      ← Ext.mk₀_comp_mk₀_assoc, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero y,
      Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ _)]
  rw [key z, key z']
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun p _ => ?_
  have hp : gysinClassPart z p n = gysinClassPart z' p n := by
    by_cases hp : p = n + d
    · exact hp ▸ h n
    · rw [gysinClassPart_eq_zero g hd z hp, gysinClassPart_eq_zero g hd z' hp]
  rw [hp]

include hd in
/-- **Each class on `Y` has exactly one restriction to `X`**, the class whose image under the Gysin
map is the product with the fundamental class. -/
theorem existsUnique_restriction_of_isFundamentalClass (hγ : IsFundamentalClass γ)
    (c' : Ext (structureModule Y) (structureModule Y) a) :
    ∃! c : Ext (structureModule X) (structureModule X) a, c'.comp γ (rfl : a + d = a + d) =
      γ.comp (c.mapExactFunctor (pushforwardDModule g)) (add_comm d a) := by
  have hb := fun n => bijective_parts_of_isFundamentalClass g hγ n (structureModuleOfDim X n)
    (add_comm d a)
  choose b hb' using fun n => (hb n).2 (gysinClassPart (c'.comp γ (rfl : a + d = a + d)) (n + d) n)
  have key : ∀ c : Ext (structureModule X) (structureModule X) a, c'.comp γ (rfl : a + d = a + d) =
      γ.comp (c.mapExactFunctor (pushforwardDModule g)) (add_comm d a) ↔
        ∀ n, classOfDim X c n = b n := fun c => by
    refine ⟨fun h n => (hb n).1 ?_, fun h => ext_gysinClassPart_of_degree g hd fun n => ?_⟩
    · rw [hb' n, h, gysinClassPart_comp_map]
    · rw [gysinClassPart_comp_map, h n]
      exact (hb' n).symm
  obtain ⟨c, hc⟩ := exists_classOfDim_eq b
  exact ⟨c, (key c).2 hc, fun z hz => ext_classOfDim fun n => ((key z).1 hz n).trans (hc n).symm⟩

include hd in
/-- **The projection formula holds for restrictions only**: the Gysin map of a fundamental class
carries the cup products with a class on `X` to those with a class on `Y` exactly when the first is
the restriction of the second. -/
theorem pointPushforwardCup_comp_totalGysinMap_iff (hγ : IsFundamentalClass γ)
    {c : Ext (structureModule X) (structureModule X) a}
    {c' : Ext (structureModule Y) (structureModule Y) a} :
    pointPushforwardCup X c ≫ totalGysinMap γ =
        totalGysinMap γ ≫ Functor.whiskerLeft (pushforwardDModule g) (pointPushforwardCup Y c') ↔
      c'.comp γ (rfl : a + d = a + d) =
        γ.comp (c.mapExactFunctor (pushforwardDModule g)) (add_comm d a) := by
  refine ⟨fun h => ?_, pointPushforwardCup_comp_totalGysinMap_of_comp_eq g γ⟩
  obtain ⟨c₀, h₀, -⟩ := existsUnique_restriction_of_isFundamentalClass g γ hd hγ c'
  have := isIso_totalGysinMap hγ
  have h₁ := h.trans (pointPushforwardCup_comp_totalGysinMap_of_comp_eq g γ h₀).symm
  rwa [pointPushforwardCup_injective ((cancel_mono _).1 h₁)]

end Parts

end LanglandsSatake
