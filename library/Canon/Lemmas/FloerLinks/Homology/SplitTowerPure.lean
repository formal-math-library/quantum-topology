/-
The complex of the components of a split tower with pure pieces.
-/
import Canon.Lemmas.FloerLinks.Homology.PureTower
import Canon.Lemmas.FloerLinks.Homology.ShiftEdge
import Canon.Lemmas.FloerLinks.Homology.SplitTower
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.LinearAlgebra.Pi

/-!
# Split towers with pure pieces

An exact functor to modules sees each piece of a split tower in one degree, the height of the
piece plus a fixed offset.  If submodules `P x` of modules `V x` carry these values, with maps
`d x y` that agree there with the components of the tower, then the cohomology of the complex
filtered by the tower is that of the complex of the families in the `P x`, height by height, with
the differential given by `d`.

## Main definitions

* `FloerLinks.SplitTower.componentMap`

## Main results

* `FloerLinks.SplitTower.componentMap_eq_of_shiftEdge`
* `FloerLinks.SplitTower.sum_apply_apply_eq_zero`
* `FloerLinks.SplitTower.exists_componentComplex`
-/

universe w v u u' v'

open CategoryTheory Category Limits DerivedCategory

noncomputable section

namespace FloerLinks

/-- What a functor with a shift sequence makes of a map between shifts that are one apart. -/
theorem shiftMap_shiftEdge {D : Type*} [Category* D] [HasShift D ℤ] {A : Type*} [Category* A]
    (G : D ⥤ A) [G.ShiftSequence ℤ] {Y Y' : D} (f : Y ⟶ Y') (a a' : ℤ) (h : a' + 1 = a)
    (m m' n : ℤ) (hm : (1 : ℤ) + m = m') (hn : a + m = n) :
    G.shiftMap (shiftEdge f a a' h) m m' hm =
      (G.shiftIso a m n hn).hom.app Y ≫ (G.shift n).map f ≫
        (G.shiftIso a' m' n (by omega)).inv.app Y' := by
  simp only [Functor.shiftMap, shiftEdge, Functor.map_comp, assoc]
  rw [← G.shiftIso_hom_naturality_assoc a m n hn f,
    G.shiftIso_add'_hom_app 1 a' a h m m' n hm (by omega) Y']
  simp

namespace SplitTower

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {ι : Type} [Fintype ι] {ht : ι → ℤ} {B : CochainComplex C ℤ} (T : SplitTower ι ht B)
  {K : Type u'} [CommRing K] (E : C ⥤ ModuleCat.{v'} K) [E.Additive] [PreservesFiniteLimits E]
  [PreservesFiniteColimits E]

/-- The map between the values of two pieces that a component induces. -/
def componentMap (x y : ι) (m m' : ℤ) (hm : m + 1 = m') :
    E.obj ((homologyFunctor C m).obj (Q.obj (T.piece x))) ⟶
      E.obj ((homologyFunctor C m').obj (Q.obj (T.piece y))) :=
  E.map ((homologyFunctor C 0).shiftMap (T.component x y) m m' (by omega))

omit [PreservesFiniteLimits E] [PreservesFiniteColimits E] in
/-- **A component that is a multiple of a map between shifted objects induces that multiple of
the map of their values.** -/
theorem componentMap_eq_of_shiftEdge {x y : ι} {Y Y' : DerivedCategory C} {a a' : ℤ}
    {h : a' + 1 = a} (π : Q.obj (T.piece x) ≅ Y⟦a⟧) (π' : Q.obj (T.piece y) ≅ Y'⟦a'⟧)
    (f : Y ⟶ Y') (k : ℤ)
    (hc : T.component x y = k • (π.hom ≫ shiftEdge f a a' h ≫ π'.inv⟦(1 : ℤ)⟧' ))
    (m m' n : ℤ) (hm : m + 1 = m') (hn : a + m = n) :
    T.componentMap E x y m m' hm ≫ E.map ((homologyFunctor C m').map π'.hom ≫
        ((homologyFunctor C 0).shiftIso a' m' n (by omega)).hom.app Y') =
      k • (E.map ((homologyFunctor C m).map π.hom ≫
        ((homologyFunctor C 0).shiftIso a m n hn).hom.app Y) ≫
          E.map ((homologyFunctor C n).map f)) := by
  let G := homologyFunctor C 0
  have key : G.shiftMap (T.component x y) m m' (by omega) ≫ ((G.shift m').map π'.hom ≫
      (G.shiftIso a' m' n (by omega)).hom.app Y') =
      k • (((G.shift m).map π.hom ≫ (G.shiftIso a m n hn).hom.app Y) ≫ (G.shift n).map f) := by
    have h' := shiftMap_shiftEdge G f a a' h m m' n (by omega) hn
    rw [hc, Functor.shiftMap, Functor.map_zsmul, Preadditive.zsmul_comp, Preadditive.zsmul_comp]
    congr 1
    change G.shiftMap (π.hom ≫ shiftEdge f a a' h ≫ π'.inv⟦(1 : ℤ)⟧' ) m m' (by omega) ≫ _ = _
    rw [Functor.shiftMap_comp', Functor.shiftMap_comp, h']
    simp [← Functor.map_comp_assoc]
  refine (E.map_comp _ _).symm.trans (((congrArg (fun g => E.map g) key).trans
    ((E.map_zsmul).trans ?_)))
  exact congrArg (k • ·) (E.map_comp _ _)

variable (e : ℤ) {V : ι → Type v'} [∀ x, AddCommGroup (V x)] [∀ x, Module K (V x)]
  (P : ∀ x, Submodule K (V x))
  (φ : ∀ x, E.obj ((homologyFunctor C (ht x + e)).obj (Q.obj (T.piece x))) ≃ₗ[K] P x)

/-- The value of `E` in degree `m` at a complex. -/
private abbrev val (L : CochainComplex C ℤ) (m : ℤ) : ModuleCat.{v'} K :=
  E.obj ((homologyFunctor C m).obj (Q.obj L))

/-- The value of a map of complexes. -/
private abbrev valMap {L L' : CochainComplex C ℤ} (f : L ⟶ L') (m : ℤ) : val E L m ⟶ val E L' m :=
  E.map ((homologyFunctor C m).map (Q.map f))

omit [PreservesFiniteLimits E] [PreservesFiniteColimits E] in
private theorem valMap_total (r m : ℤ) (v : val E (T.gr r) m) :
    ∑ x, (valMap E (T.inj x r) m).hom ((valMap E (T.prj x r) m).hom v) = v := by
  have h := congrArg (fun g => valMap E g m) (T.total r)
  simp only [valMap, Functor.map_sum, Functor.map_comp, CategoryTheory.Functor.map_id] at h
  simpa [ModuleCat.hom_sum] using ConcreteCategory.congr_hom h v

omit [PreservesFiniteLimits E] [PreservesFiniteColimits E] in
private theorem isZero_val {L : CochainComplex C ℤ} (h : IsZero L) (m : ℤ) : IsZero (val E L m) :=
  E.map_isZero ((homologyFunctor C m).map_isZero (Q.map_isZero h))

omit [PreservesFiniteLimits E] [PreservesFiniteColimits E] in
/-- A quotient has values only in the degree of its height. -/
private theorem isZero_val_gr
    (hpure : ∀ x m, m ≠ ht x + e → IsZero (E.obj ((homologyFunctor C m).obj (Q.obj (T.piece x)))))
    (r m : ℤ) (hm : m ≠ r + e) : IsZero (val E (T.gr r) m) := by
  refine @ModuleCat.isZero_of_subsingleton _ _ _ (subsingleton_of_forall_eq 0 fun v => ?_)
  rw [← valMap_total T E r m v]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases h : ht x = r
  · have := ModuleCat.subsingleton_of_isZero (hpure x m (by omega))
    rw [Subsingleton.elim ((valMap E (T.prj x r) m).hom v) 0, map_zero]
  · simp [valMap, T.inj_eq_zero x r h]

/-- The families of height `r`. -/
private abbrev heightPiece (r : ℤ) : Submodule K (∀ x, V x) :=
  Submodule.pi Set.univ fun x => if ht x = r then P x else ⊥

/-- The identification `φ`, at any name of the height. -/
private def readout (x : ι) (r : ℤ) (h : ht x = r) : val E (T.piece x) (r + e) ≃ₗ[K] P x := by
  subst h
  exact φ x

omit [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E] in
private theorem readout_self (x : ι) : readout T E e P φ x (ht x) rfl = φ x := rfl

/-- The coordinate at a piece of a value of a quotient. -/
private def coord (x : ι) (r : ℤ) : val E (T.gr r) (r + e) →ₗ[K] V x :=
  if h : ht x = r then
    (P x).subtype ∘ₗ (readout T E e P φ x r h).toLinearMap ∘ₗ
      (valMap E (T.prj x r) (r + e)).hom
  else 0

/-- The value of a quotient with one coordinate. -/
private def colift (x : ι) (r : ℤ) : P x →ₗ[K] val E (T.gr r) (r + e) :=
  if h : ht x = r then
    (valMap E (T.inj x r) (r + e)).hom ∘ₗ (readout T E e P φ x r h).symm.toLinearMap
  else 0

omit [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E] in
private theorem coord_of_eq {x : ι} {r : ℤ} (h : ht x = r) (v : val E (T.gr r) (r + e)) :
    coord T E e P φ x r v =
      (readout T E e P φ x r h ((valMap E (T.prj x r) (r + e)).hom v) : V x) := by
  simp [coord, h]

omit [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E] in
private theorem coord_of_ne {x : ι} {r : ℤ} (h : ht x ≠ r) : coord T E e P φ x r = 0 :=
  dif_neg h

omit [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E] in
private theorem colift_of_eq {x : ι} {r : ℤ} (h : ht x = r) (v : P x) :
    colift T E e P φ x r v =
      (valMap E (T.inj x r) (r + e)).hom ((readout T E e P φ x r h).symm v) := by
  simp [colift, h]

omit [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E] in
private theorem coord_mem (x : ι) (r : ℤ) (v : val E (T.gr r) (r + e)) :
    coord T E e P φ x r v ∈ if ht x = r then P x else ⊥ := by
  by_cases h : ht x = r
  · rw [if_pos h, coord_of_eq T E e P φ h]
    exact Submodule.coe_mem _
  · simp [coord_of_ne T E e P φ h]

omit [Fintype ι] in
private theorem apply_mem {r : ℤ} (u : heightPiece (ht := ht) P r) (x : ι) :
    (u : ∀ x, V x) x ∈ P x := by
  have h := Submodule.mem_pi.1 u.2 x (Set.mem_univ x)
  split_ifs at h
  · exact h
  · rw [(Submodule.mem_bot K).1 h]
    exact zero_mem _

omit [PreservesFiniteLimits E] [PreservesFiniteColimits E] in
/-- A coordinate of a value with one coordinate. -/
private theorem coord_colift [DecidableEq ι] (x y : ι) (r : ℤ) (h : ht x = r) (v : P x) :
    coord T E e P φ y r (colift T E e P φ x r v) = Pi.single x (v : V x) y := by
  rw [colift_of_eq T E e P φ h]
  by_cases hxy : x = y
  · subst hxy
    rw [coord_of_eq T E e P φ h, Pi.single_eq_same]
    have := congrArg (fun g => valMap E g (r + e)) (T.inj_prj x r h)
    simp only [valMap, Functor.map_comp, CategoryTheory.Functor.map_id] at this
    rw [show (valMap E (T.prj x r) _).hom ((valMap E (T.inj x r) _).hom _) = _ from
      ConcreteCategory.congr_hom this _]
    simp
  · rw [Pi.single_eq_of_ne (Ne.symm hxy)]
    by_cases hy : ht y = r
    · have := congrArg (fun g => valMap E g (r + e)) (T.inj_prj_ne x y r hxy)
      simp only [valMap, Functor.map_comp, Functor.map_zero] at this
      rw [coord_of_eq T E e P φ hy,
        show (valMap E (T.prj y r) _).hom ((valMap E (T.inj x r) _).hom _) = _ from
          ConcreteCategory.congr_hom this _]
      simp
    · simp [coord_of_ne T E e P φ hy]

omit [PreservesFiniteLimits E] [PreservesFiniteColimits E] in
/-- A value is the sum of its coordinates. -/
private theorem sum_colift_coord (r : ℤ) (v : val E (T.gr r) (r + e)) :
    ∑ x, colift T E e P φ x r ⟨coord T E e P φ x r v, by
      by_cases h : ht x = r
      · rw [coord_of_eq T E e P φ h]; exact Submodule.coe_mem _
      · rw [coord_of_ne T E e P φ h]; exact zero_mem _⟩ = v := by
  refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (valMap_total T E r (r + e) v)
  by_cases h : ht x = r
  · rw [colift_of_eq T E e P φ h]
    congr 1
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (coord_of_eq T E e P φ h v)
  · simp [colift, h, valMap, T.inj_eq_zero x r h]

/-- The values of a quotient are the families of its height. -/
private def grEquiv (r : ℤ) : val E (T.gr r) (r + e) ≃ₗ[K] heightPiece (ht := ht) P r :=
  LinearEquiv.ofLinearMap
    ((LinearMap.pi fun x => coord T E e P φ x r).codRestrict _ fun v =>
      Submodule.mem_pi.2 fun x _ => coord_mem T E e P φ x r v)
    (∑ x, colift T E e P φ x r ∘ₗ
      ((LinearMap.proj x).comp (heightPiece (ht := ht) P r).subtype).codRestrict (P x)
        fun u => apply_mem P u x)
    (LinearMap.ext fun u => Subtype.ext <| funext fun y => by
      classical
      show coord T E e P φ y r ((∑ x, colift T E e P φ x r ∘ₗ _) u) = (u : ∀ x, V x) y
      rw [LinearMap.sum_apply, map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_)
        (Fintype.sum_pi_single y fun x => (u : ∀ x, V x) x)
      simp only [LinearMap.comp_apply]
      by_cases h : ht x = r
      · exact coord_colift T E e P φ x y r h _
      · have hu := Submodule.mem_pi.1 u.2 x (Set.mem_univ x)
        rw [if_neg h, Submodule.mem_bot] at hu
        simp [colift, h, hu])
    (LinearMap.ext fun v => by
      show (∑ x, colift T E e P φ x r ∘ₗ _) _ = v
      rw [LinearMap.sum_apply]
      exact sum_colift_coord T E e P φ r v)

/-- The connecting map of two quotients, in the form of a tower of complexes. -/
private theorem connecting_eq_pure (r r' : ℤ) (h : r + 1 = r') :
    PureTower.connecting (fun r => T.shortExact r (r + 1) rfl) r r' h = T.connecting r r' h := by
  subst h
  simp [connecting]

/-- The connecting maps between the values of two successive quotients. -/
private abbrev grDiff (r r' : ℤ) (h : r + 1 = r') :
    val E (T.gr r) (r + e) ⟶ val E (T.gr r') (r' + e) :=
  PureTower.differential E (fun r => T.shortExact r (r + 1) rfl) r r' h (r + e) (r' + e) (by omega)

omit [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E] in
private theorem componentMap_eq (x y : ι) (h : ht x + 1 = ht y) :
    T.componentMap E x y (ht x + e) (ht y + e) (by omega) =
      valMap E (T.inj x (ht x)) (ht x + e) ≫ grDiff T E e (ht x) (ht y) h ≫
        valMap E (T.prj y (ht y)) (ht y + e) := by
  have hx : T.component x y = Q.map (T.inj x (ht x)) ≫ T.connecting (ht x) (ht y) h ≫
      (Q.map (T.prj y (ht y)))⟦(1 : ℤ)⟧' := by
    have : ∀ s, ∀ hs : ht x + 1 = s, T.component x y = Q.map (T.inj x (ht x)) ≫
        T.connecting (ht x) s hs ≫ (Q.map (T.prj y s))⟦(1 : ℤ)⟧' := by
      rintro _ rfl
      rfl
    exact this _ h
  refine Eq.trans (congrArg (fun g => E.map g) ?_) ((E.map_comp _ _).trans
    (congrArg (_ ≫ ·) (E.map_comp _ _)))
  rw [hx, ← connecting_eq_pure, Functor.shiftMap_comp', Functor.shiftMap_comp]
  rfl

omit [PreservesFiniteLimits E] [PreservesFiniteColimits E] in
/-- The differential of the quotients has the components as matrix. -/
private theorem coord_grDiff (d : ∀ x y, V x →ₗ[K] V y)
    (hsupp : ∀ x y, ht y ≠ ht x + 1 → d x y = 0)
    (hd : ∀ x y (h : ht x + 1 = ht y) v, d x y (φ x v) =
      (φ y ((T.componentMap E x y (ht x + e) (ht y + e) (by omega)).hom v) : V y))
    (r r' : ℤ) (h : r + 1 = r') (y : ι) (v : val E (T.gr r) (r + e)) :
    coord T E e P φ y r' ((grDiff T E e r r' h).hom v) = ∑ x, d x y (coord T E e P φ x r v) := by
  by_cases hy : ht y = r'
  · subst hy
    conv_lhs => rw [← valMap_total T E r (r + e) v]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : ht x = r
    · subst hx
      rw [coord_of_eq T E e P φ rfl, coord_of_eq T E e P φ rfl, readout_self, readout_self,
        hd x y h, componentMap_eq T E e x y h]
      simp
    · simp [coord_of_ne T E e P φ hx, valMap, T.inj_eq_zero x r hx]
  · rw [show coord T E e P φ y r' = 0 from dif_neg hy, LinearMap.zero_apply]
    refine (Finset.sum_eq_zero fun x _ => ?_).symm
    by_cases hx : ht x = r
    · rw [hsupp x y (by omega), LinearMap.zero_apply]
    · simp [coord_of_ne T E e P φ hx]

omit [PreservesFiniteLimits E] [PreservesFiniteColimits E] in
/-- **The maps compose to zero on the values.** -/
theorem sum_apply_apply_eq_zero (d : ∀ x y, V x →ₗ[K] V y)
    (hsupp : ∀ x y, ht y ≠ ht x + 1 → d x y = 0)
    (hd : ∀ x y (h : ht x + 1 = ht y) v, d x y (φ x v) =
      (φ y ((T.componentMap E x y (ht x + e) (ht y + e) (by omega)).hom v) : V y))
    (x z : ι) {v : V x} (hv : v ∈ P x) : ∑ y, d y z (d x y v) = 0 := by
  classical
  let u := colift T E e P φ x (ht x) ⟨v, hv⟩
  have hu : ∀ y, coord T E e P φ y (ht x) u = Pi.single x v y := fun y =>
    coord_colift T E e P φ x y (ht x) rfl ⟨v, hv⟩
  have h₁ : ∀ y, coord T E e P φ y (ht x + 1) ((grDiff T E e (ht x) (ht x + 1) rfl).hom u) =
      d x y v := fun y => by
    rw [coord_grDiff T E e P φ d hsupp hd, Finset.sum_eq_single x]
    · rw [hu, Pi.single_eq_same]
    · intro y' _ hy'
      rw [hu, Pi.single_eq_of_ne hy', map_zero]
    · simp
  have h₂ := coord_grDiff T E e P φ d hsupp hd (ht x + 1) (ht x + 1 + 1) rfl z
    ((grDiff T E e (ht x) (ht x + 1) rfl).hom u)
  simp only [h₁] at h₂
  rw [← h₂, show (grDiff T E e (ht x + 1) (ht x + 1 + 1) rfl).hom
      ((grDiff T E e (ht x) (ht x + 1) rfl).hom u) = 0 from
    ConcreteCategory.congr_hom (PureTower.differential_comp E
      (fun r => T.shortExact r (r + 1) rfl) _ _ _ rfl rfl _ _ _ _ _) u, map_zero]

/-- **The cohomology of a split tower with pure pieces is that of the complex of its
components.** -/
theorem exists_componentComplex (d : ∀ x y, V x →ₗ[K] V y)
    (hsupp : ∀ x y, ht y ≠ ht x + 1 → d x y = 0)
    (hpure : ∀ x m, m ≠ ht x + e → IsZero (E.obj ((homologyFunctor C m).obj (Q.obj (T.piece x)))))
    (hd : ∀ x y (h : ht x + 1 = ht y) v, d x y (φ x v) =
      (φ y ((T.componentMap E x y (ht x + e) (ht y + e) (by omega)).hom v) : V y)) :
    ∃ (Cx : CochainComplex (ModuleCat.{v'} K) ℕ) (iso : ∀ i : ℕ, Cx.X i ≃ₗ[K]
      ↥(Submodule.pi Set.univ fun x => if ht x = (i : ℤ) then P x else ⊥ :
        Submodule K (∀ x, V x))),
      (∀ (i : ℕ) (v : Cx.X i) y, (iso (i + 1) ((Cx.d i (i + 1)).hom v) : ∀ x, V x) y =
        ∑ x, d x y ((iso i v : ∀ x, V x) x)) ∧
      ∀ (a : ℕ) (m : ℤ), m = a + e →
        Nonempty (E.obj ((homologyFunctor C m).obj (Q.obj B)) ≃ₗ[K] Cx.homology a) := by
  let Cx : CochainComplex (ModuleCat.{v'} K) ℕ :=
    CochainComplex.of (fun i => val E (T.gr i) (i + e))
      (fun i => grDiff T E e i (i + 1 : ℕ) (by push_cast; rfl))
      fun i => PureTower.differential_comp E _ _ _ _ _ _ _ _ _ _ _
  let iso : ∀ i : ℕ, Cx.X i ≃ₗ[K] heightPiece (ht := ht) P (i : ℤ) :=
    fun i => grEquiv T E e P φ i
  have hCx : ∀ i : ℕ, Cx.d i (i + 1) = grDiff T E e i (i + 1 : ℕ) (by push_cast; rfl) :=
    fun i => by simp [Cx]
  refine ⟨Cx, iso, fun i v y => ?_, fun a m hm => ?_⟩
  · rw [hCx i]
    exact coord_grDiff T E e P φ d hsupp hd i _ _ y v
  · subst hm
    obtain ⟨c, hc⟩ := T.top
    have hg : ∀ (r₀ r₁ : ℤ) (h₀ : r₀ + 1 = a) (h₁ : (a : ℤ) + 1 = r₁),
        Nonempty (E.obj ((homologyFunctor C (a + e)).obj (Q.obj B)) ≅
          (ShortComplex.mk (grDiff T E e r₀ a h₀) (grDiff T E e a r₁ h₁)
            (PureTower.differential_comp E _ _ _ _ _ _ _ _ _ _ _)).homology) := fun r₀ r₁ h₀ h₁ =>
      (PureTower.nonempty_homology_iso E (fun r => T.shortExact r (r + 1) rfl) e c hc T.neg
        (fun r m hm => isZero_val_gr T E e hpure r m hm) r₀ a r₁ h₀ h₁ (Int.natCast_nonneg a)
        (r₀ + e) (a + e) (r₁ + e) rfl (by omega) (by omega)).map
          (E.mapIso ((homologyFunctor C (a + e)).mapIso (Q.mapIso T.base)) ≪≫ ·)
    rcases a with _ | a
    · obtain ⟨g⟩ := hg (-1) ((0 + 1 : ℕ) : ℤ) (by omega) (by omega)
      let S := ShortComplex.mk (grDiff T E e (-1) ((0 : ℕ) : ℤ) (by omega))
        (grDiff T E e ((0 : ℕ) : ℤ) ((0 + 1 : ℕ) : ℤ) (by omega))
        (PureTower.differential_comp E _ _ _ _ _ _ _ _ _ _ _)
      have hz : IsZero S.X₁ := isZero_val E (T.neg _ (by omega)) _
      let t : Cx.sc' 0 0 (0 + 1) ⟶ S :=
        { τ₁ := 0
          τ₂ := 𝟙 _
          τ₃ := 𝟙 _
          comm₁₂ := by
            show 0 ≫ _ = Cx.d 0 0 ≫ _
            rw [Cx.shape 0 0 (by simp), zero_comp]
            exact zero_comp.symm
          comm₂₃ := (id_comp _).trans ((hCx 0).symm.trans (comp_id _).symm) }
      have : Epi t.τ₁ := hz.epi _
      have : IsIso t.τ₂ := inferInstanceAs (IsIso (𝟙 _))
      have : Mono t.τ₃ := inferInstanceAs (Mono (𝟙 _))
      have := ShortComplex.quasiIso_of_epi_of_isIso_of_mono t
      exact ⟨(g ≪≫ (asIso (ShortComplex.homologyMap t)).symm ≪≫
        (ShortComplex.homologyMapIso (Cx.isoSc' 0 0 (0 + 1) (by simp) (by simp))).symm).toLinearEquiv⟩
    · obtain ⟨g⟩ := hg (a : ℤ) ((a + 1 + 1 : ℕ) : ℤ) (by omega) (by omega)
      let S := ShortComplex.mk (grDiff T E e (a : ℤ) ((a + 1 : ℕ) : ℤ) (by omega))
        (grDiff T E e ((a + 1 : ℕ) : ℤ) ((a + 1 + 1 : ℕ) : ℤ) (by omega))
        (PureTower.differential_comp E _ _ _ _ _ _ _ _ _ _ _)
      let i : Cx.sc' a (a + 1) (a + 1 + 1) ≅ S :=
        ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
          ((id_comp _).trans ((comp_id _).trans (hCx a)).symm)
          ((id_comp _).trans ((comp_id _).trans (hCx (a + 1))).symm)
      exact ⟨(g ≪≫ (ShortComplex.homologyMapIso
        (Cx.isoSc' a (a + 1) (a + 1 + 1) (by simp) (by simp) ≪≫ i)).symm).toLinearEquiv⟩

end SplitTower

end FloerLinks

end
