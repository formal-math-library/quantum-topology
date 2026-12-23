import Canon.Lemmas.Algebra.Homology.ProductTotalisation
import Canon.Lemmas.InfinityCat.AbelianCones.UnderChains
import Canon.Lemmas.InfinityCat.AbelianCones.VertexValue
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-!
# The contraction of the cones under the simplices

Let `V` be a complex of coherent diagrams on the simplices with fillable values.  The cones on
the simplices under `⦋s⦌`, for all `s`, form a cosimplicial complex augmented by the complex of
cones.  Its product totalisation is acyclic: on the cones that vanish over a skeleton the extra
degeneracy is a contraction over the next one, and the primitives found skeleton by skeleton have
a sum.

## Main definitions and results

* `CoherentNerve.AbComplex.ConeFamily`, `CoherentNerve.AbComplex.UnderFamily`, with
  `coneFamilyD`, `underFamilyD`, `cobound`, `augment`;
* `CoherentNerve.AbComplex.isAcyclic_totalisation`.
-/

universe v

open CategoryTheory SSet Simplicial Opposite ProductTotalisation DerivedGeometry
open AlgebraicTopology

namespace CoherentNerve

namespace AbDiagram.cones

variable {Q : Type v} [Category.{v} Q] {D : AbDiagram Q} {A : (nerve Q).Subcomplex} {B : SSet.{v}}

/-- Cones are equal if their values are. -/
theorem ext_val {c c' : D.cones A B}
    (h : ∀ n σ j d b s, c.1 n σ j d b s = c'.1 n σ j d b s) : c = c' :=
  Subtype.ext (funext fun n => funext fun σ => funext fun j => funext fun d => funext fun b =>
    funext fun s => h n σ j d b s)

/-- A value of cones, as a homomorphism. -/
def evalHom {n : ℕ} (σ : A.obj (op ⦋n⦌)) (j : Level.{v} n) {d : SimplexCategoryᵒᵖ} (b : B.obj d)
    (s : (Chains (apex n) (aboveApex n j)).obj d) :
    D.cones A B →+ (D.obj ((σ.1 : ComposableArrows Q n).obj j.down)).obj d where
  toFun c := c.1 n σ j d b s
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Values of a cone on equal chains agree. -/
theorem val_heq (c : D.cones A B) {n : ℕ} {σ σ' : A.obj (op ⦋n⦌)} (h : σ.1 = σ'.1)
    (j : Level.{v} n) {d : SimplexCategoryᵒᵖ} (b : B.obj d)
    (s : (Chains (apex n) (aboveApex n j)).obj d) :
    HEq (c.1 n σ j d b s) (c.1 n σ' j d b s) := by
  obtain rfl : σ = σ' := Subtype.ext h
  rfl

/-- A cone vanishes on a set of chains. -/
def VanishesOn (A' : (nerve Q).Subcomplex) (c : D.cones A B) : Prop :=
  ∀ (n : ℕ) (σ : A.obj (op ⦋n⦌)), σ.1 ∈ A'.obj (op ⦋n⦌) →
    ∀ (j : Level.{v} n) (d : SimplexCategoryᵒᵖ) (b : B.obj d)
      (s : (Chains (apex n) (aboveApex n j)).obj d), c.1 n σ j d b s = 0

/-- Sums of cones that vanish vanish. -/
theorem VanishesOn.add {A' : (nerve Q).Subcomplex} {c c' : D.cones A B} (h : VanishesOn A' c)
    (h' : VanishesOn A' c') : VanishesOn A' (c + c') := fun n σ hσ j d b s =>
  (map_add (evalHom σ j b s) c c').trans
    ((congrArg₂ (· + ·) (h n σ hσ j d b s) (h' n σ hσ j d b s)).trans (add_zero _))

/-- Negatives of cones that vanish vanish. -/
theorem VanishesOn.neg {A' : (nerve Q).Subcomplex} {c : D.cones A B} (h : VanishesOn A' c) :
    VanishesOn A' (-c) := fun n σ hσ j d b s =>
  (map_neg (evalHom σ j b s) c).trans
    ((congrArg Neg.neg (h n σ hσ j d b s)).trans neg_zero)

/-- Multiples of cones that vanish vanish. -/
theorem VanishesOn.zsmul {A' : (nerve Q).Subcomplex} {c : D.cones A B} (h : VanishesOn A' c)
    (z : ℤ) : VanishesOn A' (z • c) := fun n σ hσ j d b s =>
  (map_zsmul (evalHom σ j b s) z c).trans
    ((congrArg (z • ·) (h n σ hσ j d b s)).trans (smul_zero z))

/-- Images of cones that vanish vanish. -/
theorem VanishesOn.map {D' : AbDiagram Q} (f : Hom D D') {A' : (nerve Q).Subcomplex}
    {c : D.cones A B} (h : VanishesOn A' c) : VanishesOn A' (cones.map f c) :=
  fun n σ hσ j d b s =>
    (congrArg (fun x => (f.app _).app d x) (h n σ hσ j d b s)).trans (map_zero _)

/-- A cone that vanishes on all skeleta is zero. -/
theorem eq_zero_of_vanishesOn {S : ℕ → (nerve Q).Subcomplex}
    (hS : ∀ (n : ℕ) (σ : (nerve Q).obj (op ⦋n⦌)), σ ∈ (S (n + 1)).obj (op ⦋n⦌)) {c : D.cones A B}
    (h : ∀ N, VanishesOn (S N) c) : c = 0 :=
  ext_val fun n σ j d b s => h (n + 1) n σ (hS n σ.1) j d b s

/-- Cones extend to all chains if the values fill spheres. -/
theorem exists_extension_top
    (hD : ∀ (p : Q) (n : ℕ) (x : Fin (n + 2) → (D.obj p).obj (op ⦋n⦌)), IsSphere x →
      ∃ y, ∀ i, (D.obj p).δ i y = x i) (h : D.cones A B) :
    ∃ H : D.cones ⊤ B, cones.restrict D le_top (𝟙 _) H = h := by
  obtain ⟨H, hH, -, -⟩ := cones.exists_extension_of_trivialFibration D.toZero
    (⊥ : B.Subcomplex) 0 0 (le_top : A ≤ ⊤) h
    (ext_val fun _ _ _ _ b _ => False.elim b.2) (ext_val fun _ _ _ _ _ _ => rfl)
    (ext_val fun _ _ _ _ _ _ => rfl)
    fun p => rlp_monomorphisms_addCommGrp _ (hD p) (fun _ => ⟨0, rfl⟩)
      (fun _ _ _ => ⟨0, fun _ => map_zero _, rfl⟩)
  exact ⟨H, hH⟩

section Sum

variable (Y : ℕ → D.cones A B)

/-- Beyond the dimension the partial sums are constant. -/
theorem sum_range_val
    (hY : ∀ k n σ j d b s, n < k → (Y k).1 n σ j d b s = 0) {N n : ℕ} (hN : n < N) (σ : A.obj (op ⦋n⦌)) (j : Level.{v} n)
    {d : SimplexCategoryᵒᵖ} (b : B.obj d) (s : (Chains (apex n) (aboveApex n j)).obj d) :
    (∑ k ∈ Finset.range N, Y k).1 n σ j d b s =
      (∑ k ∈ Finset.range (n + 1), Y k).1 n σ j d b s := by
  refine (map_sum (evalHom σ j b s) _ _).trans (Eq.trans ?_ (map_sum (evalHom σ j b s) _ _).symm)
  refine (Finset.sum_subset (Finset.range_mono hN) fun k _ hk => ?_).symm
  exact hY k n σ j d b s (by simpa using hk)

/-- The sum of cones of which almost all vanish in each dimension. -/
noncomputable def sumVanishing
    (hY : ∀ k n σ j d b s, n < k → (Y k).1 n σ j d b s = 0) : D.cones A B :=
  ⟨fun n σ j d b s => (∑ k ∈ Finset.range (n + 1), Y k).1 n σ j d b s,
    fun _ σ j _ _ θ b s => val_map _ σ j θ b s,
    fun m n f σ j _ b s =>
      (sum_range_val Y hY (N := m + n + 1) (by omega) σ (levelMap f j) b _).symm.trans
        ((val_comap _ f σ j b s).trans
          (sum_range_val Y hY (N := m + n + 1) (by omega) _ j b s)),
    fun _ σ i j _ b s t => val_comp _ σ i j b s t⟩

/-- The sum differs from a partial sum by a cone that vanishes where the other terms do. -/
theorem vanishesOn_sumVanishing_sub
    (hY : ∀ k n σ j d b s, n < k → (Y k).1 n σ j d b s = 0) {A' : (nerve Q).Subcomplex} (N : ℕ)
    (hA : ∀ k, N ≤ k → VanishesOn A' (Y k)) :
    VanishesOn A' (sumVanishing Y hY - ∑ k ∈ Finset.range N, Y k) := fun n σ hσ j d b s => by
  change (∑ k ∈ Finset.range (n + 1), Y k).1 n σ j d b s -
    (∑ k ∈ Finset.range N, Y k).1 n σ j d b s = 0
  rw [← sum_range_val Y hY (N := max N (n + 1)) (by omega) σ, sub_eq_zero]
  refine (map_sum (evalHom σ j b s) _ _).trans (Eq.trans ?_ (map_sum (evalHom σ j b s) _ _).symm)
  refine (Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun k _ hk => ?_).symm
  exact hA k (by simpa using hk) n σ hσ j d b s

end Sum

end AbDiagram.cones

open AbDiagram AbDiagram.cones

/-- The algebra of a correction step. -/
theorem correction_eq_zero {M : Type*} [AddCommGroup M] {z z' : ℤ} {a b c w : M}
    (h : z • a + w = 0) (hz : z = -z') (hw : w = b - c) : b - (z' • a + c) = 0 := by
  rw [← h, hz, hw, neg_smul]
  abel

/-- The shift of a family of homomorphisms lowering the index by one. -/
def shiftPi {M : ℤ → Type*} [∀ e, AddCommGroup (M e)] (f : ∀ e, M (e + 1) →+ M e) :
    (∀ e, M e) →+ ∀ e, M e where
  toFun c e := f e (c (e + 1))
  map_zero' := funext fun e => map_zero (f e)
  map_add' _ _ := funext fun e => map_add (f e) _ _

/-- The skeleta of the nerve of the simplices. -/
abbrev simplexSkeleton (k : ℕ) : (nerve SmallSimplex.{v}).Subcomplex :=
  (nerve SmallSimplex.{v}).skeleton k

/-- The chains under a simplex whose simplices lie in a skeleton. -/
abbrev underSkeleton (k s : ℕ) : (nerve (SimplexUnder.{v} s)).Subcomplex :=
  (simplexSkeleton k).preimage (nerveMap (Under.forget _))

namespace AbComplex

variable (V : AbComplex SmallSimplex.{v}) (B : SSet.{v})

/-- The complex on the simplices under a simplex. -/
noncomputable abbrev underComplex (s : ℕ) : AbComplex (SimplexUnder.{v} s) := V.comap (Under.forget _)

/-- The families over the degrees of cones. -/
abbrev ConeFamily : Type v := ∀ e, (V.obj e).cones ⊤ B

/-- The families over the degrees of cones on the simplices under a simplex. -/
abbrev UnderFamily (s : ℕ) : Type v := ∀ e, ((V.underComplex s).obj e).cones ⊤ B

/-- The differential of families of cones. -/
noncomputable abbrev coneFamilyD : V.ConeFamily B →+ V.ConeFamily B :=
  shiftPi (fun e => cones.map (V.d (e + 1) e))

/-- The differential of families of cones under a simplex. -/
noncomputable abbrev underFamilyD (s : ℕ) : V.UnderFamily B s →+ V.UnderFamily B s :=
  shiftPi (fun e => cones.map ((V.underComplex s).d (e + 1) e))

/-- Pushing cones forward along a map of simplices. -/
noncomputable abbrev pushUnder (e : ℤ) {s t : ℕ} (f : ⦋s⦌ ⟶ ⦋t⦌) :
    ((V.underComplex s).obj e).cones ⊤ B →+ ((V.underComplex t).obj e).cones ⊤ B :=
  cones.comap ((V.underComplex s).obj e) (underMap f) (le_preimage_top _)

/-- The cosimplicial group of cones under the simplices. -/
noncomputable def cosimplicialCones (e : ℤ) : CosimplicialObject AddCommGrpCat.{v} where
  obj x := AddCommGrpCat.of (((V.underComplex x.len).obj e).cones ⊤ B)
  map {x y} f := AddCommGrpCat.ofHom (V.pushUnder B e (s := x.len) (t := y.len) f)
  map_id x := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun c =>
      ext_val (Q := SimplexUnder x.len) fun n σ j d b t => ?_)
    have key : (σ.1 : ComposableArrows (SimplexUnder.{v} x.len) n) ⋙ underMap (𝟙 ⦋x.len⦌) =
        σ.1 := underChain_ext_left rfl (heq_of_eq (ULift.ext _ _ (Category.id_comp _)))
    exact eq_of_heq (val_heq (A := ⊤) c (σ := ⟨_, trivial⟩) (σ' := σ) key j b t)
  map_comp _ _ := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun c => ext_val fun _ _ _ _ _ _ => ?_)
    rfl

/-- The alternating coboundary of families of cones under the simplices. -/
noncomputable def cobound (s : ℕ) : V.UnderFamily B s →+ V.UnderFamily B (s + 1) where
  toFun c e := (AlternatingCofaceMapComplex.objD (V.cosimplicialCones B e) s).hom (c e)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

/-- The augmentation. -/
noncomputable def augment : V.ConeFamily B →+ V.UnderFamily B 0 where
  toFun c e := cones.comap (V.obj e) (Under.forget _) (le_preimage_top _) (c e)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

variable {V B}

/-- The coboundary is the alternating sum of the cofaces. -/
theorem cobound_eq (s : ℕ) (c : V.UnderFamily B s) (e : ℤ) :
    V.cobound B s c e =
      ∑ i : Fin (s + 2), (-1 : ℤ) ^ (i : ℕ) • V.pushUnder B e (SimplexCategory.δ i) (c e) := by
  let app : ((V.cosimplicialCones B e).obj ⦋s⦌ ⟶ (V.cosimplicialCones B e).obj ⦋s + 1⦌) →+
      ((V.underComplex (s + 1)).obj e).cones ⊤ B :=
    (AddMonoidHom.eval (c e)).comp AddCommGrpCat.homAddEquiv.toAddMonoidHom
  refine (map_sum app _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact map_zsmul app _ _

/-- The value of the coboundary at a chain. -/
theorem cobound_val (s : ℕ) (c : V.UnderFamily B s) (e : ℤ) {n : ℕ}
    (ρ : ComposableArrows (SimplexUnder.{v} (s + 1)) n) (j : Level.{v} n) {d : SimplexCategoryᵒᵖ}
    (b : B.obj d) (t : (Chains (apex n) (aboveApex n j)).obj d) :
    (V.cobound B s c e).1 n ⟨ρ, trivial⟩ j d b t =
      ∑ i : Fin (s + 2), (-1 : ℤ) ^ (i : ℕ) •
        (c e).1 n ⟨ρ ⋙ underMap (SimplexCategory.δ i), trivial⟩ j d b t := by
  rw [cobound_eq]
  refine (map_sum (evalHom (A := ⊤) ⟨ρ, trivial⟩ j b t) _ _).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  exact map_zsmul (evalHom (A := ⊤) ⟨ρ, trivial⟩ j b t) _ _

/-- The coboundary squares to zero. -/
theorem cobound_cobound (s : ℕ) (c : V.UnderFamily B s) :
    V.cobound B (s + 1) (V.cobound B s c) = 0 :=
  funext fun e => ConcreteCategory.congr_hom
    (AlternatingCofaceMapComplex.d_squared (V.cosimplicialCones B e) s) (c e)

/-- The coboundary vanishes on the augmentation. -/
theorem cobound_augment (γ : V.ConeFamily B) : V.cobound B 0 (V.augment B γ) = 0 := by
  funext e
  rw [cobound_eq, Fin.sum_univ_two]
  change (-1 : ℤ) ^ (0 : ℕ) • _ + (-1 : ℤ) ^ (1 : ℕ) • _ = (0 : _)
  rw [pow_zero, one_smul, pow_one, neg_one_smul, add_neg_eq_zero]
  exact ext_val fun _ _ _ _ _ _ => rfl

/-- The differential commutes with the coboundary. -/
theorem underFamilyD_cobound (s : ℕ) (c : V.UnderFamily B s) :
    V.underFamilyD B (s + 1) (V.cobound B s c) = V.cobound B s (V.underFamilyD B s c) := by
  funext e
  change cones.map _ (V.cobound B s c (e + 1)) = _
  rw [cobound_eq, cobound_eq, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_zsmul _ _ _).trans
    (congrArg _ (ext_val fun _ _ _ _ _ _ => rfl))

/-- The differential commutes with the augmentation. -/
theorem underFamilyD_augment (γ : V.ConeFamily B) :
    V.underFamilyD B 0 (V.augment B γ) = V.augment B (V.coneFamilyD B γ) :=
  funext fun _ => ext_val fun _ _ _ _ _ _ => rfl

/-- The differential of families squares to zero. -/
theorem coneFamilyD_coneFamilyD (γ : V.ConeFamily B) :
    V.coneFamilyD B (V.coneFamilyD B γ) = 0 :=
  funext fun e => ext_val fun n σ j d b s => ConcreteCategory.congr_hom
    (NatTrans.congr_app (V.d_comp_d (e + 1 + 1) (e + 1) e _) d)
    ((γ (e + 1 + 1)).1 n σ j d b s)

/-- The differential of families under a simplex squares to zero. -/
theorem underFamilyD_underFamilyD (s : ℕ) (c : V.UnderFamily B s) :
    V.underFamilyD B s (V.underFamilyD B s c) = 0 :=
  funext fun e => ext_val fun n σ j d b t => ConcreteCategory.congr_hom
    (NatTrans.congr_app (V.d_comp_d (e + 1 + 1) (e + 1) e _) d)
    ((c (e + 1 + 1)).1 n σ j d b t)

section Shift

variable {e : ℤ} {k : ℕ}

/-- The extra degeneracy of a cone that vanishes over a skeleton. -/
noncomputable def shiftCone {s : ℕ} (c : ((V.underComplex (s + 1)).obj e).cones ⊤ B)
    (hc : VanishesOn (underSkeleton k (s + 1)) c) :
    ((V.underComplex s).obj e).cones (underSkeleton (k + 1) s) B :=
  ⟨fun n ρ j d b t => c.1 n ⟨shiftUnder ρ.1, trivial⟩ j d b t,
    fun _ ρ j _ _ θ b t => val_map c ⟨shiftUnder ρ.1, trivial⟩ j θ b t,
    fun m n f ρ j d b t => by
      refine (val_comap c f ⟨shiftUnder ρ.1, trivial⟩ j b t).trans ?_
      by_cases h : (nerve SmallSimplex.{v}).map f.op
          ((ρ.1 : ComposableArrows (SimplexUnder.{v} s) n) ⋙ Under.forget _) ∈
            (simplexSkeleton k).obj (op ⦋m⦌)
      · refine (hc m _ ?_ j d b t).trans (hc m ⟨shiftUnder ((nerve (SimplexUnder.{v} s)).map
          f.op ρ.1), trivial⟩ ?_ j d b t).symm <;> exact h
      · refine eq_of_heq (val_heq c ?_ j b t)
        refine underChain_ext_left rfl (heq_of_eq ?_)
        let x : ComposableArrows SmallSimplex.{v} n := ρ.1 ⋙ Under.forget _
        let a := AsSmall.down.map ((ρ.1 : ComposableArrows (SimplexUnder.{v} s) n).obj 0).hom
        let y : ComposableArrows SmallSimplex.{v} m :=
          x.whiskerLeft (SimplexCategory.toCat.map f).toFunctor
        have hw : AsSmall.up.map (consZero a) ≫ fromLeft x (f.toOrderHom 0) =
            AsSmall.up.map (consZero (a ≫ AsSmall.down.map (fromLeft x (f.toOrderHom 0)))) :=
          ULift.ext _ _ (consZero_comp a (fixesLeast_of_mem_skeleton f ρ.2 h))
        have ha : a ≫ AsSmall.down.map (fromLeft x (f.toOrderHom 0)) = AsSmall.down.map
            ((ρ.1 : ComposableArrows (SimplexUnder.{v} s) n).obj (f.toOrderHom 0)).hom :=
          congrArg ULift.down (Under.w ((ρ.1 : ComposableArrows (SimplexUnder.{v} s) n).map
            (homOfLE (Fin.zero_le (f.toOrderHom 0)))))
        exact hw.trans ((congrArg (fun g => AsSmall.up.map (consZero g)) ha).trans
          (comp_fromLeft_zero y _).symm),
    fun _ ρ i j _ b t u => val_comp c ⟨shiftUnder ρ.1, trivial⟩ i j b t u⟩

/-- The extra degeneracy to the point. -/
noncomputable def shiftBaseCone (c : ((V.underComplex 0).obj e).cones ⊤ B)
    (hc : VanishesOn (underSkeleton k 0) c) : (V.obj e).cones (simplexSkeleton (k + 1)) B :=
  ⟨fun n x j d b t => c.1 n ⟨shiftBase x.1, trivial⟩ j d b t,
    fun _ x j _ _ θ b t => val_map c ⟨shiftBase x.1, trivial⟩ j θ b t,
    fun m n f x j d b t => by
      refine (val_comap c f ⟨shiftBase x.1, trivial⟩ j b t).trans ?_
      by_cases h : (nerve SmallSimplex.{v}).map f.op x.1 ∈ (simplexSkeleton k).obj (op ⦋m⦌)
      · refine (hc m _ ?_ j d b t).trans (hc m ⟨shiftBase ((nerve SmallSimplex.{v}).map
          f.op x.1), trivial⟩ ?_ j d b t).symm <;> exact h
      · refine eq_of_heq (val_heq c ?_ j b t)
        refine underChain_ext_left rfl (heq_of_eq ?_)
        let y : ComposableArrows SmallSimplex.{v} m :=
          (x.1 : ComposableArrows SmallSimplex.{v} n).whiskerLeft
            (SimplexCategory.toCat.map f).toFunctor
        have hw : AsSmall.up.map (⦋0⦌.const (AsSmall.down.obj
              (x.1 : ComposableArrows SmallSimplex.{v} n).left) 0) ≫
            fromLeft (x.1 : ComposableArrows SmallSimplex.{v} n) (f.toOrderHom 0) =
            AsSmall.up.map (⦋0⦌.const (AsSmall.down.obj y.left) 0) :=
          ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
            (funext fun _ => fixesLeast_of_mem_skeleton f x.2 h)))
        exact hw.trans (comp_fromLeft_zero y _).symm,
    fun _ x i j _ b t u => val_comp c ⟨shiftBase x.1, trivial⟩ i j b t u⟩

end Shift

variable (hV : ∀ p, IsFillable (V.valueComplex p))

/-- A pair of families vanishes over a skeleton. -/
def VanishesOver (k : ℕ) (p : V.ConeFamily B × ∀ s, V.UnderFamily B s) : Prop :=
  (∀ e, VanishesOn (simplexSkeleton k) (p.1 e)) ∧
    ∀ s e, VanishesOn (underSkeleton k s) (p.2 s e)

/-- The coboundary keeps vanishing over a skeleton. -/
theorem vanishesOn_cobound {k s : ℕ} {c : V.UnderFamily B s}
    (hc : ∀ e, VanishesOn (underSkeleton k s) (c e)) (e : ℤ) :
    VanishesOn (underSkeleton k (s + 1)) (V.cobound B s c e) := by
  rintro n ⟨ρ, hρ'⟩ hρ j d b t
  refine (cobound_val s c e ρ j b t).trans (Finset.sum_eq_zero fun i _ => ?_)
  refine (congrArg ((-1 : ℤ) ^ (i : ℕ) • ·)
    (hc e n ⟨ρ ⋙ underMap (SimplexCategory.δ i), trivial⟩ hρ j d b t)).trans ?_
  exact zsmul_zero _

/-- The total differential keeps vanishing over a skeleton. -/
theorem vanishesOn_totalD {k : ℕ} {p : V.ConeFamily B × ∀ s, V.UnderFamily B s}
    (hp : VanishesOver k p) : ∀ (s : ℕ) (e : ℤ), VanishesOn (underSkeleton k s)
      (totalD (V.underFamilyD B) (V.cobound B) (V.augment B) p s e) := by
  intro s e
  cases s with
  | zero =>
    exact VanishesOn.add
      (fun n ρ hρ => hp.1 e n ⟨(nerveMap (Under.forget _)).app _ ρ.1, trivial⟩ hρ)
      (VanishesOn.map _ (hp.2 0 (e + 1)))
  | succ s =>
    exact VanishesOn.add ((VanishesOn.map _ (hp.2 (s + 1) (e + 1))).zsmul _)
      (vanishesOn_cobound (hp.2 s) e)

/-- The coboundary at a shifted chain, over a skeleton where `Y` is the shift of `X`. -/
theorem cobound_val_shiftUnder {k s : ℕ} (X : V.UnderFamily B (s + 1)) (Y : V.UnderFamily B s)
    (e : ℤ)
    (hY : ∀ n (ρ : ComposableArrows (SimplexUnder.{v} s) n),
      ρ ∈ (underSkeleton k s).obj (op ⦋n⦌) → ∀ j d b t,
        (Y e).1 n ⟨ρ, trivial⟩ j d b t = (X e).1 n ⟨shiftUnder ρ, trivial⟩ j d b t)
    {n : ℕ} (ρ : ComposableArrows (SimplexUnder.{v} (s + 1)) n)
    (hρ : ρ ∈ (underSkeleton k (s + 1)).obj (op ⦋n⦌)) (j : Level.{v} n) {d : SimplexCategoryᵒᵖ}
    (b : B.obj d) (t : (Chains (apex n) (aboveApex n j)).obj d) :
    (evalHom (A := ⊤) ⟨shiftUnder ρ, trivial⟩ j b t (V.cobound B (s + 1) X e) :
        ((V.obj e).obj (ρ.obj j.down).right).obj d) =
      evalHom (A := ⊤) ⟨ρ, trivial⟩ j b t (X e) -
        evalHom (A := ⊤) ⟨ρ, trivial⟩ j b t (V.cobound B s Y e) := by
  refine (cobound_val (s + 1) X e (shiftUnder ρ) j b t).trans
    ((Fin.sum_univ_succ _).trans ?_)
  refine Eq.trans ?_ (sub_eq_add_neg _ _).symm
  refine congrArg₂ (· + ·) ((one_smul ℤ _).trans
    (eq_of_heq (val_heq _ (shiftUnder_comp_underMap_zero ρ) j b t))) ?_
  refine Eq.trans ?_ (congrArg Neg.neg (cobound_val s Y e ρ j b t)).symm
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_neg_distrib _)
  refine (congrArg₂ (· • ·) (show (-1 : ℤ) ^ (i.succ : ℕ) = -(-1) ^ (i : ℕ) by
    rw [Fin.val_succ, pow_succ', neg_one_mul]) ?_).trans (neg_smul _ _)
  refine Eq.trans ?_ (hY n (ρ ⋙ underMap (SimplexCategory.δ i)) hρ j d b t).symm
  exact eq_of_heq (val_heq (X e) (shiftUnder_comp_underMap_succ i ρ) j b t)

include hV in
/-- One step of the correction: over one more skeleton a cycle becomes a total differential. -/
theorem exists_step {k : ℕ} {γ : V.ConeFamily B} {X : ∀ s, V.UnderFamily B s}
    (h : IsTotalCycle (V.coneFamilyD B) (V.underFamilyD B) (V.cobound B) (V.augment B) γ X)
    (hk : VanishesOver k (γ, X)) :
    ∃ p, VanishesOver k p ∧ VanishesOver (k + 1) (γ + V.coneFamilyD B p.1,
      X - totalD (V.underFamilyD B) (V.cobound B) (V.augment B) p) := by
  choose γ' hγ' using fun e => cones.exists_extension_top (fun p => (hV p).sphere e)
    (shiftBaseCone (X 0 e) (hk.2 0 e))
  choose Y hY using fun s e => cones.exists_extension_top
    (D := (V.underComplex s).obj e) (fun p => (hV p.right).sphere e)
    (shiftCone (X (s + 1) e) (hk.2 (s + 1) e))
  have hγv : ∀ e n (x : ComposableArrows SmallSimplex.{v} n)
      (hx : x ∈ (simplexSkeleton (k + 1)).obj (op ⦋n⦌)) j d b t,
      (γ' e).1 n ⟨x, trivial⟩ j d b t = (X 0 e).1 n ⟨shiftBase x, trivial⟩ j d b t :=
    fun e n x hx j d b t => congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
      (congrArg Subtype.val (hγ' e)) n) ⟨x, hx⟩) j) d) b) t
  have hYv : ∀ s e n (ρ : ComposableArrows (SimplexUnder.{v} s) n)
      (hρ : ρ ∈ (underSkeleton (k + 1) s).obj (op ⦋n⦌)) j d b t,
      (Y s e).1 n ⟨ρ, trivial⟩ j d b t = (X (s + 1) e).1 n ⟨shiftUnder ρ, trivial⟩ j d b t :=
    fun s e n ρ hρ j d b t => congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
      (congrArg Subtype.val (hY s e)) n) ⟨ρ, hρ⟩) j) d) b) t
  have hmono : simplexSkeleton.{v} k ≤ simplexSkeleton (k + 1) :=
    (nerve SmallSimplex.{v}).skeleton.monotone (Nat.le_succ k)
  refine ⟨(γ', Y), ⟨fun e => ?_, fun s e => ?_⟩, fun e => ?_, fun s e => ?_⟩
  · rintro n ⟨x, hx'⟩ hx j d b t
    exact (hγv e n x (hmono _ hx) j d b t).trans (hk.2 0 e n ⟨shiftBase x, trivial⟩ hx j d b t)
  · rintro n ⟨ρ, hρ'⟩ hρ j d b t
    exact (hYv s e n ρ (hmono _ hρ) j d b t).trans (hk.2 (s + 1) e n ⟨shiftUnder ρ, trivial⟩ hρ j d b t)
  · rintro n ⟨x, hx'⟩ hx j d b t
    change (γ e).1 n _ j d b t + ((V.d (e + 1) e).app _).app d ((γ' (e + 1)).1 n _ j d b t) = 0
    rw [hγv (e + 1) n x hx]
    exact congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
      (congrArg Subtype.val (congrFun h.2.1 e)) n) ⟨shiftBase x, trivial⟩) j) d) b) t
  · rintro n ⟨ρ, hρ'⟩ hρ j d b t
    let W : Type v := ((V.obj e).obj (ρ.obj j.down).right).obj d
    let E : ((V.underComplex s).obj e).cones ⊤ B →+ W := evalHom (A := ⊤) ⟨ρ, trivial⟩ j b t
    let E' : ((V.underComplex (s + 1)).obj e).cones ⊤ B →+ W :=
      evalHom (A := ⊤) ⟨shiftUnder ρ, trivial⟩ j b t
    have heq : E' ((-1 : ℤ) ^ (s + 1) • V.underFamilyD B (s + 1) (X (s + 1)) e +
        V.cobound B s (X s) e) = 0 :=
      (congrArg (fun c : V.UnderFamily B (s + 1) => E' (c e)) (h.2.2 s)).trans (map_zero E')
    rw [E'.map_add, E'.map_zsmul] at heq
    have h₀ : (X s e).1 n ⟨shiftUnder ρ ⋙ underMap (SimplexCategory.δ 0), trivial⟩ j d b t =
        E (X s e) :=
      eq_of_heq (val_heq _ (shiftUnder_comp_underMap_zero ρ) j b t)
    have hd : E (V.underFamilyD B s (Y s) e) = E' (V.underFamilyD B (s + 1) (X (s + 1)) e) :=
      congrArg (fun x => ((V.d (e + 1) e).app _).app d x) (hYv s (e + 1) n ρ hρ j d b t)
    change E (X s e - totalD (V.underFamilyD B) (V.cobound B) (V.augment B) (γ', Y) s e) = 0
    cases s with
    | zero =>
      let E₀ : ((V.underComplex 0).obj e).cones ⊤ B →+ W :=
        evalHom (A := ⊤) ⟨shiftBase (ρ ⋙ Under.forget _), trivial⟩ j b t
      have hg : E (V.augment B γ' e) = E₀ (X 0 e) := hγv e n _ hρ j d b t
      have hc : E' (V.cobound B 0 (X 0) e) = E (X 0 e) - E₀ (X 0 e) := by
        refine (cobound_val 0 (X 0) e (shiftUnder ρ) j b t).trans
          ((Fin.sum_univ_two _).trans ?_)
        refine Eq.trans ?_ (sub_eq_add_neg _ _).symm
        refine congrArg₂ (· + ·) ((one_smul ℤ _).trans h₀) ((neg_one_smul ℤ _).trans ?_)
        exact congrArg Neg.neg (eq_of_heq (val_heq _ (shiftUnder_comp_underMap_one ρ) j b t))
      change E (X 0 e - (V.augment B γ' e + V.underFamilyD B 0 (Y 0) e)) = 0
      refine ((E.map_sub _ _).trans (congrArg (E (X 0 e) - ·) ((E.map_add _ _).trans
        ((congrArg₂ (· + ·) hg hd).trans ((add_comm _ _).trans
          (congrArg (· + E₀ (X 0 e)) (one_smul ℤ _).symm)))))).trans
        (correction_eq_zero heq (by norm_num) hc)
    | succ s =>
      have hc : E' (V.cobound B (s + 1) (X (s + 1)) e) =
          E (X (s + 1) e) - E (V.cobound B s (Y s) e) :=
        cobound_val_shiftUnder (X (s + 1)) (Y s) e (hYv s e) ρ hρ j b t
      change E (X (s + 1) e - ((-1 : ℤ) ^ (s + 1) • V.underFamilyD B (s + 1) (Y (s + 1)) e +
        V.cobound B s (Y s) e)) = 0
      refine ((E.map_sub _ _).trans (congrArg (E (X (s + 1) e) - ·) ((E.map_add _ _).trans
        (congrArg (· + E (V.cobound B s (Y s) e))
          ((E.map_zsmul _ _).trans (congrArg ((-1 : ℤ) ^ (s + 1) • ·) hd)))))).trans
        (correction_eq_zero heq (by rw [pow_succ' _ (s + 1), neg_one_mul]) hc)

include hV in
/-- The product totalisation of the cones under the simplices, augmented by the cones, is
acyclic. -/
theorem isAcyclic_totalisation :
    IsAcyclic (V.coneFamilyD B) (V.underFamilyD B) (V.cobound B) (V.augment B) := by
  have hzero : ∀ {n : ℕ} (x : (nerve SmallSimplex.{v}).obj (op ⦋n⦌)),
      x ∈ (simplexSkeleton 0).obj (op ⦋n⦌) → False := fun x hx => by
    rw [show simplexSkeleton.{v} 0 = ⊥ from SSet.skeleton_zero _] at hx
    exact hx
  have hdims : ∀ (n : ℕ) (σ : (nerve SmallSimplex.{v}).obj (op ⦋n⦌)),
      σ ∈ (simplexSkeleton (n + 1)).obj (op ⦋n⦌) :=
    fun n σ => SSet.mem_skeleton _ _ (Nat.lt_succ_self n)
  refine isAcyclic_of_step VanishesOver coneFamilyD_coneFamilyD underFamilyD_underFamilyD
    underFamilyD_augment cobound_augment cobound_cobound underFamilyD_cobound
    (fun p => ⟨fun e n σ hσ => (hzero _ hσ).elim, fun s e n σ hσ => (hzero _ hσ).elim⟩)
    (fun k p q hp hq => ⟨fun e => (hp.1 e).add (hq.1 e), fun s e => (hp.2 s e).add (hq.2 s e)⟩)
    (fun k p hp => ⟨fun e => VanishesOn.map _ (hp.1 (e + 1)),
      fun s e => (vanishesOn_totalD hp s e).neg⟩)
    (fun p hp => Prod.ext (funext fun e => eq_zero_of_vanishesOn hdims fun N => (hp N).1 e)
      (funext fun s => funext fun e =>
        eq_zero_of_vanishesOn (S := fun N => underSkeleton N s) (fun n σ => hdims n _)
          fun N => (hp N).2 s e))
    ?_ fun k γ X h hk => exists_step hV h hk
  intro q hq
  refine ⟨(fun e => sumVanishing (fun k => (q k).1 e) fun k n σ j d b t hn =>
      (hq k).1 e n σ (SSet.mem_skeleton _ _ hn) j d b t,
    fun s e => sumVanishing (fun k => (q k).2 s e) fun k n σ j d b t hn =>
      (hq k).2 s e n σ (SSet.mem_skeleton _ _ hn) j d b t), fun N => ⟨fun e => ?_, fun s e => ?_⟩⟩
  · rw [Prod.fst_sub, Pi.sub_apply, Prod.fst_sum, Finset.sum_apply]
    exact vanishesOn_sumVanishing_sub _ (fun k n σ j d b t hn =>
      (hq k).1 e n σ (SSet.mem_skeleton _ _ hn) j d b t) N fun k hk n σ hσ =>
      (hq k).1 e n σ ((nerve SmallSimplex.{v}).skeleton.monotone hk _ hσ)
  · rw [Prod.snd_sub, Pi.sub_apply, Pi.sub_apply, Prod.snd_sum, Finset.sum_apply,
      Finset.sum_apply]
    exact vanishesOn_sumVanishing_sub _ (fun k n σ j d b t hn =>
      (hq k).2 s e n σ (SSet.mem_skeleton _ _ hn) j d b t) N fun k hk n σ hσ =>
      (hq k).2 s e n σ ((nerve SmallSimplex.{v}).skeleton.monotone hk _ hσ)

end AbComplex

end CoherentNerve
