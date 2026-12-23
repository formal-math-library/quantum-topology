import Mathlib.Algebra.Homology.Augment
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy

/-!
# Augmented chain complexes

An augmentation of a chain complex `K` is a morphism `ε : K₀ ⟶ Z` with `d ≫ ε = 0`, and
`ChainComplex.augment K ε` is the complex `⋯ → K₁ → K₀ → Z`.  This file extends chain maps and
chain homotopies that respect the augmentations to the augmented complexes, and compares the
homology of the augmented complex with that of `K`:

* `Published2.AugmentedComplex.map`: the chain map that is the identity on `Z`;
* `Published2.AugmentedComplex.homotopy`: the chain homotopy that is zero on `Z`;
* `Published2.AugmentedComplex.homotopyEquiv`: a homotopy equivalence that respects the
  augmentations extends to a homotopy equivalence of the augmented complexes;
* `Published2.AugmentedComplex.homologyTo`: the map from the homology of the augmented complex to
  that of `K`, which is a monomorphism, and an isomorphism in positive degrees.
-/

universe v u

open CategoryTheory Limits HomologicalComplex

namespace Published2.AugmentedComplex

variable {V : Type u} [Category.{v} V]

section Map

variable [HasZeroMorphisms V] {K L M : ChainComplex V ℕ} {Z : V} {ε : K.X 0 ⟶ Z}
  {η : L.X 0 ⟶ Z} {θ : M.X 0 ⟶ Z} (wε : K.d 1 0 ≫ ε = 0) (wη : L.d 1 0 ≫ η = 0)
  (wθ : M.d 1 0 ≫ θ = 0)

/-- The map of augmented complexes given by a chain map that respects the augmentations: it is the
identity on the target of the augmentations. -/
def map (φ : K ⟶ L) (h : φ.f 0 ≫ η = ε) :
    ChainComplex.augment K ε wε ⟶ ChainComplex.augment L η wη where
  f
    | 0 => 𝟙 Z
    | n + 1 => φ.f n
  comm' := by
    rintro i j (rfl : j + 1 = i)
    rcases j with _ | j
    · exact h.trans (Category.comp_id ε).symm
    · exact φ.comm (j + 1) j

/-- On the target of the augmentations the map of augmented complexes is the identity. -/
@[simp]
theorem map_f_zero (φ : K ⟶ L) (h : φ.f 0 ≫ η = ε) : (map wε wη φ h).f 0 = 𝟙 Z := rfl

/-- In the other degrees the map of augmented complexes is the given chain map. -/
@[simp]
theorem map_f_succ (φ : K ⟶ L) (h : φ.f 0 ≫ η = ε) (n : ℕ) :
    (map wε wη φ h).f (n + 1) = φ.f n := rfl

/-- The identity chain map gives the identity of the augmented complex. -/
theorem map_id : map wε wε (𝟙 K) (Category.id_comp ε) = 𝟙 _ := by
  ext n : 1
  cases n <;> rfl

/-- The map of augmented complexes of a composite is the composite of the maps. -/
theorem map_comp (φ : K ⟶ L) (h : φ.f 0 ≫ η = ε) (ψ : L ⟶ M) (h' : ψ.f 0 ≫ θ = η)
    (h'' : (φ ≫ ψ).f 0 ≫ θ = ε) :
    map wε wθ (φ ≫ ψ) h'' = map wε wη φ h ≫ map wη wθ ψ h' := by
  ext n : 1
  cases n with
  | zero => exact (Category.comp_id _).symm
  | succ n => rfl

end Map

section Homotopy

variable [Preadditive V] {K L : ChainComplex V ℕ} {Z : V} {ε : K.X 0 ⟶ Z}
  {η : L.X 0 ⟶ Z} (wε : K.d 1 0 ≫ ε = 0) (wη : L.d 1 0 ≫ η = 0)

/-- A chain homotopy between two chain maps that respect the augmentations gives a chain homotopy
between the maps of augmented complexes, which is zero on the target of the augmentations. -/
def homotopy {φ ψ : K ⟶ L} (h : φ.f 0 ≫ η = ε) (h' : ψ.f 0 ≫ η = ε) (H : Homotopy φ ψ) :
    Homotopy (map wε wη φ h) (map wε wη ψ h') where
  hom
    | 0, _ => 0
    | _ + 1, 0 => 0
    | i + 1, j + 1 => H.hom i j
  zero i j hij := by
    rcases i with _ | i
    · rfl
    · rcases j with _ | j
      · rfl
      · exact H.zero i j fun h => hij (congrArg (· + 1) h)
  comm i := by
    rcases i with _ | i
    · rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_comp, zero_add,
        zero_add]
      rfl
    · have h := H.comm i
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
      rw [Homotopy.prevD_chainComplex] at h
      rcases i with _ | i
      · rw [Homotopy.dNext_zero_chainComplex, zero_add] at h
        rw [comp_zero]
        exact h.trans (congrArg (· + _) (zero_add _).symm)
      · rw [Homotopy.dNext_succ_chainComplex] at h
        exact h

/-- A chain map homotopic to one that respects the augmentations respects them too. -/
theorem comp_eq_of_homotopy {φ ψ : K ⟶ L} (h : φ.f 0 ≫ η = ε) (H : Homotopy ψ φ)
    (wη : L.d 1 0 ≫ η = 0) : ψ.f 0 ≫ η = ε := by
  have h' := H.comm 0
  rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add] at h'
  rw [h', Preadditive.add_comp, Category.assoc, wη, comp_zero, zero_add, h]

/-- A homotopy equivalence that respects the augmentations extends to a homotopy equivalence of
the augmented complexes. -/
def homotopyEquiv (e : HomotopyEquiv K L) (h : e.hom.f 0 ≫ η = ε) :
    HomotopyEquiv (ChainComplex.augment K ε wε) (ChainComplex.augment L η wη) :=
  have h' : e.inv.f 0 ≫ ε = η := by
    rw [← h, ← Category.assoc, ← comp_f]
    exact comp_eq_of_homotopy (φ := 𝟙 L) (Category.id_comp η) e.homotopyInvHomId wη
  { hom := map wε wη e.hom h
    inv := map wη wε e.inv h'
    homotopyHomInvId := (Homotopy.ofEq (map_comp wε wη wε e.hom h e.inv h' (by
      rw [comp_f, Category.assoc, h', h])).symm).trans
        ((homotopy wε wε _ (Category.id_comp ε) e.homotopyHomInvId).trans
          (Homotopy.ofEq (map_id wε)))
    homotopyInvHomId := (Homotopy.ofEq (map_comp wη wε wη e.inv h' e.hom h (by
      rw [comp_f, Category.assoc, h, h'])).symm).trans
        ((homotopy wη wη _ (Category.id_comp η) e.homotopyInvHomId).trans
          (Homotopy.ofEq (map_id wη))) }

end Homotopy

section Homology

variable [HasZeroMorphisms V] [CategoryWithHomology V] {K L : ChainComplex V ℕ} {Z : V}
  {ε : K.X 0 ⟶ Z} {η : L.X 0 ⟶ Z} (wε : K.d 1 0 ≫ ε = 0) (wη : L.d 1 0 ≫ η = 0)

/-- The cycles of an augmented complex are cycles of the complex. -/
noncomputable def cyclesTo (n : ℕ) :
    (ChainComplex.augment K ε wε).cycles (n + 1) ⟶ K.cycles n :=
  K.liftCycles ((ChainComplex.augment K ε wε).iCycles (n + 1)) _ rfl (by
    rw [← ChainComplex.augment_d_succ_succ K ε wε n]
    exact iCycles_d _ _ _)

/-- A cycle of an augmented complex and the corresponding cycle of the complex are the same
chain. -/
theorem cyclesTo_iCycles (n : ℕ) :
    cyclesTo wε n ≫ K.iCycles n = (ChainComplex.augment K ε wε).iCycles (n + 1) :=
  K.liftCycles_i _ _ _ _

/-- A boundary of an augmented complex is a boundary of the complex. -/
theorem toCycles_cyclesTo (n : ℕ) :
    (ChainComplex.augment K ε wε).toCycles (n + 2) (n + 1) ≫ cyclesTo wε n =
      K.toCycles (n + 1) n :=
  (cancel_mono (K.iCycles n)).1 (by
    rw [Category.assoc, cyclesTo_iCycles]
    exact ((ChainComplex.augment K ε wε).toCycles_i (n + 2) (n + 1)).trans
      (K.toCycles_i (n + 1) n).symm)

/-- The map from the homology of an augmented complex to the homology of the complex that sends
the class of a cycle to the class of the same cycle. -/
noncomputable def homologyTo (n : ℕ) :
    (ChainComplex.augment K ε wε).homology (n + 1) ⟶ K.homology n :=
  ((ChainComplex.augment K ε wε).homologyIsCokernel (n + 2) (n + 1) (by simp)).desc
    (CokernelCofork.ofπ (cyclesTo wε n ≫ K.homologyπ n)
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ K.homologyπ n) (toCycles_cyclesTo wε n)).trans
          (K.toCycles_comp_homologyπ (n + 1) n))))

/-- The map from the homology of an augmented complex to the homology of the complex sends the
class of a cycle to the class of the same cycle. -/
@[reassoc]
theorem homologyπ_homologyTo (n : ℕ) :
    (ChainComplex.augment K ε wε).homologyπ (n + 1) ≫ homologyTo wε n =
      cyclesTo wε n ≫ K.homologyπ n :=
  ((ChainComplex.augment K ε wε).homologyIsCokernel (n + 2) (n + 1) (by simp)).fac _
    WalkingParallelPair.one

/-- In a positive degree the homology of an augmented complex is that of the complex. -/
theorem isIso_homologyTo_succ (n : ℕ) : IsIso (homologyTo wε (n + 1)) := by
  let φ := (ChainComplex.augment K ε wε).isoSc' (n + 3) (n + 2) (n + 1) (by simp) (by simp)
  let ψ := (K.isoSc' (n + 2) (n + 1) n (by simp) (by simp)).symm
  let e : (ChainComplex.augment K ε wε).homology (n + 2) ≅ K.homology (n + 1) :=
    ShortComplex.homologyMapIso φ ≪≫ ShortComplex.homologyMapIso ψ
  have hc : cyclesTo wε (n + 1) =
      ShortComplex.cyclesMap φ.hom ≫ ShortComplex.cyclesMap ψ.hom := by
    refine (cancel_mono (K.iCycles (n + 1))).1 ((cyclesTo_iCycles wε (n + 1)).trans ?_)
    have h₁ := ShortComplex.cyclesMap_i φ.hom
    have h₂ := ShortComplex.cyclesMap_i ψ.hom
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (ShortComplex.cyclesMap φ.hom ≫ ·) h₂).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ ψ.hom.τ₂) h₁).symm
    exact ((Category.comp_id _).trans (Category.comp_id _)).symm
  have h : homologyTo wε (n + 1) = e.hom := by
    refine (cancel_epi ((ChainComplex.augment K ε wε).homologyπ (n + 2))).1
      ((homologyπ_homologyTo wε (n + 1)).trans ?_)
    have h₁ := ShortComplex.homologyπ_naturality φ.hom
    have h₂ := ShortComplex.homologyπ_naturality ψ.hom
    rw [hc]
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (ShortComplex.cyclesMap φ.hom ≫ ·) h₂).symm.trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ ShortComplex.homologyMap ψ.hom) h₁).symm.trans (Category.assoc _ _ _)
  rw [h]
  infer_instance

/-- The homology of an augmented complex maps monomorphically to that of the complex. -/
theorem mono_homologyTo (n : ℕ) : Mono (homologyTo wε n) := by
  let p : K.opcycles n ⟶ (ChainComplex.augment K ε wε).opcycles (n + 1) :=
    K.descOpcycles ((ChainComplex.augment K ε wε).pOpcycles (n + 1)) (n + 1) (by simp)
      ((ChainComplex.augment K ε wε).d_pOpcycles (n + 2) (n + 1))
  have h : homologyTo wε n ≫ K.homologyι n ≫ p =
      (ChainComplex.augment K ε wε).homologyι (n + 1) := by
    have hp : K.pOpcycles n ≫ p = (ChainComplex.augment K ε wε).pOpcycles (n + 1) :=
      K.p_descOpcycles _ _ _ _
    rw [← cancel_epi ((ChainComplex.augment K ε wε).homologyπ (n + 1)),
      homologyπ_homologyTo_assoc, homology_π_ι_assoc, homology_π_ι, hp]
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (ChainComplex.augment K ε wε).pOpcycles (n + 1)) (cyclesTo_iCycles wε n))
  have : Mono (homologyTo wε n ≫ K.homologyι n ≫ p) := by
    rw [h]
    infer_instance
  exact mono_of_mono _ (K.homologyι n ≫ p)

/-- The comparison of the homology of an augmented complex with that of the complex is natural for
chain maps that respect the augmentations. -/
theorem homologyMap_map_homologyTo (φ : K ⟶ L) (h : φ.f 0 ≫ η = ε) (n : ℕ) :
    homologyMap (map wε wη φ h) (n + 1) ≫ homologyTo wη n =
      homologyTo wε n ≫ homologyMap φ n := by
  rw [← cancel_epi ((ChainComplex.augment K ε wε).homologyπ (n + 1)),
    homologyπ_naturality_assoc, homologyπ_homologyTo, homologyπ_homologyTo_assoc,
    homologyπ_naturality, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ L.homologyπ n) ((cancel_mono (L.iCycles n)).1 ?_)
  rw [Category.assoc, Category.assoc, cyclesTo_iCycles, cyclesMap_i]
  exact (cyclesMap_i (map wε wη φ h) (n + 1)).trans
    ((congrArg (· ≫ φ.f n) (cyclesTo_iCycles wε n)).symm.trans (Category.assoc _ _ _))

end Homology

end Published2.AugmentedComplex
