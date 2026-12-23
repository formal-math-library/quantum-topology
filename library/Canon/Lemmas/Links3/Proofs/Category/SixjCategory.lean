/-
The tensor category of multiplicity-free 6j-symbols.
-/
import Canon.Lemmas.Links3.TensorCat.SixjMonoidal
import Canon.Other.Proofs.Category.FusionSymbols

/-!
# The tensor category of multiplicity-free 6j-symbols

Some proofs use the tensor category `Canon.FusionSymbols.Cat S` of a system `S` of multiplicity-free
6j-symbols. Its objects are finite homogeneous bases, its morphisms are matrices, and the basis of a
product is the set of pairs of basis vectors with a summand of the product of their degrees. The
objects of the official category `Published3.SixjSymbols.Cat` are families of vector spaces. For a
field and finitely many labels this file turns `S` into an official system of 6j-symbols and shows
that the family of the graded pieces of a based space is an equivalence of tensor categories.

## Main definitions and results

* `Published3.Links.SixjCategory.toOfficial`: the official system with the numbers of `S`.
* `Published3.Links.SixjCategory.pieces`: the functor between the two categories; it is linear and,
  by `Published3.Links.SixjCategory.pieces_isEquivalence`, an equivalence.
* `Published3.Links.SixjCategory.tensorIso`: it preserves the product of objects, and by
  `Published3.Links.SixjCategory.tensorIso_naturality` the product of morphisms.
* `Published3.Links.SixjCategory.map_associatorHom`,
  `Published3.Links.SixjCategory.map_associatorInv`: it preserves the associativity isomorphisms and
  their inverses.
* `Published3.Links.SixjCategory.map_leftUnitorHom`,
  `Published3.Links.SixjCategory.map_leftUnitorInv`,
  `Published3.Links.SixjCategory.map_rightUnitorHom`: it preserves the unit isomorphisms.
-/

open CategoryTheory MonoidalCategory TensorProduct

universe v u

noncomputable section

namespace Published3.Links.SixjCategory

open Canon.GradedVect SixjSymbols

variable {k : Type v} [Field k] {L : Type u}

section Pieces

/-- The vectors of degree `a` of a based graded space, by their coordinates. -/
def piece (X : Canon.GradedVect k L) (a : L) : Submodule k (X.Index → k) where
  carrier := {x | ∀ s, X.degree s ≠ a → x s = 0}
  add_mem' hx hy s h := by simp [hx s h, hy s h]
  zero_mem' _ _ := rfl
  smul_mem' r _ hx s h := by simp [hx s h]

variable {X Y Z : Canon.GradedVect k L} {a : L}

private theorem degree_eq {x : piece X a} {s : X.Index} (h : x.1 s ≠ 0) : X.degree s = a :=
  not_imp_comm.1 (x.2 s) h

/-- The action of a morphism on the row vectors of each degree. -/
def act (f : X ⟶ Y) (a : L) : piece X a →ₗ[k] piece Y a :=
  (matrix f).vecMulLinear.restrict fun x hx t ht => by
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases h : X.degree s = a
    · exact mul_eq_zero_of_right _ (matrix_eq_zero f (h.trans_ne ht.symm))
    · exact mul_eq_zero_of_left (hx s h) _

private theorem act_apply (f : X ⟶ Y) (x : piece X a) (t : Y.Index) :
    (act f a x).1 t = ∑ s, x.1 s * matrix f s t :=
  rfl

private theorem act_id (x : piece X a) : act (𝟙 X) a x = x := by
  classical
  exact Subtype.ext (funext fun t => by simp [act_apply, matrix_id_apply])

private theorem act_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : piece X a) :
    act (f ≫ g) a x = act g a (act f a x) :=
  Subtype.ext (Matrix.vecMul_vecMul x.1 (matrix f) (matrix g)).symm

private theorem act_add (f g : X ⟶ Y) : act (f + g) = act f + act g :=
  funext fun _ => LinearMap.ext fun x => Subtype.ext (Matrix.vecMul_add (matrix f) (matrix g) x.1)

private theorem act_smul (r : k) (f : X ⟶ Y) : act (r • f) = r • act f :=
  funext fun _ => LinearMap.ext fun x => Subtype.ext (Matrix.vecMul_smul x.1 r (matrix f))

open scoped Classical in
/-- The basis vector `s` if its degree is `a`, and zero otherwise. -/
private def vec (X : Canon.GradedVect k L) (a : L) (s : X.Index) : piece X a :=
  ⟨fun t => if s = t ∧ X.degree t = a then 1 else 0, fun _ h => if_neg fun h' => h h'.2⟩

private theorem eq_sum_vec (x : piece X a) : x = ∑ s, x.1 s • vec X a s := by
  classical
  refine Subtype.ext (funext fun t => ?_)
  rw [Submodule.coe_sum, Finset.sum_apply]
  by_cases h : X.degree t = a
  · simp [vec, h]
  · simp [vec, h, x.2 t h]

private theorem act_vec (f : X ⟶ Y) (s : X.Index) (t : Y.Index) :
    (act f (X.degree s) (vec X (X.degree s) s)).1 t = matrix f s t := by
  classical
  rw [act_apply, Finset.sum_eq_single s]
  · simp [vec]
  · exact fun s' _ hs => by simp [vec, hs.symm]
  · exact fun h => absurd (Finset.mem_univ s) h

/-- A morphism of based graded spaces is determined by its action on the graded pieces. -/
theorem act_injective :
    Function.Injective (act : (X ⟶ Y) → ∀ a, piece X a →ₗ[k] piece Y a) := fun f g h =>
  hom_ext fun s t => by rw [← act_vec, ← act_vec, h]

/-- Each family of linear maps between the graded pieces is the action of a morphism. -/
theorem act_surjective :
    Function.Surjective (act : (X ⟶ Y) → ∀ a, piece X a →ₗ[k] piece Y a) := fun g => by
  refine ⟨homMk (fun s t => (g (X.degree s) (vec X (X.degree s) s)).1 t) fun s t h =>
    (g (X.degree s) (vec X (X.degree s) s)).2 t h.symm, funext fun a => LinearMap.ext fun x =>
      Subtype.ext (funext fun t => ?_)⟩
  conv_rhs => rw [eq_sum_vec x]
  rw [map_sum, Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul]
  by_cases h : x.1 s = 0
  · simp [h]
  · obtain rfl := degree_eq h
    rfl

end Pieces

section Symbols

variable {S : Canon.FusionSymbols k L}

private theorem mem_of_F_ne_zero {x y z w p q : L} (h : S.F x y z w p q ≠ 0) :
    p ∈ S.fusion x y ∧ w ∈ S.fusion p z ∧ q ∈ S.fusion y z ∧ w ∈ S.fusion x q :=
  not_imp_comm.1 (S.F_eq_zero x y z w p q) h

/-- A sum over trees without multiplicities is a sum over their inner labels. -/
private theorem sum_trees [Fintype L] {W : L → Type} [∀ m, Fintype (W m)]
    [∀ m, Subsingleton (W m)] {s : Finset L} {g : L → k} (hs : ∀ m, W m → m ∈ s)
    (hg : ∀ m, g m ≠ 0 → Nonempty (W m)) : ∑ r : Σ m, W m, g r.1 = ∑ m ∈ s, g m := by
  rw [Fintype.sum_sigma, ← Finset.sum_subset (Finset.subset_univ s)]
  · refine Finset.sum_congr rfl fun m _ => ?_
    by_cases h : g m = 0
    · simp [h]
    · obtain ⟨w⟩ := hg m h
      exact Fintype.sum_subsingleton _ w
  · exact fun m _ hm => Finset.sum_eq_zero fun w _ => absurd (hs m w) hm

variable [Fintype L] [DecidableEq L]

variable (S) in
/-- The official system with the unit, the fusion rules and the numbers of given 6j-symbols. -/
def toOfficial : SixjSymbols k L where
  V a b c := PLift (c ∈ S.fusion a b)
  one := S.unit
  unitL a := ⟨by simp [S.fusion_unit]⟩
  unitR a := ⟨by simp [S.unit_fusion]⟩
  F a b c u l r := S.F a b c u l.1 r.1
  Finv a b c u r l := S.Finv a b c u r.1 l.1
  unitL_unique _ _ := rfl
  unitR_unique _ _ := rfl
  vacuum_right a b h := by simpa [S.fusion_unit, eq_comm] using h.down
  vacuum_left a b h := by simpa [S.unit_fusion, eq_comm] using h.down
  F_mul_Finv a b c u l l' := by
    refine (sum_trees (g := fun q => S.F a b c u l.1 q * S.Finv a b c u q l'.1)
      (s := S.fusion b c) (fun q r => r.2.down) fun q hq => ?_).trans
      ((S.sum_F_mul_Finv l.2.1.down l.2.2.down l'.2.1.down l'.2.2.down).trans ?_)
    · have h := mem_of_F_ne_zero (left_ne_zero_of_mul hq)
      exact ⟨⟨h.2.2.2⟩, ⟨h.2.2.1⟩⟩
    · congr 1
      exact propext ⟨fun h => Sigma.ext h (Subsingleton.helim (by rw [h]) _ _), congrArg Sigma.fst⟩
  Finv_mul_F a b c u r r' := by
    refine (sum_trees (g := fun p => S.Finv a b c u r.1 p * S.F a b c u p r'.1)
      (s := S.fusion a b) (fun p l => l.1.down) fun p hp => ?_).trans
      ((S.sum_Finv_mul_F r.2.2.down r.2.1.down r'.2.2.down r'.2.1.down).trans ?_)
    · have h := mem_of_F_ne_zero (right_ne_zero_of_mul hp)
      exact ⟨⟨h.1⟩, ⟨h.2.1⟩⟩
    · congr 1
      exact propext ⟨fun h => Sigma.ext h (Subsingleton.helim (by rw [h]) _ _), congrArg Sigma.fst⟩
  triangle x w u ψ ψ' := (S.F_unit x w u ψ.down).trans (if_pos (Subsingleton.elim ψ ψ')).symm
  pentagon x y z w u p q s t _ _ _ _ _ _ := by
    have h₁ (c : k) (p : Prop) [Decidable p] (hc : c ≠ 0 → p) : ∑ _ : PLift p, c = c := by
      by_cases h : p
      · exact Fintype.sum_subsingleton _ ⟨h⟩
      · rw [not_imp_comm.1 hc h, Finset.sum_const_zero]
    refine (h₁ _ _ fun h => (mem_of_F_ne_zero (right_ne_zero_of_mul h)).2.1).trans
      ((S.pentagon x y z w u p q t s).trans ((Finset.sum_subset (Finset.subset_univ _)
        fun r _ hr => ?_).trans (Finset.sum_congr rfl fun r _ => ?_)))
    · by_contra h
      exact hr (mem_of_F_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul h))).2.2.1
    · have key (h : S.F x y z q p r * S.F x r w u q s * S.F y z w s r t ≠ 0) :
          q ∈ S.fusion x r ∧ r ∈ S.fusion y z ∧ s ∈ S.fusion r w :=
        have h' := (mem_of_F_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul h))).2.2
        ⟨h'.2, h'.1, (mem_of_F_ne_zero (right_ne_zero_of_mul h)).2.1⟩
      dsimp only
      rw [h₁ _ _ fun h => (key h).2.2, h₁ _ _ fun h => (key h).2.1, h₁ _ _ fun h => (key h).1]

end Symbols

variable [Fintype L] [DecidableEq L] {S : Canon.FusionSymbols k L}

section Functor

variable (S) in
/-- The family of the graded pieces of a based graded space. -/
abbrev family (X : Canon.GradedVect k L) : (toOfficial S).Cat where
  space a := piece X a

variable (S) in
/-- The functor to the official category, which sends a based graded space to the family of its
graded pieces. -/
def pieces : S.Cat ⥤ (toOfficial S).Cat where
  obj X := family S X
  map f := act f
  map_id _ := funext fun _ => LinearMap.ext act_id
  map_comp f g := funext fun _ => LinearMap.ext (act_comp f g)

instance : (pieces S).Additive where
  map_add := act_add _ _

instance : (pieces S).Linear k where
  map_smul f r := act_smul r f

instance : (pieces S).Faithful where
  map_injective h := act_injective h

instance : (pieces S).Full where
  map_surjective := act_surjective

/-- The based graded space of bases of the vector spaces of a family. -/
private abbrev basedSpace (A : (toOfficial S).Cat) : Canon.GradedVect k L where
  Index := Σ a, Fin (Module.finrank k (A.space a))
  degree := Sigma.fst

/-- The coordinates at the basis vectors of degree `a`. -/
private def coordinates (A : (toOfficial S).Cat) (a : L) :
    piece (basedSpace A) a →ₗ[k] Fin (Module.finrank k (A.space a)) → k :=
  LinearMap.funLeft k k (fun n => (⟨a, n⟩ : (basedSpace A).Index)) ∘ₗ
    (piece (basedSpace A) a).subtype

private theorem coordinates_bijective (A : (toOfficial S).Cat) (a : L) :
    Function.Bijective (coordinates A a) := by
  let ι (n : Fin (Module.finrank k (A.space a))) : (basedSpace A).Index := ⟨a, n⟩
  have hι : Function.Injective ι := fun m n h => eq_of_heq (Sigma.mk.inj h).2
  refine ⟨fun x y h => Subtype.ext (funext fun ⟨b, n⟩ => ?_), fun v =>
    ⟨⟨Function.extend ι v 0, fun p hp => Function.extend_apply' _ _ _ ?_⟩,
      funext fun n => hι.extend_apply v 0 n⟩⟩
  · by_cases hb : b = a
    · subst hb
      exact congrFun h n
    · exact (x.2 ⟨b, n⟩ hb).trans (y.2 ⟨b, n⟩ hb).symm
  · rintro ⟨n, rfl⟩
    exact hp rfl

instance : (pieces S).EssSurj where
  mem_essImage A :=
    let e (a : L) : piece (basedSpace A) a ≃ₗ[k] A.space a :=
      LinearEquiv.ofBijective (coordinates A a) (coordinates_bijective A a) ≪≫ₗ
        (Module.finBasis k (A.space a)).equivFun.symm
    ⟨basedSpace A, ⟨fun a => (e a).toLinearMap, fun a => (e a).symm.toLinearMap,
      funext fun a => LinearMap.ext (e a).symm_apply_apply,
      funext fun a => LinearMap.ext (e a).apply_symm_apply⟩⟩

/-- **The categories.** The category of a system of 6j-symbols is equivalent to the official one. -/
theorem pieces_isEquivalence : (pieces S).IsEquivalence where

end Functor

section Products

/-- The product of vectors of degrees `a` and `b` in the piece of degree `c` of the product. -/
private def pieceMul (X Y : Canon.GradedVect k L) (a b c : L) :
    piece X a ⊗[k] piece Y b →ₗ[k] piece (S.tensor X Y) c :=
  TensorProduct.lift (LinearMap.mk₂ k
    (fun x y => ⟨fun i => if i.2.1 = c then x.1 i.1.1 * y.1 i.1.2 else 0, fun _ h => if_neg h⟩)
    (fun x x' y => Subtype.ext (funext fun i => by
      simp only [Submodule.coe_add, Pi.add_apply]
      split_ifs <;> simp [add_mul]))
    (fun r x y => Subtype.ext (funext fun i => by
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp [mul_assoc]))
    (fun x y y' => Subtype.ext (funext fun i => by
      simp only [Submodule.coe_add, Pi.add_apply]
      split_ifs <;> simp [mul_add]))
    (fun r x y => Subtype.ext (funext fun i => by
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp [mul_left_comm])))

/-- The map from the product of the families of two based graded spaces to the family of their
product. -/
private def mulHom (X Y : Canon.GradedVect k L) :
    SixjSymbols.tensorObj (family S X) (family S Y) ⟶ family S (S.tensor X Y) :=
  fun c => desc fun a b _ => pieceMul X Y a b c

private theorem mulHom_split (X Y : Canon.GradedVect k L) {a b c : L} (ξ : (toOfficial S).V a b c)
    (x : piece X a) (y : piece Y b) (i : (S.tensor X Y).Index) :
    (mulHom X Y c (split (A := family S X) (B := family S Y) ξ (x ⊗ₜ y))).1 i =
      if i.2.1 = c then x.1 i.1.1 * y.1 i.1.2 else 0 :=
  congrArg (fun w : piece (S.tensor X Y) c => w.1 i)
    (desc_split (A := family S X) (B := family S Y) (fun a b _ => pieceMul X Y a b c) ξ (x ⊗ₜ y))

/-- The product of two basis vectors as a vector of the product of the families, if the label `c`
occurs in the product of their degrees, and zero otherwise. -/
private def pureVec (X Y : Canon.GradedVect k L) (c : L) (s : X.Index) (t : Y.Index) :
    (SixjSymbols.tensorObj (family S X) (family S Y)).space c :=
  if h : c ∈ S.fusion (X.degree s) (Y.degree t) then
    split (D := toOfficial S) (A := family S X) (B := family S Y) ⟨h⟩
      (vec X (X.degree s) s ⊗ₜ vec Y (Y.degree t) t)
  else 0

/-- The map from the family of a product of based graded spaces to the product of their
families. -/
private def mulInv (X Y : Canon.GradedVect k L) :
    family S (S.tensor X Y) ⟶ SixjSymbols.tensorObj (family S X) (family S Y) :=
  fun c => ∑ i : (S.tensor X Y).Index,
    (LinearMap.proj i ∘ₗ (piece (S.tensor X Y) c).subtype).smulRight (pureVec X Y c i.1.1 i.1.2)

private theorem mulInv_apply (X Y : Canon.GradedVect k L) {c : L} (w : piece (S.tensor X Y) c) :
    mulInv X Y c w = ∑ i : (S.tensor X Y).Index, w.1 i • pureVec X Y c i.1.1 i.1.2 :=
  LinearMap.sum_apply ..

private theorem mulHom_comp_mulInv (X Y : Canon.GradedVect k L) :
    mulHom (S := S) X Y ≫ mulInv X Y = 𝟙 _ := by
  refine funext fun c => split_ext fun a b ξ x y => ?_
  have h₁ : split ξ (x ⊗ₜ[k] y) = ∑ s, ∑ t, (x.1 s * y.1 t) •
      split (A := family S X) (B := family S Y) ξ (vec X a s ⊗ₜ[k] vec Y b t) := by
    conv_lhs => rw [eq_sum_vec x, eq_sum_vec y]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul,
      map_sum, map_smul]
    exact Finset.sum_comm
  refine (mulInv_apply X Y _).trans ((Finset.sum_congr rfl fun i _ =>
    congrArg (· • pureVec X Y c i.1.1 i.1.2) (mulHom_split X Y ξ x y i)).trans ?_)
  refine (Canon.FusionSymbols.sum_tensor_index (S := S) fun s t z =>
    (if z = c then x.1 s * y.1 t else 0) • pureVec X Y c s t).trans ?_
  refine Eq.trans (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_) h₁.symm
  by_cases h : x.1 s * y.1 t = 0
  · simp [h]
  · obtain rfl := degree_eq (left_ne_zero_of_mul h)
    obtain rfl := degree_eq (right_ne_zero_of_mul h)
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq', if_pos ξ.down]
    rw [pureVec, dif_pos ξ.down]
    rfl

private theorem mulHom_pureVec (X Y : Canon.GradedVect k L) {c : L} {i j : (S.tensor X Y).Index}
    (hi : i.2.1 = c) : (mulHom X Y c (pureVec X Y c i.1.1 i.1.2)).1 j = (vec _ c i).1 j := by
  have h : c ∈ S.fusion (X.degree i.1.1) (Y.degree i.1.2) := hi ▸ i.2.2
  rw [pureVec, dif_pos h]
  refine (mulHom_split X Y (S := S) ⟨h⟩ _ _ j).trans ?_
  simp only [vec]
  grind

private theorem mulInv_comp_mulHom (X Y : Canon.GradedVect k L) :
    mulInv (S := S) X Y ≫ mulHom X Y = 𝟙 _ := by
  refine funext fun c => LinearMap.ext fun w => ?_
  refine ((congrArg (mulHom X Y c) (mulInv_apply X Y w)).trans ?_).trans (eq_sum_vec w).symm
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : w.1 i = 0
  · simp [h]
  · exact congrArg (w.1 i • ·) (Subtype.ext (funext fun j => mulHom_pureVec X Y (degree_eq h)))

/-- **The products of objects.** The family of a product of two based graded spaces is the product
of their families. -/
def tensorIso (X Y : Canon.GradedVect k L) :
    SixjSymbols.tensorObj (family S X) (family S Y) ≅ family S (S.tensor X Y) :=
  ⟨mulHom X Y, mulInv X Y, mulHom_comp_mulInv X Y, mulInv_comp_mulHom X Y⟩

/-- The isomorphism sends the product `x ⊗ y` in the summand of a splitting of `c` to the vector
with the coordinates `x s * y t` at the basis vectors of degree `c`. -/
theorem tensorIso_hom_split (X Y : Canon.GradedVect k L) {a b c : L} (ξ : (toOfficial S).V a b c)
    (x : piece X a) (y : piece Y b) (i : (S.tensor X Y).Index) :
    ((tensorIso X Y).hom c (split (A := family S X) (B := family S Y) ξ (x ⊗ₜ y))).1 i =
      if i.2.1 = c then x.1 i.1.1 * y.1 i.1.2 else 0 :=
  mulHom_split X Y ξ x y i

variable {X X' Y Y' Z : Canon.GradedVect k L}

omit [Fintype L] in
private theorem matrix_tensorMap (f : X ⟶ X') (g : Y ⟶ Y') (i : (S.tensor X Y).Index)
    (j : (S.tensor X' Y').Index) : matrix (S.tensorMap f g) i j =
      if i.2.1 = j.2.1 then matrix f i.1.1 j.1.1 * matrix g i.1.2 j.1.2 else 0 := by
  rw [Canon.FusionSymbols.tensorMap, matrix_homMk]
  congr

/-- **The products of morphisms.** The product of morphisms of based graded spaces acts on the
families as the product of their actions. -/
theorem tensorIso_naturality (f : X ⟶ X') (g : Y ⟶ Y') :
    SixjSymbols.tensorHom ((pieces S).map f) ((pieces S).map g) ≫ (tensorIso X' Y').hom =
      (tensorIso X Y).hom ≫ (pieces S).map (S.tensorMap f g) := by
  refine funext fun c => split_ext fun a b ξ x y => Subtype.ext (funext fun j => ?_)
  refine (congrArg (fun w => (mulHom X' Y' c w).1 j) (tensorHom_split _ _ ξ x y)).trans ?_
  refine (mulHom_split X' Y' ξ _ _ j).trans (Eq.trans ?_ (Finset.sum_congr rfl fun i _ =>
    congrArg₂ (· * ·) (mulHom_split X Y ξ x y i) (matrix_tensorMap f g i j)).symm)
  refine Eq.trans ?_ (Canon.FusionSymbols.sum_tensor_index (S := S) fun s t z =>
    (if z = c then x.1 s * y.1 t else 0) *
      (if z = j.2.1 then matrix f s j.1.1 * matrix g t j.1.2 else 0)).symm
  split_ifs with h
  · refine (Finset.sum_mul_sum ..).trans (Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun t _ => ?_)
    by_cases h₀ : x.1 s * y.1 t = 0
    · exact ((mul_mul_mul_comm ..).trans (mul_eq_zero_of_left h₀ _)).trans (by simp [h₀])
    · obtain rfl := degree_eq (left_ne_zero_of_mul h₀)
      obtain rfl := degree_eq (right_ne_zero_of_mul h₀)
      rw [Finset.sum_eq_single_of_mem c ξ.down fun z _ hz => by rw [if_neg hz, zero_mul],
        if_pos rfl, if_pos h.symm, mul_mul_mul_comm]
      rfl
  · exact (Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ =>
      Finset.sum_eq_zero fun z _ => by split_ifs <;> simp_all).symm

end Products

section Coherence

variable (X Y Z : Canon.GradedVect k L)

omit [Fintype L] in
/-- The associativity isomorphism of based graded spaces on a pure tensor, in coordinates. -/
private theorem act_associatorHom {a b c e u : L} (he : e ∈ S.fusion a b) (x : piece X a)
    (y : piece Y b) (z : piece Z c) (w : piece (S.tensor (S.tensor X Y) Z) u)
    (hw : ∀ i, w.1 i = if i.2.1 = u then
      (if i.1.1.2.1 = e then x.1 i.1.1.1.1 * y.1 i.1.1.1.2 else 0) * z.1 i.1.2 else 0)
    (j : (S.tensor X (S.tensor Y Z)).Index) : (act (S.associatorHom X Y Z) u w).1 j =
      if j.2.1 = u then
        S.F a b c u e j.1.2.2.1 * (x.1 j.1.1 * (y.1 j.1.2.1.1 * z.1 j.1.2.1.2)) else 0 := by
  classical
  refine (Finset.sum_congr rfl fun i _ => congrArg (· * _) (hw i)).trans ?_
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    ((S.sum_left_collapse j.1.1 j.1.2.1.1 j.1.2.1.2 j.2.1 (fun p => if j.2.1 = u ∧ p = e then
      S.F (X.degree j.1.1) (Y.degree j.1.2.1.1) (Z.degree j.1.2.1.2) j.2.1 p j.1.2.2.1 *
        (x.1 j.1.1 * (y.1 j.1.2.1.1 * z.1 j.1.2.1.2)) else 0)
      fun p hp => by rw [S.F_eq_zero _ _ _ _ _ _ (fun h => hp h.2.1), zero_mul, ite_self]).trans ?_)
  · simp only [Canon.FusionSymbols.associatorHom, matrix_homMk]
    obtain ⟨⟨⟨⟨s, t⟩, p, hp⟩, r⟩, v, hv⟩ := i
    obtain ⟨⟨s', ⟨t', r'⟩, q, hq⟩, v', hv'⟩ := j
    dsimp only
    by_cases h : s = s' ∧ t = t' ∧ r = r' ∧ v = v'
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      simp only [and_self, if_true, ite_and, ite_mul, zero_mul]
      split_ifs <;> ring
    · rw [if_neg h, if_neg h, mul_zero]
  · by_cases h : x.1 j.1.1 * (y.1 j.1.2.1.1 * z.1 j.1.2.1.2) = 0
    · simp [h]
    · simp only [degree_eq (left_ne_zero_of_mul h),
        degree_eq (left_ne_zero_of_mul (right_ne_zero_of_mul h)),
        degree_eq (right_ne_zero_of_mul (right_ne_zero_of_mul h))]
      rw [Finset.sum_eq_single_of_mem e he fun p _ hp => if_neg fun h' => hp h'.2]
      by_cases hu : j.2.1 = u
      · rw [if_pos ⟨hu, rfl⟩, if_pos hu, hu]
      · rw [if_neg fun h => hu h.1, if_neg hu]

/-- A commutative square with two isomorphisms as opposite sides, read backwards. -/
private theorem comp_inv_eq_inv_comp {C : Type*} [Category C] {P P' Q Q' : C} {α : P ≅ P'}
    {a : Q ≅ Q'} {f : P ⟶ Q} {g : P' ⟶ Q'} (h : f ≫ a.hom = α.hom ≫ g) :
    g ≫ a.inv = α.inv ≫ f := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- **The associativity isomorphisms** agree. -/
theorem map_associatorHom :
    SixjSymbols.tensorHom (tensorIso X Y).hom (𝟙 (family S Z)) ≫ (tensorIso (S.tensor X Y) Z).hom ≫
        (pieces S).map (S.associatorHom X Y Z) =
      SixjSymbols.associatorHom (family S X) (family S Y) (family S Z) ≫
        SixjSymbols.tensorHom (𝟙 (family S X)) (tensorIso Y Z).hom ≫
          (tensorIso X (S.tensor Y Z)).hom := by
  refine funext fun u => split_ext₃ fun a b c e ξ η x y z => Subtype.ext (funext fun j => ?_)
  refine (act_associatorHom X Y Z ξ.down x y z _ (fun i => ?_) j).trans ?_
  · refine (congrArg (fun w => (mulHom (S.tensor X Y) Z u w).1 i)
      (tensorHom_split (mulHom X Y) (𝟙 (family S Z)) η _ z)).trans ?_
    refine (mulHom_split (S.tensor X Y) Z η _ _ i).trans ?_
    exact congrArg (fun r => if i.2.1 = u then r * z.1 i.1.2 else 0) (mulHom_split X Y ξ x y i.1.1)
  · let T := SixjSymbols.tensorHom (𝟙 (family S X)) (mulHom Y Z) ≫ mulHom X (S.tensor Y Z)
    have hT (r : Σ f, (toOfficial S).V a f u × (toOfficial S).V b c f) :
        (T u (split r.2.1 (x ⊗ₜ split (A := family S Y) (B := family S Z) r.2.2 (y ⊗ₜ z)))).1 j =
          if j.2.1 = u then x.1 j.1.1 *
            (if j.1.2.2.1 = r.1 then y.1 j.1.2.1.1 * z.1 j.1.2.1.2 else 0) else 0 := by
      refine (congrArg (fun w => (mulHom X (S.tensor Y Z) u w).1 j)
        (tensorHom_split (𝟙 (family S X)) (mulHom Y Z) r.2.1 x _)).trans ?_
      refine (mulHom_split X (S.tensor Y Z) r.2.1 _ _ j).trans ?_
      exact congrArg (fun r => if j.2.1 = u then x.1 j.1.1 * r else 0)
        (mulHom_split Y Z r.2.2 y z j.1.2)
    refine Eq.trans ?_ (congrArg (fun w => (T u w).1 j) (associatorHom_split
      (family S X) (family S Y) (family S Z) ξ η x y z)).symm
    simp only [map_sum, map_smul]
    rw [Submodule.coe_sum, Finset.sum_apply]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun r _ =>
      congrArg (S.F a b c u e r.1 * ·) (hT r)).symm
    refine Eq.trans ?_ (sum_trees
      (W := fun f => PLift (u ∈ S.fusion a f) × PLift (f ∈ S.fusion b c))
      (s := Finset.univ) (g := fun q => S.F a b c u e q * if j.2.1 = u then x.1 j.1.1 *
        (if j.1.2.2.1 = q then y.1 j.1.2.1.1 * z.1 j.1.2.1.2 else 0) else 0)
      (fun q _ => Finset.mem_univ q) fun q hq => ?_).symm
    · simp only [mul_ite, mul_zero]
      split_ifs <;> simp
    · have h := mem_of_F_ne_zero (left_ne_zero_of_mul hq)
      exact ⟨⟨h.2.2.2⟩, ⟨h.2.2.1⟩⟩

/-- **The inverse associativity isomorphisms** agree. -/
theorem map_associatorInv :
    SixjSymbols.tensorHom (𝟙 (family S X)) (tensorIso Y Z).hom ≫
        (tensorIso X (S.tensor Y Z)).hom ≫ (pieces S).map (S.associatorInv X Y Z) =
      SixjSymbols.associatorInv (family S X) (family S Y) (family S Z) ≫
        SixjSymbols.tensorHom (tensorIso X Y).hom (𝟙 (family S Z)) ≫
          (tensorIso (S.tensor X Y) Z).hom := by
  let a := (pieces S).mapIso ⟨S.associatorHom X Y Z, S.associatorInv X Y Z,
    S.associatorHom_inv X Y Z, S.associatorInv_hom X Y Z⟩
  exact (Category.assoc ..).symm.trans (comp_inv_eq_inv_comp
    (α := α_ (family S X) (family S Y) (family S Z)) (a := a)
      ((Category.assoc ..).trans (map_associatorHom X Y Z)))

/-- The isomorphism of the unit objects. -/
def unitIso : tensorUnit (toOfficial S) ≅ family S (single S.unit) where
  hom a :=
    { toFun v := ⟨fun _ => ∑ h, v h, fun _ h => Finset.sum_eq_zero fun h' _ =>
        absurd h'.down.down.symm h⟩
      map_add' v w := Subtype.ext (funext fun _ => Finset.sum_add_distrib)
      map_smul' r v := Subtype.ext (funext fun _ => (Finset.mul_sum _ _ _).symm) }
  inv a :=
    { toFun w := fun _ => w.1 ⟨⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  hom_inv_id := funext fun a => LinearMap.ext fun v => funext fun h => Fintype.sum_subsingleton v h
  inv_hom_id := funext fun a => LinearMap.ext fun w => Subtype.ext (funext fun s => by
    by_cases h : w.1 s = 0
    · exact (Finset.sum_eq_zero fun _ _ => h).trans h.symm
    · exact Fintype.sum_subsingleton (fun _ => w.1 s) ⟨⟨(degree_eq h).symm⟩⟩)

/-- The isomorphism of the unit objects sends the vector `1` to the basis vector. -/
private theorem unitIso_vacuum (s : PUnit) :
    (unitIso.hom (toOfficial S).one (vacuum (toOfficial S))).1 s = 1 :=
  Fintype.sum_subsingleton _ ⟨⟨rfl⟩⟩

/-- **The left unit isomorphisms** agree. -/
theorem map_leftUnitorHom :
    SixjSymbols.tensorHom unitIso.hom (𝟙 (family S X)) ≫ (tensorIso (single S.unit) X).hom ≫
      (pieces S).map (S.leftUnitorHom X) = SixjSymbols.leftUnitorHom (family S X) := by
  classical
  refine funext fun c => unit_split_ext fun x => Subtype.ext (funext fun s => ?_)
  refine Eq.trans ?_ (congrArg (fun w => w.1 s) (leftUnitorHom_split (family S X) x)).symm
  have h (i : (S.tensor (single S.unit) X).Index) :
      (mulHom (single S.unit) X c (SixjSymbols.tensorHom unitIso.hom (𝟙 (family S X)) c
        (split ((toOfficial S).unitR c) (vacuum (toOfficial S) ⊗ₜ x)))).1 i =
      if i.2.1 = c then x.1 i.1.2 else 0 := by
    refine (congrArg (fun w => (mulHom (single S.unit) X c w).1 i) (tensorHom_split unitIso.hom
      (𝟙 (family S X)) ((toOfficial S).unitR c) (vacuum (toOfficial S)) x)).trans ?_
    refine (mulHom_split (single S.unit) X ((toOfficial S).unitR c) _ x i).trans ?_
    rw [unitIso_vacuum, one_mul]
  refine (Finset.sum_congr rfl fun i _ =>
    congrArg (· * matrix (S.leftUnitorHom X) i s) (h i)).trans ?_
  refine (Canon.FusionSymbols.sum_tensor_index (S := S) (X := single S.unit)
    fun _ t z => (if z = c then x.1 t else 0) * if t = s then 1 else 0).trans ?_
  simpa [S.unit_fusion] using fun h : ¬c = X.degree s => (x.2 s (Ne.symm h)).symm

/-- **The inverse left unit isomorphisms** agree. -/
theorem map_leftUnitorInv :
    (pieces S).map (S.leftUnitorInv X) = SixjSymbols.leftUnitorInv (family S X) ≫
      SixjSymbols.tensorHom unitIso.hom (𝟙 (family S X)) ≫ (tensorIso (single S.unit) X).hom := by
  let a := (pieces S).mapIso ⟨S.leftUnitorHom X, S.leftUnitorInv X, S.leftUnitorHom_inv X,
    S.leftUnitorInv_hom X⟩
  exact (Category.id_comp _).symm.trans (comp_inv_eq_inv_comp (α := λ_ (family S X)) (a := a)
    ((Category.assoc ..).trans ((map_leftUnitorHom X).trans (Category.comp_id _).symm)))

/-- **The right unit isomorphisms** agree. -/
theorem map_rightUnitorHom :
    SixjSymbols.tensorHom (𝟙 (family S X)) unitIso.hom ≫ (tensorIso X (single S.unit)).hom ≫
      (pieces S).map (S.rightUnitorHom X) = SixjSymbols.rightUnitorHom (family S X) := by
  classical
  refine funext fun c => split_unit_ext fun x => Subtype.ext (funext fun s => ?_)
  refine Eq.trans ?_ (congrArg (fun w => w.1 s) (rightUnitorHom_split (family S X) x)).symm
  have h (i : (S.tensor X (single S.unit)).Index) :
      (mulHom X (single S.unit) c (SixjSymbols.tensorHom (𝟙 (family S X)) unitIso.hom c
        (split ((toOfficial S).unitL c) (x ⊗ₜ vacuum (toOfficial S))))).1 i =
      if i.2.1 = c then x.1 i.1.1 else 0 := by
    refine (congrArg (fun w => (mulHom X (single S.unit) c w).1 i) (tensorHom_split
      (𝟙 (family S X)) unitIso.hom ((toOfficial S).unitL c) x (vacuum (toOfficial S)))).trans ?_
    refine (mulHom_split X (single S.unit) ((toOfficial S).unitL c) x _ i).trans ?_
    rw [unitIso_vacuum, mul_one]
  refine (Finset.sum_congr rfl fun i _ =>
    congrArg (· * matrix (S.rightUnitorHom X) i s) (h i)).trans ?_
  refine (Canon.FusionSymbols.sum_tensor_index (S := S) (Y := single S.unit)
    fun t _ z => (if z = c then x.1 t else 0) * if t = s then 1 else 0).trans ?_
  simpa [S.fusion_unit] using fun h : ¬c = X.degree s => (x.2 s (Ne.symm h)).symm

/-- The functor to the official category is monoidal. -/
instance : (pieces S).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := unitIso
      μIso := tensorIso
      μIso_hom_natural_left {_ Y} f Z := (congrArg
        (fun g => SixjSymbols.tensorHom ((pieces S).map f) g ≫ (tensorIso Y Z).hom)
          ((pieces S).map_id Z).symm).trans (tensorIso_naturality f (𝟙 Z))
      μIso_hom_natural_right {_ Y} Z f := (congrArg
        (fun g => SixjSymbols.tensorHom g ((pieces S).map f) ≫ (tensorIso Z Y).hom)
          ((pieces S).map_id Z).symm).trans (tensorIso_naturality (𝟙 Z) f)
      associativity := map_associatorHom
      left_unitality X := (map_leftUnitorHom X).symm
      right_unitality X := (map_rightUnitorHom X).symm }

end Coherence

end Published3.Links.SixjCategory
