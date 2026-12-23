/-
Koszul factorizations built from lists of pairs.
-/
import Canon.Algebra.Homology.MatrixFactorization.TensorProduct
import Canon.Lemmas.Links2.Koszul.Step
import Canon.Lemmas.MatrixFactorization.KoszulRegular
import Canon.Lemmas.MatrixFactorization.OfMatrixKoszul

/-!
# Koszul factorizations built from lists of pairs

The proofs build the Koszul factorization of a list of pairs of elements of a commutative ring on a
module `N`, one pair at a time: the module `MatrixFactorization.Kos.Carrier N l` with the
endomorphism `MatrixFactorization.Kos.diff N l`.  Officially it is the tensor product
`Published2.Koszul.factorization N a b` of `N` with the factorization of two sequences, which has an
even and an odd module.  The first pair of the list is the last one of the sequences.

## Main definitions

* `Published2.Links.MatrixFactorization.carrierEquiv`: the module of the proofs is the sum of the
  two official modules.

## Main results

* `Published2.Links.MatrixFactorization.carrierEquiv_diff`: this respects the differentials.
* `Published2.Links.MatrixFactorization.carrierEquiv_map`: and the maps of the coefficients.
* `Published2.Links.MatrixFactorization.stepEquiv_step`: one step of the proofs is the tensor
  product with the factorization of a pair.
-/

universe v u

open MatrixFactorization TensorProduct

noncomputable section

namespace Published2.Links.MatrixFactorization

variable {S : Type u} [CommRing S]

section Step

variable {w w' : S} (M : Duplex.{v} S w) (a b : S) (hw : a * b + w = w')

/-- Two copies of the module of a factorization `M` are the module of the total factorization. -/
def stepEquiv : ((M.X₀ × M.X₁) × (M.X₀ × M.X₁)) ≃ₗ[S]
    (Published3.Factorization.koszulTensor a b hw M).X₀ ×
      (Published3.Factorization.koszulTensor a b hw M).X₁ where
  toFun x := ((x.1.1, x.2.2), (x.1.2, x.2.1))
  invFun x := ((x.1.1, x.2.1), (x.2.2, x.1.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- **One step**: the endomorphism that the proofs make out of the differential of a factorization
and a pair is the differential of the official total factorization, its tensor product with the
factorization of the pair. -/
theorem stepEquiv_step (z : (M.X₀ × M.X₁) × (M.X₀ × M.X₁)) :
    stepEquiv M a b hw (Kos.step M.oddEnd a b z) =
      (Published3.Factorization.koszulTensor a b hw M).oddEnd (stepEquiv M a b hw z) :=
  Prod.ext (Prod.ext rfl (sub_eq_add_neg _ _)) (Prod.ext rfl (sub_eq_add_neg _ _))

end Step

/-- An isomorphism of factorizations on the sums of their two modules. -/
private theorem exists_equiv_of_iso {w : S} {M K : Duplex.{v} S w} (f : M ≅ K) :
    ∃ e : (M.X₀ × M.X₁) ≃ₗ[S] K.X₀ × K.X₁, ∀ x, e (M.oddEnd x) = K.oddEnd (e x) := by
  have h (x : M.X₀) : f.inv.f₀ (f.hom.f₀ x) = x :=
    LinearMap.congr_fun (congrArg Duplex.Hom.f₀ f.hom_inv_id) x
  have h' (x : M.X₁) : f.inv.f₁ (f.hom.f₁ x) = x :=
    LinearMap.congr_fun (congrArg Duplex.Hom.f₁ f.hom_inv_id) x
  have k (x : K.X₀) : f.hom.f₀ (f.inv.f₀ x) = x :=
    LinearMap.congr_fun (congrArg Duplex.Hom.f₀ f.inv_hom_id) x
  have k' (x : K.X₁) : f.hom.f₁ (f.inv.f₁ x) = x :=
    LinearMap.congr_fun (congrArg Duplex.Hom.f₁ f.inv_hom_id) x
  exact ⟨.ofLinearMap (f.hom.f₀.prodMap f.hom.f₁) (f.inv.f₀.prodMap f.inv.f₁)
    (LinearMap.ext fun x => Prod.ext (k x.1) (k' x.2))
    (LinearMap.ext fun x => Prod.ext (h x.1) (h' x.2)),
    fun x => Prod.ext (LinearMap.congr_fun f.hom.comm₁ x.2) (LinearMap.congr_fun f.hom.comm₀ x.1)⟩

/-- The isomorphism for the coefficients `S`. -/
private theorem exists_equiv_self : ∀ (l : List (S × S × Bool)) (a b : Fin l.length → S),
    (∀ i, a i = (l.get i.rev).1) → (∀ i, b i = (l.get i.rev).2.1) →
    ∃ e : Kos.Carrier S l ≃ₗ[S] (Koszul.factorization S a b).X₀ × (Koszul.factorization S a b).X₁,
      ∀ z, e (Kos.diff S l z) = (Koszul.factorization S a b).oddEnd (e z)
  | [], a, b, _, _ => by
    have : Subsingleton (S ⊗[S] PUnit.{u + 1}) := inferInstance
    let e : S ≃ₗ[S] (S ⊗[S] S) × (S ⊗[S] PUnit.{u + 1}) :=
      { toFun x := (x ⊗ₜ 1, 0)
        invFun x := TensorProduct.lid S S x.1
        map_add' x y := by simp [add_tmul]
        map_smul' r x := by simp [smul_tmul']
        left_inv x := by simp
        right_inv x := Prod.ext ((TensorProduct.lid S S).injective (by simp))
          (Subsingleton.elim _ _) }
    refine ⟨e, fun z => Prod.ext ?_ (this.elim _ _)⟩
    exact (zero_tmul S (1 : S)).trans
      (LinearMap.congr_fun (LinearMap.lTensor_zero S) (0 : S ⊗[S] PUnit.{u + 1})).symm
  | p :: l, a, b, ha, hb => by
    obtain ⟨e, he⟩ := exists_equiv_self l (fun i => a i.castSucc) (fun i => b i.castSucc)
      (fun i => by rw [ha, Fin.rev_castSucc]; rfl) fun i => by rw [hb, Fin.rev_castSucc]; rfl
    obtain ⟨f⟩ := Koszul.nonempty_iso_koszulTensor S a b
    obtain ⟨e', he'⟩ := exists_equiv_of_iso f
    have ha' := ha (Fin.last _)
    have hb' := hb (Fin.last _)
    rw [Fin.rev_last] at ha' hb'
    refine ⟨((e.prodCongr e).trans (stepEquiv _ _ _ _)).trans e'.symm, fun z => e'.injective ?_⟩
    rw [he']
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    refine Eq.trans (congrArg (stepEquiv _ _ _ _) ?_) (stepEquiv_step _ _ _ _ _)
    rw [ha', hb']
    refine Prod.ext ?_ ?_
    · exact (map_add e _ _).trans (congrArg₂ (· + ·) (he z.1) (map_smul e _ _))
    · exact (map_sub e _ _).trans (congrArg₂ (· - ·) (map_smul e _ _) (he z.2))

section Tensor

variable (N : Type v) [AddCommGroup N] [Module S N]

/-- The module of the proofs with coefficients in `N` is a tensor product with `N`. -/
private def tensorEquiv : ∀ l : List (S × S × Bool), N ⊗[S] Kos.Carrier S l ≃ₗ[S] Kos.Carrier N l
  | [] => TensorProduct.rid S N
  | _ :: l => (TensorProduct.prodRight S S N _ _).trans ((tensorEquiv l).prodCongr (tensorEquiv l))

/-- The isomorphism on pure tensors. -/
private theorem tensorEquiv_tmul : ∀ (l : List (S × S × Bool)) (n : N) (z : Kos.Carrier S l),
    tensorEquiv N l (n ⊗ₜ z) = Kos.map (LinearMap.toSpanSingleton S N n) l z
  | [], n, z => TensorProduct.rid_tmul n z
  | _ :: l, n, z => Prod.ext (tensorEquiv_tmul l n z.1) (tensorEquiv_tmul l n z.2)

/-- Maps of the coefficients can be composed. -/
private theorem map_map {N' N'' : Type*} [AddCommGroup N'] [Module S N'] [AddCommGroup N'']
    [Module S N''] (f : N →ₗ[S] N') (g : N' →ₗ[S] N'') : ∀ (l : List (S × S × Bool))
    (z : Kos.Carrier N l), Kos.map g l (Kos.map f l z) = Kos.map (g ∘ₗ f) l z
  | [], _ => rfl
  | _ :: l, z => Prod.ext (map_map f g l z.1) (map_map f g l z.2)

end Tensor

/-- The first elements of the pairs of a list, from the last pair to the first. -/
def firsts (l : List (S × S × Bool)) (i : Fin l.length) : S := (l.get i.rev).1

/-- The second elements of the pairs of a list, from the last pair to the first. -/
def seconds (l : List (S × S × Bool)) (i : Fin l.length) : S := (l.get i.rev).2.1

/-- The isomorphism for the coefficients `S`. -/
private def selfEquiv (l : List (S × S × Bool)) :
    Kos.Carrier S l ≃ₗ[S] (S ⊗[S] (Duplex.koszulFactorization l.length (firsts l) (seconds l)).X₀) ×
      (S ⊗[S] (Duplex.koszulFactorization l.length (firsts l) (seconds l)).X₁) :=
  (exists_equiv_self l (firsts l) (seconds l) (fun _ => rfl) fun _ => rfl).choose

/-- The isomorphism for the coefficients `S` respects the differentials. -/
private theorem selfEquiv_diff (l : List (S × S × Bool)) (z : Kos.Carrier S l) :
    selfEquiv l (Kos.diff S l z) =
      ((Duplex.koszulFactorization l.length (firsts l) (seconds l)).d₁.lTensor S (selfEquiv l z).2,
        (Duplex.koszulFactorization l.length (firsts l) (seconds l)).d₀.lTensor S
          (selfEquiv l z).1) :=
  (exists_equiv_self l (firsts l) (seconds l) (fun _ => rfl) fun _ => rfl).choose_spec z

section Coefficients

variable {A B C : Type*} [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B]
  [AddCommGroup C] [Module S C] (e : C ≃ₗ[S] (S ⊗[S] A) × (S ⊗[S] B))

/-- From coefficients in `S` to coefficients in a module `N`. -/
private def coefficientEquiv (N : Type*) [AddCommGroup N] [Module S N] :
    N ⊗[S] C ≃ₗ[S] (N ⊗[S] A) × (N ⊗[S] B) :=
  (e.trans ((TensorProduct.lid S A).prodCongr (TensorProduct.lid S B))).lTensor N ≪≫ₗ
    TensorProduct.prodRight S S N A B

omit [AddCommGroup C] [Module S C] in
/-- The tensor product with `S` is natural. -/
private theorem lid_lTensor (d : A →ₗ[S] B) (y : S ⊗[S] A) :
    TensorProduct.lid S B (d.lTensor S y) = d (TensorProduct.lid S A y) := by
  induction y with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul s x => simp

/-- Other coefficients: the differentials. -/
private theorem coefficientEquiv_lTensor (N : Type*) [AddCommGroup N] [Module S N]
    {δ : C →ₗ[S] C} {d₀ : A →ₗ[S] B} {d₁ : B →ₗ[S] A}
    (he : ∀ z, e (δ z) = (d₁.lTensor S (e z).2, d₀.lTensor S (e z).1)) (t : N ⊗[S] C) :
    coefficientEquiv e N (δ.lTensor N t) =
      (d₁.lTensor N (coefficientEquiv e N t).2, d₀.lTensor N (coefficientEquiv e N t).1) := by
  induction t with
  | zero => simp; rfl
  | add x y hx hy => simp [hx, hy]
  | tmul n z => simp [coefficientEquiv, he, lid_lTensor]

/-- Other coefficients: the maps of the coefficients. -/
private theorem coefficientEquiv_rTensor {N N' : Type*} [AddCommGroup N] [Module S N]
    [AddCommGroup N'] [Module S N'] (f : N →ₗ[S] N') (t : N ⊗[S] C) :
    coefficientEquiv e N' (f.rTensor C t) =
      (f.rTensor A (coefficientEquiv e N t).1, f.rTensor B (coefficientEquiv e N t).2) := by
  induction t with
  | zero => simp; rfl
  | add x y hx hy => simp [hx, hy]
  | tmul n z => simp [coefficientEquiv]

end Coefficients

variable (N : Type v) [AddCommGroup N] [Module S N] (l : List (S × S × Bool))

/-- **The module of the Koszul factorization.**  For every list of pairs and every module `N`, the
module of the proofs is the sum of the even and the odd module of the official Koszul factorization
with coefficients in `N`. -/
def carrierEquiv : Kos.Carrier N l ≃ₗ[S] (Koszul.factorization N (firsts l) (seconds l)).X₀ ×
    (Koszul.factorization N (firsts l) (seconds l)).X₁ :=
  (tensorEquiv N l).symm.trans (coefficientEquiv (selfEquiv l) N)

/-- The differential with coefficients in `N`. -/
private theorem tensorEquiv_lTensor (t : N ⊗[S] Kos.Carrier S l) :
    tensorEquiv N l ((Kos.diff S l).lTensor N t) = Kos.diff N l (tensorEquiv N l t) := by
  induction t with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul n z => rw [LinearMap.lTensor_tmul, tensorEquiv_tmul, tensorEquiv_tmul, Kos.diff_map]

/-- **The differential of the Koszul factorization** of the proofs is the official one. -/
theorem carrierEquiv_diff (z : Kos.Carrier N l) : carrierEquiv N l (Kos.diff N l z) =
    (Koszul.factorization N (firsts l) (seconds l)).oddEnd (carrierEquiv N l z) := by
  have h : (tensorEquiv N l).symm (Kos.diff N l z) =
      (Kos.diff S l).lTensor N ((tensorEquiv N l).symm z) := by
    rw [LinearEquiv.symm_apply_eq, tensorEquiv_lTensor, LinearEquiv.apply_symm_apply]
  exact (congrArg (coefficientEquiv (selfEquiv l) N) h).trans
    (coefficientEquiv_lTensor (selfEquiv l) N (selfEquiv_diff l) _)

variable {N} {N' : Type v} [AddCommGroup N'] [Module S N'] (f : N →ₗ[S] N')

/-- The maps of the coefficients on tensor products. -/
private theorem tensorEquiv_rTensor (t : N ⊗[S] Kos.Carrier S l) :
    tensorEquiv N' l (f.rTensor _ t) = Kos.map f l (tensorEquiv N l t) := by
  induction t with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | tmul n z =>
    rw [LinearMap.rTensor_tmul, tensorEquiv_tmul, tensorEquiv_tmul, map_map,
      LinearMap.comp_toSpanSingleton]

/-- **The map of Koszul factorizations** that a linear map `f` of the coefficients induces in the
proofs is the tensor product of `f` with the identity. -/
theorem carrierEquiv_map (z : Kos.Carrier N l) : carrierEquiv N' l (Kos.map f l z) =
    (f.rTensor (Duplex.koszulFactorization l.length (firsts l) (seconds l)).X₀
        (carrierEquiv N l z).1,
      f.rTensor (Duplex.koszulFactorization l.length (firsts l) (seconds l)).X₁
        (carrierEquiv N l z).2) := by
  have h : (tensorEquiv N' l).symm (Kos.map f l z) = f.rTensor _ ((tensorEquiv N l).symm z) := by
    rw [LinearEquiv.symm_apply_eq, tensorEquiv_rTensor, LinearEquiv.apply_symm_apply]
  exact (congrArg (coefficientEquiv (selfEquiv l) N') h).trans
    (coefficientEquiv_rTensor (selfEquiv l) f _)

end Published2.Links.MatrixFactorization
