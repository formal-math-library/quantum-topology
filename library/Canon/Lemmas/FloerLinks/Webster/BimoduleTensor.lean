import Canon.FoamCategories.Webster.DerivedTensor
import Canon.Lemmas.KLR.TensorProductFlip

/-!
# The tensor product of two bimodules as a composite of functors

For graded bimodules `G` over `A`-`B` and `H` over `B`-`E`, tensoring with `G` and then with `H` is
tensoring with `G ⊗_B H`, and isomorphic bimodules give isomorphic functors. Read on left modules
through involutions, and on finite-dimensional modules of two blocks of tensor product algebras,
these are the isomorphisms by which an identity of bimodules becomes an identity of functors.

## Main definitions

* `FloerLinks.Webster.tensorCompIso`: `(M ⊗_A G) ⊗_B H ≅ M ⊗_A (G ⊗_B H)`, naturally in `M`.
* `FloerLinks.Webster.tensorIsoOfIso`: isomorphic bimodules give isomorphic functors.
* `FloerLinks.Webster.tensorWithCompIso`, `FloerLinks.Webster.tensorWithIso`: both on the
  finite-dimensional modules of blocks.
-/

universe u v w t

open CategoryTheory MulOpposite

namespace FloerLinks.Webster

open RightGradedModuleCat RightGradedModuleCat.GradedBimodule

section Right

variable {k : Type w} [CommRing k] {A B E : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring E] [Algebra k E] {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B}
  [GradedAlgebra ℬ] {ℰ : ℤ → Submodule k E} {Λ : Type t} [AddCommGroupWithOne Λ] [DecidableEq Λ]
  (G : GradedBimodule 𝒜 ℬ Λ) (H : GradedBimodule ℬ ℰ Λ) (M : RightGradedModuleCat 𝒜 Λ)

omit [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [DecidableEq Λ] in
/-- A property of all elementary tensors that passes to sums holds on the balanced tensor
product. -/
theorem tmulHom_induction {X Y : Type u} [AddCommGroup X] [Module Aᵐᵒᵖ X] [AddCommGroup Y]
    [Module A Y] {motive : BalancedTensorProduct A X Y → Prop} (zero : motive 0)
    (tmul : ∀ x y, motive (tmulHom x y)) (add : ∀ a b, motive a → motive b → motive (a + b))
    (z : BalancedTensorProduct A X Y) : motive z := by
  obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
  induction z using TensorProduct.induction_on with
  | zero => exact (map_zero (BalancedTensorProduct.balancingSubmodule A X Y).mkQ).symm ▸ zero
  | tmul x y => exact tmul x y
  | add a b ha hb =>
    exact (map_add (BalancedTensorProduct.balancingSubmodule A X Y).mkQ a b).symm ▸
      add _ _ ha hb

/-- The bimodule `G ⊗_B H`. -/
noncomputable abbrev prodBimodule : GradedBimodule 𝒜 ℰ Λ :=
  ((tensorOver 𝒜 ℬ ℰ Λ).obj G).obj H

/-- The tensor `g ⊗ h` in the bimodule `G ⊗_B H`. -/
noncomputable def prodTmul : G.carrier →+ H.carrier →+ (prodBimodule G H).carrier :=
  tmulHom

/-- The tensor `m ⊗ g` in the module `M ⊗_A G`. -/
noncomputable def pairTmul : M →+ G.carrier →+ (G.tensor.obj M).carrier :=
  tmulHom

/-- The map `m ⊗ g ↦ (h ↦ m ⊗ (g ⊗ h))`. -/
noncomputable def assocPair :
    (G.tensor.obj M).carrier →+ H.carrier →+ BalancedTensorProduct A M (prodBimodule G H).carrier :=
  BalancedTensorProduct.lift
    (AddMonoidHom.mk' (fun m : M => (AddMonoidHom.compHom (tmulHom m)).comp (prodTmul G H))
      fun m m' => AddMonoidHom.ext fun g => AddMonoidHom.ext fun h =>
        DFunLike.congr_fun (map_add tmulHom m m') (prodTmul G H g h))
    fun m a g => AddMonoidHom.ext fun h => tmulHom_smul m a (prodTmul G H g h)

/-- The map `(m ⊗ g) ⊗ h ↦ m ⊗ (g ⊗ h)`. -/
noncomputable def assocFun :
    (H.tensor.obj (G.tensor.obj M)).carrier →+
      BalancedTensorProduct A M (prodBimodule G H).carrier :=
  BalancedTensorProduct.lift (assocPair G H M) fun x b h =>
    DFunLike.congr_fun (balanced_ext
      (f := (AddMonoidHom.eval h).comp ((assocPair G H M).comp (rightAct (op b))))
      (g := (AddMonoidHom.eval (b • h)).comp (assocPair G H M))
      fun m g => congrArg (tmulHom m) (tmulHom_smul g b h)) x

/-- The map `g ⊗ h ↦ (m ⊗ g) ⊗ h`. -/
noncomputable def assocRow (m : M) :
    (prodBimodule G H).carrier →+ (H.tensor.obj (G.tensor.obj M)).carrier :=
  BalancedTensorProduct.lift
    ((tmulHom (A := B) (M := (G.tensor.obj M).carrier) (P := H.carrier)).comp (pairTmul G M m))
    fun g b h => tmulHom_smul (M := (G.tensor.obj M).carrier) (pairTmul G M m g) b h

/-- The map `m ⊗ (g ⊗ h) ↦ (m ⊗ g) ⊗ h`. -/
noncomputable def compAssocInv :
    BalancedTensorProduct A M (prodBimodule G H).carrier →+
      (H.tensor.obj (G.tensor.obj M)).carrier :=
  BalancedTensorProduct.lift
    (AddMonoidHom.mk' (assocRow G H M) fun m m' => balanced_ext fun g h =>
      DFunLike.congr_fun
        ((congrArg (tmulHom (A := B) (M := (G.tensor.obj M).carrier) (P := H.carrier))
          (DFunLike.congr_fun (map_add (pairTmul G M) m m') g)).trans (map_add _ _ _)) h)
    fun m a x => DFunLike.congr_fun (balanced_ext (f := assocRow G H M (op a • m))
      (g := (assocRow G H M m).comp (leftAct G H a))
      fun g h => congrArg (fun y => tmulHom (M := (G.tensor.obj M).carrier) y h)
        (tmulHom_smul m a g)) x

/-- The associativity commutes with the right action. -/
theorem assocFun_rightAct (c : Eᵐᵒᵖ) (x : (H.tensor.obj (G.tensor.obj M)).carrier) :
    assocFun G H M (c • x) = rightAct c (assocFun G H M x) :=
  DFunLike.congr_fun (balanced_ext (A := B) (M := (G.tensor.obj M).carrier) (P := H.carrier)
    (f := (assocFun G H M).comp (rightAct c)) (g := (rightAct c).comp (assocFun G H M))
    fun y h => DFunLike.congr_fun (balanced_ext (A := A) (M := M.carrier) (P := G.carrier)
      (f := ((assocFun G H M).comp (rightAct c)).comp
        ((tmulHom (M := (G.tensor.obj M).carrier)).flip h))
      (g := ((rightAct c).comp (assocFun G H M)).comp
        ((tmulHom (M := (G.tensor.obj M).carrier)).flip h)) fun _ _ => rfl) y) x

/-- The two maps are inverse to each other. -/
theorem tensorAssocInv_assocFun (x : (H.tensor.obj (G.tensor.obj M)).carrier) :
    compAssocInv G H M (assocFun G H M x) = x :=
  DFunLike.congr_fun (balanced_ext (A := B) (M := (G.tensor.obj M).carrier) (P := H.carrier)
    (f := (compAssocInv G H M).comp (assocFun G H M)) (g := AddMonoidHom.id _)
    fun y h => DFunLike.congr_fun (balanced_ext (A := A) (M := M.carrier) (P := G.carrier)
      (f := ((compAssocInv G H M).comp (assocFun G H M)).comp
        ((tmulHom (M := (G.tensor.obj M).carrier)).flip h))
      (g := (tmulHom (M := (G.tensor.obj M).carrier)).flip h) fun _ _ => rfl) y) x

/-- The two maps are inverse to each other. -/
theorem assocFun_assocInv (x : BalancedTensorProduct A M (prodBimodule G H).carrier) :
    assocFun G H M (compAssocInv G H M x) = x :=
  DFunLike.congr_fun (balanced_ext (A := A) (M := M.carrier) (P := (prodBimodule G H).carrier)
    (f := (assocFun G H M).comp (compAssocInv G H M))
    (g := AddMonoidHom.id _)
    fun m y => DFunLike.congr_fun (balanced_ext (A := B) (M := G.carrier) (P := H.carrier)
      (f := ((assocFun G H M).comp (compAssocInv G H M)).comp
        (tmulHom (A := A) (P := (prodBimodule G H).carrier) m))
      (g := tmulHom (A := A) (P := (prodBimodule G H).carrier) m) fun _ _ => rfl) y) x

/-- The map `(m ⊗ g) ⊗ h ↦ m ⊗ (g ⊗ h)` keeps the degree. -/
theorem assocFun_mem {z : Λ} {x : (H.tensor.obj (G.tensor.obj M)).carrier}
    (hx : x ∈ tensorDeg H (G.tensor.obj M) z) :
    assocFun G H M x ∈ tensorDeg (prodBimodule G H) M z := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hmem =>
    obtain ⟨a, b, y, hy, h, hh, rfl, rfl⟩ := hmem
    show assocPair G H M y h ∈ _
    induction hy using AddSubgroup.closure_induction with
    | mem y hmem =>
      obtain ⟨c, d, m, hm, g, hg, rfl, rfl⟩ := hmem
      exact AddSubgroup.subset_closure ⟨c, d + b, m, hm, prodTmul G H g h,
        AddSubgroup.subset_closure ⟨d, b, g, hg, h, hh, rfl, rfl⟩, (add_assoc _ _ _).symm, rfl⟩
    | zero =>
      exact (DFunLike.congr_fun (map_zero (assocPair G H M)) h).symm ▸ zero_mem _
    | add y y' _ _ hy hy' =>
      exact (DFunLike.congr_fun (map_add (assocPair G H M) y y') h).symm ▸ add_mem hy hy'
    | neg y _ hy =>
      exact (DFunLike.congr_fun (map_neg (assocPair G H M) y) h).symm ▸ neg_mem hy
  | zero => exact (map_zero (assocFun G H M)).symm ▸ zero_mem _
  | add x y _ _ hx hy => exact (map_add (assocFun G H M) x y).symm ▸ add_mem hx hy
  | neg x _ hx => exact (map_neg (assocFun G H M) x).symm ▸ neg_mem hx

/-- The map `m ⊗ (g ⊗ h) ↦ (m ⊗ g) ⊗ h` keeps the degree. -/
theorem tensorAssocInv_mem {z : Λ} {x : BalancedTensorProduct A M (prodBimodule G H).carrier}
    (hx : x ∈ tensorDeg (prodBimodule G H) M z) :
    compAssocInv G H M x ∈ tensorDeg H (G.tensor.obj M) z := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hmem =>
    obtain ⟨a, b, m, hm, y, hy, rfl, rfl⟩ := hmem
    show assocRow G H M m y ∈ _
    induction hy using AddSubgroup.closure_induction with
    | mem y hmem =>
      obtain ⟨c, d, g, hg, h, hh, rfl, rfl⟩ := hmem
      exact AddSubgroup.subset_closure ⟨a + c, d, pairTmul G M m g,
        AddSubgroup.subset_closure ⟨a, c, m, hm, g, hg, rfl, rfl⟩, h, hh, add_assoc _ _ _, rfl⟩
    | zero => exact (map_zero (assocRow G H M m)).symm ▸ zero_mem _
    | add y y' _ _ hy hy' => exact (map_add (assocRow G H M m) y y').symm ▸ add_mem hy hy'
    | neg y _ hy => exact (map_neg (assocRow G H M m) y).symm ▸ neg_mem hy
  | zero => exact (map_zero (compAssocInv G H M)).symm ▸ zero_mem _
  | add x y _ _ hx hy => exact (map_add (compAssocInv G H M) x y).symm ▸ add_mem hx hy
  | neg x _ hx => exact (map_neg (compAssocInv G H M) x).symm ▸ neg_mem hx

/-- The associativity of the two tensor products on one module. -/
noncomputable def tensorCompObjIso :
    H.tensor.obj (G.tensor.obj M) ≅ (prodBimodule G H).tensor.obj M where
  hom := ⟨{ toFun := assocFun G H M
            map_add' := map_add (assocFun G H M)
            map_smul' := assocFun_rightAct G H M }, fun _ _ hx => assocFun_mem G H M hx⟩
  inv := ⟨{ toFun := compAssocInv G H M
            map_add' := map_add (compAssocInv G H M)
            map_smul' := fun c x => (congrArg (compAssocInv G H M)
              ((congrArg (rightAct c) (assocFun_assocInv G H M x).symm).trans
                (assocFun_rightAct G H M c (compAssocInv G H M x)).symm)).trans
              (tensorAssocInv_assocFun G H M _) },
    fun _ _ hx => tensorAssocInv_mem G H M hx⟩
  hom_inv_id := Subtype.ext (LinearMap.ext fun x => tensorAssocInv_assocFun G H M x)
  inv_hom_id := Subtype.ext (LinearMap.ext fun x => assocFun_assocInv G H M x)

/-- **Associativity of the tensor product with bimodules**:
`(M ⊗_A G) ⊗_B H ≅ M ⊗_A (G ⊗_B H)`, naturally in `M`. -/
noncomputable def tensorCompIso : G.tensor ⋙ H.tensor ≅ (prodBimodule G H).tensor :=
  NatIso.ofComponents (tensorCompObjIso G H) fun {M N} f =>
    Subtype.ext (LinearMap.ext fun x => by
      induction x using tmulHom_induction with
      | zero => exact (map_zero _).trans (map_zero _).symm
      | add a b ha hb => exact (map_add _ a b).trans ((congrArg₂ (· + ·) ha hb).trans
          (map_add _ a b).symm)
      | tmul y h =>
        exact DFunLike.congr_fun (balanced_ext (A := A) (M := M.carrier) (P := G.carrier)
          (f := (AddMonoidHom.eval h).comp
            ((assocPair G H N).comp (LinearMap.toAddMonoidHom (G.tensor.map f).1)))
          (g := (LinearMap.toAddMonoidHom ((prodBimodule G H).tensor.map f).1).comp
            ((AddMonoidHom.eval h).comp (assocPair G H M))) fun _ _ => rfl) y)

variable {G}

/-- The map `m ⊗ g ↦ m ⊗ f g` of a map `f` of bimodules. -/
noncomputable def tensorMapFun {G' : GradedBimodule 𝒜 ℬ Λ} (f : G ⟶ G') :
    BalancedTensorProduct A M G.carrier →+ BalancedTensorProduct A M G'.carrier :=
  BalancedTensorProduct.lift
    (AddMonoidHom.mk' (fun m : M => (tmulHom m).comp f.1) fun m m' => by ext g; simp)
    fun m a g => (tmulHom_smul m a (f.1 g)).trans (congrArg (tmulHom m) (f.2.1 a g).symm)

/-- A map of bimodules gives a map of the tensor functors. -/
noncomputable def tensorNatTrans {G' : GradedBimodule 𝒜 ℬ Λ} (f : G ⟶ G') :
    G.tensor ⟶ G'.tensor where
  app M := ⟨{ toFun := tensorMapFun M f
              map_add' := map_add (tensorMapFun M f)
              map_smul' := fun b x => DFunLike.congr_fun
                (balanced_ext (f := (tensorMapFun M f).comp (rightAct b))
                  (g := (rightAct b).comp (tensorMapFun M f))
                  fun m g => congrArg (tmulHom m) (f.2.2.1 b g)) x },
    fun z x hx => by
      show tensorMapFun M f x ∈ tensorDeg G' M z
      induction hx using AddSubgroup.closure_induction with
      | mem x hmem =>
        obtain ⟨a, b, m, hm, g, hg, rfl, rfl⟩ := hmem
        exact AddSubgroup.subset_closure ⟨a, b, m, hm, f.1 g, f.2.2.2 b g hg, rfl, rfl⟩
      | zero => exact (map_zero (tensorMapFun M f)).symm ▸ zero_mem _
      | add x y _ _ hx hy => exact (map_add (tensorMapFun M f) x y).symm ▸ add_mem hx hy
      | neg x _ hx => exact (map_neg (tensorMapFun M f) x).symm ▸ neg_mem hx⟩
  naturality M N h := Subtype.ext (LinearMap.ext fun x => by
    induction x using tmulHom_induction with
    | tmul m g => rfl
    | zero => exact (map_zero _).trans (map_zero _).symm
    | add a b ha hb => exact (map_add _ a b).trans ((congrArg₂ (· + ·) ha hb).trans
        (map_add _ a b).symm))

/-- Isomorphic bimodules give isomorphic tensor functors. -/
noncomputable def tensorIsoOfIso {G' : GradedBimodule 𝒜 ℬ Λ} (e : G ≅ G') :
    G.tensor ≅ G'.tensor where
  hom := tensorNatTrans e.hom
  inv := tensorNatTrans e.inv
  hom_inv_id := NatTrans.ext (funext fun M => Subtype.ext (LinearMap.ext fun x =>
    DFunLike.congr_fun (balanced_ext
      (f := (tensorMapFun M e.inv).comp (tensorMapFun M e.hom)) (g := AddMonoidHom.id _)
      fun m g => congrArg (tmulHom m)
        (DFunLike.congr_fun (congrArg Subtype.val e.hom_inv_id) g)) x))
  inv_hom_id := NatTrans.ext (funext fun M => Subtype.ext (LinearMap.ext fun x =>
    DFunLike.congr_fun (balanced_ext
      (f := (tensorMapFun M e.hom).comp (tensorMapFun M e.inv)) (g := AddMonoidHom.id _)
      fun m g => congrArg (tmulHom m)
        (DFunLike.congr_fun (congrArg Subtype.val e.inv_hom_id) g)) x))

end Right

section Left

open FoamCat.Webster

variable {k : Type v} [Field k] {A B E : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [Ring E] [Algebra k E] {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]
  {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ] {ℰ : ℤ → Submodule k E} [GradedAlgebra ℰ]

/-- Left modules read as right modules and back, through an involution, are the same. -/
noncomputable def toLeftToRightIso (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)
    (hinv : ∀ b, unop (ψ (unop (ψ b))) = b) :
    toLeft ψ hψ ⋙ toRight ψ hψ ≅ 𝟭 (RightGradedModuleCat ℬ ℤ) :=
  NatIso.ofComponents (fun N =>
    { hom := ⟨{ toFun := fun x => x
                map_add' := fun _ _ => rfl
                map_smul' := fun c x => congrArg (· • (show N from x))
                  ((congrArg op (hinv (unop c))).trans (op_unop c)) },
        fun _ _ hx => hx⟩
      inv := ⟨{ toFun := fun x => x
                map_add' := fun _ _ => rfl
                map_smul' := fun c x => congrArg (· • (show N from x))
                  ((congrArg op (hinv (unop c))).trans (op_unop c)).symm },
        fun _ _ hx => hx⟩
      hom_inv_id := Subtype.ext (LinearMap.ext fun _ => rfl)
      inv_hom_id := Subtype.ext (LinearMap.ext fun _ => rfl) })
    fun _ => Subtype.ext (LinearMap.ext fun _ => rfl)

variable (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
  (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)
  (χ : E →ₐ[k] Eᵐᵒᵖ) (hχ : ∀ n, ∀ c ∈ ℰ n, unop (χ c) ∈ ℰ n)
  (G : GradedBimodule 𝒜 ℬ ℤ) (H : GradedBimodule ℬ ℰ ℤ)

/-- The functors of two bimodules on left modules compose to that of their tensor product, when
the middle reflection is an involution. -/
noncomputable def bimoduleFunctorCompIso (hinv : ∀ b, unop (ψ (unop (ψ b))) = b) :
    bimoduleFunctor φ hφ ψ hψ G ⋙ bimoduleFunctor ψ hψ χ hχ H ≅
      bimoduleFunctor φ hφ χ hχ (((tensorOver 𝒜 ℬ ℰ ℤ).obj G).obj H) :=
  Functor.isoWhiskerLeft (toRight φ hφ ⋙ G.tensor)
      (Functor.isoWhiskerRight (toLeftToRightIso ψ hψ hinv) (H.tensor ⋙ toLeft χ hχ)) ≪≫
    Functor.isoWhiskerLeft (toRight φ hφ)
      (Functor.isoWhiskerRight (tensorCompIso G H) (toLeft χ hχ))

omit [GradedAlgebra 𝒜] [GradedAlgebra ℰ] in
/-- The tensor product of two finite-dimensional bimodules has finite dimension. -/
theorem finite_tensorOver [hG : Module.Finite k (RestrictScalars k A G.carrier)]
    [hH : Module.Finite k (RestrictScalars k B H.carrier)] :
    Module.Finite k (RestrictScalars k A (((tensorOver 𝒜 ℬ ℰ ℤ).obj G).obj H).carrier) := by
  let T := (((tensorOver 𝒜 ℬ ℰ ℤ).obj G).obj H).carrier
  let _ : Module k T := Module.compHom T (algebraMap k A)
  let _ : Module k G.carrier := Module.compHom G.carrier (algebraMap k A)
  let _ : Module k H.carrier := Module.compHom H.carrier (algebraMap k B)
  have : Module.Finite k G.carrier := hG
  have : Module.Finite k H.carrier := hH
  let t : G.carrier →+ H.carrier →+ T := prodTmul G H
  have hr : ∀ (r : k) (g : G.carrier) (h : H.carrier),
      t (r • g) h = r • t g h ∧ t g (r • h) = r • t g h := fun r g h => ⟨rfl, by
    show t g (algebraMap k B r • h) = t (algebraMap k A r • g) h
    rw [G.central r g]
    exact (tmulHom_smul g (algebraMap k B r) h).symm⟩
  let f : G.carrier →ₗ[k] H.carrier →ₗ[k] T :=
    LinearMap.mk₂ k (fun g h => t g h) (fun g g' h => by simp) (fun r g h => (hr r g h).1)
      (fun g h h' => map_add _ _ _) fun r g h => (hr r g h).2
  refine (Module.Finite.of_surjective (TensorProduct.lift f) fun x => ?_ : Module.Finite k T)
  induction x using tmulHom_induction with
  | zero => exact ⟨0, map_zero _⟩
  | tmul g h => exact ⟨g ⊗ₜ[k] h, TensorProduct.lift.tmul (f' := f) g h⟩
  | add a b ha hb =>
    obtain ⟨u, hu⟩ := ha
    obtain ⟨w, hw⟩ := hb
    exact ⟨u + w, (map_add _ u w).trans (congrArg₂ (· + ·) hu hw)⟩

/-- The functors of two finite-dimensional bimodules compose to that of their tensor product on
finite-dimensional modules. -/
noncomputable def finiteBimoduleFunctorCompIso (hinv : ∀ b, unop (ψ (unop (ψ b))) = b)
    [Module.Finite k (RestrictScalars k A G.carrier)]
    [Module.Finite k (RestrictScalars k B H.carrier)]
    [Module.Finite k (RestrictScalars k A (((tensorOver 𝒜 ℬ ℰ ℤ).obj G).obj H).carrier)] :
    finiteBimoduleFunctor φ hφ ψ hψ G ⋙ finiteBimoduleFunctor ψ hψ χ hχ H ≅
      finiteBimoduleFunctor φ hφ χ hχ (((tensorOver 𝒜 ℬ ℰ ℤ).obj G).obj H) :=
  NatIso.ofComponents
    (fun M => ObjectProperty.isoMk _
      ((bimoduleFunctorCompIso φ hφ ψ hψ χ hχ G H hinv).app M.obj))
    fun f => ObjectProperty.hom_ext _
      ((bimoduleFunctorCompIso φ hφ ψ hψ χ hχ G H hinv).hom.naturality f.hom)

omit [GradedAlgebra ℰ] in
/-- Isomorphic bimodules give isomorphic functors on finite-dimensional modules. -/
noncomputable def finiteBimoduleFunctorIso {G' : GradedBimodule 𝒜 ℬ ℤ}
    [Module.Finite k (RestrictScalars k A G.carrier)]
    [Module.Finite k (RestrictScalars k A G'.carrier)] (e : G ≅ G') :
    finiteBimoduleFunctor φ hφ ψ hψ G ≅ finiteBimoduleFunctor φ hφ ψ hψ G' :=
  let η := Functor.isoWhiskerLeft (toRight φ hφ)
    (Functor.isoWhiskerRight (tensorIsoOfIso e) (toLeft ψ hψ))
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _ (η.app M.obj))
    fun f => ObjectProperty.hom_ext _ (η.hom.naturality f.hom)

end Left

section Blocks

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' l'' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ} {ls'' : Fin l'' → I → ℕ}
  {ν ν' ν'' : Multiset I}
  (G : GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ)
  [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) G.carrier)]

/-- Tensoring with two bimodules of blocks in turn is tensoring with their tensor product. -/
noncomputable def tensorWithCompIso
    (H : GradedBimodule (grading C Q D ls' ν') (grading C Q D ls'' ν'') ℤ)
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls' ν') H.carrier)]
    [Module.Finite k
      (RestrictScalars k (TensorProductAlgebra Q ls ν)
        (((tensorOver _ _ _ ℤ).obj G).obj H).carrier)] :
    tensorWith G ⋙ tensorWith H ≅ tensorWith (((tensorOver _ _ _ ℤ).obj G).obj H) :=
  finiteBimoduleFunctorCompIso
    (TensorProductAlgebra.flipHom Q ls) (unop_flipHom_mem C Q D)
    (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D)
    (TensorProductAlgebra.flipHom Q ls'') (unop_flipHom_mem C Q D)
    G H (TensorProductAlgebra.flip_flip Q ls')

variable {G}

/-- Isomorphic bimodules of blocks give isomorphic functors on finite-dimensional modules. -/
noncomputable def tensorWithIso
    {G' : GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ}
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν) G'.carrier)] (e : G ≅ G') :
    tensorWith G ≅ tensorWith G' :=
  finiteBimoduleFunctorIso (TensorProductAlgebra.flipHom Q ls) (unop_flipHom_mem C Q D)
    (TensorProductAlgebra.flipHom Q ls') (unop_flipHom_mem C Q D) G e

end Blocks

end FloerLinks.Webster
