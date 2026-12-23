/-
Complexes that are tensor products by a pairing of bases.
-/
import Canon.Lemmas.Homology.KunnethField
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Pairings of cochain complexes and tensor products by bases

A pairing of cochain complexes `K`, `L` into `M` is a family of bilinear maps
`f : K.X p → L.X q → M.X n`, for `p + q = n`, with `d (f x y) = f (d x) y + (-1) ^ p • f x (d y)`.
It gives a chain map from the tensor product of `K` and `L` to `M` and a product of the classes of
homology.  When `f` takes pairs of basis vectors, bijectively and up to units, to the basis
vectors of `M`, the chain map is an isomorphism, and over a field the products give the Künneth
isomorphism.

## Main results

* `CochainComplex.IsPairing.hom`: the chain map from the tensor product.
* `CochainComplex.IsPairing.cross`: the product of classes, with its value on cycles
  `CochainComplex.IsPairing.cross_homologyπ`.
* `CochainComplex.IsPairing.cross_naturality`, `cross_swap`, `cross_assoc`: criteria for
  naturality, commutativity and associativity.
* `CochainComplex.IsBasedPairing.iso`: the tensor product of based complexes.
* `CochainComplex.IsBasedPairing.bijective_cross`: the Künneth isomorphism.
-/

universe u

open CategoryTheory HomologicalComplex TensorProduct DirectSum
open MonoidalCategory hiding tensorObj tensorHom

noncomputable section

namespace CochainComplex

variable {R : Type u} [CommRing R] {K L M : CochainComplex (ModuleCat.{u} R) ℤ}

/-- A family of bilinear maps between the terms of `K` and `L` and the terms of `M`. -/
abbrev BilinearFamily (K L M : CochainComplex (ModuleCat.{u} R) ℤ) :=
  ∀ (p q n : ℤ), p + q = n → (K.X p →ₗ[R] L.X q →ₗ[R] M.X n)

/-- The family `f` obeys the Leibniz rule with the Koszul sign. -/
def IsPairing (f : BilinearFamily K L M) : Prop :=
  ∀ (p q n : ℤ) (h : p + q = n) (x : K.X p) (y : L.X q),
    (M.d n (n + 1)).hom (f p q n h x y) =
      f (p + 1) q (n + 1) (by omega) ((K.d p (p + 1)).hom x) y +
        (p.negOnePow : ℤ) • f p (q + 1) (n + 1) (by omega) x ((L.d q (q + 1)).hom y)

namespace IsPairing

variable {f : BilinearFamily K L M}

/-- The Leibniz rule need only be checked on bases. -/
theorem of_basis {α : ℤ → Type*} {β : ℤ → Type*} (bK : ∀ p, Module.Basis (α p) R (K.X p))
    (bL : ∀ q, Module.Basis (β q) R (L.X q))
    (hd : ∀ (p q n : ℤ) (h : p + q = n) a b,
      (M.d n (n + 1)).hom (f p q n h (bK p a) (bL q b)) =
        f (p + 1) q (n + 1) (by omega) ((K.d p (p + 1)).hom (bK p a)) (bL q b) +
          (p.negOnePow : ℤ) •
            f p (q + 1) (n + 1) (by omega) (bK p a) ((L.d q (q + 1)).hom (bL q b))) :
    IsPairing f := by
  intro p q n h x y
  have key : (f p q n h).compr₂ (M.d n (n + 1)).hom =
      (f (p + 1) q (n + 1) (by omega)).comp (K.d p (p + 1)).hom +
        (p.negOnePow : ℤ) •
          (f p (q + 1) (n + 1) (by omega)).compl₂ (L.d q (q + 1)).hom :=
    (bK p).ext fun a => (bL q).ext fun b => by simpa using hd p q n h a b
  simpa using LinearMap.congr_fun (LinearMap.congr_fun key x) y

/-- **The chain map from the tensor product.** -/
def hom (hf : IsPairing f) : tensorObj K L ⟶ M where
  f n := mapBifunctorDesc fun p q h => ModuleCat.ofHom (TensorProduct.lift (f p q n h))
  comm' n n' hn := by
    obtain rfl : n + 1 = n' := hn
    apply mapBifunctor.hom_ext
    intro p q h
    change p + q = n at h
    refine ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_
    rw [← Category.assoc, ι_mapBifunctorDesc, ← Category.assoc, mapBifunctor.d_eq,
      Preadditive.comp_add, mapBifunctor.ι_D₁, mapBifunctor.ι_D₂, Preadditive.add_comp,
      mapBifunctor.d₁_eq K L _ _ (show (ComplexShape.up ℤ).Rel p (p + 1) from rfl) q _
        (by change p + 1 + q = n + 1; omega),
      mapBifunctor.d₂_eq K L _ _ p (show (ComplexShape.up ℤ).Rel q (q + 1) from rfl) _
        (by change p + (q + 1) = n + 1; omega),
      show ComplexShape.ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = 1
        from rfl,
      show ComplexShape.ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) =
        p.negOnePow from rfl, one_smul, Linear.units_smul_comp, Category.assoc, Category.assoc,
      ι_mapBifunctorDesc, ι_mapBifunctorDesc]
    exact hf p q n h x y

/-- The chain map takes a tensor to the value of the pairing. -/
theorem hom_ι (hf : IsPairing f) (p q n : ℤ) (h : p + q = n) (x : K.X p) (y : L.X q) :
    (hf.hom.f n).hom ((ιTensorObj K L p q n h).hom (x ⊗ₜ[R] y)) = f p q n h x y :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (ι_mapBifunctorDesc
    (F := curriedTensor _) (K₁ := K) (K₂ := L) (c := ComplexShape.up ℤ) (j := n)
    (fun p q h => ModuleCat.ofHom (TensorProduct.lift (f p q n h))) p q h)) (x ⊗ₜ[R] y)

/-- **The product of classes of homology.** -/
def cross (hf : IsPairing f) (p q n : ℤ) (h : p + q = n) :
    K.homology p →ₗ[R] L.homology q →ₗ[R] M.homology n :=
  TensorProduct.curry ((kunnethPair K L p q n h ≫ homologyMap hf.hom n).hom)

/-- The value of the pairing at two cycles is a cycle. -/
theorem exists_cycle (hf : IsPairing f) (p q n : ℤ) (h : p + q = n) (x : K.cycles p)
    (y : L.cycles q) :
    ∃ w : M.cycles n, (M.iCycles n).hom w = f p q n h ((K.iCycles p).hom x) ((L.iCycles q).hom y) :=
  ⟨(cyclesMap hf.hom n).hom ((cyclesTensorCycles K L p q n h).hom (x ⊗ₜ[R] y)), by
    have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (show
      cyclesTensorCycles K L p q n h ≫ cyclesMap hf.hom n ≫ M.iCycles n =
        ((K.iCycles p ⊗ₘ L.iCycles q) ≫ ιTensorObj K L p q n h) ≫ hf.hom.f n by
      rw [cyclesMap_i, cyclesTensorCycles, liftCycles_i_assoc])) (x ⊗ₜ[R] y)
    exact h1.trans (hf.hom_ι p q n h _ _)⟩

/-- **The product of the classes of two cycles** is the class of the value of the pairing. -/
theorem cross_homologyπ (hf : IsPairing f) (p q n : ℤ) (h : p + q = n) (x : K.cycles p)
    (y : L.cycles q) (w : M.cycles n)
    (hw : (M.iCycles n).hom w = f p q n h ((K.iCycles p).hom x) ((L.iCycles q).hom y)) :
    hf.cross p q n h ((K.homologyπ p).hom x) ((L.homologyπ q).hom y) = (M.homologyπ n).hom w := by
  have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (show
    ((K.homologyπ p ⊗ₘ L.homologyπ q) ≫ kunnethPair K L p q n h) ≫ homologyMap hf.hom n =
      cyclesTensorCycles K L p q n h ≫ cyclesMap hf.hom n ≫ M.homologyπ n by
    rw [kunnethPair_fac, Category.assoc, homologyπ_naturality])) (x ⊗ₜ[R] y)
  refine h1.trans (congrArg (M.homologyπ n).hom
    ((ModuleCat.mono_iff_injective (M.iCycles n)).1 inferInstance ?_))
  have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (show
    cyclesTensorCycles K L p q n h ≫ cyclesMap hf.hom n ≫ M.iCycles n =
      ((K.iCycles p ⊗ₘ L.iCycles q) ≫ ιTensorObj K L p q n h) ≫ hf.hom.f n by
    rw [cyclesMap_i, cyclesTensorCycles, liftCycles_i_assoc])) (x ⊗ₜ[R] y)
  exact (h2.trans (hf.hom_ι p q n h _ _)).trans hw.symm

/-- Every class of homology is the class of a cycle. -/
theorem exists_homologyπ_eq (K : CochainComplex (ModuleCat.{u} R) ℤ) (p : ℤ) (x : K.homology p) :
    ∃ c, (K.homologyπ p).hom c = x :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance x

/-- The map induced on homology takes the class of a cycle to the class of its image. -/
theorem homologyMap_homologyπ {K' : CochainComplex (ModuleCat.{u} R) ℤ} (u' : K ⟶ K') (p : ℤ)
    (x : K.cycles p) :
    (homologyMap u' p).hom ((K.homologyπ p).hom x) =
      (K'.homologyπ p).hom ((cyclesMap u' p).hom x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (homologyπ_naturality u' p)) x

/-- The inclusion of cycles commutes with a chain map. -/
theorem iCycles_cyclesMap {K' : CochainComplex (ModuleCat.{u} R) ℤ} (u' : K ⟶ K') (p : ℤ)
    (x : K.cycles p) :
    (K'.iCycles p).hom ((cyclesMap u' p).hom x) = (u'.f p).hom ((K.iCycles p).hom x) :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (cyclesMap_i u' p)) x

variable {K' L' M' : CochainComplex (ModuleCat.{u} R) ℤ} {f' : BilinearFamily K' L' M'}

/-- **The product is natural**: chain maps that carry one pairing to a multiple of another in the
degrees `p`, `q` carry the products in the same way. -/
theorem cross_naturality (hf : IsPairing f) (hf' : IsPairing f') (u' : K ⟶ K') (v' : L ⟶ L')
    (w' : M ⟶ M') (r : R) (p q n : ℤ) (h : p + q = n)
    (hw : ∀ x y, (w'.f n).hom (f p q n h x y) =
      r • f' p q n h ((u'.f p).hom x) ((v'.f q).hom y))
    (x : K.homology p) (y : L.homology q) :
    (homologyMap w' n).hom (hf.cross p q n h x y) =
      r • hf'.cross p q n h ((homologyMap u' p).hom x) ((homologyMap v' q).hom y) := by
  obtain ⟨a, rfl⟩ := exists_homologyπ_eq K p x
  obtain ⟨b, rfl⟩ := exists_homologyπ_eq L q y
  obtain ⟨z, hz⟩ := hf.exists_cycle p q n h a b
  obtain ⟨z', hz'⟩ := hf'.exists_cycle p q n h ((cyclesMap u' p).hom a) ((cyclesMap v' q).hom b)
  rw [hf.cross_homologyπ p q n h a b z hz, homologyMap_homologyπ, homologyMap_homologyπ,
    homologyMap_homologyπ, hf'.cross_homologyπ p q n h _ _ z' hz', ← map_smul]
  refine congrArg _ ((ModuleCat.mono_iff_injective (M'.iCycles n)).1 inferInstance ?_)
  rw [map_smul, iCycles_cyclesMap, hz, hz', hw, iCycles_cyclesMap, iCycles_cyclesMap]

/-- Basis vectors suffice for the hypothesis of `cross_naturality`. -/
theorem natural_of_basis {α β : Type*} {p q n : ℤ} {h : p + q = n} {u' : K ⟶ K'} {v' : L ⟶ L'}
    {w' : M ⟶ M'} {r : R} (bK : Module.Basis α R (K.X p)) (bL : Module.Basis β R (L.X q))
    (hb : ∀ a b, (w'.f n).hom (f p q n h (bK a) (bL b)) =
      r • f' p q n h ((u'.f p).hom (bK a)) ((v'.f q).hom (bL b))) (x : K.X p) (y : L.X q) :
    (w'.f n).hom (f p q n h x y) = r • f' p q n h ((u'.f p).hom x) ((v'.f q).hom y) :=
  LinearMap.congr_fun (LinearMap.congr_fun (show (f p q n h).compr₂ (w'.f n).hom =
    r • ((f' p q n h).comp (u'.f p).hom).compl₂ (v'.f q).hom from
      bK.ext fun a => bL.ext fun b => by simpa using hb a b) x) y

/-- **The product exchanges the factors** as the pairings do in the degrees `p`, `q`. -/
theorem cross_swap {g : BilinearFamily L' K' M'} (hf : IsPairing f) (hg : IsPairing g)
    (u' : K ⟶ K') (v' : L ⟶ L') (w' : M ⟶ M') (r : R) (p q n : ℤ) (h : p + q = n)
    (h' : q + p = n)
    (hw : ∀ x y, (w'.f n).hom (f p q n h x y) =
      r • g q p n h' ((v'.f q).hom y) ((u'.f p).hom x))
    (x : K.homology p) (y : L.homology q) :
    (homologyMap w' n).hom (hf.cross p q n h x y) =
      r • hg.cross q p n h' ((homologyMap v' q).hom y) ((homologyMap u' p).hom x) := by
  obtain ⟨a, rfl⟩ := exists_homologyπ_eq K p x
  obtain ⟨b, rfl⟩ := exists_homologyπ_eq L q y
  obtain ⟨z, hz⟩ := hf.exists_cycle p q n h a b
  obtain ⟨z', hz'⟩ := hg.exists_cycle q p n h' ((cyclesMap v' q).hom b) ((cyclesMap u' p).hom a)
  rw [hf.cross_homologyπ p q n h a b z hz, homologyMap_homologyπ, homologyMap_homologyπ,
    homologyMap_homologyπ, hg.cross_homologyπ q p n h' _ _ z' hz', ← map_smul]
  refine congrArg _ ((ModuleCat.mono_iff_injective (M'.iCycles n)).1 inferInstance ?_)
  rw [map_smul, iCycles_cyclesMap, hz, hz', hw, iCycles_cyclesMap, iCycles_cyclesMap]

/-- **The product is associative** as the pairings are in the degrees `p`, `q`, `t`. -/
theorem cross_assoc {P P' A B C D : CochainComplex (ModuleCat.{u} R) ℤ}
    {f₁ : BilinearFamily K L A} {f₂ : BilinearFamily A P B} {g₁ : BilinearFamily L' P' C}
    {g₂ : BilinearFamily K' C D} (hf₁ : IsPairing f₁) (hf₂ : IsPairing f₂) (hg₁ : IsPairing g₁)
    (hg₂ : IsPairing g₂) (u' : K ⟶ K') (v' : L ⟶ L') (t' : P ⟶ P') (w' : B ⟶ D) (r : R)
    (p q t pq qt n : ℤ) (h₁ : p + q = pq) (h₂ : pq + t = n) (h₃ : q + t = qt) (h₄ : p + qt = n)
    (hw : ∀ x y z, (w'.f n).hom (f₂ pq t n h₂ (f₁ p q pq h₁ x y) z) =
      r • g₂ p qt n h₄ ((u'.f p).hom x) (g₁ q t qt h₃ ((v'.f q).hom y) ((t'.f t).hom z)))
    (x : K.homology p) (y : L.homology q) (z : P.homology t) :
    (homologyMap w' n).hom (hf₂.cross pq t n h₂ (hf₁.cross p q pq h₁ x y) z) =
      r • hg₂.cross p qt n h₄ ((homologyMap u' p).hom x)
        (hg₁.cross q t qt h₃ ((homologyMap v' q).hom y) ((homologyMap t' t).hom z)) := by
  obtain ⟨a, rfl⟩ := exists_homologyπ_eq K p x
  obtain ⟨b, rfl⟩ := exists_homologyπ_eq L q y
  obtain ⟨c, rfl⟩ := exists_homologyπ_eq P t z
  obtain ⟨ab, hab⟩ := hf₁.exists_cycle p q pq h₁ a b
  obtain ⟨abc, habc⟩ := hf₂.exists_cycle pq t n h₂ ab c
  obtain ⟨bc, hbc⟩ := hg₁.exists_cycle q t qt h₃ ((cyclesMap v' q).hom b) ((cyclesMap t' t).hom c)
  obtain ⟨abc', habc'⟩ := hg₂.exists_cycle p qt n h₄ ((cyclesMap u' p).hom a) bc
  rw [hf₁.cross_homologyπ p q pq h₁ a b ab hab, hf₂.cross_homologyπ pq t n h₂ ab c abc habc,
    homologyMap_homologyπ, homologyMap_homologyπ, homologyMap_homologyπ, homologyMap_homologyπ,
    hg₁.cross_homologyπ q t qt h₃ _ _ bc hbc, hg₂.cross_homologyπ p qt n h₄ _ _ abc' habc',
    ← map_smul]
  refine congrArg _ ((ModuleCat.mono_iff_injective (D.iCycles n)).1 inferInstance ?_)
  rw [map_smul, iCycles_cyclesMap, habc, hab, hw, habc', hbc, iCycles_cyclesMap,
    iCycles_cyclesMap, iCycles_cyclesMap]

end IsPairing

section Based

variable {α β γ : ℤ → Type*} (bK : ∀ p, Module.Basis (α p) R (K.X p))
  (bL : ∀ q, Module.Basis (β q) R (L.X q)) (bM : ∀ n, Module.Basis (γ n) R (M.X n))
  (e : ∀ p q n : ℤ, p + q = n → α p → β q → γ n) (sg : ∀ p q : ℤ, α p → β q → R)

/-- The pairing that takes a pair of basis vectors to a multiple of a basis vector. -/
def basedPairing : BilinearFamily K L M := fun p q n h =>
  (bK p).constr R fun a => (bL q).constr R fun b => sg p q a b • bM n (e p q n h a b)

/-- The value of the pairing on basis vectors. -/
theorem basedPairing_basis (p q n : ℤ) (h : p + q = n) (a : α p) (b : β q) :
    basedPairing bK bL bM e sg p q n h (bK p a) (bL q b) =
      sg p q a b • bM n (e p q n h a b) := by
  simp [basedPairing]

/-- The pairing is based: it obeys the Leibniz rule and takes the pairs of basis vectors
bijectively, up to units, to the basis vectors. -/
structure IsBasedPairing : Prop where
  /-- The Leibniz rule. -/
  isPairing : IsPairing (basedPairing bK bL bM e sg)
  /-- The pairs of every total degree index the basis. -/
  bijective : ∀ n, Function.Bijective
    fun x : Σ pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n}, α pq.1.1 × β pq.1.2 =>
      e x.1.1.1 x.1.1.2 n x.1.2 x.2.1 x.2.2
  /-- The coefficients are units. -/
  isUnit : ∀ p q a b, IsUnit (sg p q a b)

namespace IsBasedPairing

variable {bK bL bM e sg} (hb : IsBasedPairing bK bL bM e sg)

include hb in
/-- **The tensor product of based complexes.** -/
theorem isIso_hom : IsIso hb.isPairing.hom := by
  have : ∀ n, IsIso (hb.isPairing.hom.f n) := fun n => by
    let eq := Equiv.ofBijective _ (hb.bijective n)
    let φ : γ n → (tensorObj K L).X n := fun c =>
      Ring.inverse (sg _ _ (eq.symm c).2.1 (eq.symm c).2.2) •
        (ιTensorObj K L _ _ n (eq.symm c).1.2).hom
          (bK _ (eq.symm c).2.1 ⊗ₜ[R] bL _ (eq.symm c).2.2)
    let inv : M.X n ⟶ (tensorObj K L).X n := ModuleCat.ofHom ((bM n).constr R φ)
    have hinv : ∀ x, inv.hom (bM n (eq x)) = Ring.inverse (sg _ _ x.2.1 x.2.2) •
        (ιTensorObj K L _ _ n x.1.2).hom (bK _ x.2.1 ⊗ₜ[R] bL _ x.2.2) := fun x => by
      refine ((bM n).constr_basis R φ (eq x)).trans ?_
      simp only [φ]
      rw [Equiv.symm_apply_apply]
    refine ⟨inv, mapBifunctor.hom_ext fun p q h => ?_, ModuleCat.hom_ext ((bM n).ext fun c => ?_)⟩
    · refine ModuleCat.hom_ext (((bK p).tensorProduct (bL q)).ext fun ab => ?_)
      obtain ⟨a, b⟩ := ab
      rw [Module.Basis.tensorProduct_apply]
      change inv.hom ((hb.isPairing.hom.f n).hom ((ιTensorObj K L p q n h).hom _)) = _
      rw [hb.isPairing.hom_ι, basedPairing_basis, map_smul]
      refine (congrArg (sg p q a b • ·) (hinv ⟨⟨(p, q), h⟩, a, b⟩)).trans ?_
      refine (smul_smul _ _ _).trans ?_
      rw [Ring.mul_inverse_cancel _ (hb.isUnit p q a b), one_smul]
      rfl
    · change (hb.isPairing.hom.f n).hom (inv.hom (bM n c)) = bM n c
      obtain ⟨⟨⟨⟨p, q⟩, h⟩, a, b⟩, rfl⟩ := eq.surjective c
      refine (congrArg (hb.isPairing.hom.f n).hom (hinv ⟨⟨(p, q), h⟩, a, b⟩)).trans ?_
      refine (map_smul (hb.isPairing.hom.f n).hom _ _).trans ?_
      refine (congrArg (Ring.inverse (sg p q a b) • ·)
        ((hb.isPairing.hom_ι p q n h _ _).trans (basedPairing_basis bK bL bM e sg p q n h a b))).trans ?_
      refine (smul_smul _ _ _).trans ?_
      rw [Ring.inverse_mul_cancel _ (hb.isUnit p q a b), one_smul]
      rfl
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The isomorphism of the tensor product with `M`. -/
def iso : tensorObj K L ≅ M :=
  haveI := hb.isIso_hom
  asIso hb.isPairing.hom

/-- The isomorphism takes a tensor to the value of the pairing. -/
theorem iso_hom_ι (p q n : ℤ) (h : p + q = n) (x : K.X p) (y : L.X q) :
    (hb.iso.hom.f n).hom ((ιTensorObj K L p q n h).hom (x ⊗ₜ[R] y)) =
      basedPairing bK bL bM e sg p q n h x y :=
  hb.isPairing.hom_ι p q n h x y

end IsBasedPairing

end Based

/-! ### The Künneth isomorphism -/

variable {k : Type u} [Field k] {K L M : CochainComplex (ModuleCat.{u} k) ℤ}

/-- Over a field the products of a pairing whose chain map is an isomorphism are bijective in
every degree. -/
theorem IsPairing.bijective_cross {f : BilinearFamily K L M} (hf : IsPairing f)
    (hiso : IsIso hf.hom) (c : ℤ) :
    Function.Bijective (DirectSum.toModule k ℤ (M.homology c) fun a =>
      TensorProduct.lift (hf.cross a (c - a) c (add_sub_cancel a c)) :
      (⨁ a : ℤ, K.homology a ⊗[k] L.homology (c - a)) →ₗ[k] M.homology c) := by
  let eq : {pq : ℤ × ℤ // pq.1 + pq.2 = c} ≃ ℤ :=
    { toFun := fun pq => pq.1.1
      invFun := fun a => ⟨(a, c - a), add_sub_cancel a c⟩
      left_inv := fun pq => Subtype.ext (Prod.ext rfl (by have := pq.2; simp; omega))
      right_inv := fun a => rfl }
  let E := DirectSum.lequivCongrLeft k eq
    (M := fun pq : {pq : ℤ × ℤ // pq.1 + pq.2 = c} =>
      K.homology pq.1.1 ⊗[k] L.homology pq.1.2)
  have : IsIso (homologyMap hf.hom c) :=
    Functor.map_isIso (homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℤ) c) hf.hom
  have hK : Function.Bijective ((homologyMap hf.hom c).hom ∘ₗ kunnethMap K L c) :=
    (ConcreteCategory.bijective_of_isIso (homologyMap hf.hom c)).comp (bijective_kunnethMap K L c)
  have key : (DirectSum.toModule k ℤ (M.homology c) fun a =>
      TensorProduct.lift (hf.cross a (c - a) c (add_sub_cancel a c))) ∘ₗ E.toLinearMap =
      (homologyMap hf.hom c).hom ∘ₗ kunnethMap K L c := by
    refine DirectSum.linearMap_ext k fun pq => TensorProduct.ext' fun x y => ?_
    obtain ⟨⟨p, q⟩, hpq⟩ := pq
    obtain rfl : q = c - p := by have : p + q = c := hpq; omega
    have hE : E (DirectSum.lof k _ _ ⟨(p, c - p), hpq⟩ (x ⊗ₜ[k] y)) =
        DirectSum.lof k ℤ (fun a => K.homology a ⊗[k] L.homology (c - a)) p (x ⊗ₜ[k] y) := by
      refine DFinsupp.ext fun a => ?_
      refine (DirectSum.lequivCongrLeft_apply (R := k) eq _ a).trans ?_
      by_cases ha : a = p
      · subst ha
        exact (DirectSum.lof_apply _ _ _).trans (DirectSum.lof_apply k
          (M := fun a => K.homology a ⊗[k] L.homology (c - a)) a (x ⊗ₜ[k] y)).symm
      · exact (DirectSum.of_eq_of_ne _ _ _ fun h => ha (congrArg (fun pq => pq.1.1) h)).trans
          (DirectSum.of_eq_of_ne (β := fun a => K.homology a ⊗[k] L.homology (c - a)) p a
            (x ⊗ₜ[k] y) ha).symm
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hE, DirectSum.toModule_lof,
      TensorProduct.lift.tmul]
    exact (congrArg (homologyMap hf.hom c).hom
      (kunnethMap_lof c ⟨(p, c - p), hpq⟩ (x ⊗ₜ[k] y))).symm
  rw [← key, LinearMap.coe_comp, LinearEquiv.coe_coe] at hK
  exact (Function.Bijective.of_comp_iff _ E.bijective).1 hK

/-- **The Künneth isomorphism of based complexes.** -/
theorem IsBasedPairing.bijective_cross {α β γ : ℤ → Type*}
    {bK : ∀ p, Module.Basis (α p) k (K.X p)} {bL : ∀ q, Module.Basis (β q) k (L.X q)}
    {bM : ∀ n, Module.Basis (γ n) k (M.X n)} {e : ∀ p q n : ℤ, p + q = n → α p → β q → γ n}
    {sg : ∀ p q : ℤ, α p → β q → k} (hb : IsBasedPairing bK bL bM e sg) (c : ℤ) :
    Function.Bijective (DirectSum.toModule k ℤ (M.homology c) fun a =>
      TensorProduct.lift (hb.isPairing.cross a (c - a) c (add_sub_cancel a c)) :
      (⨁ a : ℤ, K.homology a ⊗[k] L.homology (c - a)) →ₗ[k] M.homology c) :=
  hb.isPairing.bijective_cross hb.isIso_hom c

end CochainComplex
