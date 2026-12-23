import Canon.AlgebraicTopology.LocalCoefficients.Homology
import Canon.Lemmas.Links2.LocalCoefficients.Chains
import Canon.Lemmas.TwistedAlexander.Orbits

/-!
# Local coefficients and the universal cover

Let `L` be a system of local coefficients on a path-connected space `X` with base point `x₀`.  The
fundamental group `π` of `X` acts on the fibre `A` of `L` over `x₀`.  The singular chains of `X`
with coefficients in `L` are the chains of the universal cover with coefficients in `A`, modulo
the action of `π`: a singular simplex `s` of the universal cover with coefficient `a ∈ A` gives the
singular simplex of `X` under `s`, with the transport of `a` along the path class at which `s`
starts (Davis and Kirk, Theorem 5.8).

A singular simplex of the universal cover is given as in `AlgebraicTopology.universalCoverChains`.

## Main definitions

* `Published2.LocalCoefficients.fibreRep L x₀`: the representation of the fundamental group on the
  fibre over the base point.
* `Published2.LocalCoefficients.universalCoverIso L x₀`: the isomorphism of chain complexes.
-/

universe u

open CategoryTheory Opposite Simplicial AlgebraicTopology TensorProduct

noncomputable section

namespace Published2.LocalCoefficients

variable {R : Type u} [CommRing R] {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, u, u} R X)
  (x₀ : X)

/-- The representation of the fundamental group on the fibre over the base point. -/
def fibreRep : Rep.{u} R (FundamentalGroup X x₀) :=
  Rep.of (X := L.obj ⟨x₀⟩) (ρ :=
    { toFun := fun g => (L.map g).hom
      map_one' := congrArg ModuleCat.Hom.hom (L.map_id ⟨x₀⟩)
      map_mul' := fun g h => (congrArg ModuleCat.Hom.hom (L.map_comp h g) :) })

/-- The module of coinvariants of the tensor product of the fibre with the `n`-chains of the
universal cover. -/
abbrev coverChains (n : ℕ) : ModuleCat.{u} R :=
  (Rep.twistedChains (fibreRep L x₀) (liftedSimplicesAction X x₀)).X n

/-- The class of a simplex `s` of the universal cover with a coefficient in the fibre. -/
def coverSingle {n : ℕ} (s : LiftedSimplex X x₀ (op ⦋n⦌)) : L.obj ⟨x₀⟩ →ₗ[R] coverChains L x₀ n :=
  (Rep.twistedChainsι (fibreRep L x₀) (liftedSimplicesAction X x₀) n s).hom

/-- The simplices `s` and `g • s` with coefficients `a` and `g a` have the same class. -/
theorem coverSingle_smul {n : ℕ} (g : FundamentalGroup X x₀) (s : LiftedSimplex X x₀ (op ⦋n⦌))
    (a : L.obj ⟨x₀⟩) : coverSingle L x₀ (g • s) (L.map g a) = coverSingle L x₀ s a :=
  Rep.coinvariants_mk_tmul_single_eq (A := fibreRep L x₀)
    (S := (liftedSimplicesAction X x₀).obj (op ⦋n⦌)) g 1 a s (g • s)
    (by rw [map_one]; rfl) (by rw [map_one]; rfl)

/-- Two linear maps which agree on the classes of the simplices with coefficients are equal. -/
theorem coverChains_hom_ext {n : ℕ} {N : Type*} [AddCommGroup N] [Module R N]
    {f g : coverChains L x₀ n →ₗ[R] N}
    (h : ∀ (s : LiftedSimplex X x₀ (op ⦋n⦌)) (a : L.obj ⟨x₀⟩),
      f (coverSingle L x₀ s a) = g (coverSingle L x₀ s a)) : f = g :=
  Rep.coinvariantsTensorLinearization_hom_ext fun a s => h s a

/-- The singular simplex of `X` under a simplex `(σ, c)` of the universal cover, with the transport
along `c` of a coefficient in the fibre over the base point. -/
def singleOfLift {n : ℕ} (s : LiftedSimplex X x₀ (op ⦋n⦌)) : L.obj ⟨x₀⟩ →ₗ[R] Chain L n :=
  open scoped Classical in
  DFinsupp.lsingle ((TopCat.of X).toSSetObjEquiv _ s.simplex) ∘ₗ
    (L.map (FundamentalGroupoid.fromPath s.lift)).hom

/-- The simplices `s` and `g • s` with coefficients `a` and `g a` give the same chain of `X`. -/
theorem singleOfLift_smul {n : ℕ} (g : FundamentalGroup X x₀) (s : LiftedSimplex X x₀ (op ⦋n⦌))
    (a : L.obj ⟨x₀⟩) : singleOfLift L x₀ (g • s) (L.map g a) = singleOfLift L x₀ s a := by
  classical
  have h : g ≫ FundamentalGroupoid.fromPath (g • s).lift =
      FundamentalGroupoid.fromPath s.lift := by
    change g.toPath.trans (g.toPath.symm.trans s.lift) = s.lift
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  refine congrArg (DFinsupp.single ((TopCat.of X).toSSetObjEquiv _ s.simplex)) ?_
  change L.map (FundamentalGroupoid.fromPath (g • s).lift) (L.map g a) = L.map _ a
  rw [← ConcreteCategory.comp_apply, ← L.map_comp, h]

/-- The linear extension of `singleOfLift` to the formal sums of simplices of the universal
cover. -/
def liftMap (n : ℕ) :
    MonoidAlgebra R (LiftedSimplex X x₀ (op ⦋n⦌)) →ₗ[R] L.obj ⟨x₀⟩ →ₗ[R] Chain L n :=
  (Finsupp.lift (L.obj ⟨x₀⟩ →ₗ[R] Chain L n) R _ (singleOfLift L x₀)).comp
    (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- The value of the linear extension on a single simplex. -/
theorem liftMap_single {n : ℕ} (s : LiftedSimplex X x₀ (op ⦋n⦌)) :
    liftMap L x₀ n (MonoidAlgebra.single s 1) = singleOfLift L x₀ s := by
  simp [liftMap]

/-- The chains of the universal cover with coefficients in the fibre as chains of `X` with
coefficients in `L`. -/
def ofCover (n : ℕ) : coverChains L x₀ n →ₗ[R] Chain L n :=
  Representation.Coinvariants.lift ((fibreRep L x₀).ρ.tprod (Representation.linearize R
    (FundamentalGroup X x₀) ((liftedSimplicesAction X x₀).obj (op ⦋n⦌))))
    (TensorProduct.lift (liftMap L x₀ n).flip) fun g => by
      refine TensorProduct.ext (LinearMap.ext fun a => ?_)
      ext s : 2
      let t : LiftedSimplex X x₀ (op ⦋n⦌) := s
      change liftMap L x₀ n (Representation.linearize R _ _ g (MonoidAlgebra.single s 1))
        (L.map g a) = liftMap L x₀ n (MonoidAlgebra.single s 1) a
      rw [Representation.linearize_single]
      exact (congrArg (fun f => f (L.map g a)) (liftMap_single L x₀ (g • t))).trans
        ((singleOfLift_smul L x₀ g t a).trans
          (congrArg (fun f => f a) (liftMap_single L x₀ t)).symm)

/-- The chain of `X` given by a single simplex of the universal cover with a coefficient. -/
theorem ofCover_single {n : ℕ} (s : LiftedSimplex X x₀ (op ⦋n⦌)) (a : L.obj ⟨x₀⟩) :
    ofCover L x₀ n (coverSingle L x₀ s a) = singleOfLift L x₀ s a :=
  congrArg (fun f => f a) (liftMap_single L x₀ s)

/-- The passage from the universal cover to `X` commutes with the boundary. -/
theorem ofCover_boundary (n : ℕ) (c : coverChains L x₀ (n + 1)) :
    boundary L n (ofCover L x₀ (n + 1) c) = ofCover L x₀ n
      ((Rep.twistedChains (fibreRep L x₀) (liftedSimplicesAction X x₀)).d (n + 1) n c) := by
  classical
  refine LinearMap.congr_fun (f := boundary L n ∘ₗ ofCover L x₀ (n + 1)) (g := ofCover L x₀ n ∘ₗ
    ((Rep.twistedChains (fibreRep L x₀) (liftedSimplicesAction X x₀)).d (n + 1) n).hom)
    (coverChains_hom_ext L x₀ fun s a => ?_) c
  have h (f : Fin (n + 2) → (ModuleCat.of R (L.obj ⟨x₀⟩) ⟶ coverChains L x₀ n)) :
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • f i).hom a =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (f i).hom a := by
    rw [ModuleCat.hom_sum, LinearMap.sum_apply]
    rfl
  have h' : (Rep.twistedChains (fibreRep L x₀) (liftedSimplicesAction X x₀)).d (n + 1) n
      (coverSingle L x₀ s a) = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        coverSingle L x₀ (LiftedSimplex.map (SimplexCategory.δ i).op s) a :=
    (ConcreteCategory.congr_hom (Rep.twistedChainsι_d (fibreRep L x₀)
      (liftedSimplicesAction X x₀) n s) a).trans (h _)
  refine (congrArg (boundary L n) (ofCover_single L x₀ s a)).trans
    (.trans ?_ (congrArg (ofCover L x₀ n) h').symm)
  rw [map_sum]
  refine (boundary_single L _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_zsmul, ofCover_single]
  refine congrArg _ (congrArg (DFinsupp.single _) ?_)
  refine (LinearMap.congr_fun (map_eq_transport _ (simplexSegment _ _)).symm _).trans ?_
  exact (ConcreteCategory.congr_hom (L.map_comp (FundamentalGroupoid.fromPath s.lift) _) a).symm

variable [PathConnectedSpace X]

/-- The simplex of the universal cover over a singular simplex of `X` that starts at a chosen path
class from the base point. -/
def someLift {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) : LiftedSimplex X x₀ (op ⦋n⦌) :=
  ⟨((TopCat.of X).toSSetObjEquiv _).symm σ, FundamentalGroupoid.fromPath (.mk
      (PathConnectedSpace.somePath x₀ (σ (stdSimplex.vertex 0))))⟩

/-- The chains of `X` with coefficients in `L` as chains of the universal cover: a singular simplex
goes to a simplex over it, and its coefficient is transported to the base point. -/
def toCover (n : ℕ) : Chain L n →ₗ[R] coverChains L x₀ n :=
  open scoped Classical in
  DFinsupp.lsum R fun σ => coverSingle L x₀ (someLift x₀ σ) ∘ₗ
    (L.map (Groupoid.inv (FundamentalGroupoid.fromPath (someLift x₀ σ).lift))).hom

open scoped Classical in
/-- The chain of the universal cover given by a single simplex of `X` with a coefficient. -/
theorem toCover_single {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X))
    (a : L.obj ⟨σ (stdSimplex.vertex 0)⟩) : toCover L x₀ n (DFinsupp.single σ a) =
      coverSingle L x₀ (someLift x₀ σ)
        (L.map (Groupoid.inv (FundamentalGroupoid.fromPath (someLift x₀ σ).lift)) a) := by
  rw [toCover, DFinsupp.lsum_single]
  rfl

/-- The way from the universal cover to `X` and back is the identity. -/
theorem toCover_singleOfLift {n : ℕ} (s : LiftedSimplex X x₀ (op ⦋n⦌)) (a : L.obj ⟨x₀⟩) :
    toCover L x₀ n (singleOfLift L x₀ s a) = coverSingle L x₀ s a := by
  classical
  let σ : C(stdSimplex ℝ (Fin (n + 1)), X) := (TopCat.of X).toSSetObjEquiv _ s.simplex
  let g : FundamentalGroup X x₀ := FundamentalGroupoid.fromPath s.lift ≫
    Groupoid.inv (FundamentalGroupoid.fromPath (someLift x₀ σ).lift)
  have hg : someLift x₀ σ = g • s := by
    refine LiftedSimplex.ext' (Equiv.symm_apply_apply _ _) ?_
    change (someLift x₀ σ).lift = Path.Homotopic.Quotient.cast
      (Groupoid.inv g ≫ FundamentalGroupoid.fromPath s.lift) rfl rfl
    rw [Path.Homotopic.Quotient.cast_rfl_rfl]
    simp [g]
  refine (toCover_single L x₀ σ (L.map (FundamentalGroupoid.fromPath s.lift) a)).trans ?_
  have h : L.map (Groupoid.inv (FundamentalGroupoid.fromPath (someLift x₀ σ).lift))
      (L.map (FundamentalGroupoid.fromPath s.lift) a) = L.map g a :=
    (ConcreteCategory.congr_hom (L.map_comp _ _) a).symm
  exact (congrArg _ h).trans ((congrArg (fun t => coverSingle L x₀ t (L.map g a)) hg).trans
    (coverSingle_smul L x₀ g s a))

/-- The way from `X` to the universal cover and back is the identity. -/
theorem ofCover_toCover (n : ℕ) (c : Chain L n) : ofCover L x₀ n (toCover L x₀ n c) = c := by
  classical
  refine LinearMap.congr_fun (f := ofCover L x₀ n ∘ₗ toCover L x₀ n) (g := LinearMap.id)
    (DFinsupp.lhom_ext fun σ a => ?_) c
  refine (congrArg _ (toCover_single L x₀ σ a)).trans ((ofCover_single L x₀ _ _).trans ?_)
  refine congrArg (DFinsupp.single σ) ((ConcreteCategory.congr_hom (L.map_comp
    (Groupoid.inv (FundamentalGroupoid.fromPath (someLift x₀ σ).lift))
    (FundamentalGroupoid.fromPath (someLift x₀ σ).lift)) a).symm.trans ?_)
  rw [Groupoid.inv_comp, L.map_id]
  rfl

/-- **Local coefficients and the universal cover.**  For a path-connected space `X`, the complex of
the singular chains of `X` with coefficients in `L` is isomorphic to the complex of the
coinvariants of the fundamental group on the chains of the universal cover with coefficients in
the fibre of `L` over the base point. -/
def universalCoverIso :
    (universalCoverChains R X x₀).coinvariantsTensorObj (fibreRep L x₀) ≅ chainComplex L :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (LinearEquiv.ofLinearMap (ofCover L x₀ n) (toCover L x₀ n)
      (LinearMap.ext (ofCover_toCover L x₀ n)) (coverChains_hom_ext L x₀ fun s a =>
        (congrArg _ (ofCover_single L x₀ s a)).trans (toCover_singleOfLift L x₀ s a))).toModuleIso)
    fun i j hij => by
      obtain rfl : j + 1 = i := hij
      rw [chainComplex_d]
      exact ModuleCat.hom_ext (LinearMap.ext (ofCover_boundary L x₀ j))

end Published2.LocalCoefficients
