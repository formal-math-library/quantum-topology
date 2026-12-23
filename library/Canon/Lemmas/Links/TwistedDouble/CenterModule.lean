/-
The Drinfeld centre of twisted graded vector spaces and the modules over the twisted quantum double.
-/
import Canon.Published.TwistedDouble.CenterModuleMonoidal
import Canon.Published.TwistedDouble.ModuleCenter
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The centre of twisted graded vector spaces and modules over the twisted quantum double

The functor `centerModuleFunctor` from the opposite of the Drinfeld centre of `Vec_G^ω` to the
modules over the twisted quantum double `D^ω(G)` is an equivalence of braided categories.

* `isEquivalence_centerModuleFunctor`: it is an equivalence.
* `braided_centerModuleFunctor`: it respects the braidings.
* `centerModuleIso`: the central object of a module is sent to that module.
-/

universe u v

open CategoryTheory MonoidalCategory TensorCat groupCohomology TensorProduct Module Opposite

noncomputable section

namespace Published.TwistedDouble

variable {k : Type u} [Field k] {G : Type v} [Group G] [Fintype G] [DecidableEq G]
  {ω : mulCocycles₃ G kˣ} (hω : IsNormalizedMulCocycle₃ fun a b c => ω.1 a b c)

/-- The functor from the centre to modules is faithful. -/
theorem faithful_centerModuleFunctor : (centerModuleFunctor hω).Faithful where
  map_injective {X Y f f'} h := by
    refine Quiver.Hom.unop_inj (DrinfeldCenter.hom_ext (VecG.mat_injective ?_))
    exact Matrix.toLin'.injective (congrArg Subtype.val h)

/-- A basis vector of the functions on an object of the centre is homogeneous. -/
theorem proj_single (X : DrinfeldCenter (VecG k ω)) (j : (space X).ι) :
    (centerModule hω X).proj ((space X).deg j) (Pi.single j 1 : (space X).ι → k) =
      (Pi.single j 1 : (space X).ι → k) := by
  refine funext fun i => (centerModule_op hω X _ 1 _ i).trans ?_
  rw [exchange_one_eq_one hω, Matrix.one_mulVec]
  split_ifs with h
  · rfl
  · have h' : i ≠ j := fun e => h (by rw [e])
    exact (show (Pi.single j 1 : (space X).ι → k) i = 0 from Pi.single_eq_of_ne h' 1).symm

/-- A linear map that commutes with the actions on the functions on two objects of the centre
respects degrees and commutes with the exchange matrices. -/
theorem exists_hom_of_intertwiner {X Y : DrinfeldCenter (VecG k ω)}
    (L : ((space X).ι → k) →ₗ[k] ((space Y).ι → k))
    (hL : ∀ g x v, L ((centerModule hω X).op g x v) = (centerModule hω Y).op g x (L v)) :
    ∃ f : Y ⟶ X, Matrix.mulVecLin (VecG.mat ((DrinfeldCenter.forget _).map f)) = L := by
  have h₁ : ∀ v, Matrix.mulVec (LinearMap.toMatrix' L) v = L v := LinearMap.toMatrix'_mulVec L
  have h₂ : ∀ i j, (space Y).deg i ≠ (space X).deg j → LinearMap.toMatrix' L i j = 0 :=
    fun i j h => by
      rw [LinearMap.toMatrix'_apply]
      refine (congrFun (congrArg L (proj_single hω X j)) i).symm.trans ?_
      refine (congrFun (hL _ 1 _) i).trans ?_
      exact (centerModule_op hω Y _ 1 _ i).trans (if_neg h)
  refine ⟨homOfCommute (VecG.ofMat (LinearMap.toMatrix' L) h₂) fun x => ?_, ?_⟩
  · refine Matrix.toLin'.injective (LinearMap.ext fun v => funext fun i => ?_)
    change Matrix.mulVec (exchange Y x * LinearMap.toMatrix' L) v i =
      Matrix.mulVec (LinearMap.toMatrix' L * exchange X x) v i
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h₁]
    refine ((centerModule_op hω Y _ x _ i).trans (if_pos rfl)).symm.trans
      ((congrFun (hL ((space Y).deg i) x v) i).symm.trans ((congrFun (h₁ _) i).symm.trans ?_))
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : (space X).deg j = (space Y).deg i
    · exact congrArg _ ((centerModule_op hω X _ x v j).trans (if_pos hj))
    · exact (mul_eq_zero_of_left (h₂ i j (Ne.symm hj)) _).trans
        (mul_eq_zero_of_left (h₂ i j (Ne.symm hj)) _).symm
  · exact LinearMap.ext h₁

/-- The functor from the centre to modules is full. -/
theorem full_centerModuleFunctor : (centerModuleFunctor hω).Full where
  map_surjective {X Y} F := by
    obtain ⟨f, hf⟩ := exists_hom_of_intertwiner hω (X := X.unop) (Y := Y.unop) F.1
      (TwistedQuantumDouble.RepObj.map_op F)
    exact ⟨f.op, Subtype.ext hf⟩

/-- A module over the twisted quantum double has a basis of homogeneous vectors. -/
theorem exists_homogeneous_basis (M : TwistedQuantumDouble.Rep (onTriples ω) hω) :
    ∃ (n : ℕ) (b : Basis (Fin n) k M) (d : Fin n → G), ∀ i, M.proj (d i) (b i) = b i := by
  have h : ⊤ ≤ Submodule.span k {v : M | ∃ a, M.proj a v = v} := fun v _ => by
    rw [← M.sum_proj v]
    refine Submodule.sum_mem _ fun a _ => Submodule.subset_span ⟨a, ?_⟩
    rw [TwistedQuantumDouble.RepObj.proj_proj, if_pos rfl]
  have := FiniteDimensional.fintypeBasisIndex (Basis.ofSpan h)
  refine ⟨_, (Basis.ofSpan h).reindex (Fintype.equivFin _), ?_⟩
  have h' : ∀ i, ∃ a, M.proj a ((Basis.ofSpan h).reindex (Fintype.equivFin _) i) =
      (Basis.ofSpan h).reindex (Fintype.equivFin _) i := fun i => by
    rw [Basis.reindex_apply]
    exact Basis.ofSpan_subset h ⟨_, rfl⟩
  exact ⟨fun i => (h' i).choose, fun i => (h' i).choose_spec⟩

section

variable {hω} {M : TwistedQuantumDouble.Rep (onTriples ω) hω} {ι : Type} [Fintype ι]
  [DecidableEq ι] {b : Basis ι k M} {d : ι → G} (hb : ∀ i, M.proj (d i) (b i) = b i)

/-- The exchange matrices of the half-braiding of a module. -/
theorem exchange_moduleHalfBraiding (g : G) :
    exchange (DrinfeldCenter.mk _ (moduleHalfBraiding hb)) g = moduleMat b d g :=
  exchange_halfBraidingOfExchange _ _ _ _ _

/-- The module of the central object of a module is that module. -/
def centerModuleIso : centerModule hω (DrinfeldCenter.mk _ (moduleHalfBraiding hb)) ≅ M :=
  (TwistedQuantumDouble.RepObj.isoMk (X := M)
    (Y := centerModule hω (DrinfeldCenter.mk _ (moduleHalfBraiding hb))) b.equivFun fun g x v => by
      refine funext fun i => ?_
      refine Eq.trans ?_ (centerModule_op hω _ g x _ i).symm
      rw [exchange_moduleHalfBraiding]
      refine (repr_op hb g x v i).trans (if_congr Iff.rfl ?_ rfl)
      exact (sum_moduleMat x v i).symm).symm

end

/-- Every module comes from an object of the centre. -/
theorem essSurj_centerModuleFunctor : (centerModuleFunctor hω).EssSurj where
  mem_essImage M := by
    obtain ⟨n, b, d, hb⟩ := exists_homogeneous_basis hω M
    exact ⟨op (DrinfeldCenter.mk _ (moduleHalfBraiding hb)), ⟨centerModuleIso hb⟩⟩

/-- The functor from the centre to modules is an equivalence. -/
theorem isEquivalence_centerModuleFunctor : (centerModuleFunctor hω).IsEquivalence where
  faithful := faithful_centerModuleFunctor hω
  full := full_centerModuleFunctor hω
  essSurj := essSurj_centerModuleFunctor hω

/-- The exchange matrix on a function of degree `b`. -/
theorem mulVec_exchange_of_proj {X : DrinfeldCenter (VecG k ω)} {b : G} {w : (space X).ι → k}
    (hw : (centerModule hω X).proj b w = w) (a : G) (j : (space X).ι) :
    (centerModule hω X).op (a * b * a⁻¹) a w j = Matrix.mulVec (exchange X a) w j := by
  refine (centerModule_op hω X _ a w j).trans ?_
  split_ifs with hj
  · rfl
  · refine Eq.trans ?_ ((centerModule_op hω X ((space X).deg j) a w j).trans (if_pos rfl))
    exact (congrFun (TwistedQuantumDouble.RepObj.op_eq_zero hw hj) j).symm

/-- The functor from the centre to modules respects the braidings. -/
theorem braided_centerModuleFunctor (X Y : (DrinfeldCenter (VecG k ω))ᵒᵖ) :
    Functor.LaxMonoidal.μ (centerModuleFunctor hω) X Y ≫ (centerModuleFunctor hω).map (β_ X Y).hom =
      (β_ ((centerModuleFunctor hω).obj X) ((centerModuleFunctor hω).obj Y)).hom ≫
        Functor.LaxMonoidal.μ (centerModuleFunctor hω) Y X := by
  refine Subtype.ext (TwistedQuantumDouble.RepObj.tensor_ext (X := centerModule hω X.unop)
    (Y := centerModule hω Y.unop) fun a b (v : (space X.unop).ι → k) (w : (space Y.unop).ι → k)
      hv hw => ?_)
  refine funext fun q : (space Y.unop).ι × (space X.unop).ι => ?_
  obtain ⟨j, i⟩ := q
  refine Eq.trans ?_ (congrArg (fun t => funTensor k (space Y.unop).ι (space X.unop).ι t (j, i))
    (TwistedQuantumDouble.RepObj.braidingEquiv_tmul hv hw)).symm
  refine Eq.trans ?_ (funTensor_tmul _ _ _).symm
  refine Eq.trans ?_ (congrArg (· * v i) (mulVec_exchange_of_proj hω hw a j)).symm
  have h : ∀ p : (space X.unop).ι × (space Y.unop).ι,
      VecG.mat ((DrinfeldCenter.forget _).map (β_ Y.unop X.unop).hom) (j, i) p =
        if p.1 = i then exchange Y.unop ((space X.unop).deg i) j p.2 else 0 := fun p => by
    rw [DrinfeldCenter.forget_map_braiding_hom]
    exact (halfBraiding_apply Y.unop (space X.unop) j i p.1 p.2).trans (if_congr eq_comm rfl rfl)
  refine (sum_prod_right h).trans ((Finset.sum_congr rfl fun l _ =>
    congrArg (exchange Y.unop ((space X.unop).deg i) j l * ·) (funTensor_tmul v w (i, l))).trans ?_)
  rcases deg_eq_or_of_proj hω hv i with hi | hi
  · rw [hi, Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  · rw [hi, mul_zero]
    exact Finset.sum_eq_zero fun l _ => by rw [hi, zero_mul, mul_zero]

/-- The functor from the centre to modules, with its monoidal structure, is braided. -/
instance : (centerModuleFunctor hω).Braided where
  braided := braided_centerModuleFunctor hω

end Published.TwistedDouble
