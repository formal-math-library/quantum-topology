import Canon.Bridge.Proofs.TensorCat.TC.Cells
import Canon.Lemmas.Links.Proofs.TensorCat.FullyDualizable.Squares
import Canon.TensorCat.BimoduleAssociator

/-!
# The associativity equivalence on generators

The associativity equivalence of the composition of bimodule categories takes `(m ⊠ n) ⊠ x` to
`m ⊠ (n ⊠ x)`, and its inverses go back. The comparison isomorphisms are natural and carry the
balancings and the lineators to each other.

## Main results

* `Published.Links.IsFullyDualizable.exists_iso_of_isAssociator`
* `Published.Links.IsFullyDualizable.exists_iso_of_isAssociator_inv`
-/

namespace Published.Links.IsFullyDualizable

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k] {A B C D : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A B}
  {N : FinBimodCat k B C} {K : FinBimodCat k C D} {P : FinBimodCat k A C}
  {Q : FinBimodCat k B D} {X Y : FinBimodCat k A D} {cP : Composite M N P} {cX : Composite P K X}
  {cQ : Composite N K Q} {cY : Composite M Q Y} {a : X ⟶ Y}

/-- The associativity equivalence comes with comparison isomorphisms that are natural and take the
balancings and the lineators on one side to those on the other. -/
theorem exists_iso_of_isAssociator (h : Composite.IsAssociator cP cX cQ cY a) :
    ∃ e : ∀ (m : M.carrier) (n : N.carrier) (x : K.carrier),
        a.toFunctor.obj ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).obj x) ≅
          (cY.functor.functor.obj m).obj ((cQ.functor.functor.obj n).obj x),
      (∀ {m m' : M.carrier} (f : m ⟶ m') (n : N.carrier) (x : K.carrier),
        a.toFunctor.map ((cX.functor.functor.map ((cP.functor.functor.map f).app n)).app x) ≫
            (e m' n x).hom =
          (e m n x).hom ≫ (cY.functor.functor.map f).app ((cQ.functor.functor.obj n).obj x)) ∧
      (∀ (m : M.carrier) {n n' : N.carrier} (g : n ⟶ n') (x : K.carrier),
        a.toFunctor.map ((cX.functor.functor.map ((cP.functor.functor.obj m).map g)).app x) ≫
            (e m n' x).hom =
          (e m n x).hom ≫ (cY.functor.functor.obj m).map ((cQ.functor.functor.map g).app x)) ∧
      (∀ (m : M.carrier) (n : N.carrier) {x x' : K.carrier} (g : x ⟶ x'),
        a.toFunctor.map
              ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).map g) ≫
            (e m n x').hom =
          (e m n x).hom ≫ (cY.functor.functor.obj m).map ((cQ.functor.functor.obj n).map g)) ∧
      (∀ (m : M.carrier) (β : B.carrier) (n : N.carrier) (x : K.carrier),
        a.toFunctor.map ((cX.functor.functor.map (cP.functor.balancing m β n).hom).app x) ≫
            (e m (β ⊙ₗ n) x).hom =
          (e (m ⊙ᵣ β) n x).hom ≫
            (cY.functor.balancing m β ((cQ.functor.functor.obj n).obj x)).hom ≫
              (cY.functor.functor.obj m).map (μₗ (cQ.functor.functor.flip.obj x) β n)) ∧
      (∀ (m : M.carrier) (n : N.carrier) (γ : C.carrier) (x : K.carrier),
        a.toFunctor.map ((cX.functor.functor.map (δᵣ (cP.functor.functor.obj m) n γ)).app x ≫
              (cX.functor.balancing ((cP.functor.functor.obj m).obj n) γ x).hom) ≫
            (e m n (γ ⊙ₗ x)).hom =
          (e m (n ⊙ᵣ γ) x).hom ≫
            (cY.functor.functor.obj m).map (cQ.functor.balancing n γ x).hom) ∧
      (∀ (α : A.carrier) (m : M.carrier) (n : N.carrier) (x : K.carrier),
        μₗ a.toFunctor α
              ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).obj x) ≫
            a.toFunctor.map (μₗ (cX.functor.functor.flip.obj x) α
                ((cP.functor.functor.obj m).obj n) ≫
              (cX.functor.functor.map (μₗ (cP.functor.functor.flip.obj n) α m)).app x) ≫
              (e (α ⊙ₗ m) n x).hom =
          α ⊴ₗ (e m n x).hom ≫
            μₗ (cY.functor.functor.flip.obj ((cQ.functor.functor.obj n).obj x)) α m) ∧
      ∀ (m : M.carrier) (n : N.carrier) (x : K.carrier) (d : D.carrier),
        μᵣ a.toFunctor ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).obj x) d ≫
            a.toFunctor.map (μᵣ (cX.functor.functor.obj ((cP.functor.functor.obj m).obj n))
              x d) ≫ (e m n (x ⊙ᵣ d)).hom =
          (e m n x).hom ⊵ᵣ d ≫
            μᵣ (cY.functor.functor.obj m) ((cQ.functor.functor.obj n).obj x) d ≫
              (cY.functor.functor.obj m).map (μᵣ (cQ.functor.functor.obj n) x d) := by
  obtain ⟨-, -, -, -, e, h₁, h₂, h₃, h₄, h₅⟩ := h
  refine ⟨e, fun f n x => by simpa using h₁ f (𝟙 n) (𝟙 x), fun m n n' g x => by
    simpa using h₁ (𝟙 m) g (𝟙 x), fun m n x x' g => by simpa using h₁ (𝟙 m) (𝟙 n) g,
    fun m β n x => ?_, h₃, fun α m n x => ?_, fun m n x d => ?_⟩
  · exact comp_eq_comp_of_comp_comp_eq
      (map_comp_map_eq_id (Functor.LeftLinear.δₗ_comp_μₗ (cQ.functor.functor.flip.obj x) β n)
        (cY.functor.functor.obj m)) (h₂ m β n x)
  · refine comp_comp_eq_comp_of_inv (Functor.LeftLinear.μₗ_comp_δₗ a.toFunctor α _)
      (map_comp_map_eq_id ?_ a.toFunctor) (Functor.LeftLinear.δₗ_comp_μₗ _ α m) (h₄ α m n x)
    exact comp_comp_comp_eq_id (Functor.LeftLinear.μₗ_comp_δₗ (cX.functor.functor.flip.obj x) α _)
      (map_comp_map_eq_id (Functor.LeftLinear.μₗ_comp_δₗ (cP.functor.functor.flip.obj n) α m)
        (cX.functor.functor.flip.obj x))
  · refine (comp_comp_eq_comp_of_inv (Functor.RightLinear.μᵣ_comp_δᵣ a.toFunctor _ d)
      (map_comp_map_eq_id (Functor.RightLinear.μᵣ_comp_δᵣ (cX.functor.functor.obj _) x d)
        a.toFunctor) ?_ (h₅ m n x d))
    exact comp_comp_comp_eq_id
      (map_comp_map_eq_id (Functor.RightLinear.δᵣ_comp_μᵣ (cQ.functor.functor.obj n) x d)
        (cY.functor.functor.obj m))
      (Functor.RightLinear.δᵣ_comp_μᵣ (cY.functor.functor.obj m) _ d)

/-- The components of an isomorphism of bimodule functors. -/
def appIso {M N : FinBimodCat k A B} {f g : M ⟶ N} (φ : f ≅ g) (m : M.carrier) :
    f.toFunctor.obj m ≅ g.toFunctor.obj m where
  hom := φ.hom.1.app m
  inv := φ.inv.1.app m
  hom_inv_id := congrArg (fun t => t.1.app m) φ.hom_inv_id
  inv_hom_id := congrArg (fun t => t.1.app m) φ.inv_hom_id

/-- An inverse of the associativity equivalence comes with comparison isomorphisms that are natural
and take the balancings and the lineators on one side to those on the other. -/
theorem exists_iso_of_isAssociator_inv (h : Composite.IsAssociator cP cX cQ cY a) {a' : Y ⟶ X}
    (ψ : a ≫ a' ≅ 𝟙 X) :
    ∃ e : ∀ (m : M.carrier) (n : N.carrier) (x : K.carrier),
        a'.toFunctor.obj ((cY.functor.functor.obj m).obj ((cQ.functor.functor.obj n).obj x)) ≅
          (cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).obj x,
      (∀ {m m' : M.carrier} (f : m ⟶ m') (n : N.carrier) (x : K.carrier),
        a'.toFunctor.map ((cY.functor.functor.map f).app ((cQ.functor.functor.obj n).obj x)) ≫
            (e m' n x).hom =
          (e m n x).hom ≫ (cX.functor.functor.map ((cP.functor.functor.map f).app n)).app x) ∧
      (∀ (m : M.carrier) {n n' : N.carrier} (g : n ⟶ n') (x : K.carrier),
        a'.toFunctor.map ((cY.functor.functor.obj m).map ((cQ.functor.functor.map g).app x)) ≫
            (e m n' x).hom =
          (e m n x).hom ≫ (cX.functor.functor.map ((cP.functor.functor.obj m).map g)).app x) ∧
      (∀ (m : M.carrier) (n : N.carrier) {x x' : K.carrier} (g : x ⟶ x'),
        a'.toFunctor.map ((cY.functor.functor.obj m).map ((cQ.functor.functor.obj n).map g)) ≫
            (e m n x').hom =
          (e m n x).hom ≫
            (cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).map g) ∧
      (∀ (m : M.carrier) (β : B.carrier) (n : N.carrier) (x : K.carrier),
        a'.toFunctor.map ((cY.functor.balancing m β ((cQ.functor.functor.obj n).obj x)).hom ≫
              (cY.functor.functor.obj m).map (μₗ (cQ.functor.functor.flip.obj x) β n)) ≫
            (e m (β ⊙ₗ n) x).hom =
          (e (m ⊙ᵣ β) n x).hom ≫
            (cX.functor.functor.map (cP.functor.balancing m β n).hom).app x) ∧
      (∀ (m : M.carrier) (n : N.carrier) (γ : C.carrier) (x : K.carrier),
        a'.toFunctor.map ((cY.functor.functor.obj m).map (cQ.functor.balancing n γ x).hom) ≫
            (e m n (γ ⊙ₗ x)).hom =
          (e m (n ⊙ᵣ γ) x).hom ≫
            (cX.functor.functor.map (δᵣ (cP.functor.functor.obj m) n γ)).app x ≫
              (cX.functor.balancing ((cP.functor.functor.obj m).obj n) γ x).hom) ∧
      (∀ (α : A.carrier) (m : M.carrier) (n : N.carrier) (x : K.carrier),
        μₗ a'.toFunctor α
              ((cY.functor.functor.obj m).obj ((cQ.functor.functor.obj n).obj x)) ≫
            a'.toFunctor.map
                (μₗ (cY.functor.functor.flip.obj ((cQ.functor.functor.obj n).obj x)) α m) ≫
              (e (α ⊙ₗ m) n x).hom =
          α ⊴ₗ (e m n x).hom ≫
            μₗ (cX.functor.functor.flip.obj x) α ((cP.functor.functor.obj m).obj n) ≫
              (cX.functor.functor.map (μₗ (cP.functor.functor.flip.obj n) α m)).app x) ∧
      ∀ (m : M.carrier) (n : N.carrier) (x : K.carrier) (d : D.carrier),
        μᵣ a'.toFunctor
              ((cY.functor.functor.obj m).obj ((cQ.functor.functor.obj n).obj x)) d ≫
            a'.toFunctor.map
                (μᵣ (cY.functor.functor.obj m) ((cQ.functor.functor.obj n).obj x) d ≫
                  (cY.functor.functor.obj m).map (μᵣ (cQ.functor.functor.obj n) x d)) ≫
              (e m n (x ⊙ᵣ d)).hom =
          (e m n x).hom ⊵ᵣ d ≫
            μᵣ (cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)) x d := by
  obtain ⟨e, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := exists_iso_of_isAssociator h
  refine ⟨fun m n x => (a'.toFunctor.mapIso (e m n x)).symm ≪≫ appIso ψ _,
    fun f n x => map_comp_inv_comp a'.toFunctor (h₁ f n x) (ψ.hom.1.naturality _),
    fun m n n' g x => map_comp_inv_comp a'.toFunctor (h₂ m g x) (ψ.hom.1.naturality _),
    fun m n x x' g => map_comp_inv_comp a'.toFunctor (h₃ m n g) (ψ.hom.1.naturality _),
    fun m β n x => map_comp_inv_comp a'.toFunctor (h₄ m β n x) (ψ.hom.1.naturality _),
    fun m n γ x => map_comp_inv_comp a'.toFunctor (h₅ m n γ x) (ψ.hom.1.naturality _),
    fun α m n x => (Category.assoc _ _ _).symm.trans
      (leftLineator_triangle a.toFunctor a'.toFunctor α (h₆ α m n x)
        (comp_comp_eq_of_comp_id (ψ.hom.1.naturality _)
          ((toOtherTransformation ψ.hom).left_comm α _))),
    fun m n x d => (Category.assoc _ _ _).symm.trans
      (rightLineator_triangle a.toFunctor a'.toFunctor d (h₇ m n x d)
        (comp_comp_eq_of_comp_id (ψ.hom.1.naturality _)
          ((toOtherTransformation ψ.hom).right_comm _ d)))⟩

end Published.Links.IsFullyDualizable
