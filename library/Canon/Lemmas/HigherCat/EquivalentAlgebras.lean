import Canon.HigherCat.PointedMorita
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.SegalEquivalentObj
import Canon.Lemmas.HigherCat.CornerValues
import Canon.Lemmas.HigherCat.EquivalentObjectsTriangle
import Canon.Lemmas.HigherCat.UnderlyingSegalObjects
import Canon.Lemmas.InfinityCat.Operators.UnitEdge
import Canon.Lemmas.SSet.DiscreteOfNullSpheres

/-!
# Maps between the underlying objects of equivalent algebras

In a symmetric monoidal infinity-category with a map from the unit to every object, let two algebras
be equivalent in the 2-fold Segal space of algebras and bimodules.  Then there is a map from the
underlying object of the second to that of the first: it goes into a bimodule, then into a relative
tensor product, which is the first algebra.

## Main definitions and results

* `HigherCat.rowsAmbient.objValue h x`: the underlying object of an algebra.
* `HigherCat.rowsAmbient.exists_objValue_eq`: commutative algebras are algebras.
* `HigherCat.rowsAmbient.nonempty_hom_of_isEquivalentObj`: the map.
-/

universe v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace HigherCat.rowsAmbient

open InfinityCat ComparisonTheorems.TCPresentation ComparisonTheorems.TCPresentation.StrongArrows

/-- Maps of `Δ¹` are equal if they are at the only coordinate. -/
theorem deltaN_one_ext {I J : Fin 1 → SimplexCategory} {f g : DeltaN.of.{v} I ⟶ DeltaN.of J}
    (h : f 0 = g 0) : f = g :=
  funext fun i => by obtain rfl := Subsingleton.elim i 0; exact h

/-- The map of `Δ¹` given by a map of the simplex category. -/
def single {I J : Fin 1 → SimplexCategory} (f : I 0 ⟶ J 0) : DeltaN.of.{v} I ⟶ DeltaN.of J :=
  Fin.cases (motive := fun i => I i ⟶ J i) f fun i => i.elim0

/-- An edge over an identity between vertices of a fibre is an edge of the fibre. -/
theorem nonempty_edge_fibre {E B : SSet.{v}} {q : E ⟶ B} {s : B _⦋0⦌}
    {a b : (fibre q s : SSet.{v}) _⦋0⦌} (e : Edge a.1 b.1) (he : q.app _ e.edge = B.σ 0 s) :
    Nonempty (Edge a b) :=
  ⟨Edge.mk ⟨e.edge, (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0, he.symm⟩⟩
    (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)⟩

variable {𝒱 : (Fin 0 → SimplexCategory)ᵒᵖ ⥤ SSet.{v}} {π : 𝒱 ⟶ (Functor.const _).obj NFin.{v}}
  {Y : SegalGamma ⥤ NUpleSimplicialSpace.{v} (1 + 1 + 0)} {ι : Y ⟶ rowsAmbient 𝒱 1}
  (h : IsAlgRowsEmbedding π ι) (hq : InfinityCat.IsSymmetricMonoidal (π.app (op (zeroIndex 0))))

/-- The underlying object of an algebra. -/
noncomputable def objValue (x : (Y.obj (1 : ℕ)).Obj) :
    (underlying (π.app (op (zeroIndex 0))) : SSet.{v}) _⦋0⦌ :=
  (cornerValue h (K := zeroIndex (1 + 1 + 0)) (single (SimplexCategory.const _ _ 0))).app _ x

include hq in
/-- A commutative algebra is an algebra, with the same underlying object. -/
theorem exists_objValue_eq (hg : ∀ (D : SSet.{v}) (r : D ⟶ NDelta.{v} 1),
      IsDeltaOfSymmetric (π.app (op (zeroIndex 0))) r → HasGoodRelativeTensorProducts r)
    {s : NFin.{v} ⟶ 𝒱.obj (op (zeroIndex 0))} (hs : s ≫ π.app (op (zeroIndex 0)) = 𝟙 _)
    (hs' : ∀ e, NFin.IsInertEdge e → IsCoCartesianEdge (π.app (op (zeroIndex 0))) (s.app _ e)) :
    ∃ x, (objValue h x).1 = s.app _ (NFin.pt 1) := by
  have sq := IsPullback.of_hasPullback (π.app (op (zeroIndex 0))) (NDelta.cut.{v} 1)
  let I : Fin 1 → SimplexCategory :=
    (initFunctor 1).obj ((takeFunctor (1 + 1) 0).obj (zeroIndex (1 + 1 + 0)))
  obtain ⟨A, hA₁, hA₂⟩ := sq.exists_lift (NDelta.overProj.{v} I ≫ NDelta.cut.{v} 1 ≫ s)
    (NDelta.overProj.{v} I) (by rw [Category.assoc, Category.assoc, hs, Category.comp_id])
  have hA : IsDeltaAlg (NDelta.overProj.{v} I) _ A := ⟨hA₂, fun e _ he => by
    refine IsCoCartesianEdge.of_isPullback sq ?_
    exact (congrArg (fun φ => IsCoCartesianEdge _ (φ.app (op ⦋1⦌) e)) hA₁).mpr
      (hs' ((NDelta.cut.{v} 1).app _ ((NDelta.overProj.{v} I).app _ e))
        (DeltaN.existsUnique_cut_map_eq_some_of_isInert he))⟩
  obtain ⟨x, hx⟩ := exists_firstAlgebra_eq_of_isDeltaAlg h hq sq hg (Nat.zero_le _) hA
  refine ⟨x, (cornerValue_eq_algValue h hx.symm _).trans ?_⟩
  rw [algValue, hA₁]
  exact congrArg (s.app _) (NDelta.cut_corolla 1)

open NUpleSimplicialSpace in
/-- If there is a map from the unit to every object, then the underlying object of an algebra has a
map to that of every equivalent algebra. -/
theorem nonempty_hom_of_isEquivalentObj {o : 𝒱.obj (op (zeroIndex 0)) _⦋0⦌}
    (ho : (π.app (op (zeroIndex 0))).app _ o = NFin.pt 0)
    (hw : ∀ w, (π.app (op (zeroIndex 0))).app _ w = NFin.pt 1 → Nonempty (Edge o w))
    {X : NUpleSimplicialSpace.{v} (1 + 1)} (hX : IsNFoldSegal X) (κ : X ⟶ Y.obj (1 : ℕ))
    {x y : X.Obj} (hxy : IsEquivalentObj X x y) :
    Nonempty (Operators.underlyingClass ⟨_, _, hq⟩ (objValue h (objMap κ y)) ⟶
      Operators.underlyingClass ⟨_, _, hq⟩ (objValue h (objMap κ x))) := by
  obtain ⟨t, ht, hp⟩ := exists_triangle_of_isEquivalentObj hxy
  let Z : Fin 1 → SimplexCategory := zeroIndex 1
  let K (a : SimplexCategory) : Fin (1 + 1) → SimplexCategory := (consFunctor 1).obj (a, Z)
  let G {a b : SimplexCategory} (g : a ⟶ b) : K a ⟶ K b := (consFunctor 1).map (g, 𝟙 Z)
  have hG {a b : SimplexCategory} (g : a ⟶ b) (z : (X.obj (op (K b))) _⦋0⦌) :
      (κ.app (op (K a))).app (op ⦋0⦌) (((X.curry.map g.op).app (op Z)).app (op ⦋0⦌) z) =
        ((Y.obj (1 : ℕ)).map (G g).op).app (op ⦋0⦌) ((κ.app (op (K b))).app (op ⦋0⦌) z) :=
    congrArg (fun φ => φ.app (op ⦋0⦌) z) (κ.naturality (G g).op)
  -- the values at a map `f` to the first direction
  let W {a : SimplexCategory} (f : ⦋1⦌ ⟶ a) (z : (X.obj (op (K a))) _⦋0⦌) :
      (underlying (π.app (op (zeroIndex 0))) : SSet.{v}) _⦋0⦌ :=
    (cornerValue h (K := K a) (single f)).app _ ((κ.app (op (K a))).app (op ⦋0⦌) z)
  have hW {a b : SimplexCategory} (f : ⦋1⦌ ⟶ a) (g : a ⟶ b) (z : (X.obj (op (K b))) _⦋0⦌) :
      W f (((X.curry.map g.op).app (op Z)).app (op ⦋0⦌) z) = W (f ≫ g) z := by
    refine (congrArg ((cornerValue h (K := K a) (single f)).app _) (hG g z)).trans ?_
    refine (cornerValue_map h (G g) rfl (single f) _).trans ?_
    exact congrArg (fun φ => (cornerValue h (K := K b) φ).app _ ((κ.app (op (K b))).app (op ⦋0⦌) z))
      (deltaN_one_ext rfl)
  have kan (a : SimplexCategory) : SSet.KanComplex (X.obj (op (K a))) :=
    FurtherTheory.FusionLoops.HigherCat.IsNFoldSegal.kanComplex_level hX _
  have hE {a : SimplexCategory} (f : ⦋1⦌ ⟶ a) {z w : (X.obj (op (K a))) _⦋0⦌}
      (hzw : SSet.π₀.mk z = SSet.π₀.mk w) : Nonempty (Edge (W f z) (W f w)) := by
    obtain ⟨e⟩ := SSet.exists_edge_of_π₀_eq hzw
    exact ⟨(e.map (κ.app (op (K a)))).map (cornerValue h (K := K a) (single f))⟩
  have hA {a : SimplexCategory} (z : (X.obj (op (K a))) _⦋0⦌) (s : ⦋3⦌ ⟶ a) :
      Nonempty (Edge (W (SimplexCategory.mkOfSucc 1 ≫ s) z)
        (W (SimplexCategory.mkOfLe 0 3 (Fin.zero_le _) ≫ s) z)) := by
    obtain ⟨A, hA, e⟩ := exists_algValue_eq h hq (IsPullback.of_hasPullback _ _)
      ((κ.app (op (K a))).app (op ⦋0⦌) z)
    let S : Fin 1 → SimplexCategory := fun _ => ⦋3⦌
    obtain ⟨r, hr⟩ := exists_edge_of_isActive hq ho hw (IsPullback.of_hasPullback _ _) hA
      (Over.mk (single (I := S) s)) (fun _ => (1 : Fin 3))
      (single.{v} (I := fun _ => ⦋1⦌) (J := S) (SimplexCategory.mkOfLe 0 3 (Fin.zero_le _)))
      (fun i => by obtain rfl := Subsingleton.elim i 0; exact ⟨rfl, rfl⟩)
    have e' (f : ⦋1⦌ ⟶ a) (g : DeltaN.corolla.{v} 1 ⟶ DeltaN.of ((initFunctor 1).obj
        ((takeFunctor (1 + 1) 0).obj (K a)))) (hfg : f = g 0) :
        algValue _ A (Over.mk g) = (W f z).1 :=
      ((e (single f)).trans (congrArg (fun f => algValue _ A (Over.mk f))
        (deltaN_one_ext (g := g) hfg))).symm
    exact nonempty_edge_fibre (Edge.mk r.edge (r.src_eq.trans (e' _ _ rfl))
      (r.tgt_eq.trans (e' _ _ rfl))) hr
  let cls := Operators.underlyingClass ⟨_, π.app (op (zeroIndex 0)), hq⟩
  have key := hp (fun a => Nonempty (cls (W (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
    ((X.map (toZero (K ⦋0⦌)).op).app (op ⦋0⦌) y)) ⟶ cls (W (𝟙 ⦋1⦌) a)))
    (fun a b hab ⟨f⟩ => by
      obtain ⟨e⟩ := hE (𝟙 ⦋1⦌) hab
      exact ⟨f ≫ Truncated.HomotopyCategory.homMk e.toTruncated⟩)
    (fun L α β c hαβ ⟨f⟩ => by
      let F (γ : Z ⟶ L) : K ⦋1⦌ ⟶ (consFunctor 1).obj (⦋1⦌, L) := (consFunctor 1).map (𝟙 ⦋1⦌, γ)
      have hF (γ : Z ⟶ L) : (κ.app (op (K ⦋1⦌))).app (op ⦋0⦌)
          (((X.curry _⦋1⦌).map γ.op).app (op ⦋0⦌) c) =
            ((Y.obj (1 : ℕ)).map (F γ).op).app (op ⦋0⦌)
              ((κ.app (op ((consFunctor 1).obj (⦋1⦌, L)))).app (op ⦋0⦌) c) :=
        congrArg (fun φ => φ.app (op ⦋0⦌) c) (κ.naturality (F γ).op)
      obtain ⟨e⟩ := nonempty_edge_cornerValue h (F α) (F β) hαβ (single (𝟙 ⦋1⦌))
        (deltaN_one_ext rfl) ((κ.app (op ((consFunctor 1).obj (⦋1⦌, L)))).app (op ⦋0⦌) c)
      rw [← hF, ← hF] at e
      exact ⟨f ≫ Truncated.HomotopyCategory.homMk e.toTruncated⟩)
    (by
      obtain ⟨e₁⟩ := hE (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ht.symm
      obtain ⟨e₂⟩ := hA t (SimplexCategory.σ 1)
      have h₁ := hW (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) t
      have h₂ := hW (𝟙 ⦋1⦌) (SimplexCategory.δ 1) t
      have s₁ : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 =
        SimplexCategory.mkOfSucc 1 ≫ SimplexCategory.σ 1 := by
          ext i : 3; fin_cases i <;> rfl
      have s₂ : 𝟙 ⦋1⦌ ≫ SimplexCategory.δ 1 =
        SimplexCategory.mkOfLe 0 3 (Fin.zero_le _) ≫ SimplexCategory.σ 1 := by
          ext i : 3; fin_cases i <;> rfl
      exact ⟨Truncated.HomotopyCategory.homMk (Edge.mk e₁.edge e₁.src_eq
        (e₁.tgt_eq.trans (h₁.trans (congrArg (W · t) s₁)))).toTruncated ≫
          Truncated.HomotopyCategory.homMk (Edge.mk e₂.edge e₂.src_eq
            (e₂.tgt_eq.trans (h₂.trans (congrArg (W · t) s₂)).symm)).toTruncated⟩)
  have hD (f : ⦋1⦌ ⟶ ⦋0⦌) (z : X.Obj) :
      W f ((X.map (toZero (K ⦋0⦌)).op).app (op ⦋0⦌) z) = objValue h (objMap κ z) := by
    have hz : (κ.app (op (K ⦋0⦌))).app (op ⦋0⦌) ((X.map (toZero (K ⦋0⦌)).op).app (op ⦋0⦌) z) =
        ((Y.obj (1 : ℕ)).map (toZero (K ⦋0⦌)).op).app (op ⦋0⦌) (objMap κ z) :=
      congrArg (fun φ => φ.app (op ⦋0⦌) z) (κ.naturality (toZero (K ⦋0⦌)).op)
    refine (congrArg ((cornerValue h (K := K ⦋0⦌) (single f)).app _) hz).trans ?_
    refine (cornerValue_map h (toZero (K ⦋0⦌)) rfl (single f) _).trans ?_
    exact congrArg (fun φ => (cornerValue h (K := zeroIndex (1 + 1 + 0)) φ).app _ (objMap κ z))
      (deltaN_one_ext (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _))
  have h₀ := (hW (𝟙 ⦋1⦌) (SimplexCategory.σ 0)
    ((X.map (toZero (K ⦋0⦌)).op).app (op ⦋0⦌) x)).trans (hD _ _)
  rw [← hD (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0), ← h₀]
  exact key

end HigherCat.rowsAmbient
