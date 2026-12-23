import Canon.Lemmas.HigherCat.AlgUpleNerve
import Canon.Lemmas.HigherCat.LabelledPowers
import Canon.Lemmas.InfinityCat.NerveEdges

/-!
# Equivalences of chains in a category without nontrivial isomorphisms

In the nerve of a category in which every isomorphism is an identity, an equivalence of chains
is an identity: every simplex of the core of a simplicial set of maps into the nerve is
degenerate on its first vertex.  So with no tensor products the spaces of chains of composite
algebras are the simplices of the power, as for the nerve of a partial order.

## Main results

* `HigherCat.eq_fst_comp_of_isInvertibleEdge`: a map of two variables to such a nerve that is
  invertible in the second variable does not depend on it.
* `HigherCat.eq_map_const_of_mem_core_ihom_nerve`: the simplices of the core.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace HigherCat

variable {C : Type} [Category.{0} C]

/-- In a category in which every isomorphism is an identity, an invertible edge of the nerve is
the degenerate edge on its source. -/
theorem eq_σ_δ_of_isInvertibleEdge
    (hC : ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h)
    (e : (nerve C) _⦋1⦌) (he : IsInvertibleEdge (Edge.mk' e)) :
    e = (nerve C).σ 0 ((nerve C).δ 1 e) := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hiso : IsIso f :=
    isIso_of_isInvertibleEdge_edgeMk f
      (by refine isInvertibleEdge_of_edge_eq ?_ he; exact (nerve.edgeMk_edge f).symm)
  obtain ⟨rfl, hf⟩ := hC _ _ f hiso
  rw [eqToHom_refl] at hf
  subst hf
  exact (nerve.σ₀_mk₀_eq a).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))

/-- A morphism whose edge is degenerate is an identity, up to the equality of its ends. -/
theorem exists_eq_eqToHom_of_mk₁_eq_σ {a b : C} (f : a ⟶ b) (x : (nerve C) _⦋0⦌)
    (h : ComposableArrows.mk₁ f = (nerve C).σ 0 x) : ∃ h : a = b, f = eqToHom h := by
  obtain ⟨c, rfl⟩ := ComposableArrows.mk₀_surjective x
  have h' : ComposableArrows.mk₁ f = ComposableArrows.mk₁ (𝟙 c) :=
    h.trans (nerve.σ₀_mk₀_eq c)
  obtain ⟨h₁, h₂, h₃⟩ := (mk₁_eq_mk₁_iff _ _).1 h'
  exact ⟨h₁.trans h₂.symm, by rw [h₃, Category.id_comp, eqToHom_trans]⟩

/-- A map of two variables to the nerve of a category in which every isomorphism is an identity,
all of whose edges in the second variable are invertible, does not depend on the second
variable, if every vertex of this is joined to `z₀` by an edge. -/
theorem eq_fst_comp_of_isInvertibleEdge {X Z : SSet.{0}} (f : X ⊗ Z ⟶ nerve C) (z₀ : Z _⦋0⦌)
    (hz : ∀ z : Z _⦋0⦌, ∃ e : Z _⦋1⦌, Z.δ 1 e = z₀ ∧ Z.δ 0 e = z)
    (hf : ∀ (a : X _⦋0⦌) (e : Z _⦋1⦌),
      f.app (op ⦋1⦌) ((X.σ 0 a, e) : (X ⊗ Z) _⦋1⦌) =
        (nerve C).σ 0 (f.app (op ⦋0⦌) ((a, Z.δ 1 e) : (X ⊗ Z) _⦋0⦌))) :
    f = fst X Z ≫ lift (𝟙 X) (SSet.const z₀) ≫ f := by
  have key : ∀ (u : X _⦋1⦌) (w : Z _⦋1⦌),
      f.app (op ⦋1⦌) ((u, w) : (X ⊗ Z) _⦋1⦌) =
          f.app (op ⦋1⦌) ((u, Z.σ 0 (Z.δ 1 w)) : (X ⊗ Z) _⦋1⦌) ∧
        f.app (op ⦋1⦌) ((u, w) : (X ⊗ Z) _⦋1⦌) =
          f.app (op ⦋1⦌) ((u, Z.σ 0 (Z.δ 0 w)) : (X ⊗ Z) _⦋1⦌) := by
    intro u w
    let J := ULift.{0} (Fin 2)
    let r : nerve (J × J) ⟶ X ⊗ Z :=
      lift (nerveMap (CategoryTheory.Prod.fst J J) ≫
          (stdSimplex.isoNerve.{0} 1).inv ≫ SSet.yonedaEquiv.symm u)
        (nerveMap (CategoryTheory.Prod.snd J J) ≫
          (stdSimplex.isoNerve.{0} 1).inv ≫ SSet.yonedaEquiv.symm w)
    have hF := nerveMap_functorOfNerveMap (r ≫ f)
    generalize functorOfNerveMap (r ≫ f) = F at hF
    let j₀ : J := ⟨0⟩
    let j₁ : J := ⟨1⟩
    let t : j₀ ⟶ j₁ := homOfLE (Fin.zero_le 1)
    have hu : ∀ (p q : J × J) (φ : p ⟶ q), ComposableArrows.mk₁ (F.map φ) =
        f.app (op ⦋1⦌) (r.app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) := fun p q φ =>
      (nerveMap_app_mk₁ F φ).symm.trans
        (congrArg (fun ψ : nerve (J × J) ⟶ nerve C => ψ.app (op ⦋1⦌) _) hF)
    have hid : ∀ j : J, ∃ h : F.obj (j, j₀) = F.obj (j, j₁),
        F.map (CategoryTheory.Prod.mkHom (𝟙 j) t) = eqToHom h := by
      intro j
      have h1 := (hu _ _ (CategoryTheory.Prod.mkHom (𝟙 j) t)).trans
        ((congrArg (f.app (op ⦋1⦌)) (?_ : _ = ((X.σ 0 (((stdSimplex.isoNerve.{0} 1).inv ≫
          SSet.yonedaEquiv.symm u).app (op ⦋0⦌) (ComposableArrows.mk₀ j)), w) :
            (X ⊗ Z) _⦋1⦌))).trans (hf _ w))
      · exact exists_eq_eqToHom_of_mk₁_eq_σ _ _ h1
      · refine Prod.ext ?_ ?_
        · refine Eq.trans ?_ (σ_naturality_apply ((stdSimplex.isoNerve.{0} 1).inv ≫
            SSet.yonedaEquiv.symm u) 0 (ComposableArrows.mk₀ j))
          exact congrArg (((stdSimplex.isoNerve.{0} 1).inv ≫
            SSet.yonedaEquiv.symm u).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
        · refine (congrArg ((SSet.yonedaEquiv.symm w).app (op ⦋1⦌)) ?_).trans
            (SSet.yonedaEquiv.apply_symm_apply w)
          refine stdSimplex.ext _ _ fun i => ?_
          fin_cases i <;> rfl
    obtain ⟨h₀, e₀⟩ := hid j₀
    obtain ⟨h₁, e₁⟩ := hid j₁
    have sq : CategoryTheory.Prod.mkHom t t =
        CategoryTheory.Prod.mkHom (𝟙 j₀) t ≫ CategoryTheory.Prod.mkHom t (𝟙 j₁) ∧
      CategoryTheory.Prod.mkHom t t =
        CategoryTheory.Prod.mkHom t (𝟙 j₀) ≫ CategoryTheory.Prod.mkHom (𝟙 j₁) t :=
      ⟨Prod.ext (Category.id_comp _).symm (Category.comp_id _).symm,
        Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm⟩
    have hd : r.app (op ⦋1⦌) (ComposableArrows.mk₁ (CategoryTheory.Prod.mkHom t t)) = (u, w) := by
      refine Prod.ext ?_ ?_
      · refine (congrArg ((SSet.yonedaEquiv.symm u).app (op ⦋1⦌)) ?_).trans
          (SSet.yonedaEquiv.apply_symm_apply u)
        refine stdSimplex.ext _ _ fun i => ?_
        fin_cases i <;> rfl
      · refine (congrArg ((SSet.yonedaEquiv.symm w).app (op ⦋1⦌)) ?_).trans
          (SSet.yonedaEquiv.apply_symm_apply w)
        refine stdSimplex.ext _ _ fun i => ?_
        fin_cases i <;> rfl
    have hs : ∀ j : J,
        r.app (op ⦋1⦌) (ComposableArrows.mk₁ (CategoryTheory.Prod.mkHom t (𝟙 j))) =
          (u, Z.σ 0 (((stdSimplex.isoNerve.{0} 1).inv ≫ SSet.yonedaEquiv.symm w).app (op ⦋0⦌)
            (ComposableArrows.mk₀ j))) := by
      intro j
      refine Prod.ext ?_ ?_
      · refine (congrArg ((SSet.yonedaEquiv.symm u).app (op ⦋1⦌)) ?_).trans
          (SSet.yonedaEquiv.apply_symm_apply u)
        refine stdSimplex.ext _ _ fun i => ?_
        fin_cases i <;> rfl
      · refine Eq.trans ?_ (σ_naturality_apply ((stdSimplex.isoNerve.{0} 1).inv ≫
          SSet.yonedaEquiv.symm w) 0 (ComposableArrows.mk₀ j))
        exact congrArg (((stdSimplex.isoNerve.{0} 1).inv ≫
          SSet.yonedaEquiv.symm w).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
    have end_eq : ∀ (i : Fin 2) (k : Fin 2),
        (∀ c : Fin 1, (stdSimplex.objEquiv.{0}.symm (SimplexCategory.δ i) :
          (Δ[1] : SSet.{0}) _⦋0⦌) c = k) →
        ((stdSimplex.isoNerve.{0} 1).inv ≫ SSet.yonedaEquiv.symm w).app (op ⦋0⦌)
          (ComposableArrows.mk₀ (⟨k⟩ : J)) = Z.δ i w := by
      intro i k hk
      refine (congrArg ((SSet.yonedaEquiv.symm w).app (op ⦋0⦌))
        (?_ : _ = stdSimplex.objEquiv.symm (SimplexCategory.δ i))).trans ?_
      · exact stdSimplex.ext _ _ fun c => (hk c).symm
      · rfl
    refine ⟨?_, ?_⟩
    · rw [← end_eq 1 0 (fun c => by fin_cases c; rfl), ← hd, ← hs j₀, ← hu, ← hu]
      refine (mk₁_eq_mk₁_iff _ _).2 ⟨rfl, h₁.symm, ?_⟩
      rw [sq.2, F.map_comp, e₁]
      simp
    · rw [← end_eq 0 1 (fun c => by fin_cases c; rfl), ← hd, ← hs j₁, ← hu, ← hu]
      refine (mk₁_eq_mk₁_iff _ _).2 ⟨h₀, rfl, ?_⟩
      rw [sq.1, F.map_comp, e₀]
      simp
  refine nerve_hom_ext_of_edges ?_
  rintro ⟨u, w⟩
  obtain ⟨e, he₁, he₀⟩ := hz (Z.δ 1 w)
  have hc : ((SSet.const z₀ : X ⟶ Z).app (op ⦋1⦌) u) = Z.σ 0 z₀ :=
    congrArg (fun φ => Z.map (Quiver.Hom.op φ) z₀)
      (SimplexCategory.isTerminalZero.hom_ext _ _)
  have h1 := (key u e).1.symm.trans (key u e).2
  rw [he₁, he₀] at h1
  refine (key u w).1.trans (h1.symm.trans ?_)
  exact congrArg (fun z => f.app (op ⦋1⦌) ((u, z) : (X ⊗ Z) _⦋1⦌)) hc.symm

/-- In the nerve of a category in which every isomorphism is an identity, every simplex of the
core of a simplicial set of maps is degenerate on its first vertex. -/
theorem eq_map_const_of_mem_core_ihom_nerve
    (hC : ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h) {A : SSet.{0}}
    {Δ : SimplexCategoryᵒᵖ} (x : ((ihom A).obj (nerve C)).obj Δ)
    (hx : x ∈ (core ((ihom A).obj (nerve C))).obj Δ) :
    x = ((ihom A).obj (nerve C)).map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op
      (((ihom A).obj (nerve C)).map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op x) := by
  induction Δ using Opposite.rec with | _ Δ =>
  induction Δ using SimplexCategory.rec with | _ d =>
  let W := (ihom A).obj (nerve C)
  let g : (Δ[d] : SSet.{0}) ⟶ W := SSet.yonedaEquiv.symm x
  let z₀ : (Δ[d] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have key : MonoidalClosed.uncurry g =
      fst A Δ[d] ≫ lift (𝟙 A) (SSet.const z₀) ≫ MonoidalClosed.uncurry g := by
    refine eq_fst_comp_of_isInvertibleEdge _ z₀ (fun z => ?_) (fun a e => ?_)
    · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
      refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe 0 i (Fin.zero_le i)), ?_, ?_⟩
      · exact stdSimplex.ext _ _ fun c => by fin_cases c; rfl
      · exact stdSimplex.ext _ _ fun c => by fin_cases c; rfl
    · have h : ∀ {D : SimplexCategoryᵒᵖ} (z : (Δ[d] : SSet.{0}).obj D),
          (MonoidalClosed.uncurry g).app D (((SSet.const a : Δ[d] ⟶ A).app D z), z) =
            (evAt (SSet.const a) (nerve C)).app D (g.app D z) := fun z =>
        congrArg (fun φ : (Δ[d] : SSet.{0}) ⟶ nerve C => φ.app _ z)
          (lift_const_comp_uncurry a g)
      have hc : ((SSet.const a : Δ[d] ⟶ A).app (op ⦋1⦌) e) = A.σ 0 a :=
        congrArg (fun φ => A.map (Quiver.Hom.op φ) a)
          (SimplexCategory.isTerminalZero.hom_ext _ _)
      rw [← hc, h]
      have hinv : IsInvertibleEdge
          (Edge.mk' ((evAt (SSet.const a) (nerve C)).app (op ⦋1⦌) (g.app (op ⦋1⦌) e))) := by
        obtain ⟨φ, rfl⟩ := stdSimplex.objEquiv.symm.surjective e
        have hg : g.app (op ⦋1⦌) (stdSimplex.objEquiv.symm φ) = W.map φ.op x :=
          SSet.yonedaEquiv_symm_app_objEquiv_symm x φ
        rw [hg]
        refine isInvertibleEdge_of_edge_eq ?_ ((hx φ).map (evAt (SSet.const a) (nerve C)))
        rfl
      refine (eq_σ_δ_of_isInvertibleEdge hC _ hinv).trans (congrArg _ ?_)
      rw [← δ_naturality_apply, ← δ_naturality_apply, ← h]
      exact congrArg (fun y => (MonoidalClosed.uncurry g).app (op ⦋0⦌)
        ((y, (Δ[d] : SSet.{0}).δ 1 e) : (A ⊗ (Δ[d] : SSet.{0})) _⦋0⦌))
        (const_app_vertex a _)
  have hg : g = SSet.const z₀ ≫ g := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, key, ← Category.assoc (A ◁ _),
      whiskerLeft_fst]
  have h2 : SSet.yonedaEquiv g = SSet.yonedaEquiv (SSet.const z₀ ≫ g) := congrArg _ hg
  rw [const_comp] at h2
  refine (SSet.yonedaEquiv.apply_symm_apply x).symm.trans (h2.trans ?_)
  refine congrArg (W.map (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op) ?_
  exact SSet.yonedaEquiv_symm_app_objEquiv_symm x (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0)

end HigherCat
