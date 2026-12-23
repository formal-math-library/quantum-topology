import Canon.Lemmas.LanglandsTheory.Family.LeftFibrationNerve
import Canon.Lemmas.LanglandsTheory.Family.LiftableArrow
import Canon.Lemmas.LanglandsTheory.Hecke.ChainSigns
import Canon.Lemmas.LanglandsTheory.Hecke.SegalJoin.NerveSquares
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepColoursLeft
import Canon.Lemmas.Quasicategory.NerveArrows
import Canon.InfinityCat.EquivalenceOver

/-!
# Maps of points that keep the loops changing the signs of the roots

When the chains form a left fibration over operations and algebras, the change of all signs at
the end of a morphism of chains is determined by the one at its start.  Hence pushing the dg points
forward along an arrow of operations sends the loops that change the signs of the roots to such
loops, maps homotopic over the base do so together, and inverses over the base do so as well.

## Main definitions and results

* `LanglandsTheory.KeepsNegationLoops`: the property.
* `LanglandsTheory.keepsNegationLoops_of_arrowPushforward`, `LanglandsTheory.KeepsNegationLoops.comp`,
  `LanglandsTheory.keepsNegationLoops_iff_of_homotopy`,
  `LanglandsTheory.keepsNegationLoops_iff_of_equivalentOver`,
  `LanglandsTheory.KeepsNegationLoops.of_inverse`.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad SSet
open LanglandsSpectral (operationPoints)

noncomputable section

namespace LanglandsTheory

section Generic

variable {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] {q : C ⥤ D}

/-- An edge of a nerve determines its morphism. -/
theorem eq_of_mk₁_eq {a b : C} {f g : a ⟶ b}
    (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g) : f = g :=
  eq_of_heq (Functor.hcongr_hom h (homOfLE (Fin.zero_le 1) : (0 : Fin 2) ⟶ 1) :)

/-- A degenerate edge of a nerve is an invertible morphism. -/
theorem isIso_of_mk₁_eq_σ {a b : C} {f : a ⟶ b} {x : (nerve C) _⦋0⦌}
    (h : ComposableArrows.mk₁ f = (nerve C).σ 0 x) : IsIso f := by
  obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective x
  rw [nerve.σ₀_mk₀_eq] at h
  obtain rfl : a = x := congrArg (fun t : ComposableArrows C 1 => t.obj 0) h
  obtain rfl : b = a := congrArg (fun t : ComposableArrows C 1 => t.obj 1) h
  rw [eq_of_mk₁_eq h]
  infer_instance

/-- A degenerate loop of a nerve is an identity. -/
theorem eq_id_of_mk₁_eq_σ {a : C} {f : a ⟶ a} {x : (nerve C) _⦋0⦌}
    (h : ComposableArrows.mk₁ f = (nerve C).σ 0 x) : f = 𝟙 a := by
  obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective x
  rw [nerve.σ₀_mk₀_eq] at h
  obtain rfl : a = x := congrArg (fun t : ComposableArrows C 1 => t.obj 0) h
  exact eq_of_mk₁_eq h

/-- In a left fibration of nerves a morphism over an isomorphism is one. -/
theorem isIso_of_leftFibrations (hq : leftFibrations (nerveMap q)) {a b : C} (φ : a ⟶ b)
    [IsIso (q.map φ)] : IsIso φ := by
  obtain ⟨χ, ⟨hχ, h₁⟩, -⟩ := existsUnique_factor_of_leftFibrations hq φ (𝟙 a) (inv (q.map φ))
    (by rw [IsIso.hom_inv_id, q.map_id])
  refine ⟨χ, h₁, (existsUnique_factor_of_leftFibrations hq φ φ (𝟙 _) (Category.comp_id _)).unique
    ⟨?_, ?_⟩ ⟨q.map_id _, Category.comp_id _⟩⟩
  · rw [q.map_comp, hχ, IsIso.inv_hom_id]
  · rw [← Category.assoc, h₁, Category.id_comp]

/-- A vertical endomorphism at the end of a morphism is determined by its composite with it. -/
theorem eq_app_of_app_comp_eq (hq : leftFibrations (nerveMap q)) (σ : 𝟭 C ⟶ 𝟭 C)
    (hσ : ∀ c, q.map (σ.app c) = 𝟙 _) {a b : C} (φ : a ⟶ b) {ψ : b ⟶ b} (hψ : q.map ψ = 𝟙 _)
    (h : σ.app a ≫ φ = φ ≫ ψ) : ψ = σ.app b :=
  (existsUnique_factor_of_leftFibrations hq φ (φ ≫ σ.app b) (𝟙 _)
    ((q.map_comp _ _).trans (congrArg (q.map φ ≫ ·) (hσ b))).symm).unique
      ⟨hψ, h.symm.trans (σ.naturality φ).symm⟩ ⟨hσ b, rfl⟩

variable {P : SSet.{u + 1}} (Q : P ⊗ (Δ[1] : SSet.{u + 1}) ⟶ nerve C)

/-- A cylinder in a nerve over a loop is a morphism between the endomorphisms at its ends. -/
theorem exists_conjugation {e : P _⦋1⦌} (he : P.δ 0 e = P.δ 1 e) :
    ∃ (x y : C) (a : x ⟶ x) (φ : x ⟶ y) (d : y ⟶ y),
      (ι₀ ≫ Q).app _ e = ComposableArrows.mk₁ a ∧ (ι₁ ≫ Q).app _ e = ComposableArrows.mk₁ d ∧
      Q.app _ (P.σ 0 (P.δ 1 e), Hecke.verticalEdge.{u + 1}) = ComposableArrows.mk₁ φ ∧
      a ≫ φ = φ ≫ d := by
  obtain ⟨x, x', a, ha⟩ := ComposableArrows.mk₁_surjective ((ι₀ ≫ Q).app _ e)
  obtain ⟨y, y', d, hd⟩ := ComposableArrows.mk₁_surjective ((ι₁ ≫ Q).app _ e)
  obtain ⟨X, Y, φ, hφ⟩ := ComposableArrows.mk₁_surjective
    (Q.app _ (P.σ 0 (P.δ 1 e), Hecke.verticalEdge.{u + 1}))
  have hobj : ∀ {n : ℕ} (s : (P ⊗ (Δ[1] : SSet.{u + 1})) _⦋n + 1⦌) (i : Fin (n + 2)),
      (nerve C).δ i (Q.app _ s) = Q.app _ ((P ⊗ (Δ[1] : SSet.{u + 1})).δ i s) :=
    fun s i => (δ_naturality_apply Q i s).symm
  have h0 : (Δ[1] : SSet.{u + 1}).δ 1 Hecke.verticalEdge.{u + 1} =
      stdSimplex.const 1 0 (op ⦋0⦌) := by decide
  have h1 : (Δ[1] : SSet.{u + 1}).δ 0 Hecke.verticalEdge.{u + 1} =
      stdSimplex.const 1 1 (op ⦋0⦌) := by decide
  have src : ∀ (t : (Δ[1] : SSet.{u + 1}) _⦋1⦌),
      (P ⊗ (Δ[1] : SSet.{u + 1})).δ 1 (P.σ 0 (P.δ 1 e), t) =
        (P.δ 1 e, (Δ[1] : SSet.{u + 1}).δ 1 t) := fun t =>
    Prod.ext (δ_comp_σ_succ_apply (i := (0 : Fin 1)) _) rfl
  have tgt : ∀ (t : (Δ[1] : SSet.{u + 1}) _⦋1⦌),
      (P ⊗ (Δ[1] : SSet.{u + 1})).δ 0 (P.σ 0 (P.δ 1 e), t) =
        (P.δ 1 e, (Δ[1] : SSet.{u + 1}).δ 0 t) := fun t =>
    Prod.ext (δ_comp_σ_self_apply (i := (0 : Fin 1)) _) rfl
  have e₀ : ∀ i : Fin 2, (nerve C).δ i ((ι₀ ≫ Q).app _ e) =
      Q.app _ (P.δ 1 e, stdSimplex.const 1 0 (op ⦋0⦌)) := fun i => by
    refine (hobj _ i).trans (congrArg _ (Prod.ext ?_ ?_))
    · fin_cases i
      · exact he
      · rfl
    · rfl
  have e₁ : ∀ i : Fin 2, (nerve C).δ i ((ι₁ ≫ Q).app _ e) =
      Q.app _ (P.δ 1 e, stdSimplex.const 1 1 (op ⦋0⦌)) := fun i => by
    refine (hobj _ i).trans (congrArg _ (Prod.ext ?_ ?_))
    · fin_cases i
      · exact he
      · rfl
    · rfl
  have eX : (nerve C).δ 1 (Q.app _ (P.σ 0 (P.δ 1 e), Hecke.verticalEdge.{u + 1})) =
      Q.app _ (P.δ 1 e, stdSimplex.const 1 0 (op ⦋0⦌)) :=
    (hobj _ 1).trans (congrArg _ ((src _).trans (congrArg _ h0)))
  have eY : (nerve C).δ 0 (Q.app _ (P.σ 0 (P.δ 1 e), Hecke.verticalEdge.{u + 1})) =
      Q.app _ (P.δ 1 e, stdSimplex.const 1 1 (op ⦋0⦌)) :=
    (hobj _ 0).trans (congrArg _ ((tgt _).trans (congrArg _ h1)))
  rw [ha] at e₀
  rw [hd] at e₁
  rw [hφ] at eX eY
  obtain rfl : x = X := congrArg (fun t : ComposableArrows C 0 => t.obj 0) ((e₀ 1).trans eX.symm)
  obtain rfl : x' = x := congrArg (fun t : ComposableArrows C 0 => t.obj 0) ((e₀ 0).trans eX.symm)
  obtain rfl : y = Y := congrArg (fun t : ComposableArrows C 0 => t.obj 0) ((e₁ 1).trans eY.symm)
  obtain rfl : y' = y := congrArg (fun t : ComposableArrows C 0 => t.obj 0) ((e₁ 0).trans eY.symm)
  refine ⟨_, _, a, φ, d, ha, hd, hφ, Hecke.nerve_cylinder_naturality Q e ha ?_ hφ hd⟩
  rw [he]
  exact hφ

end Generic

/-- Values of composites of maps of simplicial sets. -/
theorem app_comp_comp {A B B' B'' : SSet.{u + 1}} (i : A ⟶ B) (f : B ⟶ B') (g : B' ⟶ B'')
    (x : A _⦋1⦌) : (i ≫ f ≫ g).app _ x = g.app _ ((i ≫ f).app _ x) :=
  rfl

/-- A composite over the projection of a cylinder has the same values at edges with the same
projection. -/
theorem app_congr_of_comp_eq_fst {A B B' : SSet.{u + 1}}
    {f : A ⊗ (Δ[1] : SSet.{u + 1}) ⟶ B} {p : B ⟶ B'} {g : A ⟶ B'} (h : f ≫ p = fst _ _ ≫ g)
    (i j : A ⟶ A ⊗ (Δ[1] : SSet.{u + 1})) (hij : i ≫ fst _ _ = j ≫ fst _ _) {x : A _⦋1⦌} :
    p.app _ ((i ≫ f).app _ x) = p.app _ ((j ≫ f).app _ x) := by
  change ((i ≫ f) ≫ p).app _ x = ((j ≫ f) ≫ p).app _ x
  rw [Category.assoc, h, ← Category.assoc, hij, Category.assoc, ← h, ← Category.assoc]

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- The chains of the dg points. -/
abbrev dgPointChains :
    dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ) ⟶ nerve (HeckeChain χ hχ) :=
  pullback.fst _ _ ≫ globalAutomorphicPoints.toChains χ hχ

/-- The base of the chains of dg points is their operations and algebras. -/
theorem nerveMap_dgPointChains {n : ℕ}
    (d : (dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)) _⦋n⦌) :
    (nerveMap (HeckeChain.toBase χ hχ)).app _ ((dgPointChains χ hχ).app _ d) =
      (reducedHeckeChains (k := k)).app _ ((globalOperations χ hχ).app _ d,
        (toAnimated k).app _
          ((pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _ d)) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := reducedHeckeChains (k := k)) (g := nerveMap (HeckeChain.toBase χ hχ))) _)
      _).symm.trans (congrArg ((reducedHeckeChains (k := k)).app _) (Prod.ext rfl ?_))
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := globalAutomorphicPoints.toAlgebras χ hχ) (g := toAnimated k)) _) d

/-- Over a degenerate edge of operations and algebras the chains lie over a degenerate edge. -/
theorem exists_σ_eq_mk₁_map {d : (dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)) _⦋1⦌}
    {r : (nerve HeckeOperation.{u}) _⦋0⦌} {R : (DGAlgebra k) _⦋0⦌}
    (hω : (globalOperations χ hχ).app _ d = (nerve HeckeOperation.{u}).σ 0 r)
    (hβ : (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _ d =
      (DGAlgebra k).σ 0 R)
    {a b : HeckeChain χ hχ} {f : a ⟶ b}
    (hf : (dgPointChains χ hχ).app _ d = ComposableArrows.mk₁ f) :
    ∃ x, ComposableArrows.mk₁ ((HeckeChain.toBase χ hχ).map f) =
      (nerve (HeckeOperationWithAlgebra k)).σ 0 x := by
  have h := nerveMap_dgPointChains χ hχ d
  rw [hω, hβ, hf, σ_naturality_apply] at h
  refine ⟨(reducedHeckeChains (k := k)).app _ (r, (toAnimated k).app _ R),
    Eq.trans ?_ (h.trans (σ_naturality_apply (reducedHeckeChains (k := k)) 0
      (r, (toAnimated k).app _ R)))⟩
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The chains at an end of an edge over an operation lie over this operation. -/
theorem toBase_obj_fst {d : (dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)) _⦋1⦌}
    {ρ : HeckeOperation.{u}}
    (hω : (globalOperations χ hχ).app _ d =
      (nerve HeckeOperation.{u}).σ 0 (nerveEquiv.symm ρ))
    {a b : HeckeChain χ hχ} {f : a ⟶ b}
    (hf : (dgPointChains χ hχ).app _ d = ComposableArrows.mk₁ f) :
    ((HeckeChain.toBase χ hχ).obj a).1 = ρ := by
  have h := congrArg (fun t : ComposableArrows (HeckeOperationWithAlgebra k) 1 => (t.obj 0).1)
    (nerveMap_dgPointChains χ hχ d)
  rw [hω, hf] at h
  exact h

/-- A loop changing signs is constant on operations and algebras, with the change of all signs of
a chain on the curve as chains. -/
theorem exists_dgPointChains_eq_curveSign
    {d : (dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)) _⦋1⦌}
    (h : IsGlobalNegationLoop χ hχ d) :
    (∃ R, (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _ d =
        (DGAlgebra k).σ 0 R) ∧
      ∃ A : RootedGlobalChain.{u, u + 1} L, (dgPointChains χ hχ).app _ d =
        ComposableArrows.mk₁ ((Hecke.curveSign χ hχ).app (Collage.left A)) := by
  obtain ⟨-, hR, A, f, hf, hc⟩ := h
  obtain rfl := Hecke.eq_curveNeg_of_isNegation hf
  exact ⟨⟨_, hR⟩, A, hc⟩

/-- An edge constant on operations and algebras whose chains change all signs on the curve is a
loop changing signs. -/
theorem isGlobalNegationLoop_of_chains
    {d : (dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)) _⦋1⦌}
    {r : (nerve HeckeOperation.{u}) _⦋0⦌} {R : (DGAlgebra k) _⦋0⦌}
    (hω : (globalOperations χ hχ).app _ d = (nerve HeckeOperation.{u}).σ 0 r)
    (hβ : (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _ d =
      (DGAlgebra k).σ 0 R)
    {A : RootedGlobalChain.{u, u + 1} L}
    (hc : (dgPointChains χ hχ).app _ d =
      ComposableArrows.mk₁ ((Hecke.curveSign χ hχ).app (Collage.left A))) :
    IsGlobalNegationLoop χ hχ d := by
  have hz : (globalAutomorphicPoints χ hχ).hom.app _
      ((pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _ d) =
        (nerve HeckeOperation.{u} ⊗ animatedAlgebras k).σ 0 (r, (toAnimated k).app _ R) := by
    refine Prod.ext hω ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := globalAutomorphicPoints.toAlgebras χ hχ) (g := toAnimated k)) _) d).trans ?_
    exact (congrArg ((toAnimated k).app _) hβ).trans (σ_naturality_apply (toAnimated k) 0 R)
  refine ⟨?_, ?_, A, Hecke.curveNeg A, Hecke.isNegation_curveNeg A, hc⟩
  · exact hz.trans (congrArg _ ((congrArg _ hz).trans
      (δ_comp_σ_succ_apply (i := (0 : Fin 1)) _)).symm)
  · exact hβ.trans (congrArg _ ((congrArg _ hβ).trans
      (δ_comp_σ_succ_apply (i := (0 : Fin 1)) _)).symm)

/-- An edge over one operation has its degenerate edge as operations. -/
theorem globalOperations_operationPoints {ρ : HeckeOperation.{u}}
    (e : (operationPoints (globalOperations χ hχ) ρ) _⦋1⦌) :
    (globalOperations χ hχ).app _ ((pullback.snd _ _ :
        operationPoints (globalOperations χ hχ) ρ ⟶ _).app _ e) =
      (nerve HeckeOperation.{u}).σ 0 (nerveEquiv.symm ρ) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app
    (operationPoints_snd_comp (globalOperations χ hχ) ρ) _) e).trans
      (const_app_one_eq_σ _ _)

/-- Its ends agree when it changes signs. -/
theorem δ_eq_of_isGlobalNegationLoop {ρ : HeckeOperation.{u}}
    {e : (operationPoints (globalOperations χ hχ) ρ) _⦋1⦌}
    (he : IsGlobalNegationLoop χ hχ ((pullback.snd _ _ :
      operationPoints (globalOperations χ hχ) ρ ⟶ _).app _ e)) :
    (operationPoints (globalOperations χ hχ) ρ).δ 0 e =
      (operationPoints (globalOperations χ hχ) ρ).δ 1 e := by
  refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) 
    (stdSimplex.objEquiv.injective (Subsingleton.elim _ _)) ?_
  exact (δ_naturality_apply _ 0 e).trans
    ((LanglandsSpectral.IsGlobalNegationLoop.ends_eq χ hχ he).trans
      (δ_naturality_apply _ 1 e).symm)

/-- The output of the operation of a loop changing signs is the module. -/
theorem root_eq_modulePosition_of_isGlobalNegationLoop {ρ : HeckeOperation.{u}}
    {e : (operationPoints (globalOperations χ hχ) ρ) _⦋1⦌}
    (he : IsGlobalNegationLoop χ hχ ((pullback.snd _ _ :
      operationPoints (globalOperations χ hχ) ρ ⟶ _).app _ e)) :
    ρ.root = ModuleOperation.modulePosition ρ.tgt := by
  obtain ⟨-, A, hA⟩ := exists_dgPointChains_eq_curveSign χ hχ he
  obtain rfl := toBase_obj_fst χ hχ (globalOperations_operationPoints χ hχ e) hA
  rfl

/-- A loop changing signs is determined by its start and its operations. -/
theorem eq_of_isGlobalNegationLoop {ρ : HeckeOperation.{u}}
    {e e' : (operationPoints (globalOperations χ hχ) ρ) _⦋1⦌}
    (he : IsGlobalNegationLoop χ hχ ((pullback.snd _ _ :
      operationPoints (globalOperations χ hχ) ρ ⟶ _).app _ e))
    (he' : IsGlobalNegationLoop χ hχ ((pullback.snd _ _ :
      operationPoints (globalOperations χ hχ) ρ ⟶ _).app _ e'))
    (h : (operationPoints (globalOperations χ hχ) ρ).δ 1 e =
      (operationPoints (globalOperations χ hχ) ρ).δ 1 e') : e = e' := by
  obtain ⟨⟨R, hR⟩, A, hA⟩ := exists_dgPointChains_eq_curveSign χ hχ he
  obtain ⟨⟨R', hR'⟩, A', hA'⟩ := exists_dgPointChains_eq_curveSign χ hχ he'
  have hδ := congrArg ((pullback.snd _ _ :
    operationPoints (globalOperations χ hχ) ρ ⟶ _).app _) h
  simp only [δ_naturality_apply] at hδ
  have hc := congrArg ((dgPointChains χ hχ).app _) hδ
  rw [δ_naturality_apply, δ_naturality_apply, hA, hA'] at hc
  obtain rfl : A = A' := by
    have hL : (Collage.left A : HeckeChain χ hχ) = Collage.left A' :=
      congrArg (fun t : ComposableArrows (HeckeChain χ hχ) 0 => t.obj 0) hc
    injection hL
  have hr := congrArg
    ((pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _) hδ
  rw [δ_naturality_apply, δ_naturality_apply, hR, hR'] at hr
  obtain rfl : R = R' := (δ_comp_σ_succ_apply (i := (0 : Fin 1)) R).symm.trans
    (hr.trans (δ_comp_σ_succ_apply (i := (0 : Fin 1)) R'))
  refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) 
    (stdSimplex.objEquiv.injective (Subsingleton.elim _ _)) ?_
  refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_
    (hR.trans hR'.symm)
  refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ (hA.trans hA'.symm)
  refine Prod.ext ((globalOperations_operationPoints χ hχ e).trans
    (globalOperations_operationPoints χ hχ e').symm) ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := globalAutomorphicPoints.toAlgebras χ hχ) (g := toAnimated k)) _) _).trans ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := globalAutomorphicPoints.toAlgebras χ hχ) (g := toAnimated k)) _) _).symm
  exact congrArg ((toAnimated k).app _) (hR.trans hR'.symm)

section Transport

variable (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {K : SSet.{u + 1}}
  (P : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ))
  {e : K _⦋1⦌}

include hG in
/-- **The end of a path from a loop changing signs is one**, when it is constant on the base and
its operation has the module as output. -/
theorem isGlobalNegationLoop_end (he : K.δ 0 e = K.δ 1 e)
    (h₀ : IsGlobalNegationLoop χ hχ ((ι₀ ≫ P).app _ e))
    {ρ : HeckeOperation.{u}} (hρ : ρ.root = ModuleOperation.modulePosition ρ.tgt)
    (hω : (globalOperations χ hχ).app _ ((ι₁ ≫ P).app _ e) =
      (nerve HeckeOperation.{u}).σ 0 (nerveEquiv.symm ρ))
    {R : (DGAlgebra k) _⦋0⦌}
    (hβ : (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _
      ((ι₁ ≫ P).app _ e) = (DGAlgebra k).σ 0 R) :
    IsGlobalNegationLoop χ hχ ((ι₁ ≫ P).app _ e) := by
  obtain ⟨-, A, hA⟩ := exists_dgPointChains_eq_curveSign χ hχ h₀
  obtain ⟨x, y, a, φ, d, ha, hd, -, hcomm⟩ := exists_conjugation (P ≫ dgPointChains χ hχ) he
  have hA' : ComposableArrows.mk₁ a =
      ComposableArrows.mk₁ ((Hecke.curveSign χ hχ).app (Collage.left A)) := ha.symm.trans hA
  obtain rfl : x = Collage.left A :=
    congrArg (fun t : ComposableArrows (HeckeChain χ hχ) 1 => t.obj 0) hA'
  obtain rfl := eq_of_mk₁_eq hA'
  obtain ⟨_, hx⟩ := exists_σ_eq_mk₁_map χ hχ hω hβ hd
  have hd' := eq_app_of_app_comp_eq hG (Hecke.curveSign χ hχ) (Hecke.toBase_map_curveSign χ hχ) φ
    (eq_id_of_mk₁_eq_σ hx) hcomm
  obtain ⟨B, rfl⟩ : ∃ B, y = Collage.left B := exists_eq_left χ hχ y (by
    obtain rfl := toBase_obj_fst χ hχ hω hd
    exact hρ)
  exact isGlobalNegationLoop_of_chains χ hχ hω hβ
    (hd.trans (congrArg ComposableArrows.mk₁ hd'))

include hG in
/-- **The start of a path to a loop changing signs is one**, when the path is constant on the
base. -/
theorem isGlobalNegationLoop_start (he : K.δ 0 e = K.δ 1 e)
    (h₁ : IsGlobalNegationLoop χ hχ ((ι₁ ≫ P).app _ e))
    {ρ : HeckeOperation.{u}} (hω : P ≫ globalOperations χ hχ = SSet.const (nerveEquiv.symm ρ))
    {g : K ⟶ DGAlgebra k}
    (hβ : P ≫ pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k) =
      fst _ _ ≫ g) :
    IsGlobalNegationLoop χ hχ ((ι₀ ≫ P).app _ e) := by
  have hω' : ∀ s, (globalOperations χ hχ).app _ (P.app _ s) =
      (nerve HeckeOperation.{u}).σ 0 (nerveEquiv.symm ρ) := fun s =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app hω (op ⦋1⦌)) s).trans
      (const_app_one_eq_σ _ _)
  have hβ' : ∀ (t : K _⦋1⦌) (v : (Δ[1] : SSet.{u + 1}) _⦋1⦌),
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _
        (P.app _ (t, v)) = g.app _ t :=
    fun t v => ConcreteCategory.congr_hom (NatTrans.congr_app hβ (op ⦋1⦌))
      ((t, v) : (K ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌)
  obtain ⟨⟨R, hR⟩, A, hA⟩ := exists_dgPointChains_eq_curveSign χ hχ h₁
  obtain ⟨x, y, a, φ, d, ha, hd, hφ, hcomm⟩ := exists_conjugation (P ≫ dgPointChains χ hχ) he
  have hA' : ComposableArrows.mk₁ d =
      ComposableArrows.mk₁ ((Hecke.curveSign χ hχ).app (Collage.left A)) := hd.symm.trans hA
  obtain rfl : y = Collage.left A :=
    congrArg (fun t : ComposableArrows (HeckeChain χ hχ) 1 => t.obj 0) hA'
  obtain rfl := eq_of_mk₁_eq hA'
  obtain ⟨_, hx⟩ := exists_σ_eq_mk₁_map χ hχ (hω' _)
    ((hβ' _ _).trans (σ_naturality_apply g 0 _)) hφ
  have := isIso_of_mk₁_eq_σ hx
  have := isIso_of_leftFibrations hG φ
  have ha' : a = (Hecke.curveSign χ hχ).app x :=
    (cancel_mono φ).1 (hcomm.trans ((Hecke.curveSign χ hχ).naturality φ))
  rcases x with B | B
  · refine isGlobalNegationLoop_of_chains χ hχ (hω' _) (R := R) ?_
      (ha.trans (congrArg ComposableArrows.mk₁ ha'))
    exact (hβ' _ _).trans ((hβ' e _).symm.trans hR)
  · exact PEmpty.elim φ

include hG in
/-- **A path over the base joins loops changing signs to such loops only.** -/
theorem isGlobalNegationLoop_iff_of_homotopy {ρ : HeckeOperation.{u}}
    (H : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ operationPoints (globalOperations χ hχ) ρ)
    {g : K ⟶ DGAlgebra k}
    (hH : H ≫ operationPoints.base (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) ρ = fst _ _ ≫ g)
    (he : K.δ 0 e = K.δ 1 e) :
    IsGlobalNegationLoop χ hχ ((pullback.snd _ _ :
        operationPoints (globalOperations χ hχ) ρ ⟶ _).app _ ((ι₀ ≫ H).app _ e)) ↔
      IsGlobalNegationLoop χ hχ ((pullback.snd _ _ :
        operationPoints (globalOperations χ hχ) ρ ⟶ _).app _ ((ι₁ ≫ H).app _ e)) := by
  have hω : (H ≫ pullback.snd _ _) ≫ globalOperations χ hχ =
      SSet.const (nerveEquiv.symm ρ) :=
    (Category.assoc _ _ _).trans ((H ≫= operationPoints_snd_comp (globalOperations χ hχ) ρ).trans
      (SSet.comp_const _ _))
  have hβ := (Category.assoc _ _ _).trans hH
  have key : ∀ i : K ⟶ K ⊗ (Δ[1] : SSet.{u + 1}),
      IsGlobalNegationLoop χ hχ ((i ≫ H ≫ pullback.snd _ _).app _ e) ↔
        IsGlobalNegationLoop χ hχ ((pullback.snd _ _ :
          operationPoints (globalOperations χ hχ) ρ ⟶ _).app _ ((i ≫ H).app _ e)) := fun i =>
    iff_of_eq (congrArg (IsGlobalNegationLoop χ hχ) (app_comp_comp i H _ e))
  refine (key ι₀).symm.trans (Iff.trans ⟨fun h₀ => ?_, fun h₁ =>
    isGlobalNegationLoop_start χ hχ hG (H ≫ pullback.snd _ _) he h₁ hω hβ⟩ (key ι₁))
  obtain ⟨⟨R, hR⟩, -⟩ := exists_dgPointChains_eq_curveSign χ hχ h₀
  refine isGlobalNegationLoop_end χ hχ hG (H ≫ pullback.snd _ _) he h₀
    (root_eq_modulePosition_of_isGlobalNegationLoop χ hχ h₀)
    ((congrArg ((globalOperations χ hχ).app _) (app_comp_comp ι₁ H _ e)).trans
      (globalOperations_operationPoints χ hχ _)) (R := R) ?_
  exact (app_congr_of_comp_eq_fst hβ ι₁ ι₀ ((SSet.ι₁_fst K).trans (SSet.ι₀_fst K).symm)).trans hR

end Transport

section Maps

variable {a b c : HeckeOperation.{u}}

/-- A map of the points at operations sends the loops changing signs to such loops. -/
def KeepsNegationLoops
    (T : operationPoints (globalOperations χ hχ) a ⟶ operationPoints (globalOperations χ hχ) b) :
    Prop :=
  ∀ e, IsGlobalNegationLoop χ hχ ((pullback.snd _ _ :
      operationPoints (globalOperations χ hχ) a ⟶ _).app _ e) →
    IsGlobalNegationLoop χ hχ ((pullback.snd _ _ :
      operationPoints (globalOperations χ hχ) b ⟶ _).app _ (T.app _ e))

variable {χ hχ}

/-- Composites keep the loops. -/
theorem KeepsNegationLoops.comp
    {T : operationPoints (globalOperations χ hχ) a ⟶ operationPoints (globalOperations χ hχ) b}
    {S : operationPoints (globalOperations χ hχ) b ⟶ operationPoints (globalOperations χ hχ) c}
    (hT : KeepsNegationLoops χ hχ T) (hS : KeepsNegationLoops χ hχ S) :
    KeepsNegationLoops χ hχ (T ≫ S) :=
  fun e he => hS _ (hT e he)

variable (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

include hG in
/-- **Pushing forward along an arrow to an operation with the module as output keeps the
loops.** -/
theorem keepsNegationLoops_of_arrowPushforward
    (hb : b.root = ModuleOperation.modulePosition b.tgt)
    {T : operationPoints (globalOperations χ hχ) a ⟶ operationPoints (globalOperations χ hχ) b}
    {P : operationPoints (globalOperations χ hχ) a ⊗ (Δ[1] : SSet.{u + 1}) ⟶
      dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)}
    (hPβ : P ≫ pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k) =
      fst _ _ ≫ operationPoints.base (globalOperations χ hχ)
        (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) a)
    (hP₀ : ι₀ ≫ P = pullback.snd _ _) (hP₁ : ι₁ ≫ P = T ≫ pullback.snd _ _) :
    KeepsNegationLoops χ hχ T := by
  intro e he
  obtain ⟨⟨R, hR⟩, -⟩ := exists_dgPointChains_eq_curveSign χ hχ he
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hP₁ (op ⦋1⦌)) e
  have h₀ := ConcreteCategory.congr_hom (NatTrans.congr_app hP₀ (op ⦋1⦌)) e
  refine h₁ ▸ isGlobalNegationLoop_end χ hχ hG P (δ_eq_of_isGlobalNegationLoop χ hχ he)
    (h₀.symm ▸ he) hb ((congrArg _ h₁).trans (globalOperations_operationPoints χ hχ _)) (R := R) ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hPβ (op ⦋1⦌)) (ι₁.app _ e)).trans hR

include hG in
/-- **Maps joined by a homotopy over the base keep the loops together.** -/
theorem keepsNegationLoops_iff_of_homotopy
    (H : operationPoints (globalOperations χ hχ) a ⊗ (Δ[1] : SSet.{u + 1}) ⟶
      operationPoints (globalOperations χ hχ) b)
    {g : operationPoints (globalOperations χ hχ) a ⟶ DGAlgebra k}
    (hH : H ≫ operationPoints.base (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) b = fst _ _ ≫ g) :
    KeepsNegationLoops χ hχ (ι₀ ≫ H) ↔ KeepsNegationLoops χ hχ (ι₁ ≫ H) :=
  forall_congr' fun _ => imp_congr_right fun he =>
    isGlobalNegationLoop_iff_of_homotopy χ hχ hG H hH (δ_eq_of_isGlobalNegationLoop χ hχ he)

include hG in
/-- **Maps equivalent over the base keep the loops together.** -/
theorem keepsNegationLoops_iff_of_equivalentOver
    {T T' : operationPoints (globalOperations χ hχ) a ⟶ operationPoints (globalOperations χ hχ) b}
    (h : AreNaturallyEquivalentOver (operationPoints.base (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) b) T T') :
    KeepsNegationLoops χ hχ T ↔ KeepsNegationLoops χ hχ T' := by
  obtain ⟨-, H, h₀, h₁, hH, -⟩ := h
  subst h₀ h₁
  exact keepsNegationLoops_iff_of_homotopy hG H hH

include hG in
/-- **An inverse over the base of a map that keeps the loops keeps them.** -/
theorem KeepsNegationLoops.of_inverse (ha : a.root = ModuleOperation.modulePosition a.tgt)
    {T : operationPoints (globalOperations χ hχ) a ⟶ operationPoints (globalOperations χ hχ) b}
    {S : operationPoints (globalOperations χ hχ) b ⟶ operationPoints (globalOperations χ hχ) a}
    (hT : KeepsNegationLoops χ hχ T)
    (h₁ : AreNaturallyEquivalentOver (operationPoints.base (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) a) (𝟙 _) (T ≫ S))
    (h₂ : AreNaturallyEquivalentOver (operationPoints.base (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) b) (S ≫ T) (𝟙 _)) :
    KeepsNegationLoops χ hχ S := by
  obtain ⟨-, H₁, hs₁, he₁, hH₁, -⟩ := h₁
  obtain ⟨-, H₂, hs₂, he₂, hH₂, -⟩ := h₂
  intro e he
  have hδ := δ_eq_of_isGlobalNegationLoop χ hχ he
  have hTe : IsGlobalNegationLoop χ hχ ((pullback.snd _ _ :
      operationPoints (globalOperations χ hχ) b ⟶ _).app _ (T.app _ (S.app _ e))) := by
    have := (isGlobalNegationLoop_iff_of_homotopy χ hχ hG H₂ hH₂ hδ).2 (by rw [he₂]; exact he)
    rw [hs₂] at this
    exact this
  have hδ' : (operationPoints (globalOperations χ hχ) a).δ 0 (S.app _ e) =
      (operationPoints (globalOperations χ hχ) a).δ 1 (S.app _ e) :=
    (δ_naturality_apply S 0 e).symm.trans ((congrArg _ hδ).trans (δ_naturality_apply S 1 e))
  let v := (operationPoints (globalOperations χ hχ) a).δ 1 (S.app _ e)
  obtain ⟨A, hA⟩ : ∃ A : RootedGlobalChain.{u, u + 1} L, (dgPointChains χ hχ).app _
      ((pullback.snd _ _ : operationPoints (globalOperations χ hχ) a ⟶ _).app _ v) =
        ComposableArrows.mk₀ (Collage.left A : HeckeChain χ hχ) := by
    obtain ⟨x, hx⟩ := ComposableArrows.mk₀_surjective ((dgPointChains χ hχ).app _
      ((pullback.snd _ _ : operationPoints (globalOperations χ hχ) a ⟶ _).app _ v))
    have h := congrArg (fun t : ComposableArrows (HeckeOperationWithAlgebra k) 0 => (t.obj 0).1)
      (nerveMap_dgPointChains χ hχ
        ((pullback.snd _ _ : operationPoints (globalOperations χ hχ) a ⟶ _).app _ v))
    have hv := congrArg (fun t : ComposableArrows HeckeOperation.{u} 0 => t.obj 0)
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (operationPoints_snd_comp (globalOperations χ hχ) a) _) v)
    obtain rfl : ((HeckeChain.toBase χ hχ).obj x).1 = a :=
      ((congrArg (fun t : ComposableArrows (HeckeChain χ hχ) 0 =>
        ((HeckeChain.toBase χ hχ).obj (t.obj 0)).1) hx).symm.trans h).trans hv
    obtain ⟨A, rfl⟩ := exists_eq_left χ hχ x ha
    exact ⟨A, hx⟩
  obtain ⟨d, hd, hdv, hdω⟩ := exists_isGlobalNegationLoop χ hχ _ A hA
  obtain ⟨s, -, hs⟩ := exists_app_of_isPullback
    (IsPullback.of_hasPullback (SSet.const (nerveEquiv.symm a) :
      Δ[0] ⟶ nerve HeckeOperation.{u}) (globalOperations χ hχ))
    ((Δ[0] : SSet.{u + 1}).σ 0 (stdSimplex.obj₀Equiv.symm 0)) d (by
      refine (const_app_one_eq_σ _ _).trans (Eq.symm (hdω.trans (congrArg _ ?_)))
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (operationPoints_snd_comp (globalOperations χ hχ) a) _) v).trans
          (InfinityCat.const_app_zero _ _))
  rw [← hs] at hd hdv
  have hsv : (operationPoints (globalOperations χ hχ) a).δ 1 s = v :=
    app_ext_of_isPullback (IsPullback.of_hasPullback _ _) 
    (stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
      ((δ_naturality_apply _ 1 s).trans hdv)
  have hTs : T.app _ s = T.app _ (S.app _ e) :=
    eq_of_isGlobalNegationLoop χ hχ (hT s hd) hTe ((δ_naturality_apply T 1 s).symm.trans
      ((congrArg _ hsv).trans (δ_naturality_apply T 1 _)))
  have := (isGlobalNegationLoop_iff_of_homotopy χ hχ hG H₁ hH₁
    (δ_eq_of_isGlobalNegationLoop χ hχ hd)).1 (by rw [hs₁]; exact hd)
  rw [he₁, NatTrans.comp_app, ConcreteCategory.comp_apply, hTs] at this
  have h₀ := (isGlobalNegationLoop_iff_of_homotopy χ hχ hG H₁ hH₁ hδ').2
    (by rw [he₁, NatTrans.comp_app, ConcreteCategory.comp_apply]; exact this)
  rw [hs₁] at h₀
  exact h₀

end Maps

end LanglandsTheory

end
