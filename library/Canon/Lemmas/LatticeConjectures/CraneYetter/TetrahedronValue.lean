/-
The factor of a tetrahedron of a triangulation between two states.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.StageNets
import Canon.Lemmas.LatticeConjectures.CraneYetter.TetrahedronEntry

/-!
# The factor of a tetrahedron between two states

For a gluing of a triangulation the faces of a tetrahedron are its four triangles and the coupon
of a state is its index there, so the factor of a tetrahedron in a network between two states is
the oriented value of the quantum trace of its two vertices, read on the triangles.

## Main results

* `LatticeConjectures.DualCellulation.tetEntry_eq_orientedValue`.
-/

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex TriangulationB CombinatorialMapB

namespace LatticeConjectures.DualCellulation

open FusionTheory Modular Gluing CraneYetter Skein.Splittings

universe u v w w'

noncomputable section

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

namespace Gluing

variable {Tet : Type u} {Tri : Type v} {Q : Type w} (G : Gluing Tet Tri Q) [Fintype Tet]
  [DecidableEq Tet] {X : Tet ⊕ Tri → T.Obj}

/-- The factor of a tetrahedron with its faces and its two coupons named. -/
theorem tetEntry_eq_qtrace_of_face (K : BundleKernels G.dualMap G.dualBranching X)
    (p p' : Σ l, G.Coupons T l) (σ : Tet) (f : Fin 4 → Tri) (hf : G.face σ = f)
    (c : splitIndex T (p.1 (f 3)) (p.1 (f 1)) (p.1 (f 2)) (p.1 (f 0)))
    (c' : splitIndex T (p'.1 (f 3)) (p'.1 (f 1)) (p'.1 (f 2)) (p'.1 (f 0)))
    (hc : (⟨_, _, _, _, p.2 σ⟩ : Σ a b c d, splitIndex T a b c d) = ⟨_, _, _, _, c⟩)
    (hc' : (⟨_, _, _, _, p'.2 σ⟩ : Σ a b c d, splitIndex T a b c d) = ⟨_, _, _, _, c'⟩)
    (A : ∀ s, SplitFamily (X (.inl σ)) (X (.inr (G.face σ (statePair (G.pos σ) s).1)))
      (X (.inr (G.face σ (statePair (G.pos σ) s).2))))
    (hK : ∀ s, G.vertexKernel K σ s = bif s then (A s).kernel else (A s).mirror.kernel)
    {Z : T.Obj} {P : Fin 4 → T.Obj} {e₀ : X (.inl σ) ≅ Z} (he₀ : IsUnitaryIso e₀)
    {e : ∀ i, X (.inr (f i)) ≅ P i} (he : ∀ i, IsUnitaryIso (e i))
    (N : ∀ b, Z ⊗ (simpleObj T (p.1 (f (sidePair b).1)) ⊗
          simpleObj T (p.1 (f (sidePair b).2))) ⟶
        (P (sidePair b).1 ⊗ simpleObj T (p.1 (f (sidePair b).1))) ⊗
          (P (sidePair b).2 ⊗ simpleObj T (p.1 (f (sidePair b).2))))
    (hN : ∀ s, (A s).app (simpleObj T (p.1 (f (statePair (G.pos σ) s).1)))
          (simpleObj T (p.1 (f (statePair (G.pos σ) s).2))) ≫
        (((eqToIso (congrArg (fun t => X (.inr t)) (congrFun hf _)) ≪≫
            e (statePair (G.pos σ) s).1).hom ▷ _) ⊗ₘ
          ((eqToIso (congrArg (fun t => X (.inr t)) (congrFun hf _)) ≪≫
            e (statePair (G.pos σ) s).2).hom ▷ _)) =
      e₀.hom ▷ _ ≫ N (G.pos σ ^^ s))
    (J : ∀ t, Junction T (X (.inr t)))
    (x : ∀ i, (X (.inr (f i)) ⊗ simpleObj T (p.1 (f i))).carrier (p'.1 (f i)))
    (hJ : ∀ i, J (f i) = ⟨p'.1 (f i), p.1 (f i), x i⟩) :
    G.tetEntry K p p' σ J =
      (T.qdim c'.1 : ℂ)⁻¹ *
        (let z := qtrace
          (((component (x 3) ≫ (e 3).hom ▷ _) ⊗ₘ (component (x 1) ≫ (e 1).hom ▷ _)) ≫
            adjointHom (N true) ≫ Z ◁ theoryCoupon c ≫ N false ≫
            (((e 2).inv ▷ _ ≫ coordinate (x 2)) ⊗ₘ ((e 0).inv ▷ _ ≫ coordinate (x 0))) ≫
            theoryCouponDual c')
        if G.pos σ then z else star z) := by
  subst hf
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at hc hc'
  subst hc hc'
  refine G.tetEntry_eq_qtrace K p p' σ A hK he₀ he N (fun s => ?_) J x hJ
  simpa only [eqToIso_refl, Iso.refl_trans] using hN s

end Gluing

variable {Y : Type w'} [TopologicalSpace Y] {τ : TriangulationB Y}
  {G : Gluing (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)
    τ.complex.toPreAbstractSimplicialComplex.OrdTriangle
    τ.complex.toPreAbstractSimplicialComplex.OrdEdge}
  [Fintype (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)]
  [DecidableEq (ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)]
  [Fintype τ.complex.toPreAbstractSimplicialComplex.OrdTriangle]
  [DecidableEq τ.complex.toPreAbstractSimplicialComplex.OrdTriangle]
  {o : τ.Orientation 3}

omit [Fintype τ.complex.toPreAbstractSimplicialComplex.OrdTriangle]
  [DecidableEq τ.complex.toPreAbstractSimplicialComplex.OrdTriangle] in
/-- **The factor of a tetrahedron between two states** is the oriented value of the quantum trace
of its two vertices at the coupons of the states. -/
theorem tetEntry_eq_orientedValue
    (hG : ∀ σ, G.face σ = ![σ.down.face0, σ.down.face1, σ.down.face2, σ.down.face3])
    {X : ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron ⊕
      τ.complex.toPreAbstractSimplicialComplex.OrdTriangle → T.Obj}
    (K : BundleKernels G.dualMap G.dualBranching X)
    (γ β : CraneYetter.State τ (splitIndex T))
    (σ : ULift.{u} τ.complex.toPreAbstractSimplicialComplex.OrdTetrahedron)
    (hpos : G.pos σ = true ↔ o.sign (τ.ordTetrahedronEquiv σ.down) = 1)
    (A : ∀ s, SplitFamily (X (.inl σ)) (X (.inr (G.face σ (statePair (G.pos σ) s).1)))
      (X (.inr (G.face σ (statePair (G.pos σ) s).2))))
    (hK : ∀ s, G.vertexKernel K σ s = bif s then (A s).kernel else (A s).mirror.kernel)
    {Z : T.Obj} {P : Fin 4 → T.Obj} {e₀ : X (.inl σ) ≅ Z} (he₀ : IsUnitaryIso e₀)
    {e : ∀ i, X (.inr (![σ.down.face0, σ.down.face1, σ.down.face2, σ.down.face3] i)) ≅ P i}
    (he : ∀ i, IsUnitaryIso (e i))
    (N : ∀ b, Z ⊗ (simpleObj T (γ.1 (![σ.down.face0, σ.down.face1, σ.down.face2, σ.down.face3]
          (sidePair b).1)) ⊗ simpleObj T (γ.1 (![σ.down.face0, σ.down.face1, σ.down.face2,
            σ.down.face3] (sidePair b).2))) ⟶
        (P (sidePair b).1 ⊗ simpleObj T (γ.1 (![σ.down.face0, σ.down.face1, σ.down.face2,
            σ.down.face3] (sidePair b).1))) ⊗
          (P (sidePair b).2 ⊗ simpleObj T (γ.1 (![σ.down.face0, σ.down.face1, σ.down.face2,
            σ.down.face3] (sidePair b).2))))
    (hN : ∀ s, (A s).app
          (simpleObj T (γ.1 (![σ.down.face0, σ.down.face1, σ.down.face2, σ.down.face3]
            (statePair (G.pos σ) s).1)))
          (simpleObj T (γ.1 (![σ.down.face0, σ.down.face1, σ.down.face2, σ.down.face3]
            (statePair (G.pos σ) s).2))) ≫
        (((eqToIso (congrArg (fun t => X (.inr t)) (congrFun (hG σ) _)) ≪≫
            e (statePair (G.pos σ) s).1).hom ▷ _) ⊗ₘ
          ((eqToIso (congrArg (fun t => X (.inr t)) (congrFun (hG σ) _)) ≪≫
            e (statePair (G.pos σ) s).2).hom ▷ _)) =
      e₀.hom ▷ _ ≫ N (G.pos σ ^^ s))
    (J : ∀ t, Junction T (X (.inr t)))
    (x₃ : (X (.inr σ.down.face3) ⊗ simpleObj T (γ.1 σ.down.face3)).carrier (β.1 σ.down.face3))
    (x₁ : (X (.inr σ.down.face1) ⊗ simpleObj T (γ.1 σ.down.face1)).carrier (β.1 σ.down.face1))
    (x₂ : (X (.inr σ.down.face2) ⊗ simpleObj T (γ.1 σ.down.face2)).carrier (β.1 σ.down.face2))
    (x₀ : (X (.inr σ.down.face0) ⊗ simpleObj T (γ.1 σ.down.face0)).carrier (β.1 σ.down.face0))
    (h₃ : J σ.down.face3 = ⟨_, _, x₃⟩) (h₁ : J σ.down.face1 = ⟨_, _, x₁⟩)
    (h₂ : J σ.down.face2 = ⟨_, _, x₂⟩) (h₀ : J σ.down.face0 = ⟨_, _, x₀⟩) :
    G.tetEntry K (stateCoupons T G hG γ) (stateCoupons T G hG β) σ J =
      orientedValue o β σ.down (qtrace
        (((component x₃ ≫ (e 3).hom ▷ _) ⊗ₘ (component x₁ ≫ (e 1).hom ▷ _)) ≫
          adjointHom (N true) ≫ Z ◁ theoryCoupon (γ.2 σ.down) ≫ N false ≫
          (((e 2).inv ▷ _ ≫ coordinate x₂) ⊗ₘ ((e 0).inv ▷ _ ≫ coordinate x₀)) ≫
          theoryCouponDual (β.2 σ.down))) := by
  have hp := index_stateCoupons T G hG γ σ
  have hp' := index_stateCoupons T G hG β σ
  have hl := stateCoupons_fst T G hG γ
  have hl' := stateCoupons_fst T G hG β
  generalize stateCoupons T G hG γ = p at hp hl ⊢
  generalize stateCoupons T G hG β = p' at hp' hl' ⊢
  obtain ⟨l, k⟩ := p
  obtain ⟨l', k'⟩ := p'
  subst hl hl'
  let x : ∀ i, (X (.inr (![σ.down.face0, σ.down.face1, σ.down.face2, σ.down.face3] i)) ⊗
      simpleObj T (γ.1 (![σ.down.face0, σ.down.face1, σ.down.face2, σ.down.face3] i))).carrier
        (β.1 (![σ.down.face0, σ.down.face1, σ.down.face2, σ.down.face3] i))
    | 0 => x₀
    | 1 => x₁
    | 2 => x₂
    | 3 => x₃
  have h := G.tetEntry_eq_qtrace_of_face K ⟨γ.1, k⟩ ⟨β.1, k'⟩ σ _ (hG σ) (γ.2 σ.down)
    (β.2 σ.down) hp hp' A hK he₀ he N hN J x fun i => by
      fin_cases i
      exacts [h₀, h₁, h₂, h₃]
  rw [h, orientedValue]
  by_cases hs : G.pos σ = true
  · rw [if_pos hs, if_pos (hpos.1 hs)]
    rfl
  · rw [if_neg hs, if_neg fun h => hs (hpos.2 h)]
    rfl

end

end LatticeConjectures.DualCellulation
