/-
The signature of two mapping classes of a closed surface, read on its real cohomology.
-/
import Canon.Lemmas.BordismPresentation.Signature.Wall.Middle
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.HomologyFormSignature
import Canon.Lemmas.Manifold.HomologyIntersectionForm
import Canon.Lemmas.Manifold.RealCapClass
import Canon.Lemmas.Surface.HomologyActionForm
import Canon.Lemmas.Surface.MeyerFormSignature

/-!
# Duality on a closed oriented surface

Let `b` be a symplectic basis of the first homology of a closed oriented surface `F`, and let `w`
be a fundamental cycle.  The classes dual to `b` are a basis of the real cohomology in which the
cup product has the standard matrix, and a mapping class acts on it, by the pull-back along the
inverse, with the matrix of its action on homology.

## Main results

* `FurtherNotions.PantsBundle.cupOn_isAlt`: the cup product on a closed surface is alternating.
* `FurtherNotions.PantsBundle.cupOn_nondegenerate`: it is nondegenerate.
* `FurtherNotions.PantsBundle.cupOn_map_homeoGroup`: mapping classes keep it.
* `FurtherNotions.PantsBundle.cohomologyAction_eq_of_mk_eq`: isotopic diffeomorphisms act in the same
  way.
* `FurtherNotions.PantsBundle.homologySignature_eq_meyerFormSig`: Meyer's signature of two mapping
  classes is that of their actions on the real cohomology.
-/

open AlgebraicTopology CategoryTheory Module Set
open BordismPresentation.SignatureLayer
open scoped ContDiff Manifold Matrix

noncomputable section

namespace FurtherNotions.PantsBundle

/-- Meyer's signature is the same for isometries that correspond under an isometry. -/
theorem meyerFormSig_eq_of_isometry {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] {Ω₀ : LinearMap.BilinForm ℝ V} {Ω₁ : LinearMap.BilinForm ℝ W} (S : V ≃ₗ[ℝ] W)
    (hΩ : ∀ x y, Ω₁ (S x) (S y) = Ω₀ x y) {A B : V ≃ₗ[ℝ] V} {A' B' : W ≃ₗ[ℝ] W}
    (hA : ∀ x, A' (S x) = S (A x)) (hB : ∀ x, B' (S x) = S (B x)) :
    LinearMap.BilinForm.meyerFormSig Ω₁ A' B' = LinearMap.BilinForm.meyerFormSig Ω₀ A B := by
  have hA' : ∀ x, A'.symm (S x) = S (A.symm x) := fun x => by
    rw [LinearEquiv.symm_apply_eq, hA, LinearEquiv.apply_symm_apply]
  have hmap : (LinearMap.BilinForm.meyerSpace A B).map (S.prodCongr S).toLinearMap =
      LinearMap.BilinForm.meyerSpace A' B' := by
    ext ⟨u, v⟩
    obtain ⟨x, rfl⟩ := S.surjective u
    obtain ⟨y, rfl⟩ := S.surjective v
    rw [show (S x, S y) = (S.prodCongr S) (x, y) from rfl, Submodule.mem_map_equiv,
      LinearEquiv.symm_apply_apply, LinearMap.BilinForm.mem_meyerSpace,
      LinearMap.BilinForm.mem_meyerSpace]
    simp only [LinearEquiv.prodCongr_apply, hA', hB, ← map_add, ← map_sub, S.injective.eq_iff]
  have h : QuadraticMap.Equivalent (LinearMap.BilinForm.meyerForm Ω₀ A B).toQuadraticMap
      (LinearMap.BilinForm.meyerForm Ω₁ A' B').toQuadraticMap :=
    ⟨⟨((S.prodCongr S).submoduleMap (LinearMap.BilinForm.meyerSpace A B)).trans
      (LinearEquiv.ofEq _ _ hmap), fun p => by
        simp only [LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.BilinForm.meyerForm_apply]
        show Ω₁ (S _ + S _) (S _ - B' (S _)) = _
        rw [hB, ← map_add, ← map_sub, hΩ]⟩⟩
  rw [LinearMap.BilinForm.meyerFormSig, LinearMap.BilinForm.meyerFormSig, h.sigPos_eq, h.sigNeg_eq]

section Cup

variable {X : Type} [TopologicalSpace X] {w : singularChain X (1 + 1)}
  {hw : singularChainBoundary X (1 + 1) w = 0}

/-- A coboundary takes the value zero on a cycle. -/
theorem linearCombination_eq_zero_of_mem_coboundaries (hw : singularChainBoundary X (1 + 1) w = 0)
    {θ : singularCochain X ℝ (1 + 1)} (hθ : θ ∈ singularCoboundariesB ℝ X ℝ (1 + 1)) :
    Finsupp.linearCombination ℤ θ w = 0 := by
  obtain ⟨η, rfl⟩ := mem_singularCoboundaries_succ_iff.1 hθ
  rw [linearCombination_singularCoboundary_eq (R := ℝ), hw, map_zero]

/-- **The cup product on a cycle of degree two is alternating.** -/
theorem cupOn_isAlt : (cupOn hw).IsAlt := fun u => by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq u
  have h := linearCombination_eq_zero_of_mem_coboundaries hw
    (cochainCup_sub_mem_singularCoboundaries (LinearMap.mul ℝ ℝ) φ.2 φ.2)
  have hflip : (LinearMap.mul ℝ ℝ).flip = LinearMap.mul ℝ ℝ :=
    LinearMap.ext₂ fun a b => mul_comm b a
  rw [linearCombination_sub_fun, linearCombination_zsmul_fun, hflip] at h
  have h2 : cupOn hw (Submodule.Quotient.mk φ) (Submodule.Quotient.mk φ) =
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 φ.1) w := cupOn_mk hw φ φ
  rw [h2]
  simp only [mul_one, pow_one, neg_smul, one_smul] at h
  linarith

/-- The pull-back along a map that keeps the class of the cycle keeps the cup product. -/
theorem cupOn_map (f : C(X, X))
    (hf : ∃ v, singularChainBoundary X (1 + 1 + 1) v = singularChainPush (1 + 1) f w - w)
    (u v : singularCohomologyB ℝ X ℝ 1) :
    cupOn hw (singularCohomologyB.map ℝ ℝ 1 f u) (singularCohomologyB.map ℝ ℝ 1 f v) =
      cupOn hw u v := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq u
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq v
  rw [singularCohomologyB.map_mk, singularCohomologyB.map_mk, cupOn_mk, cupOn_mk]
  have h1 := singularCochainMap_cochainCupAux (R := ℝ) (LinearMap.mul ℝ ℝ) 1 1 (1 + 1) f φ.1 ψ.1
  have h2 := linearCombination_singularCochainMap_eq (R := ℝ) (1 + 1) f
    (cochainCupAux (LinearMap.mul ℝ ℝ) 1 1 (1 + 1) φ.1 ψ.1) w
  have h3 := linearCombination_eq_of_homologous
    (cochainCup_mem_singularCocycles (LinearMap.mul ℝ ℝ) φ.2 ψ.2) hf
  exact (congrArg (fun θ => Finsupp.linearCombination ℤ θ w) h1.symm).trans (h2.trans h3)

end Cup

section Surface

variable {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) 1 F]
  {oF : Manifold.Orientation (𝓡 2) F} {w : singularChain F (1 + 1)}
  {hw : singularChainBoundary F (1 + 1) w = 0} {g : ℕ}
  {b : Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of F))}

/-- **Mapping classes of a closed surface keep the cup product.** -/
theorem cupOn_map_homeoGroup (hwF : Manifold.IsFundamentalCycle oF w)
    (f : Surface.homeoGroup oF (∅ : Set F)) (u v : singularCohomologyB ℝ F ℝ 1) :
    cupOn hw (singularCohomologyB.map ℝ ℝ 1 ((f : F ≃ₜ F) : C(F, F)) u)
      (singularCohomologyB.map ℝ ℝ 1 ((f : F ≃ₜ F) : C(F, F)) v) = cupOn hw u v :=
  cupOn_map _ (hwF.exists_boundary_eq_sub (hwF.push_homeomorphPreserves (f : F ≃ₜ F) f.2.1 hwF.1
    (Surface.isInteriorPoint_iff_of_mem_fixing f.2.2.1))) u v

/-- **Dual cocycles of a symplectic basis.**  Every class of a symplectic basis is the cap product
of the fundamental cycle with a cocycle, and the cup products of these cocycles have the values of
the intersection form. -/
theorem exists_dual_cocycles (hwF : Manifold.IsFundamentalCycle oF w)
    (hb : Surface.IsSymplecticBasis oF b) :
    ∃ α : Fin g ⊕ Fin g → singularCocyclesB ℤ F ℤ 1,
      (∀ i, Manifold.IsHomologyIntersectionForm.IsCapClass w (α i).1 (b i)) ∧
        ∀ i j, Finsupp.linearCombination ℤ
          (cochainCup (LinearMap.mul ℤ ℤ) 1 1 (α i).1 (α j).1) w = -Matrix.J (Fin g) ℤ i j := by
  obtain ⟨Q, ⟨⟨μ, hμ, hcap⟩, hval⟩, hQ⟩ := hb
  choose α hα using fun i => hcap (b i)
  obtain ⟨v, hv⟩ := hwF.exists_boundary_eq_sub hμ
  have hα' : ∀ i, Manifold.IsHomologyIntersectionForm.IsCapClass w (α i).1 (b i) := fun i =>
    Manifold.IsHomologyIntersectionForm.IsCapClass.of_sub_sub_mem (hα i) (α i).2 hμ.2.1 hwF.2.1
      (Submodule.zero_mem _) (by rw [hv, sub_zero])
  exact ⟨fun i => ⟨(α i).1, (α i).2.2⟩, hα', fun i j => by
    rw [← hQ, hval w (α i) (α j) _ _ hwF (hα' i) (hα' j)]⟩

omit [T2Space F] [CompactSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) 1 F] in
/-- A real cocycle is a cocycle over the integers. -/
theorem mem_singularCocycles_int (γ : singularCocyclesB ℝ F ℝ 1) :
    γ.1 ∈ singularCocyclesB ℤ F ℝ 1 :=
  mem_singularCocycles_iff.2 (funext fun σ => by
    have h := congrFun (mem_singularCocycles_iff.1 γ.2) σ
    simpa only [singularCoboundary_apply_eq_sum] using h)

omit [T2Space F] [CompactSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) 1 F] in
/-- The cup product of a real with an integral cocycle is the value of the first on the cap class
of the second. -/
theorem cupOn_intCast (γ a : singularCocyclesB ℝ F ℝ 1) (α : singularCocyclesB ℤ F ℤ 1)
    (ha : ∀ σ, a.1 σ = α.1 σ) {x}
    (hx : Manifold.IsHomologyIntersectionForm.IsCapClass w α.1 x) :
    cupOn hw (Submodule.Quotient.mk γ) (Submodule.Quotient.mk a) =
      singularCohomologyB.kronecker ℤ F ℝ 1
        (Submodule.Quotient.mk ⟨γ.1, mem_singularCocycles_int γ⟩) x := by
  rw [hx.eq_cycleClass, cupOn_mk, show a.1 = fun σ => ((α.1 σ : ℤ) : ℝ) from funext ha]
  exact (FurtherTheorems.GordonLitherland.linearCombination_cochainCupAux_intCast γ.1 α.1 w).trans
    (kronecker_mk_cycleClass_symm ⟨γ.1, mem_singularCocycles_int γ⟩ _
      (singularChainBoundary_capChain_eq_zero 1 1 (1 + 1) rfl α.1 α.2 w hw)).symm

/-- **The dual basis.**  The classes dual to a symplectic basis of the first homology identify the
real cohomology with the standard space, so that the cup product is the standard form, and every
class takes on the homology classes of the basis the values of its cup products. -/
theorem exists_dualEquiv (hwF : Manifold.IsFundamentalCycle oF w)
    (hb : Surface.IsSymplecticBasis oF b) :
    ∃ T : (Fin g ⊕ Fin g → ℝ) ≃ₗ[ℝ] singularCohomologyB ℝ F ℝ 1,
      (∀ x y, cupOn hw (T x) (T y) = Matrix.meyerSymplecticForm (Fin g) x y) ∧
        ∀ (γ : singularCocyclesB ℝ F ℝ 1) i, cupOn hw (Submodule.Quotient.mk γ)
          (T (Pi.single i 1)) = singularCohomologyB.kronecker ℤ F ℝ 1
            (Submodule.Quotient.mk ⟨γ.1, mem_singularCocycles_int γ⟩) (b i) := by
  obtain ⟨α, hcap, hval⟩ := exists_dual_cocycles hwF hb
  have hα : ∀ i, (α i).1 ∈ relativeCocycles ℤ F ℤ (∅ : Set F) 1 := fun i =>
    ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => (hσ (stdSimplex.vertex 0)).elim, (α i).2⟩
  let a : Fin g ⊕ Fin g → singularCocyclesB ℝ F ℝ 1 := fun i =>
    ⟨fun σ => ((α i).1 σ : ℝ),
      (FurtherTheorems.GordonLitherland.intCast_mem_relativeCocycles (hα i)).2⟩
  have haa : ∀ i j, cupOn hw (Submodule.Quotient.mk (a i)) (Submodule.Quotient.mk (a j)) =
      (-Matrix.J (Fin g) ℝ) i j := fun i j => by
    have hJ : ((-Matrix.J (Fin g) ℤ i j : ℤ) : ℝ) = (-Matrix.J (Fin g) ℝ) i j := by
      rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply]
    rw [cupOn_mk, ← hJ, ← hval]
    exact FurtherTheorems.GordonLitherland.linearCombination_cochainCupAux_intCast_intCast _ _ w
  let T : (Fin g ⊕ Fin g → ℝ) →ₗ[ℝ] singularCohomologyB ℝ F ℝ 1 :=
    Fintype.linearCombination ℝ fun i => Submodule.Quotient.mk (a i)
  have hTi : ∀ i, T (Pi.basisFun ℝ _ i) = Submodule.Quotient.mk (a i) := fun i => by
    rw [Pi.basisFun_apply]
    exact (Fintype.linearCombination_apply_single _ _ i 1).trans (one_smul ℝ _)
  have hT : ∀ x y, cupOn hw (T x) (T y) = Matrix.meyerSymplecticForm (Fin g) x y := fun x y => by
    have h : (cupOn hw).compl₁₂ T T = Matrix.meyerSymplecticForm (Fin g) :=
      LinearMap.BilinForm.ext_basis (Pi.basisFun ℝ _) fun i j => by
        rw [LinearMap.compl₁₂_apply, hTi, hTi, haa, Matrix.meyerSymplecticForm, Pi.basisFun_apply,
          Pi.basisFun_apply, Matrix.toBilin'_single]
    exact LinearMap.congr_fun₂ h x y
  have hinj : Function.Injective T := (injective_iff_map_eq_zero T).2 fun x hx =>
    Matrix.meyerSymplecticForm_nondegenerate.1 x fun y => by
      rw [← hT, hx, map_zero, LinearMap.zero_apply]
  have hspan : Submodule.span ℤ (range fun i => cycleClass ℤ (singularChainComplexB ℤ F) (0 + 1)
      ((singularChainLinearEquivFinsupp ℤ F (0 + 1)).symm
        (capChain (0 + 1) 1 (0 + 1 + 1) (α i).1 w))) = ⊤ :=
    (congrArg (fun c : Fin g ⊕ Fin g → (singularChainComplexB ℤ F).homology 1 =>
      Submodule.span ℤ (range c)) (funext fun i => (hcap i).eq_cycleClass.symm)).trans b.span_eq
  have hsurj : Function.Surjective T := fun u => by
    obtain ⟨β, rfl⟩ := singularCohomologyB.exists_mk_eq u
    obtain ⟨t, ht⟩ := FurtherTheorems.GordonLitherland.exists_sum_smul_of_span (p := 0) (q := 1)
      (S := (∅ : Set F)) (μ := w) (by rw [hw]; exact Submodule.zero_mem _) hα hspan (β := β.1)
      ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => (hσ (stdSimplex.vertex 0)).elim, β.2⟩
    let δ : singularCocyclesB ℝ F ℝ 1 := β - ∑ i, t i • a i
    have hδ : δ.1 = β.1 - ∑ i, t i • fun σ => ((α i).1 σ : ℝ) := by
      simp only [δ, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, a]
    have h0 : ∀ γ : singularCocyclesB ℝ F ℝ 1,
        cupOn hw (Submodule.Quotient.mk γ) (Submodule.Quotient.mk δ) = 0 := fun γ => by
      rw [cupOn_mk, hδ]
      exact ht γ.1 γ.2
    obtain ⟨χ, hχ⟩ := FurtherTheorems.GordonLitherland.exists_singularCoboundary_eq_of_span (p := 0)
      (fun i => singularChainBoundary_capChain_eq_zero 1 1 (1 + 1) rfl (α i).1 (α i).2 w hw) hspan
      δ.2 fun i => by
        rw [← FurtherTheorems.GordonLitherland.linearCombination_cochainCupAux_intCast]
        exact (cupOn_isAlt.neg_eq _ _).symm.trans (neg_eq_zero.2 (h0 (a i)))
    have hz : (Submodule.Quotient.mk δ : singularCohomologyB ℝ F ℝ 1) = 0 :=
      singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundaries_succ_iff.2 ⟨χ, hχ⟩)
    refine ⟨t, ?_⟩
    have hm : (Submodule.Quotient.mk δ : singularCohomologyB ℝ F ℝ 1) =
        Submodule.Quotient.mk β - T t := by
      show Submodule.mkQ _ (β - ∑ i, t i • a i) = _
      rw [map_sub, map_sum]
      rfl
    exact (sub_eq_zero.1 (hm.symm.trans hz)).symm
  refine ⟨LinearEquiv.ofBijective T ⟨hinj, hsurj⟩, hT, fun γ i => ?_⟩
  rw [← Pi.basisFun_apply]
  exact (congrArg _ (hTi i)).trans (cupOn_intCast γ (a i) (α i) (fun σ => rfl) (hcap i))

omit [T2Space F] [CompactSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) 1 F] in
/-- The action of a homeomorphism on the real cohomology, by the pull-back along the inverse. -/
def cohomologyAction (f : F ≃ₜ F) :
    singularCohomologyB ℝ F ℝ 1 ≃ₗ[ℝ] singularCohomologyB ℝ F ℝ 1 :=
  singularCohomologyB.equivOfHomotopyEquiv ℝ ℝ 1 f.symm.toHomotopyEquiv

/-- Isotopic diffeomorphisms of a surface act in the same way on its real cohomology. -/
theorem cohomologyAction_eq_of_mk_eq {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
    {o : Manifold.Orientation (𝓡 2) S} {f g : Surface.diffeoGroup o (∅ : Set S)}
    (h : (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) = QuotientGroup.mk g) :
    cohomologyAction (f : S ≃ₜ S) = cohomologyAction (g : S ≃ₜ S) := by
  obtain ⟨F, -, hF, h0, h1⟩ := Surface.Mod.mk_eq_mk_iff.1
    (congrArg (·⁻¹) h : (QuotientGroup.mk f⁻¹ : Surface.Mod o (∅ : Set S)) = QuotientGroup.mk g⁻¹)
  have hc : Continuous fun q : unitInterval × S => ((q.1 : ℝ), q.2) := by fun_prop
  exact LinearEquiv.toLinearMap_injective (singularCohomologyB.map_eq_of_homotopic ℝ ℝ 1
    ⟨⟨⟨_, hF.continuous.comp hc⟩, fun x => congrArg (fun k : S ≃ₜ S => k x) h0,
      fun x => congrArg (fun k : S ≃ₜ S => k x) h1⟩⟩)

/-- **Mapping classes of a closed surface act on its real cohomology by isometries.** -/
theorem cupOn_cohomologyAction (hwF : Manifold.IsFundamentalCycle oF w)
    (f : Surface.homeoGroup oF (∅ : Set F)) (u v : singularCohomologyB ℝ F ℝ 1) :
    cupOn hw (cohomologyAction (f : F ≃ₜ F) u) (cohomologyAction (f : F ≃ₜ F) v) = cupOn hw u v :=
  cupOn_map_homeoGroup hwF f⁻¹ u v

/-- **Mapping classes act on the dual basis with their matrices on homology.** -/
theorem cohomologyAction_dualEquiv (hwF : Manifold.IsFundamentalCycle oF w)
    {T : (Fin g ⊕ Fin g → ℝ) ≃ₗ[ℝ] singularCohomologyB ℝ F ℝ 1}
    (hT : ∀ x y, cupOn hw (T x) (T y) = Matrix.meyerSymplecticForm (Fin g) x y)
    (hTb : ∀ (γ : singularCocyclesB ℝ F ℝ 1) i, cupOn hw (Submodule.Quotient.mk γ)
      (T (Pi.single i 1)) = singularCohomologyB.kronecker ℤ F ℝ 1
        (Submodule.Quotient.mk ⟨γ.1, mem_singularCocycles_int γ⟩) (b i))
    (f : Surface.homeoGroup oF (∅ : Set F)) (x : Fin g ⊕ Fin g → ℝ) :
    cohomologyAction (f : F ≃ₜ F) (T x) =
      T (Matrix.linearEquivHom _ (Surface.realHomologyMatrix oF b (Surface.HomeoMod.mk f)) x) := by
  have hn : ∀ u v, (∀ γ : singularCocyclesB ℝ F ℝ 1, cupOn hw (Submodule.Quotient.mk γ) u =
      cupOn hw (Submodule.Quotient.mk γ) v) → u = v := fun u v h => by
    obtain ⟨x, rfl⟩ := T.surjective u
    obtain ⟨y, rfl⟩ := T.surjective v
    refine congrArg T (sub_eq_zero.1 (Matrix.meyerSymplecticForm_nondegenerate.2 _ fun z => ?_))
    obtain ⟨γ, hγ⟩ := singularCohomologyB.exists_mk_eq (T z)
    rw [map_sub, ← hT, ← hT, sub_eq_zero, ← hγ, h]
  let M := LinearMap.toMatrix b b (Surface.HomeoMod.homologyAction oF (Surface.HomeoMod.mk f))
  have hM : ∀ j, Matrix.linearEquivHom _ (Surface.realHomologyMatrix oF b (Surface.HomeoMod.mk f))
      (Pi.single j 1) = ∑ i, (M i j : ℝ) • Pi.single i 1 := fun j => by
    rw [Matrix.linearEquivHom_apply, Matrix.mulVec_single_one]
    ext i
    simp [Pi.single_apply]
    rfl
  have key : ((cohomologyAction (f : F ≃ₜ F)).toLinearMap ∘ₗ T.toLinearMap) =
      T.toLinearMap ∘ₗ (Matrix.linearEquivHom _
        (Surface.realHomologyMatrix oF b (Surface.HomeoMod.mk f))).toLinearMap :=
    (Pi.basisFun ℝ _).ext fun j => hn _ _ fun γ => by
      rw [Pi.basisFun_apply]
      have h1 : cupOn hw (Submodule.Quotient.mk γ)
          (cohomologyAction (f : F ≃ₜ F) (T (Pi.single j 1))) =
          cupOn hw (Submodule.Quotient.mk (singularCocycleMap ℝ ℝ 1 ((f : F ≃ₜ F) : C(F, F)) γ))
            (T (Pi.single j 1)) := by
        refine (cupOn_map_homeoGroup hwF f _ _).symm.trans (congrArg₂ (fun u v => cupOn hw u v)
          (singularCohomologyB.map_mk _ _ _ _ _) ?_)
        exact (cohomologyAction (f : F ≃ₜ F)).left_inv (T (Pi.single j 1))
      have h2 : singularCohomologyB.kronecker ℤ F ℝ 1 (Submodule.Quotient.mk
          ⟨(singularCocycleMap ℝ ℝ 1 ((f : F ≃ₜ F) : C(F, F)) γ).1, mem_singularCocycles_int _⟩)
            (b j) = singularCohomologyB.kronecker ℤ F ℝ 1
              (Submodule.Quotient.mk ⟨γ.1, mem_singularCocycles_int γ⟩)
                (Surface.homeomorphHomology (f : F ≃ₜ F) (b j)) := by
        refine Eq.trans ?_ (singularCohomologyB.kronecker_map ℤ ((f : F ≃ₜ F) : C(F, F)) _ (b j))
        rw [singularCohomologyB.map_mk]
        rfl
      have h3 := b.constr_apply_fintype ℤ (fun i => singularCohomologyB.kronecker ℤ F ℝ 1
        (Submodule.Quotient.mk ⟨γ.1, mem_singularCocycles_int γ⟩) (b i))
          (Surface.homeomorphHomology (f : F ≃ₜ F) (b j))
      rw [b.constr_self] at h3
      have h4 : cupOn hw (Submodule.Quotient.mk γ) (T (∑ i, (M i j : ℝ) • Pi.single i 1)) =
          ∑ i, (M i j : ℝ) * singularCohomologyB.kronecker ℤ F ℝ 1
            (Submodule.Quotient.mk ⟨γ.1, mem_singularCocycles_int γ⟩) (b i) := by
        rw [map_sum, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, hTb, smul_eq_mul]
      refine h1.trans ((hTb _ j).trans (h2.trans (h3.trans (Eq.trans ?_ ((congrArg
        (fun v => cupOn hw (Submodule.Quotient.mk γ) (T v)) (hM j)).trans h4).symm))))
      exact Finset.sum_congr rfl fun i _ => by
        rw [zsmul_eq_mul, Module.Basis.equivFun_apply,
          show M i j = _ from LinearMap.toMatrix_apply _ _ _ _ _]
        rfl
  exact LinearMap.congr_fun key x

/-- **The real cohomology of a closed surface has finite dimension.** -/
theorem finiteDimensional_of_isSymplecticBasis (hwF : Manifold.IsFundamentalCycle oF w)
    (hb : Surface.IsSymplecticBasis oF b) : FiniteDimensional ℝ (singularCohomologyB ℝ F ℝ 1) := by
  obtain ⟨T, -⟩ := exists_dualEquiv (hw := hwF.boundary_eq_zero) hwF hb
  exact Module.Finite.equiv T

/-- **The cup product on a closed surface is nondegenerate.** -/
theorem cupOn_nondegenerate (hwF : Manifold.IsFundamentalCycle oF w)
    (hb : Surface.IsSymplecticBasis oF b) : (cupOn hw).Nondegenerate := by
  obtain ⟨T, hT, -⟩ := exists_dualEquiv (hw := hw) hwF hb
  have h : ∀ u, (∀ v, cupOn hw u v = 0) → u = 0 := fun u hu => by
    obtain ⟨x, rfl⟩ := T.surjective u
    rw [Matrix.meyerSymplecticForm_nondegenerate.1 x fun y => by rw [← hT, hu], map_zero]
  exact ⟨h, fun u hu => h u fun v => by rw [← cupOn_isAlt.neg_eq, hu, neg_zero]⟩

/-- **Meyer's signature of two mapping classes of a closed surface is that of their actions on the
real cohomology**, with the cup product as form. -/
theorem homologySignature_eq_meyerFormSig (hwF : Manifold.IsFundamentalCycle oF w)
    (hb : Surface.IsSymplecticBasis oF b) (f h : Surface.homeoGroup oF (∅ : Set F)) :
    Surface.HomeoMod.homologySignature oF b (Surface.HomeoMod.mk f, Surface.HomeoMod.mk h) =
      LinearMap.BilinForm.meyerFormSig (cupOn hw) (cohomologyAction (f : F ≃ₜ F))
        (cohomologyAction (h : F ≃ₜ F)) := by
  obtain ⟨T, hT, hTb⟩ := exists_dualEquiv (hw := hw) hwF hb
  rw [Surface.meyerSignature_eq_meyerFormSig fun φ =>
    Surface.HomeoMod.toMatrix_homologyAction_mem_symplecticGroup hb φ]
  exact (meyerFormSig_eq_of_isometry T hT (cohomologyAction_dualEquiv hwF hT hTb f)
    (cohomologyAction_dualEquiv hwF hT hTb h)).symm

end Surface

end FurtherNotions.PantsBundle
