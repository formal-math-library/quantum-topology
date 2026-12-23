/-
Integration over the orbifold of the curves at the vertices of a fixed map.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Atlas

/-!
# Integration over the curves at the vertices of a fixed map

The orbifold of the curves at the vertices of a fixed map is a product of small copies of moduli
spaces.  The integral over it is the integral over the product of the moduli spaces themselves.

## Main results

* `StableMappingClass.Moduli.IsOrbifoldAtlas.integral_prod_pi`: cross products over two families of
  orbifolds.
* `GromovWitten.FixedMaps.integral_graphAtlas`: the integral over the curves at all vertices.
-/

open AlgebraicTopology FurtherTheory Function ModuliIntersectionData StableMappingClass
open StableMappingClass.Moduli StableMappingClass.Recon GromovWitten.TorusKnotBrane
open StableNodalCurve (Moduli)

universe u

noncomputable section

namespace StableMappingClass.Moduli

variable {N M : ℕ} {e : Fin N → ℕ} {Z : Fin N → Type u} [∀ i, TopologicalSpace (Z i)]
  [∀ i, T2Space (Z i)] [∀ i, CompactSpace (Z i)] [∀ i, ConnectedSpace (Z i)]
  {weight : ∀ i, Z i → ℕ} {chart : ∀ i, Z i → OrbifoldChart (e i) (Z i)}
  {e' : Fin M → ℕ} {Z' : Fin M → Type u} [∀ i, TopologicalSpace (Z' i)]
  [∀ i, T2Space (Z' i)] [∀ i, CompactSpace (Z' i)] [∀ i, ConnectedSpace (Z' i)]
  {weight' : ∀ i, Z' i → ℕ} {chart' : ∀ i, Z' i → OrbifoldChart (e' i) (Z' i)}

/-- **Integration over two families of orbifolds** takes on cross products the product of the
integrals. -/
theorem IsOrbifoldAtlas.integral_prod_pi (h : ∀ i, IsOrbifoldAtlas (weight i) (chart i))
    (h' : ∀ i, IsOrbifoldAtlas (weight' i) (chart' i)) (a : ∀ i, ComplexCohomology (Z i))
    (b : ∀ i, ComplexCohomology (Z' i)) :
    ((IsOrbifoldAtlas.pi h).prod (IsOrbifoldAtlas.pi h')).integral
        ((List.ofFn fun i => pullFst (ComplexCohomology.pullback
          ⟨fun x => x i, continuous_apply i⟩ (a i))).prod *
        (List.ofFn fun i => pullSnd (ComplexCohomology.pullback
          ⟨fun x => x i, continuous_apply i⟩ (b i))).prod) =
      (∏ i, (h i).integral (a i)) * ∏ i, (h' i).integral (b i) := by
  have h₀ : (List.ofFn fun i => pullFst (Y := ∀ i, Z' i) (ComplexCohomology.pullback
      (⟨fun x => x i, continuous_apply i⟩ : C(∀ i, Z i, Z i)) (a i))).prod =
        pullFst (List.ofFn fun i => ComplexCohomology.pullback
          (⟨fun x => x i, continuous_apply i⟩ : C(∀ i, Z i, Z i)) (a i)).prod := by
    rw [map_list_prod, List.map_ofFn]
    rfl
  have h₁ : (List.ofFn fun i => pullSnd (X := ∀ i, Z i) (ComplexCohomology.pullback
      (⟨fun x => x i, continuous_apply i⟩ : C(∀ i, Z' i, Z' i)) (b i))).prod =
        pullSnd (List.ofFn fun i => ComplexCohomology.pullback
          (⟨fun x => x i, continuous_apply i⟩ : C(∀ i, Z' i, Z' i)) (b i)).prod := by
    rw [map_list_prod, List.map_ofFn]
    rfl
  rw [h₀, h₁, ← IsOrbifoldAtlas.integratesCrossProducts_integral_pi h a,
    ← IsOrbifoldAtlas.integratesCrossProducts_integral_pi h' b]
  exact (IsOrbifoldAtlas.pi h).integral_prod_cross (IsOrbifoldAtlas.pi h') _ _

end StableMappingClass.Moduli

namespace GromovWitten.FixedMaps

attribute [local instance] StableMappingClass.Moduli.t2Space
  StableMappingClass.Moduli.compactSpace_moduli

/-- The integral over the small copy of a moduli space of a class on that space. -/
theorem integral_symm_toSmallModuli {g n : ℕ} (hg : 2 < 2 * g + n)
    (c : ComplexCohomology (Moduli g n)) :
    ((isOrbifoldAtlas_curveAtlas hg).mapHomeomorph (toSmallModuli g n)).integral
      (cohomologyRingTransport ℂ ((toSmallModuli g n).symm : C(_, _)) c) =
        DeligneMumford.integral g n c := by
  rw [integral_mapHomeomorph_curveAtlas, cohomologyRingTransport_cohomologyRingTransport,
    show ((toSmallModuli g n).symm : C(SmallModuli g n, Moduli g n)).comp
      (toSmallModuli g n : C(Moduli g n, SmallModuli g n)) = .id _ from
        ContinuousMap.ext (toSmallModuli g n).symm_apply_apply,
    cohomologyRingTransport_eq_map, singularCohomologyRingMap_id]
  rfl

section Sides

variable {a b : ℕ} (g n : Fin a ⊕ Fin b → ℕ)

/-- The moduli spaces at the vertices from their small copies. -/
def ofSmallSides : C((∀ i, SmallModuli (g (.inl i)) (n (.inl i))) ×
    ∀ i, SmallModuli (g (.inr i)) (n (.inr i)), ∀ v, Moduli (g v) (n v)) where
  toFun y v := v.rec (fun i => (toSmallModuli _ _).symm (y.1 i))
    fun i => (toSmallModuli _ _).symm (y.2 i)
  continuous_toFun := continuous_pi (by rintro (i | i) <;> dsimp only <;> fun_prop)

/-- The moduli spaces, with one numbering of all the vertices, from their small copies. -/
def ofSmallVertices : C((∀ i, SmallModuli (g (.inl i)) (n (.inl i))) ×
    ∀ i, SmallModuli (g (.inr i)) (n (.inr i)),
      ∀ i, Moduli (g (finSumFinEquiv.symm i)) (n (finSumFinEquiv.symm i))) :=
  ((Homeomorph.piCongrLeft (Y := fun v => Moduli (g v) (n v)) finSumFinEquiv.symm).symm :
    C(_, _)).comp (ofSmallSides g n)

variable {g n}

/-- A cross product of classes of the moduli spaces on the small copies. -/
theorem cohomologyRingTransport_ofSmallVertices
    (c : ∀ v, ComplexCohomology (Moduli (g v) (n v))) :
    cohomologyRingTransport ℂ (ofSmallVertices g n) (List.ofFn fun i => ComplexCohomology.pullback
        ⟨fun x => x i, continuous_apply i⟩ (c (finSumFinEquiv.symm i))).prod =
      (List.ofFn fun i => pullFst (ComplexCohomology.pullback ⟨fun x => x i, continuous_apply i⟩
        (cohomologyRingTransport ℂ
          ((toSmallModuli (g (.inl i)) (n (.inl i))).symm : C(_, _)) (c (.inl i))))).prod *
      (List.ofFn fun i => pullSnd (ComplexCohomology.pullback ⟨fun x => x i, continuous_apply i⟩
        (cohomologyRingTransport ℂ
          ((toSmallModuli (g (.inr i)) (n (.inr i))).symm : C(_, _)) (c (.inr i))))).prod := by
  let F v (c : ComplexCohomology (Moduli (g v) (n v))) := cohomologyRingTransport ℂ
    (ContinuousMap.comp ⟨fun x => x v, continuous_apply v⟩ (ofSmallSides g n)) c
  have hF₀ i c : F (.inl i) c = pullFst (ComplexCohomology.pullback
      ⟨fun x => x i, continuous_apply i⟩ (cohomologyRingTransport ℂ
        ((toSmallModuli (g (.inl i)) (n (.inl i))).symm : C(_, _)) c)) := by
    rw [pullFst, ComplexCohomology.pullback, ComplexCohomology.pullback,
      ← cohomologyRingTransport_eq_map, ← cohomologyRingTransport_eq_map,
      cohomologyRingTransport_cohomologyRingTransport,
      cohomologyRingTransport_cohomologyRingTransport]
    rfl
  have hF₁ i c : F (.inr i) c = pullSnd (ComplexCohomology.pullback
      ⟨fun x => x i, continuous_apply i⟩ (cohomologyRingTransport ℂ
        ((toSmallModuli (g (.inr i)) (n (.inr i))).symm : C(_, _)) c)) := by
    rw [pullSnd, ComplexCohomology.pullback, ComplexCohomology.pullback,
      ← cohomologyRingTransport_eq_map, ← cohomologyRingTransport_eq_map,
      cohomologyRingTransport_cohomologyRingTransport,
      cohomologyRingTransport_cohomologyRingTransport]
    rfl
  have h1 : cohomologyRingTransport ℂ (ofSmallVertices g n) (List.ofFn fun i =>
      ComplexCohomology.pullback ⟨fun x => x i, continuous_apply i⟩
        (c (finSumFinEquiv.symm i))).prod =
          (List.ofFn fun i => F (finSumFinEquiv.symm i) (c (finSumFinEquiv.symm i))).prod := by
    rw [map_list_prod, List.map_ofFn]
    refine congrArg (fun l => (List.ofFn l).prod) (funext fun i => ?_)
    rw [comp_apply, ComplexCohomology.pullback, ← cohomologyRingTransport_eq_map,
      cohomologyRingTransport_cohomologyRingTransport]
    rfl
  rw [h1, List.ofFn_add, List.prod_append]
  exact congrArg₂ (fun l l' => (List.ofFn l).prod * (List.ofFn l').prod)
    (funext fun i => (congrArg (fun v => F v (c v)) (finSumFinEquiv_symm_apply_castAdd i)).trans
      (hF₀ i _))
    (funext fun i => (congrArg (fun v => F v (c v)) (finSumFinEquiv_symm_apply_natAdd i)).trans
      (hF₁ i _))

/-- A class on the small copies, carried to the moduli spaces and back. -/
theorem ofSmallVertices_toSmallSides (x : ComplexCohomology ((∀ i, SmallModuli (g (.inl i))
    (n (.inl i))) × ∀ i, SmallModuli (g (.inr i)) (n (.inr i)))) :
    cohomologyRingTransport ℂ (ofSmallVertices g n) (ComplexCohomology.pullback
      (Homeomorph.piCongrLeft (Y := fun v => Moduli (g v) (n v)) finSumFinEquiv.symm : C(_, _))
        (cohomologyRingTransport ℂ (VertexChart.toSmallSides g n) x)) = x := by
  let H := Homeomorph.piCongrLeft (Y := fun v => Moduli (g v) (n v)) finSumFinEquiv.symm
  rw [ComplexCohomology.pullback, ← cohomologyRingTransport_eq_map,
    cohomologyRingTransport_cohomologyRingTransport,
    cohomologyRingTransport_cohomologyRingTransport]
  have h : (VertexChart.toSmallSides g n).comp ((H : C(_, _)).comp (ofSmallVertices g n)) =
      .id _ := by
    refine ContinuousMap.ext fun y => ?_
    refine (congrArg (VertexChart.toSmallSides g n)
      (H.apply_symm_apply (ofSmallSides g n y))).trans ?_
    exact Prod.ext (funext fun i => (toSmallModuli _ _).apply_symm_apply _)
      (funext fun i => (toSmallModuli _ _).apply_symm_apply _)
  rw [h, cohomologyRingTransport_eq_map, singularCohomologyRingMap_id]
  rfl

/-- The integral over two products of small copies is that over the product of all the moduli
spaces. -/
theorem integral_smallSides (hg : ∀ v, 2 < 2 * g v + n v)
    (x : ComplexCohomology ((∀ i, SmallModuli (g (.inl i)) (n (.inl i))) ×
      ∀ i, SmallModuli (g (.inr i)) (n (.inr i)))) :
    ((IsOrbifoldAtlas.pi fun i => (isOrbifoldAtlas_curveAtlas (hg (.inl i))).mapHomeomorph
        (toSmallModuli _ _)).prod
      (IsOrbifoldAtlas.pi fun i => (isOrbifoldAtlas_curveAtlas (hg (.inr i))).mapHomeomorph
        (toSmallModuli _ _))).integral x =
      graphIntegral g n (cohomologyRingTransport ℂ (VertexChart.toSmallSides g n) x) := by
  have hc v : ConnectedSpace (SmallModuli (g v) (n v)) :=
    have := connectedSpace_moduli (hg v)
    (toSmallModuli _ _).surjective.connectedSpace (toSmallModuli _ _).continuous
  have hΦ : IntegratesCrossProducts (fun i => DeligneMumford.integral (g (finSumFinEquiv.symm i))
      (n (finSumFinEquiv.symm i))) (((IsOrbifoldAtlas.pi fun i =>
        (isOrbifoldAtlas_curveAtlas (hg (.inl i))).mapHomeomorph (toSmallModuli _ _)).prod
      (IsOrbifoldAtlas.pi fun i => (isOrbifoldAtlas_curveAtlas (hg (.inr i))).mapHomeomorph
        (toSmallModuli _ _))).integral ∘ₗ
          (cohomologyRingTransport ℂ (ofSmallVertices g n)).toLinearMap) := by
    intro c
    obtain ⟨c, rfl⟩ := (Equiv.piCongrLeft' (fun v => ComplexCohomology (Moduli (g v) (n v)))
      finSumFinEquiv).surjective c
    have h := IsOrbifoldAtlas.integral_prod_pi
      (fun i => (isOrbifoldAtlas_curveAtlas (hg (.inl i))).mapHomeomorph (toSmallModuli _ _))
      (fun i => (isOrbifoldAtlas_curveAtlas (hg (.inr i))).mapHomeomorph (toSmallModuli _ _))
      (fun i => cohomologyRingTransport ℂ
        ((toSmallModuli (g (.inl i)) (n (.inl i))).symm : C(_, _)) (c (.inl i)))
      (fun i => cohomologyRingTransport ℂ
        ((toSmallModuli (g (.inr i)) (n (.inr i))).symm : C(_, _)) (c (.inr i)))
    rw [← cohomologyRingTransport_ofSmallVertices c] at h
    simp only [integral_symm_toSmallModuli] at h
    refine h.trans ((Fin.prod_univ_add _).trans (congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun i _ => ?_) (Finset.prod_congr rfl fun i _ => ?_))).symm
    · exact congrArg (fun v => DeligneMumford.integral (g v) (n v) (c v))
        (finSumFinEquiv_symm_apply_castAdd i)
    · exact congrArg (fun v => DeligneMumford.integral (g v) (n v) (c v))
        (finSumFinEquiv_symm_apply_natAdd i)
  rw [graphIntegral, CurveGraph.integral, DeligneMumford.productIntegral,
    ← (DeligneMumford.existsUnique_productIntegral _ _).unique hΦ
      (DeligneMumford.existsUnique_productIntegral _ _).choose_spec.1]
  exact congrArg _ (ofSmallVertices_toSmallSides x).symm

end Sides

variable {g d a b e : ℕ} (Γ : FixedGraph g d 0 a b e)

/-- **The integral over the curves at all vertices** of a fixed map. -/
theorem integral_graphAtlas (x : ComplexCohomology (SideModuli Γ .inl × SideModuli Γ .inr)) :
    (isOrbifoldAtlas_graphAtlas Γ).integral x = graphIntegral (fun v => Γ.genus v)
      (numPoints Γ ![]) (cohomologyRingTransport ℂ (VertexChart.toSmallSides _ _) x) :=
  integral_smallSides (two_lt_numPoints Γ ![]) x

end GromovWitten.FixedMaps
