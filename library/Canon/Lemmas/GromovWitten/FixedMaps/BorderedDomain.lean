/-
The infinitesimal automorphisms and deformations of the domains of fixed maps with discs.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.ClassFibres
import Canon.Lemmas.GromovWitten.FixedMaps.DiscFields
import Canon.Lemmas.GromovWitten.FixedMaps.RealFibres

/-!
# The domains of the fixed maps with discs

Let `Σ` consist of the domain of a closed stable map and of discs, whose centres are joined to its
first `h` marked points.  An infinitesimal automorphism of `Σ` is a holomorphic vector field on the
normalisation that vanishes at the nodes and marked points and is tangent to the boundary.  An
infinitesimal deformation changes the parts, with their special points, and smooths the nodes, each
in the tensor product of the tangent lines of its branches.  If the circle fixes a map of `Σ` to the
resolved conifold and the brane of a torus knot, then it acts on `Σ`.  It turns the discs, and so
does not move their automorphisms; they have no deformations.

## Main definitions

* `GromovWitten.FixedMaps.JoinAutomorphisms`, `GromovWitten.FixedMaps.JoinDomainDeformations`: the
  infinitesimal automorphisms and deformations of `Σ`.
* `GromovWitten.FixedMaps.NaturalRealRepresentation.joinAutomorphisms`,
  `GromovWitten.FixedMaps.NaturalRealRepresentation.joinDomainDeformations`: the same as
  representations of the circle.

## Main results

* `GromovWitten.FixedMaps.hasRealFibres_joinAutomorphisms`
* `GromovWitten.FixedMaps.hasRealFibres_joinDomainDeformations`
-/

open Filter GromovWitten.TorusKnotBrane RiemannSurface StableMappingClass.Moduli Topology
open StableMappingClass.Recon (curveDeriv)
open scoped Manifold TensorProduct

noncomputable section

namespace GromovWitten.FixedMaps

/-! ### The groups -/

section

variable {g h n d : ℕ} (F : StableMap g (h + n) d)

/-- The **infinitesimal automorphisms** of the domain of the map `F` with discs joined to its first
`h` marked points. -/
abbrev JoinAutomorphisms : Type :=
  vectorFieldsVanishing F.curve.specialSet × (Fin h → domainH0 True)

/-- The line in which the node that joins the disc with the number `j` is smoothed. -/
def DiscSmoothing (j : Fin h) : Type :=
  TangentSpace 𝓘(ℂ) (F.curve.mark (j.castAdd n)) ⊗[ℂ] TangentSpace 𝓘(ℂ) (0 : ℂ)

instance (j : Fin h) : AddCommGroup (DiscSmoothing F j) :=
  inferInstanceAs (AddCommGroup (ℂ ⊗[ℂ] ℂ))

instance (j : Fin h) : Module ℂ (DiscSmoothing F j) :=
  inferInstanceAs (Module ℂ (ℂ ⊗[ℂ] ℂ))

/-- The **infinitesimal deformations** of the domain of the map `F` with discs joined to its first
`h` marked points. -/
abbrev JoinDomainDeformations : Type :=
  Deformations F.curve × (∀ j : Fin h, DiscSmoothing F j) × (Fin h → domainH1 True)

variable {F} (v : vectorFieldsVanishing F.curve.specialSet) (x : Fin h → ℂ)

/-- The derivative of the action of the circle on the infinitesimal deformations of the domain.  It
acts on the domain of `F` by `i` times the vector field `v`, and on the tangent line at the centre
of the disc with the number `j` with the weight `x j`. -/
def joinDomainGenerator : Module.End ℝ (JoinDomainDeformations F) :=
  ((Complex.I • deformationAction v).restrictScalars ℝ).prodMap <| .prodMap
    (LinearMap.pi fun j => ((Complex.I * (zeroWeight v (F.curve.mark (j.castAdd n)) + x j)) •
      LinearMap.proj j : _ →ₗ[ℂ] DiscSmoothing F j).restrictScalars ℝ) 0

/-- The coordinate of the tensor of tangent vectors by which the node at a disc is smoothed. -/
def discCoordinate (j : Fin h) : JoinDomainDeformations F →ₗ[ℝ] ℂ :=
  (LinearMap.mul' ℂ ℂ).restrictScalars ℝ ∘ₗ LinearMap.proj j ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ
    LinearMap.snd ℝ (Deformations F.curve) _

/-- The circle acts on this coordinate with its weights on the tangent lines. -/
theorem discCoordinate_joinDomainGenerator (j : Fin h) (y : JoinDomainDeformations F) :
    discCoordinate j (joinDomainGenerator v x y) =
      Complex.I * ((zeroWeight v (F.curve.mark (j.castAdd n)) + x j) * discCoordinate j y) :=
  (map_smul (LinearMap.mul' ℂ ℂ) _ (y.2.1 j)).trans (mul_assoc _ _ _)

end

/-- The circle does not move the infinitesimal automorphisms of a disc with a special point at its
centre. -/
theorem domainH0_ρ_apply (c : Circle) (v : domainH0 True) : (domainH0 True).ρ c v = v := by
  obtain ⟨v, hv⟩ := v
  obtain ⟨a, r, ha, rfl⟩ := mem_domainH0_iff.1 hv
  obtain rfl := ha trivial
  refine domainModes_injective (funext fun j => (domainModes_apply c _ j).trans ?_)
  have h1 := congrFun (domainModes_quadraticField hv) j
  refine (congrArg (_ * ·) h1).trans (Eq.trans ?_ h1.symm)
  fin_cases j <;> simp

variable {P Q g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

/-- The image of an infinitesimal deformation of the domain with discs by an isomorphism, which is
the identity on the discs. -/
def AssembledMap.Iso.pushDomain {A A' : AssembledMap Γ m} (I : A.Iso A') :
    JoinDomainDeformations A.map →ₗ[ℝ] JoinDomainDeformations A'.map :=
  (I.isIso.pushDeformations.restrictScalars ℝ).prodMap <| .prodMap
    (LinearMap.pi fun j => ((TensorProduct.map
      (curveDeriv I.domain.toEquiv (A.map.curve.mark (j.castAdd n)) : ℂ →ₗ[ℂ] ℂ)
        (LinearMap.id : ℂ →ₗ[ℂ] ℂ) : DiscSmoothing A.map j →ₗ[ℂ] DiscSmoothing A'.map j) ∘ₗ
          LinearMap.proj j).restrictScalars ℝ) LinearMap.id

theorem AssembledMap.Iso.pushDomain_joinDomainGenerator {A A' : AssembledMap Γ m} (I : A.Iso A')
    (t : ℂ) (x : Fin h → ℂ) (y : JoinDomainDeformations A.map) :
    I.pushDomain (joinDomainGenerator ⟨A.torusField t, (A.isRotation t).mem⟩ x y) =
      joinDomainGenerator ⟨A'.torusField t, (A'.isRotation t).mem⟩ x (I.pushDomain y) := by
  refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) rfl)
  · refine (I.isIso.pushDeformations.map_smul Complex.I _).trans (congrArg (Complex.I • ·) ?_)
    exact I.isIso.pushDeformations_deformationAction (I.fieldValue_torusField t) y.1
  · refine ((TensorProduct.map (curveDeriv I.domain.toEquiv (A.map.curve.mark (j.castAdd n)) :
      ℂ →ₗ[ℂ] ℂ) (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).map_smul _ (y.2.1 j)).trans (congrArg (· • _) ?_)
    rw [← I.isIso.2.1, I.zeroWeight_torusField t (.inr ⟨_, rfl⟩)]

theorem AssembledMap.Iso.discCoordinate_pushDomain {A A' : AssembledMap Γ m} (I : A.Iso A')
    (j : Fin h) (y : JoinDomainDeformations A.map) :
    discCoordinate j (I.pushDomain y) =
      curveDeriv I.domain.toEquiv (A.map.curve.mark (j.castAdd n)) (discCoordinate j y) := by
  set D := (curveDeriv I.domain.toEquiv (A.map.curve.mark (j.castAdd n)) : ℂ →ₗ[ℂ] ℂ)
  have h1 : LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map D LinearMap.id = D ∘ₗ LinearMap.mul' ℂ ℂ :=
    TensorProduct.ext' fun a b => (mul_comm _ b).trans
      ((D.map_smul b a).symm.trans (congrArg D (mul_comm b a)))
  exact DFunLike.congr_fun h1 (y.2.1 j)

namespace NaturalRealRepresentation

/-- The **infinitesimal automorphisms of the domains with discs**.  The circle acts on the discs by
turning them, so it does not move their automorphisms.  They converge if the vector fields do, on
the closed parts and on the discs. -/
def joinAutomorphisms (P Q : ℕ) : NaturalRealRepresentation Γ m where
  space A := JoinAutomorphisms A.map
  generator A := ((NaturalRepresentation.automorphisms Γ m (-(P + Q))).toReal.generator A).prodMap 0
  map I := ((NaturalRepresentation.automorphisms Γ m (-(P + Q))).toReal.map I).prodMap LinearMap.id
  map_generator I v :=
    Prod.ext ((NaturalRepresentation.automorphisms Γ m (-(P + Q))).toReal.map_generator I v.1) rfl
  TendsTo h v v₀ :=
    (NaturalRepresentation.automorphisms Γ m (-(P + Q))).TendsTo h (fun k => (v k).1) v₀.1 ∧
      ∀ j z, Tendsto (fun k => ((v k).2 j).1.1 z) atTop (𝓝 ((v₀.2 j).1.1 z))

/-- The **infinitesimal deformations of the domains with discs**.  The circle moves only the
smoothings of nodes at which covers or discs end.  They converge if these smoothings do, as tensors
of tangent vectors at the nodes. -/
def joinDomainDeformations (P Q : ℕ) (μ : Fin h → ℕ) : NaturalRealRepresentation Γ m where
  space A := JoinDomainDeformations A.map
  generator A :=
    joinDomainGenerator ⟨A.torusField (-(P + Q)), (A.isRotation _).mem⟩ fun j => 1 / μ j
  map I := I.pushDomain
  map_generator I y := I.pushDomain_joinDomainGenerator _ _ y
  TendsTo {A D} h y y₀ :=
    (∀ s : CurveEnd Γ m, (tangentBundle (endMark s)).TendsToVector (h _)
      (fun k => (D k).isAssembly.endVector s (y k).1) (A.isAssembly.endVector s y₀.1)) ∧
    (∀ v, Tendsto (fun k => (D k).isAssembly.pointCoordinate v (y k).1) atTop
      (𝓝 (A.isAssembly.pointCoordinate v y₀.1))) ∧
    ∀ j, (NaturalRepresentation.tangentLines Γ m (-(P + Q)) (j.castAdd n)).TendsTo h
      (fun k => discCoordinate j (y k)) (discCoordinate j y₀)

end NaturalRealRepresentation

/-- If the circle fixes no summand of a bundle, then the moving part is the whole bundle. -/
theorem TorusBundle.HasRealFibres.moving_of_ne_zero
    {B : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m)} {E : NaturalRealRepresentation Γ m}
    (hB : B.HasRealFibres E) (h0 : ∀ i, B.weight i ≠ 0) : B.moving.HasRealFibres E := by
  obtain ⟨hw, ε, h1, h2, h3⟩ := hB
  have h4 {C} (x : B.fibre C) : B.extend C (B.weight · ≠ 0) (B.project C _ x) = x :=
    extend_project fun i hi => (hi (h0 i)).elim
  refine ⟨fun i => hw i.1, fun A => ε A ≪≫ₗ LinearEquiv.restrictScalars ℝ
    { B.project A.part (B.weight · ≠ 0) with
      invFun := B.extend A.part _
      left_inv := h4
      right_inv := project_extend }, fun A x => funext fun i => congrFun (h1 A x) i.1,
    fun I x => funext fun i => congrFun (h2 I x) i.1, fun {A D _} H x x₀ => (h3 H x x₀).trans ?_⟩
  rw [← tendsToVector_extend_iff]
  exact iff_of_eq (congrArg₂ _ (funext fun k => (h4 (ε (D k) (x k))).symm) (h4 (ε A x₀)).symm)

variable {t : ℂ} (ht : t.im = 0)
include ht

/-- The weights of the torus at the ends of the covers are real if that on the sphere is. -/
theorem im_endWeight (s : Fin e × Bool) : (endWeight Γ t s).im = 0 := by
  rw [endWeight]
  split_ifs <;> simp [Complex.div_im, ht]

/-- The weights of the torus on the tangent lines at the marked points are then real. -/
theorem im_weight_markBundle (y : Fin (h + n)) : ∀ i, ((markBundle Γ m t y).weight i).im = 0 := by
  by_cases hy : IsPoint Γ m (slotVertex Γ m (.inr y))
  · rw [markBundle, dif_pos hy]
    exact fun _ => (Complex.im_sum _ _).trans (Finset.sum_eq_zero fun s _ => im_endWeight ht s)
  · rw [markBundle, dif_neg hy]
    exact fun _ => Complex.zero_im

omit ht

variable (hPQ : 0 < P + Q)
include hPQ

theorem sphereWeight_ne_zero : (-(P + Q) : ℂ) ≠ 0 :=
  neg_ne_zero.2 (by exact_mod_cast hPQ.ne')

omit hPQ in
theorem im_sphereWeight : (-(P + Q) : ℂ).im = 0 := by
  simp

/-- **The infinitesimal automorphisms of the domains with discs that the circle moves** are those of
the closed parts. -/
theorem hasRealFibres_joinAutomorphisms : (autBundle Γ m (-(P + Q))).moving.HasRealFibres
    (NaturalRealRepresentation.joinAutomorphisms P Q).moving := by
  have h0 {A : AssembledMap Γ m}
      (y : (NaturalRealRepresentation.joinAutomorphisms P Q).moving.space A) : y.1.2 = 0 := by
    obtain ⟨_, w, rfl⟩ := y
    rfl
  refine TorusBundle.HasRealFibres.moving_of_ne_zero (((hasFibres_autBundle Γ m
    (sphereWeight_ne_zero hPQ)).toReal fun i => im_endWeight im_sphereWeight i.1.1).congr (fun A =>
      { toFun := fun y => ⟨y.1.1, by
          obtain ⟨_, w, rfl⟩ := y
          exact ⟨Complex.I • w.1, map_smul _ _ _⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨(y.1, 0), by
          obtain ⟨_, w, rfl⟩ := y
          refine ⟨(Complex.I⁻¹ • w, 0), Prod.ext ?_ rfl⟩
          exact (congrArg (Complex.I • ·) (map_smul _ _ w)).trans
            (smul_inv_smul₀ Complex.I_ne_zero _)⟩
        left_inv := fun y => Subtype.ext (Prod.ext rfl (h0 y).symm)
        right_inv := fun _ => rfl }) (fun _ _ => rfl) (fun _ _ => rfl) fun _ y y₀ =>
      ⟨fun h => h.1, fun h => ⟨h, fun j z => ?_⟩⟩) fun s => endWeight_ne_zero Γ
        (sphereWeight_ne_zero hPQ) s.1.1
  simp only [h0]
  exact tendsto_const_nhds

omit hPQ in
/-- The tensor of tangent vectors with a given coordinate. -/
theorem mul'_tmul_one (l : ℂ ⊗[ℂ] ℂ) : LinearMap.mul' ℂ ℂ l ⊗ₜ[ℂ] (1 : ℂ) = l := by
  induction l with
  | zero => rw [map_zero, TensorProduct.zero_tmul]
  | tmul a b =>
    rw [LinearMap.mul'_apply, mul_comm, ← smul_eq_mul, TensorProduct.smul_tmul, smul_eq_mul,
      mul_one]
  | add l l' h h' => rw [map_add, TensorProduct.add_tmul, h, h']

/-- **The infinitesimal deformations of the domains with discs that the circle moves** are those of
the closed parts and the smoothings of the nodes at the discs. -/
theorem hasRealFibres_joinDomainDeformations (μ : Fin h → ℕ) :
    ((defBundle Γ m (-(P + Q))).sum
      (nodeBundle Γ m (fun j => 1 / μ j) (-(P + Q)))).moving.HasRealFibres
        (NaturalRealRepresentation.joinDomainDeformations P Q μ).moving := by
  let E : NaturalRepresentation Γ m := .prod (.movingDeformations Γ m (-(P + Q)))
    (.pi fun j => (NaturalRepresentation.tangentLines Γ m (-(P + Q)) (j.castAdd n)).twist (1 / μ j))
  have hB : ((defBundle Γ m (-(P + Q))).sum
      (nodeBundle Γ m (fun j => 1 / μ j) (-(P + Q)))).HasFibres E :=
    (hasFibres_defBundle Γ m (sphereWeight_ne_zero hPQ)).sum
      (.pi fun j => (hasFibres_markBundle Γ m (-(P + Q)) (j.castAdd n)).twist (1 / μ j))
  have hw (i) : (((defBundle Γ m (-(P + Q))).sum
      (nodeBundle Γ m (fun j => 1 / μ j) (-(P + Q)))).weight i).im = 0 := by
    obtain ⟨_ | _, i⟩ := i
    · obtain ⟨_ | _, i⟩ := i
      · exact im_endWeight im_sphereWeight i.1.1
      · exact (Complex.im_sum _ _).trans
          (Finset.sum_eq_zero fun s _ => im_endWeight im_sphereWeight s)
    · refine (Complex.add_im _ _).trans ((congrArg₂ (· + ·)
        (im_weight_markBundle im_sphereWeight _ i.2) ?_).trans (add_zero 0))
      simp
  have h1 {A : AssembledMap Γ m} (d : Deformations A.map.curve) :
      ∃ d' ∈ LinearMap.range (deformationAction ⟨A.torusField (-(P + Q)), (A.isRotation _).mem⟩),
        deformationAction ⟨A.torusField (-(P + Q)), (A.isRotation _).mem⟩ d' =
          deformationAction ⟨A.torusField (-(P + Q)), (A.isRotation _).mem⟩ d := by
    let w k := zeroWeight (A.torusField (-(P + Q))) (A.map.curve.node k).1 +
      zeroWeight (A.torusField (-(P + Q))) (A.map.curve.node k).2
    have hA := A.isRotation (-(P + Q))
    have h2 (d : Deformations A.map.curve) := (hA.mem_range_deformationAction.1 ⟨d, rfl⟩).1
    refine ⟨(0, fun k => (w k)⁻¹ • w k • d.2 k),
      hA.mem_range_deformationAction.2 ⟨rfl, fun k hk => ?_⟩,
      Prod.ext ((h2 _).trans (h2 d).symm) (funext fun k => ?_)⟩
    · change (w k)⁻¹ • w k • d.2 k = 0
      rw [show w k = 0 from hk, zero_smul, smul_zero]
    · change w k • (w k)⁻¹ • w k • d.2 k = w k • d.2 k
      obtain hk | hk := eq_or_ne (w k) 0
      · rw [hk, zero_smul, zero_smul]
      · rw [smul_inv_smul₀ hk]
  refine (hB.toReal hw).moving.congr (fun A =>
    { toFun := fun y => ⟨(⟨y.1.1, by
          obtain ⟨_, z, rfl⟩ := y
          exact ⟨Complex.I • z.1, map_smul _ _ _⟩⟩, fun j => discCoordinate j y.1), by
        obtain ⟨_, z, rfl⟩ := y
        obtain ⟨d, hd, h⟩ := h1 z.1
        refine ⟨(⟨d, hd⟩, fun j => discCoordinate j z), Prod.ext (Subtype.ext ?_)
          (funext fun j => Eq.trans ?_ (discCoordinate_joinDomainGenerator _ _ j z).symm)⟩
        · exact congrArg (Complex.I • ·) h
        · exact congrArg (Complex.I * ·) (add_mul _ _ _).symm⟩
      map_add' := fun _ _ => Subtype.ext (Prod.ext rfl (funext fun j => map_add _ _ _))
      map_smul' := fun _ _ => Subtype.ext (Prod.ext rfl (funext fun j => map_smul _ _ _))
      invFun := fun z => ⟨(z.1.1.1, fun j => (fun c : ℂ => c ⊗ₜ[ℂ] (1 : ℂ)) (z.1.2 j), 0), by
        obtain ⟨_, z, rfl⟩ := z
        refine ⟨(z.1.1, fun j => (fun c : ℂ => c ⊗ₜ[ℂ] (1 : ℂ)) (z.2 j), 0),
          Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl)⟩
        refine (TensorProduct.smul_tmul' (R := ℂ) _ _ _).trans (congrArg (· ⊗ₜ[ℂ] (1 : ℂ)) ?_)
        exact (mul_assoc _ _ _).trans (congrArg (Complex.I * ·) (add_mul _ _ _))⟩
      left_inv := fun y => Subtype.ext (Prod.ext rfl (Prod.ext (funext fun j => mul'_tmul_one _)
        (Subsingleton.elim _ _)))
      right_inv := fun z => Subtype.ext (Prod.ext rfl (funext fun j => mul_one (M := ℂ) _)) })
    (fun A y => Subtype.ext (Prod.ext rfl (funext fun j => ?_)))
    (fun I y => Subtype.ext (Prod.ext rfl (funext fun j => I.discCoordinate_pushDomain j y.1)))
    fun _ y y₀ => ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  exact (discCoordinate_joinDomainGenerator _ _ j y.1).trans
    (congrArg (Complex.I * ·) (add_mul _ _ _))

end GromovWitten.FixedMaps
