/-
One-cochains of the torus, the solid torus and the two-handle.
-/
import Canon.Lemmas.AlgebraicTopology.WindingClass
import Canon.Lemmas.FloerTheory.CobordismDegree.Handles.Pairing
import Canon.Lemmas.FundamentalGroup.TorusGenerators
import Canon.Lemmas.TopManifold.FlatModels

/-!
# One-cochains of the torus

A closed one-cochain of the torus with value zero on the two coordinate loops is exact.  It follows
that a one-cochain of the attaching part `S¹ × D²` of a handle which is closed on the torus can be
continued into the handle so that it is closed on `D² × S¹`.

## Main results

* `FloerTheory.CobordismDegree.exists_primitive_torus`: exactness on the torus.
* `FloerTheory.CobordismDegree.exists_handleCochain`: the continuation into the handle.
-/

open Set Metric AlgebraicTopology CategoryTheory Simplicial Opposite
open SingularSimplex
open FloerTheory.NegativeDefinite.TraceSquare

noncomputable section

namespace FloerTheory.CobordismDegree

variable {R : Type} [CommRing R] {A : Type} [AddCommGroup A] [Module R A]

/-- The pull-back of a pull-back is the pull-back along the composite. -/
theorem singularCochainMap_map {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (n : ℕ) (g : C(Y, Z)) (f : C(X, Y)) (φ : singularCochain Z A n) :
    singularCochainMap R A n f (singularCochainMap R A n g φ) =
      singularCochainMap R A n (g.comp f) φ :=
  (LinearMap.congr_fun (singularCochainMap_comp R A n g f) φ).symm

/-- A simplex in the range of an embedding is the image of a simplex. -/
theorem exists_simplex_map_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}
    (hf : Topology.IsEmbedding f) {n : ℕ} {σ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌}
    (hσ : ∀ t, toMap σ t ∈ range f) :
    ∃ τ, (TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌) τ = σ :=
  ⟨ofMap ⟨fun t => hf.toHomeomorph.symm ⟨toMap σ t, hσ t⟩, hf.toHomeomorph.symm.continuous.comp
    ((map_continuous _).subtype_mk _)⟩, ext_toMap fun t =>
      congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨toMap σ t, hσ t⟩)⟩

/-- The unit circle of the plane. -/
abbrev UnitCircle : Type := ↥(sphere (0 : Plane) 1)

/-- The circle of unit complex numbers as that of the plane. -/
def ofCircle : C(Circle, UnitCircle) :=
  ⟨Circle.homeomorphEuclideanSphere, Circle.homeomorphEuclideanSphere.continuous⟩

/-- The circle of unit complex numbers is read by the full turn. -/
theorem ofCircle_exp (t : ℝ) : ofCircle (Circle.exp (2 * Real.pi * t)) = circlePoint t := by
  refine Subtype.ext ?_
  rw [coe_circlePoint]
  show Complex.orthonormalBasisOneI.repr (Circle.exp (2 * Real.pi * t) : ℂ) = _
  ext i
  fin_cases i <;> simp [Complex.orthonormalBasisOneI_repr_apply, Circle.coe_exp,
    Complex.exp_re, Complex.exp_im]

/-- The first loop of the torus. -/
def torusLoopFst : C(ℝ, UnitCircle × UnitCircle) :=
  ⟨fun t => (circlePoint t, circlePoint 0), continuous_circlePoint.prodMk continuous_const⟩

/-- The second loop of the torus. -/
def torusLoopSnd : C(ℝ, UnitCircle × UnitCircle) :=
  ⟨fun t => (circlePoint 0, circlePoint t), continuous_const.prodMk continuous_circlePoint⟩

/-- A closed one-cochain of the torus with value zero on the two coordinate loops is exact. -/
theorem exists_primitive_torus {φ : singularCochain (UnitCircle × UnitCircle) A 1}
    (hφ : singularCoboundary R _ A 1 φ = 0) (h1 : φ (seg torusLoopFst 0 1) = 0)
    (h2 : φ (seg torusLoopSnd 0 1) = 0) :
    ∃ f : singularCochain (UnitCircle × UnitCircle) A 0, singularCoboundary R _ A 0 f = φ := by
  let e : C(Circle × Circle, UnitCircle × UnitCircle) := ofCircle.prodMap ofCircle
  let e' : C(UnitCircle × UnitCircle, Circle × Circle) :=
    ⟨Prod.map Circle.homeomorphEuclideanSphere.symm Circle.homeomorphEuclideanSphere.symm,
      Circle.homeomorphEuclideanSphere.symm.continuous.prodMap
        Circle.homeomorphEuclideanSphere.symm.continuous⟩
  have hee' : e.comp e' = ContinuousMap.id _ := ContinuousMap.ext fun p => Prod.ext
    (Circle.homeomorphEuclideanSphere.apply_symm_apply p.1)
    (Circle.homeomorphEuclideanSphere.apply_symm_apply p.2)
  have hψ : singularCochainMap R A 1 e φ ∈ SingularCochain.oneCocycles (Circle × Circle) A :=
    mem_oneCocycles_comap (R := R) (Z := univ) e (fun _ => mem_univ _) fun σ _ => congrFun hφ σ
  let l : Path ((1, 1) : Circle × Circle) (1, 1) :=
    { toFun := fun t => (1 * Circle.exp (2 * Real.pi * t), 1)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let m : Path ((1, 1) : Circle × Circle) (1, 1) :=
    { toFun := fun t => (1, 1 * Circle.exp (2 * Real.pi * t))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have e1 : ∀ t, ofCircle (1 * Circle.exp (2 * Real.pi * t)) = circlePoint t := fun t => by
    rw [one_mul, ofCircle_exp]
  have e0 : ofCircle 1 = circlePoint 0 := by
    rw [← ofCircle_exp, mul_zero, Circle.exp_zero]
  have hl : singularCochainMap R A 1 e φ (ofPath l) = 0 := by
    rw [singularCochainMap_apply, toSSet_map_ofPath, ← h1]
    refine congrArg φ (seg_eq_ofPath _ _ _ _ fun t => ?_).symm
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add]
    exact (Prod.ext (e1 t) e0).symm
  have hm : singularCochainMap R A 1 e φ (ofPath m) = 0 := by
    rw [singularCochainMap_apply, toSSet_map_ofPath, ← h2]
    refine congrArg φ (seg_eq_ofPath _ _ _ _ fun t => ?_).symm
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add]
    exact (Prod.ext e0 (e1 t)).symm
  have hloop : SingularCochain.loopHom ((1, 1) : Circle × Circle)
      ⟨singularCochainMap R A 1 e φ, hψ⟩ = 0 := by
    refine AddMonoidHom.ext fun α => ?_
    obtain ⟨p, q, hpq⟩ := FundamentalGroup.torus_exists_eq_zpow_mul_zpow 1 1 l m (fun t => rfl)
      (fun t => rfl) α.toMul
    rw [show α = p • Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) +
      q • Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)) from hpq,
      map_add, map_zsmul, map_zsmul, SingularCochain.loopHom_apply, SingularCochain.loopHom_apply]
    exact (congrArg₂ (· + ·) (congrArg (p • ·) hl) (congrArg (q • ·) hm)).trans (by simp)
  have hcob := SingularCochain.mem_oneCoboundaries_of_loopHom_eq_zero _ _ hloop
  obtain ⟨f, hf⟩ : ∃ f, singularCoboundary R _ A 0 f = singularCochainMap R A 1 e φ := by
    have h3 : singularCochainMap R A 1 e φ ∈ singularCoboundariesB R (Circle × Circle) A 1 := by
      rw [singularCoboundaries_one_eq]
      exact hcob
    exact h3
  refine ⟨singularCochainMap R A 0 e' f, ?_⟩
  rw [← singularCochainMap_singularCoboundary R A 0 e' f, hf, ← LinearMap.comp_apply,
    ← singularCochainMap_comp R A 1 e e', hee', singularCochainMap_id, LinearMap.id_apply]

variable (R) in
/-- A closed one-cochain of the circle with value one on the positive turn. -/
theorem exists_turnCochain : ∃ ω : singularCochain UnitCircle R 1,
    singularCoboundary R _ R 1 ω = 0 ∧ ω (seg ⟨circlePoint, continuous_circlePoint⟩ 0 1) = 1 := by
  let e' : C(UnitCircle, Circle) :=
    ⟨Circle.homeomorphEuclideanSphere.symm, Circle.homeomorphEuclideanSphere.symm.continuous⟩
  have h0 : circleCochain R (1 : R) ∈ singularCocyclesB R Circle R 1 := by
    rw [singularCocycles_one_eq]
    exact circleCochain_mem_oneCocycles R 1
  refine ⟨singularCochainMap R R 1 e' (circleCochain R 1), ?_, ?_⟩
  · rw [← singularCochainMap_singularCoboundary R R 1 e', mem_singularCocycles_iff.1 h0, map_zero]
  · rw [singularCochainMap_apply, map_seg_apply, seg_eq_ofPath _ _ _ (Circle.loop 0 1) fun t => ?_,
      circleCochain_ofPath, Circle.fundamentalGroupEquiv_loop]
    · simp
    · simp only [smul_eq_mul, mul_zero, mul_one, zero_add]
      show Circle.homeomorphEuclideanSphere.symm (circlePoint t) =
        Circle.exp (0 + (1 : ℤ) * t * (2 * Real.pi))
      rw [← ofCircle_exp]
      exact (Circle.homeomorphEuclideanSphere.symm_apply_apply _).trans
        (congrArg _ (by push_cast; ring))

/-- The part `S¹ × D²` of the boundary of the handle. -/
abbrev SolidTorus : Type := UnitCircle × ↥(closedBall (0 : Plane) 1)

/-- The part `S¹ × D²` in the handle. -/
def solidIncl : C(SolidTorus, ↥fullHandle) :=
  ⟨fun p => ⟨((p.1 : Plane), (p.2 : Plane)), sphere_subset_closedBall p.1.2, p.2.2⟩,
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩

/-- The circle in the disc. -/
def circleIncl : C(UnitCircle, ↥(closedBall (0 : Plane) 1)) :=
  ⟨inclusion sphere_subset_closedBall, continuous_inclusion _⟩

/-- The torus in the solid torus. -/
def torusIncl : C(UnitCircle × UnitCircle, SolidTorus) :=
  (ContinuousMap.id UnitCircle).prodMap circleIncl

/-- The inclusion of the circle in the disc is injective. -/
theorem circleIncl_injective : Function.Injective circleIncl :=
  inclusion_injective sphere_subset_closedBall

/-- The circle is embedded in the disc. -/
theorem isEmbedding_circleIncl : Topology.IsEmbedding circleIncl :=
  Topology.IsEmbedding.inclusion sphere_subset_closedBall

/-- The torus is embedded in the solid torus. -/
theorem isEmbedding_torusIncl : Topology.IsEmbedding torusIncl :=
  Topology.IsEmbedding.id.prodMap isEmbedding_circleIncl

/-- The inclusion of the torus in the solid torus is injective. -/
theorem torusIncl_injective : Function.Injective torusIncl :=
  isEmbedding_torusIncl.injective

/-- The handle off its middle disc, moved outwards. -/
def moveOut : C(↥offDisc, SolidTorus) :=
  ⟨fun q => (⟨‖(q : ↥fullHandle).1.1‖⁻¹ • (q : ↥fullHandle).1.1, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 q.2)])⟩,
        ⟨(q : ↥fullHandle).1.2, (q : ↥fullHandle).2.2⟩), by
    have h1 : Continuous fun q : ↥offDisc => ((q : ↥fullHandle) : Plane × Plane) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (Continuous.subtype_mk (((continuous_fst.comp h1).norm.inv₀ fun q =>
      norm_ne_zero_iff.2 q.2).smul (continuous_fst.comp h1)) _).prodMk
        ((continuous_snd.comp h1).subtype_mk _)⟩

/-- **A one-cochain of the handle from one of its attaching part.**  A one-cochain of `S¹ × D²`
which is closed on the torus differs off the middle disc, where it is moved outwards, by a closed
cochain from one which is closed on `D² × S¹`. -/
theorem exists_handleCochain {κ : singularCochain SolidTorus R 1}
    (hκ : singularCoboundary R _ R 1 (singularCochainMap R R 1 torusIncl κ) = 0) :
    ∃ β : singularCochain ↥fullHandle R 1,
      IsVanishingOn (singularCoboundary R _ R 1 β) {q | ‖(q : Plane × Plane).2‖ = 1} ∧
      singularCoboundary R _ R 1 (singularCochainMap R R 1 moveOut κ -
        singularCochainMap R R 1 ((ContinuousMap.id ↥fullHandle).restrict offDisc) β) = 0 := by
  obtain ⟨ω, hω, hω1⟩ := exists_turnCochain R
  set a := singularCochainMap R R 1 torusIncl κ (seg torusLoopFst 0 1)
  set b := singularCochainMap R R 1 torusIncl κ (seg torusLoopSnd 0 1)
  set ω' := singularCochainExtend R R 1 circleIncl ω
  have hω' : singularCochainMap R R 1 circleIncl ω' = ω :=
    singularCochainMap_singularCochainExtend 1 circleIncl circleIncl_injective ω
  let p₁ : C(SolidTorus, UnitCircle) := ContinuousMap.fst
  let p₂ : C(SolidTorus, ↥(closedBall (0 : Plane) 1)) := ContinuousMap.snd
  set κ' := κ - a • singularCochainMap R R 1 p₁ ω - b • singularCochainMap R R 1 p₂ ω' with hκ'
  -- on the torus it is exact
  have hω₁ : ω ∈ SingularCochain.oneCocycles UnitCircle R := by
    have h1 := mem_oneCocycles_comap (R := R) (ContinuousMap.id UnitCircle) (Z := univ) (φ := ω)
      (fun _ => mem_univ _) fun σ _ => congrFun hω σ
    rwa [singularCochainMap_id, LinearMap.id_apply] at h1
  let q₁ : C(UnitCircle × UnitCircle, UnitCircle) := ContinuousMap.fst
  let q₂ : C(UnitCircle × UnitCircle, UnitCircle) := ContinuousMap.snd
  have hT : singularCochainMap R R 1 torusIncl κ' = singularCochainMap R R 1 torusIncl κ -
      a • singularCochainMap R R 1 q₁ ω - b • singularCochainMap R R 1 q₂ ω := by
    have e₁ : singularCochainMap R R 1 torusIncl (singularCochainMap R R 1 p₁ ω) =
        singularCochainMap R R 1 q₁ ω := singularCochainMap_map 1 p₁ torusIncl ω
    have e₂ : singularCochainMap R R 1 torusIncl (singularCochainMap R R 1 p₂ ω') =
        singularCochainMap R R 1 q₂ ω := by
      rw [← hω', singularCochainMap_map 1 circleIncl q₂]
      exact singularCochainMap_map 1 p₂ torusIncl ω'
    rw [hκ', map_sub, map_sub, map_smul, map_smul, e₁, e₂]
  have hclosed : ∀ q : C(UnitCircle × UnitCircle, UnitCircle),
      singularCoboundary R _ R 1 (singularCochainMap R R 1 q ω) = 0 := fun q => by
    rw [← singularCochainMap_singularCoboundary R R 1 q, hω, map_zero]
  have hconst : ∀ g : C(ℝ, UnitCircle), (∀ s, g s = g 0) → ω (seg g 0 1) = 0 :=
    fun g hg => map_seg_eq_zero_of_const hω₁ g 0 1 fun s _ => hg _
  obtain ⟨f₀, hf₀⟩ := exists_primitive_torus (R := R) (φ := singularCochainMap R R 1 torusIncl κ')
    (by rw [hT, map_sub, map_sub, map_smul, map_smul, hclosed, hclosed, hκ]; simp)
    (by
      rw [hT]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [singularCochainMap_apply _ _ _ q₁, singularCochainMap_apply _ _ _ q₂, map_seg_apply,
        map_seg_apply, hconst (q₂.comp torusLoopFst) fun s => rfl]
      exact (congrArg (fun r => a - a * r - b * 0) hω1).trans (by ring))
    (by
      rw [hT]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [singularCochainMap_apply _ _ _ q₁, singularCochainMap_apply _ _ _ q₂, map_seg_apply,
        map_seg_apply, hconst (q₁.comp torusLoopSnd) fun s => rfl]
      exact (congrArg (fun r => b - a * 0 - b * r) hω1).trans (by ring))
  set f := singularCochainExtend R R 0 torusIncl f₀
  set κ₃ := κ' - singularCoboundary R _ R 0 f with hκ₃
  have hκ₃T : singularCochainMap R R 1 torusIncl κ₃ = 0 := by
    rw [hκ₃, map_sub, singularCochainMap_singularCoboundary R R 0 torusIncl f,
      singularCochainMap_singularCochainExtend 0 torusIncl torusIncl_injective, hf₀, sub_self]
  let s₂ : C(↥fullHandle, ↥(closedBall (0 : Plane) 1)) :=
    ⟨fun q => ⟨(q : Plane × Plane).2, q.2.2⟩,
      (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩
  let j : C(↥offDisc, ↥fullHandle) := (ContinuousMap.id ↥fullHandle).restrict offDisc
  set E := singularCochainExtend R R 1 j (singularCochainMap R R 1 moveOut κ₃) with hE
  have hEj : singularCochainMap R R 1 j E = singularCochainMap R R 1 moveOut κ₃ :=
    singularCochainMap_singularCochainExtend 1 j Subtype.val_injective _
  refine ⟨b • singularCochainMap R R 1 s₂ ω' + E, ?_, ?_⟩
  · rw [map_add, map_smul]
    refine IsVanishingOn.add (IsVanishingOn.smul _ fun σ hσ => ?_)
      (IsVanishingOn.singularCoboundary R fun σ hσ => ?_)
    · rw [← singularCochainMap_singularCoboundary R R 1 s₂ ω', singularCochainMap_apply]
      obtain ⟨τ, hτ⟩ := exists_simplex_map_eq isEmbedding_circleIncl
        (σ := (TopCat.toSSet.map (TopCat.ofHom s₂)).app (op ⦋2⦌) σ) fun t =>
          ⟨⟨_, mem_sphere_zero_iff_norm.2 (hσ t)⟩, rfl⟩
      have h0 : singularCochainMap R R 2 circleIncl (singularCoboundary R _ R 1 ω') τ = 0 := by
        rw [singularCochainMap_singularCoboundary R R 1 circleIncl ω', hω', hω]
        rfl
      rw [← hτ]
      exact h0
    · by_cases h : ∃ τ, (TopCat.toSSet.map (TopCat.ofHom j)).app (op ⦋1⦌) τ = σ
      · obtain ⟨τ, rfl⟩ := h
        rw [hE, singularCochainExtend_apply_map 1 j Subtype.val_injective, singularCochainMap_apply]
        obtain ⟨τ', hτ'⟩ := exists_simplex_map_eq isEmbedding_torusIncl
          (σ := (TopCat.toSSet.map (TopCat.ofHom moveOut)).app (op ⦋1⦌) τ) fun t =>
            ⟨((moveOut (toMap τ t)).1, ⟨_, mem_sphere_zero_iff_norm.2 (hσ t)⟩), rfl⟩
        rw [← hτ']
        exact congrFun hκ₃T τ'
      · exact singularCochainExtend_apply_of_not_exists 1 j _ σ h
  · have e₁ : singularCochainMap R R 1 moveOut κ - singularCochainMap R R 1 j
        (b • singularCochainMap R R 1 s₂ ω' + E) = singularCochainMap R R 1 moveOut
          (a • singularCochainMap R R 1 p₁ ω + singularCoboundary R _ R 0 f) := by
      have e₂ : singularCochainMap R R 1 j (singularCochainMap R R 1 s₂ ω') =
          singularCochainMap R R 1 moveOut (singularCochainMap R R 1 p₂ ω') :=
        (singularCochainMap_map 1 s₂ j ω').trans (singularCochainMap_map 1 p₂ moveOut ω').symm
      rw [map_add, map_smul, hEj, e₂, ← map_smul, ← map_add, ← map_sub, hκ₃, hκ']
      congr 1
      abel
    rw [e₁, ← singularCochainMap_singularCoboundary R R 1 moveOut, map_add, map_smul,
      singularCoboundary_sq_apply, ← singularCochainMap_singularCoboundary R R 1 p₁, hω]
    simp

end FloerTheory.CobordismDegree

end
