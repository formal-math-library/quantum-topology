/-
A knot that bounds a flat disc in the 4-ball is solvable at every level.
-/
import Canon.Lemmas.Knot.Solvable.H1Bordism
import Canon.Lemmas.Knot.Solvable.MeridianClass
import Canon.Lemmas.Knot.Solvable.Proofs.FlatDiscFraming
import Canon.Lemmas.Knot.Solvable.Proofs.FlatMeridian
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.RelativeCohomology.CupComm
import Canon.Lemmas.SingularCohomology.TwoCocycleExact

/-!
# Knots that bound flat discs are solvable

Let `ν : D² × ℂ → B⁴` be a flat disc in the 4-ball which restricts over the boundary of the disc to
a smooth tube of a knot `K`.  The exterior of the disc is a solution of every level for the
zero surgery on `K`: its boundary is the exterior of `K` with the solid torus `ν (D² × S¹)` glued
to it, and it has the homology of a circle, carried by a meridian.

## Main results

* `Knot.FlatDisc.isH1Bordism_exterior`, `Knot.FlatDisc.isSolvable`.
-/

open AlgebraicTopology CategoryTheory Metric Set SingularHomology Topology TopManifold
open scoped Manifold

noncomputable section

namespace Knot.FlatDisc

variable {ν : closedBall (0 : ℂ) 1 × ℂ → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The exterior of a flat disc is a spin 4-manifold. -/
theorem isSpinFourManifold_exterior (hν : IsOpenEmbedding ν) :
    IsSpinFourManifold (exterior ν) := by
  refine ⟨isTopologicalManifold_exterior hν, compactSpace_exterior hν,
    nonempty_orientation_exterior hν, fun φ hφ => ?_⟩
  have := pathConnectedSpace_exterior hν
  have h2 : Subsingleton ((singularChainsOver (ZMod 2) (exterior ν)).homology 2) :=
    subsingleton_homology_exterior (ModuleCat.of (ZMod 2) (ULift.{0} (ZMod 2))) hν le_rfl
  have : Module.Projective (ZMod 2) ((singularChainsOver (ZMod 2) (exterior ν)).homology 1) :=
    Module.Projective.of_free
  obtain ⟨ψ, hψ⟩ := exists_singularCoboundary_eq_of_homology_two (ZMod 2) (exterior ν) (ZMod 2)
    h2 hφ.2
  have hφ' : φ ∈ relativeCoboundaries (ZMod 2) (exterior ν) (ZMod 2) (∅ : Set _) 2 := by
    refine mem_relativeCoboundaries_succ_iff.2 ⟨ψ, ?_, hψ⟩
    rw [mem_relativeCochains_iff_forall]
    exact fun σ hσ => (hσ (Classical.arbitrary _)).elim
  obtain ⟨θ, hθ, h⟩ := exists_coboundaryTo_eq_cochainCup_left
    (LinearMap.mul (ZMod 2) (ZMod 2)) hφ' hφ
  exact mem_relativeCoboundaries_iff.2 ⟨θ, hθ.2, h⟩

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K}

/-- The point of the closed disc with a given argument on its boundary. -/
def rim (u : Circle) : closedBall (0 : ℂ) 1 :=
  ⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩

/-- The flat disc `ν` restricts to the tube `T` over the boundary of the disc. -/
def Restricts (ν : closedBall (0 : ℂ) 1 × ℂ → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (T : Tube K) : Prop :=
  ∀ t w, (ν (rim (Circle.exp t), w) : EuclideanSpace ℝ (Fin 4)) = T 0 (t, w)

/-- A point of the disc bundle on the 3-sphere lies in the tube. -/
theorem exists_apply_eq (hν : IsOpenEmbedding ν) (hT : Restricts ν T)
    {p : closedBall (0 : ℂ) 1 × ℂ} (hp : ‖(ν p : EuclideanSpace ℝ (Fin 4))‖ = 1) :
    ∃ t, p.1 = rim (Circle.exp t) ∧ (ν p : EuclideanSpace ℝ (Fin 4)) = T 0 (t, p.2) := by
  have h := (norm_apply_eq_one_iff hν p).1 hp
  have h1 : p.1 = rim (Circle.exp (Complex.arg p.1)) :=
    Subtype.ext (congrArg Subtype.val (Circle.exp_arg ⟨p.1, mem_sphere_zero_iff_norm.2 h⟩)).symm
  exact ⟨_, h1, by rw [← hT, ← h1]⟩

/-- A point of the 3-sphere, as a point of the 4-ball. -/
def toBall (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨x, sphere_subset_closedBall x.2⟩

/-- The exterior of the flat disc meets the 3-sphere in the exterior of the tube. -/
theorem toBall_mem_exterior_iff (hν : IsOpenEmbedding ν) (hT : Restricts ν T)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} : toBall x ∈ exterior ν ↔ x ∈ T.exterior := by
  rw [exterior, Tube.exterior, mem_compl_iff, mem_compl_iff, not_iff_not, Tube.openTube, mem_iUnion]
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨t, -, h'⟩ := exists_apply_eq hν hT (p := p)
      (by rw [h]; exact mem_sphere_zero_iff_norm.1 x.2)
    exact ⟨0, (t, p.2), ⟨mem_univ _, mem_ball_zero_iff.2 hp⟩,
      Subtype.ext (h'.symm.trans (congrArg Subtype.val h))⟩
  · rintro ⟨i, ⟨t, w⟩, hw, h⟩
    rw [Subsingleton.elim i 0] at h
    exact ⟨(rim (Circle.exp t), w), mem_ball_zero_iff.1 hw.2,
      Subtype.ext ((hT t w).trans (congrArg Subtype.val h))⟩

/-- The exterior of the tube, in the boundary of the exterior of the flat disc. -/
def exteriorMap (hν : IsOpenEmbedding ν) (hT : Restricts ν T) (x : T.exterior) :
    boundary 4 (exterior ν) :=
  ⟨⟨toBall x, (toBall_mem_exterior_iff hν hT).2 x.2⟩,
    (mem_boundary_exterior_iff hν _).2 (Or.inl (mem_sphere_zero_iff_norm.1 x.1.2))⟩

/-- The circle bundle of the flat disc, in the boundary of its exterior. -/
def torusMap (hν : IsOpenEmbedding ν) (q : closedBall (0 : ℂ) 1 × Circle) :
    boundary 4 (exterior ν) :=
  ⟨⟨ν (q.1, q.2), (apply_mem_exterior_iff hν).2 (Circle.norm_coe q.2).ge⟩,
    (mem_boundary_exterior_iff hν _).2 (Or.inr ⟨_, Circle.norm_coe q.2, rfl⟩)⟩

theorem isClosedEmbedding_exteriorMap (hν : IsOpenEmbedding ν) (hT : Restricts ν T) :
    IsClosedEmbedding (exteriorMap hν hT) := by
  have := isCompact_iff_compactSpace.1 T.isCompact_exterior
  refine Continuous.isClosedEmbedding ?_ fun x y h => Subtype.ext (Subtype.ext ?_)
  · exact Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _) _
  · exact congrArg (fun z : boundary 4 (exterior ν) => (z.1.1.1 : EuclideanSpace ℝ (Fin 4))) h

theorem isClosedEmbedding_torusMap (hν : IsOpenEmbedding ν) : IsClosedEmbedding (torusMap hν) := by
  refine Continuous.isClosedEmbedding ?_ fun x y h => ?_
  · exact Continuous.subtype_mk (Continuous.subtype_mk (hν.continuous.comp (by fun_prop)) _) _
  · have h1 := hν.injective (congrArg (fun z : boundary 4 (exterior ν) => z.1.1) h)
    exact Prod.ext (Prod.ext_iff.1 h1).1 (Circle.ext (Prod.ext_iff.1 h1).2)

/-- The boundary torus of the tube is that of the circle bundle of the flat disc. -/
theorem exteriorMap_eq_torusMap_iff (hν : IsOpenEmbedding ν) (hT : Restricts ν T) {x : T.exterior}
    {q : closedBall (0 : ℂ) 1 × Circle} :
    exteriorMap hν hT x = torusMap hν q ↔
      ∃ t, q.1 = rim (Circle.exp t) ∧
        (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T 0 (t, q.2) := by
  constructor
  · intro h
    have h1 : (x : EuclideanSpace ℝ (Fin 4)) = ν (q.1, q.2) :=
      congrArg (fun z : boundary 4 (exterior ν) => (z.1.1.1 : EuclideanSpace ℝ (Fin 4))) h
    obtain ⟨t, ht, h2⟩ := exists_apply_eq hν hT (p := (q.1, q.2))
      (by rw [← h1]; exact mem_sphere_zero_iff_norm.1 x.1.2)
    exact ⟨t, ht, Subtype.ext (h1.trans h2)⟩
  · rintro ⟨t, ht, h⟩
    refine Subtype.ext (Subtype.ext (Subtype.ext ?_))
    show (x : EuclideanSpace ℝ (Fin 4)) = ν (q.1, q.2)
    rw [ht, hT, ← h]

/-- **The boundary of the exterior of a flat disc is the surgery** along the framing of the tube to
which the disc restricts. -/
theorem isDehnSurgeryVia_boundary (hν : IsOpenEmbedding ν) (hT : Restricts ν T) :
    Manifold3.IsDehnSurgeryVia T (fun _ => 0) (fun _ => 1) (exteriorMap hν hT)
      fun _ => torusMap hν := by
  have hmem : ∀ x : T.exterior, (∃ q, exteriorMap hν hT x = torusMap hν q) ↔
      (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ T.boundaryTorus 0 := fun x => by
    constructor
    · rintro ⟨q, hq⟩
      obtain ⟨t, -, h⟩ := (exteriorMap_eq_torusMap_iff hν hT).1 hq
      exact ⟨(t, q.2), ⟨mem_univ _, mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)⟩, h.symm⟩
    · rintro ⟨⟨t, w⟩, hw, h⟩
      exact ⟨(rim (Circle.exp t), ⟨w, hw.2⟩),
        (exteriorMap_eq_torusMap_iff hν hT).2 ⟨t, rfl, h.symm⟩⟩
  refine ⟨fun i u => ⟨Manifold3.tubeCurve T i 0 1 u, Manifold3.tubeCurve_mem_exterior T i 0 1 u⟩,
    fun i u => rfl, isClosedEmbedding_exteriorMap hν hT, fun _ => isClosedEmbedding_torusMap hν,
    fun i k h => absurd (Subsingleton.elim i k) h, eq_univ_of_forall fun x => ?_, fun i => ?_,
    fun i => ?_, fun i u => ?_⟩
  · rcases (mem_boundary_exterior_iff hν x.1).1 x.2 with h | ⟨p, hp, h⟩
    · exact Or.inl ⟨⟨⟨x.1.1, mem_sphere_zero_iff_norm.2 h⟩,
        (toBall_mem_exterior_iff hν hT).1 x.1.2⟩, rfl⟩
    · exact Or.inr (mem_iUnion.2 ⟨0, (p.1, ⟨p.2, mem_sphere_zero_iff_norm.2 hp⟩),
        Subtype.ext (Subtype.ext h)⟩)
  · rw [Subsingleton.elim i 0]
    ext y
    constructor
    · rintro ⟨⟨x, rfl⟩, q, hq⟩
      exact ⟨x, (hmem x).1 ⟨q, hq.symm⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨q, hq⟩ := (hmem x).2 hx
      exact ⟨⟨x, rfl⟩, q, hq.symm⟩
  · rw [Subsingleton.elim i 0]
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      have h1 : q.1 = rim (Circle.exp (Complex.arg q.1)) := Subtype.ext
        (congrArg Subtype.val (Circle.exp_arg ⟨q.1, mem_sphere_zero_iff_norm.2 hq⟩)).symm
      have hx : T 0 (Complex.arg q.1, (q.2 : ℂ)) ∈ T.boundaryTorus 0 :=
        ⟨_, ⟨mem_univ _, mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)⟩, rfl⟩
      exact ⟨⟨_, T.boundaryTorus_subset_exterior 0 hx⟩, hx,
        (exteriorMap_eq_torusMap_iff hν hT).2 ⟨_, h1, rfl⟩⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨q, hq⟩ := (hmem x).2 hx
      obtain ⟨t, h1, -⟩ := (exteriorMap_eq_torusMap_iff hν hT).1 hq
      exact ⟨q, by rw [mem_ofPred_eq, h1]; exact Circle.norm_coe _, hq.symm⟩
  · refine ((exteriorMap_eq_torusMap_iff hν hT).2 ⟨Complex.arg u, ?_, ?_⟩).symm
    · exact Subtype.ext (congrArg Subtype.val (Circle.exp_arg u)).symm
    · simp [Manifold3.tubeCurve, Manifold3.solidTorusMeridian, Subsingleton.elim i 0]

/-- The tube to which a flat disc restricts is zero-framed. -/
theorem isZeroFramed (hν : IsOpenEmbedding ν) (hT : Restricts ν T) : T.IsZeroFramed := by
  classical
  let D : ℂ × ℂ → EuclideanSpace ℝ (Fin 4) := fun p =>
    if h : p.1 ∈ closedBall (0 : ℂ) 1 then ν (⟨p.1, h⟩, p.2) else 0
  have hD : ∀ z : closedBall (0 : ℂ) 1, ∀ w, D (z, w) = ν (z, w) := fun z w => dif_pos z.2
  refine T.isZeroFramed_of_discTube D one_pos ?_ ?_ (fun z w hz _ => ?_) fun t w _ => ?_
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (hν.continuous.comp (by fun_prop :
      Continuous fun q : closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1 =>
        ((⟨q.1.1, q.2.1⟩, q.1.2) : closedBall (0 : ℂ) 1 × ℂ)))).congr fun q => ?_
    exact (hD ⟨q.1.1, q.2.1⟩ q.1.2).symm
  · rintro ⟨z, w⟩ ⟨hz, -⟩ ⟨z', w'⟩ ⟨hz', -⟩ h
    rw [hD ⟨z, hz⟩, hD ⟨z', hz'⟩] at h
    have h1 := Prod.ext_iff.1 (hν.injective (Subtype.ext h))
    exact Prod.ext (congrArg Subtype.val h1.1) h1.2
  · rw [hD ⟨z, mem_closedBall_zero_iff.2 hz.le⟩]
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 (ν _).2) fun h => ?_
    exact hz.ne ((norm_apply_eq_one_iff hν _).1 h)
  · exact (hD (rim (Circle.exp t)) w).trans (hT t w)

/-- **The exterior of a flat disc is an `H₁`-bordism** for the zero surgery on the boundary. -/
theorem isH1Bordism_exterior (hν : IsOpenEmbedding ν) (hT : Restricts ν T) :
    IsH1Bordism (⟨Subtype.val, continuous_subtype_val⟩ :
      C(boundary 4 (exterior ν), exterior ν)) := by
  have := pathConnectedSpace_exterior hν
  refine ⟨isSpinFourManifold_exterior hν, inferInstance, .subtypeVal, Subtype.range_coe, ?_⟩
  let μ : C(Circle, T.exterior) :=
    ⟨fun u => ⟨T 0 (0, (u : ℂ)), T.boundaryTorus_subset_exterior 0
      ⟨_, ⟨mem_univ _, mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)⟩, rfl⟩⟩,
      ((T.contMDiff 0).continuous.comp (by fun_prop)).subtype_mk _⟩
  let j : C(T.exterior, boundary 4 (exterior ν)) :=
    ⟨exteriorMap hν hT, (isClosedEmbedding_exteriorMap hν hT).continuous⟩
  have hd := isDehnSurgeryVia_boundary hν hT
  have h1 : Function.Bijective (integralH1.map (j.comp μ)) :=
    hd.bijective_map_meridian hd.isDehnSurgery (isZeroFramed hν hT) μ (fun _ => rfl) _ fun _ => rfl
  refine (Function.Bijective.of_comp_iff _ h1).1 ?_
  have h2 : (⟨Subtype.val, continuous_subtype_val⟩ :
      C(boundary 4 (exterior ν), exterior ν)).comp (j.comp μ) = meridian hν (rim (Circle.exp 0)) :=
    ContinuousMap.ext fun u => Subtype.ext (Subtype.ext (hT 0 u).symm)
  have h3 : Function.Bijective (integralH1.map (meridian hν (rim (Circle.exp 0)))) :=
    bijective_map_meridian (ModuleCat.of ℤ (ULift.{0} ℤ)) hν 1 _
  rw [← h2, integralH1.map_comp] at h3
  exact h3

/-- **A knot that bounds a flat disc in the 4-ball is solvable at every level**, the disc being
given with a trivialised neighbourhood that restricts to a smooth tube of the knot. -/
theorem isSolvable (hν : IsOpenEmbedding ν) (hT : Restricts ν T) (m : ℕ) : IsSolvable m K :=
  have := subsingleton_homology_exterior (ModuleCat.of ℤ (ULift.{0} ℤ)) hν le_rfl
  ⟨T, _, _, _, _, _, isZeroFramed hν hT, (isDehnSurgeryVia_boundary hν hT).isDehnSurgery,
    (isH1Bordism_exterior hν hT).isSolution m⟩

end Knot.FlatDisc
