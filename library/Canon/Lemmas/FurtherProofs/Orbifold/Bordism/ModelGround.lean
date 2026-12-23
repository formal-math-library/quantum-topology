/-
Grounds with the bundle of a model connection.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeSphere
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.GlobalEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.SmallGround
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.StandardMetric
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.GlueRelative
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationAlgebra
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.MarkedMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.PositiveOver
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SameFrames
import Canon.Lemmas.FurtherProofs.SingularForms.FormIsomorphism
import Canon.Lemmas.FurtherProofs.SingularForms.LocalLinks
import Canon.Lemmas.FurtherProofs.SingularForms.MarkedGround
import Canon.Lemmas.FurtherProofs.SingularForms.MarkedSphere

/-!
# Grounds with the bundle of a model connection

Links in the 3-sphere which contain the same arc stand on one ground.  Near the arc its bundle is
that of a model connection, and off the arc the bundle is made of functions and forms.  Then the
bundle of each of the links is that of a model connection.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsModelled F Γ`: the bundle `F` is isomorphic to that
  of a model connection of the link with an arc `Γ`.
* `FurtherProofs.Orbifold.QuaternionBundle.IsModelledBy F Γ A`: it is isomorphic over the sphere
  to that of the model connection `A`.

## Main results

* `FurtherProofs.Orbifold.Ground.IsLink.mem_zeros_iff`: over the region of a ground all links
  agree.
* `FurtherProofs.Orbifold.exists_ground_of_isSphere`, `FurtherProofs.Orbifold.exists_ground`:
  the ground of a link with an arc.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Filter SingularInstanton Metric

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The bundle is isomorphic to that of a model connection of the link with an arc `Γ`. -/
def QuaternionBundle.IsModelled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3}
    (F : QuaternionBundle T) {n : ℕ} (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    Prop :=
  ∃ (ζ : SimpleFunction) (T' : MetricFrame (𝓡 3) (ConeSphere ζ) 3) (F' : QuaternionBundle T')
    (j : OpenPartialHomeomorph X (ConeSphere ζ)) (U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), F'.Presents Γ ∧
      j.source = univ ∧ j.target = univ ∧ T.IsPositive T' j ∧
      (∀ x p q, U x (p * q) = U x p * U x q) ∧ F.toMetricBundle.IsCovered F'.toMetricBundle j U

/-- The bundle of a link with the equations `C` is isomorphic over the sphere to that of the model
connection `A` of the link with an arc `Γ`. -/
def QuaternionBundle.IsModelledBy
    {C : ConeStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {T : MetricFrame (𝓡 3) (ConeManifold C) 3} (F : QuaternionBundle T) {n : ℕ}
    (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (A : Form) : Prop :=
  ∃ (ζ : SimpleFunction) (S R : Gram) (T' : MetricFrame (𝓡 3) (ConeSphere ζ) 3)
    (F' : QuaternionBundle T') (j : OpenPartialHomeomorph (ConeSphere ζ) (ConeManifold C))
    (U : ConeSphere ζ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), IsDefiningFunction Γ ζ.toFun ∧
      (∀ k, ∀ x ∈ C.source k,
        IsConformalAt (𝓡 3) (C.equation k) (fun y => ζ.toFun (toQuaternion y)) x) ∧
      IsSphere Γ.complement S A R F' (fun x => x.1) ∧ j.source = univ ∧ j.target = univ ∧
      (∀ x, j x = (toConeSphere ζ).symm x) ∧ T'.IsPositive T j ∧
      (∀ x p q, U x (p * q) = U x p * U x q) ∧ F'.toMetricBundle.IsCovered F.toMetricBundle j U

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A : Form}
  {ζ : SimpleFunction}

theorem QuaternionBundle.IsModelledBy.isModelled
    {C : ConeStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {T : MetricFrame (𝓡 3) (ConeManifold C) 3} {F : QuaternionBundle T} (h : F.IsModelledBy Γ A)
    (hA : IsSingularModel Γ A) : F.IsModelled Γ := by
  obtain ⟨ζ, S, R, T', F', j, U, hζ, -, hF', hjs, hjt, -, hj, hU, hF⟩ := h
  exact ⟨ζ, T', F', j.symm, _, hF'.presents hζ hA, hjt, hjs, hj.symm,
    fun x p q => (U (j.symm x)).injective (by simp [hU]), hF.symm⟩

/-- The double cover of the 3-sphere lies over it. -/
private theorem isOverSphere {G R : Gram} {T : MetricFrame (𝓡 3) (ConeSphere ζ) 3}
    {F : QuaternionBundle T} {V : Set ℍ[ℝ]} (hF : IsSphere V G A R F fun x => x.1) :
    T.IsOverSphere (toConeSphere ζ).symm := fun y hy =>
  ⟨(DoubleCover.isRootAt y).eventually_contMDiffAt_proj.self_of_nhds, hF.det_derivMatrix_pos hy⟩

/-- Off the arc the bundle of a model connection can be taken to be that of the forms.  The frames
are kept. -/
private theorem exists_bundle (hζ : IsDefiningFunction Γ ζ.toFun) (hA : IsSingularModel Γ A)
    {G R : Gram} {T : MetricFrame (𝓡 3) (ConeSphere ζ) 3} {F : QuaternionBundle T}
    (hF : IsSphere Γ.complement G A R F fun x => x.1) {K : Set (ConeSphere ζ)} (hK : IsClosed K)
    (hKΓ : ∀ x ∈ K, (toConeSphere ζ).symm x ∉ Γ.arc '' Icc 0 1) :
    ∃ (T₁ : MetricFrame (𝓡 3) (ConeSphere ζ) 3) (F₁ : QuaternionBundle T₁) (O : Set (ConeSphere ζ))
      (hO : IsOpen O) (f : ConeSphere ζ → ℍ[ℝ]), K ⊆ O ∧ T₁.IsIdentification T (.refl _) ∧
      T₁.IsOverSphere (toConeSphere ζ).symm ∧
      F.IsConjugation F₁ (.refl _) {x | x.1 ∈ Γ.complement} f ∧
      F₁.toMetricBundle.IsIdentification T₁.formAlgebra.toMetricBundle
        (OpenPartialHomeomorph.ofSet O hO) ∧
      ContinuousOn (fun x => (sphereRotor T₁ (toConeSphere ζ).symm x)⁻¹ * f x)
        (O ∩ {x | x.1 ∈ Γ.complement}) := by
  classical
  have hr := isOverSphere hF
  obtain ⟨O, hO, f, hKO, -, hf, hfp⟩ := F.exists_isConjugation_of_forall
    IsInvolutive.isLocallyDouble T.formAlgebra (j := .refl _) (V := {x | x.1 ∈ Γ.complement})
    hF.isThin.isNonseparating (fun y hy => mem_regular_coneSphere hζ hy)
    (fun x hx => hF.isSmoothAt_const hx.2)
    (ι := Unit) (P := fun _ => univ) (fun _ => isOpen_univ)
    (p := fun _ => sphereRotor T (toConeSphere ζ).symm)
    (fun _ x => norm_ne_zero_iff.1 (by simp [sphereRotor, norm_rotor]))
    (fun _ _ => (continuousOn_const (c := 1)).congr fun x _ =>
      inv_mul_cancel₀ (norm_ne_zero_iff.1 (by simp [sphereRotor, norm_rotor]))) hK.isCompact
    (subset_univ K) fun x hx => ⟨(), mem_univ x,
      hF.exists_isConjugation_formAlgebra hζ hA hr (j := .refl _)
        (fun x _ => ⟨_, isLift_refl x⟩) (mem_univ x) (hKΓ x hx)⟩
  obtain ⟨U, hU, hUm, hUf⟩ := (hf.of_eqOn (i := OpenPartialHomeomorph.ofSet O hO)
    (fun x hx => ⟨mem_univ x, hx⟩) fun _ _ => rfl).exists_isCovered
  obtain ⟨T₁, F₁, R₁, s, hs, hT₁, hRm, hF₁, hRU, hKs, hsO, hid⟩ :=
    MetricFrame.IsIdentification.exists_isIdentification (F := T.formAlgebra) (F₂ := F)
      (V := fun x => (U x).symm) F.toMetricBundle.isIdentification_refl.toIsIdentification hO
      (fun x p q => (U x).injective (by simp [hUm])) hU.symm hK hKO
  have h1 (x : ConeSphere ζ) : ∃ q : ℍ[ℝ], ‖q‖ = 1 ∧ (x ∈ O → x.1 ∈ Γ.complement → q = f x) ∧
      (x.1 ∈ Γ.complement → ∀ p, R₁ x p = q * p * q⁻¹) := by
    by_cases hx : x ∈ O ∧ x.1 ∈ Γ.complement
    · refine ⟨f x, hf.norm_eq_one x, fun _ _ => rfl, fun _ p => ?_⟩
      rw [hRU x hx.1 (mem_regular_coneSphere hζ (by rw [proj_lift]; exact hx.2)), ← hUf x hx]
      rfl
    · obtain ⟨u, -, hu⟩ := InstantonKnot.exists_conj_of_map_mul (P := ℝ) isOpen_univ convex_univ
        (τ := fun _ => R₁ x) (fun _ => hRm x) fun p => contDiffOn_const
      obtain ⟨h2, h3⟩ := hu 0 (mem_univ _)
      exact ⟨u 0, h2, fun h h' => (hx ⟨h, h'⟩).elim, fun _ => h3⟩
  choose g hg hgf hgR using h1
  have h1 := hr.of_isPositive hT₁.isPositive
  refine ⟨T₁, F₁, s, hs, g, hKs, hT₁, h1, ⟨hg, R₁, hF₁, hRm, fun x hx => hgR x hx.2⟩,
    (hid.symm.trans hid.toIsIdentification.formAlgebra_isIdentification).of_eqOnSource
      ⟨ext fun x => ⟨fun hx => ⟨hx, hx⟩, And.left⟩, fun _ _ => rfl⟩, ?_⟩
  refine (hfp ()).congr_mono (fun x hx => ?_) fun x hx => ⟨⟨mem_univ x, hsO hx.1⟩, hx.2⟩
  have h2 := sphereRotor_eq h1 hid.toIsIdentification (r' := (toConeSphere ζ).symm)
    (fun _ _ => rfl) (x := x) hx.1 (mem_regular_coneSphere hζ (by rw [proj_lift]; exact hx.2))
  change sphereRotor T₁ (toConeSphere ζ).symm x = _ at h2
  show (sphereRotor T₁ _ x)⁻¹ * g x = (sphereRotor T _ x)⁻¹ * f x
  rw [h2, hgf x (hsO hx.1) hx.2]

/-- Over the region every link is that of the ground. -/
theorem Ground.IsLink.mem_zeros_iff {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    {G : Ground Y} {C : ConeStructure (𝓡 3) Y} {T : MetricFrame (𝓡 3) (ConeManifold C) 3}
    {F : QuaternionBundle T} (h : G.IsLink F) {y : Y} (hy : y ∈ G.region) :
    y ∈ C.zeros ↔ y ∈ G.link.zeros := by
  obtain ⟨z, rfl⟩ := G.point.surjective y
  obtain ⟨e, he⟩ := h.isIdentification z ⟨mem_univ z, hy⟩
  obtain ⟨j, d, hd, hj⟩ := G.isLocalDiffeomorphAt z
  have h1 := he.toIsLift.mem_singularSet_iff
  have h2 := hd.mem_singularSet_iff
  rw [ConeManifold.singularSet_eq] at h1 h2
  rw [← hj.eq_of_nhds] at h2
  exact h1.trans h2.symm

/-- The bundle of the ground is isomorphic to `F`.  Off the core the isomorphism fits to the frames
of the forms. -/
private structure IsModelGround {T : MetricFrame (𝓡 3) (ConeSphere ζ) 3}
    (G : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (F : QuaternionBundle T)
    (i : OpenPartialHomeomorph (ConeSphere ζ) G.Space) (f : ConeSphere ζ → ℍ[ℝ]) : Prop where
  base_eq : G.base = sphereFrame
  zeros_eq : G.link.zeros = Γ.link.carrier
  arc_subset : Γ.arc '' Icc 0 1 ⊆ G.core
  source_eq : i.source = univ
  target_eq : i.target = univ
  exists_isLift (x : ConeSphere ζ) : ∃ e, OrbifoldSpace.IsLift (I := 𝓡 3) (I' := 𝓡 3) i x e
  point_apply (x : ConeSphere ζ) : G.point (i x) = (toConeSphere ζ).symm x
  isConjugation : F.IsConjugation G.bundle i {x | x.1 ∈ Γ.complement} f
  continuousOn : ContinuousOn (fun x => (sphereRotor G.frame G.point (i x))⁻¹ * f x)
    {x | x.1 ∈ Γ.complement ∧ (toConeSphere ζ).symm x ∈ G.region \ G.core}

/-- The ground with a smaller region. -/
private theorem IsModelGround.restrict {G : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {T : MetricFrame (𝓡 3) (ConeSphere ζ) 3} {F : QuaternionBundle T}
    {i : OpenPartialHomeomorph (ConeSphere ζ) G.Space} {f : ConeSphere ζ → ℍ[ℝ]}
    (hG : IsModelGround G Γ F i f) {U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hU : IsOpen U) (hGU : G.core ⊆ U) : IsModelGround (G.restrict hU hGU) Γ F i f :=
  { hG with continuousOn := hG.continuousOn.mono fun _ hx => ⟨hx.1, hx.2.1.1, hx.2.2⟩ }

/-- **Links on a ground.**  Their bundles are isomorphic to those of model connections. -/
private theorem isModelledBy {G : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {S R : Gram} {T : MetricFrame (𝓡 3) (ConeSphere ζ) 3} {F : QuaternionBundle T}
    {i : OpenPartialHomeomorph (ConeSphere ζ) G.Space} {f : ConeSphere ζ → ℍ[ℝ]}
    (hG : IsModelGround G Γ F i f) (hζ : IsDefiningFunction Γ ζ.toFun) (hA : IsSingularModel Γ A)
    (hF : IsSphere Γ.complement S A R F fun x => x.1)
    {C : ConeStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {T₁ : MetricFrame (𝓡 3) (ConeManifold C) 3} {F₁ : QuaternionBundle T₁} (h : G.IsLink F₁)
    {m : ℕ} {Γ' : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {A' : Form}
    (hA' : IsSingularModel Γ' A') (hC : C.zeros = Γ'.link.carrier)
    (ha : Γ'.arc '' Icc 0 1 = Γ.arc '' Icc 0 1) : F₁.IsModelledBy Γ' A' := by
  obtain ⟨ζ', hζ', hCζ⟩ := C.exists_isDefiningFunction hC
  obtain ⟨T', F', S', R', hF'⟩ := exists_isSphere hζ' hA'
  obtain ⟨j, hjs, hjt, hj, hjl⟩ := ConeManifold.exists_isLift_coneSphere hCζ
  have hz {q} (hq : q ∈ G.region) : q ∈ Γ'.link.carrier ↔ q ∈ Γ.link.carrier := by
    rw [← hC, ← hG.zeros_eq]
    exact h.mem_zeros_iff hq
  have hV {q} (hq : q ∈ G.region) : toQuaternion q ∈ Γ'.complement ↔
      toQuaternion q ∈ Γ.complement := and_congr_right fun _ => not_congr <| by
    rw [InstantonKnot.Model.toQuaternion_mem_singularSet,
      InstantonKnot.Model.toQuaternion_mem_singularSet, hz hq, ha]
  have hT₁ : T₁.IsOverSphere fun x => x := fun y hy =>
    ⟨ConeManifold.contMDiff_proj y, (hG.base_eq ▸ h.isPositiveOver) y hy⟩
  -- the map to the sphere of the ground
  let c : OpenPartialHomeomorph (ConeSphere ζ') (ConeSphere ζ) :=
    j.trans ((G.part C).symm.trans i.symm)
  have hjx (x) : x ∈ j.source := hjs ▸ mem_univ x
  have hi (y) : y ∈ i.target := hG.target_eq ▸ mem_univ y
  have hcs (x) (hx : j x ∈ G.region) : x ∈ c.source := ⟨hjx x, ⟨hx, mem_univ _⟩, hi _⟩
  have hic (x) : i (c x) = G.point.symm (j x) := i.right_inv (hi _)
  have hpj (x) : G.part C (i (c x)) = j x := by
    rw [hic]
    exact G.point.apply_symm_apply _
  have hr (x) (hx : j x ∈ G.region) : G.point (i (c x)) ∈ G.region := by
    rw [hic]
    exact (congrArg (· ∈ G.region) (G.point.apply_symm_apply _)).mpr hx
  have hqc (x) : (toConeSphere ζ).symm (c x) = (toConeSphere ζ').symm x := by
    rw [← hG.point_apply, hic, ← hj]
    exact G.point.apply_symm_apply _
  have hqx (x) : toQuaternion ((toConeSphere ζ').symm x) = x.1 :=
    congrArg Subtype.val ((toConeSphere ζ').apply_symm_apply x)
  have hc1 (x) : (c x).1 = x.1 := (congrArg Subtype.val
    ((toConeSphere ζ).apply_symm_apply (c x))).symm.trans
      ((congrArg (fun y => (toConeSphere ζ y).1) (hqc x)).trans (hqx x))
  have hcl (x) (hx : x ∈ c.source) :
      ∃ e, OrbifoldSpace.IsLift (I := 𝓡 3) (I' := 𝓡 3) c x e := by
    obtain ⟨e, he⟩ := hjl x
    obtain ⟨d, hd⟩ := h.isIdentification.symm (j x) hx.2.1
    obtain ⟨b, hb⟩ := hG.exists_isLift (c x)
    have hb' := hb.symm
    rw [hic] at hb'
    exact ⟨_, he.trans (hd.toIsLift.trans hb')⟩
  have hcV (x) (hx : j x ∈ G.region) (hxV : x.1 ∈ Γ'.complement) : (c x).1 ∈ Γ.complement := by
    rw [hj] at hx
    rw [hc1, ← hqx]
    exact (hV hx).1 ((hqx x).symm ▸ hxV)
  -- the unit quaternions over the region and off the core
  let P (b : Bool) : Set (ConeSphere ζ') := j ⁻¹' (cond b G.region G.coreᶜ)
  let p (b : Bool) (x : ConeSphere ζ') : ℍ[ℝ] :=
    cond b (f (c x)) (sphereRotor T₁ (fun y => y) (j x))
  have hjc : Continuous j := hj ▸ (toConeSphere ζ').symm.continuous
  have hP (b) : IsOpen (P b) := by
    cases b
    exacts [G.isClosed_core.isOpen_compl.preimage hjc, G.isOpen_region.preimage hjc]
  have hp0 (b x) : p b x ≠ 0 := by
    cases b
    exacts [norm_ne_zero_iff.1 (by simp [p, sphereRotor, norm_rotor]), hG.isConjugation.ne_zero _]
  have hpp : ContinuousOn (fun x => (p false x)⁻¹ * p true x)
      (P false ∩ P true ∩ {x | x.1 ∈ Γ'.complement}) := by
    refine (hG.continuousOn.comp (c.continuousOn.mono fun x hx => hcs x hx.1.2) fun x hx =>
      ⟨hcV x hx.1.2 hx.2, (hqc x).symm ▸ hj ▸ ⟨hx.1.2, hx.1.1⟩⟩).congr fun x hx => ?_
    obtain ⟨e, he⟩ := hG.exists_isLift (c x)
    have h1 := sphereRotor_eq hT₁ h.isIdentification (r' := G.point) (fun _ _ => rfl) (x := i (c x))
      ⟨mem_univ _, hr x hx.1.2⟩ (he.apply_lift ▸ (he.mem_regular_iff he.lift_mem_source).2
        (mem_regular_coneSphere hζ (by rw [proj_lift]; exact hcV x hx.1.2 hx.2)))
    rw [hpj] at h1
    show (sphereRotor T₁ _ (j x))⁻¹ * _ = _
    rw [h1]
    rfl
  obtain ⟨O, hO, g, hO1, -, hg, -⟩ := F'.exists_isConjugation_of_forall
    IsInvolutive.isLocallyDouble F₁ (j := j) (V := {x | x.1 ∈ Γ'.complement})
    hF'.isThin.isNonseparating (fun y hy => mem_regular_coneSphere hζ' hy)
    (fun x hx => hF'.isSmoothAt_const hx.2) hP hp0
    (by
      have h1 (b) {s} : ContinuousOn (fun x => (p b x)⁻¹ * p b x) s :=
        (continuousOn_const (c := 1)).congr fun x _ => inv_mul_cancel₀ (hp0 b x)
      rintro (_ | _) (_ | _)
      · exact h1 _
      · exact hpp
      · refine ((hpp.mono fun x hx => ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩).inv₀ fun x _ =>
          mul_ne_zero (inv_ne_zero (hp0 _ x)) (hp0 _ x)).congr fun x _ => by simp
      · exact h1 _) isCompact_univ (fun x _ => hjx x) fun x _ => by
    by_cases hx : j x ∈ G.region
    · obtain ⟨B, hB, g, hxB, hg, hgc⟩ := hF'.exists_isConjugation_near hζ' hA' hF hA (j := c) hcl
        (fun x _ => hc1 x) (q := (toConeSphere ζ').symm x) (by
          filter_upwards [G.isOpen_region.mem_nhds (hj ▸ hx)] with y hy
          exact ⟨hz hy, ha ▸ Iff.rfl⟩) (hcs x hx) (hqx x).symm
      refine ⟨true, hx, B ∩ P true, hB.inter (hP true), fun y => f (c y) * g y, ⟨hxB, hx⟩, ?_, ?_⟩
      · exact ((hg.trans hG.isConjugation fun y hy => hcV y hy.1.1.2.1.1 hy.2).trans_agreesAlong
          h.agreesAlong_part).of_eqOn (fun y hy => ⟨⟨⟨hcs y hy.2.2, hy.2.1⟩,
            hG.source_eq ▸ mem_univ _⟩, mem_univ _, hr y hy.2.2⟩) fun y _ => (hpj y).symm
      · exact (hgc.mono fun y hy => ⟨hy.1.1, hy.2⟩).congr fun y _ =>
          inv_mul_cancel_left₀ (hp0 true y) (g y)
    · have hx' : j x ∉ G.core := fun h => hx (G.core_subset h)
      obtain ⟨B, hB, g, hxB, hg, hgc⟩ := hF'.exists_isConjugation_formAlgebra hζ' hA' hT₁ (j := j)
        (fun x _ => hjl x) (hjx x) fun h => hx' (hG.arc_subset (ha ▸ hj ▸ h))
      exact ⟨false, hx', B ∩ P false, hB.inter (hP false), g, ⟨hxB, hx'⟩,
        (hg.trans_agreesAlong h.agreesAlong.symm).of_eqOn
          (fun y hy => ⟨⟨hy.1, hy.2.1⟩, hy.2.2⟩) fun _ _ => rfl,
        hgc.mono fun y hy => ⟨hy.1.1, hy.2⟩⟩
  obtain ⟨U, hU, hmul, -⟩ := (hg.of_eqOn (i := j) (fun x _ => ⟨hjx x, hO1 (mem_univ x)⟩)
    fun _ _ => rfl).exists_isCovered
  have hj1 : T'.IsPositive T₁ j := MetricFrame.isPositive_of_over (S := sphereFrame)
    (r := fun y => y) (fun x _ => congrFun hj x)
    (fun y hy => (hT₁ y hy).1.mdifferentiableAt (by simp)) (fun y hy => (hT₁ y hy).2)
    (fun y hy => hF'.det_derivMatrix_pos hy) fun x _ => hjl x
  exact ⟨ζ', S', R', T', F', j, U, hζ', hCζ, hF', hjs, hjt, congrFun hj, hj1, hmul, hU⟩

/-- **Grounds for a link with an arc.**  The arc lies in the core, a given closed set in the region,
and the bundles of all links with this arc which stand on the ground, also with a smaller region,
are those of model connections.  The bundle of the ground is isomorphic to the given one and has the
same frames. -/
theorem exists_ground_of_isSphere (hζ : IsDefiningFunction Γ ζ.toFun) (hA : IsSingularModel Γ A)
    {S R : Gram} {T : MetricFrame (𝓡 3) (ConeSphere ζ) 3} {F : QuaternionBundle T}
    (hF : IsSphere Γ.complement S A R F fun x => x.1)
    {C : ConeStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : C.zeros = Γ.link.carrier) (hCζ : ∀ k, ∀ x ∈ C.source k,
      IsConformalAt (𝓡 3) (C.equation k) (fun y => ζ.toFun (toQuaternion y)) x)
    {O₁ K O : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hO₁ : IsOpen O₁)
    (hΓ : Γ.arc '' Icc 0 1 ⊆ O₁) (hK : IsClosed K) (hO : IsOpen O)
    (hKO : Γ.arc '' Icc 0 1 ∪ K ⊆ O) :
    ∃ (G : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (i : OpenPartialHomeomorph (ConeSphere ζ) G.Space) (U : ConeSphere ζ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
      (G.base = sphereFrame ∧ G.link = C ∧ Γ.arc '' Icc 0 1 ⊆ interior G.core ∧ G.core ⊆ O₁ ∧
        K ⊆ G.region ∧ closure G.region ⊆ O ∧
        G.bundle.toMetricBundle.IsIdentification G.frame.formAlgebra.toMetricBundle
          (OpenPartialHomeomorph.ofSet (G.point ⁻¹' (G.region \ G.core))
            ((G.isOpen_region.sdiff G.isClosed_core).preimage G.point.continuous)) ∧
        ∀ {U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hU : IsOpen U) (hGU : G.core ⊆ U)
          {C' : ConeStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
          {T : MetricFrame (𝓡 3) (ConeManifold C') 3} {F : QuaternionBundle T},
          (G.restrict hU hGU).IsLink F →
          ∀ {m : ℕ} {Γ' : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {A' : Form},
          IsSingularModel Γ' A' → C'.zeros = Γ'.link.carrier →
          Γ'.arc '' Icc 0 1 = Γ.arc '' Icc 0 1 → F.IsModelledBy Γ' A') ∧
      i.source = univ ∧ (∀ x, G.point (i x) = (toConeSphere ζ).symm x) ∧
      G.frame.IsIdentification T i.symm ∧ (∀ x p q, U x (p * q) = U x p * U x q) ∧
        F.toMetricBundle.IsCovered G.bundle.toMetricBundle i U ∧
      ∃ f, G.IsMarkedBy (Γ.arc '' Icc 0 1) f := by
  obtain ⟨j, -, -, hj, hjl⟩ := ConeManifold.exists_isLift_coneSphere hCζ
  obtain ⟨U₁, hU₁, hΓ₁, h1⟩ := normal_exists_closure_subset
    (isCompact_Icc.image Γ.contMDiff_arc.continuous).isClosed (hO₁.inter hO)
    (subset_inter hΓ (subset_union_left.trans hKO))
  obtain ⟨U₂, hU₂, h12, h2⟩ := normal_exists_closure_subset (isClosed_closure.union hK) hO
    (union_subset (h1.trans inter_subset_right) (subset_union_right.trans hKO))
  have hq : Continuous (toConeSphere ζ).symm := (toConeSphere ζ).symm.continuous
  obtain ⟨T₁, F₁, O₂, hO₂, f, hUO, hT, hT₁, hf, hid, hfp⟩ := exists_bundle hζ hA hF
    (K := (toConeSphere ζ).symm ⁻¹' (closure U₂ \ U₁)) ((isClosed_closure.sdiff hU₁).preimage hq)
    fun x hx h => hx.2 (hΓ₁ h)
  have hUO' : (toConeSphere ζ).symm ⁻¹' (U₂ \ closure U₁) ⊆ O₂ := fun x hx =>
    hUO ⟨subset_closure hx.1, fun h => hx.2 (subset_closure h)⟩
  have hU := (hU₂.sdiff (isClosed_closure (s := U₁))).preimage hq
  have hid' : F₁.toMetricBundle.IsIdentification T₁.formAlgebra.toMetricBundle
      (OpenPartialHomeomorph.ofSet _ hU) :=
    (hid.restrOpen hU).of_eqOnSource ⟨(inter_eq_right.2 hUO').symm, fun _ _ => rfl⟩
  let G : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    { base := sphereFrame
      link := C
      Space := ConeSphere ζ
      point := (toConeSphere ζ).symm
      isLocalDiffeomorphAt x := by
        obtain ⟨e, he⟩ := hjl x
        exact ⟨j, e, he, .of_eq hj.symm⟩
      frame := T₁
      det_pos hy := (hT₁ _ hy).2
      bundle := F₁
      core := closure U₁
      isClosed_core := isClosed_closure
      region := U₂
      isOpen_region := hU₂
      core_subset := subset_union_left.trans h12
      agreesAlong := ⟨hid'.toIsIdentification.isPositive, hid'.isCovered⟩ }
  have hG : IsModelGround G Γ F (.refl _) f :=
    { base_eq := rfl
      zeros_eq := hC
      arc_subset := hΓ₁.trans subset_closure
      source_eq := rfl
      target_eq := rfl
      exists_isLift x := ⟨_, isLift_refl x⟩
      point_apply _ := rfl
      isConjugation := hf
      continuousOn := hfp.mono fun x hx => ⟨hUO' hx.2, hx.1⟩ }
  obtain ⟨U, hFU, hUm, -⟩ := hf.exists_isCovered
  refine ⟨G, .refl _, U, ⟨rfl, rfl, hΓ₁.trans (interior_maximal subset_closure hU₁),
    h1.trans inter_subset_left, subset_union_right.trans h12, h2, hid',
    fun hV hGV _ _ _ h _ _ _ hA' hC' ha =>
      isModelledBy (hG.restrict hV hGV) hζ hA hF h hA' hC' ha⟩, rfl, fun _ => rfl, hT, hUm, hFU,
    f, ?_⟩
  have hw := compl_singularSet_union_arc hζ
  exact
    { subset_core := hG.arc_subset
      isMarked := by simpa using (hF.isMarked hζ hA).map (j := .refl _) rfl (hw ▸ hf)
      continuousOn := hG.continuousOn.mono fun x hx => ⟨hw.le fun h => h.elim hx.2 fun h =>
        hx.1.2 (hG.arc_subset h), hx.1⟩ }

/-- **Grounds for a link with an arc.**  The arc lies in the core, and the bundles of all links with
this arc which stand on the ground, also with a smaller region, are those of model connections. -/
theorem exists_ground (hA : IsSingularModel Γ A)
    {C : ConeStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : C.zeros = Γ.link.carrier) {O : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hO : IsOpen O) (hΓ : Γ.arc '' Icc 0 1 ⊆ O) :
    ∃ G : Ground (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), G.base = sphereFrame ∧ G.link = C ∧
      Γ.arc '' Icc 0 1 ⊆ interior G.core ∧ closure G.region ⊆ O ∧
      G.bundle.toMetricBundle.IsIdentification G.frame.formAlgebra.toMetricBundle
        (OpenPartialHomeomorph.ofSet (G.point ⁻¹' (G.region \ G.core))
          ((G.isOpen_region.sdiff G.isClosed_core).preimage G.point.continuous)) ∧
      ∀ {U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hU : IsOpen U) (hGU : G.core ⊆ U)
        {C' : ConeStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
        {T : MetricFrame (𝓡 3) (ConeManifold C') 3} {F : QuaternionBundle T},
        (G.restrict hU hGU).IsLink F →
        ∀ {m : ℕ} {Γ' : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {A' : Form},
        IsSingularModel Γ' A' → C'.zeros = Γ'.link.carrier →
        Γ'.arc '' Icc 0 1 = Γ.arc '' Icc 0 1 → F.IsModelledBy Γ' A' := by
  obtain ⟨ζ, hζ, hCζ⟩ := C.exists_isDefiningFunction hC
  obtain ⟨T, F, S, R, hF⟩ := exists_isSphere hζ hA
  obtain ⟨G, -, -, ⟨h1, h2, h3, -, -, h4⟩, -⟩ := exists_ground_of_isSphere hζ hA hF hC hCζ hO hΓ
    isClosed_empty hO (union_subset hΓ (empty_subset _))
  exact ⟨G, h1, h2, h3, h4⟩

end FurtherProofs.Orbifold
