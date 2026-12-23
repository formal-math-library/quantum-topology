/-
The first Betti number of a filling.
-/
import Canon.Lemmas.CassonGordon.ZeroSurgery.TubeFilling
import Canon.Lemmas.Clasper.DualSurgery
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Moves
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.PieceClass
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Classes
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.LinkDrilling

/-!
# The first Betti number of a filling
-/

open scoped Manifold ContDiff
open Knot Module Set SeibergWitten.TorsionSide SingularHomology Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

section Algebra

variable {R G H : Type*} [CommRing R] [IsDomain R] [AddCommGroup G] [Module R G]
  [AddCommGroup H] [Module R H] {f : G →ₗ[R] H} {m : G}

/-- The rank of a module from that of the quotient by the multiples of an element. -/
theorem finrank_add_finrank_span [Module.Finite R H] (hf : Function.Surjective f)
    (hm : LinearMap.ker f = R ∙ m) : finrank R H + finrank R (R ∙ m) = finrank R G := by
  have : Module.Finite R (G ⧸ R ∙ m) := .equiv (hm ▸ (f.quotKerEquivOfSurjective hf).symm)
  have := Module.Finite.of_submodule_quotient (R ∙ m)
  rw [← hm, ← (f.quotKerEquivOfSurjective hf).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

/-- The multiples of a torsion element. -/
theorem finrank_span_eq_zero {k : R} (hk : k ≠ 0) (h : k • m = 0) : finrank R (R ∙ m) = 0 := by
  refine finrank_eq_zero_iff.2 fun x => ⟨k, hk, ?_⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 x.2
  exact Subtype.ext (by rw [Submodule.coe_smul, ← hr, smul_comm, h, smul_zero, Submodule.coe_zero])

/-- The multiples of an element without torsion. -/
theorem finrank_span_eq_one (h : ∀ k : R, k • m = 0 → k = 0) : finrank R (R ∙ m) = 1 := by
  have h1 : LinearIndependent R fun _ : Unit => m := linearIndependent_iff'.2 fun s g hg i hi => by
    obtain rfl : s = {i} := Finset.eq_singleton_iff_unique_mem.2 ⟨hi, fun _ _ => rfl⟩
    exact h _ (by simpa using hg)
  have h2 := finrank_span_eq_card h1
  rwa [range_const, Fintype.card_unit] at h2

end Algebra

section Filling

variable {A Z : Type} [TopologicalSpace A] [TopologicalSpace Z] {t : C(Circle × ℂ, A)}
  {i : C(Z, A)} {m : C(Circle, Z)}

/-- The first homology of a space is that of the complement of the core of an open tube, modulo the
class of the meridian. -/
theorem surjective_and_ker_map [PathConnectedSpace Z] (ht : IsOpenEmbedding t)
    (hi : IsOpenEmbedding i) (hr : range i = (range fun z : Circle => t (z, 0))ᶜ)
    (hm : ∀ θ : Circle, i (m θ) = t (1, θ)) :
    Function.Surjective (integralH1.map i) ∧ LinearMap.ker (integralH1.map i) =
      ℤ ∙ integralH1.map m integralH1.circleGenerator := by
  let e : Z ≃ₜ range i := hi.isEmbedding.toHomeomorph
  have hrel (q : Circle × ℂ) : t q ∈ range i ↔ q.2 ≠ 0 := by
    rw [hr, mem_compl_iff, not_iff_not]
    exact ⟨fun ⟨z, hz⟩ => congrArg Prod.snd (ht.injective hz).symm, fun h => ⟨q.1, by rw [← h]⟩⟩
  have hcov (x : A) (hx : x ∉ range i) : x ∈ range t := by
    rw [hr, notMem_compl_iff] at hx
    exact range_comp_subset_range _ t hx
  have : PathConnectedSpace (range i) := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_range i.continuous)
  have he : i = (CassonGordon.inclusion (range i)).comp (e : C(Z, range i)) := rfl
  have hs : (e.symm : C(range i, Z)).comp (e : C(Z, range i)) = .id _ :=
    ContinuousMap.ext e.symm_apply_apply
  let γ : C(Circle, Circle × ℂ) := ⟨fun z => (1, z), by fun_prop⟩
  have hγ : i.comp m = t.comp γ := ContinuousMap.ext hm
  have h0 : integralH1.map i (integralH1.map m integralH1.circleGenerator) = 0 := by
    rw [← integralH1.map_comp_apply, hγ, integralH1.map_eq_zero_of_homotopic_const (y := t (1, 0))
      ((ContinuousMap.Homotopic.refl t).comp (homotopic_zeroSection γ)), LinearMap.zero_apply]
  refine ⟨fun x => ?_,
    le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 h0)⟩
  · obtain ⟨y, rfl⟩ := CassonGordon.surjective_map_inclusion ht hi.isOpen_range hrel hcov x
    refine ⟨integralH1.map (e.symm : C(range i, Z)) y, ?_⟩
    rw [← integralH1.map_comp_apply]
    exact congrArg (fun f => integralH1.map f y)
      (ContinuousMap.ext fun z => congrArg Subtype.val (e.apply_symm_apply z))
  · rw [LinearMap.mem_ker, he, integralH1.map_comp_apply] at hx
    obtain ⟨k, hk⟩ :=
      CassonGordon.exists_eq_zsmul_of_map_inclusion_eq_zero ht hi.isOpen_range hrel hcov hx
    have h1 : CassonGordon.meridianCurve hrel = (e : C(Z, range i)).comp m :=
      ContinuousMap.ext fun θ => Subtype.ext (hm θ).symm
    have h2 := congrArg (integralH1.map (e.symm : C(range i, Z))) hk
    rw [h1, map_zsmul, ← integralH1.map_comp_apply, ← integralH1.map_comp_apply,
      ← ContinuousMap.comp_assoc, hs, integralH1.map_id, ContinuousMap.id_comp] at h2
    exact Submodule.mem_span_singleton.2 ⟨k, (Int.cast_smul_eq_zsmul ℤ k _).trans h2.symm⟩

/-- The first Betti number of a filling depends on whether the meridian is torsion. -/
theorem finrank_integralH1_of_tube [PathConnectedSpace Z] [Module.Finite ℤ (integralH1 A)]
    (ht : IsOpenEmbedding t) (hi : IsOpenEmbedding i)
    (hr : range i = (range fun z : Circle => t (z, 0))ᶜ)
    (hm : ∀ θ : Circle, i (m θ) = t (1, θ)) :
    (IsOfFinAddOrder (integralH1.map m integralH1.circleGenerator) →
      finrank ℤ (integralH1 A) = finrank ℤ (integralH1 Z)) ∧
    (¬IsOfFinAddOrder (integralH1.map m integralH1.circleGenerator) →
      finrank ℤ (integralH1 A) + 1 = finrank ℤ (integralH1 Z)) := by
  obtain ⟨h1, h2⟩ := surjective_and_ker_map ht hi hr hm
  have h3 := finrank_add_finrank_span h1 h2
  rw [isOfFinAddOrder_iff_zsmul_eq_zero]
  refine ⟨fun ⟨k, hk, hk'⟩ => ?_, fun h => ?_⟩
  · rwa [finrank_span_eq_zero hk ((Int.cast_smul_eq_zsmul ℤ k _).trans hk'), add_zero] at h3
  · rwa [finrank_span_eq_one fun k hk => by_contra fun hk0 =>
      h ⟨k, hk0, (Int.cast_smul_eq_zsmul ℤ k _).symm.trans hk⟩] at h3

/-- The first Betti number of a filling of a manifold with torus ends. -/
theorem finrank_filling {E : TorusManifold} [PathConnectedSpace E.carrier] {i : C(E.carrier, A)}
    {m : C(Circle, E.carrier)} (ht : IsOpenEmbedding t) (hi : IsOpenEmbedding i)
    (hr : range i = (range fun z : Circle => t (z, 0))ᶜ)
    (hm : ∀ θ : Circle, i (m θ) = t (1, θ)) {c : E.H}
    (hc : E.classMap (integralH1.map m integralH1.circleGenerator) = c) :
    (c = 0 → finrank ℤ (integralH1 A) = finrank ℤ (integralH1 E.carrier)) ∧
    (c ≠ 0 → finrank ℤ (integralH1 A) + 1 = finrank ℤ (integralH1 E.carrier)) := by
  have := E.finite_integralH1
  have : Module.Finite ℤ (integralH1 A) :=
    .of_surjective _ (surjective_and_ker_map ht hi hr hm).1
  have h1 : c = 0 ↔ IsOfFinAddOrder (integralH1.map m integralH1.circleGenerator) :=
    hc ▸ QuotientAddGroup.eq_zero_iff _
  have h2 := finrank_integralH1_of_tube ht hi hr hm
  exact ⟨fun h => h2.1 (h1.1 h), fun h => h2.2 (mt h1.2 h)⟩

end Filling

section Surgery

variable {Y Z : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] {oY : Manifold.Orientation (𝓡 3) Y} {oZ : Manifold.Orientation (𝓡 3) Z}
  {κ : ℝ × ℂ → Y} {f : Y → Z} {ν : ℝ × ℂ → Z}

/-- The new solid torus of a surgery, on the circle times the plane. -/
theorem exists_newTube
    (h : Clasper.IsFramedSurgery oY (fun _ : Unit => κ) oZ f fun _ => ν) :
    ∃ τ : C(Circle × ℂ, Z), IsOpenEmbedding τ ∧
      ∀ (t : ℝ) (w : ℂ), τ (Circle.exp t, w) = ν (t, OpenPartialHomeomorph.univUnitBall w) := by
  obtain ⟨-, -, -, -, hν, -, hinj, -⟩ := id h
  let B := OpenPartialHomeomorph.univUnitBall (E := ℂ)
  have hB : ∀ w, B w ∈ Metric.ball (0 : ℂ) 1 := fun w => B.map_source (mem_univ w)
  have hB' : Continuous B := by
    have := B.continuousOn
    rwa [show B.source = univ from rfl, continuousOn_univ] at this
  let q : ℝ × ℂ → Circle × ℂ := Prod.map Circle.exp id
  have hq : IsOpenQuotientMap q :=
    IsOpenQuotientMap.prodMap ⟨fun z => ⟨Complex.arg z, Circle.exp_arg z⟩, Circle.exp.continuous,
      (Manifold.isLocalDiffeomorph_circleExp (n := ∞)).isOpenMap⟩ .id
  have hτ : ∀ (t : ℝ) (w : ℂ), ν (Complex.arg (Circle.exp t), B w) = ν (t, B w) := fun t w =>
    (hinj () () _ ⟨mem_univ _, hB w⟩ _ ⟨mem_univ _, hB w⟩).2 ⟨rfl, rfl, by
      simpa using congrArg Subtype.val (Circle.exp_arg (Circle.exp t))⟩
  let τ : Circle × ℂ → Z := fun p => ν (Complex.arg p.1, B p.2)
  have hc : τ ∘ q = ν ∘ fun p => (p.1, B p.2) := funext fun p => hτ p.1 p.2
  have hcont : Continuous τ := by
    rw [hq.isQuotientMap.continuous_iff, hc, ← continuousOn_univ]
    exact (hν ()).continuousOn.comp (continuous_fst.prodMk (hB'.comp continuous_snd)).continuousOn
      fun p _ => ⟨mem_univ _, hB p.2⟩
  refine ⟨⟨τ, hcont⟩, .of_continuous_injective_isOpenMap hcont ?_ fun U hU => ?_, hτ⟩
  · intro p p' hp
    obtain ⟨-, h1, h2⟩ := (hinj () () _ ⟨mem_univ _, hB p.2⟩ _ ⟨mem_univ _, hB p'.2⟩).1 hp
    refine Prod.ext ?_ (B.injOn (mem_univ p.2) (mem_univ p'.2) h1)
    rw [← Circle.exp_arg p.1, ← Circle.exp_arg p'.1]
    exact Subtype.ext (by simpa only [Circle.coe_exp] using h2)
  · have h1 := h.isOpen_image_newTube ()
      (((OpenPartialHomeomorph.refl ℝ).prod B).isOpen_image_of_subset_source
        (hU.preimage hq.continuous) fun p _ => ⟨mem_univ _, mem_univ _⟩) (by
      rintro _ ⟨p, -, rfl⟩
      exact ⟨mem_univ _, hB p.2⟩)
    rwa [← image_comp, show ν ∘ (OpenPartialHomeomorph.refl ℝ).prod B = τ ∘ q from hc.symm,
      image_comp, image_preimage_eq U hq.surjective] at h1

variable [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y] {K : Link (𝓡 3) Y 1} (T : Tube K)

/-- The first Betti numbers of a manifold and of the complement of a knot. -/
theorem finrank_integralH1_linkPiece (oY : Manifold.Orientation (𝓡 3) Y)
    [PathConnectedSpace (linkPiece T oY).carrier] :
    (linkMeridian T oY 0 = 0 →
      finrank ℤ (integralH1 Y) = finrank ℤ (integralH1 (linkPiece T oY).carrier)) ∧
    (linkMeridian T oY 0 ≠ 0 →
      finrank ℤ (integralH1 Y) + 1 = finrank ℤ (integralH1 (linkPiece T oY).carrier)) := by
  refine finrank_filling (t := (TorusTubes.ofTube T oY).tube 0)
    (i := (Drilling.linkPiece T oY).incl)
    (m := ((linkPiece T oY).torus (0 : Fin 1)).comp meridianCurve)
    ((TorusTubes.ofTube T oY).isOpenEmbedding_tube 0)
    (Drilling.linkPiece T oY).isOpenEmbedding_incl ?_ (fun θ => ?_) ?_
  · refine (Drilling.linkPiece T oY).range_incl.trans (congrArg compl ?_)
    refine Subset.antisymm (iUnion_subset fun i => ?_) ?_
    · rintro _ ⟨⟨z, w⟩, hw, rfl⟩
      obtain rfl : w = 0 := hw
      obtain rfl := Subsingleton.elim i 0
      exact ⟨z, rfl⟩
    · rintro _ ⟨z, rfl⟩
      exact mem_iUnion.2 ⟨0, (z, 0), rfl, rfl⟩
  · refine congrArg (T 0) (Prod.ext rfl ?_)
    simp [meridianCurve, zeroSection]
  · rw [linkMeridian, ← integralH1.map_comp_apply]

/-- The curve that runs once along the parallel and `k` times along the meridian. -/
theorem map_slope (k : ℤ) : integralH1.map
    (⟨fun z => (z, z ^ k), by fun_prop⟩ : C(Circle, Torus)) integralH1.circleGenerator =
      integralH1.map parallelCurve integralH1.circleGenerator +
        k • integralH1.map meridianCurve integralH1.circleGenerator := by
  refine (integralH1.map_fst_add_map_snd _).symm.trans (congrArg₂ _ ?_ ?_)
  · rw [← integralH1.map_comp_apply]
    rfl
  · rw [← integralH1.map_comp_apply, ← map_zsmul, ← integralH1.map_zpowMap_circleGenerator,
      ← integralH1.map_comp_apply]
    rfl

/-- The first Betti numbers of the result of a surgery and of the complement of the knot. -/
theorem finrank_integralH1_surgery [PathConnectedSpace (linkPiece T oY).carrier] {k : ℤ}
    (h : Clasper.IsFramedSurgery oY (fun _ : Unit => turnedTube (T 0) k) oZ f fun _ => ν) :
    (linkParallel T oY 0 + k • linkMeridian T oY 0 = 0 →
      finrank ℤ (integralH1 Z) = finrank ℤ (integralH1 (linkPiece T oY).carrier)) ∧
    (linkParallel T oY 0 + k • linkMeridian T oY 0 ≠ 0 →
      finrank ℤ (integralH1 Z) + 1 = finrank ℤ (integralH1 (linkPiece T oY).carrier)) := by
  obtain ⟨τ, hτ, hτν⟩ := exists_newTube h
  have hcores : (Clasper.GraphClasper.tubeCores fun _ : Unit => turnedTube (T 0) k) =
      K.carrier := by
    refine (iUnion_const _).trans (Subset.antisymm ?_ (iUnion_subset fun i => ?_))
    · rintro _ ⟨t, rfl⟩
      refine mem_iUnion.2 ⟨0, t, ?_⟩
      rw [← T.core]
      simp [turnedTube]
    · rintro _ ⟨t, rfl⟩
      obtain rfl := Subsingleton.elim i 0
      refine ⟨t, ?_⟩
      rw [← T.core]
      simp [turnedTube]
  have hK : ∀ x : K.complement, x.1 ∈
      (Clasper.GraphClasper.tubeCores fun _ : Unit => turnedTube (T 0) k)ᶜ := fun x => by
    rw [hcores]
    exact x.2
  have hcont : Continuous fun x : K.complement => f x.1 :=
    h.2.1.continuousOn.comp_continuous continuous_subtype_val hK
  have hrange : range (fun x : K.complement => f x.1) = (range fun z : Circle => τ (z, 0))ᶜ := by
    have h1 := h.image_compl_tubeCores_eq
    rw [hcores] at h1
    rw [show range (fun x : K.complement => f x.1) = f '' K.carrierᶜ from by
      rw [image_eq_range]
      rfl, h1]
    refine congrArg compl ((iUnion_const _).trans (Subset.antisymm ?_ ?_))
    · rintro _ ⟨t, rfl⟩
      refine ⟨Circle.exp t, ?_⟩
      simp [hτν]
    · rintro _ ⟨z, rfl⟩
      refine ⟨Complex.arg z, ?_⟩
      have h2 := hτν (Complex.arg z) 0
      rw [Circle.exp_arg, OpenPartialHomeomorph.univUnitBall_apply_zero] at h2
      exact h2.symm
  have hmer : ∀ θ : Circle, f (punctMap T 0 ((θ, θ ^ k), Real.log √2)) = τ (1, θ) := fun θ => by
    have h1 := h.2.2.2.2.2.2.2.2.2 () (Complex.arg θ) 0 (√2)⁻¹ (by
      refine ⟨by positivity, inv_lt_one_of_one_lt₀ ?_⟩
      rw [Real.lt_sqrt zero_le_one]
      norm_num)
    have h2 : Complex.exp ((Complex.arg θ : ℝ) * Complex.I) = θ := by
      rw [← Circle.coe_exp, Circle.exp_arg]
    have h3 : punctMap T 0 ((θ, θ ^ k), Real.log √2) = turnedTube (T 0) k
        (Complex.arg θ, ((√2)⁻¹ : ℝ) * Complex.exp ((0 : ℝ) * Complex.I)) := by
      refine congrArg (T 0) (Prod.ext rfl ?_)
      change Real.exp (-Real.log √2) • ((θ ^ k : Circle) : ℂ) =
        ((√2)⁻¹ : ℝ) * Complex.exp ((0 : ℝ) * Complex.I) *
          Complex.exp ((k * Complex.arg θ : ℝ) * Complex.I)
      have h4 : (θ : ℂ) ^ k = Complex.exp (k * (Complex.arg θ * Complex.I)) := by
        rw [Complex.exp_int_mul, h2]
      rw [Real.exp_neg, Real.exp_log (by positivity), Circle.coe_zpow, h4]
      simp [mul_assoc]
    have h4 := hτν 0 θ
    rw [Circle.exp_zero, OpenPartialHomeomorph.univUnitBall_apply, Circle.norm_coe] at h4
    rw [h3, h4]
    refine h1.trans (congrArg ν (Prod.ext (neg_zero (G := ℝ)) ?_))
    change ((√2)⁻¹ : ℝ) * Complex.exp ((Complex.arg θ : ℝ) * Complex.I) = _
    rw [h2]
    norm_num
  refine finrank_filling (t := τ) (i := ⟨fun x : K.complement => f x.1, hcont⟩)
    (m := ((linkPiece T oY).torusEnd (0 : Fin 1)).comp
      ⟨fun z => ((z, z ^ k), Real.log √2), by fun_prop⟩) hτ
    (.of_continuous_injective_isOpenMap hcont
      (fun x y hxy => Subtype.ext (h.2.2.1 (hK x) (hK y) hxy)) fun U hU => ?_) hrange hmer ?_
  · have h1 := h.isOpen_image (K.complement.2.isOpenMap_subtype_val U hU) (by
      rintro _ ⟨x, -, rfl⟩
      exact hK x)
    exact image_comp f Subtype.val U ▸ h1
  · have h1 : (((linkPiece T oY).torusEnd (0 : Fin 1)).comp
        ⟨fun z => ((z, z ^ k), Real.log √2), by fun_prop⟩).Homotopic
          (((linkPiece T oY).torus (0 : Fin 1)).comp ⟨fun z => (z, z ^ k), by fun_prop⟩) :=
      (ContinuousMap.Homotopic.refl ((linkPiece T oY).torusEnd (0 : Fin 1))).comp
        (homotopic_zeroSection _)
    rw [integralH1.map_eq_of_homotopic h1, integralH1.map_comp_apply, map_slope, map_add, map_add,
      map_zsmul, map_zsmul]
    rfl

end Surgery

end FurtherProofs.InstantonKnot
