import Canon.Lemmas.Bordism.Higher.Calculus
import Canon.Lemmas.FurtherNotions.SingularManifold.Links
import Canon.Lemmas.FurtherNotions.SingularManifold.Placed
import Canon.Lemmas.FurtherNotions.SingularManifold.SubmanifoldCharts

/-!
# The open strata of a bordism with singularities as manifolds

A stratum of a vertex tuple is the graph of a structure on a submanifold with corners.  So its part
off the walls is a smooth manifold with a structure in the bundle of the codimension, and the space
glued from the strata is a space with strata.

## Main results

* `CobordismSingularities.exists_openStratum`: the open strata of a tuple are smooth manifolds.
* `CobordismSingularities.exists_stratifiedFrames`: the glued space is a space with strata.
-/

open Bundle Function HigherBord Set Topology

open scoped ContDiff Manifold

namespace CobordismSingularities

/-- Extension by zero is continuous. -/
theorem continuous_extendZero (r : ℕ) : Continuous (extendZero r) := by
  refine continuous_pi fun q => ?_
  by_cases hq : q < r
  · simpa [extendZero, hq] using continuous_apply (⟨q, hq⟩ : Fin r)
  · simpa [extendZero, hq] using continuous_const

variable {n k m : ℕ} {K : Fin n → ℕ}

/-- The open strata of a vertex tuple are smooth manifolds with a structure, embedded with charts
that extend, and the graph of the stratum consists over them of the tangent vectors with their
values. -/
theorem exists_openStratum {X : StructuredShape n k} (p : X.Tuple m K 0) (β : Fin m)
    (j : Fin (k + 1)) {Y : Type} [TopologicalSpace Y] {pt : Y → TotalInf n 0} (hpt : IsEmbedding pt)
    (hrange : range pt = {x | x ∈ p.pointSets β j ∧ ConeSpace.IsOffWalls k j x}) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin (n - (j : ℕ)))) Y)
      (_ : IsManifold (𝓡 (n - (j : ℕ))) ∞ Y)
      (F : TangentBundle (𝓡 (n - (j : ℕ))) Y → (X.bundle j).Total) (r : ℕ)
      (Φ : Y → (Fin r → ℝ) × (Fin n → ℝ)), Continuous F ∧
      (∀ y, ∃ (a : (X.bundle j).Base)
        (e : TangentSpace (𝓡 (n - (j : ℕ))) y ≃ₗ[ℝ] (X.bundle j).Fiber a),
        ∀ v, F ⟨y, v⟩ = ⟨a, e v⟩) ∧ IsEmbedding Φ ∧
      ContMDiff (𝓡 (n - (j : ℕ))) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ Φ ∧
      (∀ y, Injective (mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) Φ y)) ∧
      (∀ y, ∃ A : (Fin r → ℝ) × (Fin n → ℝ) → EuclideanSpace ℝ (Fin (n - j)),
        ContDiff ℝ ∞ A ∧ ∀ y', chartAt (EuclideanSpace ℝ (Fin (n - (j : ℕ)))) y y' = A (Φ y')) ∧
      (∀ y, pt y = (extendZero r (Φ y).1, (Φ y).2, ExtSimplex.vertex 0)) ∧
      ∀ y (q : (ℕ → ℝ) × (Fin n → ℝ)) (z : (X.bundle j).Total),
        (((pt y, q), z) : X.Graph j 0) ∈ p.strata j β ↔
        ∃ v : TangentSpace (𝓡 (n - (j : ℕ))) y, z = F ⟨y, v⟩ ∧
          q = (extendZero r (mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) Φ y v).1,
            (mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) Φ y v).2) := by
  obtain ⟨r, σ, -, hσ⟩ := p.2.1 j
  obtain ⟨-, -, F₀, hF₀, hlin, hG⟩ := hσ β
  change p.strata j β = _ at hG
  -- the points of `Y` in the double of the stratum
  let T : Y → Total r n 0 := fun y => (fun c => (pt y).1 c, (pt y).2.1, ExtSimplex.vertex 0)
  have hT : ∀ y, T y ∈ (σ β).M ∧ (∀ q : Fin r, (q : ℕ) < k - (j : ℕ) → 0 ≤ (T y).1 q) ∧
      pt y = (T y).toInf := by
    intro y
    obtain ⟨⟨z, hz, hzy⟩, -⟩ := hrange.subset ⟨y, rfl⟩
    rw [hG] at hz
    obtain ⟨q, rfl⟩ := hz
    have h1 : pt y = q.1.1.toInf := hzy.symm
    have h2 : T y = q.1.1 := by
      refine Prod.ext (funext fun c => ?_) (Prod.ext ?_ (Subsingleton.elim _ _))
      · show (pt y).1 c = _
        rw [h1]
        exact dif_pos c.2
      · show (pt y).2.1 = _
        rw [h1]
        rfl
    rw [h2]
    exact ⟨q.2.1.1, q.2.2, h1⟩
  let W : Set (Ambient r n 0) :=
    {x | ∀ i : Fin k, (j : ℕ) ≤ i → 0 < extendZero r x.1 (radialCoord k i)}
  have hW : IsOpen W := by
    have h1 : ∀ q, Continuous fun x : Ambient r n 0 => extendZero r x.1 q := fun q =>
      (continuous_pi_iff.1 (continuous_extendZero r) q).comp continuous_fst
    simp only [W, ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_lt continuous_const (h1 _)
  have hcoord : ∀ i : Fin k, (j : ℕ) ≤ i → radialCoord k i < k - (j : ℕ) := fun i hi => by
    have := i.isLt
    unfold radialCoord
    omega
  have hcont : Continuous T := by
    have h1 := continuous_pi_iff.1 (continuous_fst.comp hpt.continuous)
    exact (continuous_pi fun c : Fin r => h1 c).prodMk
      ((continuous_fst.comp (continuous_snd.comp hpt.continuous)).prodMk continuous_const)
  have hemb : IsEmbedding fun y => (T y).toAmbient := by
    refine .of_comp (g := fun x : Ambient r n 0 => (extendZero r x.1, x.2))
      (Total.continuous_toAmbient.comp hcont)
      (((continuous_extendZero r).comp continuous_fst).prodMk continuous_snd) ?_
    convert (IsEmbedding.id.prodMap (IsEmbedding.id.prodMap .subtypeVal)).comp hpt using 1
    exact funext fun y => congrArg (fun x : TotalInf n 0 => (x.1, x.2.1, x.2.2.1)) (hT y).2.2.symm
  have hr : range (fun y => (T y).toAmbient) = Total.toAmbient '' (σ β).M ∩ W := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨⟨T y, (hT y).1, rfl⟩, fun i hi => ?_⟩
      have h1 : extendZero r (T y).1 (radialCoord k i) ≠ 0 := by
        have := (hrange.subset ⟨y, rfl⟩).2 i hi i.isLt
        rwa [(hT y).2.2] at this
      refine lt_of_le_of_ne ?_ h1.symm
      show 0 ≤ extendZero r (T y).1 (radialCoord k i)
      unfold extendZero
      split_ifs with hq
      · exact (hT y).2.1 _ (hcoord i hi)
      · exact le_rfl
    · rintro ⟨⟨x, hx, rfl⟩, hxW⟩
      have hpos : ∀ q : Fin r, (q : ℕ) < k - (j : ℕ) → 0 ≤ x.1 q := by
        intro q hq
        have hi : k - ((q : ℕ) + 1) < k := by omega
        have h1 := hxW ⟨k - ((q : ℕ) + 1), hi⟩ (by show (j : ℕ) ≤ k - ((q : ℕ) + 1); omega)
        have h2 : radialCoord k (k - ((q : ℕ) + 1)) = q := by unfold radialCoord; omega
        change 0 < extendZero r x.1 (radialCoord k (k - ((q : ℕ) + 1))) at h1
        rw [h2] at h1
        simp only [extendZero, q.isLt, dif_pos] at h1
        exact h1.le
      let q : cornerBundle (σ β).M (k - (j : ℕ)) := ⟨(x, 0), ⟨hx, Submodule.zero_mem _⟩, hpos⟩
      have h1 : x.toInf ∈ range pt := by
        rw [hrange]
        exact ⟨⟨_, hG.symm.subset ⟨q, rfl⟩, rfl⟩, fun i hi _ => (hxW i hi).ne'⟩
      obtain ⟨y, hy⟩ := h1
      exact ⟨y, congrArg Total.toAmbient (Total.toInf_injective ((hT y).2.2.symm.trans hy))⟩
  have hsub : IsSubmanifold (n - (j : ℕ)) (range fun y => (T y).toAmbient) := by
    rw [hr]
    refine .of_isSubmersiveOnAt (p := simplexProj r n 0) (T := simplexDirection 0) ?_
    rintro _ ⟨⟨x, hx, rfl⟩, hxW⟩
    exact ((σ β).submersion x hx).inter_open hW hxW
  obtain ⟨cs, hman, hsm, hinj, htan, hchart⟩ := exists_chartedSpace_of_isSubmanifold hemb hsub
  let L : Ambient r n 0 →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let Φ : Y → (Fin r → ℝ) × (Fin n → ℝ) := fun y => ((T y).1, (T y).2.1)
  have hΦ : ContMDiff (𝓡 (n - (j : ℕ))) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ Φ :=
    L.contMDiff.comp hsm
  have hd : ∀ y (v : TangentSpace (𝓡 (n - (j : ℕ))) y),
      mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ, Ambient r n 0) (fun y => (T y).toAmbient) y v =
        ((mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) Φ y v).1,
          (mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) Φ y v).2, 0) := by
    intro y v
    have h1 : HasMFDerivAt (𝓡 (n - (j : ℕ))) 𝓘(ℝ, Ambient r n 0) (fun y => (T y).toAmbient) y _ :=
      (hsm.mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := (L.hasMFDerivAt.comp y h1).mfderiv
    let L' : Ambient r n 0 →L[ℝ] (Fin 1 → ℝ) :=
      (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
    have h3 := (L'.hasMFDerivAt.comp y h1).mfderiv
    have h4 : L' ∘ (fun y => (T y).toAmbient) = fun _ => (ExtSimplex.vertex (l := 0) 0).1 := rfl
    rw [h4, mfderiv_const] at h3
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact congrArg (fun A => (A v).1) h2.symm
    · exact congrArg (fun A => (A v).2) h2.symm
    · exact congrArg (fun A => A v) h3.symm
  have hvert : ∀ y u, u ∈ verticalSpace (σ β).M (T y) ↔
      ∃ v, mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) Φ y v = u := by
    intro y u
    have h1 : (T y).toAmbient ∈ W := (hr.subset ⟨y, rfl⟩).2
    have h2 := htan y (u.1, u.2, 0)
    rw [hr, tangentSpace_inter_of_isOpen hW h1] at h2
    refine h2.trans (exists_congr fun v => ?_)
    rw [hd]
    exact ⟨fun h => Prod.ext (congrArg (fun x : Ambient r n 0 => x.1) h)
      (congrArg (fun x : Ambient r n 0 => x.2.1) h), fun h => by rw [h]⟩
  have hinjΦ : ∀ y, Injective (mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) Φ y) := by
    intro y v w hvw
    refine hinj y ?_
    rw [hd, hd, hvw]
  let B : TangentBundle (𝓡 (n - (j : ℕ))) Y → cornerBundle (σ β).M (k - (j : ℕ)) := fun q =>
    ⟨(T q.proj, mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) Φ q.proj q.2),
      ⟨(hT q.proj).1, (hvert _ _).2 ⟨q.2, rfl⟩⟩, (hT q.proj).2.1⟩
  have hB : Continuous B := by
    refine Continuous.subtype_mk ((hcont.comp (FiberBundle.continuous_proj _ _)).prodMk ?_) _
    exact continuous_snd.comp ((tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ))).continuous.comp (hΦ.continuous_tangentMap (by simp)))
  refine ⟨cs, hman, F₀ ∘ B, r, Φ, hF₀.comp hB, fun y => ?_, ?_, hΦ, hinjΦ, fun y => ?_,
    fun y => (hT y).2.2, fun y q z => ?_⟩
  · obtain ⟨a, e, he⟩ := hlin (T y) (hT y).1 (hT y).2.1
    let D : TangentSpace (𝓡 (n - (j : ℕ))) y →ₗ[ℝ] verticalSpace (σ β).M (T y) :=
      (mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) Φ y).toLinearMap.codRestrict _
        fun v => (hvert y _).2 ⟨v, rfl⟩
    have hD : Bijective D := by
      refine ⟨fun v w hvw => hinjΦ y (congrArg Subtype.val hvw), fun u => ?_⟩
      obtain ⟨v, hv⟩ := (hvert y u.1).1 u.2
      exact ⟨v, Subtype.ext hv⟩
    exact ⟨a, (LinearEquiv.ofBijective D hD).trans e, fun v => he (B ⟨y, v⟩) rfl⟩
  · have hc : Continuous fun u : (Fin r → ℝ) × (Fin n → ℝ) =>
        ((u.1, u.2, (ExtSimplex.vertex 0).1) : Ambient r n 0) := by fun_prop
    exact .of_comp hΦ.continuous hc hemb
  · obtain ⟨A, hA⟩ := hchart y
    exact ⟨fun u => A (u.1, u.2, (ExtSimplex.vertex (l := 0) 0).1),
      A.contDiff.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)), fun y' => hA y'⟩
  · rw [hG]
    constructor
    · rintro ⟨⟨⟨x, u⟩, ⟨hx, hu⟩, hpos⟩, hq⟩
      have h1 : x.toInf = pt y := congrArg (fun z => z.1.1) hq
      obtain rfl : x = T y := Total.toInf_injective (h1.trans (hT y).2.2)
      obtain ⟨v, rfl⟩ := (hvert y u).1 hu
      exact ⟨v, (congrArg (fun z => z.2) hq).symm, (congrArg (fun z => z.1.2) hq).symm⟩
    · rintro ⟨v, rfl, rfl⟩
      exact ⟨B ⟨y, v⟩, Prod.ext (Prod.ext (hT y).2.2.symm rfl) rfl⟩

/-- The points of the open strata of a glued space are embedded in `ℝ^∞`, as the points of the
strata off the walls. -/
theorem ConeSpace.isEmbedding_point {l : ℕ} {P : Fin (k + 1) → Set (TotalInf n l)}
    {B : Set ((Fin n → ℝ) × ExtSimplex l)} (h : IsConfiguration P B) (j : Fin (k + 1)) :
    IsEmbedding (fun x : {x : Space h k // x.idx = j} => x.1.point) ∧
      range (fun x : {x : Space h k // x.idx = j} => x.1.point) =
        {x | x ∈ P j ∧ IsOffWalls k j x} := by
  have hmem : ∀ x : {x : Space h k // x.idx = j}, x.1.point ∈ P j ∧ IsOffWalls k j x.1.point := by
    rintro ⟨x, rfl⟩
    exact ⟨x.mem, x.offWalls⟩
  let g : {x : Space h k // x.idx = j} → OpenPoints P j := fun x =>
    ⟨⟨x.1.point, (hmem x).1⟩, (hmem x).2⟩
  have hg : IsEmbedding (openStratum h j ∘ g) := by
    have : openStratum h j ∘ g = Subtype.val := funext fun ⟨x, hx⟩ => by
      subst hx
      rfl
    exact this ▸ .subtypeVal
  refine ⟨IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp
    ((isEmbedding_openStratum h j).of_comp_iff.1 hg)), ?_⟩
  ext x
  constructor
  · rintro ⟨x, rfl⟩
    exact hmem x
  · rintro ⟨hx, hx'⟩
    exact ⟨⟨openStratum h j ⟨⟨x, hx⟩, hx'⟩, rfl⟩, rfl⟩

/-- The space glued from the strata of a member of a vertex tuple is a space with strata, and these
are placed as those of the tuple, with their labels. -/
theorem exists_stratifiedFrames {X : StructuredSingularityDatum n k}
    (p : X.toStructuredShape.Tuple m K 0) (β : Fin m) :
    ∃ S : StratifiedFrames X (ConeSpace.Space (p.isConfiguration_pointSets β) k),
      S.IsGluedFrom p β (Homeomorph.refl _) ∧
        ∀ j, ∃ (r : ℕ) (Φ : S.Stratum j → (Fin r → ℝ) × (Fin n → ℝ)),
          S.IsPlaced p β (Homeomorph.refl _) j Φ := by
  have hpt := ConeSpace.isEmbedding_point (p.isConfiguration_pointSets β)
  choose cs hman F r Φ hF hlin hemb hΦ hinj hchart hpoint hG using fun j =>
    exists_openStratum p β j (hpt j).1 (hpt j).2
  refine ⟨{ codim := ConeSpace.Space.idx
            isClosed_le_codim := ConeSpace.isClosed_le_idx _
            charted := cs
            isManifold := hman
            frame := F
            continuous_frame := hF
            frame_linear := hlin }, ⟨fun _ => rfl, fun j s => ?_⟩, fun j => ⟨r j, Φ j, hemb j, hΦ j,
    hinj j, hchart j, hpoint j, hG j⟩⟩
  refine ⟨((s.1.point, 0), F j ⟨s, 0⟩), (hG j s 0 _).2 ⟨0, rfl, ?_⟩, rfl, rfl⟩
  rw [map_zero]
  have h0 : extendZero (r j) 0 = 0 := funext fun c => by simp [extendZero]
  exact Prod.ext h0.symm rfl

end CobordismSingularities
