/-
Dots along a motion.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Invariance
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ChainMap
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Commutes
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.CrossedSections
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.FiniteMembers

/-!
# Dots along a motion

A condition on the points of the suspension of a motion gives conditions on the fibres over the
corners.  Their dots commute with the differentials, and the map from the Floer complex at the start
of the motion to that at the end, which the strips of the suspension count, respects them on
cohomology.

## Main definitions

* `SeidelSmith.PointCondition.onFibre`: the condition on the points of a fibre.
* `SeidelSmith.IsCornerSystem o A b o'`: the same signed numbers over a corner.

## Main results

* `SeidelSmith.IsSuspension.dotCount_corners`: the signed numbers of discs over a corner.
* `SeidelSmith.IsComparison.exists_dottedMap`: the map respects the dots.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open EmbeddedKahler Function
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

/-- Two maps commute if their conjugates do. -/
theorem comp_eq_comp_iff_of_equiv {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (e : V ≃ₗ[R] W) {X D : V →ₗ[R] V} {X' D' : W →ₗ[R] W}
    (hX : ∀ v, X' (e v) = e (X v)) (hD : ∀ v, D' (e v) = e (D v)) :
    X' ∘ₗ D' = D' ∘ₗ X' ↔ X ∘ₗ D = D ∘ₗ X := by
  simp only [LinearMap.ext_iff, LinearMap.comp_apply]
  rw [← e.toEquiv.forall_congr_right]
  exact forall_congr' fun v => by simp [hX, hD]

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {F : ℝ → M → M} {L₀ L₁ : Set M}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O : Set (M × PlanePair)}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair)} {deg : ℝ → M → ℤ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair))}

/-- The condition on the points of the fibre over `ζ`. -/
def PointCondition.onFibre (H : PointCondition (d + (1 + 1)) (M × PlanePair)) (ζ : PlanePair) :
    PointCondition d M :=
  H.comap (j := fibreInclusion ζ) (contMDiff_toJoined.comp (contMDiff_id.prodMk contMDiff_const))

/-- **The numbers of discs with a condition over a corner** are those of the fibre. -/
theorem IsSuspension.dotCount_corners (hA : IsSuspension J O A) (hO : ∀ p ∈ O, p.2 ∉ restRegion)
    (hA𝒥 : A ∈ 𝒥) {o : CoherentOrientation 𝒥 (restingSet L₀) (movingSet F L₁)} {b : Bool × Bool}
    {deg' : M → ℤ} (hr : HasIndices (J (bend (corners b))) L₀ (F (bend (corners b)) '' L₁) deg')
    {o' : CoherentOrientation {J (bend (corners b))} L₀ (F (bend (corners b)) '' L₁)}
    (ho : (hA.isCrossedSection hO b).IsRestriction o o')
    {H : PointCondition (d + (1 + 1)) (M × PlanePair)} {c : ℂ}
    (x y : ↥(L₀ ∩ F (bend (corners b)) '' L₁)) (hx hy)
    (hfin : (H.rigidMembers A (restingSet L₀) (movingSet F L₁) c (x.1, corners b)
      (y.1, corners b)).Finite) :
    H.dotCount o A c ⟨(x.1, corners b), hx⟩ ⟨(y.1, corners b), hy⟩ =
      (H.onFibre (corners b)).dotCount o' (J (bend (corners b))) c x y := by
  have hJ := hA.isAlmostComplexPath_fibre (corners b)
  have hJA := hA.isAlmostComplexPath
  have hb := hA.isCrossedSection (F := F) (L₀ := L₀) (L₁ := L₁) hO b
  have hv : ∀ z, (ContinuousMap.const (closedBall (0 : ℂ) 1) (corners b)) z ∈ restRegion ∧
      bend ((ContinuousMap.const (closedBall (0 : ℂ) 1) (corners b)) z) = bend (corners b) :=
    fun _ => ⟨corners_mem_restRegion b, rfl⟩
  have hform (w : C(closedBall (0 : ℂ) 1, M)) :
      stripForm ((fibreInclusion (corners b)).comp w) PointCondition.centre =
        fibreInclusion (corners b) (stripForm w PointCondition.centre) :=
    MaslovTransport.diskExtension_comp _ w _
  refine (PointCondition.dotCount_eq_of_dotSign_eq (j := fibreInclusion (corners b))
    (x' := hb.point x) (y' := hb.point y) (Φ := crossedClass hb.mapsTo_fst hb.mapsTo_snd)
    (fun _ _ h => congrArg Prod.fst h) (Or.inr hfin) (fun φ w hw => ?_) (fun ψ u hu => ?_)
    fun φ w hw => ?_).symm
  · obtain ⟨h, rfl⟩ := (mem_moduliSpace_iff hJ x.2 y.2).1 hw.1
    refine ⟨(mem_moduliSpace_iff hJA (hb.point x).2 (hb.point y).2).2
      ⟨(hA.isDiscBetween_iff hO hv).2 ⟨h, isDiscBetween_prodMk_iff.2
        ⟨isDiscBetween_const b.1, isDiscBetween_const b.2⟩⟩, rfl⟩, ?_⟩
    rw [hform]
    exact hw.2
  · obtain ⟨h, rfl⟩ := (mem_moduliSpace_iff hJA (hb.point x).2 (hb.point y).2).1 hu.1
    obtain ⟨w, v₀, v₁, rfl, h₀, h₁⟩ := hA.exists_prodMk h
    obtain rfl := disc_corner_self h₀
    obtain rfl := disc_corner_self h₁
    refine ⟨_, w, ⟨(mem_moduliSpace_iff hJ x.2 y.2).2
      ⟨((hA.isDiscBetween_iff hO hv).1 h).1, rfl⟩, ?_⟩, rfl, rfl⟩
    exact (congrArg (· ∈ H.fibre c) (hform w)).mp hu.2
  · obtain ⟨k, hk⟩ := (hr x x.2 y y.2 φ w hw.1).1
    exact ho.dotSign_eq hA𝒥 hJA hJ hk hw.2.1 fun r hr _ hl =>
      hA.isLinearization_crossedRep hO b hr hl

/-- The system `o'` of orientations of a fibre gives the same signed numbers of rigid strips and of
discs with a condition as the system `o` of the suspension over the corner `b`. -/
structure IsCornerSystem (o : CoherentOrientation 𝒥 (restingSet L₀) (movingSet F L₁))
    (A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair)) (b : Bool × Bool)
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {T : Set M} (o' : CoherentOrientation {J'} L₀ T) :
    Prop where
  signedCount_eq (x y : ↥(L₀ ∩ T)) (hx hy) :
    o.signedCount A ⟨(x.1, corners b), hx⟩ ⟨(y.1, corners b), hy⟩ (fun _ => True) =
      o'.signedCount J' x y fun _ => True
  dotCount_eq (H : PointCondition (d + (1 + 1)) (M × PlanePair)) (c : ℂ) (x y : ↥(L₀ ∩ T)) (hx hy) :
    (H.rigidMembers A (restingSet L₀) (movingSet F L₁) c (x.1, corners b) (y.1, corners b)).Finite →
      H.dotCount o A c ⟨(x.1, corners b), hx⟩ ⟨(y.1, corners b), hy⟩ =
        (H.onFibre (corners b)).dotCount o' J' c x y

/-- A system of orientations of the suspension gives one of the fibre over a corner. -/
theorem IsSuspension.exists_isCornerSystem (hA : IsSuspension J O A)
    (hO : ∀ p ∈ O, p.2 ∉ restRegion)
    (hi : HasIndices A (restingSet L₀) (movingSet F L₁) (suspendedDegree deg))
    (hstrips : ∀ p ∈ restingSet L₀ ∩ movingSet F L₁, ∀ q ∈ restingSet L₀ ∩ movingSet F L₁,
      (rigidStrips A (restingSet L₀) (movingSet F L₁) p q).Finite) (hA𝒥 : A ∈ 𝒥)
    (o : CoherentOrientation 𝒥 (restingSet L₀) (movingSet F L₁)) {b : Bool × Bool} {r : ℝ}
    (hb : bend (corners b) = r) {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} (hJ : J r = J')
    {T : Set M} (hT : F r '' L₁ = T) (hr : HasIndices J' L₀ T (deg r)) :
    ∃ o' : CoherentOrientation {J'} L₀ T, IsCornerSystem o A b o' := by
  subst hb hJ hT
  obtain ⟨o', ho⟩ := (hA.isCrossedSection (F := F) (L₀ := L₀) (L₁ := L₁) hO b).exists_isRestriction
    hA𝒥 hA.isAlmostComplexPath o
  exact ⟨o', hA.signedCount_corners hO hi hstrips hA𝒥 hr ho, fun H c x y hx hy hfin =>
    hA.dotCount_corners hO hA𝒥 hr ho x y hx hy hfin⟩

/-- **The map of Floer complexes along a motion respects dots**, for systems of orientations that
come from one of the suspension. -/
theorem exists_dottedMap_of_suspension (hA : IsSuspension J O A) (hO : ∀ p ∈ O, p.2 ∉ restRegion)
    (hi : HasIndices A (restingSet L₀) (movingSet F L₁) (suspendedDegree deg))
    (hlt : ∀ x y u, IsDiscBetween L₀ (F 0 '' L₁) (J 0) x y u → (∃ z z', u z ≠ u z') →
      deg 0 y < deg 0 x)
    (h₀ : HasIndices (J 0) L₀ (F 0 '' L₁) (deg 0)) (h₁ : HasIndices (J 1) L₀ (F 1 '' L₁) (deg 1))
    (hfin : (restingSet L₀ ∩ movingSet F L₁).Finite)
    (hstrips : ∀ p ∈ restingSet L₀ ∩ movingSet F L₁, ∀ q ∈ restingSet L₀ ∩ movingSet F L₁,
      (rigidStrips A (restingSet L₀) (movingSet F L₁) p q).Finite) (hA𝒥 : A ∈ 𝒥)
    (o : CoherentOrientation 𝒥 (restingSet L₀) (movingSet F L₁)) (R : Type*) [CommRing R]
    (hd : signedDifferential R o A ∘ₗ signedDifferential R o A = 0) :
    ∃ (o₀ : CoherentOrientation {J 0} L₀ (F 0 '' L₁))
      (o₁ : CoherentOrientation {J 1} L₀ (F 1 '' L₁))
      (f : (↥(L₀ ∩ F 0 '' L₁) →₀ R) →ₗ[R] (↥(L₀ ∩ F 1 '' L₁) →₀ R)),
      EmbedsCohomology (signedDifferential R o₀ (J 0))
        (fun k => Finsupp.supported R R {x | deg 0 x.1 = k}) (signedDifferential R o₁ (J 1))
        (fun k => Finsupp.supported R R {x | deg 1 x.1 = k}) f ∧
      ∀ (H : PointCondition (d + (1 + 1)) (M × PlanePair)) (c : ℂ),
        (∀ p ∈ restingSet L₀ ∩ movingSet F L₁, ∀ q ∈ restingSet L₀ ∩ movingSet F L₁,
          (H.rigidMembers A (restingSet L₀) (movingSet F L₁) c p q).Finite) →
        H.dot R o A c ∘ₗ signedDifferential R o A = signedDifferential R o A ∘ₗ H.dot R o A c →
        (H.onFibre (corners (true, true))).dot R o₀ (J 0) c ∘ₗ signedDifferential R o₀ (J 0) =
            signedDifferential R o₀ (J 0) ∘ₗ (H.onFibre (corners (true, true))).dot R o₀ (J 0) c ∧
          (H.onFibre (corners (true, false))).dot R o₁ (J 1) c ∘ₗ signedDifferential R o₁ (J 1) =
            signedDifferential R o₁ (J 1) ∘ₗ (H.onFibre (corners (true, false))).dot R o₁ (J 1) c ∧
          ∀ z, signedDifferential R o₀ (J 0) z = 0 →
            f ((H.onFibre (corners (true, true))).dot R o₀ (J 0) c z) -
                (H.onFibre (corners (true, false))).dot R o₁ (J 1) c (f z) ∈
              LinearMap.range (signedDifferential R o₁ (J 1)) := by
  obtain ⟨o₀, ho₀, hH₀⟩ := hA.exists_isCornerSystem hO hi hstrips hA𝒥 o (b := (true, true))
    (by simp [bend_corners]) rfl rfl h₀
  obtain ⟨o₁, ho₁, hH₁⟩ := hA.exists_isCornerSystem hO hi hstrips hA𝒥 o (b := (true, false))
    (by simp [bend_corners]) rfl rfl h₁
  have hzero : ∀ p q, (rigidStrips A (restingSet L₀) (movingSet F L₁) p.1 q.1).ncard = 0 →
      (o.signedCount A p q (fun _ => True) : R) = 0 := fun p q h => by
    rw [signedCount_eq_zero o ((ncard_eq_zero (hstrips _ p.2 _ q.2)).1 h), Int.cast_zero]
  obtain ⟨-, hf, hb⟩ := embedsCohomology_of_countMap hA hO hi hlt hfin hzero
    (fun _ _ h => hA.isUnit_signedCount hi hA𝒥 o R h) hd (st := fun _ => ()) (s := ())
    (fun _ _ _ => le_rfl) injective_id injective_id (by simp) (by simp)
    (c₀ := fun x y => (o₀.signedCount (J 0) x y (fun _ => True) : R))
    (c₁ := fun x y => (o₁.signedCount (J 1) x y (fun _ => True) : R))
    (fun x y hx hy => congrArg Int.cast (ho₀ x y hx hy))
    (fun x y hx hy => congrArg Int.cast (ho₁ x y hx hy)) (q := fun x y =>
      (o.signedCount A (cornersEquiv F L₀ L₁ (.inr (.inl x))) (cornersEquiv F L₀ L₁ (.inr (.inr y)))
        (fun _ => True) : R)) fun _ _ _ _ => rfl
  refine ⟨o₀, o₁, _, hf, fun H c hH hcomm => hb (fun p q => (H.dotCount o A c p q : R))
    (fun i j hij => ?_) (fun _ _ _ => le_rfl) hcomm.symm _ _
    (fun x y hx hy => congrArg Int.cast (hH₀ H c x y hx hy (hH _ hx _ hy)))
    fun x y hx hy => congrArg Int.cast (hH₁ H c x y hx hy (hH _ hx _ hy))⟩
  refine (congrArg Int.cast (finsum_eq_zero_of_forall_eq_zero fun φ =>
    finsum_mem_eq_zero_of_forall_eq_zero fun u hu => (hij ?_).elim)).trans Int.cast_zero
  obtain ⟨⟨-, hw, -, hh⟩, -⟩ := hu
  exact hA.le_of_isDiscBetween (isDiscBetween_of_isWhitneyDisk hw hh)

/-- **The map of Floer complexes along a comparison respects dots**, on cohomology, for all systems
of orientations and all regular values of conditions on the suspension.  The dots commute with the
differentials. -/
theorem IsComparison.exists_dottedMap [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [T2Space M] {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : M → E} {F' : ℝ → M → M} {K : Set M}
    {ν : M → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ} {g₀ : M → ℝ} {g : ℝ → M → ℝ}
    (hA : IsComparison J F L₀ L₁ deg A) (hF : IsExactMotion (d := d) ι F F' L₁)
    (hι : IsKahlerEmbedding (d := d) ι) (hJ : IsTamedFamily ι K J)
    (hs₀ : IsStraightPair (d := d) L₀ (F 0 '' L₁)) (hs₁ : IsStraightPair (d := d) L₀ (F 1 '' L₁))
    (hc₀ : IsClosed L₀) (hc₁ : IsClosed L₁) (hex : IsExactSubset (d := d) ι L₀)
    (hg : IsGradedMotion ν F L₀ L₁ g₀ g) (hf₀ : IsStablyFramed d (ι '' L₀))
    (hf₁ : IsStablyFramed d (ι '' L₁)) [SimplyConnectedSpace L₀] [SimplyConnectedSpace L₁]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (R : Type*) [CommRing R]
    (o₀ : CoherentOrientation {J 0} L₀ (F 0 '' L₁))
    (o₁ : CoherentOrientation {J 1} L₀ (F 1 '' L₁)) :
    ∃ f : (↥(L₀ ∩ F 0 '' L₁) →₀ R) →ₗ[R] (↥(L₀ ∩ F 1 '' L₁) →₀ R),
      EmbedsCohomology (signedDifferential R o₀ (J 0))
        (fun k => Finsupp.supported R R {x | deg 0 x.1 = k}) (signedDifferential R o₁ (J 1))
        (fun k => Finsupp.supported R R {x | deg 1 x.1 = k}) f ∧
      ∀ (H : PointCondition (d + (1 + 1)) (M × PlanePair)) (c : ℂ), IsClosed (H.fibre c) →
        H.IsRegularValue p (restingSet L₀) (movingSet F L₁) A c →
        (H.onFibre (corners (true, true))).dot R o₀ (J 0) c ∘ₗ signedDifferential R o₀ (J 0) =
            signedDifferential R o₀ (J 0) ∘ₗ (H.onFibre (corners (true, true))).dot R o₀ (J 0) c ∧
          (H.onFibre (corners (true, false))).dot R o₁ (J 1) c ∘ₗ signedDifferential R o₁ (J 1) =
            signedDifferential R o₁ (J 1) ∘ₗ (H.onFibre (corners (true, false))).dot R o₁ (J 1) c ∧
          ∀ z, signedDifferential R o₀ (J 0) z = 0 →
            f ((H.onFibre (corners (true, true))).dot R o₀ (J 0) c z) -
                (H.onFibre (corners (true, false))).dot R o₁ (J 1) c (f z) ∈
              LinearMap.range (signedDifferential R o₁ (J 1)) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨hi₀, _⟩ := hF.isClosed_image_and hc₁ 0
  obtain ⟨hi₁, _⟩ := hF.isClosed_image_and hc₁ 1
  have hJ₀ := hJ.isTamedPath hF hι hex h01 hs₀
  have hJ₁ := hJ.isTamedPath hF hι hex h11 hs₁
  have hi := hA.hasIndices
  have hI := isAlmostComplexPath_complexStructurePath_suspension hι
  obtain ⟨O, hAs, hO⟩ := hA.exists_isSuspension
  obtain ⟨W, _, _, _, e, θ, kα, kβ, K', hconf⟩ := hA.exists_isConfinedPair
  obtain ⟨gα, gβ, hdeg⟩ := hA.exists_hasDegrees
  obtain ⟨φ, hφ⟩ := exists_framedTori_suspension hι hF hs₀ hex hdeg hconf.finite_inter hf₀ hf₁
  obtain ⟨o⟩ := nonempty_coherentOrientation (P := {A}) hφ fun J hJ => hJ ▸ hA.isTamedPath
  obtain ⟨q₀, q₁, f, hf, hH⟩ := exists_dottedMap_of_suspension hAs hO hi hA.degree_lt
    hA.hasIndices_start hA.hasIndices_end hconf.finite_inter (fun _ hp _ hq =>
      hconf.finite_rigidStrips_of_hasIndices hi hI hp hq) (mem_singleton A) o R
    (hconf.signedDifferential_comp_self (𝒥 := {A}) hi hφ rfl o R)
  obtain ⟨s₀, hs₀'⟩ := hs₀.exists_differsAtGenerators hc₀ hi₀ hJ₀
    (hg.isPhasedPair 0 h01) o₀ q₀
  obtain ⟨s₁, hs₁'⟩ := hs₁.exists_differsAtGenerators hc₀ hi₁ hJ₁
    (hg.isPhasedPair 1 h11) q₁ o₁
  obtain ⟨e₀, he₀⟩ := exists_equiv_mul_sign R s₀
  obtain ⟨e₁, he₁⟩ := exists_equiv_mul_sign R s₁
  have hd₀ (v) : signedDifferential R q₀ (J 0) (e₀ v) = e₀ (signedDifferential R o₀ (J 0) v) :=
    countMap_mul_sign he₀ (fun x y => hs₀'.signedCount_eq (J 0) x y _) v
  have hd₁ (v) : signedDifferential R o₁ (J 1) (e₁ v) = e₁ (signedDifferential R q₁ (J 1) v) :=
    countMap_mul_sign he₁ (fun x y => hs₁'.signedCount_eq (J 1) x y _) v
  refine ⟨e₁.toLinearMap ∘ₗ f ∘ₗ e₀.toLinearMap, (EmbedsCohomology.of_equiv e₁ hd₁
    fun k v hv => ?_).comp (hf.comp (.of_equiv e₀ hd₀ fun k v hv => ?_)), fun H c hc hr => ?_⟩
  · exact (Finsupp.mem_supported' R _).2 fun x hx => by
      rw [he₁, (Finsupp.mem_supported' R _).1 hv x hx, mul_zero]
  · exact (Finsupp.mem_supported' R _).2 fun x hx => by
      rw [he₀, (Finsupp.mem_supported' R _).1 hv x hx, mul_zero]
  · have hh₀ (v) : (H.onFibre (corners (true, true))).dot R q₀ (J 0) c (e₀ v) =
        e₀ ((H.onFibre (corners (true, true))).dot R o₀ (J 0) c v) :=
      countMap_mul_sign he₀ (fun x y => PointCondition.dotCount_eq_of_differsAtGenerators _ hs₀'
        hJ₀.1 c x y) v
    have hh₁ (v) : (H.onFibre (corners (true, false))).dot R o₁ (J 1) c (e₁ v) =
        e₁ ((H.onFibre (corners (true, false))).dot R q₁ (J 1) c v) :=
      countMap_mul_sign he₁ (fun x y => PointCondition.dotCount_eq_of_differsAtGenerators _ hs₁'
        hJ₁.1 c x y) v
    obtain ⟨h₀, h₁, hw⟩ := hH H c
      (fun _ hx _ hy => hconf.finite_rigidMembers hi hp hp' hc hr hx hy)
      (hconf.dot_comp_signedDifferential (𝒥 := {A}) hi hp hp' hc hr hφ rfl o R)
    refine ⟨(comp_eq_comp_iff_of_equiv e₀ hh₀ hd₀).1 h₀,
      (comp_eq_comp_iff_of_equiv e₁ hh₁ hd₁).2 h₁, fun z hz => ?_⟩
    obtain ⟨w, hw⟩ := hw (e₀ z) (by rw [hd₀, hz, map_zero])
    refine ⟨e₁ w, ?_⟩
    rw [hd₁, hw, hh₀, map_sub, ← hh₁]
    rfl

end SeidelSmith
