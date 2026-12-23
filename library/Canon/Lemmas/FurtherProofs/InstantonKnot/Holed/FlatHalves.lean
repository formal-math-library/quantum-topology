/-
Flat connections on surfaces with a hole, times the torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.FourClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Halves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.HandleShift
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.TwistedConnection

/-!
# Flat connections on the halves

A half is the product of a surface with a hole and the torus, with a bundle whose line is that of
the twisted bundle over the torus near the hole.  Up to gauge equivalence it has one flat connection
if the surface is a disc, and four if it is a torus with a hole.  All of them have the same limit at
the end.  It depends only on the turns of a unit vector `v` around the hole.

## Main definitions

* `FurtherProofs.InstantonKnot.IsFlatLimit U c a`: the flat connections `a` of the slice which are
  these limits.
* `FurtherProofs.InstantonKnot.QuaternionBundle.EndAt.IsFlatSystem e a A`: the connections `A k`
  represent all flat connections, and their limit is `a`.

## Main results

* `FurtherProofs.InstantonKnot.exists_isFlatLimit`: **the limits exist.**
* `FurtherProofs.InstantonKnot.HoledMetric.exists_isFlatSystem`: **the disc.**
* `FurtherProofs.InstantonKnot.HoledMetric.exists_isFlatSystem_handle`: **the torus with a hole.**
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Manifold Filter HeegaardFloer FurtherProofs.PropertyP
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {g : FlatTorus 2 → Matrix (Fin 2) (Fin 2) ℂ} {hg : IsLineField (𝓡 2) g}
  {U : FlatTorus 2 → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c : FlatTorus 1 → ℂ}

/-! ### The limits -/

/-- The flat connection `a` of the slice comes from the twisted bundle over the torus, where the
complex numbers `c` turn the line. -/
def IsFlatLimit (U : FlatTorus 2 → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (c : FlatTorus 1 → ℂ)
    (a : {a // (lineSlice hg).term.IsCritical a}) : Prop :=
  IsPulledBack a.2.1 oddTorus Prod.snd
    fun p : FlatTorus 1 × FlatTorus 2 => vectorTurn g U ![c p.1, 0] p.2

variable (hg) in
/-- **The limits exist.** -/
theorem exists_isFlatLimit (hU : oddTorus.IsLineBy g U) (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hc1 : ∀ y, c y * conj (c y) = 1) :
    ∃ a : {a // (lineSlice hg).term.IsCritical a}, IsFlatLimit U c a := by
  obtain ⟨hT, -, hK⟩ := (exists_lineSlice hg).choose_spec.choose_spec
  obtain ⟨a, ha, h⟩ := exists_isPulledBack_vectorTurn (T₁ := unitTorus 1) (f := fun _ => 0)
    (Q := fun _ => .single 0 0 1) (v := fun y => ![c y, 0])
    (F := (exists_lineSlice hg).choose_spec.choose) hU
    (Fin.forall_fin_two.2 ⟨hc, contMDiff_const⟩) (fun y => ⟨by simp [hc1], fun i j => by
      fin_cases i <;> fin_cases j <;> simp [hc1]⟩) contMDiff_const hT (by simpa using hK)
  simp only [add_zero] at h
  refine ⟨⟨a, ha, fun i x => ?_⟩, h⟩
  have h1 := h.curvature_eq_zero continuous_snd FlatTorus.proj_surjective isTwistedAlong_oddTorus
    (i + 1) (i + 2) x
  exact (congrArg (· + _) h1).trans (zero_add _)

/-! ### Representatives of the flat connections -/

section FlatSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {K : SliceDatum J} {ε : ℝ} {ι : Type*}

/-- The connections `A k` are flat, and they are the one-form `a` of the slice on the end `e`.  Each
flat connection is gauge equivalent to exactly one of them. -/
structure QuaternionBundle.EndAt.IsFlatSystem (e : F.EndAt K ε)
    (a : K.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (A : ι → M → FormSpace) : Prop where
  isConnection (k : ι) : F.IsConnection (A k)
  curvature_eq_zero (k : ι) (i j : Fin 4) (x : M) : F.curvature (A k) i j x = 0
  apply_map (k : ι) (t : ℝ) (y : K.Slice) : 0 < ε * t → A k (e.map (t, y)) = liftForm (a y)
  eq_of_isGaugeEquivalent {k l : ι} : F.IsGaugeEquivalent (A k) (A l) → k = l
  exists_isGaugeEquivalent {C : M → FormSpace} : F.IsConnection C →
    (∀ i j x, F.curvature C i j x = 0) → ∃ k, F.IsGaugeEquivalent C (A k)

end FlatSystem

section Half

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {m : ℕ}
  {b : BoundaryCoordinates X m} {i : Fin m} {r ε : ℝ} {S : HoledMetric b i r ε}
  {T : MetricFrame (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface b i × FlatTorus 2) 4}
  {F : QuaternionBundle T} {e : F.EndAt (lineSlice hg) ε}
  {Q : holedSurface b i → Matrix (Fin 2) (Fin 2) ℂ} {v : holedSurface b i → Fin 2 → ℂ}
  {f : holedSurface b i → FlatTorus 2} {a : {a // (lineSlice hg).term.IsCritical a}}

/-- The flat connection on a half which comes from the twisted bundle over the torus. -/
private theorem exists_isPulledBack_half (hU : oddTorus.IsLineBy g U)
    (hv : ∀ a, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x => v x a) (hQ : ∀ x, ProjectsOnto (Q x) (v x))
    (hvS : ∀ p, 0 < ε * p.1 → v (S.map p) = ![c p.2, 0]) (hf : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ f)
    (hfS : ∀ p, 0 < ε * p.1 → f (S.map p) = 0) (hT : T.frame = (S.frame.prod squareTorus).frame)
    (hF : F.ConsistsOf fun p => tensorLine (Q p.1) (g (p.2 + f p.1)))
    (he : ∀ t y q, 0 < ε * t → e.map (t, y, q) = (S.map (t, y), q)) (ha : IsFlatLimit U c a) :
    ∃ (A : _) (hA : F.IsConnection A), IsPulledBack hA oddTorus (fun p => p.2 + f p.1)
        (fun p => vectorTurn g U (v p.1) (p.2 + f p.1)) ∧
      (∀ i j x, F.curvature A i j x = 0) ∧
        ∀ t y, 0 < ε * t → A (e.map (t, y)) = liftForm (a.1 y) := by
  obtain ⟨A, hA, h⟩ := exists_isPulledBack_vectorTurn hU hv hQ hf hT hF
  refine ⟨A, hA, h, h.curvature_eq_zero ?_ FlatTorus.proj_surjective isTwistedAlong_oddTorus,
    fun t y ht => ?_⟩
  · exact continuous_snd.add (hf.continuous.comp continuous_fst)
  · have h1 (z : ℝ × (lineSlice hg).Slice) (hz : z ∈ e.map.source) :
        e.map z = (S.map (z.1, z.2.1), z.2.2) := he _ _ _ ((e.mem_source_map z).1 hz)
    refine h.eq_liftForm ha e.isIdentification (fun z hz => ?_) (fun z hz => ?_)
      FlatTorus.proj_surjective isTwistedAlong_oddTorus ((e.mem_source_map _).2 ht)
    · rw [h1 z hz, hfS _ ((e.mem_source_map z).1 hz), add_zero]
    · rw [h1 z hz, hfS _ ((e.mem_source_map z).1 hz), hvS _ ((e.mem_source_map z).1 hz), add_zero]

/-- Over the product of a contractible surface and the torus all flat connections are gauge
equivalent. -/
private theorem isGaugeEquivalent_of_contractible {B : Type*} [TopologicalSpace B]
    [ChartedSpace ℂ B] [IsManifold 𝓘(ℝ, ℂ) ∞ B] [ContractibleSpace B] {n : ℕ}
    {T : MetricFrame (𝓘(ℝ, ℂ).prod (𝓡 2)) (B × FlatTorus 2) n} {F : QuaternionBundle T}
    {A C : B × FlatTorus 2 → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {hA : F.IsConnection A}
    {V : B × FlatTorus 2 → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : IsPulledBack hA oddTorus Prod.snd V)
    (hC : F.IsConnection C) (hC0 : ∀ i j x, F.curvature C i j x = 0) :
    F.IsGaugeEquivalent C A := by
  let τ (j : Fin 2) (x : B × EuclideanSpace ℝ (Fin 2)) : B × EuclideanSpace ℝ (Fin 2) :=
    (x.1, x.2 + .single j 1)
  let f : B × EuclideanSpace ℝ (Fin 2) → B × FlatTorus 2 := Prod.map id FlatTorus.proj
  have hf : IsLocalHomeomorph f := fun p => by
    obtain ⟨e, he, h⟩ := FlatTorus.isLocalHomeomorph_proj p.2
    exact ⟨(OpenPartialHomeomorph.refl B).prod e, ⟨trivial, he⟩, congrArg (Prod.map id) h⟩
  have hfτ (j : Fin 2) (x) : f (τ j x) = f x :=
    Prod.ext rfl (FlatTorus.proj_eq_proj_iff.2 fun i => ⟨if i = j then -1 else 0, by
      by_cases hi : i = j <;> simp [hi]⟩)
  have : LocallyPathConnectedSpace (ModelProd ℂ (EuclideanSpace ℝ (Fin 2))) :=
    inferInstanceAs (LocallyPathConnectedSpace (ℂ × EuclideanSpace ℝ (Fin 2)))
  have : LocallyPathConnectedSpace (B × EuclideanSpace ℝ (Fin 2)) :=
    ChartedSpace.locallyPathConnectedSpace (ModelProd ℂ (EuclideanSpace ℝ (Fin 2))) _
  have h1 : IsTwistedCover hA f (τ 0) (τ 1) :=
    { isLocalHomeomorph := hf
      continuous_left := by fun_prop
      continuous_right := by fun_prop
      map_left := hfτ 0
      map_right := hfτ 1
      comm x := Prod.ext rfl (add_right_comm _ _ _)
      exists_isTwistedAlong := ⟨_, _, h.isTwistedAlong continuous_snd
        (isTwistedAlong_oddTorus.comp continuous_snd (fun _ => rfl) (fun _ => rfl) fun _ => rfl)
        (hfτ 0) (hfτ 1)⟩ }
  obtain ⟨u, hu⟩ := h1.exists_isFixedAlong (hA := hC) (h.curvature_eq_zero continuous_snd
    FlatTorus.proj_surjective isTwistedAlong_oddTorus) hC0
  refine hu.isGaugeEquivalent hf.isOpenMap
    (Function.surjective_id.prodMap FlatTorus.proj_surjective) ?_
  rintro ⟨b, y⟩ ⟨b', y'⟩ hyy'
  obtain rfl : b = b' := congrArg Prod.fst hyy'
  choose m hm using FlatTorus.proj_eq_proj_iff.1 (congrArg Prod.snd hyy')
  have h2 : Function.Periodic (fun y => u (b, y)) (m 0 • .single 0 1 + m 1 • .single 1 1) :=
    (Function.Periodic.zsmul (fun y => hu.apply_left (b, y)) (m 0)).add_period
      (Function.Periodic.zsmul (fun y => hu.apply_right (b, y)) (m 1))
  have h3 : y' = y + (m 0 • .single 0 1 + m 1 • .single 1 1) := by
    ext i
    fin_cases i <;> simp [← hm]
  rw [h3]
  exact (h2 y).symm

/-- **The disc**: there is one flat connection. -/
theorem HoledMetric.exists_isFlatSystem [ContractibleSpace (holedSurface b i)]
    (hU : oddTorus.IsLineBy g U) (hv : ∀ a, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x => v x a)
    (hQ : ∀ x, ProjectsOnto (Q x) (v x)) (hvS : ∀ p, 0 < ε * p.1 → v (S.map p) = ![c p.2, 0])
    (hT : T.frame = (S.frame.prod squareTorus).frame)
    (hF : F.ConsistsOf fun p => tensorLine (Q p.1) (g p.2))
    (he : ∀ t y q, 0 < ε * t → e.map (t, y, q) = (S.map (t, y), q)) (ha : IsFlatLimit U c a) :
    ∃ A : Unit → holedSurface b i × FlatTorus 2 → FormSpace, e.IsFlatSystem a.1 A := by
  obtain ⟨A, hA, h, hA0, hAe⟩ := exists_isPulledBack_half (f := fun _ => 0) hU hv hQ hvS
    contMDiff_const (fun _ _ => rfl) hT (by simpa using hF) he ha
  simp only [add_zero] at h
  exact ⟨fun _ => A, fun _ => hA, fun _ => hA0, fun _ => hAe, fun _ => rfl,
    fun hC hC0 => ⟨(), isGaugeEquivalent_of_contractible h hC hC0⟩⟩

end Half

/-! ### The torus with a hole -/

/-- The lift of the map to the torus along which the twisted bundle is pulled back. -/
private def handleLift (p : Sheet piercedPlane) : EuclideanSpace ℝ (Fin 2) :=
  p.1.2 + .single 1 (staircase p.1.1.im)

private theorem continuous_handleLift : Continuous handleLift :=
  (continuous_snd.comp continuous_subtype_val).add <| PiLp.continuous_toLp 2 _ |>.comp <|
    (continuous_single (A := fun _ : Fin 2 => ℝ) 1).comp <| contDiff_staircase.continuous.comp <|
      Complex.continuous_im.comp (continuous_fst.comp continuous_subtype_val)

private theorem proj_handleLift (p : Sheet piercedPlane) : FlatTorus.proj (handleLift p) =
    (coverMap Subset.rfl p).2 + handleShift (coverMap Subset.rfl p).1 := by
  rw [handleLift, FlatTorus.proj_add]
  refine congrArg _ ?_
  rw [handleShift, coverMap, handleMap_torusMap, secondCircle_proj]

private theorem handleLift_torusShift (j : Fin 2) (p : Sheet piercedPlane) :
    handleLift (Sheet.torusShift j p) = handleLift p + .single j 1 := by
  simp only [handleLift, Sheet.torusShift, Sheet.shift, Prod.snd_add, Prod.fst_add, add_zero]
  abel

variable {r ε : ℝ} {S : HoledMetric originCoordinates 0 r ε}
  {T : MetricFrame (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface originCoordinates 0 × FlatTorus 2) 4}
  {F : QuaternionBundle T} {e : F.EndAt (lineSlice hg) ε}
  {Q : holedSurface originCoordinates 0 → Matrix (Fin 2) (Fin 2) ℂ}
  {v : holedSurface originCoordinates 0 → Fin 2 → ℂ}
  {a : {a // (lineSlice hg).term.IsCritical a}}

/-- **The torus with a hole**: there are four flat connections. -/
theorem HoledMetric.exists_isFlatSystem_handle (hr : 0 < r) (hr' : r ≤ 1 / 16)
    (hU : oddTorus.IsLineBy g U) (hv : ∀ a, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x => v x a)
    (hQ : ∀ x, ProjectsOnto (Q x) (v x)) (hvS : ∀ p, 0 < ε * p.1 → v (S.map p) = ![c p.2, 0])
    (hT : T.frame = (S.frame.prod squareTorus).frame)
    (hF : F.ConsistsOf fun p => tensorLine (Q p.1) (g (p.2 + handleShift p.1)))
    (he : ∀ t y q, 0 < ε * t → e.map (t, y, q) = (S.map (t, y), q)) (ha : IsFlatLimit U c a) :
    ∃ A : (Fin 2 → ℤˣ) → holedSurface originCoordinates 0 × FlatTorus 2 → FormSpace,
      e.IsFlatSystem a.1 A := by
  have h0 (p : ℝ × FlatTorus 1) (hp : 0 < ε * p.1) : -2 < ε * p.1 := by linarith
  obtain ⟨A, hA, h, hA0, hAe⟩ := exists_isPulledBack_half hU hv hQ hvS contMDiff_handleShift
    (fun p hp => handleShift_map hr hr' S (h0 p hp)) hT hF he ha
  have h1 := isTwistedAlong_oddTorus.comp continuous_handleLift proj_handleLift
    (handleLift_torusShift 0) (handleLift_torusShift 1)
  have h2 := h.isTwistedAlong (continuous_snd.add (contMDiff_handleShift.continuous.comp
    continuous_fst)) h1 (coverMap_torusShift 0) (coverMap_torusShift 1)
  obtain ⟨B, -, hB, hB0, hBA, h3, h4⟩ := h2.exists_representatives (hA := hA) hA0 hF.isSmooth_I
  refine ⟨B, hB, hB0, fun s t y ht => ?_, h3 _ _, h4 _⟩
  obtain ⟨z, hz, hz'⟩ := S.exists_torusMap_eq hr hr' (p := (t, y.1)) (h0 _ ht)
  rw [← hAe t y ht]
  exact hBA s _ z (hz.trans (congrArg (fun p => (p.1 : AngleTorus)) (he t y.1 y.2 ht).symm)) hz'

end FurtherProofs.InstantonKnot
