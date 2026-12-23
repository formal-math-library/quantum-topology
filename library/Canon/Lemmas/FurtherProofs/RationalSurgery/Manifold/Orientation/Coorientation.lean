/-
The orientation of a regular level set of a real function on an oriented manifold.
-/
import Canon.Lemmas.LinearAlgebra.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.OfForm

/-!
# Coorientations

Let `ι : E → V` be an injective linear map onto the kernel of a functional `φ` on `V`.  An
orientation of `V` gives one of `E`: followed by the orientation of the line of any `N` with
`φ N > 0` it is the orientation of `V`.  In the same way a manifold mapped by an immersion into a
regular level set of a function `F` on an oriented manifold of one dimension more is oriented by
`F`.

## Main definitions and results

* `Manifold.normalExtension ι N`: the map `(v, s) ↦ ι v + s • N`.
* `Manifold.existsUnique_coorientation`: the orientation of `E`.
* `Manifold.Orientation.exists_coorientation`: the orientation of the manifold.
-/

open scoped Manifold ContDiff Topology
open Module Function Set

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold

open _root_.Manifold
open FurtherProofs.RationalSurgery

section Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- If a map carries `w` to `w'` it carries `-w` to `-w'`. -/
theorem CarriesOrientation.neg {w : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {w' : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))} {L : E →L[ℝ] E'}
    (h : CarriesOrientation w w' L) : CarriesOrientation (-w) (-w') L := by
  obtain ⟨A, hA, hAw⟩ := h
  exact ⟨A, hA, by rw [_root_.Orientation.map_neg, _root_.Orientation.reindex_neg, hAw]⟩

/-- A map carries only one orientation to a given one. -/
theorem CarriesOrientation.eq_left [FiniteDimensional ℝ E]
    {w v : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {w' : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))} {L : E →L[ℝ] E'}
    (h : CarriesOrientation w w' L) (h' : CarriesOrientation v w' L) : v = w := by
  refine (_root_.Orientation.eq_or_eq_neg v w (Fintype.card_fin _)).resolve_right fun e => ?_
  subst e
  exact h'.not_neg h.neg

/-- A product orientation determines its first factor. -/
theorem eq_of_orientation_prod_eq [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {R R' : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {v : _root_.Orientation ℝ F (Fin (finrank ℝ F))}
    (h : _root_.Orientation.prod R v = _root_.Orientation.prod R' v) : R = R' := by
  refine (_root_.Orientation.eq_or_eq_neg R R' (Fintype.card_fin _)).resolve_right fun e => ?_
  subst e
  rw [_root_.Orientation.prod_neg_left] at h
  exact Module.Ray.ne_neg_self _ h.symm

/-- A continuous family of linear isomorphisms over a preconnected set carries orientations in
the same way at all parameters. -/
theorem CarriesOrientation.of_isPreconnected [FiniteDimensional ℝ E]
    {w : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {w' : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))} {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsPreconnected s) {L : X → E →L[ℝ] E'} (hL : ContinuousOn L s)
    (hbij : ∀ x ∈ s, Bijective (L x)) {x₀ : X} (hx₀ : x₀ ∈ s)
    (h₀ : CarriesOrientation w w' (L x₀)) {x : X} (hx : x ∈ s) :
    CarriesOrientation w w' (L x) := by
  by_contra hcon
  obtain ⟨T, -, hT1, hT2⟩ := (hs.image L hL) {T | CarriesOrientation w w' T}
    {T | CarriesOrientation w (-w') T}
    (isOpen_iff_eventually.2 fun _ h => h.eventually)
    (isOpen_iff_eventually.2 fun _ h => h.eventually)
    (by rintro _ ⟨y, hy, rfl⟩; exact carriesOrientation_or_neg w w' (hbij y hy))
    ⟨_, mem_image_of_mem L hx₀, h₀⟩
    ⟨_, mem_image_of_mem L hx, (carriesOrientation_or_neg w w' (hbij x hx)).resolve_left hcon⟩
  exact hT1.not_neg hT2

/-- The map `(v, s) ↦ ι v + s • N`. -/
def normalExtension (ι : E →L[ℝ] E') (N : E') : E × ℝ →L[ℝ] E' :=
  ι.comp (ContinuousLinearMap.fst ℝ E ℝ) + (ContinuousLinearMap.snd ℝ E ℝ).smulRight N

@[simp]
theorem normalExtension_apply (ι : E →L[ℝ] E') (N : E') (v : E × ℝ) :
    normalExtension ι N v = ι v.1 + v.2 • N :=
  rfl

/-- The extension depends continuously on the map and the vector. -/
theorem continuous_normalExtension :
    Continuous fun p : (E →L[ℝ] E') × E' => normalExtension p.1 p.2 :=
  (continuous_fst.clm_comp continuous_const).add
    ((ContinuousLinearMap.smulRightL ℝ (E × ℝ) E'
      (ContinuousLinearMap.snd ℝ E ℝ)).continuous.comp continuous_snd)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] {ι : E →L[ℝ] E'} {φ : E' →L[ℝ] ℝ}

/-- If `ι` is injective into the kernel of `φ` and `φ N ≠ 0`, the extension is bijective. -/
theorem bijective_normalExtension (hι : Injective ι) (hφ : ∀ v, φ (ι v) = 0)
    (hdim : finrank ℝ E + 1 = finrank ℝ E') {N : E'} (hN : φ N ≠ 0) :
    Bijective (normalExtension ι N) := by
  have hinj : Injective (normalExtension ι N) :=
    (injective_iff_map_eq_zero _).2 fun v hv => by
      rw [normalExtension_apply] at hv
      have h2 : v.2 = 0 := by simpa [hφ, hN] using congrArg φ hv
      rw [h2, zero_smul, add_zero] at hv
      exact Prod.ext (hι (hv.trans ι.map_zero.symm)) h2
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (normalExtension ι N : E × ℝ →ₗ[ℝ] E')) (by simpa using hdim)).1 hinj⟩

/-- **The coorientation**: exactly one orientation of `E`, followed by the oriented line of a
vector on which `φ` is positive, gives the orientation of `V`. -/
theorem existsUnique_coorientation (hι : Injective ι) (hφ : ∀ v, φ (ι v) = 0) (hφ0 : φ ≠ 0)
    (hdim : finrank ℝ E + 1 = finrank ℝ E') (w₁ : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ)))
    (w : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))) :
    ∃! R : _root_.Orientation ℝ E (Fin (finrank ℝ E)), ∀ N, 0 < φ N →
      CarriesOrientation (E := E × ℝ) (_root_.Orientation.prod R w₁) w (normalExtension ι N) := by
  obtain ⟨N₀, hN₀⟩ : ∃ N, 0 < φ N := by
    obtain ⟨N, hN⟩ := ContinuousLinearMap.exists_ne_zero hφ0
    rcases hN.lt_or_gt with h | h
    · exact ⟨-N, by simpa using h⟩
    · exact ⟨N, h⟩
  let L : E' → E × ℝ →L[ℝ] E' := fun N => normalExtension ι N
  have hL : Continuous L :=
    continuous_normalExtension.comp ((continuous_const (y := ι)).prodMk continuous_id)
  have hs : IsPreconnected {N : E' | 0 < φ N} :=
    (convex_halfSpace_gt φ.toLinearMap.isLinear (0 : ℝ)).isPreconnected
  have hb : ∀ N ∈ {N : E' | 0 < φ N}, Bijective (L N) := fun N hN =>
    bijective_normalExtension hι hφ hdim (ne_of_gt hN)
  have hall : ∀ (W : _root_.Orientation ℝ (E × ℝ) (Fin (finrank ℝ (E × ℝ)))),
      CarriesOrientation W w (L N₀) → ∀ N, 0 < φ N → CarriesOrientation W w (L N) :=
    fun W h N hN => CarriesOrientation.of_isPreconnected hs hL.continuousOn hb hN₀ h hN
  let R₀ : _root_.Orientation ℝ E (Fin (finrank ℝ E)) := (finBasis ℝ E).orientation
  have hor := carriesOrientation_or_neg (_root_.Orientation.prod R₀ w₁) w
    (bijective_normalExtension hι hφ hdim hN₀.ne')
  obtain ⟨R, hR⟩ : ∃ R,
      CarriesOrientation (E := E × ℝ) (_root_.Orientation.prod R w₁) w (normalExtension ι N₀) := by
    rcases hor with h | h
    · exact ⟨R₀, h⟩
    · refine ⟨-R₀, ?_⟩
      have h' := h.neg
      rw [_root_.Orientation.neg_neg_eq, ← _root_.Orientation.prod_neg_left] at h'
      exact h'
  exact ⟨R, hall (_root_.Orientation.prod R w₁) hR, fun R' hR' => eq_of_orientation_prod_eq
    (hR.eq_left (hR' N₀ hN₀))⟩

end Linear

section Manifolds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I 1 Y]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ V G}
  {P : Type*} [TopologicalSpace P] [ChartedSpace G P] [IsManifold J 1 P]

omit [FiniteDimensional ℝ E] [IsManifold I 1 Y] [FiniteDimensional ℝ V] [IsManifold J 1 P] in
/-- The differential of a function vanishes on the image of the differential of a map into its
zero set. -/
theorem mvfderiv_mfderiv_eq_zero {ι : Y → P} {F : P → ℝ} (hι : ContMDiff I J 1 ι)
    (hF : ContMDiff J 𝓘(ℝ, ℝ) 1 F) (hFι : ∀ y, F (ι y) = 0) (y : Y) (v : TangentSpace I y) :
    mvfderiv J F (ι y) (mfderiv I J ι y v) = 0 := by
  have h := mvfderiv_comp y ((hF (ι y)).mdifferentiableAt one_ne_zero)
    ((hι y).mdifferentiableAt one_ne_zero)
  rw [show F ∘ ι = fun _ => (0 : ℝ) from funext hFι] at h
  have h2 := congrArg (fun L : TangentSpace I y →L[ℝ] ℝ => L v) h
  simpa [mvfderiv, mfderiv_const] using h2.symm

/-- **The orientation of a regular level set.**  A manifold immersed into the zero set of a
function `F` on an oriented manifold of one dimension more, at whose points `dF ≠ 0`, has an
orientation which, followed by a vector on which `dF` is positive, is that of the manifold. -/
theorem Orientation.exists_coorientation (o : Manifold.Orientation J P) {ι : Y → P} {F : P → ℝ}
    (w₁ : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ)))
    (hι : ContMDiff I J 1 ι) (hF : ContMDiff J 𝓘(ℝ, ℝ) 1 F) (hFι : ∀ y, F (ι y) = 0)
    (hinj : ∀ y, Injective (mfderiv I J ι y)) (hreg : ∀ y, mvfderiv J F (ι y) ≠ 0)
    (hdim : finrank ℝ E + 1 = finrank ℝ V) :
    ∃ R : Manifold.Orientation I Y, ∀ (y : Y) (N : V), 0 < (mvfderiv J F (ι y) : V →L[ℝ] ℝ) N →
      CarriesOrientation (E := E × ℝ) (E' := V) (_root_.Orientation.prod (R := ℝ)
        (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from R.toFun y) w₁)
        (o.toFun (ι y)) (normalExtension (E := E) (E' := V) (mfderiv I J ι y) N) := by
  have hex : ∀ y, ∃! R : _root_.Orientation ℝ E (Fin (finrank ℝ E)),
      ∀ N : V, 0 < (mvfderiv J F (ι y) : V →L[ℝ] ℝ) N →
        CarriesOrientation (E := E × ℝ) (E' := V) (_root_.Orientation.prod R w₁) (o.toFun (ι y))
          (normalExtension (E := E) (E' := V) (mfderiv I J ι y) N) := fun y =>
    existsUnique_coorientation (E := E) (E' := V) (ι := (mfderiv I J ι y : E →L[ℝ] V))
      (φ := (mvfderiv J F (ι y) : V →L[ℝ] ℝ)) (hinj y)
      (mvfderiv_mfderiv_eq_zero hι hF hFι y) (hreg y) hdim w₁ (o.toFun (ι y))
  choose R hR hRu using hex
  refine ⟨{ toFun := R, locally_const := fun y₀ => ?_ }, hR⟩
  obtain ⟨N₀, hN₀⟩ : ∃ N : V, 0 < (mvfderiv J F (ι y₀) : V →L[ℝ] ℝ) N := by
    let φ : V →L[ℝ] ℝ := mvfderiv J F (ι y₀)
    obtain ⟨N, hN⟩ := ContinuousLinearMap.exists_ne_zero (show φ ≠ 0 from hreg y₀)
    rcases hN.lt_or_gt with h | h
    · exact ⟨-N, lt_of_lt_of_eq (neg_pos.2 h) (φ.map_neg N).symm⟩
    · exact ⟨N, h⟩
  let D : Y → E →L[ℝ] V := inTangentCoordinates I J id ι (fun y => mfderiv I J ι y) y₀
  have hD : ContinuousAt D y₀ := ((hι y₀).mfderiv_const (m := 0) le_rfl).continuousAt
  have hy₀ : y₀ ∈ (chartAt H y₀).source := mem_chart_source H y₀
  have hx₀ : ι y₀ ∈ (chartAt G (ι y₀)).source := mem_chart_source G (ι y₀)
  have hD₀ : D y₀ = (mfderiv I J ι y₀ : E →L[ℝ] V) := by
    refine (inTangentCoordinates_eq (I := I) (I' := J) id ι (fun y => mfderiv I J ι y)
      hy₀ hx₀).trans ?_
    ext v
    exact (tangentCoordChange_self (I := J) (mem_extChartAt_source _)).trans
      (congrArg (mfderiv I J ι y₀)
        (tangentCoordChange_self (I := I) (mem_extChartAt_source y₀)))
  have hcont := hι.continuous.continuousAt (x := y₀)
  have h3 : ∀ᶠ y in 𝓝 y₀, CarriesOrientation (E := E × ℝ) (E' := V)
    (_root_.Orientation.prod (R y₀) w₁)
      (o.toFun (ι y₀)) (normalExtension (D y) N₀) := by
    refine (continuous_normalExtension.continuousAt.comp
      (hD.prodMk (continuousAt_const (y := N₀)))).eventually (CarriesOrientation.eventually ?_)
    show CarriesOrientation (E := E × ℝ) (E' := V) _ _ (normalExtension (D y₀) N₀)
    exact hD₀.symm ▸ hR y₀ N₀ hN₀
  have h4 : ∀ᶠ y in 𝓝 y₀, 0 < (mvfderiv J F (ι y) : V →L[ℝ] ℝ)
      (tangentCoordChange J (ι y₀) (ι y) (ι y) N₀) := by
    have hc : ContinuousAt (fun x => (mvfderiv J F x).comp (tangentCoordChange J (ι y₀) x x))
        (ι y₀) := continuousAt_mvfderiv_comp_tangentCoordChange (hF _)
    refine ((hc.comp hcont).clm_apply (continuousAt_const (y := N₀))).eventually (lt_mem_nhds ?_)
    show 0 < (mvfderiv J F (ι y₀) : V →L[ℝ] ℝ) (tangentCoordChange J (ι y₀) (ι y₀) (ι y₀) N₀)
    rwa [tangentCoordChange_self (I := J) (mem_extChartAt_source _)]
  filter_upwards [h3, h4, (chartAt H y₀).open_source.mem_nhds hy₀,
    hcont.eventually ((chartAt G (ι y₀)).open_source.mem_nhds hx₀),
    hcont.eventually (o.locally_const (ι y₀))] with y hy3 hy4 hys hxs hyo
  obtain ⟨B', hB', hB'o⟩ := hyo
  let B : E ≃ₗ[ℝ] E := tangentCoordChangeEquiv (I := I) hys
  refine ⟨B, fun v => rfl, ?_⟩
  let R' := _root_.Orientation.map (Fin (finrank ℝ E)) B.symm (R y₀)
  have hR' : _root_.Orientation.map (Fin (finrank ℝ E)) B R' = R y₀ := by
    simp only [R', ← _root_.Orientation.map_symm, Equiv.apply_symm_apply]
  have hyy : y ∈ (extChartAt I y).source := mem_extChartAt_source y
  have hys' : y ∈ (extChartAt I y₀).source := by rwa [extChartAt_source]
  have hxs' : ι y ∈ (extChartAt J (ι y₀)).source := by rwa [extChartAt_source]
  have hDy : ∀ v : E, D y (B v) = tangentCoordChange J (ι y) (ι y₀) (ι y)
      (mfderiv I J ι y v) := fun v => by
    have key := inTangentCoordinates_eq (I := I) (I' := J) id ι (fun y => mfderiv I J ι y)
      (x₀ := y₀) (x := y) hys hxs
    refine (congrArg (fun L : E →L[ℝ] V => L (B v)) key).trans ?_
    refine congrArg (fun u => tangentCoordChange J (ι y) (ι y₀) (ι y) (mfderiv I J ι y u)) ?_
    exact (tangentCoordChange_comp (I := I) ⟨⟨hyy, hys'⟩, hyy⟩).trans (tangentCoordChange_self hyy)
  have hN : tangentCoordChange J (ι y) (ι y₀) (ι y)
      (tangentCoordChange J (ι y₀) (ι y) (ι y) N₀) = N₀ :=
    (tangentCoordChange_comp (I := J) ⟨⟨hxs', mem_extChartAt_source _⟩, hxs'⟩).trans
      (tangentCoordChange_self hxs')
  have hL : CarriesOrientation (E := E × ℝ) (E' := V) (_root_.Orientation.prod R' w₁)
      (o.toFun (ι y))
      (normalExtension (E := E) (E' := V) (mfderiv I J ι y)
        (tangentCoordChange J (ι y₀) (ι y) (ι y) N₀)) := by
    refine CarriesOrientation.of_conj (E := E × ℝ) (E' := V) (B.prodCongr (LinearEquiv.refl ℝ ℝ))
      B' ?_ hB'o hy3 fun v => ?_
    · rw [_root_.Orientation.map_prodCongr_prod, hR', _root_.Orientation.map_refl]
      rfl
    · refine Eq.trans ?_ (hB' _).symm
      show D y (B v.1) + v.2 • N₀ = tangentCoordChange J (ι y) (ι y₀) (ι y)
        ((show V from mfderiv I J ι y v.1) + v.2 • tangentCoordChange J (ι y₀) (ι y) (ι y) N₀)
      rw [hDy]
      refine Eq.symm ((map_add (tangentCoordChange J (ι y) (ι y₀) (ι y)) _ _).trans ?_)
      rw [map_smul, hN]
  have hRy : R y = R' := eq_of_orientation_prod_eq (hL.eq_left (hR y _ hy4))
  rw [hRy]
  exact hR'

end Manifolds

end FurtherProofs.RationalSurgery.Manifold
