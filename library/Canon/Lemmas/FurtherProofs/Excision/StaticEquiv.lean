/-
Sections over a cobordism under isomorphisms of bundles which are static on the ends.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.BorderSections
import Canon.Lemmas.FurtherProofs.Excision.FormEquiv
import Canon.Lemmas.FurtherProofs.Excision.StaticIso
import Canon.Lemmas.FurtherProofs.Orbifold.Official.StaticIso

/-!
# Static isomorphisms and sections

An isomorphism of bundles over a cobordism which does not depend on the time on the ends acts on the
weighted Sobolev spaces of sections, and it carries sections which are supported in the ends to
such.

## Main definitions

* `FarTopology.InstantonClosed.BorderEquiv.symm`: a change of sections read backwards.
* `FarTopology.Excision.CobordismData.IsStatic.borderEquiv`: the action of a static isomorphism.

## Main results

* `FarTopology.Excision.CobordismData.IsStatic.endsForm_eq`: sections supported in the ends.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis FurtherProofs.Orbifold.Official
open FarTopology.InstantonClosed (BorderEquiv)
open FarTopology.Excision.FrameHolonomy (isBundleIso_star)
open GaugeAnalysis.TwistedOrientation (conjPair)
open SingularInstanton (Border IsLinearOn)

noncomputable section

namespace FarTopology.InstantonClosed.BorderEquiv

variable {U U' T T' : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup U'] [Module ℝ U']
  [AddCommGroup T] [Module ℝ T] [AddCommGroup T'] [Module ℝ T'] {U0 : Set U} {T0 : Set T}
  {Q0 : Set (U → ℝ)} {U0' : Set U'} {T0' : Set T'} {Q0' : Set (U' → ℝ)}
  (C : BorderEquiv U0 T0 Q0 U0' T0' Q0')

/-- A change of sections read backwards. -/
def symm : BorderEquiv U0' T0' Q0' U0 T0 Q0 where
  unknown := C.unknown.symm
  rhs := C.rhs.symm
  mem_unknown u := by rw [← C.mem_unknown, LinearEquiv.apply_symm_apply]
  mem_rhs w := by rw [← C.mem_rhs, LinearEquiv.apply_symm_apply]
  mem_form q := by
    rw [← C.mem_form]
    exact iff_of_eq (congrArg (· ∈ Q0') (funext fun u => congrArg q (C.unknown.apply_symm_apply u)))

/-- The intertwining of two maps read backwards. -/
theorem symm_apply {D : U → T} {D' : U' → T'} (hD : ∀ u, D' (C.unknown u) = C.rhs (D u)) (u : U') :
    D (C.symm.unknown u) = C.symm.rhs (D' u) :=
  C.rhs.eq_symm_apply.2 (C.apply_eq hD u).symm

theorem symm_push (f : Border U T) : C.symm.push (C.push f) = f := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  have h1 : (fun j => C.rhs.symm (C.rhs (ψ j))) = ψ := funext fun j => C.rhs.symm_apply_apply _
  have h2 : (fun u => Q (C.unknown.symm (C.unknown u))) = Q :=
    funext fun u => congrArg Q (C.unknown.symm_apply_apply u)
  show (⟨m, n, fun j => C.rhs.symm (C.rhs (ψ j)), fun u => Q (C.unknown.symm (C.unknown u)), M⟩ :
    Border U T) = _
  rw [h1, h2]

/-- Linear maps correspond. -/
theorem isLinearOn {D : U → T} {D' : U' → T'} (hD : ∀ u, D' (C.unknown u) = C.rhs (D u))
    (h : IsLinearOn D U0 T0) : IsLinearOn D' U0' T0' := by
  obtain ⟨⟨E, rfl, hE⟩, F, rfl⟩ := h
  refine ⟨⟨E.map C.unknown.toLinearMap, ?_, ⟨?_, ?_⟩⟩, F.map C.rhs.toLinearMap, ?_⟩
  · ext u'
    obtain ⟨u, rfl⟩ := C.unknown.surjective u'
    simp [C.mem_unknown]
  · rintro ⟨_, u, hu, rfl⟩ ⟨_, v, hv, rfl⟩
    simpa [← map_add, hD] using congrArg C.rhs (hE.map_add ⟨u, hu⟩ ⟨v, hv⟩)
  · rintro r ⟨_, u, hu, rfl⟩
    simpa [← map_smul, hD] using congrArg C.rhs (hE.map_smul r ⟨u, hu⟩)
  · ext w'
    obtain ⟨w, rfl⟩ := C.rhs.surjective w'
    simp [C.mem_rhs]

end FarTopology.InstantonClosed.BorderEquiv

namespace FarTopology.Excision

/-- The rotations `σ` carry the path `p` to the path `q` at the times in `T`. -/
def CarriesPath {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S} (T : Set ℝ) (σ : FrameZeroForm A)
    (p q : ℝ → FramePair A) : Prop :=
  ∀ i, ∀ t ∈ T, ∀ x ∈ A.domain i, (q t).1 i x = (conjPair σ (p t)).1 i x ∧
    (q t).2 i x = (conjPair σ (p t)).2 i x

theorem CarriesPath.symm {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S} {T : Set ℝ} {σ : FrameZeroForm A}
    {p q : ℝ → FramePair A} (h : CarriesPath T σ p q)
    (hσ : ∀ i, ∀ x ∈ A.domain i, IsRotation (σ i x)) :
    CarriesPath T (fun i x => star (σ i x)) q p := by
  intro i t ht x hx
  have h1 := (hσ i x hx).1
  have h2 (y : End3) : star (σ i x) * (σ i x * y * star (σ i x)) * star (star (σ i x)) = y := by
    rw [star_star, mul_assoc, mul_assoc, h1, mul_one, ← mul_assoc, h1, one_mul]
  have h3 := h i t ht x hx
  refine ⟨?_, funext fun μ => ?_⟩
  · simp only [conjPair, h3.1, h2]
  · simp only [conjPair, h3.2, h2]

namespace CobordismData

variable {X X' : TwistedLink} {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  {E : CobordismData a b left right S₄ w₄ φ₄} {P Q : BifoldBundle E.atlas}
  {σ : FrameZeroForm a.atlas} {ρ : FrameZeroForm b.atlas} {τ : FrameZeroForm E.atlas}

namespace IsStatic

variable (hs : E.IsStatic τ σ ρ)
include hs

/-- The extended rotations are static when the given ones are. -/
theorem extendByOne : E.IsStatic (extendByOne τ) σ ρ :=
  ⟨fun i t ht x hx => (extendByOne_of_mem (E.leftEnd.isPiece.timeCons_mem ht hx)).trans
      (hs.1 i t ht x hx),
    fun i t ht x hx => (extendByOne_of_mem (E.rightEnd.isPiece.timeCons_mem ht hx)).trans
      (hs.2 i t ht x hx)⟩

/-- The inverse rotations are static. -/
theorem star : E.IsStatic (fun i x => star (τ i x)) (fun i x => star (σ i x))
    fun i x => star (ρ i x) :=
  ⟨fun i t ht x hx => congrArg Star.star (hs.1 i t ht x hx),
    fun i t ht x hx => congrArg Star.star (hs.2 i t ht x hx)⟩

/-- Limits under a static family of linear maps. -/
private theorem tendsToIn (hτ : ∀ i, ContDiffOn ℝ ∞ (τ i) (E.atlas.domain i)) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : End3 → F →L[ℝ] F} (hf : ContDiff ℝ ∞ f) {ε : ℝ}
    {k : ℕ} {ψ : ℕ → E.atlas.Index → Coord 4 → F} {u : E.atlas.Index → Coord 4 → F}
    (hψ : ∀ n i, ContDiffOn ℝ ∞ (ψ n i) (E.atlas.domain i))
    (h : TendsToIn E.leftEnd E.rightEnd ε k ψ u) :
    TendsToIn E.leftEnd E.rightEnd ε k (fun n i z => f (τ i z) (ψ n i z))
      fun i z => f (τ i z) (u i z) := by
  have h1 (i) : ContDiffOn ℝ ∞ (fun z => f (τ i z)) (E.atlas.domain i) := hf.comp_contDiffOn (hτ i)
  refine h.apply hψ h1 (fun i C hC hc j _ => ?_) fun i C hC hc j _ => ?_
  · exact exists_bound_of_time isOpen_Iio (Iic_subset_Iio.2 (by norm_num))
      (a.atlas.isOpen_domain i) hC hc (E.leftEnd.domain_index i ▸ h1 _) (fun t ht t' ht' x hx =>
        congrArg f ((hs.1 i t ht x hx).trans (hs.1 i t' ht' x hx).symm)) j
  · exact exists_bound_of_time isOpen_Ioi (Ici_subset_Ioi.2 (by norm_num))
      (b.atlas.isOpen_domain i) hC hc (E.rightEnd.domain_index i ▸ h1 _) (fun t ht t' ht' x hx =>
        congrArg f ((hs.2 i t ht x hx).trans (hs.2 i t' ht' x hx).symm)) j

variable (hτ : P.IsBundleIso Q τ) {ε : ℝ}

/-- The Sobolev spaces of one-forms. -/
private theorem oneFormEquiv_mem {u : FrameOneForm E.atlas}
    (hu : u ∈ weightedForms E.leftEnd E.rightEnd P ε) :
    oneFormEquiv hτ u ∈ weightedForms E.leftEnd E.rightEnd Q ε := by
  obtain ⟨ψ, hψ, h⟩ := hu
  have h1 := isBundleIso_extendByOne hτ
  have h2 (u : FrameOneForm E.atlas) := funext (oneFormEquiv_apply hτ u)
  refine ⟨fun n => oneFormEquiv hτ (ψ n), fun n => ⟨isOneForm_conjForm h1 (hψ n).1,
    (hψ n).2.mono fun i z _ h0 => by simp [h2, h0]⟩, ?_⟩
  simp only [h2]
  exact hs.extendByOne.tendsToIn h1.1 contDiff_conjFormMap
    (fun n => contDiffOn_of_isOneForm (hψ n).1) h

/-- The Sobolev spaces of pairs. -/
private theorem valueEquiv_mem {v : FrameZeroForm E.atlas × FrameTwoForm E.atlas}
    (hv : v ∈ weightedValues E.leftEnd E.rightEnd P ε) :
    valueEquiv hτ v ∈ weightedValues E.leftEnd E.rightEnd Q ε := by
  obtain ⟨ψ, hψ, h⟩ := hv
  have h1 := isBundleIso_extendByOne hτ
  have h2 (v : FrameZeroForm E.atlas × FrameTwoForm E.atlas) :=
    funext fun i => funext (valueAt_valueEquiv hτ v i)
  refine ⟨fun n => valueEquiv hτ (ψ n), fun n => ⟨isZeroForm_conjSection h1 (hψ n).1,
    isTwoForm_conjTwoForm h1 (hψ n).2.1, fun i z hz μ ν => ?_,
      (hψ n).2.2.2.mono fun i z _ h0 => by simp [h2, h0]⟩, ?_⟩
  · exact (selfDual_conj E.metric (fun _ _ => rfl) μ ν).trans
      (congrArg (_ * · * _) ((hψ n).2.2.1 i z hz μ ν))
  · simp only [h2]
    exact hs.extendByOne.tendsToIn h1.1 contDiff_conjValueMap
      (fun n => contDiffOn_valueAt (hψ n).1 (hψ n).2.1) h

omit hs in
/-- Evaluations of one-forms. -/
private theorem comp_conjForm_mem (τ : FrameZeroForm E.atlas) {q : FrameOneForm E.atlas → ℝ}
    (hq : q ∈ oneFormEvals E.atlas) : (fun u => q (conjForm τ u)) ∈ oneFormEvals E.atlas := by
  obtain ⟨i, z, b, hz, rfl⟩ := hq
  exact ⟨i, z, fun μ => Star.star (τ i z) * b μ * τ i z, hz,
    funext fun u => by simp only [conjForm, TwistedOrientation.innerEnd_conj]⟩

/-- **Static isomorphisms** as changes of the sections over the cobordism. -/
def borderEquiv (ε : ℝ) : BorderEquiv (weightedForms E.leftEnd E.rightEnd P ε)
    (weightedValues E.leftEnd E.rightEnd P ε) (oneFormEvals E.atlas)
    (weightedForms E.leftEnd E.rightEnd Q ε) (weightedValues E.leftEnd E.rightEnd Q ε)
    (oneFormEvals E.atlas) where
  unknown := oneFormEquiv hτ
  rhs := valueEquiv hτ
  mem_unknown u := ⟨fun hu => (oneFormEquiv hτ).symm_apply_apply u ▸
    hs.star.oneFormEquiv_mem (isBundleIso_star hτ) hu, hs.oneFormEquiv_mem hτ⟩
  mem_rhs v := ⟨fun hv => (valueEquiv hτ).symm_apply_apply v ▸
    hs.star.valueEquiv_mem (isBundleIso_star hτ) hv, hs.valueEquiv_mem hτ⟩
  mem_form q := ⟨fun hq => by
    have h := comp_conjForm_mem (Excision.extendByOne τ) hq
    rwa [show (fun u => q ((oneFormEquiv hτ).symm (conjForm (Excision.extendByOne τ) u))) = q from
      funext fun u => congrArg q ((oneFormEquiv hτ).symm_apply_apply u)] at h, comp_conjForm_mem _⟩

omit hs in
/-- The values on an end under a static isomorphism. -/
private theorem valuePath_eq {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Set M} {A₃ : BifoldAtlas 3 (𝓡 3) M S}
    {g₃ : BifoldMetric A₃} {collar : ℝ × M → W} {T : Set ℝ}
    (e : CylindricalEnd E.metric g₃ collar T) {σ : FrameZeroForm A₃} {p q : ℝ → FramePair A₃}
    (hpq : CarriesPath T σ p q) {t : ℝ} {i : A₃.Index} {x : Coord 3} (ht : t ∈ T)
    (hx : x ∈ A₃.domain i) (h : τ (e.index i) (timeCons t x) = σ i x)
    {v : FrameZeroForm E.atlas × FrameTwoForm E.atlas}
    (hv : (e.valuePath v t).1 i x = (p t).1 i x ∧ (e.valuePath v t).2 i x = (p t).2 i x) :
    (e.valuePath (valueEquiv hτ v) t).1 i x = (q t).1 i x ∧
      (e.valuePath (valueEquiv hτ v) t).2 i x = (q t).2 i x := by
  have h1 : Excision.extendByOne τ (e.index i) (timeCons t x) = σ i x :=
    (extendByOne_of_mem (e.isPiece.timeCons_mem ht hx)).trans h
  have h2 {y z : End3} (h : y = z) := congrArg₂ (fun T y : End3 => T * y * Star.star T) h1 h
  rw [(hpq i t ht x hx).1, (hpq i t ht x hx).2]
  exact ⟨h2 hv.1, funext fun μ => h2 (congrFun hv.2 μ)⟩

variable {p q : ℝ → FramePair a.atlas} {p' q' : ℝ → FramePair b.atlas}

private theorem isEndsForm (h : CarriesPath (Iio (-1)) σ p q) (h' : CarriesPath (Ioi 1) ρ p' q')
    {v : FrameZeroForm E.atlas × FrameTwoForm E.atlas}
    (hv : IsEndsForm E.leftEnd E.rightEnd P p p' v) :
    IsEndsForm E.leftEnd E.rightEnd Q q q' (valueEquiv hτ v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv
  have h7 := isBundleIso_extendByOne hτ
  refine ⟨isZeroForm_conjSection h7 h1, isTwoForm_conjTwoForm h7 h2, fun i z hz μ ν => ?_,
    fun i z hz hl hr => ?_, fun i t ht x hx => valuePath_eq hτ _ h ht hx (hs.1 i t ht x hx)
      (h5 i t ht x hx), fun i t ht x hx => valuePath_eq hτ _ h' ht hx (hs.2 i t ht x hx)
        (h6 i t ht x hx)⟩
  · exact (selfDual_conj E.metric (fun _ _ => rfl) μ ν).trans (congrArg (_ * · * _) (h3 i z hz μ ν))
  · obtain ⟨h8, h9⟩ := h4 i z hz hl hr
    exact Prod.ext_iff.1 ((valueAt_valueEquiv hτ v i z).trans
      ((congrArg _ (Prod.ext h8 h9 : valueAt v i z = 0)).trans (map_zero _)))

open Classical in
/-- **Sections which are supported in the ends** under static isomorphisms. -/
theorem endsForm_eq (h : CarriesPath (Iio (-1)) σ p q) (h' : CarriesPath (Ioi 1) ρ p' q') :
    endsForm E.leftEnd E.rightEnd Q q q' =
      valueEquiv hτ (endsForm E.leftEnd E.rightEnd P p p') := by
  have h0 (P : BifoldBundle E.atlas) (p : ℝ → FramePair a.atlas) (p' : ℝ → FramePair b.atlas) :
      endsForm E.leftEnd E.rightEnd P p p' =
        if h : ∃! v, IsEndsForm E.leftEnd E.rightEnd P p p' v then h.choose else 0 :=
    dite_congr (propext ⟨And.right, And.intro ⟨E.isOriented, E.isEndPair.1⟩⟩) (fun _ => rfl) fun _ => rfl
  rw [h0, h0]
  refine dite_choose_eq (valueEquiv hτ).toEquiv (valueEquiv hτ).map_zero fun v =>
    ⟨fun hv => (valueEquiv hτ).symm_apply_apply v ▸
      hs.star.isEndsForm (isBundleIso_star hτ) (h.symm fun i x hx => ?_)
        (h'.symm fun i x hx => ?_) hv, hs.isEndsForm hτ h h'⟩
  · have ht : (-2 : ℝ) < -1 := by norm_num
    exact hs.1 i _ ht x hx ▸ hτ.2.1 _ _ (E.leftEnd.isPiece.timeCons_mem ht hx)
  · have ht : (1 : ℝ) < 2 := by norm_num
    exact hs.2 i _ ht x hx ▸ hτ.2.1 _ _ (E.rightEnd.isPiece.timeCons_mem ht hx)

end IsStatic

end CobordismData

end FarTopology.Excision
