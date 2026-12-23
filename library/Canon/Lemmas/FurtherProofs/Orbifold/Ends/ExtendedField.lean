/-
Fields on an open manifold as fields on an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twist.Support
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.WindowVolume

/-!
# Extended fields

Over a window of an orbifold of dimension three let a field be given that depends on a connection
and whose averages are taken in a compact set.  Then it vanishes off this set, and its extension by
zero is such a field over the orbifold.

## Main definitions

* `FurtherProofs.Orbifold.MetricBundle.IsWindow.extendMajorant`: averages in a window.
* `FurtherProofs.Orbifold.MetricBundle.IsWindow.extendField`: fields extended by zero.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (Majorant)

noncomputable section

namespace FurtherProofs

namespace InstantonKnot.SliceField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] {S : MetricFrame I N 3} {G : QuaternionBundle S} {P : SliceField G}
  {K : Set N} {A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {y : N}

/-- The field vanishes off the set in which the averages are taken. -/
theorem toFun_eq_zero_of_notMem (hK : IsCompact K) (hP : DependsOn P.majorant.toFun K)
    (hA : G.IsConnection A) (hy : y ∉ K) : P.toFun A y = 0 :=
  P.toFun_eq_zero_of_dependsOn (K := Kᶜ) (by rwa [compl_compl]) hA
    (by rwa [hK.isClosed.isOpen_compl.interior_eq])

/-- The derivatives vanish there as well. -/
theorem deriv_eq_zero_of_notMem (hK : IsCompact K) (hP : DependsOn P.majorant.toFun K)
    (hA : G.IsConnection A) (ha : G.IsConnection a) (hy : y ∉ K) : P.deriv A a y = 0 := by
  have h1 := P.hasDerivAt 0 y (hA.line ha)
  have h2 : (fun y => _root_.deriv (fun s : ℝ => (A + s • a) y) 0) = a := funext fun y => by
    have h2 : HasDerivAt (fun s : ℝ => (A + s • a) y) (a y) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (a y)).const_add (A y)
    exact h2.deriv
  have h3 : (fun s : ℝ => P.toFun (A + s • a) y) = fun _ => 0 :=
    funext fun s => toFun_eq_zero_of_notMem hK hP ((hA.line ha).isConnection s) hy
  rw [h2, zero_smul, add_zero, h3] at h1
  exact h1.unique (hasDerivAt_const 0 0)

end InstantonKnot.SliceField

namespace Orbifold.MetricBundle.IsWindow

open InstantonKnot.SliceField

section Extend

variable {X N W : Type*} [Zero W] {e : N → X} (he : Function.Injective e)
include he

/-- Extension by zero over the cylinder. -/
theorem extend_prodMap (g : ℝ × N → W) (p : ℝ × X) : Function.extend (Prod.map id e) g 0 p =
    Function.extend e (fun y => g (p.1, y)) 0 p.2 := by
  obtain ⟨t, x⟩ := p
  by_cases h : ∃ y, e y = x
  · obtain ⟨y, rfl⟩ := h
    exact ((Function.injective_id.prodMap he).extend_apply g 0 (t, y)).trans
      (he.extend_apply (fun y => g (t, y)) 0 y).symm
  · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ fun ⟨q, hq⟩ =>
      h ⟨q.2, congrArg Prod.snd hq⟩]
    rfl

/-- Functions extended from a part of the window vanish off the part. -/
theorem extend_eq_zero {f : N → W} {K : Set N} (hf : ∀ y ∉ K, f y = 0) {x : X} (hx : x ∉ e '' K) :
    Function.extend e f 0 x = 0 := by
  by_cases h : ∃ y, e y = x
  · obtain ⟨y, rfl⟩ := h
    rw [he.extend_apply]
    exact hf y fun hy => hx ⟨y, hy, rfl⟩
  · exact Function.extend_apply' _ _ _ h

end Extend

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {e : N → X} {K : Set N}

section Path

variable {n : ℕ} {T : MetricFrame I X n} {S : InstantonKnot.MetricFrame I' N n}
  {F : QuaternionBundle T} {G : InstantonKnot.QuaternionBundle S}
  (h : F.toMetricBundle.IsWindow G.toMetricBundle e) {A : ℝ → X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
include h

/-- The extension of a path of connections. -/
theorem isConnectionPath_extend (hK : IsClosed (e '' K))
    {A : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : G.IsConnectionPath A)
    (h0 : ∀ t, ∀ x ∉ K, A t x = 0) : F.IsConnectionPath fun t => Function.extend e (A t) 0 := by
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  have h1 : Prod.map (id : ℝ → ℝ) e '' (univ ×ˢ K) = univ ×ˢ (e '' K) := by
    rw [prodMap_image_prod, image_id]
  refine ⟨?_, fun t x i => ?_⟩
  · have h2 := h.forms.cylinder.isSmooth_extend (K := univ ×ˢ K) (h1 ▸ isClosed_univ.prod hK) hA.1
      fun p hp => h0 p.1 p.2 fun hp' => hp ⟨mem_univ _, hp'⟩
    exact (congrArg F.forms.cylinder.IsSmooth (funext fun p =>
      extend_prodMap h.isOpenEmbedding.injective (fun q : ℝ × N => A q.1 q.2) p)).mp h2
  · by_cases hx : ∃ y, e y = x
    · obtain ⟨y, rfl⟩ := hx
      rw [h.isOpenEmbedding.injective.extend_apply, hA.2]
    · rw [Function.extend_apply' _ _ _ hx]
      rfl

variable [I.Boundaryless]

/-- The restriction of a path of connections. -/
theorem isConnectionPath_comp (hA : F.IsConnectionPath A) :
    G.IsConnectionPath fun t => A t ∘ e := by
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  have h1 := h.forms.cylinder.isBelow.isSmooth_comp hA.1
  exact ⟨h1, fun t x => hA.2 t (e x)⟩

/-- The restriction of a connection. -/
theorem isConnection_comp {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnection A) :
    G.IsConnection (A ∘ e) := (h.isConnectionPath_comp hA.path).isConnection 0

/-- The sizes of a path of connections. -/
theorem orderSize_path (hA : F.IsConnectionPath A) (m : ℕ) (t : ℝ) (y : N) :
    F.forms.cylinder.orderSize m (fun p => A p.1 p.2) (t, e y) =
      G.forms.cylinder.orderSize m (fun p => A p.1 (e p.2)) (t, y) := by
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  exact (h.forms.cylinder.isBelow.orderSize_comp (x := (t, y)) m (hA.1.isSmoothAt _)).symm

/-- The sizes of an extended path of connections. -/
theorem orderSize_extend (hK : IsClosed (e '' K)) {A : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hA : G.IsConnectionPath A) (h0 : ∀ t, ∀ x ∉ K, A t x = 0) (m : ℕ) (t : ℝ) (y : N) :
    F.forms.cylinder.orderSize m (fun p => Function.extend e (A p.1) 0 p.2) (t, e y) =
      G.forms.cylinder.orderSize m (fun p => A p.1 p.2) (t, y) := by
  refine (h.orderSize_path (h.isConnectionPath_extend hK hA h0) m t y).trans ?_
  simp only [h.isOpenEmbedding.injective.extend_apply]

omit [I.Boundaryless] [FiniteDimensional ℝ E'] in
/-- The sizes vanish off the part of the window. -/
theorem orderSize_extend_eq_zero (hK : IsClosed (e '' K))
    {A : ℝ → N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (h0 : ∀ t, ∀ x ∉ K, A t x = 0) (m : ℕ) (t : ℝ)
    {x : X} (hx : x ∉ e '' K) :
    F.forms.cylinder.orderSize m (fun p => Function.extend e (A p.1) 0 p.2) (t, x) = 0 := by
  refine orderSize_eq_zero_of_notMem_tsupport m (notMem_tsupport_iff_eventuallyEq.2 ?_)
  filter_upwards [(hK.isOpen_compl.preimage continuous_snd).mem_nhds hx] with p hp
  exact extend_eq_zero h.isOpenEmbedding.injective (h0 p.1) hp

end Path

variable [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]

section Support

variable {S : InstantonKnot.MetricFrame I' N 3} {G : InstantonKnot.QuaternionBundle S} [T2Space N]
  {P : InstantonKnot.SliceField G} {A a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {y : N}

variable [I.Boundaryless] {T : MetricFrame I X 3} {F : QuaternionBundle T}
  (h : F.toMetricBundle.IsWindow G.toMetricBundle e) {A a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {x : X}
include h

private theorem extend_toFun_eq_zero (hK : IsCompact K) (hP : DependsOn P.majorant.toFun K)
    (hA : F.IsConnection A) (hx : x ∉ e '' K) : Function.extend e (P.toFun (A ∘ e)) 0 x = 0 :=
  extend_eq_zero h.isOpenEmbedding.injective
    (fun _ hy => toFun_eq_zero_of_notMem hK hP (h.isConnection_comp hA) hy) hx

private theorem extend_deriv_eq_zero (hK : IsCompact K) (hP : DependsOn P.majorant.toFun K)
    (hA : F.IsConnection A) (ha : F.IsConnection a) (hx : x ∉ e '' K) :
    Function.extend e (P.deriv (A ∘ e) (a ∘ e)) 0 x = 0 :=
  extend_eq_zero h.isOpenEmbedding.injective (fun _ hy => deriv_eq_zero_of_notMem hK hP
    (h.isConnection_comp hA) (h.isConnection_comp ha) hy) hx

end Support

variable [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]
  [BoundarylessManifold I' N] [SigmaCompactSpace N]

/-- **Averages in a part of a window** are averages in the orbifold. -/
def extendMajorant {n : ℕ} {T : MetricFrame I X n} {S : InstantonKnot.MetricFrame I' N n}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}
    {G : InstantonKnot.MetricBundle S V} (h : F.IsWindow G e) (J : Majorant S.volume)
    (hK : MeasurableSet K) : Majorant T.volume where
  toFun f := Function.extend e (K.indicator (J.toFun (f ∘ e))) 0
  bound := J.bound
  mono {f g} hfg x := by
    by_cases hx : ∃ y, e y = x
    · obtain ⟨y, rfl⟩ := hx
      simp only [h.isOpenEmbedding.injective.extend_apply]
      exact indicator_le_indicator (J.mono (fun z => hfg (e z)) y)
    · rw [Function.extend_apply' _ _ _ hx, Function.extend_apply' _ _ _ hx]
  add_le {f g} hf hg x := by
    have he := h.isOpenEmbedding.measurableEmbedding.measurable
    rw [Pi.add_apply]
    by_cases hx : ∃ y, e y = x
    · obtain ⟨y, rfl⟩ := hx
      simp only [h.isOpenEmbedding.injective.extend_apply]
      rw [← Pi.add_apply, ← indicator_add']
      exact indicator_le_indicator (J.add_le (hf.comp he) (hg.comp he) y)
    · rw [Function.extend_apply' _ _ _ hx]
      exact zero_le
  smul c f hf := by
    have he := h.isOpenEmbedding.measurableEmbedding.measurable
    funext x
    by_cases hx : ∃ y, e y = x
    · obtain ⟨y, rfl⟩ := hx
      simp only [h.isOpenEmbedding.injective.extend_apply]
      rw [show (fun x => c * f x) ∘ e = fun y => c * (f ∘ e) y from rfl, J.smul c (hf.comp he)]
      by_cases hy : y ∈ K <;> simp [hy]
    · simp only [Function.extend_apply' _ _ _ hx, Pi.zero_apply, mul_zero]
  measurable {f} hf := by
    have he := h.isOpenEmbedding.measurableEmbedding
    exact he.measurable_extend ((J.measurable (hf.comp he.measurable)).indicator hK)
      measurable_zero
  eLpNorm_le {f p} hf hp := by
    have he := h.isOpenEmbedding.measurableEmbedding.measurable
    rw [h.eLpNorm_extend]
    refine (eLpNorm_indicator_le _).trans ?_
    exact (J.eLpNorm_le (hf.comp he) hp).trans (mul_le_mul_right (h.eLpNorm_comp_le f p) _)

variable {T : MetricFrame I X 3} {S : InstantonKnot.MetricFrame I' N 3} {F : QuaternionBundle T}
  {G : InstantonKnot.QuaternionBundle S} (h : F.toMetricBundle.IsWindow G.toMetricBundle e)

/-- The averages at a point of the part of the window. -/
theorem extendMajorant_apply {J : Majorant S.volume} {hK : MeasurableSet K} {y : N} (hy : y ∈ K)
    (f : X → ℝ≥0∞) : (h.extendMajorant J hK).toFun f (e y) = J.toFun (f ∘ e) y :=
  (h.isOpenEmbedding.injective.extend_apply _ _ _).trans (indicator_of_mem hy _)

/-- The averages on the slices of a cylinder. -/
theorem extendMajorant_slice (J : Majorant S.volume) (hK : MeasurableSet K) (f : ℝ × X → ℝ≥0∞) :
    (fun p : ℝ × X => (h.extendMajorant J hK).toFun (fun y => f (p.1, y)) p.2) =
      Function.extend (Prod.map id e) ((Prod.snd ⁻¹' K).indicator fun p : ℝ × N =>
        J.toFun (fun y => f (p.1, e y)) p.2) 0 :=
  funext fun p => (extend_prodMap h.isOpenEmbedding.injective ((Prod.snd ⁻¹' K).indicator
    fun p : ℝ × N => J.toFun (fun y => f (p.1, e y)) p.2) p).symm

/-- The averages of the sizes of a path of connections. -/
theorem majorant_orderSize (J : Majorant S.volume) (hK : MeasurableSet K)
    {A : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : F.IsConnectionPath A) (i : ℕ) (t : ℝ) {y : N}
    (hy : y ∈ K) : J.toFun (fun z =>
      G.forms.cylinder.orderSize i (fun p => A p.1 (e p.2)) (t, z)) y =
        (h.extendMajorant J hK).toFun (fun z =>
          F.forms.cylinder.orderSize i (fun p => A p.1 p.2) (t, z)) (e y) := by
  rw [h.extendMajorant_apply hy]
  exact congrArg (fun g => J.toFun g y) (funext fun z => (h.orderSize_path hA i t z).symm)

variable [T2Space N] [T2Space X]

section Orders

variable {P : InstantonKnot.SliceField G} (hK : IsCompact K) (hP : DependsOn P.majorant.toFun K)
  {A a : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {t : ℝ} {x : X} {m : ℕ} {C R B : ℝ≥0}
include hK hP

/-- The sizes of the extension of a field along a path of connections. -/
theorem orderSize_extend_toFun_le (hC : ∀ y, G.IsConnectionPath (fun t => A t ∘ e) → 1 ≤ R →
      (∀ i, 1 ≤ i → i ≤ m → P.majorant.toFun (fun z =>
        G.forms.cylinder.orderSize i (fun p => (A p.1 ∘ e) p.2) (t, z)) y ≤ R ^ i) →
        G.forms.cylinder.orderSize m (fun p => P.toFun (A p.1 ∘ e) p.2) (t, y) ≤ C * R ^ m)
    (hA : F.IsConnectionPath A) (hR : 1 ≤ R)
    (h1 : ∀ i, 1 ≤ i → i ≤ m → (h.extendMajorant P.majorant hK.measurableSet).toFun (fun y =>
      F.forms.cylinder.orderSize i (fun p => A p.1 p.2) (t, y)) x ≤ R ^ i) :
    F.forms.cylinder.orderSize m (fun p => Function.extend e (P.toFun (A p.1 ∘ e)) 0 p.2) (t, x) ≤
      C * R ^ m := by
  have hK' := (hK.image h.isOpenEmbedding.continuous).isClosed
  have hA' := h.isConnectionPath_comp hA
  have h0 (t : ℝ) (y : N) (hy : y ∉ K) : P.toFun (A t ∘ e) y = 0 :=
    toFun_eq_zero_of_notMem hK hP (hA'.isConnection t) hy
  by_cases hx : x ∈ e '' K
  · obtain ⟨y, hy, rfl⟩ := hx
    rw [h.orderSize_extend hK' (P.isConnectionPath hA') h0]
    exact hC y hA' hR fun i hi him =>
      (h.majorant_orderSize P.majorant hK.measurableSet hA i t hy).trans_le (h1 i hi him)
  · rw [h.orderSize_extend_eq_zero hK' h0 m t hx]
    exact zero_le

/-- The sizes of the extension of the derivative of a field along two paths. -/
theorem orderSize_extend_deriv_le (hC : ∀ y, G.IsConnectionPath (fun t => A t ∘ e) →
      G.IsConnectionPath (fun t => a t ∘ e) → 1 ≤ R →
      (∀ i, 1 ≤ i → i ≤ m → P.majorant.toFun (fun z =>
        G.forms.cylinder.orderSize i (fun p => (A p.1 ∘ e) p.2) (t, z)) y ≤ R ^ i) →
      (∀ i ≤ m, P.majorant.toFun (fun z =>
        G.forms.cylinder.orderSize i (fun p => (a p.1 ∘ e) p.2) (t, z)) y ≤ B * R ^ i) →
        G.forms.cylinder.orderSize m (fun p => P.deriv (A p.1 ∘ e) (a p.1 ∘ e) p.2) (t, y) ≤
          C * B * R ^ m)
    (hA : F.IsConnectionPath A) (ha : F.IsConnectionPath a) (hR : 1 ≤ R)
    (h1 : ∀ i, 1 ≤ i → i ≤ m → (h.extendMajorant P.majorant hK.measurableSet).toFun (fun y =>
      F.forms.cylinder.orderSize i (fun p => A p.1 p.2) (t, y)) x ≤ R ^ i)
    (h2 : ∀ i ≤ m, (h.extendMajorant P.majorant hK.measurableSet).toFun (fun y =>
      F.forms.cylinder.orderSize i (fun p => a p.1 p.2) (t, y)) x ≤ B * R ^ i) :
    F.forms.cylinder.orderSize m
      (fun p => Function.extend e (P.deriv (A p.1 ∘ e) (a p.1 ∘ e)) 0 p.2) (t, x) ≤
        C * B * R ^ m := by
  have hK' := (hK.image h.isOpenEmbedding.continuous).isClosed
  have hA' := h.isConnectionPath_comp hA
  have ha' := h.isConnectionPath_comp ha
  have h0 (t : ℝ) (y : N) (hy : y ∉ K) : P.deriv (A t ∘ e) (a t ∘ e) y = 0 :=
    deriv_eq_zero_of_notMem hK hP (hA'.isConnection t) (ha'.isConnection t) hy
  by_cases hx : x ∈ e '' K
  · obtain ⟨y, hy, rfl⟩ := hx
    rw [h.orderSize_extend hK' (P.isConnectionPath_deriv hA' ha') h0]
    exact hC y hA' ha' hR (fun i hi him =>
      (h.majorant_orderSize P.majorant hK.measurableSet hA i t hy).trans_le (h1 i hi him))
        fun i him =>
          (h.majorant_orderSize P.majorant hK.measurableSet ha i t hy).trans_le (h2 i him)
  · rw [h.orderSize_extend_eq_zero hK' h0 m t hx]
    exact zero_le

end Orders

/-- **The extension of a field** whose averages are taken in a compact set. -/
def extendField (P : InstantonKnot.SliceField G) (hK : IsCompact K)
    (hP : DependsOn P.majorant.toFun K) : SliceField F where
  toFun A := Function.extend e (P.toFun (A ∘ e)) 0
  deriv A a := Function.extend e (P.deriv (A ∘ e) (a ∘ e)) 0
  majorant := h.extendMajorant P.majorant hK.measurableSet
  bound := P.bound
  isConnectionPath hA := h.isConnectionPath_extend (hK.image h.isOpenEmbedding.continuous).isClosed
    (P.isConnectionPath (h.isConnectionPath_comp hA)) fun t _ hy =>
      toFun_eq_zero_of_notMem hK hP ((h.isConnectionPath_comp hA).isConnection t) hy
  isConnectionPath_deriv hA ha := h.isConnectionPath_extend
    (hK.image h.isOpenEmbedding.continuous).isClosed
    (P.isConnectionPath_deriv (h.isConnectionPath_comp hA) (h.isConnectionPath_comp ha))
      fun t _ hy => deriv_eq_zero_of_notMem hK hP ((h.isConnectionPath_comp hA).isConnection t)
        ((h.isConnectionPath_comp ha).isConnection t) hy
  hasDerivAt {A} t x hA := by
    by_cases hx : ∃ y, e y = x
    · obtain ⟨y, rfl⟩ := hx
      simp only [h.isOpenEmbedding.injective.extend_apply]
      exact P.hasDerivAt t y (h.isConnectionPath_comp hA)
    · simp only [Function.extend_apply' _ _ _ hx]
      exact hasDerivAt_const t _
  deriv_add {A a b} hA ha hb := by
    funext x
    rw [Pi.add_apply]
    by_cases hx : ∃ y, e y = x
    · obtain ⟨y, rfl⟩ := hx
      simp only [h.isOpenEmbedding.injective.extend_apply]
      exact congrFun (P.deriv_add (h.isConnection_comp hA) (h.isConnection_comp ha)
        (h.isConnection_comp hb)) y
    · simp only [Function.extend_apply' _ _ _ hx, Pi.zero_apply, add_zero]
  deriv_smul {A a} c hA ha := by
    funext x
    rw [Pi.smul_apply]
    by_cases hx : ∃ y, e y = x
    · obtain ⟨y, rfl⟩ := hx
      simp only [h.isOpenEmbedding.injective.extend_apply]
      exact congrFun (P.deriv_smul c (h.isConnection_comp hA) (h.isConnection_comp ha)) y
    · simp only [Function.extend_apply' _ _ _ hx, Pi.zero_apply, smul_zero]
  enorm_le {A} x hA := by
    by_cases hx : x ∈ e '' K
    · obtain ⟨y, -, rfl⟩ := hx
      rw [h.isOpenEmbedding.injective.extend_apply]
      exact P.enorm_le y (h.isConnection_comp hA)
    · rw [h.extend_toFun_eq_zero hK hP hA hx, enorm_zero]
      exact zero_le
  enorm_mul_sub_le {A B f} x hA hB hf := by
    by_cases hx : x ∈ e '' K
    · obtain ⟨y, hy, rfl⟩ := hx
      rw [h.extendMajorant_apply hy]
      simp only [h.isOpenEmbedding.injective.extend_apply]
      refine (P.enorm_mul_sub_le y (h.isConnection_comp hA) (h.isConnection_comp hB)
        (h.isBelow.isSmooth_comp hf)).trans_eq (congrArg (fun g => P.majorant.toFun g y)
          (funext fun z => ?_))
      simp only [h.isBelow.deriv_comp (hf.isDiffAt _)]
      rfl
    · simp only [h.extend_toFun_eq_zero hK hP hA hx, h.extend_toFun_eq_zero hK hP hB hx,
        PiLp.zero_apply, mul_zero, zero_mul, sub_zero]
      exact enorm_zero.trans_le zero_le
  enorm_deriv_le {A a} x hA ha := by
    by_cases hx : x ∈ e '' K
    · obtain ⟨y, hy, rfl⟩ := hx
      rw [h.extendMajorant_apply hy, h.isOpenEmbedding.injective.extend_apply]
      exact P.enorm_deriv_le y (h.isConnection_comp hA) (h.isConnection_comp ha)
    · rw [h.extend_deriv_eq_zero hK hP hA ha hx, enorm_zero]
      exact zero_le
  enorm_deriv_sub_le {A a b} x hA ha hb := by
    by_cases hx : x ∈ e '' K
    · obtain ⟨y, hy, rfl⟩ := hx
      rw [h.extendMajorant_apply hy, h.extendMajorant_apply hy]
      simp only [h.isOpenEmbedding.injective.extend_apply]
      exact P.enorm_deriv_sub_le y (h.isConnection_comp hA) (h.isConnection_comp ha)
        (h.isConnection_comp hb)
    · rw [h.extend_deriv_eq_zero hK hP (hA.add hb) ha hx, h.extend_deriv_eq_zero hK hP hA ha hx,
        sub_zero, enorm_zero]
      exact zero_le
  enorm_secondDifference_le {A a b c} x hA ha hb hc := by
    by_cases hx : x ∈ e '' K
    · obtain ⟨y, hy, rfl⟩ := hx
      rw [h.extendMajorant_apply hy, h.extendMajorant_apply hy, h.extendMajorant_apply hy]
      simp only [h.isOpenEmbedding.injective.extend_apply]
      exact P.enorm_secondDifference_le y (h.isConnection_comp hA) (h.isConnection_comp ha)
        (h.isConnection_comp hb) (h.isConnection_comp hc)
    · rw [h.extend_deriv_eq_zero hK hP ((hA.add hb).add hc) ha hx,
        h.extend_deriv_eq_zero hK hP (hA.add hb) ha hx,
        h.extend_deriv_eq_zero hK hP (hA.add hc) ha hx, h.extend_deriv_eq_zero hK hP hA ha hx,
        sub_zero, sub_zero, add_zero, enorm_zero]
      exact zero_le
  measurable_majorant {f} hf := by
    have he := h.cylinder.isOpenEmbedding.measurableEmbedding
    rw [h.extendMajorant_slice]
    exact he.measurable_extend ((P.measurable_majorant (hf.comp he.measurable)).indicator
      (measurable_snd hK.measurableSet)) measurable_zero
  majorant_one_le x := by
    by_cases hx : x ∈ e '' K
    · obtain ⟨y, hy, rfl⟩ := hx
      rw [h.extendMajorant_apply hy]
      exact P.majorant_one_le y
    · refine (extend_eq_zero h.isOpenEmbedding.injective (fun y hy => ?_) hx).trans_le zero_le
      exact indicator_of_notMem hy _
  eLpNorm_six_le {a} ha := by
    have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
    have ha' : G.cylinder.IsConnection (a ∘ Prod.map id e) :=
      ⟨h.cylinder.forms.isBelow.isSmooth_comp ha.1, fun p => ha.2 (Prod.map id e p)⟩
    rw [h.extendMajorant_slice P.majorant hK.measurableSet fun p => ‖a p‖ₑ,
      h.cylinder.eLpNorm_extend]
    refine (eLpNorm_indicator_le _).trans ((P.eLpNorm_six_le ha').trans (mul_le_mul_right ?_ _))
    have h1 : G.cylinder.forms.orderSize 1 (a ∘ Prod.map id e) =
        F.cylinder.forms.orderSize 1 a ∘ Prod.map id e :=
      funext fun p => h.cylinder.forms.isBelow.orderSize_comp 1 (ha.1.isSmoothAt _)
    rw [h1]
    exact h.cylinder.eLpNorm_comp_le _ 2
  orderSize_le m := by
    obtain ⟨C, hC⟩ := P.orderSize_le m
    exact ⟨C, fun A t x R hA hR h1 => h.orderSize_extend_toFun_le hK hP (hC _ t · R) hA hR h1⟩
  orderSize_deriv_le m := by
    obtain ⟨C, hC⟩ := P.orderSize_deriv_le m
    exact ⟨C, fun A a t x R B hA ha hR h1 h2 =>
      h.orderSize_extend_deriv_le hK hP (hC _ _ t · R B) hA ha hR h1 h2⟩

/-- The averages of an extended field. -/
theorem extendField_majorant {P : InstantonKnot.SliceField G} (hK : IsCompact K)
    (hP : DependsOn P.majorant.toFun K) {y : N} (hy : y ∈ K) (f : X → ℝ≥0∞) :
    (h.extendField P hK hP).majorant.toFun f (e y) = P.majorant.toFun (f ∘ e) y :=
  h.extendMajorant_apply (hK := hK.measurableSet) hy f

/-- The averages of an extended field are taken in the same set. -/
theorem dependsOn_extendField {P : InstantonKnot.SliceField G} (hK : IsCompact K)
    (hP : DependsOn P.majorant.toFun K) :
    DependsOn (h.extendField P hK hP).majorant.toFun (e '' K) := fun f g hfg => by
  refine congrArg (fun J => Function.extend e (K.indicator J) 0) (hP fun y hy => ?_)
  exact hfg _ (mem_image_of_mem e hy)

end Orbifold.MetricBundle.IsWindow

end FurtherProofs
