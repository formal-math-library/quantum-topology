/-
Changes of the sections over a cylinder act on the weighted Sobolev spaces.
-/
import Canon.Lemmas.InstantonFloer.Admissible.SobolevFramings
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.BorderPush
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Spaces

/-!
# Changes of sections over a cylinder

A linear change of the sections over the cylinder on a closed 3-manifold may carry the smooth
sections with compact support of one bundle to those of another one, with bounds for the weighted
Sobolev norms.  Then it acts on the weighted Sobolev spaces.  If it intertwines two operators on
smooth sections with compact support, it intertwines their extensions, so it carries framings and
signs for all small weights.

## Main definitions

* `FurtherProofs.InstantonKnot.Official.IsSectionMap P Q F`: the linear map `F` of sections is
  continuous from the sections of `P` to those of `Q`.
* `FurtherProofs.InstantonKnot.Official.IsSectionChange P Q F`: so is its inverse.

## Main results

* `FurtherProofs.InstantonKnot.Official.IsSectionChange.isFraming`: framings.
* `FurtherProofs.InstantonKnot.Official.IsSectionChange.isComplexFraming`: complex framings.
* `FurtherProofs.InstantonKnot.Official.IsSectionChange.hasRelSign`: relative signs.
* `FurtherProofs.InstantonKnot.Official.isTransportSign_transport`: signs of transports.
-/

open scoped Topology NNReal
open Set Filter MeasureTheory InstantonWeb InstantonFloer.Admissible
open FarTopology.InstantonClosed (BorderEquiv)
open SingularInstanton (Border TransportSign)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}

/-- The linear map `F` carries the smooth sections with compact support of `P` to those of `Q`, and
it is continuous for the weighted Sobolev norms. -/
structure IsSectionMap (P Q : BifoldBundle A) (F : (ℝ → FramePair A) →ₗ[ℝ] ℝ → FramePair A) :
    Prop where
  mem_testSections {u : ℝ → FramePair A} (hu : u ∈ testSections P) : F u ∈ testSections Q
  comp_mem_testForms {q : (ℝ → FramePair A) → ℝ} (hq : q ∈ testForms A) :
    (fun u => q (F u)) ∈ testForms A
  ae_tendsto {φ : ℕ → ℝ → FramePair A} {u : ℝ → FramePair A}
    (h : ∀ i, ∀ᵐ p, Tendsto (fun n => valueAt (φ n) i p) atTop (𝓝 (valueAt u i p))) (i : A.Index) :
    ∀ᵐ p, Tendsto (fun n => valueAt (F (φ n)) i p) atTop (𝓝 (valueAt (F u) i p))
  exists_normSq_le (ε : ℝ) (k : ℕ) {i : A.Index} {C : Set (Coord 3)} (hC : IsCompact C)
    (hCi : C ⊆ A.domain i) :
    ∃ K : ℝ≥0, ∀ u, k = 0 ∨ u ∈ testSections P → normSq ε k i C (F u) ≤ K * normSq ε k i C u

variable {P Q : BifoldBundle A}

namespace IsSectionMap

variable {F : (ℝ → FramePair A) →ₗ[ℝ] ℝ → FramePair A} (h : IsSectionMap P Q F) {ε : ℝ} {k : ℕ}
  {φ : ℕ → ℝ → FramePair A} {u : ℝ → FramePair A}

include h

theorem mem_nullPaths (hu : u ∈ nullPaths A) : F u ∈ nullPaths A := fun i => by
  have h1 := h.ae_tendsto (φ := fun _ => 0) (u := u) (fun i => by
    filter_upwards [hu i] with p hp
    rw [hp]
    exact tendsto_const_nhds) i
  filter_upwards [h1] with p hp
  rw [F.map_zero] at hp
  exact tendsto_nhds_unique hp tendsto_const_nhds

theorem tendsToIn (hφ : k = 0 ∨ ∀ n, φ n ∈ testSections P) (hu : TendsToIn ε k φ u) :
    TendsToIn ε k (fun n => F (φ n)) (F u) := by
  have := (compactCovers_nonempty_iff A).1 hu.2.1
  refine tendsToIn_iff.2 ⟨h.ae_tendsto hu.1, fun i C hC hCi => ?_⟩
  obtain ⟨K, hK⟩ := h.exists_normSq_le ε k hC hCi
  have h1 := ENNReal.Tendsto.const_mul (a := (K : ENNReal)) (hu.tendsto_normSq hC hCi)
    (.inr (by simp))
  rw [mul_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun n => ?_
  have h2 := hK _ (hφ.imp_right fun hφ => (testSubmodule P).sub_mem (hφ n.1) (hφ n.2))
  rwa [F.map_sub] at h2

end IsSectionMap

/-- The linear change `F` of sections is continuous with its inverse, from the sections of `P` to
those of `Q`. -/
structure IsSectionChange (P Q : BifoldBundle A) (F : (ℝ → FramePair A) ≃ₗ[ℝ] ℝ → FramePair A) :
    Prop where
  isSectionMap : IsSectionMap P Q F.toLinearMap
  isSectionMap_symm : IsSectionMap Q P F.symm.toLinearMap

namespace IsSectionChange

variable {F : (ℝ → FramePair A) ≃ₗ[ℝ] ℝ → FramePair A} (h : IsSectionChange P Q F) {ε : ℝ} {k : ℕ}

include h

theorem symm : IsSectionChange Q P F.symm :=
  ⟨h.isSectionMap_symm, h.isSectionMap⟩

private theorem map_nullPaths : (nullPaths A).map F.toLinearMap = nullPaths A :=
  le_antisymm (Submodule.map_le_iff_le_comap.2 fun _ hu => h.isSectionMap.mem_nullPaths hu)
    fun u hu => ⟨F.symm u, h.isSectionMap_symm.mem_nullPaths hu, F.apply_symm_apply u⟩

/-- The change of classes of sections. -/
def classEquiv : SectionClass A ≃ₗ[ℝ] SectionClass A :=
  Submodule.Quotient.equiv _ _ F h.map_nullPaths

theorem classEquiv_mk (u : ℝ → FramePair A) :
    h.classEquiv (Submodule.Quotient.mk u) = Submodule.Quotient.mk (F u) :=
  rfl

theorem symm_classEquiv_mk (u : ℝ → FramePair A) :
    h.classEquiv.symm (Submodule.Quotient.mk u) = Submodule.Quotient.mk (F.symm u) :=
  rfl

theorem classEquiv_mem {u : SectionClass A} (hu : u ∈ sobolevSpace P ε k) :
    h.classEquiv u ∈ sobolevSpace Q ε k := by
  obtain ⟨v, φ, rfl, hφ, hv⟩ := hu
  exact ⟨F v, _, rfl, fun n => h.isSectionMap.mem_testSections (hφ n),
    h.isSectionMap.tendsToIn (.inr hφ) hv⟩

private theorem out_symm (u : SectionClass A) :
    (h.classEquiv.symm u).out - F.symm u.out ∈ nullPaths A := by
  rw [← Submodule.Quotient.eq]
  refine (Quotient.out_eq _).trans ?_
  rw [← h.symm_classEquiv_mk]
  exact congrArg h.classEquiv.symm (Quotient.out_eq u).symm

theorem comp_mem_classForms {q : SectionClass A → ℝ} (hq : q ∈ classForms A) :
    (fun u => q (h.classEquiv.symm u)) ∈ classForms A := by
  obtain ⟨r, hr, rfl⟩ := hq
  exact ⟨fun u => r (F.symm u), h.isSectionMap_symm.comp_mem_testForms hr,
    funext fun u => apply_eq_of_mem_testForms hr (h.out_symm u)⟩

/-- The change of sections as a change of the unknowns and right-hand sides of the equations. -/
def borderEquiv (ε : ℝ) : BorderEquiv (sobolevSpace P ε 1) (sobolevSpace P ε 0) (classForms A)
    (sobolevSpace Q ε 1) (sobolevSpace Q ε 0) (classForms A) where
  unknown := h.classEquiv
  rhs := h.classEquiv
  mem_unknown u := ⟨fun hu => h.classEquiv.symm_apply_apply u ▸ h.symm.classEquiv_mem hu,
    h.classEquiv_mem⟩
  mem_rhs u := ⟨fun hu => h.classEquiv.symm_apply_apply u ▸ h.symm.classEquiv_mem hu,
    h.classEquiv_mem⟩
  mem_form q := ⟨fun hq => by
    have h1 := h.symm.comp_mem_classForms hq
    exact (funext fun u => congrArg q (h.classEquiv.symm_apply_apply u) :
      (fun u => q (h.classEquiv.symm (h.classEquiv u))) = q) ▸ h1, h.comp_mem_classForms⟩

/-- The vectors and functions of a border carried along. -/
theorem isTestBorder {b : Border (ℝ → FramePair A) (ℝ → FramePair A)} (hb : IsTestBorder P b) :
    IsTestBorder Q (b.transport F F.symm) := by
  obtain ⟨m, n, ψ, q, N⟩ := b
  exact ⟨fun j => h.isSectionMap.mem_testSections (hb.1 j),
    fun i => h.isSectionMap_symm.comp_mem_testForms (hb.2 i)⟩

theorem push_classBorder {b : Border (ℝ → FramePair A) (ℝ → FramePair A)} (hb : IsTestBorder P b) :
    (h.borderEquiv ε).push (classBorder b) = classBorder (b.transport F F.symm) := by
  obtain ⟨m, n, ψ, q, N⟩ := b
  have h1 : (fun u : SectionClass A => q (h.classEquiv.symm u).out) = fun u => q (F.symm u.out) :=
    funext fun u => funext fun i => apply_eq_of_mem_testForms (hb.2 i) (h.out_symm u)
  exact congrArg (fun q => (⟨m, n, _, q, N⟩ : Border (SectionClass A) (SectionClass A))) h1

variable {D D' : (ℝ → FramePair A) → ℝ → FramePair A}
  (hD : ∀ u ∈ testSections P, D' (F u) = F (D u))

include hD

/-- The inverse change intertwines the operators the other way. -/
theorem intertwines_symm : ∀ u ∈ testSections Q, D (F.symm u) = F.symm (D' u) := fun u hu => by
  have h1 : D' (F (F.symm u)) = F (D (F.symm u)) :=
    hD _ (h.isSectionMap_symm.mem_testSections hu)
  rw [F.apply_symm_apply] at h1
  rw [h1, F.symm_apply_apply]

private theorem isImage {u w : SectionClass A} (hw : IsImage P ε D u w) :
    IsImage Q ε D' (h.classEquiv u) (h.classEquiv w) := by
  obtain ⟨v, v', φ, rfl, rfl, hφ, hv, hv'⟩ := hw
  refine ⟨F v, F v', _, rfl, rfl, fun n => h.isSectionMap.mem_testSections (hφ n),
    h.isSectionMap.tendsToIn (.inr hφ) hv, ?_⟩
  exact (funext fun n => hD _ (hφ n) : (fun n => D' (F (φ n))) = fun n => F (D (φ n))) ▸
    h.isSectionMap.tendsToIn (.inl rfl) hv'

/-- **The extensions of two operators** which the change of sections intertwines. -/
theorem extend_classEquiv (u : SectionClass A) :
    InstantonFloer.Admissible.extend Q ε D' (h.classEquiv u) =
      h.classEquiv (InstantonFloer.Admissible.extend P ε D u) := by
  have h1 (w : SectionClass A) : IsImage Q ε D' (h.classEquiv u) w ↔
      IsImage P ε D u (h.classEquiv.symm w) := by
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · have h2 := h.symm.isImage (h.intertwines_symm hD) hw
      rwa [show h.symm.classEquiv (h.classEquiv u) = u from h.classEquiv.symm_apply_apply u] at h2
    · have h2 := h.isImage hD hw
      rwa [LinearEquiv.apply_symm_apply] at h2
  have h2 : (∃! w, IsImage Q ε D' (h.classEquiv u) w) ↔ ∃! w, IsImage P ε D u w :=
    (existsUnique_congr h1).trans (h.classEquiv.symm.toEquiv.existsUnique_congr fun _ => .rfl)
  unfold InstantonFloer.Admissible.extend
  by_cases h3 : ∃! w, IsImage P ε D u w
  · rw [dif_pos h3, dif_pos (h2.2 h3)]
    exact (h2.2 h3).unique (h2.2 h3).choose_spec.1 (h.isImage hD h3.choose_spec.1)
  · rw [dif_neg h3, dif_neg (mt h2.1 h3), map_zero]

variable {b c : Border (ℝ → FramePair A) (ℝ → FramePair A)}

/-- **Framings** carried by a change of sections. -/
theorem isFraming (hb : IsFraming P D b) : IsFraming Q D' (b.transport F F.symm) :=
  ⟨h.isTestBorder hb.1, hb.2.mono fun ε hε => h.push_classBorder hb.1 ▸
    ((h.borderEquiv ε).isFraming_push_iff (h.extend_classEquiv hD) _).2 hε⟩

/-- **Complex framings** carried by a change of sections. -/
theorem isComplexFraming {J J' : (ℝ → FramePair A) → ℝ → FramePair A}
    (hJ : ∀ u, J' (F u) = F (J u))
    (hJ' : ∀ u v, u - v ∈ nullPaths A → J' u - J' v ∈ nullPaths A)
    (hb : IsComplexFraming P D J b) : IsComplexFraming Q D' J' (b.transport F F.symm) := by
  have h1 (u : SectionClass A) : mapClass J' (h.classEquiv u) = h.classEquiv (mapClass J u) :=
    ((Submodule.Quotient.eq _).2 (hJ' _ _ (h.symm.out_symm u))).trans
      (congrArg Submodule.Quotient.mk (hJ u.out))
  exact ⟨h.isTestBorder hb.1, hb.2.mono fun ε hε => h.push_classBorder hb.1 ▸
    isComplexFraming_push (h.borderEquiv ε) (fun u _ => h.extend_classEquiv hD u) h1 h1 hε⟩

/-- **Relative signs** carried by a change of sections. -/
theorem hasRelSign [CompactSpace M] (hb : IsTestBorder P b) (hc : IsTestBorder P c) {s : ℤ}
    (hs : HasRelSign P D b c s) :
    HasRelSign Q D' (b.transport F F.symm) (c.transport F F.symm) s :=
  hs.mono fun ε hε => by
    rw [← h.push_classBorder hb, ← h.push_classBorder hc]
    exact ((h.borderEquiv ε).relSign_push (h.extend_classEquiv hD)
      (fun _ hu _ hv => (sobolevSubmodule P ε 0).sub_mem hu hv) (sobolevSubmodule P ε 0).zero_mem
        _ _).trans hε

end IsSectionChange

/-- **Signs of transports** carried by changes of sections. -/
theorem isTransportSign_transport [CompactSpace M] {F : ℝ → (ℝ → FramePair A) ≃ₗ[ℝ] ℝ → FramePair A}
    (h : ∀ T, IsSectionChange P Q (F T)) {D D' : ℝ → ℝ → (ℝ → FramePair A) → ℝ → FramePair A}
    (hD : ∀ T r, ∀ u ∈ testSections P, D' T r (F T u) = F T (D T r u))
    {b c : ℝ → Border (ℝ → FramePair A) (ℝ → FramePair A)} (hb : ∀ T, IsTestBorder P (b T))
    (hc : ∀ T, IsTestBorder P (c T)) {s : ℤ} (hs : IsTransportSign P D b c s) :
    IsTransportSign Q D' (fun T => (b T).transport (F T) (F T).symm)
      (fun T => (c T).transport (F T) (F T).symm) s :=
  hs.mono fun ε hε => hε.mono fun T hT => by
    rw [← (h T).push_classBorder (hb T), ← (h T).push_classBorder (hc T)]
    exact ((h T).borderEquiv ε).transportSign_push
      (fun _ hu _ hv => (sobolevSubmodule P ε 0).sub_mem hu hv) (sobolevSubmodule P ε 0).zero_mem
        (fun r => (h T).extend_classEquiv (hD T r)) hT

end FurtherProofs.InstantonKnot.Official
