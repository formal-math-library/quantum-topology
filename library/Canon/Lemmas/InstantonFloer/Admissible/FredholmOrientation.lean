/-
Orientations of the determinant line of a Fredholm operator over the cylinder.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.DenseTargets
import Canon.Lemmas.InstantonFloer.Admissible.DetOrientations
import Canon.Lemmas.InstantonFloer.Admissible.FredholmWeights
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.BanachSpaces
import Canon.Lemmas.Supplements.DeterminantLine.Transport

/-!
# Orientations of the determinant line of a Fredholm operator

An operator of first order over the cylinder on a closed 3-manifold acts from `exp (-ε t) L²₁` to
`exp (-ε t) L²`.  If it is a Fredholm operator for all small `ε > 0`, then its framings and their
relative signs do not depend on the weight.  So the framings up to relative sign one are the two
orientations of the line `Λ^max (ker D) ⊗ (Λ^max (coker D))^*` for each small weight.

## Main results

* `InstantonFloer.Admissible.IsCylinderOperator.isFraming_iff_of_mem`,
  `InstantonFloer.Admissible.IsCylinderOperator.hasRelSign_iff_of_mem`: one weight is enough.
* `InstantonFloer.Admissible.DetOrientation.existsUnique_equiv_ray_of_fredholm`: the orientations of
  the determinant line.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal TensorProduct
open Set Filter MeasureTheory Module
open InstantonWeb FurtherProofs.InstantonKnot.Official
open Supplements.DeterminantLine (kernel image Line IsInducedBy exists_isInducedBy
  exists_equiv_isInducedBy isInducedBy_smul_iff)
open SingularInstanton (Border IsLinearOn relSign)
open FloerAnalysis.Orientation (Realisation natCard_orientations)
open ContinuousLinearMap (IsFredholm)

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Admissible

/-- **Relative signs** of two maps agree if their framings and the solutions of their extended
equations do. -/
private theorem relSign_congr {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T]
    [Module ℝ T] {D D' : U → T} {U0 U0' : Set U} {T0 T0' : Set T} {Q0 : Set (U → ℝ)}
    {T1 : Submodule ℝ T} (h : ∀ {m n : ℕ} {ψ : Fin m → T}, (∀ j, ψ j ∈ T1) →
      ∀ (Q : U → Fin n → ℝ) (N : Matrix (Fin n) (Fin m) ℝ) {w : T × (Fin n → ℝ)}, w.1 ∈ T1 → ∀ x,
        x.1 ∈ U0 ∧ Border.extend D ψ Q N x = w ↔ x.1 ∈ U0' ∧ Border.extend D' ψ Q N x = w)
    {f g : Border U T} (hf : f.IsFraming D U0 T0 Q0 ↔ f.IsFraming D' U0' T0' Q0)
    (hg : g.IsFraming D U0 T0 Q0 ↔ g.IsFraming D' U0' T0' Q0) (hfψ : ∀ j, f.ψ j ∈ T1)
    (hgψ : ∀ j, g.ψ j ∈ T1) : relSign D U0 T0 Q0 f g = relSign D' U0' T0' Q0 f g := by
  have hp {f : Border U T} (hf : ∀ j, f.ψ j ∈ T1) (μ : ℕ) (j : Fin μ) : f.padψ μ j ∈ T1 := by
    rw [Border.padψ]
    split_ifs
    exacts [hf _, T1.zero_mem]
  have hc (μ ν : ℕ) : Border.compMatrix D U0 (f.padψ μ) (g.padψ μ) (f.padQ ν) (g.padQ ν)
      (f.padM μ ν) (g.padM μ ν) = Border.compMatrix D' U0' (f.padψ μ) (g.padψ μ) (f.padQ ν)
        (g.padQ ν) (f.padM μ ν) (g.padM μ ν) := by
    ext l k
    have hs {w : T × (Fin ν → ℝ)} (hw : w.1 ∈ T1) :
        Border.solve D U0 (g.padψ μ) (g.padQ ν) (g.padM μ ν) w =
          Border.solve D' U0' (g.padψ μ) (g.padQ ν) (g.padM μ ν) w :=
      congrArg Classical.epsilon (funext fun x => propext (h (hp hgψ μ) _ _ hw x))
    simp only [Border.compMatrix, Matrix.of_apply]
    rw [hs]
    rcases k with k | k
    exacts [T1.sub_mem (hp hfψ μ k) (hp hgψ μ k), T1.zero_mem]
  rw [relSign, relSign, hf, hg, hc]

/-- **Framings up to relative sign one** are the two orientations of the determinant line, if both
signs occur. -/
private theorem existsUnique_equiv_of_signs {U T X : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup T] [Module ℝ T] {D : U → T} {U0 : Submodule ℝ U}
    (hD : IsLinearMap ℝ fun u : U0 => D u) {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
    {c : X → Border U T} (hc : ∀ x, (c x).IsFraming D U0 T0 Q0) {r : X → X → Prop}
    (hr : ∀ x y, r x y ↔ relSign D U0 T0 Q0 (c x) (c y) = 1) {x₀ x₁ : X}
    (h : relSign D U0 T0 Q0 (c x₀) (c x₁) = -1) :
    ∃! e : Quot r ≃ Ray ℝ (Line hD T0), ∀ x o, Quot.mk r x = o ↔ IsInducedBy (c x) (e o) := by
  have hc' (x : X) : (c x).IsFraming D U0 T0 univ := ⟨(hc x).1, fun _ => trivial, (hc x).2.2⟩
  choose o ho using fun x => exists_isInducedBy (hD := hD) (hc' x)
  have h1 (x : X) (p : Ray ℝ (Line hD T0)) : IsInducedBy (c x) p ↔ o x = p :=
    ⟨(ho x).unique (hc' x), fun h => h ▸ ho x⟩
  have h2 (x y : X) (σ : ℤˣ) : o y = σ • o x ↔ relSign D U0 T0 Q0 (c x) (c y) = σ := by
    rw [← h1, isInducedBy_smul_iff (hc x) (hc y) (ho x)]
  have h3 (x y : X) : r x y ↔ o x = o y := by
    have h4 := h2 x y 1
    rw [one_smul, Units.val_one] at h4
    rw [hr, ← h4, eq_comm]
  let f : Quot r → Ray ℝ (Line hD T0) := Quot.lift o fun x y h => (h3 x y).1 h
  have hf : Function.Bijective f := by
    refine ⟨?_, fun p => ?_⟩
    · rintro ⟨x⟩ ⟨y⟩ h
      exact Quot.sound ((h3 x y).2 h)
    · obtain ⟨e, -⟩ := exists_equiv_isInducedBy hD T0 (Q0 := univ) (fun _ _ => trivial) trivial
        (hc' x₀)
      have h4 := natCard_orientations hD (Q0 := univ) (fun _ _ => trivial) trivial (hc' x₀)
      rw [Nat.card_congr e, Nat.card_eq_two_iff' (o x₀)] at h4
      by_cases hp : p = o x₀
      · exact ⟨Quot.mk r x₀, hp.symm⟩
      · refine ⟨Quot.mk r x₁, h4.unique (fun h5 => ?_) hp⟩
        have h6 := (hr x₀ x₁).1 ((h3 x₀ x₁).2 h5.symm)
        rw [h] at h6
        exact absurd h6 (by decide)
  refine ⟨Equiv.ofBijective f hf, fun x p => ?_, fun e he => Equiv.ext ?_⟩
  · rw [h1, ← hf.1.eq_iff]
    rfl
  · rintro ⟨x⟩
    exact ((h1 x _).1 ((he x _).1 rfl)).symm

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} {ε δ : ℝ} {D : (ℝ → FramePair A) → ℝ → FramePair A}
  [CompactSpace M] [T2Space M]

/-- The classes of the smooth sections with compact support. -/
abbrev testClasses (P : BifoldBundle A) : Submodule ℝ (SectionClass A) :=
  (testSubmodule P).map (nullPaths A).mkQ

omit [CompactSpace M] [T2Space M] in
private theorem DetOrientation.isGivenBy_iff_mk {b : Border (ℝ → FramePair A) (ℝ → FramePair A)}
    (hb : IsFraming P D b) (o : DetOrientation P D) : o.IsGivenBy b ↔ Quot.mk _ ⟨b, hb⟩ = o :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨hb, h⟩⟩

namespace IsCylinderOperator

variable (hD : IsCylinderOperator P D)

include hD in
/-- The extension is linear. -/
theorem isLinearMap_extend (ε : ℝ) :
    IsLinearMap ℝ fun u : sobolevSubmodule P ε 1 => extend P ε D u := by
  obtain ⟨W, E, _, _, _, _, _, _, c, J, ν, J', h, h'⟩ := exists_isCompletion P ε
  obtain ⟨L, hL⟩ := hD.exists_operator h h'
  exact (h'.realises h hD.mem_testSections hL).isLinearMap

/-- The kernel of the operator from `exp (-ε t) L²₁` to `exp (-ε t) L²`. -/
abbrev Ker (ε : ℝ) : Type _ := kernel (hD.isLinearMap_extend ε)

/-- The cokernel of the operator from `exp (-ε t) L²₁` to `exp (-ε t) L²`. -/
abbrev Coker (ε : ℝ) : Type _ :=
  sobolevSubmodule P ε 0 ⧸ image (hD.isLinearMap_extend ε) (sobolevSubmodule P ε 0)

/-- An operator with kernel and cokernel of finite dimension is a Fredholm operator of the Banach
spaces. -/
theorem isFredholm_of_finite {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {c : E →ₗ[ℝ] SectionClass A} {J : testSubmodule P →ₗ[ℝ] E} {c' : W →ₗ[ℝ] SectionClass A}
    {J' : testSubmodule P →ₗ[ℝ] W} (h : IsCompletion P ε 0 c J) (h' : IsCompletion P ε 1 c' J')
    {L : W →L[ℝ] E} (hL : ∀ φ : testSubmodule P, L (J' φ) = J (hD.testMap φ))
    [FiniteDimensional ℝ (hD.Ker ε)] [FiniteDimensional ℝ (hD.Coker ε)] : IsFredholm L := by
  have hR := h'.realises h hD.mem_testSections hL
  have h0 (u : sobolevSubmodule P ε 1) :
      L (h'.sections u) = h.sections ⟨extend P ε D u, hR.mapsTo u⟩ := hR.comm u
  have h1 : L.ker ≤ (kernel (hD.isLinearMap_extend ε)).map h'.sections.toLinearMap := fun w hw => by
    refine ⟨h'.sections.symm w, ?_, h'.sections.apply_symm_apply w⟩
    have h2 := h0 (h'.sections.symm w)
    rw [h'.sections.apply_symm_apply, show L w = 0 from hw] at h2
    exact congrArg Subtype.val (h.sections.map_eq_zero_iff.1 h2.symm)
  have h2 : FiniteDimensional ℝ L.ker := Submodule.finiteDimensional_of_le h1
  have h3 : FiniteDimensional ℝ (E ⧸ L.range) := by
    refine Module.Finite.of_surjective ((image (hD.isLinearMap_extend ε) _).mapQ L.range
      h.sections.toLinearMap ?_) ?_
    · rintro f ⟨u, hu⟩
      exact ⟨h'.sections u, (h0 u).trans (congrArg h.sections (Subtype.ext hu))⟩
    · rintro ⟨y⟩
      exact ⟨Submodule.Quotient.mk (h.sections.symm y),
        congrArg Submodule.Quotient.mk (h.sections.apply_symm_apply y)⟩
  obtain ⟨C, hC⟩ := exists_isCompl L.range
  have : FiniteDimensional ℝ C := (Submodule.quotientEquivOfIsCompl _ C hC).finiteDimensional
  exact FloerAnalysis.isFredholm_of_semiFredholm h2
    (FarTopology.InstantonClosed.Cylinder.isClosed_range_of_finiteDimensional L C hC.sup_eq_top) h3

/-- **Framings can be tested on smooth data.** -/
theorem isFraming_classBorder_iff [FiniteDimensional ℝ (hD.Ker ε)]
    [FiniteDimensional ℝ (hD.Coker ε)] {b : Border (ℝ → FramePair A) (ℝ → FramePair A)}
    (hb : IsTestBorder P b) :
    (classBorder b).IsFraming (extend P ε D) (sobolevSpace P ε 1) (sobolevSpace P ε 0)
        (classForms A) ↔
      ∀ f ∈ testClasses P, ∀ y, ∃! x : SectionClass A × (Fin b.m → ℝ), x.1 ∈ sobolevSpace P ε 1 ∧
        Border.extend (extend P ε D) (classBorder b).ψ (classBorder b).Q (classBorder b).M x =
          (f, y) := by
  obtain ⟨W, E, _, _, _, _, _, _, c, J, ν, J', h, h'⟩ := exists_isCompletion P ε
  obtain ⟨L, hL⟩ := hD.exists_operator h h'
  have hF := hD.isFredholm_of_finite h h' hL
  let R := h'.realisation h
  have hR := h'.realises h hD.mem_testSections hL
  have h1 := (R.transportSign_iff_of_dense (T1 := testClasses P) ?_ (fun y η hη => ?_)
    (D := fun _ => extend P ε D) (L := fun _ => L) (fun _ _ => hR) (fun _ _ => hF)
    continuousOn_const (f := classBorder b) (g := classBorder b) (fun j => ⟨b.ψ j, hb.1 j, rfl⟩)
    fun j => ⟨b.ψ j, hb.1 j, rfl⟩).1 0 (by simp)
  · have h2 (i : Fin b.n) := Realisation.isLinearMap_form R
      (q := fun u => (classBorder b).Q u i) ⟨_, hb.2 i, rfl⟩
    exact h1.symm.trans ⟨fun h => h.2.2.2.2, fun h3 => ⟨fun j => ⟨b.ψ j, hb.1 j, rfl⟩,
      fun i => ⟨_, hb.2 i, rfl⟩, fun u hu v hv => funext fun i => (h2 i).map_add ⟨u, hu⟩ ⟨v, hv⟩,
      fun r u hu => funext fun i => (h2 i).map_smul r ⟨u, hu⟩, h3⟩⟩
  · rintro _ ⟨φ, hφ, rfl⟩
    exact (testClass P ε 0 ⟨φ, hφ⟩).2
  · obtain ⟨φ, hφ⟩ := h.denseRange.exists_dist_lt y hη
    refine ⟨testClass P ε 0 φ, ⟨φ, φ.2, rfl⟩, ?_⟩
    rw [← dist_eq_norm, dist_comm]
    exact (congrArg (dist y) (sections_testClass h φ)).trans_lt hφ

variable {S : Set ℝ} (hS : IsPreconnected S)
  (hF : ∀ ε ∈ S, FiniteDimensional ℝ (hD.Ker ε) ∧ FiniteDimensional ℝ (hD.Coker ε)) (hε : ε ∈ S)
  (hδ : δ ∈ S)

include hS hF hε hδ

/-- **Solutions whose image is smooth with compact support** are the same for all weights of an
interval over which the operator is Fredholm. -/
theorem isImage_iff_of_finite {φ : ℝ → FramePair A} (hφ : φ ∈ testSections P) (u : SectionClass A) :
    IsImage P δ D u (Submodule.Quotient.mk φ) ↔ IsImage P ε D u (Submodule.Quotient.mk φ) := by
  refine hS.induction₂ (fun ε δ => ∀ u, ∀ φ ∈ testSections P,
    IsImage P δ D u (Submodule.Quotient.mk φ) ↔ IsImage P ε D u (Submodule.Quotient.mk φ))
    (fun ε hε => ?_) (fun _ _ _ _ _ _ h h' u φ hφ => (h' u φ hφ).trans (h u φ hφ))
    (fun _ _ _ _ h u φ hφ => (h u φ hφ).symm) hε hδ u φ hφ
  obtain ⟨W, E, _, _, _, _, _, _, c, J, ν, J', h, h'⟩ := exists_isCompletion P ε
  obtain ⟨L, hL⟩ := hD.exists_operator h h'
  obtain ⟨_, _⟩ := hF ε hε
  exact (hD.eventually_isImage_iff h h' hL (hD.isFredholm_of_finite h h' hL)).filter_mono
    nhdsWithin_le_nhds

/-- The solutions of an extended equation with smooth data are the same for all these weights. -/
theorem mem_and_extend_iff {m n : ℕ} {ψ : Fin m → SectionClass A}
    (hψ : ∀ j, ψ j ∈ testClasses P) (Q : SectionClass A → Fin n → ℝ)
    (N : Matrix (Fin n) (Fin m) ℝ) {w : SectionClass A × (Fin n → ℝ)}
    (hw : w.1 ∈ testClasses P) (x : SectionClass A × (Fin m → ℝ)) :
    x.1 ∈ sobolevSpace P δ 1 ∧ Border.extend (extend P δ D) ψ Q N x = w ↔
      x.1 ∈ sobolevSpace P ε 1 ∧ Border.extend (extend P ε D) ψ Q N x = w := by
  have h1 (ε : ℝ) : x.1 ∈ sobolevSpace P ε 1 ∧ Border.extend (extend P ε D) ψ Q N x = w ↔
      IsImage P ε D x.1 (w.1 - ∑ j, x.2 j • ψ j) ∧ Q x.1 + N.mulVec x.2 = w.2 := by
    rw [Prod.ext_iff]
    constructor
    · rintro ⟨h2, h3, h4⟩
      exact ⟨(hD.isImage_iff h2).2 (eq_sub_of_add_eq h3), h4⟩
    · rintro ⟨h2, h3⟩
      have h4 : x.1 ∈ sobolevSpace P ε 1 := by
        obtain ⟨v, v', φ, hv, -, hφ, h1, -⟩ := h2
        exact ⟨v, φ, hv, hφ, h1⟩
      exact ⟨h4, eq_sub_iff_add_eq.1 ((hD.isImage_iff h4).1 h2), h3⟩
  obtain ⟨φ, hφ, h2⟩ := Submodule.sub_mem _ hw (Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ (x.2 j) (hψ j))
  rw [h1, h1, ← h2]
  exact and_congr_left fun _ => hD.isImage_iff_of_finite hS hF hε hδ hφ x.1

/-- **Framings** are the same for all these weights. -/
theorem isFraming_iff_of_finite {b : Border (ℝ → FramePair A) (ℝ → FramePair A)}
    (hb : IsTestBorder P b) :
    (classBorder b).IsFraming (extend P δ D) (sobolevSpace P δ 1) (sobolevSpace P δ 0)
        (classForms A) ↔
      (classBorder b).IsFraming (extend P ε D) (sobolevSpace P ε 1) (sobolevSpace P ε 0)
        (classForms A) := by
  obtain ⟨_, _⟩ := hF ε hε
  obtain ⟨_, _⟩ := hF δ hδ
  rw [hD.isFraming_classBorder_iff hb, hD.isFraming_classBorder_iff hb]
  exact forall₂_congr fun f hf => forall_congr' fun y => existsUnique_congr fun x =>
    hD.mem_and_extend_iff hS hF hε hδ (fun j => ⟨b.ψ j, hb.1 j, rfl⟩) _ _ hf x

/-- **Relative signs** are the same for all these weights. -/
theorem relSign_eq_of_finite {b b' : Border (ℝ → FramePair A) (ℝ → FramePair A)}
    (hb : IsTestBorder P b) (hb' : IsTestBorder P b') :
    relSign (extend P δ D) (sobolevSpace P δ 1) (sobolevSpace P δ 0) (classForms A) (classBorder b)
        (classBorder b') =
      relSign (extend P ε D) (sobolevSpace P ε 1) (sobolevSpace P ε 0) (classForms A)
        (classBorder b) (classBorder b') :=
  relSign_congr (fun hψ Q N _ hw x => hD.mem_and_extend_iff hS hF hε hδ hψ Q N hw x)
    (hD.isFraming_iff_of_finite hS hF hε hδ hb) (hD.isFraming_iff_of_finite hS hF hε hδ hb')
    (fun j => ⟨b.ψ j, hb.1 j, rfl⟩) fun j => ⟨b'.ψ j, hb'.1 j, rfl⟩

omit hε hδ in
/-- **Framings for all small weights** are framings for one of them. -/
theorem isFraming_iff_of_mem (hS' : S ∈ 𝓝[>] (0 : ℝ)) (hε : ε ∈ S)
    {b : Border (ℝ → FramePair A) (ℝ → FramePair A)} (hb : IsTestBorder P b) :
    IsFraming P D b ↔ (classBorder b).IsFraming (extend P ε D) (sobolevSpace P ε 1)
      (sobolevSpace P ε 0) (classForms A) := by
  refine ⟨fun h => ?_, fun h => ⟨hb, ?_⟩⟩
  · obtain ⟨δ, h, hδ⟩ := (h.2.and hS').exists
    exact (hD.isFraming_iff_of_finite hS hF hε hδ hb).1 h
  · filter_upwards [hS'] with δ hδ
    exact (hD.isFraming_iff_of_finite hS hF hε hδ hb).2 h

omit hε hδ in
/-- **Relative signs for all small weights** are those for one of them. -/
theorem hasRelSign_iff_of_mem (hS' : S ∈ 𝓝[>] (0 : ℝ)) (hε : ε ∈ S)
    {b b' : Border (ℝ → FramePair A) (ℝ → FramePair A)} (hb : IsTestBorder P b)
    (hb' : IsTestBorder P b') (s : ℤ) :
    HasRelSign P D b b' s ↔ relSign (extend P ε D) (sobolevSpace P ε 1) (sobolevSpace P ε 0)
      (classForms A) (classBorder b) (classBorder b') = s := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨δ, h, hδ⟩ := (h.and hS').exists
    exact (hD.relSign_eq_of_finite hS hF hε hδ hb hb').symm.trans h
  · filter_upwards [hS'] with δ hδ
    exact (hD.relSign_eq_of_finite hS hF hε hδ hb hb').trans h

omit hε hδ in
/-- **There are framings of both signs.** -/
theorem exists_hasRelSign_neg (hS' : S ∈ 𝓝[>] (0 : ℝ)) (hε : ε ∈ S) :
    ∃ b b' : {b // IsFraming P D b}, HasRelSign P D b.1 b'.1 (-1) := by
  have hlin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsLinearOn (extend P ε D) (sobolevSpace P ε 1)
      (sobolevSpace P ε 0) := .of_forall fun ε =>
    ⟨⟨sobolevSubmodule P ε 1, rfl, hD.isLinearMap_extend ε⟩, sobolevSubmodule P ε 0, rfl⟩
  obtain ⟨W, E, _, _, _, _, _, _, c, J, ν, J', h, h'⟩ := exists_isCompletion P ε
  obtain ⟨L, hL⟩ := hD.exists_operator h h'
  obtain ⟨_, _⟩ := hF ε hε
  obtain ⟨b, hb, h1⟩ := hD.exists_isTestBorder h h' hL (hD.isFredholm_of_finite h h' hL)
  have hb := (hD.isFraming_iff_of_mem hS hF hS' hε hb).2 h1
  obtain ⟨b', hb', h2⟩ := hb.exists_hasRelSign_neg hlin
  exact ⟨⟨b', hb'⟩, ⟨b, hb⟩, h2⟩

omit hε hδ in
/-- The classes of framings are the orientations of the determinant line for one weight. -/
private theorem existsUnique_equiv_line (hS' : S ∈ 𝓝[>] (0 : ℝ)) (hε : ε ∈ S)
    {b b' : {b // IsFraming P D b}} (h : HasRelSign P D b.1 b'.1 (-1)) :
    ∃! e : DetOrientation P D ≃
        Ray ℝ (Line (hD.isLinearMap_extend ε) (sobolevSubmodule P ε 0)),
      ∀ b, IsFraming P D b → ∀ o : DetOrientation P D, o.IsGivenBy b ↔
        IsInducedBy (classBorder b) (e o) :=
  (existsUnique_congr fun _ => ⟨fun h b hb o => (DetOrientation.isGivenBy_iff_mk hb o).trans
    (h ⟨b, hb⟩ o), fun h (b : {b // IsFraming P D b}) o =>
      (DetOrientation.isGivenBy_iff_mk b.2 o).symm.trans (h b.1 b.2 o)⟩).1
  (existsUnique_equiv_of_signs (hD.isLinearMap_extend ε) (T0 := sobolevSubmodule P ε 0)
    (c := fun b : {b // IsFraming P D b} => classBorder b.1)
    (fun b => (hD.isFraming_iff_of_mem hS hF hS' hε b.2.1).1 b.2)
    (fun b b' => hD.hasRelSign_iff_of_mem hS hF hS' hε b.2.1 b'.2.1 1)
    ((hD.hasRelSign_iff_of_mem hS hF hS' hε b.2.1 b'.2.1 (-1)).1 h))

end IsCylinderOperator

/-- **`DetOrientation` consists of the two orientations of the determinant line** of any Fredholm
operator.  Let the extension of `D` from `exp (-ε t) L²₁` to `exp (-ε t) L²` have a kernel and a
cokernel of finite dimension for all small `ε > 0`.  Then for all small `ε > 0` there is exactly one
bijection of `DetOrientation P D` and of the orientations of the line
`Λ^max (ker D) ⊗ (Λ^max (coker D))^*` of this extension which takes the class of each framing to the
orientation that the framing induces. -/
theorem DetOrientation.existsUnique_equiv_ray_of_fredholm (hD : IsCylinderOperator P D)
    (hF : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      FiniteDimensional ℝ (hD.Ker ε) ∧ FiniteDimensional ℝ (hD.Coker ε)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃! e : DetOrientation P D ≃
        Ray ℝ (⋀[ℝ]^(finrank ℝ (hD.Ker ε)) (hD.Ker ε) ⊗[ℝ]
          Dual ℝ (⋀[ℝ]^(finrank ℝ (hD.Coker ε)) (hD.Coker ε))),
      ∀ b, IsFraming P D b → ∀ o : DetOrientation P D, o.IsGivenBy b ↔
        IsInducedBy (classBorder b) (e o) := by
  have h : ∃ S, IsPreconnected S ∧ S ∈ 𝓝[>] (0 : ℝ) ∧
      ∀ ε ∈ S, FiniteDimensional ℝ (hD.Ker ε) ∧ FiniteDimensional ℝ (hD.Coker ε) := by
    obtain ⟨S, hS, h⟩ := hF.exists_mem
    obtain ⟨ε₀, hε₀, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hS
    exact ⟨Ioo 0 ε₀, isPreconnected_Ioo, Ioo_mem_nhdsGT hε₀, fun ε hε => h ε (h1 hε)⟩
  exact h.elim fun S h => mem_of_superset h.2.1 fun ε hε =>
    (hD.exists_hasRelSign_neg h.1 h.2.2 h.2.1 hε).elim fun b h' => h'.elim fun b' h' =>
      hD.existsUnique_equiv_line h.1 h.2.2 h.2.1 hε h'

end InstantonFloer.Admissible
