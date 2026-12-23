/-
Non-degenerate critical points and the Hessian on the one-forms in Coulomb gauge.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.PairCompletions
import Canon.Lemmas.GaugeAnalysis.CritFinite.NondegenerateParallel
import Canon.Lemmas.GaugeAnalysis.WebNondegenerateClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.CriticalKernel

/-!
# The Hessian in Coulomb gauge

The space of connections on a closed bifold modulo gauge transformations has, at the class of a
connection without parallel sections, the one-forms in Coulomb gauge as tangent vectors.  At a
critical point of the perturbed Chern-Simons functional the section of a pair in the kernel of the
extended Hessian is parallel.  So the critical point is non-degenerate exactly if it has no parallel
sections and the Hessian has no kernel among the one-forms in Coulomb gauge.

## Main results

* `InstantonWeb.covDeriv_eq_zero_of_extendedHessian`: the sections of pairs in the kernel.
* `InstantonWeb.isNondegenerate_iff_coulomb`: non-degenerate critical points.
-/

open scoped Manifold ContDiff
open Set Manifold GaugeAnalysis
open InstantonFloer.Admissible
open FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S}

/-- The extended Hessian of a pair vanishes exactly if that of its restriction does. -/
private theorem extendedHessian_part_eq_zero_iff {ι : Type} {κ : ι → A.Index} {hκ : A.Covers κ}
    {hi : κ.Injective} {Q : BifoldBundle A} {B : FrameOneForm A} (hB : Q.IsConnection B)
    {L : SpinLift Q (U \ (S ∪ w))} {L' : SpinLift (Q.part hκ) (U \ (S ∪ w))}
    (hL : (L'.ofPart hi).IsCompatible L (U \ (S ∪ w)) fun _ _ => 1) (π : Perturbation A U w)
    (g : BifoldMetric A) (ho : A.IsOriented) (u : pairForms Q) :
    (∀ j, ∀ x ∈ (A.part hκ).domain j,
      (extendedHessian (g.part hκ) (π.onAtlas (A.part hκ)) L' (B ∘ κ)
        (partPairs (hκ := hκ) hi hB u).1).1 j x = 0 ∧
      (extendedHessian (g.part hκ) (π.onAtlas (A.part hκ)) L' (B ∘ κ)
        (partPairs (hκ := hκ) hi hB u).1).2 j x = 0) ↔
    ∀ i, ∀ x ∈ A.domain i, (extendedHessian g π L B u.1).1 i x = 0 ∧
      (extendedHessian g π L B u.1).2 i x = 0 := by
  rw [show ((partPairs (hκ := hκ) hi hB u).1 : FramePair (A.part hκ)) = (u.1.1 ∘ κ, u.1.2 ∘ κ) from
    rfl, extendedHessian_part hB hL π g u.2.2]
  refine ⟨fun h i x hx => ?_, fun h j x hx => h (κ j) x hx⟩
  obtain ⟨v, hv, hv', e⟩ := exists_extendedHessian_eq (L := L) hB π g ho u.2.2 u.2.1
  rw [← (e i x hx).1, ← (e i x hx).2]
  exact ⟨hv.eq_zero_of_part hκ fun j y hy _ => (e _ y hy).1.trans (h j y hy).1,
    hv'.eq_zero_of_part hκ fun j y hy _ => (e _ y hy).2.trans (h j y hy).2⟩

variable [CompactSpace M] [BoundarylessManifold I M]

/-- The sections of pairs in the kernel are parallel, over charts with convex domains. -/
private theorem covDeriv_eq_zero_of_convex (g : BifoldMetric A) (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) {π : Perturbation A U w} {P : BifoldBundle A}
    {L : SpinLift P (U \ (S ∪ w))} {B : FrameOneForm A} (hB : B ∈ criticalForms g π L)
    (u : pairForms P) (hu : ∀ i, ∀ x ∈ A.domain i, (extendedHessian g π L B u.1).1 i x = 0 ∧
      (extendedHessian g π L B u.1).2 i x = 0) {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) :
    covDeriv B u.1.1 i x = 0 := by
  borelize M
  obtain ⟨Q, -, hQ⟩ := exists_isSmoothTerm g ho hA (π := π) (L := L) hB.1
  have hc := (isCritical_toForm_iff g ho hA hB.1 hQ hB.1).2 hB
  have h1 : Q.hessian hc.1 (pairEquiv g ho hA hB.1 u) = 0 :=
    DFunLike.ext _ _ fun p => Subtype.ext
      ((toPair_extendedHessian g ho hA hB.1 hQ hB.1 u p).symm.trans
        ((toPair_extendedHessian_eq_zero_iff g ho hA hB.1 hQ hB.1 u).2 hu p))
  have h2 : toForm g hA (covDeriv B u.1.1) = 0 :=
    (covForm_toSection g ho hA hB.1 hB.1 u.2.1).symm.trans (hc.covForm_eq_zero h1).1
  have h3 := ofForm_toForm g hA (isOneForm_covDeriv hB.1 u.2.1)
  have h4 : toForm g hA (0 : FrameOneForm A) = 0 := by simpa using toForm_add g hA 0 0
  rw [toForm_indicator, h2, ← h4, ofForm_toForm g hA isOneForm_zero] at h3
  exact (indicator_of_mem hx _).symm.trans (congrFun (congrFun h3 i) x).symm

/-- The sections of pairs in the kernel are parallel over the charts `b` of an atlas, if the other
charts have convex domains and the charts `a` too. -/
private theorem covDeriv_eq_zero_of_part {ι κ : Type} {a : ι → A.Index} {b : κ → A.Index}
    (ha : A.Covers a) {hb : A.Covers b} (hia : a.Injective) (hib : b.Injective)
    (hA : ∀ i, Convex ℝ (A.domain (a i))) (hA' : ∀ i ∉ range b, Convex ℝ (A.domain i))
    (ho : A.IsOriented) (g : BifoldMetric A) (π : Perturbation A U w) {P : BifoldBundle (A.part hb)}
    {L : SpinLift P (U \ (S ∪ w))} {B : FrameOneForm (A.part hb)}
    (hB : B ∈ criticalForms (g.part hb) (π.onAtlas (A.part hb)) L) (u : pairForms P)
    (hu : ∀ i, ∀ x ∈ (A.part hb).domain i,
      (extendedHessian (g.part hb) (π.onAtlas (A.part hb)) L B u.1).1 i x = 0 ∧
        (extendedHessian (g.part hb) (π.onAtlas (A.part hb)) L B u.1).2 i x = 0) {i : κ}
    {x : Coord 3} (hx : x ∈ (A.part hb).domain i) : covDeriv B u.1.1 i x = 0 := by
  obtain ⟨Q, rfl⟩ := exists_part_eq hb hib hA' P
  obtain ⟨B, h1, rfl⟩ := exists_isConnection_part hB.1
  obtain ⟨u, rfl⟩ := (partPairs hib h1).surjective u
  have hL : (L.ofPart hib).IsCompatible (L.ofPart hib) (U \ (S ∪ w)) fun _ _ => 1 :=
    BifoldConnection.isCompatible_refl _
  have hL' := (L.ofPart hib).part_isCompatible ha hia
  have h2 := (isOneForm_covDeriv h1 u.2.1).eq_zero_of_part ha (i := b i) (x := x) fun j y hy _ =>
    (indicator_of_mem hy _).trans (covDeriv_eq_zero_of_convex (g.part ha)
      (fun i j => ho (a i) (a j)) hA ((mem_criticalSet_part_iff h1 hL' π g ho).2
        ((mem_criticalSet_part_iff h1 hL π g ho).1 hB)) (partPairs hia h1 u)
          ((extendedHessian_part_eq_zero_iff h1 hL' π g ho u).2
            ((extendedHessian_part_eq_zero_iff h1 hL π g ho u).1 hu)) hy)
  exact (indicator_of_mem hx _).symm.trans h2

variable {g : BifoldMetric A} {π : Perturbation A U w} {P : BifoldBundle A}
  {L : SpinLift P (U \ (S ∪ w))} {B : FrameOneForm A}

/-- **The sections in the kernel.** At a critical point of the perturbed Chern-Simons functional on
a closed bifold the section of a pair in the kernel of the extended Hessian is parallel. -/
theorem covDeriv_eq_zero_of_extendedHessian (ho : A.IsOriented) (hB : B ∈ criticalForms g π L)
    {γ : FrameZeroForm A} {b : FrameOneForm A} (hγ : P.IsZeroForm γ) (hb : P.IsOneForm b)
    (h0 : ∀ i, ∀ x ∈ A.domain i, (extendedHessian g π L B (γ, b)).1 i x = 0 ∧
      (extendedHessian g π L B (γ, b)).2 i x = 0) {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) : covDeriv B γ i x = 0 := by
  obtain ⟨A', h, h', g', hA, ho', hg⟩ := ho.exists_joint_convex g
  have hC : ∀ i ∉ range (Sum.inr : A.Index → A'.Index ⊕ A.Index),
      Convex ℝ ((Sum.elim A'.domain A.domain : _ → Set (Coord 3)) i) := by
    rintro (i | j) hj
    exacts [hA i, absurd (mem_range_self j) hj]
  have h1 := covDeriv_eq_zero_of_part (A := A'.joint A h h') (a := Sum.inl) (b := Sum.inr)
    A'.exists_chart (hb := A.exists_chart) Sum.inl_injective Sum.inr_injective hA hC ho' hg.joint
      (π.onAtlas _) (P := P) (L := L) (B := B)
  rw [π.onAtlas_onAtlas] at h1
  rw [← π.onAtlas_self] at hB h0
  exact h1 hB ⟨(γ, b), hγ, hb⟩ h0 hx

/-- **Non-degenerate critical points.** A critical point `B` of the perturbed Chern-Simons
functional on a closed bifold is non-degenerate exactly if it has no parallel sections and the
Hessian has no kernel among the one-forms in Coulomb gauge with `B`. -/
theorem isNondegenerate_iff_coulomb (ho : A.IsOriented) (hB : B ∈ criticalForms g π L) :
    IsNondegenerate g π L B ↔
      (∀ γ, P.IsZeroForm γ → (∀ i, ∀ x ∈ A.domain i, covDeriv B γ i x = 0) → γ = 0) ∧
      ∀ b, P.IsOneForm b → (∀ i, ∀ x ∈ A.domain i, covAdjoint g B b i x = 0) →
        (∀ i, ∀ x ∈ A.domain i, starTwo g (covCurl B b) i x + π.gradientDeriv g L B b i x = 0) →
          b = 0 := by
  refine ⟨fun h => ⟨fun γ hγ h0 => eq_zero_of_covDeriv_eq_zero h hγ h0, fun b hb h0 h1 =>
    eq_zero_of_isNondegenerate g π h hb h0 fun i x hx => congrFun (h1 i x hx)⟩, ?_⟩
  rintro ⟨h1, h2⟩ ⟨γ, b⟩ hγ hb h0
  have h3 {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) : covDeriv B γ i x = 0 :=
    covDeriv_eq_zero_of_extendedHessian ho hB hγ hb h0 hx
  refine Prod.ext (h1 γ hγ fun i x hx => h3 hx)
    (h2 b hb (fun i x hx => neg_eq_zero.1 (h0 i x hx).1) fun i x hx => Eq.trans ?_ (h0 i x hx).2)
  exact (sub_eq_self.2 (h3 hx)).symm

end InstantonWeb
