/-
Marked bundles over a bifold with connections of bounded curvature.
-/
import Canon.Lemmas.GaugeAnalysis.MarkedExamples.Compatible
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FiniteBundles
import Canon.Lemmas.FurtherProofs.Orbifold.Official.LiftSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TwinSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Bifold
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Exists
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.FiniteSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.System

/-!
# Twin traces on all marked bundles

The marked bundles over a closed bifold which have connections with bounded curvature are, as far as
twin traces see them, finitely many bundles with trivialisations and signs of the closed curves.

## Main result

* `FurtherProofs.Orbifold.Official.exists_twinBundle`
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb TopologicalSpace Topology
open InstantonFloer.Closed (Form OrientedFrame)
open FurtherProofs.InstantonKnot (formMap)

noncomputable section

namespace FurtherProofs.Orbifold

/-- If two of enough elements are always related, then finitely many represent all. -/
private theorem exists_finset_forall {α : Type*} {r : α → α → Prop} [Std.Symm r] {m : ℕ}
    (h : ∀ f : Fin m → α, ∃ i j, i ≠ j ∧ r (f i) (f j)) : ∃ s : Finset α, ∀ a, ∃ b ∈ s, r b a := by
  by_contra! H
  have : Std.Symm fun a b => ¬r a b := ⟨fun a b hab hba => hab (symm hba)⟩
  obtain ⟨f, -, hf⟩ := exists_seq_of_forall_finset_exists' (fun _ : α => True) (fun a b => ¬r a b)
    fun s _ => (H s).imp fun a ha => ⟨trivial, ha⟩
  obtain ⟨i, j, hij, h1⟩ := h fun i => f i
  exact hf (Fin.val_injective.ne hij) h1

section Signs

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Signs of the closed curves in an open part. -/
private theorem IsSign.restrict {O : Opens M} {R : Set M} {R' : Set O} {χ : (ℝ → M) → ℝ}
    (h : IsSign R χ) (hR : ∀ z ∈ R', z.1 ∈ R) : IsSign R' fun y => χ fun t => (y t).1 := by
  have h1 {y : ℝ → O} (hy : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ y) :
      ContMDiff 𝓘(ℝ) (𝓡 3) ∞ fun t => (y t).1 := contMDiff_subtype_val.comp hy
  have h2 {y : ℝ → O} (hy : range y ⊆ R') : range (fun t => (y t).1) ⊆ R := by
    rintro _ ⟨t, rfl⟩
    exact hR _ (hy ⟨t, rfl⟩)
  refine ⟨fun y => h.eq_one_or _, fun {x y z} hy hz hyR hzR => ?_, fun {y} hy hy' hyR => ?_⟩
  · rw [← h.map_composite (x := x.1) ⟨h1 hy.1, fun t ht => by rw [hy.2.1 t ht],
      fun t ht => by rw [hy.2.2 t ht]⟩ ⟨h1 hz.1, fun t ht => by rw [hz.2.1 t ht],
        fun t ht => by rw [hz.2.2 t ht]⟩ (h2 hyR) (h2 hzR)]
    exact congrArg χ (funext fun t => apply_ite Subtype.val _ _ _)
  · let v : C(O, M) := ⟨Subtype.val, continuous_subtype_val⟩
    filter_upwards [v.continuous_postcomp.tendsto y
      (h.eventually_eq (y := v.comp y) (h1 hy) (congrArg Subtype.val hy') (h2 hyR))]
      with z hz hz1 hz2
    exact hz (h1 hz1) (congrArg Subtype.val hz2)

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {R : Set M}

/-- A cylinder function of twin traces with other signs. -/
private theorem TwinData.eval_twist (D : TwinData R) {ε : Fin D.l → ℝ} {χ χ' : (ℝ → M) → ℝ}
    (h : ∀ k, ε k * χ (fun τ => D.tori.q (D.pair (k, 1)) τ 0) =
      χ' fun τ => D.tori.q (D.pair (k, 1)) τ 0) (A : Form M) :
    (D.twist ε).eval e χ A = D.eval e χ' A := by
  refine MeasureTheory.integral_congr_ae (.of_forall fun y => congrArg (D.f · * D.tori.μ y)
    (funext fun k => ?_))
  exact (mul_assoc _ _ _).symm.trans (congrArg (· * _) (h k))

end Signs

/-- Isomorphisms of bundles over the identity have inverses. -/
private theorem QuaternionBundle.IsBundleMap.exists_symm {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3} {F F' : QuaternionBundle T}
    {Φ : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : F.IsBundleMap F' (.refl X) Φ 1 c) : ∃ Φ' c', F'.IsBundleMap F (.refl X) Φ' 1 c' := by
  have h1 := h.symm F.toMetricBundle.isIdentification_refl.toIsIdentification.isPositive
  simp only [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply, id_eq, Pi.one_apply,
    inv_one] at h1
  exact ⟨_, _, h1⟩

namespace Official

open RegularPart

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [T2Space M] {K U w R : Set M} {A : BifoldAtlas 3 I M K} (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))

/-- **All marked bundles** which have connections with curvature at most `C` are finitely many
bundles with trivialisations and signs, up to maps which keep the functions of twin traces. -/
theorem exists_twinBundle [Nonempty M] [Nonempty (MarkedConnection A U w)]
    (hR : closure R ⊆ U \ (K ∪ w)) (C : ℝ) :
    ∃ (O : Opens (RegularPart (𝓡 3) (Bifold A))) (o : Manifold.Orientation (𝓡 3) O)
      (e : OrientedFrame o) (s : Set (TwinBundle (metricFrame g ho hA) e R)), IsFull O ∧ s.Finite ∧
        (∀ Y ∈ s, ∃ c : MarkedConnection A U w,
          Y.bundle = quaternionBundle g ho hA c.isConnection) ∧
          ∀ c : MarkedConnection A U w,
            (∀ x, ‖(quaternionBundle g ho hA c.isConnection).curvatureForm 0 x‖ ≤ C) →
              ∃ Y ∈ s, ∃ Φ b, Y.bundle.IsBundleMap (quaternionBundle g ho hA c.isConnection)
                (.refl (Bifold A)) Φ 1 b ∧
                  ∀ hO (D : TwinData {y : O | y.1.1 ∈ R}) a a', Y.bundle.IsConnection a →
                    (quaternionBundle g ho hA c.isConnection).IsConnection a' →
                      (∀ x, a x = formMap 1 (Φ x).symm (a' x) + b x) →
                        D.eval e Y.sign (Y.trivialization.connection a) =
                          (D.datum g ho hA hO).eval c.spin (c.form + ofForm g hA c.bundle a') := by
  have : Nonempty (Bifold A) := ‹Nonempty M›
  let F (c : MarkedConnection A U w) := quaternionBundle g ho hA c.isConnection
  obtain ⟨m, hm⟩ := (metricFrame g ho hA).exists_isBundleMap_of_norm_curvatureForm_le C
  let r (c c' : {c : MarkedConnection A U w // ∀ x, ‖(F c).curvatureForm 0 x‖ ≤ C}) : Prop :=
    ∃ Φ b, (F c.1).IsBundleMap (F c'.1) (.refl (Bifold A)) Φ 1 b
  have : Std.Symm r := ⟨fun _ _ ⟨_, _, h⟩ => h.exists_symm⟩
  obtain ⟨s, hs⟩ := exists_finset_forall (r := r) (m := m) fun f => by
    obtain ⟨i, j, Φ, b, hij, h⟩ := hm (fun i => F (f i).1) (fun _ => 0)
      (fun _ => QuaternionBundle.isConnection_zero) fun i => (f i).2
    exact ⟨i, j, hij, Φ, b, h⟩
  let O' : Set (RegularPart (𝓡 3) (Bifold A)) := {z | ((toRegular A).symm z : M) ∈ U \ w}
  let K' : Set (RegularPart (𝓡 3) (Bifold A)) := {z | ((toRegular A).symm z : M) ∈ closure R}
  have he : IsEmbedding fun z => ((toRegular A).symm z : M) :=
    IsEmbedding.subtypeVal.comp (toRegular A).symm.isEmbedding
  have hO' : IsOpen O' := by
    refine (congrArg IsOpen (Set.ext fun z => ?_)).mp ((GaugeAnalysis.MarkedExamples.isOpen_range
      (Classical.arbitrary (MarkedConnection A U w)).spin).preimage he.continuous)
    exact and_congr_right fun _ => not_congr
      (or_iff_right_of_imp fun h => (((toRegular A).symm z).2 h).elim)
  have hK' : IsCompact K' := he.isInducing.isCompact_preimage' isClosed_closure.isCompact
    fun x hx => ⟨toRegular A ⟨x, fun h => (hR hx).2 (.inl h)⟩, rfl⟩
  have hKO : K' ⊆ O' := fun z hz => ⟨(hR hz).1, fun h => (hR hz).2 (.inr h)⟩
  obtain ⟨m', hm'⟩ := exists_isSign_eqOn hO' hK' hKO
  let r' (δ δ' : {δ // IsSign O' δ}) : Prop := ∀ y : ℝ → RegularPart (𝓡 3) (Bifold A),
    ContMDiff 𝓘(ℝ) (𝓡 3) ∞ y → y (2 * Real.pi) = y 0 → range y ⊆ K' → δ.1 y = δ'.1 y
  have : Std.Symm r' := ⟨fun _ _ h y h1 h2 h3 => (h y h1 h2 h3).symm⟩
  obtain ⟨q, hq⟩ := exists_finset_forall (r := r') fun f => hm' (fun i => (f i).1) fun i => (f i).2
  obtain ⟨O, o, e, hO, hV⟩ := exists_trivialization (isSlight_compl_regular A) fun c : s => F c.1.1
  have V (c : s) := (hV c).some
  have hRO : ∀ z ∈ {y : O | y.1.1 ∈ R}, ((toRegular A).symm z.1 : M) ∈ U \ w := fun z hz =>
    hKO (a := z.1) (subset_closure hz)
  choose χ hχ hχD using fun c : s => exists_isSign g ho hA c.1.1.isConnection c.1.1.spin (V c) hRO
  let Y (i : s × q) : TwinBundle (metricFrame g ho hA) e R :=
    ⟨F i.1.1.1, V i.1, χ i.1 * fun y => i.2.1.1 fun t => (y t).1,
      (hχ i.1).mul (i.2.1.2.restrict hRO)⟩
  refine ⟨O, o, e, range Y, hO, finite_range Y, ?_, fun c hc => ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨i.1.1.1, rfl⟩
  · obtain ⟨c₁, hc₁, Φ, b, h⟩ := hs ⟨c, hc⟩
    obtain ⟨δ, hδ, hδ'⟩ := exists_isSign_map g ho hA c₁.1.isConnection c.isConnection c₁.1.spin
      c.spin h
    obtain ⟨δ₁, hδ₁, h1⟩ := hq ⟨δ, hδ⟩
    refine ⟨_, ⟨(⟨c₁, hc₁⟩, ⟨δ₁, hδ₁⟩), rfl⟩, Φ, b, h, fun hO D a a' ha ha' haa' => ?_⟩
    refine (((hδ' hO D a a' ha ha' haa').trans (hχD ⟨c₁, hc₁⟩ _ a ha)).trans
      (D.eval_twist e (fun k => ?_) _)).symm
    have h2 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞
        fun τ : ℝ => (τ, (0 : EuclideanSpace ℝ (Fin 2))) :=
      (contDiff_id.prodMk contDiff_const).contMDiff
    refine (mul_comm _ _).trans (congrArg (_ * ·) (h1 (fun τ => (D.tori.q (D.pair (k, 1)) τ 0).1)
      (contMDiff_subtype_val.comp ((D.tori.contMDiff_q (D.pair (k, 1))).comp h2)) ?_ ?_).symm)
    · exact congrArg Subtype.val (by simpa using D.tori.periodic_q (D.pair (k, 1)) 0 0)
    · rintro _ ⟨τ, rfl⟩
      exact subset_closure (D.mem_q k τ 0 (by simp))

end Official

end FurtherProofs.Orbifold
