/-
A path of two-forms on the join of two excision cobordisms.
-/
import Canon.Lemmas.FurtherProofs.Excision.CarriedForms
import Canon.Lemmas.FurtherProofs.Excision.Proofs.BothHalves
import Canon.Lemmas.FurtherProofs.Excision.Proofs.JoinIsotopy
import Canon.Lemmas.FurtherProofs.Excision.TransportedForms
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Neck
import Canon.Lemmas.FurtherProofs.Orbifold.Official.IsotopyForms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.StraightPaths
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.PartPaths
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.TimedForms

/-!
# Two-forms on the join of the cobordisms

The almost complex structures of the two standard cobordisms of an excision give a two-form on the
join of which they are the halves.  A path of two-forms leads from it to the two-form of the
cylinder over the first manifold.

## Main result

* `FarTopology.Excision.TorusExcision.AreJoined.exists_isFormPath`: **the path.**
-/

open scoped Manifold ContDiff Matrix Quaternion Topology
open Filter Set InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Join FurtherProofs.Orbifold.Official
open FurtherProofs.PropertyP (selfDual)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [OrbifoldSpace I' M'] {E'' : Type*} [NormedAddCommGroup E'']
  [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {M'' : Type*} [TopologicalSpace M''] [OrbifoldSpace I'' M'']
  {T : MetricFrame I M 4} {T' : MetricFrame I' M' 4} {T'' : MetricFrame I'' M'' 4}
  {a : M → Matrix (Fin 4) (Fin 4) ℝ} {x : M'} {b : Matrix (Fin 4) (Fin 4) ℝ}

/-- At regular points two-forms with the same pull-back have the same self-dual parts. -/
private theorem IsPulledBackAt.haveSamePartAt {j : OpenPartialHomeomorph M' M}
    {a' : M → Matrix (Fin 4) (Fin 4) ℝ} (h : IsPulledBackAt T' T j a x b)
    (h' : IsPulledBackAt T' T j a' x b)
    (hx : (lift x : Cover I' M') ∈ (regular : Set (Cover I' M'))) :
    HaveSamePartAt T' T j a a' x := by
  obtain ⟨e, he, c, hc, h1⟩ := h
  obtain ⟨e', he', c', hc', h2⟩ := h'
  have h3 := pullMatrix_eq (T' := T') (T := T) (a := a') he he.lift_mem_source hx
    (e' := e') (by rwa [proj_lift])
  rw [pullMatrix, pullMatrix, proj_lift, he.apply_lift, he'.apply_lift, proj_lift] at h3
  refine ⟨e, he, c' / c, div_pos hc' hc, ?_⟩
  refine (congrArg selfDual (h3.trans h2.symm)).trans
    (Eq.trans ?_ (congrArg (fun m => (c' / c) • selfDual m) h1))
  ext i
  simp only [selfDual, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, ← mul_add]
  rw [← mul_assoc, div_mul_cancel₀ _ hc.ne']

/-- Two-forms with the same self-dual part have it in other frames. -/
private theorem HaveSamePartAt.exists_matrix [I'.Boundaryless] {j : OpenPartialHomeomorph M' M}
    {a' : M → Matrix (Fin 4) (Fin 4) ℝ} (h : HaveSamePartAt T' T j a a' x)
    (hj : T'.IsPositive T j) : ∃ B : Matrix (Fin 4) (Fin 4) ℝ, 0 < B.det ∧ ∃ c > (0 : ℝ),
      selfDual (B * a' (j x) * Bᵀ) = c • selfDual (B * a (j x) * Bᵀ) :=
  let ⟨_, he, c, hc, h1⟩ := h
  ⟨_, hj.det_pos he he.lift_mem_source, c, hc, h1⟩

/-- Near the point `x` the map `f` is an embedding which keeps the orientation, and it pulls the
two-form `a` back to `b`. -/
private def PullsBack (T' : MetricFrame I' M' 4) (T : MetricFrame I M 4) (f : M' → M)
    (a : M → Matrix (Fin 4) (Fin 4) ℝ) (x : M') (b : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∃ j : OpenPartialHomeomorph M' M, x ∈ j.source ∧ (∀ᶠ y in 𝓝 x, j y = f y) ∧
    T'.IsPositive T j ∧ IsPulledBackAt T' T j a x b

private theorem PullsBack.congr {f g : M' → M} (h : PullsBack T' T f a x b)
    (hfg : ∀ᶠ y in 𝓝 x, g y = f y) : PullsBack T' T g a x b :=
  h.imp fun _ h => ⟨h.1, (h.2.1.and hfg).mono fun _ h' => h'.1.trans h'.2.symm, h.2.2⟩

private theorem PullsBack.comp {f : M'' → M'} {g : M' → M} {a' : M' → Matrix (Fin 4) (Fin 4) ℝ}
    {x : M''} (hf : PullsBack T'' T' f a' x b) (hg : PullsBack T' T g a (f x) (a' (f x))) :
    PullsBack T'' T (fun y => g (f y)) a x b := by
  obtain ⟨j, hx, hj, hjT, hja⟩ := hf
  obtain ⟨k, hkx, hk, hkT, hka⟩ := hg
  rw [← hj.self_of_nhds] at hkx hka hk
  refine ⟨j.trans k, ⟨hx, hkx⟩, ?_, hjT.trans hkT, hja.trans hka⟩
  filter_upwards [(j.continuousAt hx).eventually hk, hj] with y hy hy'
  exact hy.trans (congrArg g hy')

/-- Changes of the time keep two-forms without components in its direction. -/
private theorem pullsBack_time {T : MetricFrame I M 3} (hT : T.IsPositive T (.refl M)) {μ : ℝ → ℝ}
    (hμ : ContDiff ℝ ∞ μ) (hd : ∀ s, 0 < deriv μ s) (v : Fin 3 → ℝ) (p : ℝ × M) :
    PullsBack T.cylinder T.cylinder (fun q => (μ q.1, q.2)) (fun _ => dualForm v) p
      (dualForm v) := by
  obtain ⟨m, hm, rfl, -, hm'⟩ := exists_openPartialHomeomorph_of_deriv_pos hμ hd
  have h1 : p.1 ∈ m.source := hm ▸ mem_univ p.1
  exact ⟨m.prod (.refl M), ⟨h1, trivial⟩, .of_forall fun _ => rfl,
    hT.prod hμ.contDiffOn hm' fun t _ => hd t,
    isPulledBackAt_time T hμ.contDiffOn hm' h1 (dualForm_zero v) fun i =>
      (congrFun (congrFun (transpose_dualForm v) 0) i).trans
        (by rw [Matrix.neg_apply, dualForm_zero, neg_zero])⟩

end FurtherProofs.Orbifold

namespace FarTopology.Excision.TorusExcision

section Pieces

variable {X X' : TwistedLink} {D : TorusExcision X X'} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {Z : Type*} [TopologicalSpace Z] [OrbifoldSpace I Z]
  {T₀ : MetricFrame I Z 4} {β : Z → Matrix (Fin 4) (Fin 4) ℝ}
  {γ : ℝ → Z → Matrix (Fin 4) (Fin 4) ℝ} {K : Set Z} {h : ℝ → X.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.Y}
  {a : TwistedFloerData X (dualClasses D.tori)} {b : TwistedFloerData X' (dualClasses D.symm.tori)}

open OrbifoldSpace in
/-- The points off the link and the tori are dense. -/
private theorem dense_notMem {A : BifoldAtlas 3 (𝓡 3) X.Y X.link} :
    Dense {q : ℝ × Bifold A | (q.2 : X.Y) ∉ X.link ∪ D.tori} := by
  have h1 : Dense {y : Bifold A | (y : X.Y) ∉ X.link} := fun x => by
    refine mem_closure_iff.2 fun V hV hx => ?_
    obtain ⟨y, hyV, hy⟩ := (dense_regular (I := 𝓘(ℝ, Coord 3))).inter_open_nonempty (proj ⁻¹' V)
      (hV.preimage continuous_proj) ⟨lift x, by rwa [mem_preimage, proj_lift]⟩
    exact ⟨proj y, hyV, (lift_mem_regular_iff_notMem _).1 (lift_mem_regular_iff.2 hy)⟩
  have h2 : Dense (D.toriᶜ : Set X.Y) := fun y => by
    by_cases hy : y ∈ D.tori
    · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hy
      have h3 : (p, 0) ∈ closure (univ ×ˢ {0}ᶜ : Set TorusLine) :=
        (dense_univ.prod (dense_compl_singleton (0 : ℝ))) (p, 0)
      exact (D.isCollarPair.1 i).1.continuous.continuousWithinAt.mem_closure h3
        fun q hq => D.isCollarPair.notMem_coreTori i q.1 hq.2
    · exact subset_closure hy
  have h3 := dense_univ (X := ℝ).prod
    (h1.inter_of_isOpen_right h2 D.isCollarPair.isClosed_coreTori.isOpen_compl)
  exact h3.mono fun q hq => not_or.2 hq.2

/-- The isotopy does not move points to the tori. -/
private theorem IsIsotopy.apply_notMem (hh : D.IsIsotopy h) {y : X.Y} (hy : y ∉ D.tori) (t : ℝ) :
    h t y ∉ D.tori := fun h1 => by
  obtain ⟨U, -, hDU, hU⟩ := hh.exists_isOpen
  rw [← (h t).injective (hU t _ (.inr (hDU h1)))] at hy
  exact hy h1

/-- The crossing carries the tori to the new ones. -/
private theorem IsIsotopy.crossing_mem (hh : D.IsIsotopy h) {Ψ : X.Y ≃ X'.Y}
    (hΨ : ∀ y ∉ D.tori, Ψ (h 1 y) = D.cut y) {y : X.Y} (hy : y ∈ D.tori) : Ψ y ∈ D.symm.tori := by
  by_contra h0
  have h1 : D.uncut (Ψ y) ∉ D.tori := D.mapsTo_uncut h0
  have h2 : h 1 (D.uncut (Ψ y)) = y := Ψ.injective ((hΨ _ h1).trans (D.cut_uncut _ h0))
  exact hh.apply_notMem h1 1 (by rwa [h2])

/-- **The path on the join**: the isotopy moves the two-form `β`, which is `η` on the cylinder. -/
private theorem exists_movedPath [I.Boundaryless] [T2Space Z] {A : BifoldAtlas 3 (𝓡 3) X.Y X.link}
    (hA : ∀ p ∈ X.link, A.IsConicalAt p) {T : MetricFrame 𝓘(ℝ, Coord 3) (Bifold A) 3}
    {η : ℝ × Bifold A → Matrix (Fin 4) (Fin 4) ℝ} (hη : T.cylinder.IsOrientingForm η)
    (h0 : ∀ q i, η q 0 i = 0) {i : OpenPartialHomeomorph (ℝ × Bifold A) Z}
    (hi : T.cylinder.IsPositive T₀ i)
    (his : ∀ q : ℝ × Bifold A, (q.2 : X.Y) ∉ D.tori → q ∈ i.source) (hβ : T₀.IsOrientingForm β)
    (hβi : ∀ q ∈ i.source, IsPulledBackAt T.cylinder T₀ i β q (η q))
    {Θ : ℝ → (ℝ × X.Y) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × X.Y)}
    (hΘ : Manifold.IsCompactlySupportedIsotopy (𝓘(ℝ, ℝ).prod (𝓡 3)) Θ) {V : Set X.Y}
    (hV : IsOpen V) (hDV : D.tori ⊆ V) (hΘV : ∀ s q, q.2 ∈ X.link ∪ V → Θ s q = q) :
    ∃ (K : Set Z) (γ : ℝ → Z → Matrix (Fin 4) (Fin 4) ℝ), IsCompact K ∧ T₀.IsFormPath K γ ∧
      γ 0 = β ∧ (∀ s, ∀ z ∉ K, γ s z = β z) ∧
        ∀ q : ℝ × Bifold A, (q.2 : X.Y) ∉ X.link ∪ D.tori →
          PullsBack T.cylinder T₀ (fun p => i (Θ 1 p)) (γ 1) q (η q) := by
  obtain ⟨C, c, hC, hCV, hc, rfl, hcC, hcΘ⟩ := Official.exists_isFormPath hA (fun p hp => by
    obtain ⟨f, hf, hf'⟩ := X.exists_equation hp
    exact ⟨f, hf.mono fun y hy => ⟨hy.1, hy.2.1⟩, hf'⟩) hη h0 hΘ hV hΘV
  have hCi : C ⊆ i.source := fun q hq => his q fun h => hCV q hq (hDV h)
  obtain ⟨γ, hγ, hγ0, hγC, hγi⟩ := hc.exists_extension hi hC hCi hcC hβ hβi
  refine ⟨_, γ, hC.image_of_continuousOn (i.continuousOn.mono hCi), hγ, hγ0, hγC, fun q hq => ?_⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨k, hqk, hk, hkT, hkα⟩ := hcΘ 1 h1 q fun h => hq (.inl h)
  have h2 : Θ 1 q ∈ i.source := his _ fun h => hq (.inr (by
    have h3 := (Θ 1).injective (hΘV 1 (Θ 1 q) (.inr (hDV h)))
    rwa [h3] at h))
  exact PullsBack.comp (M'' := ℝ × Bifold A) (M' := ℝ × Bifold A) (f := Θ 1) (g := i)
    ⟨k, hqk, eventually_of_mem (k.open_source.mem_nhds hqk) hk, hkT, hkα⟩
    ⟨i, h2, .of_forall fun _ => rfl, hi, hγi 1 h1 _ h2⟩

private theorem uncut_notMem {y : X'.Y} (hy : y ∉ X'.link ∪ D.symm.tori) :
    D.uncut y ∉ X.link ∪ D.tori := by
  rintro (h1 | h1)
  · refine hy (.inl ?_)
    rw [← D.image_link, ← D.cut_uncut y fun h2 => hy (.inr h2)]
    exact mem_image_of_mem _ h1
  · exact D.mapsTo_uncut (fun h2 => hy (.inr h2)) h1

/-- The two-form of the field before the excision is that of the field after it. -/
private theorem IsTransported.pullsBack (hab : D.IsTransported a b)
    {hA : ∀ i, Convex ℝ (a.atlas.domain i)} (hB : ∀ i, Convex ℝ (b.atlas.domain i))
    {g : ℝ × X.Y → Z} (hg : ∀ q : ℝ × Bifold a.atlas, (q.2 : X.Y) ∉ X.link ∪ D.tori →
      PullsBack (metricFrame a.metric a.bifold.isOriented hA).cylinder T₀ g β q
        (fieldDual hA a.field q)) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hd : ∀ s, 0 < deriv f s)
    {q : ℝ × Bifold b.atlas} (hq : (q.2 : X'.Y) ∉ X'.link ∪ D.symm.tori) :
    PullsBack (metricFrame b.metric b.bifold.isOriented hB).cylinder T₀
      (fun p => g (f p.1, D.uncut p.2)) β q (fieldDual hB b.field q) := by
  obtain ⟨k, hk, rfl, -, hk'⟩ := exists_openPartialHomeomorph_of_deriv_pos hf hd
  obtain ⟨l, hql, hl, hlT, hlb⟩ := hab.exists_isPulledBackAt hA hB (τ := k) hf.contDiffOn hk'
    (fun t _ => hd t) (hk ▸ mem_univ q.1) hq
  exact PullsBack.comp (M' := ℝ × Bifold a.atlas) (f := fun p => (k p.1, D.uncut p.2)) (g := g)
    ⟨l, hql, eventually_of_mem (l.open_source.mem_nhds hql) hl, hlT, hlb⟩
    (hg (k q.1, D.uncut q.2) (uncut_notMem hq))

/-- **On a half of the join** two-forms have the same self-dual parts if one belongs to the almost
complex structure and the other one to the field of the slices. -/
private theorem haveSamePartAt_half {S : D.StandardCobordism} [LindelofSpace S.W]
    {A : BifoldAtlas 4 (𝓡 4) S.W S.surface} {g : BifoldMetric A} {J : ComplexField g}
    {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
    {hA' : ∀ i, Convex ℝ (a.atlas.domain i)} {e : OpenPartialHomeomorph (Bifold A) Z}
    (hJ : S.IsProductField J a) (he : (metricFrame g ho hA).IsPositive T₀ e) (hes : e.source = univ)
    (hβ : T₀.IsOrientingForm β) (hβJ : IsFieldFrom ho hA J T₀ e β) (hγ : T₀.IsFormPath K γ)
    {f : ℝ × X.Y → Z} (hf : ∀ s, ∀ y ∉ D.tori, e (S.body (s, y)) = f (s, y))
    (h : ∀ q : ℝ × Bifold a.atlas, (q.2 : X.Y) ∉ X.link ∪ D.tori →
      PullsBack (metricFrame a.metric a.bifold.isOriented hA').cylinder T₀ f (γ 1) q
        (fieldDual hA' a.field q)) (x : Bifold A) :
    HaveSamePartAt (metricFrame g ho hA) T₀ e β (γ 1) x := by
  refine hγ.haveSamePartAt (right_mem_Icc.2 zero_le_one) hβ he isOpen_univ hes.ge
    (R := S.body '' (univ ×ˢ (X.link ∪ D.tori)ᶜ)) (fun x _ => StandardCobordism.dense_body x) ?_
      (mem_univ x)
  rintro _ ⟨-, q, ⟨-, hq⟩, rfl⟩
  obtain ⟨k, hqk, hk, hkT, hkγ⟩ := h q hq
  refine hJ.haveSamePartAt he hβJ hq (hes ▸ mem_univ _) ?_ hkT hkγ
  filter_upwards [hk, (D.isCollarPair.isClosed_coreTori.isOpen_compl.preimage
    continuous_snd).mem_nhds fun h2 => hq (.inr h2)] with p hp hp'
  exact hp.trans (hf p.1 p.2 hp').symm

/-- **Near the time zero** two-forms have the same self-dual parts if both belong to the field of
the slices. -/
private theorem haveSamePartAt_neck {hA : ∀ i, Convex ℝ (a.atlas.domain i)}
    {d n : OpenPartialHomeomorph (ℝ × Bifold a.atlas) Z}
    (hd : (metricFrame a.metric a.bifold.isOriented hA).cylinder.IsPositive T₀ d) {ε : ℝ}
    (hds : ∀ q, |q.1| < ε → q ∈ d.source) (hβ : T₀.IsOrientingForm β) (hγ : T₀.IsFormPath K γ)
    {f : ℝ × X.Y → Z} (hdn : ∀ q : ℝ × Bifold a.atlas, |q.1| < ε → (q.2 : X.Y) ∉ D.tori →
      d q = n q ∧ d q = f q) (hβn : ∀ q : ℝ × Bifold a.atlas, |q.1| < ε → IsPulledBackAt
        (metricFrame a.metric a.bifold.isOriented hA).cylinder T₀ n β q (fieldDual hA a.field q))
    (h : ∀ q : ℝ × Bifold a.atlas, (q.2 : X.Y) ∉ X.link ∪ D.tori →
      PullsBack (metricFrame a.metric a.bifold.isOriented hA).cylinder T₀ f (γ 1) q
        (fieldDual hA a.field q)) {q : ℝ × Bifold a.atlas} (hq : |q.1| < ε) :
    HaveSamePartAt (metricFrame a.metric a.bifold.isOriented hA).cylinder T₀ d β (γ 1) q := by
  have hU : IsOpen {q : ℝ × Bifold a.atlas | |q.1| < ε} :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  refine hγ.haveSamePartAt (right_mem_Icc.2 zero_le_one) hβ hd hU (fun q hq => hds q hq)
    (fun q _ => dense_notMem (D := D) q) ?_ hq
  rintro q ⟨hq, hqX⟩
  have h1 : ∀ᶠ p : ℝ × Bifold a.atlas in 𝓝 q, d p = n p ∧ d p = f p := by
    filter_upwards [hU.mem_nhds hq, (D.isCollarPair.isClosed_coreTori.isOpen_compl.preimage
      continuous_snd).mem_nhds fun h2 => hqX (.inr h2)] with p hp hp' using hdn p hp hp'
  obtain ⟨k, -, hk, -, hkγ⟩ := h q hqX
  exact ((hβn q hq).congr (hds q hq) (h1.mono fun _ h2 => h2.1)).haveSamePartAt
    (hkγ.congr (hds q hq) ((h1.and hk).mono fun _ h2 => h2.1.2.trans h2.2.symm))
    ⟨trivial, (lift_mem_regular_iff_notMem _).2 fun h2 => hqX (.inl h2)⟩

end Pieces

attribute [local instance] plainSpace

variable {X X' : TwistedLink} [Nonempty X'.Y] {D : TorusExcision X X'} {S : D.StandardCobordism}
  {S' : D.symm.StandardCobordism} [LindelofSpace S.W] [LindelofSpace S'.W]
  {φ₄ : AddSubgroup (signClasses S.W)} {φ₄' : AddSubgroup (signClasses S'.W)}
  {a : TwistedFloerData X (dualClasses D.tori)} {b : TwistedFloerData X' (dualClasses D.symm.tori)}
  {E : CobordismData a b S.left S.right S.surface S.curve φ₄}
  {E' : CobordismData b a S'.left S'.right S'.surface S'.curve φ₄'}
  {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection b.atlas univ X'.curve} {δ : ℝ}
  {T₂ : FurtherProofs.InstantonKnot.MetricFrame ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 2}
  {G : QuaternionBundle (plainFrame T₂)}
  {F : QuaternionBundle (metricFrame a.metric a.bifold.isOriented E.convex_left)}
  {T' : MetricFrame 𝓘(ℝ, Coord 3) (Bifold b.atlas) 3} {F' : QuaternionBundle T'}
  {u : Bool → OpenPartialHomeomorph (ℝ × Circle × Circle) (Bifold a.atlas)}
  {v : Bool → OpenPartialHomeomorph (ℝ × Circle × Circle) (Bifold b.atlas)}
  {Ψ : Bifold a.atlas ≃ Bifold b.atlas} {m : Bifold a.atlas → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {m' : Bifold b.atlas → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {h : ℝ → X.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.Y}
  {h' : ℝ → X'.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ X'.Y} {j : ℝ × Bifold a.atlas → Bifold E.atlas}
  {j' : ℝ × Bifold b.atlas → Bifold E'.atlas} {Z : Type} [TopologicalSpace Z] [T2Space Z]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) Z]
  {T₀ : MetricFrame (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) Z 4} {F₀ : QuaternionBundle T₀}
  {i : OpenPartialHomeomorph (ℝ × Bifold a.atlas) Z}
  {r : OpenPartialHomeomorph (ℝ × ℝ × Circle × Circle) Z} {t : Z → ℝ}
  {n : OpenPartialHomeomorph (ℝ × Bifold b.atlas) Z} {e : OpenPartialHomeomorph (Bifold E.atlas) Z}
  {e' : OpenPartialHomeomorph (Bifold E'.atlas) Z} {τ τ' : ℝ → ℝ}
  {β₀ α₀ : Z → Matrix (Fin 4) (Fin 4) ℝ}

/-- **A path of two-forms** from the one of the almost complex structures to the one of the
cylinder over the first manifold. -/
theorem AreJoined.exists_isFormPath (hE : AreJoined E E' α β δ G F F' u v Ψ m m' h h' j j')
    (hu : ∀ o x, u o (0, x) = D.collar (if o then 0 else 1) (x, 0)) (hab : D.IsTransported a b)
    (hJ : S.IsProductField E.complexField a) (hJ' : S'.IsProductField E'.complexField b)
    (hZ : IsJoin u i r t) (hi : F.cylinder.AgreesAlong F₀.toMetricBundle i)
    (hr : G.cylinder.cylinder.AgreesAlong F₀.toMetricBundle r)
    (hni : ∀ s y, |s| < 1 → (∀ o x, u o (0, x) ≠ y) → n (s, Ψ y) = i (s, y)) (hτ : IsClock τ)
    (he : ∀ q, (∀ o x, u o (0, x) ≠ q.2) → e (j q) = i (τ q.1, q.2)) (hes : e.source = univ)
    (het : e.target = {z | t z < 0})
    (heT : (metricFrame E.metric E.isOriented E.isConvex).IsPositive T₀ e) (hτ' : IsClock τ')
    (he' : ∀ q, (∀ o x, v o (0, x) ≠ q.2) → e' (j' q) = i (-τ' (-q.1), Ψ.symm q.2))
    (hes' : e'.source = univ) (het' : e'.target = {z | 0 < t z})
    (heT' : (metricFrame E'.metric E'.isOriented E'.isConvex).IsPositive T₀ e')
    (hβ₀ : T₀.IsOrientingForm β₀) (hβE : IsFieldFrom E.isOriented E.isConvex E.complexField T₀ e β₀)
    (hβE' : IsFieldFrom E'.isOriented E'.isConvex E'.complexField T₀ e' β₀)
    (hβn : ∃ ε > 0, ∀ q : ℝ × Bifold b.atlas, |q.1| < ε → IsPulledBackAt
      (metricFrame b.metric b.bifold.isOriented E.convex_right).cylinder T₀ n β₀ q
        (fieldDual E.convex_right b.field q)) (hα₀ : T₀.IsOrientingForm α₀)
    (hαi : ∀ q ∈ i.source, IsPulledBackAt
      (metricFrame a.metric a.bifold.isOriented E.convex_left).cylinder T₀ i α₀ q
        (fieldDual E.convex_left a.field q)) :
    ∃ K H, IsCompact K ∧ T₀.IsFormPath K H ∧ H 0 = β₀ ∧ H 1 = α₀ := by
  have hut {y : X.Y} (hy : y ∉ D.tori) (o x) : u o (0, x) ≠ y := fun h1 =>
    hy (h1 ▸ hu o x ▸ mem_iUnion.2 ⟨_, x, rfl⟩)
  have hvt {y : X'.Y} (hy : y ∉ D.symm.tori) (o x) : v o (0, x) ≠ y := fun h1 => by
    refine hy ?_
    rw [← h1, ← hE.isCrossing.apply_of_nonpos o 0 x le_rfl, hu]
    exact hE.isIsotopy.crossing_mem hE.crossing_apply (mem_iUnion.2 ⟨_, x, rfl⟩)
  obtain ⟨Θ, V, μ, μ', ε, hΘ, hV, hDV, hΘV, ⟨hε, hΘε⟩, hμ, hμ', hμe, hμe'⟩ :=
    exists_isotopy_join hE.isIsotopy hE.apply_cut hE.crossing_apply hE.isMoved hE.isMoved' hτ hτ'
      (i := i) (e := e) (e' := e') (fun q hq => he q (hut hq)) fun q hq => he' q (hvt hq)
  obtain ⟨K, γ, hK, hγ, rfl, hγK, key⟩ := exists_movedPath (fun p hp => E.isConicalAt_left hp)
    (isOrientingForm_fieldDual E.convex_left a.field a.bifold.isOriented)
    (fun _ => dualForm_zero _) hi.isPositive
    (fun q hq => hZ.source_left.ge fun ⟨_, o, x, h1⟩ => hut hq o x h1) hα₀ hαi hΘ hV hDV hΘV
  -- the two halves
  have hT := (MetricBundle.AgreesAlong.refl F.toMetricBundle).isPositive
  have hE₁ := haveSamePartAt_half hJ heT hes hβ₀ hβE hγ hμe fun q hq =>
    (pullsBack_time hT hμ.1 hμ.2.1 _ q).comp (key (μ q.1, q.2) hq)
  have hE₂ := haveSamePartAt_half hJ' heT' hes' hβ₀ hβE' hγ (fun s y hy => by
    have h1 := hμe' s (D.uncut y) (D.mapsTo_uncut hy)
    rwa [D.cut_uncut _ hy] at h1) fun q hq => hab.pullsBack E.convex_right key hμ'.1 hμ'.2.1 hq
  -- near the time zero
  have : Nonempty (Bifold b.atlas) := ‹Nonempty X'.Y›
  obtain ⟨d, hds, hdt, hdF, hdZ, hd⟩ := hZ.exists_neck hE.isCrossing hi hr
  obtain ⟨ε', hε', hβn⟩ := hβn
  have hdT : (metricFrame b.metric b.bifold.isOriented E.convex_right).cylinder.IsPositive T₀ d :=
    d.refl_trans ▸ hE.isIdentification.isPositive.symm.cylinder_refl.trans hdF.isPositive
  have hdn (q : ℝ × Bifold b.atlas) (hq : |q.1| < min 1 (min ε ε'))
      (hqD : (q.2 : X'.Y) ∉ D.symm.tori) : d q = n q ∧ d q = i (Θ 1 (q.1, D.uncut q.2)) := by
    simp only [lt_min_iff] at hq
    have h1 := D.mapsTo_uncut hqD
    have h2 : (q.1, Ψ (h 1 (D.uncut q.2))) = q :=
      Prod.ext rfl ((hE.crossing_apply _ h1).trans (D.cut_uncut _ hqD))
    have h3 := hd q.1 (h 1 (D.uncut q.2)) hq.1 (hut (hE.isIsotopy.apply_notMem h1 1))
    have h4 := hni q.1 (h 1 (D.uncut q.2)) hq.1 (hut (hE.isIsotopy.apply_notMem h1 1))
    rw [h2] at h3 h4
    rw [hΘε _ _ hq.2.1]
    exact ⟨h3.trans h4.symm, h3⟩
  have hE₃ {q : ℝ × Bifold b.atlas} (hq : |q.1| < min 1 (min ε ε')) :=
    haveSamePartAt_neck (D := D.symm) hdT (fun q hq => hds ▸
      ⟨abs_lt.1 (hq.trans_le (min_le_left _ _)), trivial⟩) hβ₀ hγ hdn
      (fun q hq => hβn q (hq.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
      (fun q hq => hab.pullsBack E.convex_right key contDiff_id (fun s => by simp) hq) hq
  -- every point lies in one of the three parts
  obtain ⟨H, hH, hH0, hH1⟩ := hγ.exists_of_samePart (fun s _ => hγK s) hβ₀ fun z => by
    rcases lt_trichotomy (t z) 0 with hz | hz | hz
    · obtain ⟨x, -, rfl⟩ := e.image_source_eq_target.ge (het.ge hz)
      exact (hE₁ x).exists_matrix heT
    · obtain ⟨q, hq, rfl⟩ := d.image_source_eq_target.ge (hdt.ge (show |t z| < 1 by simp [hz]))
      rw [hdZ q hq] at hz
      exact (hE₃ (by simp [hz, hε, hε'])).exists_matrix hdT
    · obtain ⟨x, -, rfl⟩ := e'.image_source_eq_target.ge (het'.ge hz)
      exact (hE₂ x).exists_matrix heT'
  exact ⟨K, H, hK, hH, hH0, hH1⟩

end FarTopology.Excision.TorusExcision
