/-
Excision cobordisms as halves of joins.
-/
import Canon.Lemmas.FurtherProofs.Excision.Proofs.MarkedCobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.HalfBundles

/-!
# Excision cobordisms as halves of joins

The orbifold of a standard excision cobordism is one half of the join of a cylinder.  A bundle over
the join is there the bundle of a marked connection between given ones.

## Main definitions

* `FarTopology.Excision.CobordismData.IsPart E c δ F₀ U f f' m m' e R`: the orbifold of a cobordism
  as a part of another one.
* `FarTopology.Excision.CobordismData.IsHalf E α β δ G F F' u v Ψ j m m'`: the orbifold of a
  cobordism as a half of joins.

## Main result

* `FarTopology.Excision.CobordismData.isHalf`: **excision cobordisms are halves of joins.**
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Join FurtherProofs.Orbifold.Official

noncomputable section

/-- The complement of the middles of the collars is dense. -/
private theorem FurtherProofs.Orbifold.Join.IsPair.dense_compl_middles {S Y : Type*}
    [TopologicalSpace S] [TopologicalSpace Y] {u : Bool → OpenPartialHomeomorph (ℝ × S) Y}
    (h : IsPair u) : Dense {y | ∀ o x, u o (0, x) ≠ y} := fun y => by
  by_cases hy : ∀ o x, u o (0, x) ≠ y
  · exact subset_closure hy
  · push Not at hy
    obtain ⟨o, x, rfl⟩ := hy
    have h1 : (0, x) ∈ closure ({0}ᶜ ×ˢ univ : Set (ℝ × S)) :=
      ((dense_compl_singleton (0 : ℝ)).prod dense_univ) (0, x)
    exact ((u o).continuousAt (h.mem_source o _)).continuousWithinAt.mem_closure h1
      fun p hp o' x' e => hp.1 (congrArg Prod.fst (h.apply_eq_iff.1 e).2).symm

namespace FarTopology.Excision.CobordismData

section

variable {X X' : TwistedLink} [Nonempty X.Y] [Nonempty X'.Y] {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [LindelofSpace W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)} {E₀ : Type*}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E₀ H} {Z : Type*} [TopologicalSpace Z]
  [OrbifoldSpace I Z] {T₀ : MetricFrame I Z 4}

/-- The orbifold of the cobordism `E` with the bundle of the marked connection `c` is the part `U`
of an orbifold with the bundle `F₀`, by the map `e` and the isomorphisms `R` of the fibres.  Far
out, from the times `-δ` and `δ` on, its ends are `f` and `f'`, and the isomorphisms are `m` and
`m'` there. -/
structure IsPart (E : CobordismData a b left right S₄ w₄ φ₄) (c : MarkedConnection E.atlas univ w₄)
    (δ : ℝ) (F₀ : QuaternionBundle T₀) (U : Set Z) (f : ℝ × Bifold a.atlas → Z)
    (f' : ℝ × Bifold b.atlas → Z) (m : Bifold a.atlas → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (m' : Bifold b.atlas → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (e : OpenPartialHomeomorph (Bifold E.atlas) Z)
    (R : Bifold E.atlas → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop where
  source_eq : e.source = univ
  target_eq : e.target = U
  isPositive : (metricFrame E.metric E.isOriented E.isConvex).IsPositive T₀ e
  map_mul (x : Bifold E.atlas) (p q : ℍ[ℝ]) : R x (p * q) = R x p * R x q
  isCovered : (quaternionBundle E.metric E.isOriented E.isConvex c.isConnection).IsCovered
    F₀.toMetricBundle e R
  left_eq (q : ℝ × Bifold a.atlas) : q.1 < -1 → e (left (q.1 - δ, q.2)) = f q
  right_eq (q : ℝ × Bifold b.atlas) : 1 < q.1 → e (right (q.1 + δ, q.2)) = f' q
  turn_left (q : ℝ × Bifold a.atlas) : q.1 < -1 → (q.2 : X.Y) ∉ X.link →
    (pieceTurn c.bundle E.leftEnd.index (q.1 - δ, q.2)).trans (R (left (q.1 - δ, q.2))) = m q.2
  turn_right (q : ℝ × Bifold b.atlas) : 1 < q.1 → (q.2 : X'.Y) ∉ X'.link →
    (pieceTurn c.bundle E.rightEnd.index (q.1 + δ, q.2)).trans (R (right (q.1 + δ, q.2))) = m' q.2

/-- The orbifold of the cobordism `E` is the half at negative times of the join of the cylinder over
the first bifold, and the half at positive times of the join of the cylinder over the second one.  A
bundle over such a join that comes from the crossing `Ψ` of bundles is there the bundle of a marked
connection from `α` to `β`.  The part `j` of the orbifold that is a product comes from the cylinder,
with a change of the time. -/
structure IsHalf (E : CobordismData a b left right S₄ w₄ φ₄)
    (α : MarkedConnection a.atlas univ X.curve) (β : MarkedConnection b.atlas univ X'.curve) (δ : ℝ)
    {S : Type*} [TopologicalSpace S] [OrbifoldSpace I S] {TS : MetricFrame I S 2}
    (G : QuaternionBundle TS) {T : MetricFrame 𝓘(ℝ, Coord 3) (Bifold a.atlas) 3}
    (F : QuaternionBundle T) {T' : MetricFrame 𝓘(ℝ, Coord 3) (Bifold b.atlas) 3}
    (F' : QuaternionBundle T') (u : Bool → OpenPartialHomeomorph (ℝ × S) (Bifold a.atlas))
    (v : Bool → OpenPartialHomeomorph (ℝ × S) (Bifold b.atlas))
    (Ψ : Bifold a.atlas ≃ Bifold b.atlas) (j : ℝ × Bifold a.atlas → Bifold E.atlas)
    (m : Bifold a.atlas → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (m' : Bifold b.atlas → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop where
  exists_early {Z : Type} [TopologicalSpace Z] [T2Space Z]
    [OrbifoldSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) Z]
    {T₀ : MetricFrame (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) Z 4} {F₀ : QuaternionBundle T₀}
    {i : OpenPartialHomeomorph (ℝ × Bifold a.atlas) Z} {r : OpenPartialHomeomorph (ℝ × ℝ × S) Z}
    {t : Z → ℝ} {n : OpenPartialHomeomorph (ℝ × Bifold b.atlas) Z} : IsJoin u i r t →
    F.cylinder.AgreesAlong F₀.toMetricBundle i →
    G.cylinder.cylinder.AgreesAlong F₀.toMetricBundle r → (∀ q, |q.1| < 1 → q ∈ n.source) →
    (∀ s y, |s| < 1 → (∀ o x, u o (0, x) ≠ y) → n (s, Ψ y) = i (s, y)) →
    ∃ e τ, IsClock τ ∧ (∀ q, (∀ o x, u o (0, x) ≠ q.2) → e (j q) = i (τ q.1, q.2)) ∧
      ∃ c R, E.leftEnd.IsAsymptotic c α (Iic (-2)) ∧ E.rightEnd.IsAsymptotic c β (Ici 2) ∧
        E.IsPart c δ F₀ {z | t z < 0} (fun q => i (q.1 - (δ + 1), q.2))
          (fun q => n (-(1 + q.1)⁻¹, q.2)) m m' e R
  exists_late {Z : Type} [TopologicalSpace Z] [T2Space Z]
    [OrbifoldSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) Z]
    {T₀ : MetricFrame (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) Z 4} {F₀ : QuaternionBundle T₀}
    {i : OpenPartialHomeomorph (ℝ × Bifold b.atlas) Z} {r : OpenPartialHomeomorph (ℝ × ℝ × S) Z}
    {t : Z → ℝ} {n : OpenPartialHomeomorph (ℝ × Bifold a.atlas) Z} : IsJoin v i r t →
    F'.cylinder.AgreesAlong F₀.toMetricBundle i →
    G.cylinder.cylinder.AgreesAlong F₀.toMetricBundle r → (∀ q, |q.1| < 1 → q ∈ n.source) →
    (∀ s y, |s| < 1 → (∀ o x, u o (0, x) ≠ y) → n (s, y) = i (s, Ψ y)) →
    ∃ e τ, IsClock τ ∧ (∀ q, (∀ o x, u o (0, x) ≠ q.2) → e (j q) = i (-τ (-q.1), Ψ q.2)) ∧
      ∃ c R, E.leftEnd.IsAsymptotic c α (Iic (-2)) ∧ E.rightEnd.IsAsymptotic c β (Ici 2) ∧
        E.IsPart c δ F₀ {z | 0 < t z} (fun q => n ((1 - q.1)⁻¹, q.2))
          (fun q => i (q.1 + (δ + 1), q.2)) m m' e R

end

attribute [local instance] plainSpace

variable {X X' : TwistedLink} {D : TorusExcision X X'} {S : D.StandardCobordism}
  [LindelofSpace S.W] [Nonempty X.Y] [Nonempty X'.Y] {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {φ₄ : AddSubgroup (signClasses S.W)}
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'}
  {T₂ : FurtherProofs.InstantonKnot.MetricFrame ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 2}
  {G : QuaternionBundle (plainFrame T₂)} {T : MetricFrame 𝓘(ℝ, Coord 3) (Bifold a.atlas) 3}
  {T' : MetricFrame 𝓘(ℝ, Coord 3) (Bifold b.atlas) 3} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {μ μ' : Type} {O : μ → Set (Bifold a.atlas)}
  {p : μ → Bifold a.atlas → ℍ[ℝ]} {O' : μ' → Set (Bifold b.atlas)} {p' : μ' → Bifold b.atlas → ℍ[ℝ]}
  {u : Bool → OpenPartialHomeomorph (ℝ × Circle × Circle) (Bifold a.atlas)}
  {v : Bool → OpenPartialHomeomorph (ℝ × Circle × Circle) (Bifold b.atlas)}
  {Ψ : Bifold a.atlas ≃ Bifold b.atlas}

/-- **Excision cobordisms are halves of joins.** -/
theorem isHalf (E : CobordismData a b S.left S.right S.surface S.curve φ₄)
    (hΨ : IsMarkedCrossing G F F' u v Ψ D.feet (univ \ (X.link ∪ X.curve) : Set X.Y)
      (X.curve \ X.link : Set X.Y) O p O' p')
    (hΨX : ∀ y, (Ψ y ∈ X'.link ↔ y ∈ X.link) ∧ (Ψ y ∈ X'.curve ↔ y ∈ X.curve))
    (hG : ∀ x ∉ D.feet, ∀ q, G.IsSmoothAt (fun _ => q) x)
    (ho : ∀ x ∈ D.feet, G.IsOddAt (fun _ : Unit => (D.feet : Set (Circle × Circle))ᶜ)
      (fun _ _ => 1) x) (hF : ∀ y ∈ X.link, F.IsTwistedAt y) {κ : ℝ → ℝ} (hκ : κ 0 = 0)
    (hu : ∀ o q, u o q = D.collar (if o then 0 else 1) (q.2, κ q.1)) {h : X.Y ≃ X.Y}
    (hD : ∀ y ∈ D.tori, h y = y) (hΨD : ∀ y ∉ D.tori, Ψ (h y) = D.cut y)
    {j : OpenPartialHomeomorph (ℝ × Bifold a.atlas) (Bifold E.atlas)}
    {k : OpenPartialHomeomorph (ℝ × ℝ × Circle × Circle) (Bifold E.atlas)} (hN : IsCobordism u j k)
    (hjT : T.cylinder.IsPositive (metricFrame E.metric E.isOriented E.isConvex) j)
    (hkT : (plainFrame T₂).cylinder.cylinder.IsPositive
      (metricFrame E.metric E.isOriented E.isConvex) k)
    (hl : ∀ s ≤ -2, ∀ y ∉ D.tori, S.left (s, y) = j (s, y))
    (hr : ∀ s, 2 ≤ s → ∀ y ∉ D.tori, S.right (s, D.cut y) = j (s, h y))
    (hj : ∀ q ∈ j.source, (j q ∈ S.surface ↔ q.2 ∈ X.link) ∧ (j q ∈ S.curve ↔ q.2 ∈ X.curve))
    (hk : ∀ p, k p ∉ S.surface ∧ (k p ∈ S.curve ↔ p.2.2 ∈ D.feet))
    {α : MarkedConnection a.atlas univ X.curve} {A : FrameZeroForm a.atlas}
    {s : a.atlas.Index × Set (Coord 3) → Coord 3 → ℍ[ℝ]} (hα : IsFramedBy α F O p A s)
    {β : MarkedConnection b.atlas univ X'.curve} {A' : FrameZeroForm b.atlas}
    {s' : b.atlas.Index × Set (Coord 3) → Coord 3 → ℍ[ℝ]} (hβ : IsFramedBy β F' O' p' A' s') {δ : ℝ}
    (hδ : 3 / 2 ≤ δ) : E.IsHalf α β δ G F F' u v Ψ j (frameTurn A) (frameTurn A') := by
  have hu0 {y : X.Y} (hy : ∀ o x, u o (0, x) ≠ y) : y ∉ D.tori := fun h => by
    obtain ⟨i, x, rfl⟩ := mem_iUnion.1 h
    have h1 (o : Bool) : u o (0, x) = D.collar (if o then 0 else 1) (x, 0) := by rw [hu, hκ]
    fin_cases i
    exacts [hy true x (h1 true), hy false x (h1 false)]
  have key {Z : Type} [TopologicalSpace Z] [T2Space Z]
      [OrbifoldSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) Z]
      {T₀ : MetricFrame (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) Z 4} {F₀ : QuaternionBundle T₀}
      {T₄ : MetricFrame 𝓘(ℝ, Coord 4) (Bifold E.atlas) 4} {F₄ : QuaternionBundle T₄}
      {e : OpenPartialHomeomorph (Bifold E.atlas) Z} {f : ℝ × Bifold a.atlas → Z}
      {f' : ℝ × Bifold b.atlas → Z} {U : Set Z} (he : e.source = univ) (het : e.target = U)
      (hT₄ : T₄.IsIdentification (metricFrame E.metric E.isOriented E.isConvex) (.refl _))
      (hF₄ : F₄.AgreesAlong F₀.toMetricBundle e)
      (h1 : F.cylinder.AgreesAlong F₄.toMetricBundle j)
      (h2 : G.cylinder.cylinder.AgreesAlong F₄.toMetricBundle k)
      (hf : ∀ s < -1, Continuous fun y => f (s, y))
      (hf' : ∀ s, 1 < s → Continuous fun y => f' (s, y))
      (hef : ∀ s < -1, ∀ y, (∀ o x, u o (0, x) ≠ y) → e (j (s - δ, y)) = f (s, y))
      (hef' : ∀ s, 1 < s → ∀ y, (∀ o x, u o (0, x) ≠ y) → e (j (s + δ, y)) = f' (s, Ψ y)) :
      ∃ c R, E.leftEnd.IsAsymptotic c α (Iic (-2)) ∧ E.rightEnd.IsAsymptotic c β (Ici 2) ∧
        E.IsPart c δ F₀ U f f' (frameTurn A) (frameTurn A') e R := by
    have hec : Continuous e := continuousOn_univ.1 (he ▸ e.continuousOn)
    obtain ⟨c, R, hc, hc', hR, hRF, hRl, hRr⟩ := E.exists_isAsymptotic_isCobordism hΨ hΨX hG ho hF
      hκ hu hD hΨD hN hl hr hj hk h1 h2 hα hβ
    refine ⟨c, R, hc, hc', he, het, ?_, hR, ?_, fun q hq => ?_, fun q hq => ?_,
      fun q hq hqX => hRl (q.1 - δ, q.2) (show q.1 - δ ≤ -5 / 2 by linarith) hqX,
      fun q hq hqX => hRr (q.1 + δ, q.2) (show 5 / 2 ≤ q.1 + δ by linarith) hqX⟩
    · exact OpenPartialHomeomorph.refl_trans e ▸ hT₄.isPositive.symm.trans hF₄.isPositive
    · exact OpenPartialHomeomorph.refl_trans e ▸ hRF.trans hF₄.isCovered
    · have h3 : Continuous fun y => e (S.left (q.1 - δ, y)) := hec.comp
        (E.leftEnd.isPiece.map.continuousOn.comp_continuous (by fun_prop)
          fun y => ⟨show q.1 - δ < -1 by linarith, trivial⟩)
      exact congrFun (h3.ext_on hΨ.isPair.dense_compl_middles (hf _ hq) fun y hy =>
        (congrArg e (hl _ (by linarith) y (hu0 hy))).trans (hef _ hq y hy)) q.2
    · have h3 : Continuous fun y => e (S.right (q.1 + δ, y)) := hec.comp
        (E.rightEnd.isPiece.map.continuousOn.comp_continuous (by fun_prop)
          fun y => ⟨show 1 < q.1 + δ by linarith, trivial⟩)
      refine congrFun (h3.ext_on hΨ.isPair'.dense_compl_middles (hf' _ hq) fun y' hy' => ?_) q.2
      obtain ⟨y, rfl⟩ := Ψ.surjective y'
      obtain ⟨y, rfl⟩ := h.surjective y
      have h4 : ∀ o x, u o (0, x) ≠ h y := fun o x hx =>
        hy' o x ((hΨ.apply_of_nonpos o 0 x le_rfl).symm.trans (congrArg Ψ hx))
      have h5 : y ∉ D.tori := fun h5 => hu0 h4 ((hD y h5).symm ▸ h5)
      refine (congrArg e ((congrArg (fun y => S.right (q.1 + δ, y)) (hΨD y h5)).trans
        (hr _ (by linarith) y h5))).trans (hef' _ hq _ h4)
  have h0 (s : ℝ) (hs : 1 < s) : |-(1 + s)⁻¹| < 1 := by
    rw [abs_neg, abs_inv]
    exact inv_lt_one_of_one_lt₀ (by rw [abs_of_pos] <;> linarith)
  have h0' (s : ℝ) (hs : s < -1) : |(1 - s)⁻¹| < 1 := by
    simpa [sub_eq_add_neg] using h0 (-s) (by linarith)
  constructor
  · intro Z _ _ _ T₀ F₀ i r t n hZ hi hGr hn hni
    obtain ⟨e, τ, T₄, F₄, hc, hτ, hτ', he, het, hej, hT₄, hF₄, h1, h2⟩ :=
      hZ.exists_earlyBundle hΨ.isPair hi hGr hN hjT hkT (show 0 ≤ δ by linarith)
    refine ⟨e, τ, hc, fun q hq => hej q (hN.source_left.ge hq), key he het hT₄ hF₄ h1 h2
      (fun s hs => ?_) (fun s hs => ?_) (fun s hs y hy => ?_) fun s hs y hy => ?_⟩
    · refine i.continuousOn.comp_continuous (by fun_prop) fun y => hZ.source_left.ge fun h3 => ?_
      have h4 : |s - (δ + 1)| ≤ 1 := h3.1
      linarith [neg_le_of_abs_le h4]
    · exact n.continuousOn.comp_continuous (f := fun y => (-(1 + s)⁻¹, y)) (by fun_prop)
        fun y => hn _ (h0 s hs)
    · rw [hej (s - δ, y) (hN.source_left.ge hy), hτ _ (by linarith), sub_sub]
    · rw [hej (s + δ, y) (hN.source_left.ge hy), hτ' _ (by linarith), add_sub_cancel_right,
        hni _ _ (h0 s hs) hy]
  · intro Z _ _ _ T₀ F₀ i r t n hZ hi hGr hn hni
    obtain ⟨e, τ, T₄, F₄, hc, hτ, hτ', he, het, hej, hT₄, hF₄, h1, h2⟩ :=
      hZ.exists_lateBundle hi hGr hΨ.toIsCrossing.symm hN hjT hkT (show 0 ≤ δ by linarith)
    refine ⟨e, _, hc, fun q hq => ?_, key he het hT₄ hF₄ h1 h2 (fun s hs => ?_) (fun s hs => ?_)
      (fun s hs y hy => ?_) fun s hs y hy => ?_⟩
    · simpa using hej q (hN.source_left.ge hq)
    · exact n.continuousOn.comp_continuous (f := fun y => ((1 - s)⁻¹, y)) (by fun_prop)
        fun y => hn _ (h0' s hs)
    · refine i.continuousOn.comp_continuous (by fun_prop) fun y => hZ.source_left.ge fun h3 => ?_
      have h4 : |s + (δ + 1)| ≤ 1 := h3.1
      linarith [le_of_abs_le h4]
    · rw [hej (s - δ, y) (hN.source_left.ge hy), hτ' _ (by linarith), sub_add_cancel,
        hni _ _ (h0' s hs) hy]
      rfl
    · rw [hej (s + δ, y) (hN.source_left.ge hy), hτ _ (by linarith), add_assoc]
      rfl

end FarTopology.Excision.CobordismData
