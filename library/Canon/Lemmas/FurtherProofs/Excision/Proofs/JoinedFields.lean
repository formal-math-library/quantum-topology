/-
The almost complex structures of two excision cobordisms as parts of a two-form on a join.
-/
import Canon.Lemmas.FurtherProofs.Excision.CobordismEquation
import Canon.Lemmas.FurtherProofs.Excision.Proofs.CobordismParts
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsForms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.GluedForms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InverseTimes

/-!
# Almost complex structures on a join

Two cobordisms are the halves of an orbifold, which is a cylinder near the time zero.  Their almost
complex structures are the self-dual parts of one orienting two-form on it.

## Main results

* `FarTopology.Excision.CobordismData.exists_isFieldFrom`: the two-form of one cobordism.
* `FarTopology.Excision.CobordismData.exists_isFieldFrom_join`: **the two-form on the join.**
-/

open scoped Manifold ContDiff Matrix Quaternion Topology
open Set Filter InstantonWeb
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {E₀ : Type*} [NormedAddCommGroup E₀]
  [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} {Z : Type*} [TopologicalSpace Z] [OrbifoldSpace I₀ Z]
  {T₀ : MetricFrame I₀ Z 4} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {Y : Type*} [TopologicalSpace Y] [OrbifoldSpace J Y] {TY : MetricFrame J Y 3}
  {θ : M → Matrix (Fin 4) (Fin 4) ℝ} {e : OpenPartialHomeomorph M Z} {v : Y → Fin 3 → ℝ}
  {g : OpenPartialHomeomorph (ℝ × Y) M} {c : ℝ}

/-- Positive multiples of a two-form have the same pull-backs. -/
private theorem IsPulledBackAt.smul {j : OpenPartialHomeomorph M Z}
    {a a' : Z → Matrix (Fin 4) (Fin 4) ℝ} {x : M} {b : Matrix (Fin 4) (Fin 4) ℝ}
    (h : IsPulledBackAt T T₀ j a x b) {k : ℝ} (hk : 0 < k) (ha : a' (j x) = k • a (j x)) :
    IsPulledBackAt T T₀ j a' x b := by
  obtain ⟨e, he, c, hc, h1⟩ := h
  refine ⟨e, he, k * c, mul_pos hk hc, ?_⟩
  simp only [ha, Matrix.mul_smul, Matrix.smul_mul, mul_smul] at h1 ⊢
  rw [h1]

/-- The two-form far out on an end, where the time is moved on by `c`. -/
private theorem isPulledBackAt_of_translate {i : OpenPartialHomeomorph (ℝ × Y) Z}
    {a : Z → Matrix (Fin 4) (Fin 4) ℝ} {q : ℝ × Y}
    (hg : IsPulledBackAt TY.cylinder T g θ (q.1 + c, q.2) (dualForm (v q.2)))
    (he : ∀ x, IsPulledBackAt T T₀ e a x (θ x)) (hq : q ∈ i.source)
    (hi : ∀ᶠ p in 𝓝 q, i p = e (g (p.1 + c, p.2))) :
    IsPulledBackAt TY.cylinder T₀ i a q (dualForm (v q.2)) := by
  have h1 := (TY.isIdentification_translate c).isPulledBackAt (a := fun p => dualForm (v p.2))
    (mem_univ q)
  exact (h1.trans (hg.trans (he _))).congr hq hi

variable [I.Boundaryless] [I₀.Boundaryless]

/-- The two-form on a part `e` of an orbifold, and the same two-form near the time zero of the
cylinder `n`, where this is an end of the part with other times. -/
private theorem exists_isOrientingFormAt_target (hθ : T.IsOrientingForm θ) (he : T.IsPositive T₀ e)
    (hes : e.source = univ) {n : OpenPartialHomeomorph (ℝ × Y) Z} {V : Set ℝ} (hV : IsOpen V)
    (hV0 : 0 ∉ V) (hn : ∀ s ∈ V, ∀ y, (s, y) ∈ n.source)
    (hg : ∀ s ∈ V, ∀ y, e (g (c - s⁻¹, y)) = n (s, y) ∧
      IsPulledBackAt TY.cylinder T g θ (c - s⁻¹, y) (dualForm (v y))) :
    ∃ b : Z → Matrix (Fin 4) (Fin 4) ℝ, (∀ z ∈ e.target, T₀.IsOrientingFormAt b z) ∧
      (∀ a : Z → Matrix (Fin 4) (Fin 4) ℝ, (∀ z ∈ n.target,
        IsPulledBackAt T₀ TY.cylinder n.symm (fun p => dualForm (v p.2)) z (a z)) →
          ∀ s ∈ V, ∀ y, ∃ k > (0 : ℝ), a (n (s, y)) = k • b (n (s, y))) ∧
        ∀ a : Z → Matrix (Fin 4) (Fin 4) ℝ, (∀ z ∈ e.target, ∃ k > (0 : ℝ), a z = k • b z) →
          ∀ x, IsPulledBackAt T T₀ e a x (θ x) := by
  obtain ⟨b, hb⟩ := he.symm.exists_isOrientingFormAt isOpen_univ
    fun x _ => MetricFrame.isOrientingForm_iff.1 hθ x
  refine ⟨b, fun z hz => (hb z hz trivial).1, fun a ha s hs y => ?_, fun a ha x => ?_⟩
  · have h1 := hn s hs y
    have h2 : n (s, y) ∈ e.target := (hg s hs y).1 ▸ e.map_source (hes.ge trivial)
    have h3 : IsPulledBackAt TY.cylinder TY.cylinder ((inverseTime c).prod (.refl Y))
        (fun _ => dualForm (v y)) (s, y) (dualForm (v y)) :=
      isPulledBackAt_time TY (τ := inverseTime c) contDiffOn_inverseTime contDiffOn_inverseTime_symm
        (fun h => hV0 (mem_singleton_iff.1 h ▸ hs)) (dualForm_zero _)
        fun i => by fin_cases i <;> rfl
    have h4 := h3.trans (T := T) (j := g) (a := θ) (hg s hs y).2
    have h5 := (ha _ (n.map_source h1)).trans (T := T) (a := θ)
      (j := ((inverseTime c).prod (.refl Y)).trans g) (by rwa [n.left_inv h1])
    refine (hb _ h2 trivial).2.exists_eq_smul (h5.congr h2 ?_) he.symm hθ
    have h6 := n.symm.continuousAt (n.map_source h1)
    rw [ContinuousAt, n.left_inv h1] at h6
    filter_upwards [n.open_target.mem_nhds (n.map_source h1),
      h6.eventually ((hV.preimage continuous_fst).mem_nhds hs)] with z hz hzV
    exact (congrArg e.symm ((n.right_inv hz).symm.trans (hg _ hzV (n.symm z).2).1.symm)).trans
      (e.left_inv (hes.ge trivial))
  · have hx : e x ∈ e.target := e.map_source (hes.ge trivial)
    obtain ⟨k, hk, h1⟩ := ha _ hx
    have h2 := (hb _ hx trivial).2.symm hx he.symm hθ
    rw [e.symm_symm, e.left_inv (hes.ge trivial)] at h2
    exact h2.smul hk h1

section

variable [J.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [I₁.Boundaryless] {M₁ : Type*} [TopologicalSpace M₁] [OrbifoldSpace I₁ M₁]
  {T₁ : MetricFrame I₁ M₁ 4}

/-- **Two-forms on two halves** which are the same on a neck between them. -/
private theorem exists_isOrientingForm_of_neck {θ₁ : M₁ → Matrix (Fin 4) (Fin 4) ℝ}
    (hθ : T.IsOrientingForm θ) (hθ₁ : T₁.IsOrientingForm θ₁) {e₁ : OpenPartialHomeomorph M₁ Z}
    (he : T.IsPositive T₀ e) (he₁ : T₁.IsPositive T₀ e₁) (hes : e.source = univ)
    (hes₁ : e₁.source = univ) {t : Z → ℝ} (het : e.target = {z | t z < 0})
    (het₁ : e₁.target = {z | 0 < t z}) {n : OpenPartialHomeomorph (ℝ × Y) Z}
    (hns : n.source = Ioo (-1) 1 ×ˢ univ) (hnt : n.target = {z | |t z| < 1})
    (htn : ∀ q ∈ n.source, t (n q) = q.1) (hn : TY.cylinder.IsPositive T₀ n)
    (hv : TY.cylinder.IsOrientingForm fun p => dualForm (v p.2)) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {g₁ : OpenPartialHomeomorph (ℝ × Y) M₁} {c₁ : ℝ}
    (hg : ∀ s ∈ Ioo (-ε) 0, ∀ y, e (g (c - s⁻¹, y)) = n (s, y) ∧
      IsPulledBackAt TY.cylinder T g θ (c - s⁻¹, y) (dualForm (v y)))
    (hg₁ : ∀ s ∈ Ioo 0 ε, ∀ y, e₁ (g₁ (c₁ - s⁻¹, y)) = n (s, y) ∧
      IsPulledBackAt TY.cylinder T₁ g₁ θ₁ (c₁ - s⁻¹, y) (dualForm (v y))) :
    ∃ a, T₀.IsOrientingForm a ∧ (∀ x, IsPulledBackAt T T₀ e a x (θ x)) ∧
      (∀ x, IsPulledBackAt T₁ T₀ e₁ a x (θ₁ x)) ∧
        ∀ q, |q.1| < ε → IsPulledBackAt TY.cylinder T₀ n a q (dualForm (v q.2)) := by
  have hns' {s : ℝ} (hs : |s| < ε) (y : Y) : (s, y) ∈ n.source :=
    hns.ge ⟨abs_lt.1 (hs.trans hε1), trivial⟩
  obtain ⟨b, hb, hbn, hbe⟩ := exists_isOrientingFormAt_target hθ he hes isOpen_Ioo
    (fun h => h.2.false) (fun s hs => hns' (abs_lt.2 ⟨hs.1, hs.2.trans hε⟩)) hg
  obtain ⟨b₁, hb₁, hbn₁, hbe₁⟩ := exists_isOrientingFormAt_target hθ₁ he₁ hes₁ isOpen_Ioo
    (fun h => h.1.false) (fun s hs => hns' (abs_lt.2 ⟨(neg_neg_of_pos hε).trans hs.1, hs.2⟩)) hg₁
  obtain ⟨b₀, hb₀⟩ := hn.symm.exists_isOrientingFormAt isOpen_univ
    fun x _ => MetricFrame.isOrientingForm_iff.1 hv x
  have hb₀' (z : Z) (hz : z ∈ n.target) := (hb₀ z hz trivial).2
  have hsymm {u w : Matrix (Fin 4) (Fin 4) ℝ} (h : ∃ k > (0 : ℝ), u = k • w) :
      ∃ k > (0 : ℝ), w = k • u := by
    obtain ⟨k, hk, rfl⟩ := h
    exact ⟨k⁻¹, inv_pos.2 hk, (inv_smul_smul₀ hk.ne' w).symm⟩
  have hneck {z : Z} (hz : z ∈ n '' (Ioo (-ε) ε ×ˢ univ)) :
      (t z < 0 → ∃ k > (0 : ℝ), b₀ z = k • b z) ∧ (0 < t z → ∃ k > (0 : ℝ), b₀ z = k • b₁ z) := by
    obtain ⟨⟨s, y⟩, hs, rfl⟩ := hz
    rw [htn _ (hns' (abs_lt.2 hs.1) y)]
    exact ⟨fun h => hbn b₀ hb₀' s ⟨hs.1.1, h⟩ y, fun h => hbn₁ b₀ hb₀' s ⟨h, hs.1.2⟩ y⟩
  obtain ⟨a, ha, h⟩ : ∃ a, T₀.IsOrientingForm a ∧ ∀ k : Option Bool, ∀ z ∈
      k.elim (n '' (Ioo (-ε) ε ×ˢ univ)) fun o => bif o then {z | 0 < t z} else {z | t z < 0},
        ∃ c > (0 : ℝ), a z = c • k.elim b₀ (fun o => bif o then b₁ else b) z := by
    refine MetricFrame.exists_isOrientingForm ?_ ?_ ?_ ?_
    · rintro (_ | _ | _)
      · exact n.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_univ)
          fun p hp => hns' (abs_lt.2 hp.1) p.2
      · exact het ▸ e.open_target
      · exact het₁ ▸ e₁.open_target
    · refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
      obtain h | h | h := lt_trichotomy (t z) 0
      · exact ⟨some false, h⟩
      · have h1 : z ∈ n.target := hnt.ge (show |t z| < 1 by rw [h, abs_zero]; exact one_pos)
        have h2 := htn _ (n.map_target h1)
        rw [n.right_inv h1, h] at h2
        exact ⟨none, n.symm z, ⟨abs_lt.1 (by rwa [← h2, abs_zero]), trivial⟩, n.right_inv h1⟩
      · exact ⟨some true, h⟩
    · rintro (_ | _ | _) z hz
      · obtain ⟨q, hq, rfl⟩ := hz
        exact (hb₀ _ (n.map_source (hns' (abs_lt.2 hq.1) q.2)) trivial).1
      · exact hb z (het.ge hz)
      · exact hb₁ z (het₁.ge hz)
    · rintro (_ | _ | _) (_ | _ | _) z ⟨hz, hz'⟩
      · exact ⟨1, one_pos, (one_smul _ _).symm⟩
      · exact hsymm ((hneck hz).1 hz')
      · exact hsymm ((hneck hz).2 hz')
      · exact (hneck hz').1 hz
      · exact ⟨1, one_pos, (one_smul _ _).symm⟩
      · exact (lt_asymm (show t z < 0 from hz) hz').elim
      · exact (hneck hz').2 hz
      · exact (lt_asymm (show 0 < t z from hz) hz').elim
      · exact ⟨1, one_pos, (one_smul _ _).symm⟩
  refine ⟨a, ha, hbe a fun z hz => h (some false) z (het.le hz),
    hbe₁ a fun z hz => h (some true) z (het₁.le hz), fun q hq => ?_⟩
  obtain ⟨k, hk, h1⟩ := h none (n q) ⟨q, ⟨abs_lt.1 hq, trivial⟩, rfl⟩
  have h2 := n.map_source (hns' hq q.2)
  have h3 := (hb₀' _ h2).symm h2 hn.symm hv
  rw [n.symm_symm, n.left_inv (hns' hq q.2)] at h3
  exact h3.smul hk h1

end

end FurtherProofs.Orbifold

namespace FarTopology.Excision.CobordismData

variable {X X' : TwistedLink} [Nonempty X.Y] [Nonempty X'.Y] {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W]
  [LindelofSpace W] [IsManifold (𝓡 4) ∞ W] {left : ℝ × X.Y → W} {right : ℝ × X'.Y → W}
  {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)} {E : CobordismData a b left right S₄ w₄ φ₄}
  {α : MarkedConnection a.atlas univ X.curve} {β : MarkedConnection b.atlas univ X'.curve}
  {c : MarkedConnection E.atlas univ w₄}

/-- **The two-form of the almost complex structure** of a cobordism is that of the vector fields far
out on the ends. -/
theorem exists_isFieldFrom (hα : E.leftEnd.IsAsymptotic c α (Iic (-2)))
    (hβ : E.rightEnd.IsAsymptotic c β (Ici 2)) :
    ∃ θ, (metricFrame E.metric E.isOriented E.isConvex).IsOrientingForm θ ∧
      IsFieldFrom E.isOriented E.isConvex E.complexField
        (metricFrame E.metric E.isOriented E.isConvex) (.refl (Bifold E.atlas)) θ ∧
      ∃ r, (∀ p : ℝ × Bifold a.atlas, p.1 < -r →
        IsPulledBackAt (metricFrame a.metric a.bifold.isOriented E.convex_left).cylinder
          (metricFrame E.metric E.isOriented E.isConvex) E.leftEnd.isPiece.map θ p
          (fieldDual E.convex_left a.field p)) ∧
        ∀ p : ℝ × Bifold b.atlas, r < p.1 →
          IsPulledBackAt (metricFrame b.metric b.bifold.isOriented E.convex_right).cylinder
            (metricFrame E.metric E.isOriented E.isConvex) E.rightEnd.isPiece.map θ p
            (fieldDual E.convex_right b.field p) := by
  obtain ⟨θ, hθ, h1, r, h2⟩ := BifoldEnds.exists_isFieldFrom (D := E.bifoldEnds hα hβ)
    hasFields c.isConnection E.isOriented E.isConvex
  refine ⟨θ, hθ, h1, max r 1, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨h3, h4⟩ := max_lt_iff.1 (lt_neg.1 hp)
    exact (h2 (.inl 0) p (show r < -1 * p.1 by linarith)).congr
      ⟨show p.1 < -1 by linarith, trivial⟩ (.of_forall fun _ => rfl)
  · obtain ⟨h3, h4⟩ := max_lt_iff.1 hp
    exact (h2 (.inr 0) p (show r < 1 * p.1 by linarith)).congr ⟨h4, trivial⟩
      (.of_forall fun _ => rfl)

variable {W' : Type} [TopologicalSpace W'] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W'] [T2Space W']
  [LindelofSpace W'] [IsManifold (𝓡 4) ∞ W'] {left' : ℝ × X'.Y → W'} {right' : ℝ × X.Y → W'}
  {S₄' w₄' : Set W'} {φ₄' : AddSubgroup (signClasses W')}
  {E' : CobordismData b a left' right' S₄' w₄' φ₄'} {α' : MarkedConnection a.atlas univ X.curve}
  {β' : MarkedConnection b.atlas univ X'.curve} {c' : MarkedConnection E'.atlas univ w₄'}
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E₀ H} [I.Boundaryless] {Z : Type*}
  [TopologicalSpace Z] [OrbifoldSpace I Z] {T₀ : MetricFrame I Z 4} {F₀ : QuaternionBundle T₀}
  {t : Z → ℝ} {i : OpenPartialHomeomorph (ℝ × Bifold a.atlas) Z}
  {n : OpenPartialHomeomorph (ℝ × Bifold b.atlas) Z} {δ δ' : ℝ}
  {m m₁ : Bifold a.atlas → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {m' m₁' : Bifold b.atlas → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {e : OpenPartialHomeomorph (Bifold E.atlas) Z} {R : Bifold E.atlas → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {e' : OpenPartialHomeomorph (Bifold E'.atlas) Z} {R' : Bifold E'.atlas → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **The two-form of both almost complex structures** on a join. -/
theorem exists_isFieldFrom_join (hα : E.leftEnd.IsAsymptotic c α (Iic (-2)))
    (hβ : E.rightEnd.IsAsymptotic c β (Ici 2))
    (hE : E.IsPart c δ F₀ {z | t z < 0} (fun q => i (q.1 - (δ + 1), q.2))
      (fun q => n (-(1 + q.1)⁻¹, q.2)) m m' e R)
    (hβ' : E'.leftEnd.IsAsymptotic c' β' (Iic (-2)))
    (hα' : E'.rightEnd.IsAsymptotic c' α' (Ici 2))
    (hE' : E'.IsPart c' δ' F₀ {z | 0 < t z} (fun q => n ((1 - q.1)⁻¹, q.2))
      (fun q => i (q.1 + (δ' + 1), q.2)) m₁' m₁ e' R')
    (hi : ∀ q, 1 < |q.1| → q ∈ i.source) (hns : n.source = Ioo (-1) 1 ×ˢ univ)
    (hnt : n.target = {z | |t z| < 1}) (htn : ∀ q ∈ n.source, t (n q) = q.1)
    (hn : (metricFrame b.metric b.bifold.isOriented E.convex_right).cylinder.IsPositive T₀ n) :
    ∃ θ, T₀.IsOrientingForm θ ∧ IsFieldFrom E.isOriented E.isConvex E.complexField T₀ e θ ∧
      IsFieldFrom E'.isOriented E'.isConvex E'.complexField T₀ e' θ ∧
      (∃ ε > 0, ∀ q, |q.1| < ε → IsPulledBackAt
        (metricFrame b.metric b.bifold.isOriented E.convex_right).cylinder T₀ n θ q
          (fieldDual E.convex_right b.field q)) ∧
      ∃ ρ, ∀ q, ρ < |q.1| → IsPulledBackAt
        (metricFrame a.metric a.bifold.isOriented E.convex_left).cylinder T₀ i θ q
          (fieldDual E.convex_left a.field q) := by
  obtain ⟨θ, hθ, hθJ, r, hθl, hθr⟩ := exists_isFieldFrom hα hβ
  obtain ⟨θ', hθ', hθJ', r', hθl', hθr'⟩ := exists_isFieldFrom hβ' hα'
  obtain ⟨K, hK⟩ := exists_gt (max 2 (max (r - δ + 1) (r' - δ' + 1)))
  simp only [max_lt_iff] at hK
  obtain ⟨hK, hKr, hKr'⟩ := hK
  have hK0 : 0 < K := two_pos.trans hK
  have hpos {s : ℝ} (hs : s ∈ Ioo 0 K⁻¹) : K < s⁻¹ := (lt_inv_comm₀ hK0 hs.1).2 hs.2
  have hneg {s : ℝ} (hs : s ∈ Ioo (-K⁻¹) 0) : s⁻¹ < -K := by
    have h1 := hpos ⟨neg_pos.2 hs.2, neg_lt.1 hs.1⟩
    rwa [inv_neg, lt_neg] at h1
  obtain ⟨θ₀, hθ₀, hE₀, hE₀', hnθ⟩ := exists_isOrientingForm_of_neck hθ hθ' hE.isPositive
    hE'.isPositive hE.source_eq hE'.source_eq hE.target_eq hE'.target_eq hns hnt htn hn
    (v := fun y k => -fieldValue E.convex_right b.field y k)
    (isOrientingForm_fieldDual E.convex_right b.field b.bifold.isOriented) (inv_pos.2 hK0)
    (inv_lt_one_of_one_lt₀ (one_lt_two.trans hK)) (g := E.rightEnd.isPiece.map)
    (g₁ := E'.leftEnd.isPiece.map) (c := δ - 1) (c₁ := 1 - δ')
    (fun s hs y => by
      have h1 := hneg hs
      refine ⟨?_, hθr _ (show r < δ - 1 - s⁻¹ by linarith)⟩
      have h2 := hE.right_eq (-s⁻¹ - 1, y) (show 1 < -s⁻¹ - 1 by linarith)
      simp only [add_sub_cancel, inv_neg, inv_inv, neg_neg] at h2
      refine Eq.trans (congrArg (fun t => e (right (t, y))) ?_) h2
      ring)
    fun s hs y => by
      have h1 := hpos hs
      refine ⟨?_, hθl' _ (show 1 - δ' - s⁻¹ < -r' by linarith)⟩
      have h2 := hE'.left_eq (1 - s⁻¹, y) (show 1 - s⁻¹ < -1 by linarith)
      simp only [sub_sub_cancel, inv_inv] at h2
      refine Eq.trans (congrArg (fun t => e' (left' (t, y))) ?_) h2
      ring
  obtain ⟨ρ, hρ⟩ := exists_gt (max 1 (max (max (r + 1) (r' + 1)) (max (δ + 2) (δ' + 2))))
  simp only [max_lt_iff] at hρ
  refine ⟨θ₀, hθ₀, ?_, ?_, ⟨K⁻¹, inv_pos.2 hK0, hnθ⟩, ρ, fun q hq => ?_⟩
  · have h1 := hθJ.trans fun x _ => hE₀ x
    rwa [OpenPartialHomeomorph.refl_trans] at h1
  · have h1 := hθJ'.trans fun x _ => hE₀' x
    rwa [OpenPartialHomeomorph.refl_trans] at h1
  · have hqi := hi q (hρ.1.trans hq)
    obtain h1 | h1 := lt_abs.1 hq
    · refine isPulledBackAt_of_translate (c := -1) (g := E'.rightEnd.isPiece.map)
        (v := fun y k => -fieldValue E.convex_left a.field y k)
        (hθr' (q.1 + -1, q.2) (show r' < q.1 + -1 by linarith)) hE₀' hqi ?_
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h1] with p hp
      have h2 : ρ < p.1 := hp
      have h3 := hE'.right_eq (p.1 - (δ' + 1), p.2) (show 1 < p.1 - (δ' + 1) by linarith)
      rw [sub_add_cancel] at h3
      refine h3.symm.trans (congrArg (fun t => e' (right' (t, p.2))) ?_)
      ring
    · refine isPulledBackAt_of_translate (c := 1) (g := E.leftEnd.isPiece.map)
        (v := fun y k => -fieldValue E.convex_left a.field y k)
        (hθl (q.1 + 1, q.2) (show q.1 + 1 < -r by linarith)) hE₀ hqi ?_
      filter_upwards [(isOpen_lt continuous_const continuous_fst.neg).mem_nhds h1] with p hp
      have h2 : ρ < -p.1 := hp
      have h3 := hE.left_eq (p.1 + (δ + 1), p.2) (show p.1 + (δ + 1) < -1 by linarith)
      rw [add_sub_cancel_right] at h3
      refine h3.symm.trans (congrArg (fun t => e (left (t, p.2))) ?_)
      ring

end FarTopology.Excision.CobordismData
