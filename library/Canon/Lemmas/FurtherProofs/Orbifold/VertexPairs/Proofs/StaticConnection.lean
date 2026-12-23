/-
Connections on standard cobordisms which do not depend on the time.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Proofs.StandardCobordism
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.RigidFamily
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.StaticSections

/-!
# The static connection on a standard cobordism

On the collars of a standard cobordism let a connection over the closed orbifold `Y` come from a
flat connection over `S`.  Then there is a connection over the cobordism which is the given one at
all times over `Y` cut along the middles of the collars, and which is flat over the part which is
glued in.  The same holds for the cobordism back.

## Main results

* `FurtherProofs.Orbifold.Join.IsStandardCobordism.exists_staticConnection`
* `FurtherProofs.Orbifold.Join.IsStandardCobordism.exists_staticConnection_reverse`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open FurtherProofs.InstantonKnot (formMap headForm)

noncomputable section

namespace FurtherProofs.Orbifold.Join

open OrbifoldSpace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {Y Y' : Type}
  [TopologicalSpace Y] [OrbifoldSpace I Y] [TopologicalSpace Y'] [OrbifoldSpace I Y']
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {S : Type}
  [TopologicalSpace S] [OrbifoldSpace I' S] {E₄ : Type*} [NormedAddCommGroup E₄] [NormedSpace ℝ E₄]
  [FiniteDimensional ℝ E₄] {H₄ : Type*} [TopologicalSpace H₄] {I₄ : ModelWithCorners ℝ E₄ H₄}
  [I₄.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I₄ N] {n : ℕ}
  {T : MetricFrame I Y (n + 1)} {T' : MetricFrame I Y' (n + 1)} {TS : MetricFrame I' S n}
  {TN T₁ : MetricFrame I₄ N (n + 2)} {G : QuaternionBundle TS} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F₄ : QuaternionBundle TN} {F₁ : QuaternionBundle T₁}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'}
  {Ψ : Y ≃ Y'} {m : Bool → ℝ × S → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {j : OpenPartialHomeomorph (ℝ × Y) N}
  {k : OpenPartialHomeomorph (ℝ × ℝ × S) N} {a : OpenPartialHomeomorph (ℝ × Y) N}
  {d : OpenPartialHomeomorph (ℝ × Y') N} {α : Y → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]}
  {β : S → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- At regular points the connections over the two parts are equal. -/
private theorem eq_of_regular (hu : IsPair u) (hp : ∀ b, TS.cylinder.IsPositive T (u b))
    (hm : ∀ b, ∃ D d, G.cylinder.IsBundleMap F (u b) (m b) D d ∧
      ∀ p, formMap (D p) (m b p).symm (α (u b p)) + d p = headForm n ℍ[ℝ] (β p.2))
    (hj : T.cylinder.IsPositive T₁ j) {D : ℝ × Y → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}
    {d : ℝ × Y → PiLp 2 fun _ : Fin (n + 2) => ℍ[ℝ]}
    (hjm : F.cylinder.IsBundleMap F₁ j (fun _ => .refl ℝ ℍ[ℝ]) D d)
    (hk : TS.cylinder.cylinder.IsPositive T₁ k) {l : ℝ × ℝ × S → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {C : ℝ × ℝ × S → Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ}
    {c : ℝ × ℝ × S → PiLp 2 fun _ : Fin (n + 2) => ℍ[ℝ]}
    (hkm : G.cylinder.cylinder.IsBundleMap F₁ k l C c)
    {σ : ℝ × ℝ × S → Bool}
    (hσ : ∀ p, (square (toPlane p)).re ≠ 0 → ∀ᶠ p' in 𝓝 p, σ p' = σ p)
    (hkj : ∀ p, ∀ q ∈ j.source, k p = j q →
      (square (toPlane p)).re ≠ 0 ∧ q.2 = u (σ p) ((square (toPlane p)).re, p.2.2))
    (hlm : EqOnRegular (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I')) l
        (fun p => m (σ p) ((square (toPlane p)).re, p.2.2)) {p | (square (toPlane p)).re ≠ 0})
    {A B : N → PiLp 2 fun _ : Fin (n + 2) => ℍ[ℝ]}
    (hA : ∀ q ∈ j.source, formMap (D q) (LinearIsometryEquiv.refl ℝ ℍ[ℝ]).symm (A (j q)) + d q =
      headForm (n + 1) ℍ[ℝ] (α q.2))
    (hB : ∀ p ∈ k.source, formMap (C p) (l p).symm (B (k p)) + c p =
      headForm (n + 1) ℍ[ℝ] (headForm n ℍ[ℝ] (β p.2.2)))
    {z : N} (hz : z ∈ j.target ∩ k.target) (hzr : lift z ∈ (regular : Set (Cover I₄ N)))
    (hA0 : ∀ i, (A z i).re = 0) (hB0 : ∀ i, (B z i).re = 0) : A z = B z := by
  obtain ⟨q, hq, rfl⟩ : ∃ q ∈ j.source, j q = z := ⟨_, j.map_target hz.1, j.right_inv hz.1⟩
  obtain ⟨p, hpk, hpq⟩ : ∃ p ∈ k.source, k p = j q := ⟨_, k.map_target hz.2, k.right_inv hz.2⟩
  obtain ⟨h1, h2⟩ := hkj p q hq hpq
  set b := σ p
  set x := (square (toPlane p)).re
  obtain ⟨D', d', hD, hDα⟩ := hm b
  -- the points are regular
  have hs : lift p.2.2 ∈ (regular : Set (Cover I' S)) := by
    obtain ⟨e, _, _, _, he⟩ := hkm.exists_lift hpk
    exact ((he.mem_regular_iff he.lift_mem_source).1 (by rwa [he.apply_lift, hpq])).2.2
  have hl' {p : ℝ × ℝ × S} (hp : lift p.2.2 ∈ (regular : Set (Cover I' S)))
      (hp' : (square (toPlane p)).re ≠ 0) :
      l p = m (σ p) ((square (toPlane p)).re, p.2.2) := by
    have h3 := hlm (lift p) ⟨mem_univ _, mem_univ _, hp⟩ (by rwa [proj_lift])
    rwa [proj_lift] at h3
  refine eq_of_forall_covForm (F := F₁) hA0 hB0 fun w => ?_
  obtain ⟨ψ, hψ, hψw, hψ0⟩ := G.exists_covForm_eq_zero β hs ((l p).symm w)
  have h3 (t : ℝ) : G.cylinder.IsSmoothAt (fun z => ψ z.2) (t, p.2.2) ∧
      G.cylinder.covForm (fun z => headForm n ℍ[ℝ] (β z.2)) (fun z => ψ z.2) (t, p.2.2) = 0 :=
    ⟨MetricBundle.IsSmoothAt.comp_snd (F := G.toMetricBundle) hψ,
      (covForm_comp_snd β (p := (t, p.2.2)) hψ).trans (by rw [hψ0, map_zero])⟩
  obtain ⟨h4, h5⟩ := hD.covForm_push (hp b) (hu.mem_source b (x, p.2.2)) (hDα _) (h3 x).1 (h3 x).2
  obtain ⟨h6, h7⟩ := hkm.covForm_push hk hpk (hB p hpk) (ψ := fun z => ψ z.2.2)
    (MetricBundle.IsSmoothAt.comp_snd (F := G.cylinder.toMetricBundle) (h3 p.2.1).1)
    ((covForm_comp_snd (F := G.cylinder) (fun z => headForm n ℍ[ℝ] (β z.2)) (h3 p.2.1).1).trans
      (by rw [(h3 p.2.1).2, map_zero]))
  rw [← h2] at h4 h5
  rw [hpq] at h6 h7
  set χ : Y → ℍ[ℝ] := fun y => m b ((u b).symm y) (ψ ((u b).symm y).2)
  obtain ⟨h8, h9⟩ := hjm.covForm_push hj hq (hA q hq) (ψ := fun q => χ q.2)
    (MetricBundle.IsSmoothAt.comp_snd (F := F.toMetricBundle) h4)
    ((covForm_comp_snd α (p := q) h4).trans (by rw [h5, map_zero]))
  -- the two sections agree
  have h10 : (fun z => χ (j.symm z).2) =ᶠ[𝓝 (j q)] fun z => l (k.symm z) (ψ (k.symm z).2.2) := by
    have h11 : Tendsto k.symm (𝓝 (j q)) (𝓝 p) := by
      have h11 := (k.continuousAt_symm hz.2).tendsto
      rwa [← hpq, k.left_inv hpk, hpq] at h11
    have h13 : ∀ᶠ p' : ℝ × ℝ × S in 𝓝 p, lift p'.2.2 ∈ (regular : Set (Cover I' S)) := by
      filter_upwards [(RegularPart.isOpenEmbedding_val.isOpen_range.preimage
        (continuous_snd.comp continuous_snd)).mem_nhds ⟨⟨_, hs⟩, rfl⟩] with p' ⟨z, hz⟩
      exact (show z.val = p'.2.2 from hz) ▸ z.2
    filter_upwards [h11.eventually (hσ p h1), h11.eventually h13, j.open_target.mem_nhds hz.1,
      k.open_target.mem_nhds hz.2] with z' h14 h15 hj' hk'
    obtain ⟨h16, h17⟩ := hkj _ _ (j.map_target hj') ((k.right_inv hk').trans (j.right_inv hj').symm)
    rw [h14] at h17
    show m b ((u b).symm (j.symm z').2) (ψ ((u b).symm (j.symm z').2).2) = _
    rw [hl' h15 h16, h14, h17, (u b).left_inv (hu.mem_source b _)]
  refine ⟨fun z => χ (j.symm z).2, ?_, h9, (covForm_congr rfl h10).trans h7⟩
  refine h10.self_of_nhds.trans ?_
  show l (k.symm (j q)) (ψ (k.symm (j q)).2.2) = w
  rw [← hpq, k.left_inv hpk, hψw, LinearIsometryEquiv.apply_symm_apply]

/-- **A connection over an orbifold with two parts**: the part `j`, which does not depend on the
time, and the part `k`, over which it is flat. -/
private theorem exists_isStaticOn (hu : IsPair u) (hp : ∀ b, TS.cylinder.IsPositive T (u b))
    (hα : F.IsConnection α) (hβ : G.IsFlat β)
    (hm : ∀ b, ∃ D d, G.cylinder.IsBundleMap F (u b) (m b) D d ∧
      ∀ p, formMap (D p) (m b p).symm (α (u b p)) + d p = headForm n ℍ[ℝ] (β p.2))
    (hj : F.cylinder.AgreesAlong F₁.toMetricBundle j) (hk : TS.cylinder.cylinder.IsPositive T₁ k)
    {l : ℝ × ℝ × S → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hmul : ∀ x p q, l x (p * q) = l x p * l x q)
    (hl : G.cylinder.cylinder.IsCovered F₁.toMetricBundle k l) (hjk : j.target ∪ k.target = univ)
    {σ : ℝ × ℝ × S → Bool}
    (hσ : ∀ p, (square (toPlane p)).re ≠ 0 → ∀ᶠ p' in 𝓝 p, σ p' = σ p)
    (hkj : ∀ p, ∀ q ∈ j.source, k p = j q →
      (square (toPlane p)).re ≠ 0 ∧ q.2 = u (σ p) ((square (toPlane p)).re, p.2.2))
    (hlm : EqOnRegular (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I')) l
        (fun p => m (σ p) ((square (toPlane p)).re, p.2.2)) {p | (square (toPlane p)).re ≠ 0}) :
    ∃ A, IsStaticOn F F₁ j α A := by
  obtain ⟨D, d', hjm, -⟩ := QuaternionBundle.exists_isBundleMap hj.isPositive
    (fun _ _ _ => rfl) hj.isCovered
  obtain ⟨C, c, hkm, -⟩ := QuaternionBundle.exists_isBundleMap hk hmul hl
  obtain ⟨A, hA, hAs, hA0⟩ := hjm.exists_push hj.isPositive hα.comp_snd
  obtain ⟨B, hB, hBs, hB0⟩ := hkm.exists_push hk hβ.1.comp_snd.comp_snd
  obtain ⟨A', hA', hAj, hAk⟩ := exists_isConnection_union (F := F₁) j.open_target k.open_target hjk
    hAs hBs fun z hz hzr => eq_of_regular hu hp hm hj.isPositive hjm hk hkm hσ hkj hlm hA hB
      hz hzr (hAs z hz.1).2 (hBs z hz.2).2
  refine ⟨A', hj.isPositive, hA', fun {q φ} hq hφ h0 => ?_, fun {q} hq h0 i l => ?_,
    fun {x} hx i l => ?_⟩
  · obtain ⟨h2, h3⟩ := hjm.covForm_push hj.isPositive hq (hA q hq) (ψ := fun q => φ q.2)
      (MetricBundle.IsSmoothAt.comp_snd (F := F.toMetricBundle) hφ)
      ((covForm_comp_snd α (p := q) hφ).trans (by rw [h0, map_zero]))
    exact ⟨h2, (covForm_congr (hAj (j.map_source hq)) .rfl).trans h3⟩
  · rw [curvature_congr (hAj.eventuallyEq_of_mem (j.open_target.mem_nhds (j.map_source hq)))]
    exact hA0 q hq ((continuous_snd.continuousAt.eventually h0).mono
      fun q h0 => curvature_comp_snd hα h0) i l
  · replace hx := (hjk.ge (mem_univ x)).resolve_left hx
    obtain ⟨p, hp, rfl⟩ : ∃ p ∈ k.source, k p = x := ⟨_, k.map_target hx, k.right_inv hx⟩
    rw [curvature_congr (hAk.eventuallyEq_of_mem (k.open_target.mem_nhds hx))]
    exact hB0 p hp (.of_forall fun p => curvature_comp_snd hβ.1.comp_snd
      (curvature_comp_snd hβ.1 fun i l => hβ.2 i l _)) i l

/-- Points of the glued part as points of the part which does not depend on the time. -/
private theorem snd_eq_of_apply_eq (hN : IsCobordism u j k) (hu : IsPair u) {p : ℝ × ℝ × S}
    {q : ℝ × Y} (hq : ∀ b s, u b (0, s) ≠ q.2) (hpq : k p = j q) : (square (toPlane p)).re ≠ 0 ∧
      q.2 = u (decide (0 < (toPlane p).re)) ((square (toPlane p)).re, p.2.2) := by
  have hqj : q ∈ j.source := hN.source_left.ge hq
  have h1 : (square (toPlane p)).re ≠ 0 := fun h1 =>
    hN.compl_target.ge ⟨p, h1, rfl⟩ (hpq ▸ j.map_source hqj)
  have h2 : tube (u (decide (0 < (toPlane p).re))) (planeMap square p) ∈ j.source :=
    hN.source_left.ge fun b s h3 => h1 (congrArg Prod.fst (hu.apply_eq_iff.1 h3).2).symm
  exact ⟨h1, (congrArg Prod.snd (j.injOn h2 hqj ((hN.apply_right p h1).symm.trans hpq))).symm⟩

private theorem eventually_decide {f : ℝ × ℝ × S → ℝ} (hf : Continuous f) {p : ℝ × ℝ × S}
    (hp : f p ≠ 0) : ∀ᶠ p' in 𝓝 p, decide (0 < f p') = decide (0 < f p) := by
  rcases hp.lt_or_gt with h0 | h0
  · filter_upwards [hf.continuousAt.eventually_lt_const h0] with p' hp'
    exact decide_eq_decide.2 (iff_of_false hp'.not_gt h0.not_gt)
  · filter_upwards [hf.continuousAt.eventually_const_lt h0] with p' hp'
    exact decide_eq_decide.2 (iff_of_true hp' h0)

/-- **The static connection** over a standard cobordism. -/
theorem IsStandardCobordism.exists_staticConnection
    (hX : IsStandardCobordism G F F' F₄ u v Ψ m j k a d)
    (h₁ : F₄.AgreesAlong F₁.toMetricBundle (.refl N)) (hα : F.IsConnection α) (hβ : G.IsFlat β)
    (hm : ∀ b, ∃ D d, G.cylinder.IsBundleMap F (u b) (m b) D d ∧
      ∀ p, formMap (D p) (m b p).symm (α (u b p)) + d p = headForm n ℍ[ℝ] (β p.2)) :
    ∃ A, IsStaticOn F F₁ j α A := by
  have hN := hX.isCobordism
  have hu := hX.isPair
  have hj := hX.agreesAlong.trans h₁
  rw [OpenPartialHomeomorph.trans_refl] at hj
  obtain ⟨l, hmul, hl, hlm⟩ := hX.exists_isCovered_glued
  have hk := hX.isPositive_glued.trans h₁.isPositive
  rw [OpenPartialHomeomorph.trans_refl] at hk
  have hl' := hl.trans h₁.isCovered
  simp only [OpenPartialHomeomorph.trans_refl, LinearIsometryEquiv.trans_refl] at hl'
  refine exists_isStaticOn hu hX.isPositive hα hβ hm hj hk hmul hl' (eq_univ_of_forall fun x => ?_)
    (fun p hp => eventually_decide (Complex.continuous_re.comp continuous_toPlane) fun h0 => hp
      ((re_square _).trans (by rw [show (toPlane p).re = 0 from h0, zero_mul, mul_zero])))
    (fun p q hq => snd_eq_of_apply_eq hN hu (hN.source_left.le hq)) hlm
  by_cases hx : x ∈ j.target
  · exact .inl hx
  · obtain ⟨p, -, rfl⟩ := hN.compl_target.le hx
    exact .inr (k.map_source (hN.source_right.ge (mem_univ p)))

omit [I₄.Boundaryless] in
/-- **The static connection** over the standard cobordism back. -/
theorem IsStandardCobordism.exists_staticConnection_reverse [CompactSpace S] [T2Space Y]
    [Nonempty Y] (hX : IsStandardCobordism G F F' F₄ u v Ψ m j k a d) {E₅ : Type*}
    [NormedAddCommGroup E₅] [NormedSpace ℝ E₅] [FiniteDimensional ℝ E₅] {H₅ : Type*}
    [TopologicalSpace H₅] {I₅ : ModelWithCorners ℝ E₅ H₅} [I₅.Boundaryless] {N' : Type}
    [TopologicalSpace N'] [OrbifoldSpace I₅ N'] {TN' T₂ : MetricFrame I₅ N' (n + 2)}
    {F₅ : QuaternionBundle TN'} {F₂ : QuaternionBundle T₂} {m' : Bool → ℝ × S → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {j' : OpenPartialHomeomorph (ℝ × Y') N'} {k' : OpenPartialHomeomorph (ℝ × ℝ × S) N'}
    {a' : OpenPartialHomeomorph (ℝ × Y') N'} {d' : OpenPartialHomeomorph (ℝ × Y) N'}
    (hX' : IsStandardCobordism G F' F F₅ v u Ψ.symm m' j' k' a' d')
    (hm' : ∀ b, EqOnRegular (𝓘(ℝ, ℝ).prod I') (m' b) (fun p => m (if p.1 < 0 then b else !b) p)
      {p | p.1 ≠ 0})
    (h₂ : F₅.AgreesAlong F₂.toMetricBundle (.refl N')) (hα : F.IsConnection α) (hβ : G.IsFlat β)
    (hm : ∀ b, ∃ D d, G.cylinder.IsBundleMap F (u b) (m b) D d ∧
      ∀ p, formMap (D p) (m b p).symm (α (u b p)) + d p = headForm n ℍ[ℝ] (β p.2)) :
    ∃ (i : OpenPartialHomeomorph (ℝ × Y) N') (A : N' → PiLp 2 fun _ : Fin (n + 2) => ℍ[ℝ]),
      i.source = {q | ∀ b s, u b (0, s) ≠ q.2} ∧ (∀ q, i q = j' (q.1, Ψ q.2)) ∧
        IsStaticOn F F₂ i α A := by
  have hN := hX'.isCobordism
  have hv := hX'.isPair
  have hj := hX'.agreesAlong.trans h₂
  rw [OpenPartialHomeomorph.trans_refl] at hj
  obtain ⟨l, hmul, hl, hlm⟩ := hX'.exists_isCovered_glued
  have hk := hX'.isPositive_glued.trans h₂.isPositive
  rw [OpenPartialHomeomorph.trans_refl] at hk
  have hl' := hl.trans h₂.isCovered
  simp only [OpenPartialHomeomorph.trans_refl, LinearIsometryEquiv.trans_refl] at hl'
  obtain ⟨ψ, hψ, hψΨ, hψF⟩ := MetricBundle.exists_agreesAlong_of_agreesAt
    hX.isPair.isOpen_compl_middles Ψ.injective.injOn hX.agreesAt
  have hvu (b) (s) : v b (0, s) = Ψ (u b (0, s)) := (hX.apply_of_nonpos b 0 s le_rfl).symm
  set i := ((OpenPartialHomeomorph.refl ℝ).prod ψ).trans j'
  have hi : i.source = {q | ∀ b s, u b (0, s) ≠ q.2} := by
    ext q
    refine ⟨fun hq => hψ.le hq.1.2, fun hq => ⟨⟨mem_univ _, hψ.ge hq⟩, hN.source_left.ge ?_⟩⟩
    intro b s h1
    rw [hvu] at h1
    exact hq b s (Ψ.injective (h1.trans (hψΨ q.2)))
  have hij (q) : i q = j' (q.1, Ψ q.2) := congrArg (fun y => j' (q.1, y)) (hψΨ q.2)
  have hiF : F.cylinder.AgreesAlong F₂.toMetricBundle i :=
    (hψF.prod (τ := .refl ℝ) contDiffOn_id contDiffOn_id fun t _ => by
      show 0 < deriv id t
      simp).trans hj
  have hij' : i.target ∪ k'.target = univ := eq_univ_of_forall fun x => by
    by_cases hx : x ∈ j'.target
    · obtain ⟨q, hq, rfl⟩ : ∃ q ∈ j'.source, j' q = x := ⟨_, j'.map_target hx, j'.right_inv hx⟩
      have h1 : (q.1, Ψ.symm q.2) ∈ i.source := hi.ge fun b s h1 =>
        hN.source_left.le hq b s (by rw [hvu, h1, Ψ.apply_symm_apply])
      have h2 := i.map_source h1
      rw [hij, Ψ.apply_symm_apply] at h2
      exact .inl h2
    · obtain ⟨p, -, rfl⟩ := hN.compl_target.le hx
      exact .inr (k'.map_source (hN.source_right.ge (mem_univ p)))
  -- the collars of the other orbifold
  have hσ {w : ℂ} (hw : (square w).re ≠ 0) :
      (if (square w).re < 0 then decide (0 < w.re) else !decide (0 < w.re)) =
        decide (0 < -w.im) := by
    rw [re_square] at hw ⊢
    obtain ⟨h1, h2⟩ : w.re ≠ 0 ∧ w.im ≠ 0 := by simpa using hw
    rcases h1.lt_or_gt with h1 | h1 <;> rcases h2.lt_or_gt with h2 | h2 <;>
      simp [h1, h2, h1.not_gt, h2.not_gt, mul_neg_iff]
  have hki (p) (q) (hq : q ∈ i.source) (hpq : k' p = i q) : (square (toPlane p)).re ≠ 0 ∧
      q.2 = u (decide (0 < -(toPlane p).im)) ((square (toPlane p)).re, p.2.2) := by
    obtain ⟨h1, h2⟩ := snd_eq_of_apply_eq hN hv (q := (q.1, Ψ q.2)) (fun b s h1 =>
      hi.le hq b s (Ψ.injective ((hvu b s).symm.trans h1))) (hpq.trans (hij q))
    refine ⟨h1, Ψ.injective (Eq.trans (show Ψ q.2 = _ from h2) ?_)⟩
    rw [← hσ h1]
    split_ifs with h3
    · exact (hX.apply_of_nonpos _ _ _ h3.le).symm
    · rw [hX.apply_of_pos _ _ _ (h1.lt_or_gt.resolve_left h3), Bool.not_not]
  have hlm' : EqOnRegular (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I')) l
      (fun p => m (decide (0 < -(toPlane p).im)) ((square (toPlane p)).re, p.2.2))
      {p | (square (toPlane p)).re ≠ 0} := fun z hz hz' => by
    let w : Cover (𝓘(ℝ, ℝ).prod I') (ℝ × S) := ((square (toPlane (proj z))).re, z.2.2)
    refine (hlm z hz hz').trans ((hm' _ w ⟨trivial, hz.2.2⟩ hz').trans ?_)
    exact congrArg (fun b => m b (proj w)) (hσ hz')
  obtain ⟨A, hA⟩ := exists_isStaticOn hX.isPair hX.isPositive hα hβ hm hiF hk hmul hl' hij'
    (fun p hp => eventually_decide (Complex.continuous_im.comp continuous_toPlane).neg
      fun h0 => hp ((re_square _).trans (by
        rw [show (toPlane p).im = 0 from neg_eq_zero.1 h0, mul_zero, mul_zero]))) hki hlm'
  exact ⟨i, A, hi, hij, hA⟩

end FurtherProofs.Orbifold.Join
