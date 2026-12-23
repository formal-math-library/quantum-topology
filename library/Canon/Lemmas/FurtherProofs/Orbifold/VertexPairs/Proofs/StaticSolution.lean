/-
Solutions on standard cobordisms which do not depend on the time.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Proofs.StaticAssembly
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Proofs.StaticConnection
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.StaticEnds
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Surgery

/-!
# The static solution on a standard cobordism

A critical connection over a closed three-orbifold comes from a flat connection on the collars of a
standard cobordism.  Then it is the limit at the incoming end of a solution on the cobordism which
has no curvature in the direction of the time.  The cobordism back has such a solution with the same
limits.

## Main results

* `FurtherProofs.Orbifold.Join.IsStandardCobordism.exists_staticSolutions`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open FurtherProofs.InstantonKnot (formMap headForm)

noncomputable section

namespace FurtherProofs.Orbifold.Join

open Bordism (endSign)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {Y : SliceDatum I} {κ : Type} [Finite κ] {N : κ → SliceDatum I} {Y' : Type}
  [TopologicalSpace Y'] [OrbifoldSpace I Y'] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {S : Type} [TopologicalSpace S]
  [OrbifoldSpace I' S] {E₄ : Type*} [NormedAddCommGroup E₄] [NormedSpace ℝ E₄]
  [FiniteDimensional ℝ E₄] [MeasurableSpace E₄] [BorelSpace E₄] {H₄ : Type*} [TopologicalSpace H₄]
  {I₄ : ModelWithCorners ℝ E₄ H₄} [I₄.Boundaryless] {M : Type} [TopologicalSpace M]
  [MeasurableSpace M] [BorelSpace M] [OrbifoldSpace I₄ M] {T' : MetricFrame I Y' 3}
  {TS : MetricFrame I' S 2} {TM T₁ : MetricFrame I₄ M 4} {G : QuaternionBundle TS}
  {F' : QuaternionBundle T'} {F₄ : QuaternionBundle TM} {F₁ : QuaternionBundle T₁}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y.Slice} {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'}
  {Ψ : Y.Slice ≃ Y'} {m : Bool → ℝ × S → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {j j₁ : OpenPartialHomeomorph (ℝ × Y.Slice) M} {k : OpenPartialHomeomorph (ℝ × ℝ × S) M}
  {a : OpenPartialHomeomorph (ℝ × Y.Slice) M} {d : OpenPartialHomeomorph (ℝ × Y') M}

section Ends

variable {ε : κ → ℝ} {W : F₁.Ends N ε} {P : Perturbation F₁} {K O : Set Y.Slice} {e : Bool → κ}
  {i : ∀ b, Y.Slice → (N (e b)).Slice} {α : Y.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}

omit [Finite κ] in
/-- **Static solutions** come from static connections. -/
private theorem IsStaticOn.isSolution (hA : IsStaticOn Y.bundle F₁ j α A)
    (hα : Y.term.IsCritical α) (hW : W.HasStaticPart P.toFun Y j₁ O K e i) {γ : ℝ → ℝ}
    (hγ : range γ = univ) (hj : ∀ q ∈ j₁.source, j₁ q = j (γ q.1, q.2)) {R : Set Y.Slice}
    (hR : IsEndOver Y.bundle F₁ j j₁ id R) :
    F₁.IsSolution P.toFun A ∧ ∀ x, ∀ l : Fin 3, F₁.curvature A 0 l.succ x = 0 := by
  refine hW.isSolution hA.isConnection hα (fun t y hy =>
    hA.apply_eq_headForm hα.1 hR (hW.mem_source (p := (t, y)) hy)) fun x hx l i => ?_
  by_cases hxj : x ∈ j.target
  swap
  · exact hA.curvature_of_notMem hxj l i
  obtain ⟨⟨t, y⟩, hq, rfl⟩ : ∃ q ∈ j.source, j q = x := ⟨_, j.map_target hxj, j.right_inv hxj⟩
  have hy : y ∉ K := fun hy => by
    obtain ⟨t, rfl⟩ := hγ.ge (mem_univ t)
    have h1 := hW.mem_source (p := (t, y)) (hW.subset hy)
    exact hx (hj _ h1 ▸ j₁.map_source h1)
  refine hA.curvature_apply hq ?_ l i
  filter_upwards [hW.isClosed.isOpen_compl.mem_nhds hy] with y hy l i
  exact (hα.isFlatOver hW.isClosed hW.dependsOn disjoint_compl_right).2 l i y hy

end Ends

/-- The complement of the middles of the collars. -/
private theorem isOpen_and_dense {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} (hu : IsPair u)
    {j : OpenPartialHomeomorph (ℝ × Y) Z} (hj : j.source = {q | ∀ b s, u b (0, s) ≠ q.2}) :
    IsOpen {y | ∀ b s, u b (0, s) ≠ y} ∧ Dense {y | ∀ b s, u b (0, s) ≠ y} := by
  constructor
  · have h1 := j.open_source.preimage (Continuous.prodMk_right (0 : ℝ))
    rwa [hj] at h1
  intro y
  by_cases hy : ∀ b s, u b (0, s) ≠ y
  · exact subset_closure hy
  push Not at hy
  obtain ⟨b, s, rfl⟩ := hy
  have h1 : Tendsto (fun x : ℝ => u b (x, s)) (𝓝[≠] 0) (𝓝 (u b (0, s))) :=
    (((u b).continuousAt (hu.mem_source b (0, s))).tendsto.comp
      (Continuous.prodMk_left s).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with x hx b' s' h2
  exact hx (congrArg Prod.fst (hu.apply_eq_iff.1 h2).2).symm

variable {E₅ : Type*} [NormedAddCommGroup E₅] [NormedSpace ℝ E₅] [FiniteDimensional ℝ E₅]
  [MeasurableSpace E₅] [BorelSpace E₅] {H₅ : Type*} [TopologicalSpace H₅]
  {I₅ : ModelWithCorners ℝ E₅ H₅} [I₅.Boundaryless] {M' : Type} [TopologicalSpace M']
  [MeasurableSpace M'] [BorelSpace M'] [OrbifoldSpace I₅ M'] {TM' T₂ : MetricFrame I₅ M' 4}
  {F₅ : QuaternionBundle TM'} {F₂ : QuaternionBundle T₂} {m' : Bool → ℝ × S → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {j' : OpenPartialHomeomorph (ℝ × Y') M'} {j₂ : OpenPartialHomeomorph (ℝ × Y.Slice) M'}
  {k' : OpenPartialHomeomorph (ℝ × ℝ × S) M'} {a' : OpenPartialHomeomorph (ℝ × Y') M'}
  {d' : OpenPartialHomeomorph (ℝ × Y.Slice) M'}

/-- **The static solutions** on a standard cobordism and on the cobordism back.  They have the same
limits. -/
theorem IsStandardCobordism.exists_staticSolutions [CompactSpace S] [Nonempty Y.Slice]
    (h : IsStandardCobordism G Y.bundle F' F₄ u v Ψ m j k a d)
    (h' : IsStandardCobordism G F' Y.bundle F₅ v u Ψ.symm m' j' k' a' d')
    (hm' : ∀ b, EqOnRegular (𝓘(ℝ, ℝ).prod I') (m' b) (fun p => m (if p.1 < 0 then b else !b) p)
      {p | p.1 ≠ 0})
    (h₁ : F₄.AgreesAlong F₁.toMetricBundle (.refl M))
    (h₂ : F₅.AgreesAlong F₂.toMetricBundle (.refl M'))
    {W : F₁.Ends (Sum.elim (fun _ : Unit => Y) N) (endSign Unit κ)} {P : Perturbation F₁}
    {O K : Set Y.Slice} {e : Bool → Unit ⊕ κ}
    {i : ∀ b, Y.Slice → (Sum.elim (fun _ : Unit => Y) N (e b)).Slice}
    (hW : W.HasStaticPart P.toFun Y j₁ O K e i)
    (hP : ∀ l, ∃ R, (W.toEnd l).IsSliceTermAfter P.toFun R)
    {W' : F₂.Ends (Sum.elim N fun _ : Unit => Y) (endSign κ Unit)} {P' : Perturbation F₂}
    {O' K' : Set Y.Slice} {e' : Bool → κ ⊕ Unit}
    {i' : ∀ b, Y.Slice → (Sum.elim N (fun _ : Unit => Y) (e' b)).Slice}
    (hW' : W'.HasStaticPart P'.toFun Y j₂ O' K' e' i')
    (hP' : ∀ l, ∃ R, (W'.toEnd l).IsSliceTermAfter P'.toFun R)
    {γ γ' : ℝ → ℝ} (hγ : range γ = univ) (hγ' : range γ' = univ)
    (hj : ∀ t y, j₁ (t, y) = j (γ t, y)) (hj' : ∀ t, ∀ y ∈ O', j₂ (t, y) = j' (γ' t, Ψ y))
    {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') {p : ∀ l, OpenPartialHomeomorph (N l).Slice Y'}
    (hp : ∀ l, (p l).source = univ)
    (ha : ∀ t y, t < 0 → (W.endAt (.inl ())).map (t, y) = a (t - r, y))
    (hd : ∀ l t y, 0 < t → (W.endAt (.inr l)).map (t, y) = d (t + r, p l y))
    (ha' : ∀ l t y, t < 0 → (W'.endAt (.inl l)).map (t, y) = a' (t - r', p l y))
    (hd' : ∀ t y, 0 < t → (W'.endAt (.inr ())).map (t, y) = d' (t + r', y))
    {α : Y.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hα : Y.term.IsCritical α)
    {β : S → PiLp 2 fun _ : Fin 2 => ℍ[ℝ]} (hβ : G.IsFlat β)
    (hm : ∀ b, ∃ D d, G.cylinder.IsBundleMap Y.bundle (u b) (m b) D d ∧
      ∀ p, formMap (D p) (m b p).symm (α (u b p)) + d p = headForm 2 ℍ[ℝ] (β p.2)) :
    ∃ A A' x, (F₁.theory.IsField A ∧ F₁.IsSolution P.toFun A ∧
        (∀ x, ∀ l : Fin 3, F₁.curvature A 0 l.succ x = 0) ∧ A ∈ W.withLimits x ∧
          x (.inl ()) = ⟦⟨α, hα⟩⟧) ∧
      F₂.theory.IsField A' ∧ F₂.IsSolution P'.toFun A' ∧
        (∀ x, ∀ l : Fin 3, F₂.curvature A' 0 l.succ x = 0) ∧
          A' ∈ W'.withLimits (Sum.rec (fun l => x (.inr l)) fun _ => x (.inl ())) := by
  obtain ⟨A, hA⟩ := h.exists_staticConnection h₁ hα.1 hβ hm
  obtain ⟨i₂, A', hi, hij, hA'⟩ := h.exists_staticConnection_reverse h' hm' h₂ hα.1 hβ hm
  have hN := h.isCobordism.source_left
  obtain ⟨hu, hu'⟩ := isOpen_and_dense h.isPair hN
  obtain ⟨hv, hv'⟩ := isOpen_and_dense h'.isPair h'.isCobordism.source_left
  have hvu (b) (s) : v b (0, s) = Ψ (u b (0, s)) := (h.apply_of_nonpos b 0 s le_rfl).symm
  have hΨ (y : Y') (hy : ∀ b s, v b (0, s) ≠ y) (b s) : u b (0, s) ≠ Ψ.symm y := fun h3 =>
    hy b s ((hvu b s).trans (Ψ.eq_symm_apply.1 h3))
  have hΨ' (y) (hy : ∀ b s, u b (0, s) ≠ y) (b s) : v b (0, s) ≠ Ψ y := fun h3 =>
    hy b s (Ψ.injective ((hvu b s).symm.trans h3))
  have hs (t : ℝ) {y : Y.Slice} (hy : ∀ b s, u b (0, s) ≠ y) : (t, y) ∈ i₂.source := hi.ge hy
  -- the ends of the two cobordisms
  have hp' (l : κ) : IsOpen {x | ∀ b s, v b (0, s) ≠ p l x} ∧
      Dense {x | ∀ b s, v b (0, s) ≠ p l x} := by
    have h3 := (p l).isOpenEmbedding (hp l)
    exact ⟨hv.preimage h3.continuous, hv'.preimage h3.isOpenMap⟩
  have ei : IsEndOver Y.bundle F₁ j (W.endAt (.inl ())).map id {y | ∀ b s, u b (0, s) ≠ y} :=
    ⟨(W.endAt (.inl ())).isIdentification, hu, hu', fun {q} hq hqu => ⟨q.1 - r - 1, hN.ge hqu, by
      have h4 : 0 < -1 * q.1 := ((W.endAt (.inl ())).mem_source_map q).1 hq
      exact (ha q.1 q.2 (by linarith)).trans (h.incoming_apply (by linarith) hqu)⟩⟩
  have eo (l : κ) : IsEndOver (N l).bundle F₁ j (W.endAt (.inr l)).map (fun x => Ψ.symm (p l x))
      {x | ∀ b s, v b (0, s) ≠ p l x} :=
    ⟨(W.endAt (.inr l)).isIdentification, (hp' l).1, (hp' l).2, fun {q} hq hqv =>
      ⟨q.1 + r + 1, hN.ge (hΨ _ hqv), by
        have h4 : 0 < 1 * q.1 := ((W.endAt (.inr l)).mem_source_map q).1 hq
        refine (hd l q.1 q.2 (by linarith)).trans ?_
        rw [← h.outgoing_apply (by linarith) (hΨ _ hqv), Ψ.apply_symm_apply]⟩⟩
  have ei' (l : κ) : IsEndOver (N l).bundle F₂ i₂ (W'.endAt (.inl l)).map (fun x => Ψ.symm (p l x))
      {x | ∀ b s, v b (0, s) ≠ p l x} :=
    ⟨(W'.endAt (.inl l)).isIdentification, (hp' l).1, (hp' l).2, fun {q} hq hqv =>
      ⟨q.1 - r' - 1, hs _ (hΨ _ hqv), by
        have h4 : 0 < -1 * q.1 := ((W'.endAt (.inl l)).mem_source_map q).1 hq
        refine (ha' l q.1 q.2 (by linarith)).trans ?_
        rw [h'.incoming_apply (by linarith) hqv, hij, Ψ.apply_symm_apply]⟩⟩
  have eo' : IsEndOver Y.bundle F₂ i₂ (W'.endAt (.inr ())).map id {y | ∀ b s, u b (0, s) ≠ y} :=
    ⟨(W'.endAt (.inr ())).isIdentification, hu, hu', fun {q} hq hqu =>
      ⟨q.1 + r' + 1, hs _ hqu, by
        have h4 : 0 < 1 * q.1 := ((W'.endAt (.inr ())).mem_source_map q).1 hq
        refine (hd' q.1 q.2 (by linarith)).trans ?_
        have h5 := h'.outgoing_apply (t := q.1 + r') (by linarith) (hΨ' _ hqu)
        rw [Ψ.symm_apply_apply] at h5
        exact h5.trans (hij (q.1 + r' + 1, q.2)).symm⟩⟩
  obtain ⟨h3, h4⟩ := hA.isSolution hα hW hγ (fun q _ => hj q.1 q.2) ⟨hW.isIdentification, hu, hu',
    fun {q} _ hq => ⟨γ q.1, hN.ge hq, hj q.1 q.2⟩⟩
  have hj₂ (q) (hq : q ∈ j₂.source) : j₂ q = i₂ (γ' q.1, q.2) :=
    (hj' q.1 q.2 (hW'.source_eq.le hq).2).trans (hij (γ' q.1, q.2)).symm
  obtain ⟨h3', h4'⟩ := hA'.isSolution hα hW' hγ' hj₂ ⟨hW'.isIdentification, hu, hu',
    fun {q} hq hqu => ⟨γ' q.1, hs _ hqu, hj₂ q hq⟩⟩
  have hm₁ {k t y} (ht : 1 / 4 ≤ endSign Unit κ k * t) : (t, y) ∈ (W.endAt k).map.source :=
    ((W.endAt k).mem_source_map (t, y)).2 (lt_of_lt_of_le (by norm_num) ht)
  have hm₂ {k t y} (ht : 1 / 4 ≤ endSign κ Unit k * t) : (t, y) ∈ (W'.endAt k).map.source :=
    ((W'.endAt k).mem_source_map (t, y)).2 (lt_of_lt_of_le (by norm_num) ht)
  obtain ⟨h5, B, hB, h6⟩ := QuaternionBundle.Ends.exists_isCritical_mem_withLimits hP h3 h4 (by
    rintro (_ | l) t y ht
    exacts [hA.apply_zero ei (hm₁ ht), hA.apply_zero (eo l) (hm₁ ht)])
  obtain ⟨h5', B', hB', h6'⟩ :=
    QuaternionBundle.Ends.exists_isCritical_mem_withLimits hP' h3' h4' (by
      rintro (l | _) t y ht
      exacts [hA'.apply_zero (ei' l) (hm₂ ht), hA'.apply_zero eo' (hm₂ ht)])
  have hε (k) : 1 / 4 < endSign Unit κ k * endSign Unit κ k := by
    rw [W.sign_mul_self]
    norm_num
  have hε' (k) : 1 / 4 < endSign κ Unit k * endSign κ Unit k := by
    rw [W'.sign_mul_self]
    norm_num
  refine ⟨A, A', _, ⟨h5, h3, h4, h6, ?_⟩, h5', h3', h4', ?_⟩
  · refine congrArg _ (Subtype.ext (funext fun y => ?_))
    have h8 := (hB (.inl ()) _ y (hε _)).symm.trans
      (hA.apply_eq_headForm hα.1 ei (hm₁ (hε (.inl ())).le))
    exact PiLp.ext fun i => congrArg (fun a : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] => a i.succ) h8
  · refine (congrArg (A' ∈ W'.withLimits ·) (funext ?_)).mpr h6'
    rintro (l | _)
    · exact congrArg _ (Subtype.ext (hA.eq_of_ends (eo l) (fun _ => hm₁ (hε (.inr l)).le) hA'
        (ei' l) (fun _ => hm₂ (hε' (.inl l)).le) (B (.inr l)).2.1 (B' (.inl l)).2.1
        (hB (.inr l) _ · (hε _)) (hB' (.inl l) _ · (hε' _))))
    · exact congrArg _ (Subtype.ext (hA.eq_of_ends ei (fun _ => hm₁ (hε (.inl ())).le) hA'
        eo' (fun _ => hm₂ (hε' (.inr ())).le) (B (.inl ())).2.1 (B' (.inr ())).2.1
        (hB (.inl ()) _ · (hε _)) (hB' (.inr ()) _ · (hε' _))))

end FurtherProofs.Orbifold.Join
