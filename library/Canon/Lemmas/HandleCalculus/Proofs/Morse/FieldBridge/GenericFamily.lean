/-
A family between the two fields of an ordered pair with finitely many transverse connections.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.FamilyChange
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.PushedConnection
import Canon.Lemmas.HandleCalculus.Proofs.Morse.GeneralPosition.Avoidance
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Rechart.Segment

/-!
# A generic family of an ordered pair

The segment between the two fields of an ordered pair is changed by pushing the stable sets of
the centres by rising value.  Each push is a small regular value of the invariant of the orbits
out of the lower centres, missed at the times already used.  So finitely many members have
connections, each of these into one centre only, all transverse, and the ends move by steps
between generic fields.

## Main definitions

* `HandleCalculus.Cerf.IsGenericInto W ψ c S`: the connections into the centres in `S` are
  generic.

## Main results

* `HandleCalculus.Cerf.IsOrderedFamily.exists_push_generic`: one push;
* `HandleCalculus.Cerf.exists_generic_family`: the family of an ordered pair.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

open GeneralPosition Rechart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {m : ℕ}

/-- The members at the ends have no connection, the parameters with a connection into a centre in
`S` are finitely many, each has connections into one centre of `S` only, and these are
transverse. -/
structure IsGenericInto (ψ : ℝ → ℝ → M → M) (c : Fin m → ℂ × ℂ → M) (S : Finset (Fin m)) :
    Prop where
  /-- No connection at the start. -/
  no_zero : ∀ l k v, ¬IsConnection (ψ 0) (c l) (c k) v
  /-- No connection at the end. -/
  no_one : ∀ l k v, ¬IsConnection (ψ 1) (c l) (c k) v
  /-- Finitely many parameters. -/
  finite : {u ∈ Icc (0 : ℝ) 1 | ∃ l, ∃ k ∈ S, ∃ v, IsConnection (ψ u) (c l) (c k) v}.Finite
  /-- One end at each parameter. -/
  one_end : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l k v l' k' v', k ∈ S → k' ∈ S →
    IsConnection (ψ u) (c l) (c k) v → IsConnection (ψ u) (c l') (c k') v' → k = k'
  /-- All transverse. -/
  transverse : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l, ∀ k ∈ S, ∀ θ,
    IsConnection (ψ u) (c l) (c k) (Circle.exp θ : ℂ) →
      IsTransverseConnection ψ (c l) (c k) (u, θ)

variable [T2Space M] [CompactSpace M] {g : M → ℝ} {a b : ℝ}

/-- One push makes the connections into the next centre generic. -/
theorem IsOrderedFamily.exists_push_generic {W : ℝ → M → EuclideanSpace ℝ (Fin 4)}
    {ψ : ℝ → ℝ → M → M} {c : Fin m → ℂ × ℂ → M} (F : IsOrderedFamily g a b W ψ c)
    {S : Finset (Fin m)} (G : IsGenericInto ψ c S) {k₀ : Fin m}
    (hS : ∀ k ∈ S, g (c k 0) < g (c k₀ 0))
    (hbelow : ∀ k, g (c k 0) < g (c k₀ 0) → k ∈ S)
    {e : Fin m → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))} {ρ : Fin m → ℝ}
    (hρ : ∀ k, 0 < ρ k) (hρt : ∀ k, coordBox (ρ k) ⊆ (e k).target)
    (hck : ∀ k q, c k q = (e k).symm (boxCoords ((ρ k / 2) • q)))
    (hce : ∀ u k, IsLinearChart (W u) (c k 0) 2 (e k))
    {e₀ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))} {r : ℝ} (hr : 0 < r)
    (hrt : coordBox r ⊆ e₀.target) (he₀ : ∀ q, e₀.symm q = (e k₀).symm q)
    (hc₀ : ∀ u, IsLinearChart (W u) (c k₀ 0) 2 e₀) {h₀ : ℝ}
    (hlow : ∀ k, g (c k 0) < g (c k₀ 0) → g (c k 0) < h₀ ∧ ∀ v, ‖v‖ = 1 → g (c k (0, v)) < h₀)
    {η : ℝ} (hη : 0 < η) {K : Set M} (hK : IsClosed K) (hKm : ∀ x ∈ K, h₀ < g x)
    (hKs : K ⊆ e₀.source) (hbK : c k₀ 0 ∉ K) (hKe : ∀ k, Disjoint (e k).source K)
    {Q : Offset →ₗ[ℝ] M → EuclideanSpace ℝ (Fin 4)}
    (hQ : ∀ β, ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      fun x => (⟨x, Q β x⟩ : TangentBundle (𝓡 4) M))
    (hQ0 : ∀ β, ∀ x ∉ K, Q β x = 0)
    (hpush : ∀ β, ‖β‖ < η →
      (∀ Z, IsPseudoGradient g Z → IsLinearChart Z (c k₀ 0) 2 e₀ →
        IsPseudoGradient g fun x => Z x + Q β x) ∧
      (∀ (Z Z' : M → EuclideanSpace ℝ (Fin 4)) (φ : ℝ → M → M), IsLinearChart Z (c k₀ 0) 2 e₀ →
        ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x, Z' x⟩ : TangentBundle (𝓡 4) M)) →
        IsFlowOf φ Z' → (∀ z ∈ e₀.source, Z' z = Z z + Q β z) →
        ∀ x, x ≠ c k₀ 0 → Tendsto (fun t => φ t x) atTop (𝓝 (c k₀ 0)) →
          ∃ T y, y ∈ coordBox (r / 2) ∧ ‖stablePart 2 y‖ = r / 4 ∧
            coordProj _ (tubeInvariant 2 y) = β ∧ φ T x = e₀.symm y ∧ g (e₀.symm y) < h₀) ∧
      ∃ T₀, ∀ T ≥ T₀, ∀ y₀, ‖stablePart 2 y₀‖ = r / 4 →
        coordProj _ (tubeInvariant 2 y₀) = β →
        ∀ᶠ y in 𝓝 y₀, ∀ (Z Z' : M → EuclideanSpace ℝ (Fin 4)) (φ : ℝ → M → M),
          IsLinearChart Z (c k₀ 0) 2 e₀ →
          ContMDiff (𝓡 4) (𝓡 4).tangent ∞ (fun x => (⟨x, Z' x⟩ : TangentBundle (𝓡 4) M)) →
          IsFlowOf φ Z' → (∀ z ∈ e₀.source, Z' z = Z z + Q β z) →
          ∃ y' ∈ coordBox r, φ T (e₀.symm y) = e₀.symm y' ∧
            stablePart 2 y' = Real.exp (-T) • stablePart 2 y ∧
            tubeInvariant 2 y' = tubeInvariant 2 y - coordIncl _ β) :
    ∃ (R : M → EuclideanSpace ℝ (Fin 4)) (ψ' : ℝ → ℝ → M → M), (∀ x ∉ K, R x = 0) ∧
      IsOrderedFamily g a b (fun u x => W u x + R x) ψ' c ∧
      IsGenericInto ψ' c (insert k₀ S) ∧
      IsFieldStep (W 0) (fun x => W 0 x + R x) ∧ IsFieldStep (W 1) (fun x => W 1 x + R x) := by
  have hKc : ∀ p, IsCriticalPoint (𝓡 4) g p → p ∉ K := fun p hp hpK => hbK <|
    (hc₀ 0).eq_zero_iff (hKs hpK) |>.1 ((F.pseudo 0).eq_zero p hp) ▸ hpK
  have hpg : ∀ u β, ‖β‖ < η → IsPseudoGradient g fun x => W u x + Q β x := fun u β hβ =>
    (hpush β hβ).1 _ (F.pseudo u) (hc₀ u)
  have hsmall₀ := F.eventually_isFieldStep_add hρ hρt hck hce hK hKe hKc hQ hQ0 hη
    (u₀ := 0) (hpg 0) G.no_zero
  have hsmall₁ := F.eventually_isFieldStep_add hρ hρt hck hce hK hKe hKc hQ hQ0 hη
    (u₀ := 1) (hpg 1) G.no_one
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 (hsmall₀.and hsmall₁)
  set U := {u ∈ Icc (0 : ℝ) 1 | ∃ l, ∃ k ∈ S, ∃ v, IsConnection (ψ u) (c l) (c k) v}
  obtain ⟨β, hβ, hreg⟩ := exists_regular_offset
    (fun i : Fin m × ℚ => connectionValue ψ (c i.1) e₀ i.2) G.finite.countable
    (lt_min hη hδ)
  have hβη := hβ.trans_le (min_le_left _ _)
  obtain ⟨⟨hs₀, hn₀⟩, hs₁, hn₁⟩ := hδs (y := β) (by
    rw [dist_zero_right]; exact hβ.trans_le (min_le_right _ _))
  obtain ⟨ψ', F'⟩ := F.exists_add hρ hρt hck hce hK hKe hKc contDiff_id
    (isSmoothFieldFamily_const (P := ℝ) (hQ β)) (fun _ => hQ0 β) (fun u => hpg u β hβη)
  change IsOrderedFamily g a b (fun u x => W u x + Q β x) ψ' c at F'
  refine ⟨Q β, ψ', hQ0 β, F', ?_, hs₀, hs₁⟩
  have hW : ∀ u x, g x ≤ h₀ → W u x + Q β x = W u x := fun u x hx => by
    rw [hQ0 β x fun h => (hKm x h).not_ge hx, add_zero]
  have hlower : ∀ {u l k v}, k ∈ S → IsConnection (ψ' u) (c l) (c k) v →
      IsConnection (ψ u) (c l) (c k) v := fun {u l k v} hk h =>
    F'.isConnection_of_low F (fun u x hx => (hW u x hx).symm) (hlow k (hS k hk)).1 h
  have hnew : ∀ {u l v}, u ∈ Icc (0 : ℝ) 1 → IsConnection (ψ' u) (c l) (c k₀) v →
      u ∉ U ∧ ∀ θ, v = (Circle.exp θ : ℂ) → IsTransverseConnection ψ' (c l) (c k₀) (u, θ) := by
    intro u l v hu h
    have key : ∀ θ, v = (Circle.exp θ : ℂ) →
        u ∉ U ∧ IsTransverseConnection ψ' (c l) (c k₀) (u, θ) := by
      rintro θ rfl
      obtain ⟨T₀, hT₀⟩ := (hpush β hβη).2.2
      obtain ⟨τ, hd, hval, htr⟩ := F.exists_pushed_value F' hr hrt (hρ k₀)
        (fun q => (hck k₀ q).trans (he₀ _).symm) hc₀ hW
        (fun u x hx hlim => (hpush β hβη).2.1 _ _ _ (hc₀ u) (F'.pseudo u).contMDiff_field
          (F'.isFlow u) (fun z _ => rfl) x hx hlim)
        ⟨T₀, fun T hT y₀ h1 h2 => (hT₀ T hT y₀ h1 h2).mono fun y hy u =>
          hy _ _ _ (hc₀ u) (F'.pseudo u).contMDiff_field (F'.isFlow u) fun z _ => rfl⟩
        ((hlow l (F'.lt_of_isConnection h)).2 _ (Circle.norm_coe _)) h
      obtain ⟨hbij, hu'⟩ := hreg (l, τ) (u, θ) hd hval
      exact ⟨hu', htr hbij⟩
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective ⟨v, mem_sphere_zero_iff_norm.2 h.1⟩
    exact ⟨(key θ (congrArg Subtype.val hθ).symm).1, fun θ hθ => (key θ hθ).2⟩
  refine ⟨hn₀ _ (F'.isFlow 0), hn₁ _ (F'.isFlow 1), ?_, ?_, ?_⟩
  · refine (G.finite.union (F'.finite_connections_into (k := k₀) ?_ ?_)).subset ?_
    · intro u hu l v h l' k' v' h' hle
      by_contra hne
      have hlt := hle.lt_of_ne fun e => hne (F'.eq_of_value e)
      exact (hnew hu h).1 ⟨hu, l', k', hbelow k' hlt, v', hlower (hbelow k' hlt) h'⟩
    · exact fun u hu l θ h => (hnew hu h).2 θ rfl
    · rintro u ⟨hu, l, k, hk, v, h⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact .inr ⟨hu, l, v, h⟩
      · exact .inl ⟨hu, l, k, hk, v, hlower hk h⟩
  · intro u hu l k v l' k' v' hk hk' h h'
    rcases Finset.mem_insert.1 hk with rfl | hkS <;>
      rcases Finset.mem_insert.1 hk' with rfl | hkS'
    · rfl
    · exact absurd ⟨hu, l', k', hkS', v', hlower hkS' h'⟩ (hnew hu h).1
    · exact absurd ⟨hu, l, k, hkS, v, hlower hkS h⟩ (hnew hu h').1
    · exact G.one_end u hu l k v l' k' v' hkS hkS' (hlower hkS h) (hlower hkS' h')
  · intro u hu l k hk θ h
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact (hnew hu h).2 θ rfl
    · exact F.isTransverseConnection_of_low F' hW (hlow k (hS k hk)).1 (hlower hk h)
        (G.transverse u hu l k hk θ (hlower hk h))

/-- **A generic family.**  The two fields of an ordered pair with nodes are joined by steps to
the ends of a family with finitely many members with connections, none of them at an end, each
with connections into one centre only, all transverse. -/
theorem exists_generic_family {h : M → ℝ} {X Y : M → EuclideanSpace ℝ (Fin 4)}
    (H : IsOrderedPair h a b X Y) {φ φ' : ℝ → M → M} {N N' : Node M}
    (hN : IsFieldNode X φ N) (hN' : IsFieldNode Y φ' N') :
    ∃ (m : ℕ) (W : ℝ → M → EuclideanSpace ℝ (Fin 4)) (ψ : ℝ → ℝ → M → M)
      (c : Fin m → ℂ × ℂ → M), IsOrderedFamily h a b W ψ c ∧
      {u | u ∈ Icc (0 : ℝ) 1 ∧ ∃ l k v, IsConnection (ψ u) (c l) (c k) v}.Finite ∧
      (∀ l k v, ¬IsConnection (ψ 0) (c l) (c k) v) ∧
      (∀ l k v, ¬IsConnection (ψ 1) (c l) (c k) v) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ l k v l' k' v', IsConnection (ψ u) (c l) (c k) v →
        IsConnection (ψ u) (c l') (c k') v' → k = k') ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ l k θ, IsConnection (ψ u) (c l) (c k) (Circle.exp θ : ℂ) →
        IsTransverseConnection ψ (c l) (c k) (u, θ)) ∧
      Relation.EqvGen IsFieldStep X (W 0) ∧ Relation.EqvGen IsFieldStep (W 1) Y := by
  classical
  obtain ⟨i, hi, hv⟩ := H.exists_index
  have : Finite {p // IsCriticalPoint (𝓡 4) h p} :=
    H.isMorse.finite_setOf_isCriticalPoint.to_subtype
  obtain ⟨m, ⟨E⟩⟩ := Finite.exists_equiv_fin {p : {p // IsCriticalPoint (𝓡 4) h p} // i p = 2}
  set q : Fin m → M := fun k => (E.symm k).1.1
  have hqv : Injective fun k => h (q k) := fun k k' hkk =>
    E.symm.injective (Subtype.ext (hv.injective hkk))
  have hqc : ∀ k, IsCriticalPoint (𝓡 4) h (q k) := fun k => (E.symm k).1.2
  obtain ⟨O, hO, hdO⟩ := H.isMorse.finite_setOf_isCriticalPoint.t2_separation
  have hlin : ∀ k, ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4)),
      (∀ x ∈ e.source, Y x = X x) ∧ e.source ⊆ O (q k) ∧ IsLinearChart X (q k) 2 e := fun k => by
    have h2 : IsLinearZero X (q k) 2 := (E.symm k).2 ▸ hi (E.symm k).1
    obtain ⟨e, he⟩ := h2.exists_chart
    obtain ⟨S, hS, hSo, hSq⟩ := _root_.eventually_nhds_iff.1 (H.eventuallyEq _ (hqc k))
    have hopen := hSo.inter (hO (q k)).2
    refine ⟨e.restr (S ∩ O (q k)), fun x hx => ?_, ?_,
      he.congr hopen ⟨hSq, (hO (q k)).1⟩ fun x _ => rfl⟩
    · rw [e.restr_source' _ hopen] at hx
      exact hS x hx.2.1
    · rw [e.restr_source' _ hopen]
      exact inter_subset_right.trans inter_subset_right
  choose e hYX heO hce using hlin
  have hdis : ∀ k k', k ≠ k' → Disjoint (e k).source (e k').source := fun k k' hne =>
    (hdO (hqc k) (hqc k') fun hq => hne (hqv (congrArg h hq))).mono (heO k) (heO k')
  choose r hr hrt using fun k => exists_coordBox_subset
    ((e k).open_target.mem_nhds ((hce k).map_center ▸ (e k).map_source (hce k).mem_source))
  have hh : ∀ k, ∃ t, t < h (q k) ∧ (∀ k', h (q k') < h (q k) → h (q k') < t) ∧
      ∀ y, unstablePart 2 y = 0 → ‖y‖ = r k / 4 → h ((e k).symm y) < t := fun k => by
    have h1 : ∀ᶠ t in 𝓝[<] h (q k), ∀ k', h (q k') < h (q k) → h (q k') < t :=
      eventually_all.2 fun k' => by
        by_cases hlt : h (q k') < h (q k)
        · have h1 : ∀ᶠ t in 𝓝[<] h (q k), h (q k') < t :=
            mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt)
          exact h1.mono fun t ht _ => ht
        · exact Eventually.of_forall fun t hl => absurd hl hlt
    exact (eventually_mem_nhdsWithin.and (h1.and
      (eventually_sphere_lt H.isMorse.1 H.left (exists_isFlowOf H.left.contMDiff_field).choose_spec
        (hce k) (hr k) (hrt k)))).exists
  choose h₀ hh₀ hlow₀ hsph using hh
  choose η hη K hKc hKs hbK hKm Q hQ hQ0 hpush using fun k =>
    exists_stableSet_push H.isMorse.1 (hce k) (hr k) (hrt k) (hsph k) (hh₀ k)
      (G := fun _ : Unit => h) (fun _ => H.isMorse.1) (fun _ => ⟨X, H.left, hce k⟩)
  set D : Set M := ⋃ k, K k
  have hD : IsClosed D := isClosed_iUnion_of_finite fun k => (hKc k).isClosed
  have hqD : ∀ k, q k ∉ D := fun k hk => by
    obtain ⟨k', hk'⟩ := mem_iUnion.1 hk
    have := ((hce k').eq_zero_iff (hKs k' hk')).1 (H.left.eq_zero _ (hqc k))
    rw [this] at hk'
    exact hbK k' hk'
  set A : Fin m → Set M := fun k =>
    Dᶜ ∩ {x | ∀ k', h (q k) < h (q k') → h x < h₀ k'}
  have hA : ∀ k, IsOpen (A k) := fun k => by
    refine hD.isOpen_compl.inter ?_
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun k' => isOpen_iInter_of_finite fun _ =>
      isOpen_lt H.isMorse.1.continuous continuous_const
  have hqA : ∀ k, q k ∈ A k := fun k => ⟨hqD k, fun k' hlt => hlow₀ k' k hlt⟩
  set e' : Fin m → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4)) := fun k => (e k).restr (A k)
  have hsub : ∀ k, (e' k).source ⊆ (e k).source := fun k => by
    rw [(e k).restr_source' _ (hA k)]; exact inter_subset_left
  have hsubA : ∀ k, (e' k).source ⊆ A k := fun k => by
    rw [(e k).restr_source' _ (hA k)]; exact inter_subset_right
  have hce' : ∀ {Z : M → EuclideanSpace ℝ (Fin 4)} k, IsLinearChart Z (q k) 2 (e k) →
      IsLinearChart Z (q k) 2 (e' k) := fun {Z} k hZ =>
    hZ.congr (hA k) (hqA k) fun x _ => rfl
  choose ρ hρ hρt using fun k => exists_coordBox_subset
    ((e' k).open_target.mem_nhds ((hce' k (hce k)).map_center ▸
      (e' k).map_source (hce' k (hce k)).mem_source))
  set c : Fin m → ℂ × ℂ → M := fun k z => (e' k).symm (boxCoords ((ρ k / 2) • z))
  have hc0 : ∀ k, c k 0 = q k := fun k => by
    simp only [c, smul_zero, map_zero]
    rw [← (hce' k (hce k)).map_center, (e' k).left_inv (hce' k (hce k)).mem_source]
  have hcs : ∀ k z, z ∈ boxDomain → c k z ∈ (e' k).source := fun k z hz =>
    (e' k).map_target (hρt k (boxCoords_smul_mem_coordBox (hρ k).le hz))
  -- the segment
  set σ := Real.smoothTransition
  set V : ℝ → M → EuclideanSpace ℝ (Fin 4) := fun u x => (1 - σ u) • X x + σ u • Y x
  have hV : IsSmoothFieldFamily V := (isSmoothFieldFamily_segment H.left.contMDiff_field
    H.right.contMDiff_field).comp Real.smoothTransition.contDiff
  have hVpg : ∀ u, IsPseudoGradient h (V u) := fun u =>
    H.left.convexComb H.right (Real.smoothTransition.nonneg u) (Real.smoothTransition.le_one u)
  have hVX : ∀ p, IsCriticalPoint (𝓡 4) h p → ∀ᶠ x in 𝓝 p, ∀ u, V u x = X x := fun p hp =>
    (H.eventuallyEq p hp).mono fun x hx u => by
      show (1 - σ u) • X x + σ u • Y x = X x
      rw [hx]
      module
  have hVe : ∀ u k, IsLinearChart (V u) (q k) 2 (e k) := fun u k =>
    isLinearChart_of_eqOn (hce k) fun x hx => by
      show (1 - σ u) • X x + σ u • Y x = X x
      rw [hYX k x hx]
      module
  choose ψ₀ hψ₀ using fun u => exists_isFlowOf (hVpg u).contMDiff_field
  have hcentre : ∀ p, IsLinearZero (V 0) p 2 ↔ ∃ k, c k 0 = p := fun p => by
    refine ⟨fun hp => ?_, ?_⟩
    · have hpc := (hVpg 0).eq_zero_iff.1 hp.field_eq_zero
      have h2 := (hi ⟨p, hpc⟩).unique (hp.congr ((hVX p hpc).mono fun x hx => (hx 0).symm))
      exact ⟨E ⟨⟨p, hpc⟩, h2⟩, by rw [hc0]; simp [q]⟩
    · rintro ⟨k, rfl⟩
      rw [hc0]
      exact IsLinearZero.congr ((E.symm k).2 ▸ hi (E.symm k).1)
        ((hVX _ (hqc k)).mono fun x hx => hx 0)
  have F₀ : IsOrderedFamily h a b V ψ₀ c :=
    ⟨H.isMorse, hV, hψ₀, hVpg,
      ⟨i, fun u p => (hi p).congr ((hVX p.1 p.2).mono fun x hx => hx u), hv⟩,
      fun p hp => (hVX p hp).mono fun x hx u => (hx u).trans (hx 0).symm,
      fun u k => isFlowBox_chart (hVpg u).contMDiff_field (hψ₀ u) (hce' k (hVe u k)) (hρ k) (hρt k),
      fun k k' hne => ((hdis k k' hne).mono (hsub k) (hsub k')).mono
        (image_subset_iff.2 (hcs k)) (image_subset_iff.2 (hcs k')),
      hcentre⟩
  have hends : ∀ (u : ℝ) (Z : M → EuclideanSpace ℝ (Fin 4)) (ρ' : ℝ → M → M) (P : Node M),
      V u = Z → IsFieldNode Z ρ' P → ∀ l k v, ¬IsConnection (ψ₀ u) (c l) (c k) v := by
    rintro u Z ρ' P rfl hP l k v ⟨hv', hlim⟩
    have hfl : ψ₀ u = ρ' := by
      funext t x
      exact hP.isFlow.eq_of_forall_eq (hψ₀ u) (hVpg u).contMDiff_field (fun s => rfl) t
    rw [hfl] at hlim
    have hx := hP.noConnection (c l (0, v)) (c l 0) (c k 0) 2 ((F₀.centre' u _).2 ⟨l, rfl⟩) le_rfl
      ((F₀.centre' u _).2 ⟨k, rfl⟩)
      (hfl ▸ (F₀.isFlowBox u l).tendsto_snd (hv'.trans_lt one_lt_two)) hlim
    exact F₀.not_critical_snd l hv' (hx ▸ F₀.critical k)
  have hV0 : V 0 = X := funext fun x => by simp [V, σ, Real.smoothTransition.zero]
  have hV1 : V 1 = Y := funext fun x => by simp [V, σ, Real.smoothTransition.one]
  -- the pushes by rising value
  suffices hind : ∀ S : Finset (Fin m), (∀ k ∈ S, ∀ k', h (q k') < h (q k) → k' ∈ S) →
      ∃ W ψ, IsOrderedFamily h a b W ψ c ∧ IsGenericInto ψ c S ∧
        (∀ u k, IsLinearChart (W u) (q k) 2 (e' k)) ∧
        (∀ u, ∀ k ∉ S, IsLinearChart (W u) (q k) 2 (e k)) ∧
        Relation.EqvGen IsFieldStep X (W 0) ∧ Relation.EqvGen IsFieldStep (W 1) Y by
    obtain ⟨W, ψ, F, G, -, -, h1, h2⟩ := hind Finset.univ fun _ _ k' _ => Finset.mem_univ k'
    exact ⟨m, W, ψ, c, F,
      G.finite.subset fun u ⟨hu, l, k, v, hk⟩ => ⟨hu, l, k, Finset.mem_univ k, v, hk⟩,
      G.no_zero, G.no_one,
      fun u hu l k v l' k' v' => G.one_end u hu l k v l' k' v' (Finset.mem_univ k)
        (Finset.mem_univ k'),
      fun u hu l k θ => G.transverse u hu l k (Finset.mem_univ k) θ, h1, h2⟩
  intro S
  induction S using Finset.induction_on_max_value (fun k => h (q k)) with
  | empty =>
    intro _
    exact ⟨V, ψ₀, F₀, ⟨hends 0 X φ N hV0 hN, hends 1 Y φ' N' hV1 hN', by simp,
      fun u _ l k v l' k' v' hk => absurd hk (Finset.notMem_empty k),
      fun u _ l k hk => absurd hk (Finset.notMem_empty k)⟩,
      fun u k => hce' k (hVe u k), fun u k _ => hVe u k, hV0.symm ▸ .refl _, hV1.symm ▸ .refl _⟩
  | insert k₀ S hk₀ hle ih =>
    intro hdown
    have hlt : ∀ k ∈ S, h (q k) < h (q k₀) := fun k hk =>
      (hle k hk).lt_of_ne fun he => hk₀ (hqv he ▸ hk)
    have hbelow : ∀ k, h (q k) < h (q k₀) → k ∈ S := fun k hk =>
      (Finset.mem_insert.1 (hdown k₀ (Finset.mem_insert_self _ _) k hk)).resolve_left
        fun he => (he ▸ hk).false
    obtain ⟨W, ψ, F, G, hW', hWe, h1, h2⟩ := ih fun k hk k' hk' => hbelow k' (hk'.trans (hlt k hk))
    have hKe : ∀ k, Disjoint (e' k).source (K k₀) := fun k => Set.disjoint_left.2 fun x hx hxK =>
      (hsubA k hx).1 (mem_iUnion.2 ⟨k₀, hxK⟩)
    obtain ⟨R, ψ', hR, F', G', hs₀, hs₁⟩ := F.exists_push_generic G (k₀ := k₀)
      (by simpa [hc0] using hlt) (by simpa [hc0] using hbelow) hρ hρt (fun k z => rfl)
      (fun u k => (hc0 k).symm ▸ hW' u k) (e₀ := e k₀) (hr k₀) (hrt k₀) (fun z => rfl)
      (fun u => (hc0 k₀).symm ▸ hWe u k₀ hk₀) (h₀ := h₀ k₀)
      (fun k hk => by
        rw [hc0, hc0] at hk
        refine ⟨by rw [hc0]; exact hlow₀ k₀ k hk, fun v hv' => ?_⟩
        exact (hsubA k (hcs k (0, v) ⟨by simp, hv'.trans_lt one_lt_two⟩)).2 k₀ hk)
      (hη k₀) (hKc k₀).isClosed (hKm k₀) (hKs k₀) (by rw [hc0]; exact hbK k₀) hKe
      (hQ k₀) (hQ0 k₀) (fun β hβ => by
        rw [hc0]
        exact ⟨(hpush k₀ β hβ).1 (), (hpush k₀ β hβ).2⟩)
    refine ⟨_, ψ', F', G', fun u k => isLinearChart_of_eqOn (hW' u k) fun x hx => ?_,
      fun u k hk => isLinearChart_of_eqOn (hWe u k fun hkS => hk (Finset.mem_insert_of_mem hkS))
        fun x hx => ?_, .trans _ _ _ h1 (.rel _ _ hs₀), .trans _ _ _ (.symm _ _ (.rel _ _ hs₁)) h2⟩
    · show W u x + R x = W u x
      rw [hR x ((hKe k).notMem_of_mem_left hx), add_zero]
    · show W u x + R x = W u x
      have hne : k ≠ k₀ := fun he => hk (he ▸ Finset.mem_insert_self _ _)
      rw [hR x fun hxK => (hdis k k₀ hne).notMem_of_mem_left hx (hKs k₀ hxK), add_zero]

end HandleCalculus.Cerf

end
