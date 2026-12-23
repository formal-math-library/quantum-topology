/-
Isomorphic parts of four-orbifolds, and parts which are cut along slices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Cut

/-!
# Parts of four-orbifolds

An isomorphism of four-orbifolds with bundles which carries a part to a part, and ends to ends, is
an isomorphism of the bordisms.  If a part is cut along the middles of necks, then its bordism is a
composite.

## Main results

* `FurtherProofs.Orbifold.Bordism.IsEmbedded.isFragment`: the ends of the part.
* `FurtherProofs.Orbifold.Bordism.IsEmbedded.isIsomorphism`: isomorphic parts.
* `FurtherProofs.Orbifold.Bordism.IsEmbedded.isComposite_of_subset`: parts of a part.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

namespace FurtherProofs.Orbifold

open InstantonKnot.Join OrbifoldSpace SliceType

variable {𝒮 : Type*} [SliceType 𝒮] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

section

variable {ι κ : Type} {N : ι → 𝒮} {N' : κ → 𝒮} {U : Set M}
  {e : ∀ i, OpenPartialHomeomorph (ℝ × (datum (N i)).Slice) M}
  {e' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (N' k)).Slice) M}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type} [TopologicalSpace M₁]
  [OrbifoldSpace I₁ M₁] {T₁ : MetricFrame I₁ M₁ 4} {F₁ : QuaternionBundle T₁} {U₁ : Set M₁}
  {e₁ : ∀ i, OpenPartialHomeomorph (ℝ × (datum (N i)).Slice) M₁}
  {e₁' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (N' k)).Slice) M₁}
  {X X₁ : Bordism N N'} {a : OpenPartialHomeomorph X.Space M}
  {a₁ : OpenPartialHomeomorph X₁.Space M₁}

theorem Bordism.isEmbedded_refl (X : Bordism N N') :
    X.IsEmbedded X.bundle univ X.incoming X.outgoing (.refl X.Space) :=
  ⟨rfl, rfl, .refl _, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

namespace Bordism.IsEmbedded

/-- **The part which a bordism is** has these ends. -/
theorem isFragment (h : X.IsEmbedded F U e e' a)
    (he : ∀ i, (e i).source = {p | p.1 < 0}) (he' : ∀ k, (e' k).source = {p | 0 < p.1}) :
    IsFragment F U e e' := by
  have hau (x : X.Space) : x ∈ a.source := h.source_eq.ge trivial
  have hinj : Injective a := injOn_univ.1 (h.source_eq ▸ a.injOn)
  have hin (i) {S : Set (ℝ × (datum (N i)).Slice)} (hS : S ⊆ {p | p.1 < 0}) :
      e i '' S = a '' (X.incoming i '' S) := by
    rw [image_image]
    exact image_congr fun p hp => (h.incoming i p (hS hp)).symm
  have hout (k) {S : Set (ℝ × (datum (N' k)).Slice)} (hS : S ⊆ {p | 0 < p.1}) :
      e' k '' S = a '' (X.outgoing k '' S) := by
    rw [image_image]
    exact image_congr fun p hp => (h.outgoing k p (hS hp)).symm
  have htin (i) : (e i).target = a '' (X.incoming i).target := by
    rw [← (e i).image_source_eq_target, he, hin i subset_rfl, ← X.source_incoming,
      (X.incoming i).image_source_eq_target]
  have htout (k) : (e' k).target = a '' (X.outgoing k).target := by
    rw [← (e' k).image_source_eq_target, he', hout k subset_rfl, ← X.source_outgoing,
      (X.outgoing k).image_source_eq_target]
  have haU : range a = U := by
    rw [← image_univ, ← h.source_eq, a.image_source_eq_target, h.target_eq]
  have hclosed {S : Set X.Space} (hS : IsClosed S) :
      IsClosed (Subtype.val ⁻¹' (a '' S) : Set U) := by
    have h1 : Continuous fun u : U => a.symm u :=
      a.continuousOn_symm.comp_continuous continuous_subtype_val fun u => h.target_eq.ge u.2
    convert hS.preimage h1 using 1
    ext u
    refine ⟨?_, fun hu => ⟨_, hu, a.right_inv (h.target_eq.ge u.2)⟩⟩
    rintro ⟨x, hx, hxu⟩
    rwa [mem_preimage, ← hxu, a.left_inv (hau x)]
  exact {
    isOpen := h.target_eq ▸ a.open_target
    source_incoming := he
    source_outgoing := he'
    target_incoming := fun i => haU ▸ htin i ▸ image_subset_range _ _
    target_outgoing := fun k => haU ▸ htout k ▸ image_subset_range _ _
    isClosed_incoming := fun i => by
      rw [hin i (S := {p | p.1 ≤ -1}) fun p (hp : p.1 ≤ -1) =>
        hp.trans_lt (neg_lt_zero.2 one_pos)]
      exact hclosed (X.isClosed_incoming i)
    isClosed_outgoing := fun k => by
      rw [hout k (S := {p | 1 ≤ p.1}) fun p (hp : 1 ≤ p.1) => one_pos.trans_le hp]
      exact hclosed (X.isClosed_outgoing k)
    disjoint := by
      rintro (i | i) (k | k) hik
      all_goals
        simp only [onFun, Sum.elim_inl, Sum.elim_inr, htin, htout]
        exact (disjoint_image_iff hinj).2 (X.disjoint hik)
    isCompact := fun r hr => by
      have h1 (i) := hin i (S := {p | p.1 < -r}) fun p (hp : p.1 < -r) =>
        hp.trans_le (neg_nonpos.2 hr)
      have h2 (k) := hout k (S := {p | r < p.1}) fun p (hp : r < p.1) => hr.trans_lt hp
      simp only [h1, h2, ← image_iUnion, ← image_union, ← haU]
      rw [← image_compl_eq_range_sdiff_image hinj]
      exact (X.isCompact r hr).image_of_continuousOn (a.continuousOn.mono fun x _ => hau x)
    exists_mem_target := fun V hV ⟨x, hxV, hxU⟩ => by
      obtain ⟨z, rfl⟩ := haU.ge hxU
      obtain ⟨y, hy, h1⟩ := X.exists_mem_target (a ⁻¹' V) (fun z => by
        obtain ⟨d, W, hd⟩ := h.agreesAlong.isCovered z (hau z)
        exact (hV _ (haU.le ⟨z, rfl⟩)).preimage hd.toIsLift) ⟨z, hxV⟩
      exact ⟨a y, hy, h1.imp (fun ⟨i, hi⟩ => ⟨i, htin i ▸ mem_image_of_mem a hi⟩)
        fun ⟨k, hk⟩ => ⟨k, htout k ▸ mem_image_of_mem a hk⟩⟩
    agreesAlong_incoming := fun i => ((X.agreesAlong_incoming i).trans h.agreesAlong).of_eqOn
      (fun p hp => ⟨(X.source_incoming i).ge ((he i).le hp), hau _⟩)
      fun p hp => (h.incoming i p ((he i).le hp)).symm
    agreesAlong_outgoing := fun k => ((X.agreesAlong_outgoing k).trans h.agreesAlong).of_eqOn
      (fun p hp => ⟨(X.source_outgoing k).ge ((he' k).le hp), hau _⟩)
      fun p hp => (h.outgoing k p ((he' k).le hp)).symm }

/-- The four-orbifold may be replaced by another one which contains the part. -/
theorem trans (h : X.IsEmbedded F U e e' a) {b : OpenPartialHomeomorph M M₁}
    (hb : F.AgreesAlong F₁.toMetricBundle b) (hU : U ⊆ b.source)
    (he : ∀ i, ∀ p : ℝ × (datum (N i)).Slice, p.1 < 0 → b (e i p) = e₁ i p)
    (he' : ∀ k, ∀ p : ℝ × (datum (N' k)).Slice, 0 < p.1 → b (e' k p) = e₁' k p) :
    X.IsEmbedded F₁ (b '' U) e₁ e₁' (a.trans b) := by
  have h1 : (a.trans b).source = univ := eq_univ_of_forall fun x => ⟨h.source_eq.ge trivial,
    hU (h.target_eq ▸ a.map_source (h.source_eq.ge trivial))⟩
  refine ⟨h1, ?_, h.agreesAlong.trans hb, fun i p hp => (congrArg b (h.incoming i p hp)).trans
    (he i p hp), fun k p hp => (congrArg b (h.outgoing k p hp)).trans (he' k p hp)⟩
  rw [← (a.trans b).image_source_eq_target, h1, ← h.source_eq, OpenPartialHomeomorph.coe_trans,
    image_comp, a.image_source_eq_target, h.target_eq]

/-- **Isomorphic parts** are isomorphic bordisms.  The ends are carried to each other far out. -/
theorem isIsomorphism (h : X.IsEmbedded F U e e' a)
    (h₁ : X₁.IsEmbedded F₁ U₁ e₁ e₁' a₁) {j : OpenPartialHomeomorph M M₁}
    {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hT : T.IsPositive T₁ j)
    (hV : ∀ x p q, V x (p * q) = V x p * V x q) (hF : F.IsCovered F₁.toMetricBundle j V)
    (hU : U ⊆ j.source) (hU₁ : j '' U = U₁) {r : ℝ} (hr : 0 ≤ r)
    (hj : ∀ i, ∀ p : ℝ × (datum (N i)).Slice, p.1 < -r →
      j (e i p) = e₁ i p ∧ V (e i p) = .refl ℝ ℍ[ℝ])
    (hj' : ∀ k, ∀ p : ℝ × (datum (N' k)).Slice, r < p.1 →
      j (e' k p) = e₁' k p ∧ V (e' k p) = .refl ℝ ℍ[ℝ]) :
    X.IsIsomorphism X₁ ((a.trans j).trans a₁.symm) fun x => V (a x) := by
  have ha (x : X.Space) : a x ∈ U := h.target_eq ▸ a.map_source (h.source_eq ▸ mem_univ x)
  have ha₁ (x : X₁.Space) : a₁ x ∈ U₁ := h₁.target_eq ▸ a₁.map_source (h₁.source_eq ▸ mem_univ x)
  have h2 := (h.agreesAlong.isCovered.trans hF).trans h₁.agreesAlong.isCovered.symm
  refine ⟨eq_univ_of_forall fun x => ⟨⟨h.source_eq.ge trivial, hU (ha x)⟩, ?_⟩,
    eq_univ_of_forall fun x => ⟨h₁.source_eq.ge trivial, ?_⟩,
    (h.agreesAlong.isPositive.trans hT).trans h₁.agreesAlong.isPositive.symm, fun x => hV _, h2,
    fun i => ⟨r, fun p hp => ?_⟩, fun k => ⟨r, fun p hp => ?_⟩⟩
  · show j (a x) ∈ a₁.target
    rw [h₁.target_eq, ← hU₁]
    exact mem_image_of_mem j (ha x)
  · obtain ⟨y, hy, hyx⟩ := hU₁.ge (ha₁ x)
    show a₁ x ∈ (a.trans j).target
    rw [← hyx]
    refine ⟨j.map_source (hU hy), ?_⟩
    show j.symm (j y) ∈ a.target
    rw [j.left_inv (hU hy), h.target_eq]
    exact hy
  · have h3 := h.incoming i p (hp.trans_le (neg_nonpos.2 hr))
    show a₁.symm (j (a _)) = _ ∧ V (a _) = _
    rw [h3, (hj i p hp).1, ← h₁.incoming i p (hp.trans_le (neg_nonpos.2 hr)),
      a₁.left_inv (h₁.source_eq ▸ mem_univ _)]
    exact ⟨rfl, (hj i p hp).2⟩
  · have h3 := h.outgoing k p (hr.trans_lt hp)
    show a₁.symm (j (a _)) = _ ∧ V (a _) = _
    rw [h3, (hj' k p hp).1, ← h₁.outgoing k p (hr.trans_lt hp),
      a₁.left_inv (h₁.source_eq ▸ mem_univ _)]
    exact ⟨rfl, (hj' k p hp).2⟩

end Bordism.IsEmbedded

end

variable {ι₁ ι₂ κ₁ κ₂ η η' : Type} {N₁ : ι₁ → 𝒮} {N₂ : ι₂ → 𝒮} {N₁' : κ₁ → 𝒮} {N₂' : κ₂ → 𝒮}
  {K : η → 𝒮} {K' : η' → 𝒮}

/-- **Parts which are cut along necks** are composites.  The parts `U` and `V` meet in the middles
of the necks. -/
theorem Bordism.IsEmbedded.isComposite_of_subset
    {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')}
    {L : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K)} {R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K')}
    {e : ∀ i, OpenPartialHomeomorph (ℝ × (datum (Sum.elim N₁ N₂ i)).Slice) M}
    {e' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (Sum.elim N₁' N₂' k)).Slice) M}
    {c : ∀ k, OpenPartialHomeomorph (ℝ × (datum (K k)).Slice) M}
    {c' : ∀ k, OpenPartialHomeomorph (ℝ × (datum (K' k)).Slice) M} {U V W : Set M}
    {a : OpenPartialHomeomorph X.Space M} {b : OpenPartialHomeomorph L.Space M}
    {b' : OpenPartialHomeomorph R.Space M} (hX : X.IsEmbedded F W e e' a)
    (hL : L.IsEmbedded F U (Sum.rec (fun i => e (.inl i)) fun k => earlyEnd (c' k))
      (Sum.rec (fun k => e' (.inl k)) fun k => lateEnd (c k)) b)
    (hR : R.IsEmbedded F V (Sum.rec (fun i => e (.inr i)) fun k => earlyEnd (c k))
      (Sum.rec (fun k => e' (.inr k)) fun k => lateEnd (c' k)) b')
    (hUW : U ⊆ W) (hVW : V ⊆ W) (hUV : Disjoint U V)
    (hW : W \ (U ∪ V) = (⋃ k, range fun y => c k (0, y)) ∪ ⋃ k, range fun y => c' k (0, y))
    (hcs : ∀ k, (c k).source = Ioo (-1) 1 ×ˢ univ) (hcs' : ∀ k, (c' k).source = Ioo (-1) 1 ×ˢ univ)
    (hc : ∀ k, (datum (K k)).bundle.cylinder.AgreesAlong F.toMetricBundle (c k))
    (hc' : ∀ k, (datum (K' k)).bundle.cylinder.AgreesAlong F.toMetricBundle (c' k))
    (hd : Pairwise (onFun Disjoint (Sum.elim (fun k => (c k).target) fun k => (c' k).target))) :
    X.IsComposite L R (b.trans a.symm) (b'.trans a.symm) (fun k => (c k).trans a.symm)
      fun k => (c' k).trans a.symm := by
  have hau (x : X.Space) : x ∈ a.source := hX.source_eq.ge trivial
  have hleft {z : X.Space} {x : M} (h : a z = x) : a.symm x = z := h ▸ a.left_inv (hau z)
  have hsU : U ⊆ a.target := hX.target_eq ▸ hUW
  have hsV : V ⊆ a.target := hX.target_eq ▸ hVW
  have hL' := hL.trans hX.agreesAlong.symm hsU
    (e₁ := Sum.rec (fun i => X.incoming (.inl i)) fun k => earlyEnd ((c' k).trans a.symm))
    (e₁' := Sum.rec (fun k => X.outgoing (.inl k)) fun k => lateEnd ((c k).trans a.symm))
    (Sum.rec (fun i p hp => hleft (hX.incoming (.inl i) p hp)) fun _ _ _ => rfl)
    (Sum.rec (fun i p hp => hleft (hX.outgoing (.inl i) p hp)) fun _ _ _ => rfl)
  have hR' := hR.trans hX.agreesAlong.symm hsV
    (e₁ := Sum.rec (fun i => X.incoming (.inr i)) fun k => earlyEnd ((c k).trans a.symm))
    (e₁' := Sum.rec (fun k => X.outgoing (.inr k)) fun k => lateEnd ((c' k).trans a.symm))
    (Sum.rec (fun i p hp => hleft (hX.incoming (.inr i) p hp)) fun _ _ _ => rfl)
    (Sum.rec (fun i p hp => hleft (hX.outgoing (.inr i) p hp)) fun _ _ _ => rfl)
  have hlate {P : Type} [TopologicalSpace P] {d : OpenPartialHomeomorph (ℝ × P) M} {O : Set M}
      (hd : d.source = Ioo (-1) 1 ×ˢ univ) (h : ∀ p : ℝ × P, 0 < p.1 → lateEnd d p ∈ O) (t : ℝ)
      (y : P) (h1 : -1 < t) (h2 : t < 0) : d (t, y) ∈ O := by
    have h3 := (mem_target_lateEnd hd).2 ⟨t, y, h1, h2, rfl⟩
    rw [← (lateEnd d).image_source_eq_target, source_lateEnd hd] at h3
    obtain ⟨p, hp, h4⟩ := h3
    exact h4 ▸ h p hp
  have hearly {P : Type} [TopologicalSpace P] {d : OpenPartialHomeomorph (ℝ × P) M} {O : Set M}
      (hd : d.source = Ioo (-1) 1 ×ˢ univ) (h : ∀ p : ℝ × P, p.1 < 0 → earlyEnd d p ∈ O) (t : ℝ)
      (y : P) (h1 : 0 < t) (h2 : t < 1) : d (t, y) ∈ O := by
    have h3 := (mem_target_earlyEnd hd).2 ⟨t, y, h1, h2, rfl⟩
    rw [← (earlyEnd d).image_source_eq_target, source_earlyEnd hd] at h3
    obtain ⟨p, hp, h4⟩ := h3
    exact h4 ▸ h p hp
  have hbU (x : L.Space) : b x ∈ U := hL.target_eq ▸ b.map_source (hL.source_eq.ge trivial)
  have hbV (x : R.Space) : b' x ∈ V := hR.target_eq ▸ b'.map_source (hR.source_eq.ge trivial)
  have h1 (k : η) := hlate (hcs k) fun p hp => hL.outgoing (.inr k) p hp ▸ hbU _
  have h2 (k : η) := hearly (hcs k) fun p hp => hR.incoming (.inr k) p hp ▸ hbV _
  have h3 (k : η') := hlate (hcs' k) fun p hp => hR.outgoing (.inr k) p hp ▸ hbV _
  have h4 (k : η') := hearly (hcs' k) fun p hp => hL.incoming (.inr k) p hp ▸ hbU _
  have h5 {k : η} {y} : c k (0, y) ∈ W \ (U ∪ V) := hW.ge (.inl (mem_iUnion.2 ⟨k, y, rfl⟩))
  have h6 {k : η'} {y} : c' k (0, y) ∈ W \ (U ∪ V) := hW.ge (.inr (mem_iUnion.2 ⟨k, y, rfl⟩))
  have hsource {P : Type} [TopologicalSpace P] {d : OpenPartialHomeomorph (ℝ × P) M}
      (hd : d.source = Ioo (-1) 1 ×ˢ univ) (h1 : ∀ t y, -1 < t → t < 0 → d (t, y) ∈ W)
      (h2 : ∀ y, d (0, y) ∈ W) (h3 : ∀ t y, 0 < t → t < 1 → d (t, y) ∈ W) :
      (d.trans a.symm).source = Ioo (-1) 1 ×ˢ univ := by
    refine (inter_eq_left.2 ?_).trans hd
    rintro ⟨t, y⟩ hp
    replace hp := hd.le hp
    show d (t, y) ∈ a.target
    rw [hX.target_eq]
    rcases lt_trichotomy t 0 with h | rfl | h
    exacts [h1 t y hp.1.1 h, h2 y, h3 t y h hp.1.2]
  have himage {O : Set M} (hO : O ⊆ a.target) {x : X.Space} : x ∈ a.symm '' O ↔ a x ∈ O := by
    refine ⟨?_, fun h => ⟨_, h, a.left_inv (hau x)⟩⟩
    rintro ⟨y, hy, rfl⟩
    rwa [a.right_inv (hO hy)]
  have hcut : IsCut (fun k => (c k).trans a.symm) (fun k => (c' k).trans a.symm) (a.symm '' U)
      (a.symm '' V) := by
    refine ⟨hL'.target_eq ▸ (b.trans a.symm).open_target,
      hR'.target_eq ▸ (b'.trans a.symm).open_target, disjoint_left.2 fun x hx hx' =>
        disjoint_left.1 hUV ((himage hsU).1 hx) ((himage hsV).1 hx'), ?_,
      fun k => hsource (hcs k) (fun t y h h' => hUW (h1 k t y h h')) (fun y => h5.1)
        fun t y h h' => hVW (h2 k t y h h'),
      fun k => hsource (hcs' k) (fun t y h h' => hVW (h3 k t y h h')) (fun y => h6.1)
        fun t y h h' => hUW (h4 k t y h h'),
      fun k t y h h' => mem_image_of_mem _ (h1 k t y h h'),
      fun k t y h h' => mem_image_of_mem _ (h2 k t y h h'),
      fun k t y h h' => mem_image_of_mem _ (h3 k t y h h'),
      fun k t y h h' => mem_image_of_mem _ (h4 k t y h h')⟩
    ext x
    have h7 : a x ∈ W := hX.target_eq ▸ a.map_source (hau x)
    have h8 := Set.ext_iff.1 hW (a x)
    have h9 {P : Type} (f : P → M) (hf : ∀ y, f y ∈ W) : a x ∈ range f ↔
        x ∈ range fun y => a.symm (f y) := exists_congr fun y =>
      ⟨fun h => (congrArg a.symm h).trans (a.left_inv (hau x)), fun h => by
        rw [← h, a.right_inv (hX.target_eq ▸ hf y)]⟩
    simp only [mem_sdiff, h7, true_and, mem_union, mem_iUnion, h9 _ fun _ => h5.1,
      h9 _ fun _ => h6.1] at h8
    simp only [mem_compl_iff, mem_union, himage hsU, himage hsV, h8, mem_iUnion]
    rfl
  have h10 := (isEmbedded_refl X).isComposite hL' hR' hcut
    (fun k => (hc k).trans hX.agreesAlong.symm) (fun k => (hc' k).trans hX.agreesAlong.symm) ?_
  · simpa only [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl] using h10
  · rintro (i | i) (j | j) hij
    all_goals exact ((hd hij).preimage a).mono inter_subset_right inter_subset_right

end FurtherProofs.Orbifold
