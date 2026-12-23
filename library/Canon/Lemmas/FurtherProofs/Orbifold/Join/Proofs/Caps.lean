/-
Two disjoint tubes as a bordism.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Disjoint
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.CapCut

/-!
# Two caps

The two tubes in the cylinder over `Y` are a composite without necks of two bordisms, which are both
the product of `S` and a disc.

## Main result

* `FurtherProofs.Orbifold.Join.exists_caps`
-/

open scoped Manifold Quaternion
open Set Real

noncomputable section

namespace FurtherProofs.Orbifold

open SliceType

variable {𝒮 : Type*} [SliceType 𝒮]

/-- The marks of a part count at the regular points only. -/
theorem Bordism.IsPart.congr_regular {ι κ : Type} {N : ι → 𝒮} {N' : κ → 𝒮} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
    [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
    {X : Bordism N N'} {U V : Set M} {e f : ∀ i, ℝ × (datum (N i)).Slice → M}
    {e' f' : ∀ k, ℝ × (datum (N' k)).Slice → M}
    {m n : ∀ i, ℝ × (datum (N i)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {m' n' : ∀ k, ℝ × (datum (N' k)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {a : OpenPartialHomeomorph X.Space M} {R : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (h : X.IsPart F U e e' m m' a R) (hU : U = V) (he : ∀ i p, p.1 < -1 → e i p = f i p)
    (he' : ∀ k p, 1 < p.1 → e' k p = f' k p)
    (hm : ∀ i, EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (m i) (n i) {p | p.1 < -1})
    (hm' : ∀ k, EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (m' k) (n' k) {p | 1 < p.1}) :
    X.IsPart F V f f' n n' a R where
  __ := h
  target_eq := h.target_eq.trans hU
  incoming i p hp := (h.incoming i p hp).trans (he i p hp)
  outgoing k p hp := (h.outgoing k p hp).trans (he' k p hp)
  eqOn_incoming i z hz hp := (h.eqOn_incoming i z hz hp).trans (hm i z hz hp)
  eqOn_outgoing k z hz hp := (h.eqOn_outgoing k z hz hp).trans (hm' k z hz hp)

namespace Join

variable {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {S Y : Type} [TopologicalSpace S] [OrbifoldSpace J S] [Nonempty S]
  [TopologicalSpace Y] [OrbifoldSpace (𝓡 3) Y] {TS : MetricFrame J S 2}
  {G : QuaternionBundle TS} {T : MetricFrame (𝓡 3) Y 3} {F : QuaternionBundle T} {η : Type}
  [Finite η] {K : η → 𝒮} {k : ∀ j, (datum (K j)).Slice → S × Circle}
  {n : ∀ j, (datum (K j)).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {u : Bool → OpenPartialHomeomorph (ℝ × S) Y}

omit [OrbifoldSpace J S] [Nonempty S] [OrbifoldSpace (𝓡 3) Y] in
/-- An end lies in one of two disjoint parts. -/
private theorem target_subset {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    {e : OpenPartialHomeomorph (ℝ × X) M} (he : e.source = {p | p.1 < 0}) {U V : Set M}
    (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V) (hUV : U ∪ V = univ)
    (h : ∀ p, p.1 < -1 → e p ∈ U) : e.target ⊆ U := by
  intro z hz
  obtain ⟨p, hp, rfl⟩ := e.image_source_eq_target.ge hz
  have h1 : IsPreconnected ((fun t => e (t, p.2)) '' Iio 0) := isPreconnected_Iio.image _
    (e.continuousOn.comp (by fun_prop) fun t ht => he.ge ht)
  have h2 : e (-2, p.2) ∈ (fun t => e (t, p.2)) '' Iio 0 :=
    ⟨-2, show (-2 : ℝ) < 0 by norm_num, rfl⟩
  exact h1.subset_left_of_subset_union hU hV hd (hUV.ge.trans' (subset_univ _))
    ⟨_, h2, h (-2, p.2) (show (-2 : ℝ) < -1 by norm_num)⟩ (mem_image_of_mem _ (he.le hp))

/-- **Two tubes** are the union of two products of `S` and a disc. -/
theorem exists_caps (hu : IsPair u) (huF : ∀ q, G.cylinder.AgreesAlong F.toMetricBundle (u q))
    {C : Bordism (Sum.elim noSlice (Sum.elim K K))
      (Sum.elim noSlice noSlice : Empty ⊕ Empty → 𝒮)} {a R}
    (hC : C.IsPart F.cylinder (⋃ q, tube (u q) '' {p | ‖toPlane p‖ < exp π})
      (Sum.rec (fun i => i.elim)
        (Sum.rec (fun j p => tube (u false) (halfPolar false (k j) ((1 - p.1)⁻¹, p.2)))
          fun j p => tube (u true) (halfPolar false (k j) ((1 - p.1)⁻¹, p.2))))
      (Sum.rec (fun i => i.elim) fun i => i.elim)
      (Sum.rec (fun i => i.elim) (Sum.rec (fun j p => n j p.2) fun j p => n j p.2))
      (Sum.rec (fun i => i.elim) fun i => i.elim) a R) :
    ∃ (P : Bordism (Sum.elim K K) (Sum.elim noSlice noSlice))
      (C₁ C₂ : Bordism (Sum.elim K noSlice) (Sum.elim noSlice noSlice))
      (left : _) (right : _) (c : _) (c' : _) (b : _) (a₁ : _) (a₂ : _) (V : _) (V₁ : _) (V₂ : _),
      P.IsComposite C₁ C₂ left right c c' ∧ (∀ x, b (left x) = tube (u false) (a₁ x)) ∧
        (∀ x, b (right x) = tube (u true) (a₂ x)) ∧
        P.IsPart F.cylinder (⋃ q, tube (u q) '' {p | ‖toPlane p‖ < exp π})
          (Sum.rec (fun j p => tube (u false) (halfPolar false (k j) ((1 - p.1)⁻¹, p.2)))
            fun j p => tube (u true) (halfPolar false (k j) ((1 - p.1)⁻¹, p.2)))
          (Sum.rec (fun i => i.elim) fun i => i.elim)
          (Sum.rec (fun j p => n j p.2) fun j p => n j p.2)
          (Sum.rec (fun i => i.elim) fun i => i.elim) b V ∧
        C₁.IsPart G.cylinder.cylinder {p | ‖toPlane p‖ < exp π}
          (Sum.rec (fun j p => halfPolar false (k j) ((1 - p.1)⁻¹, p.2)) fun i => i.elim)
          (Sum.rec (fun i => i.elim) fun i => i.elim)
          (Sum.rec (fun j p => n j p.2) fun i => i.elim)
          (Sum.rec (fun i => i.elim) fun i => i.elim) a₁ V₁ ∧
        C₂.IsPart G.cylinder.cylinder {p | ‖toPlane p‖ < exp π}
          (Sum.rec (fun j p => halfPolar false (k j) ((1 - p.1)⁻¹, p.2)) fun i => i.elim)
          (Sum.rec (fun i => i.elim) fun i => i.elim)
          (Sum.rec (fun j p => n j p.2) fun i => i.elim)
          (Sum.rec (fun i => i.elim) fun i => i.elim) a₂ V₂ := by
  set D : Set (ℝ × ℝ × S) := {p | ‖toPlane p‖ < exp π}
  have hD : IsOpen D := isOpen_lt continuous_toPlane.norm continuous_const
  have hts (q) : (tube (u q)).source = univ := eq_univ_of_forall fun p =>
    ⟨mem_univ _, hu.source_eq q ▸ mem_univ p.2⟩
  set Q : Bordism (Sum.elim K K) (Sum.elim noSlice noSlice) :=
    C.reindex (Equiv.emptySum Empty (η ⊕ η)).symm (.refl _)
  have hQ : Q.IsPart F.cylinder (⋃ q, tube (u q) '' D)
      (Sum.rec (fun j p => tube (u false) (halfPolar false (k j) ((1 - p.1)⁻¹, p.2)))
        fun j p => tube (u true) (halfPolar false (k j) ((1 - p.1)⁻¹, p.2)))
      (Sum.rec (fun i => i.elim) fun i => i.elim) (Sum.rec (fun j p => n j p.2) fun j p => n j p.2)
      (Sum.rec (fun i => i.elim) fun i => i.elim) a R := hC.reindex _ _
  have ha : Continuous a := continuousOn_univ.1 (hQ.source_eq ▸ a.continuousOn)
  have hW (q) : IsOpen (tube (u q) '' D) :=
    (tube (u q)).isOpen_image_of_subset_source hD ((hts q).ge.trans' (subset_univ _))
  have hWa (q) : tube (u q) '' D ⊆ a.target :=
    hQ.target_eq ▸ subset_iUnion (fun q => tube (u q) '' D) q
  have hd : Disjoint (tube (u false) '' D) (tube (u true) '' D) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, -, rfl⟩ ⟨p', -, h⟩
    exact Bool.false_ne_true (hu.tube_eq_iff.1 h).1.symm
  have hUV : a ⁻¹' (tube (u false) '' D) ∪ a ⁻¹' (tube (u true) '' D) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨q, hq⟩ := mem_iUnion.1 (hQ.target_eq.le (a.map_source (hQ.source_eq.ge (mem_univ x))))
    cases q
    exacts [.inl hq, .inr hq]
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hne (q) : (a ⁻¹' (tube (u q) '' D)).Nonempty := by
    have h1 : tube (u q) (0, 0, s₀) ∈ tube (u q) '' D :=
      ⟨_, (norm_zero.trans_lt (exp_pos π) : ‖(0 : ℂ)‖ < exp π), rfl⟩
    exact ⟨a.symm _, (congrArg (· ∈ tube (u q) '' D) (a.right_inv (hWa q h1))).mpr h1⟩
  have hend (q) {j} {p : ℝ × (datum (K j)).Slice} (hp : p.1 < -1) :
      tube (u q) (halfPolar false (k j) ((1 - p.1)⁻¹, p.2)) ∈ tube (u q) '' D := by
    refine mem_image_of_mem _ (norm_toPlane_halfPolar.trans_lt (exp_lt_exp.2 ?_))
    have h1 : 0 < (1 - p.1)⁻¹ := inv_pos.2 (by linarith)
    exact mul_lt_of_lt_one_right pi_pos (by simpa using h1)
  obtain ⟨P, C₁, C₂, c, c', j, a₁, a₂, V, V₁, V₂, h4, h5, h6, h7⟩ :=
    Q.exists_isComposite ((hW false).preimage ha) ((hW true).preimage ha) (hd.preimage a) hUV
      (hne false) (hne true)
      (fun j => target_subset (Q.source_incoming (.inl j)) ((hW false).preimage ha)
        ((hW true).preimage ha) (hd.preimage a) hUV fun p hp =>
          (congrArg (· ∈ tube (u false) '' D) (hQ.incoming (.inl j) p hp)).mpr (hend false hp))
      (fun j => target_subset (Q.source_incoming (.inr j)) ((hW true).preimage ha)
        ((hW false).preimage ha) (hd.symm.preimage a) ((union_comm _ _).trans hUV) fun p hp =>
          (congrArg (· ∈ tube (u true) '' D) (hQ.incoming (.inr j) p hp)).mpr (hend true hp))
      (fun k => k.elim) fun k => k.elim
  have key (q) {C' : Bordism (Sum.elim K noSlice) (Sum.elim noSlice noSlice)} {a' V'}
      {e : ∀ j, ℝ × (datum (K j)).Slice → Q.Space}
      {e' : ∀ k : Empty ⊕ Empty, ℝ × (datum (Sum.elim noSlice noSlice k : 𝒮)).Slice → Q.Space}
      (he : ∀ j p, p.1 < -1 → a (e j p) = tube (u q) (halfPolar false (k j) ((1 - p.1)⁻¹, p.2)))
      (hm : ∀ j, EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p => R (e j p)) (fun p => n j p.2)
        {p | p.1 < -1})
      (h : C'.IsPart Q.bundle (a ⁻¹' (tube (u q) '' D)) (Sum.rec e fun k => k.elim)
        e' (fun _ _ => .refl ℝ ℍ[ℝ]) (fun _ _ => .refl ℝ ℍ[ℝ]) a' V') :
      ∃ a'' V'', (∀ x, tube (u q) (a'' x) = a (a' x)) ∧ C'.IsPart G.cylinder.cylinder D
        (Sum.rec (fun j p => halfPolar false (k j) ((1 - p.1)⁻¹, p.2)) fun i => i.elim)
        (Sum.rec (fun i => i.elim) fun i => i.elim) (Sum.rec (fun j p => n j p.2) fun i => i.elim)
        (Sum.rec (fun i => i.elim) fun i => i.elim) a'' V'' := by
    have h8 := h.trans hQ.isPositive hQ.map_mul hQ.isCovered
      (hQ.source_eq.ge.trans' (subset_univ _))
    have h9 := (agreesAlong_tube (huF q)).symm
    have h10 := h8.trans (F' := G.cylinder.cylinder) h9.isPositive (S := fun _ => .refl ℝ ℍ[ℝ])
      (fun _ _ _ => rfl) h9.isCovered ((image_preimage_subset _ _).trans
        ((tube (u q)).image_source_eq_target.le.trans'
          (image_mono ((hts q).ge.trans' (subset_univ _)))))
    refine ⟨_, _, fun x => (tube (u q)).right_inv (image_subset_iff.2 (fun p _ =>
      (tube (u q)).map_source ((hts q).ge (mem_univ p)))
        (h.target_eq.le (a'.map_source (h.source_eq.ge (mem_univ x))))), h10.congr_regular ?_
      (Sum.rec (fun j p hp => (congrArg _ (he j p hp)).trans ((tube (u q)).left_inv
        ((hts q).ge (mem_univ _)))) fun k => k.elim)
      (Sum.rec (fun k => k.elim) fun k => k.elim)
      (Sum.rec (fun j z hz hp => hm j z hz hp) fun k => k.elim)
      (Sum.rec (fun k => k.elim) fun k => k.elim)⟩
    refine (congrArg ((tube (u q)).symm '' ·) (image_preimage_eq_of_subset (f := a)
      fun z hz => ⟨_, a.right_inv (hWa q hz)⟩)).trans ?_
    exact (image_image _ _ _).trans
      ((image_congr fun p _ => (tube (u q)).left_inv ((hts q).ge (mem_univ p))).trans (image_id' D))
  obtain ⟨b₁, S₁, h8, h9⟩ := key false (fun j p hp => hQ.incoming (.inl j) p hp)
    (fun j => hQ.eqOn_incoming (.inl j)) h6
  obtain ⟨b₂, S₂, h10, h11⟩ := key true (fun j p hp => hQ.incoming (.inr j) p hp)
    (fun j => hQ.eqOn_incoming (.inr j)) h7
  have h12 := h5.trans hQ.isPositive hQ.map_mul hQ.isCovered (hQ.source_eq.ge)
  have hj (z : Q.Space) : j (j.symm z) = z := j.right_inv (h5.target_eq.ge (mem_univ z))
  exact ⟨P, C₁, C₂, _, _, c, c', _, b₁, b₂, _, S₁, S₂, h4,
    fun x => (congrArg a (hj _)).trans (h8 x).symm, fun x => (congrArg a (hj _)).trans (h10 x).symm,
    h12.congr_regular ((congrArg (a '' ·) hQ.source_eq.symm).trans
      (a.image_source_eq_target.trans hQ.target_eq)) hQ.incoming hQ.outgoing hQ.eqOn_incoming
        hQ.eqOn_outgoing, h9, h11⟩

end Join

end FurtherProofs.Orbifold
