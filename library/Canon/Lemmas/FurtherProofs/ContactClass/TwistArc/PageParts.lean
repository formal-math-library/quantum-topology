/-
Parts of a surface beside a ring, and parts of a page near the binding.
-/
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Type
import Canon.Lemmas.FloerApplications.Contact.PageTurn
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.CapPolar
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.EulerCircleCut

/-!
# A surface cut along a circle and capped

A surface cut along a circle and capped by two discs agrees with the surface off the centres of
the discs and the circle.  Strips off the centres are carried over, the Euler characteristic of
the interior grows by two, and the closed unit discs cover a ring about the circle.  A part of the
surface that comes near a disc contains a collar of it, and a part of a page that comes near a
point of the binding contains the page near this point.

## Main results

* `FurtherProofs.ContactClass.IsCrossStrips.comp`: strips carried to another surface.
* `FurtherProofs.ContactClass.eulerCharacteristic_interior_capped`: the Euler characteristic.
* `FurtherProofs.ContactClass.mem_ring_iff`: the discs and the ring.
* `FurtherProofs.ContactClass.exists_collar_subset`: the collar.
* `FurtherProofs.ContactClass.exists_mem_of_mem_closure`: the points near the binding.
-/

open Set Function Filter Topology Metric AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open FarFloer.Contact FarFloer.Contact.BandedDisc

section Transfer

variable {K P : Type} [TopologicalSpace K] [TopologicalSpace P]
  [ChartedSpace (EuclideanHalfSpace 2) K] [ChartedSpace (EuclideanHalfSpace 2) P]
  {φ : K → P} {θ : P → K} {s : Set K} {t : Set P}

omit [ChartedSpace (EuclideanHalfSpace 2) K] [ChartedSpace (EuclideanHalfSpace 2) P] in
/-- A bijection of parts with a continuous inverse on an open part is open. -/
theorem isOpen_image_of_inverse (ht : IsOpen t) (hθ : ContinuousOn θ t)
    (hst : ∀ x ∈ s, φ x ∈ t ∧ θ (φ x) = x) (hts : ∀ y ∈ t, φ (θ y) = y) {O : Set K}
    (hO : IsOpen O) (hOs : O ⊆ s) : IsOpen (φ '' O) := by
  have : φ '' O = t ∩ θ ⁻¹' O := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(hst x (hOs hx)).1, by rw [mem_preimage, (hst x (hOs hx)).2]; exact hx⟩
    · exact fun hy => ⟨θ y, hy.2, hts y hy.1⟩
  rw [this]
  exact hθ.isOpen_inter_preimage ht hO

/-- Strips in a part of a surface are carried to another surface by a diffeomorphism of parts. -/
theorem IsCrossStrips.comp {k : ℕ} {S : Fin k → ℝ × ℝ → K} {G : Fin k → K → ℝ × ℝ}
    (h : IsCrossStrips S G) (ht : IsOpen t) (hφ : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ φ s)
    (hθ : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ θ t) (hst : ∀ x ∈ s, φ x ∈ t ∧ θ (φ x) = x)
    (hts : ∀ y ∈ t, φ (θ y) = y)
    (hb : ∀ x ∈ s, φ x ∈ (𝓡∂ 2).boundary P ↔ x ∈ (𝓡∂ 2).boundary K)
    (hS : ∀ l, S l '' stripBox ⊆ s) :
    IsCrossStrips (fun l => φ ∘ S l) fun l => G l ∘ θ := by
  have hm : ∀ l, ∀ p ∈ stripBox, S l p ∈ s := fun l p hp => hS l ⟨p, hp, rfl⟩
  refine ⟨fun l => hφ.comp (h.contMDiffOn_strip l) (hm l), fun l => ?_, fun l => ?_,
    fun l p hp => ?_, fun l m hlm => ?_, fun l p hp => ?_⟩
  · rw [image_comp]
    exact isOpen_image_of_inverse ht hθ.continuousOn hst hts (h.isOpen_image l) (hS l)
  · refine (h.contMDiffOn_inv l).comp (hθ.mono ?_) ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact (hst _ (hm l p hp)).1
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨p, hp, (hst _ (hm l p hp)).2.symm⟩
  · show G l (θ (φ (S l p))) = p
    rw [(hst _ (hm l p hp)).2, h.inv_apply l p hp]
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    have he' : S m q = S l p := by
      rw [← (hst _ (hm m q hq)).2, ← (hst _ (hm l p hp)).2]
      exact congrArg θ he
    exact disjoint_left.1 (h.disjoint_image hlm) ⟨p, hp, rfl⟩ ⟨q, hq, he'⟩
  · exact (hb _ (hm l p hp)).trans (h.strip_mem_boundary_iff l p hp)

end Transfer

/-- **Cutting along a circle and capping** raises the Euler characteristic of a surface by two. -/
theorem eulerCharacteristic_interior_capped {K P : Type} [TopologicalSpace K] [TopologicalSpace P]
    [T2Space K] [CompactSpace K] [T2Space P] [ChartedSpace (EuclideanHalfSpace 2) K]
    [IsManifold (𝓡∂ 2) ∞ K] [ChartedSpace (EuclideanHalfSpace 2) P] [IsManifold (𝓡∂ 2) ∞ P]
    {i i' : EuclideanSpace ℝ (Fin 2) → K}
    (hi : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ i) (hinj : Injective i)
    (hi' : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ i') (hinj' : Injective i')
    (hd : Disjoint (range i) (range i')) {φ : K → P} {θ : P → K} {a : ℂ → P}
    (hφ : ContinuousOn φ {i 0, i' 0}ᶜ) (hθ : ContinuousOn θ (a '' sphere 0 (3 / 2))ᶜ)
    (hst : ∀ x ∈ ({i 0, i' 0}ᶜ : Set K), φ x ∈ (a '' sphere 0 (3 / 2))ᶜ ∧ θ (φ x) = x)
    (hts : ∀ y ∈ (a '' sphere 0 (3 / 2))ᶜ, θ y ∈ ({i 0, i' 0}ᶜ : Set K) ∧ φ (θ y) = y)
    (hb : ∀ x ∈ ({i 0, i' 0}ᶜ : Set K), φ x ∈ (𝓡∂ 2).boundary P ↔ x ∈ (𝓡∂ 2).boundary K)
    (ha : ContinuousOn a {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}) (hai : InjOn a {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2})
    (hao : IsOpen (a '' {z | 1 < ‖z‖ ∧ ‖z‖ < 2}))
    (hab : a '' {z | 1 < ‖z‖ ∧ ‖z‖ < 2} ⊆ (𝓡∂ 2).interior P) :
    eulerCharacteristic ((𝓡∂ 2).interior P) = eulerCharacteristic ((𝓡∂ 2).interior K) - 2 := by
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) K
  obtain ⟨E, -, -⟩ := Manifold.exists_homotopyEquiv_interior (J := 𝓡∂ 2) (F := K)
  have hone : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hin : ∀ {f : EuclideanSpace ℝ (Fin 2) → K},
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ f → ∀ v,
        f v ∈ (𝓡∂ 2).interior K := fun hf v => by
    rw [← mem_preimage, hf.preimage_interior (by simp), ModelWithCorners.interior_eq_univ]
    exact mem_univ v
  let c : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
  have hc0 : c 0 = 0 := map_zero Complex.orthonormalBasisOneI.repr
  let e : Bool → ℂ → (𝓡∂ 2).interior K := fun b z =>
    bif b then ⟨i (c z), hin hi _⟩ else ⟨i' (c z), hin hi' _⟩
  have hoi : IsOpen ((𝓡∂ 2).interior K) := (𝓡∂ 2).isOpen_interior hone
  have hcod : ∀ {f : EuclideanSpace ℝ (Fin 2) → K}
      (hf : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ f), Injective f →
        IsOpenEmbedding fun z => (⟨f (c z), hin hf _⟩ : (𝓡∂ 2).interior K) := fun {f} hf hf' => by
    have := (hf.isLocalHomeomorph.isOpenEmbedding_of_injective hf').comp c.isOpenEmbedding
    exact IsOpenEmbedding.of_isEmbedding_isOpenMap (this.isEmbedding.codRestrict _ _)
      (this.isOpenMap.codRestrict _)
  have he : ∀ b, IsOpenEmbedding (e b) := fun b => by
    cases b
    exacts [hcod hi' hinj', hcod hi hinj]
  obtain ⟨⟨N', hN'⟩, hχ⟩ := Surface.eulerCharacteristic_compl_points e he (fun b b' hbb => by
    rintro ⟨z, hz⟩
    have hz' := congrArg Subtype.val hz
    cases b <;> cases b'
    · exact hbb rfl
    · exact disjoint_left.1 hd ⟨_, hz'.symm⟩ ⟨_, rfl⟩
    · exact disjoint_left.1 hd ⟨_, rfl⟩ ⟨_, hz'.symm⟩
    · exact hbb rfl) (hN.of_homotopyEquiv E)
  set Q : Set ((𝓡∂ 2).interior K) := range fun b => e b 0 with hQ
  have hQs : ∀ x : (𝓡∂ 2).interior K, x ∈ Qᶜ ↔ (x : K) ∈ ({i 0, i' 0}ᶜ : Set K) := fun x => by
    refine not_congr ⟨?_, ?_⟩
    · rintro ⟨b, rfl⟩
      cases b
      · exact Or.inr (congrArg i' hc0)
      · exact Or.inl (congrArg i hc0)
    · rintro (h | h)
      · exact ⟨true, Subtype.ext ((congrArg i hc0).trans h.symm)⟩
      · exact ⟨false, Subtype.ext ((congrArg i' hc0).trans h.symm)⟩
  have hnb : ∀ x ∈ ({i 0, i' 0}ᶜ : Set K), φ x ∈ (𝓡∂ 2).interior P ↔ x ∈ (𝓡∂ 2).interior K :=
    fun x hx => by
      rw [← ModelWithCorners.compl_boundary, ← ModelWithCorners.compl_boundary]
      exact not_congr (hb x hx)
  let f : ↥(Qᶜ) → P := fun x => φ x.1.1
  have hf : IsOpenEmbedding f := by
    refine .of_continuous_injective_isOpenMap ?_ (fun x y hxy => ?_) fun O hO => ?_
    · exact hφ.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        fun x => (hQs x.1).1 x.2
    · refine Subtype.ext (Subtype.ext ?_)
      rw [← (hst _ ((hQs x.1).1 x.2)).2, ← (hst _ ((hQs y.1).1 y.2)).2]
      exact congrArg θ hxy
    · have hQo : IsOpen (Qᶜ) := (finite_range _).isClosed.isOpen_compl
      have : f '' O = φ '' (Subtype.val '' (Subtype.val '' O)) := by
        rw [image_image, image_image]
      rw [this]
      refine isOpen_image_of_inverse ?_ hθ hst (fun y hy => (hts y hy).2)
        (hoi.isOpenMap_subtype_val _ (hQo.isOpenMap_subtype_val _ hO)) ?_
      · refine ((isCompact_sphere 0 _).image_of_continuousOn
          (ha.mono fun z hz => ?_)).isClosed.isOpen_compl
        rw [mem_sphere_zero_iff_norm] at hz
        exact ⟨hz ▸ by norm_num, hz ▸ by norm_num⟩
      · rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
        exact (hQs x.1).1 x.2
  have hfr : range f = (𝓡∂ 2).interior P \ a '' sphere 0 (3 / 2) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      have hx := (hQs x.1).1 x.2
      exact ⟨(hnb _ hx).2 x.1.2, (hst _ hx).1⟩
    · rintro ⟨hy, hyc⟩
      obtain ⟨h1, h2⟩ := hts y hyc
      exact ⟨⟨⟨θ y, (hnb _ h1).1 (h2.symm ▸ hy)⟩, (hQs _).2 h1⟩, h2⟩
  let u : ↥(Qᶜ) ≃ₜ ↥((𝓡∂ 2).interior P \ a '' sphere 0 (3 / 2)) :=
    hf.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hfr)
  rw [Surface.eulerCharacteristic_sdiff_circle zero_le_one (by norm_num) (by norm_num) ha hai hao
    ((𝓡∂ 2).isOpen_interior hone) hab (hN'.of_homeomorph u),
    ← eulerCharacteristic_eq_of_homeomorph u, hχ, Fintype.card_bool]
  rfl

/-- **A collar of a disc.**  If two disjoint open sets cover the space about a closed disc, less
closed sets off it, and one of them comes near the disc, it contains a collar of it. -/
theorem exists_collar_subset {K : Type} [TopologicalSpace K] {i : EuclideanSpace ℝ (Fin 2) → K}
    (hi : IsOpenEmbedding i) {C U V : Set K} (hC : IsClosed C)
    (hCi : Disjoint C (i '' closedBall 0 1)) (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V)
    (hsub : ∀ v, 1 < ‖v‖ → i v ∉ C → i v ∈ U ∪ V) (hUi : Disjoint U (i '' closedBall 0 1))
    (hcl : (closure U ∩ i '' closedBall 0 1).Nonempty) :
    ∃ ε, 0 < ε ∧ ∀ v, 1 < ‖v‖ → ‖v‖ < 1 + ε → i v ∈ U ∧ i v ∉ C := by
  obtain ⟨ε, hε, hεC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    1).exists_thickening_subset_open (hC.isOpen_compl.preimage hi.continuous)
    fun v hv h => disjoint_left.1 hCi h ⟨v, hv, rfl⟩
  rw [thickening_closedBall hε zero_le_one] at hεC
  let D : Set (EuclideanSpace ℝ (Fin 2)) :=
    (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.1 • p.2) '' (Ioo 1 (1 + ε) ×ˢ sphere 0 1)
  have hD : ∀ v, v ∈ D ↔ 1 < ‖v‖ ∧ ‖v‖ < 1 + ε := fun v => by
    constructor
    · rintro ⟨⟨r, u⟩, ⟨hr, hu⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hu
      simpa [norm_smul, hu, abs_of_pos (zero_lt_one.trans hr.1)] using hr
    · intro hv
      have h0 : ‖v‖ ≠ 0 := (zero_lt_one.trans hv.1).ne'
      exact ⟨(‖v‖, ‖v‖⁻¹ • v), ⟨hv, by simp [norm_smul, h0]⟩, smul_inv_smul₀ h0 v⟩
  have hDp : IsPreconnected (i '' D) := by
    refine (IsPreconnected.image ?_ _ ?_).image _ hi.continuous.continuousOn
    · refine isPreconnected_Ioo.prod (isConnected_sphere ?_ 0 zero_le_one).isPreconnected
      rw [rank_eq_card_basis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
      simp
    · fun_prop
  have hDC : ∀ v ∈ D, i v ∉ C := fun v hv => hεC (mem_ball_zero_iff.2 (by
    linarith [((hD v).1 hv).2]))
  have hDU : i '' D ⊆ U := by
    refine hDp.subset_left_of_subset_union hU hV hd ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact hsub v ((hD v).1 hv).1 (hDC v hv)
    · obtain ⟨_, hx, v, hv, rfl⟩ := hcl
      obtain ⟨_, ⟨w, hw, rfl⟩, hwU⟩ := mem_closure_iff.1 hx _
        (hi.isOpenMap _ (isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (ε := 1 + ε)))
        ⟨v, mem_ball_zero_iff.2 (by linarith [mem_closedBall_zero_iff.1 hv]), rfl⟩
      refine ⟨_, ⟨w, (hD w).2 ⟨?_, mem_ball_zero_iff.1 hw⟩, rfl⟩, hwU⟩
      by_contra! h
      exact disjoint_left.1 hUi hwU ⟨w, mem_closedBall_zero_iff.2 h, rfl⟩
  exact ⟨ε, hε, fun v h1 h2 => ⟨hDU ⟨v, (hD v).2 ⟨h1, h2⟩, rfl⟩, hDC v ((hD v).2 ⟨h1, h2⟩)⟩⟩

/-- The closed unit discs beside the core cover the closed ring about it. -/
theorem mem_ring_iff {K M : Type*} {A : ℂ → M} {i i' : EuclideanSpace ℝ (Fin 2) → K} {ψ : K → M}
    (hinj : Injective i) (hinj' : Injective i') (hd : Disjoint (range i) (range i'))
    (hψi : InjOn ψ {i 0, i' 0}ᶜ) (hψ1 : ∀ v ≠ 0, ψ (i v) = A (capPolar 1 v))
    (hψ2 : ∀ v ≠ 0, ψ (i' v) = A (capPolar (-1) v)) {x : K} (hx : x ∈ ({i 0, i' 0}ᶜ : Set K))
    (hxA : ψ x ∉ A '' sphere 0 (3 / 2)) :
    ψ x ∈ A '' {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} ↔ x ∈ i '' closedBall 0 1 ∪ i' '' closedBall 0 1 := by
  have h1 : (1 : ℝ) * 1 = 1 := one_mul 1
  have h2 : (-1 : ℝ) * -1 = 1 := by norm_num
  constructor
  · rintro ⟨z, ⟨hz1, hz2⟩, hz⟩
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
    have hz3 : ‖z‖ ≠ 3 / 2 := fun h => hxA ⟨z, mem_sphere_zero_iff_norm.2 h, hz⟩
    rcases hz3.lt_or_gt with h | h
    · obtain ⟨v, hv, rfl⟩ := exists_capPolar_eq h2 (by linarith) (by linarith) hz0
      refine Or.inr ⟨v, mem_closedBall_zero_iff.2 ((norm_le_one_iff_capPolar h2 hv).2
        (by linarith)), hψi ?_ hx ((hψ2 v hv).trans hz)⟩
      rintro (h' | h')
      · exact disjoint_left.1 hd ⟨0, h'.symm⟩ ⟨v, rfl⟩
      · exact hv (hinj' h')
    · obtain ⟨v, hv, rfl⟩ := exists_capPolar_eq h1 (by linarith) (by linarith) hz0
      refine Or.inl ⟨v, mem_closedBall_zero_iff.2 ((norm_le_one_iff_capPolar h1 hv).2
        (by linarith)), hψi ?_ hx ((hψ1 v hv).trans hz)⟩
      rintro (h' | h')
      · exact hv (hinj h')
      · exact disjoint_left.1 hd ⟨v, rfl⟩ ⟨0, h'.symm⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · have hv0 : v ≠ 0 := fun h => hx (Or.inl (congrArg i h))
      have h3 := (norm_le_one_iff_capPolar h1 hv0).1 (mem_closedBall_zero_iff.1 hv)
      have h4 := norm_capPolar (σ := 1) (by simp) hv0
      have h5 : 0 ≤ ‖v‖ / √(3 + ‖v‖ ^ 2) := by positivity
      exact ⟨_, ⟨by linarith, by linarith⟩, (hψ1 v hv0).symm⟩
    · have hv0 : v ≠ 0 := fun h => hx (Or.inr (congrArg i' h))
      have h3 := (norm_le_one_iff_capPolar h2 hv0).1 (mem_closedBall_zero_iff.1 hv)
      have h4 := norm_capPolar (σ := -1) (by simp) hv0
      have h5 : 0 ≤ ‖v‖ / √(3 + ‖v‖ ^ 2) := by positivity
      exact ⟨_, ⟨by linarith, by linarith⟩, (hψ2 v hv0).symm⟩

section Page

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}
  {T : Knot.Tube L}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- **The page near a point of the binding** lies in one part, if two disjoint parts cover the open
page less a closed set off the point. -/
theorem exists_mem_of_mem_closure (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    {C U V W W' : Set M} (hC : IsClosed C) (hW : IsOpen W) (hU : U = W ∩ openPage L π)
    (hW' : IsOpen W') (hV : V = W' ∩ openPage L π) (hd : Disjoint U V)
    (hUV : U ∪ V = openPage L π \ C) {q : M} (hq : q ∈ closure U) (hqL : q ∈ ⋃ i, range (L i))
    (hqC : q ∉ C) :
    ∃ (j : Fin n) (t η : ℝ), 0 < η ∧
      ∀ s r : ℝ, |s - t| < η → 0 < r → r < η → T j (s, ((-r : ℝ) : ℂ)) ∈ U := by
  obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hqL
  have hc : Continuous (T j) := (T.contMDiff j).continuous
  obtain ⟨η, hη, hηC⟩ := Metric.isOpen_iff.1 (hC.isOpen_compl.preimage hc) (t, 0)
    (by rw [mem_preimage, T.core]; exact hqC)
  let B : Set M := (fun p : ℝ × ℝ => T j (p.1, ((-p.2 : ℝ) : ℂ))) ''
    (ball t η ×ˢ Ioo 0 η)
  have hBp : IsPreconnected B := by
    refine (IsPreconnected.prod ?_ isPreconnected_Ioo).image _ (by fun_prop)
    rw [Real.ball_eq_Ioo]
    exact isPreconnected_Ioo
  have hBpage : B ⊆ openPage L π := by
    rintro _ ⟨⟨s, r⟩, ⟨-, hr⟩, rfl⟩
    have hr0 : ((-r : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast neg_ne_zero.2 hr.1.ne'
    refine ⟨?_, notMem_iUnion_range_of_ne_zero T j s hr0⟩
    show π (T j (s, ((-r : ℝ) : ℂ))) = -1
    rw [hπ j s _ hr0, Complex.norm_real, norm_neg, Real.norm_of_nonneg hr.1.le, Complex.ofReal_neg,
      neg_div, div_self (by exact_mod_cast hr.1.ne')]
  have hBC : B ⊆ U ∪ V := by
    rw [hUV]
    refine fun x hx => ⟨hBpage hx, ?_⟩
    obtain ⟨⟨s, r⟩, ⟨hs, hr⟩, rfl⟩ := hx
    refine hηC (Prod.dist_eq.trans_lt (max_lt hs ?_))
    simpa [abs_of_pos hr.1] using hr.2
  have hBU : (B ∩ U).Nonempty := by
    obtain ⟨_, ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩, hU'⟩ := mem_closure_iff.1 hq _
      (T.isOpenMap j _ ((isOpen_ball (x := t) (ε := η)).prod (isOpen_ball (x := (0 : ℂ)) (ε := η))))
      ⟨(t, 0), ⟨mem_ball_self hη, mem_ball_self hη⟩, T.core j t⟩
    obtain ⟨-, h1, h2⟩ := hU.le hU'
    have hw0 : w ≠ 0 := by
      rintro rfl
      exact h2 (mem_iUnion.2 ⟨j, s, (T.core j s).symm⟩)
    have hw' : w = ((-‖w‖ : ℝ) : ℂ) := by
      rw [mem_ofPred_eq, hπ j s w hw0, div_eq_iff (by exact_mod_cast norm_ne_zero_iff.2 hw0)] at h1
      rw [h1]
      simp
    rw [hw'] at hU'
    exact ⟨_, ⟨(s, ‖w‖), ⟨hs, norm_pos_iff.2 hw0, mem_ball_zero_iff.1 hw⟩, rfl⟩, hU'⟩
  have hBU' : B ⊆ U := by
    rcases isPreconnected_iff_subset_of_disjoint.1 hBp W W' hW hW'
      (fun x hx => (hBC hx).imp (fun h => (hU.le h).1) fun h => (hV.le h).1)
      (eq_empty_of_forall_notMem fun x ⟨hx, h, h'⟩ =>
        disjoint_left.1 hd (hU.ge ⟨h, hBpage hx⟩) (hV.ge ⟨h', hBpage hx⟩)) with h | h
    · exact fun x hx => hU.ge ⟨h hx, hBpage hx⟩
    · obtain ⟨x, hx, hxU⟩ := hBU
      exact absurd (hV.ge ⟨h hx, hBpage hx⟩) (disjoint_left.1 hd hxU)
  exact ⟨j, t, η, hη, fun s r hs hr hr' => hBU' ⟨(s, r), ⟨hs, hr, hr'⟩, rfl⟩⟩

/-- An injective immersion of an open annulus in a surface is open. -/
theorem isOpen_image_annulus {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
    [IsManifold (𝓡∂ 2) ∞ P] {a : ℂ → P} {s : Set ℂ} (hs : IsOpen s)
    (ha : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ a s)
    (hd : ∀ z ∈ s, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) a z)) : IsOpen (a '' s) := by
  have h : IsLocalDiffeomorphOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ a s := fun z => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ⟨hd z z.2, ?_⟩
    · filter_upwards [hs.mem_nhds z.2] with w hw using ha.contMDiffAt (hs.mem_nhds hw)
    · let D : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) a z).toLinearMap
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D)
        (Complex.finrank_real_complex.trans finrank_euclideanSpace_fin.symm)).1 (hd z z.2)
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [← h.isLocalHomeomorphOn.map_nhds_eq hz]
  exact image_mem_map (hs.mem_nhds hz)

end Page

end FurtherProofs.ContactClass

end
