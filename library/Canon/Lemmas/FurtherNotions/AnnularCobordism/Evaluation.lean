/-
The evaluation of closed dotted surfaces.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Models
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Placement
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Window

/-!
# The evaluation of closed dotted surfaces

The value of a closed dotted surface respects the relations of Bar-Natan, so it gives a linear
function on the endomorphisms of the empty curve.

## Main definitions

* `FurtherNotions.AnnularCobordism.evaluation`: this function.
-/

open Set TopologicalSpace Function Topology AlgebraicTopology Module
open scoped ContDiff

noncomputable section

namespace FurtherNotions.AnnularCobordism

section Window

variable {F F' P P' : Set (ℂ × ℝ)} {e : ℂ × ℝ → ℂ × ℝ}

/-- The space `ℂ × ℝ` has the real dimension `3`. -/
theorem finrank_complex_prod_real : finrank ℝ (ℂ × ℝ) = 3 := by
  rw [finrank_prod, Complex.finrank_real_complex, finrank_self]

/-- A neck in a window is cut inside a compact set: there the Euler characteristic grows by two. -/
theorem exists_isCompact_core (he : IsOpenEmbedding e) (h : e ⁻¹' F = neck) (h' : e ⁻¹' F' = caps)
    (hout : F \ range e = F' \ range e) : ∃ B ⊆ range e, IsCompact B ∧ F \ B = F' \ B ∧
      IsHomologyFinite ↥(F ∩ range e) 4 ∧ IsHomologyFinite ↥(F' ∩ range e) 4 ∧
      IsHomologyFinite ↥(F ∩ Bᶜ ∩ range e) 4 ∧
      eulerCharacteristic ↥(F' ∩ range e) = eulerCharacteristic ↥(F ∩ range e) + 2 := by
  have i : F ∩ range e = e '' neck := by rw [← h, image_preimage_eq_inter_range]
  have i' : F' ∩ range e = e '' caps := by rw [← h', image_preimage_eq_inter_range]
  have hom : ∀ A : Set (ℂ × ℝ), A ≃ₜ ↥(e '' A) := he.isEmbedding.homeomorphImage
  -- the closed cylinder outside which neck and caps agree
  let B₀ : Set (ℂ × ℝ) := Metric.closedBall 0 2 ×ˢ Icc (-(1 / 2)) (1 / 2)
  have hB₀ : IsCompact B₀ := (isCompact_closedBall 0 2).prod isCompact_Icc
  have hn : neck \ B₀ = neck ∩ Prod.snd ⁻¹' {t | 1 / 2 < |t|} := by
    ext ⟨z, t⟩
    refine and_congr_right fun hz => ?_
    have hz : ‖z‖ = 1 := hz
    simp only [B₀, mem_prod, mem_closedBall_zero_iff, hz, ← abs_le, mem_Icc, mem_preimage,
      mem_ofPred_eq, not_and, not_le]
    exact ⟨fun h => h one_le_two, fun h _ => h⟩
  have hc : neck \ B₀ = caps \ B₀ := by
    rw [hn]
    ext ⟨z, t⟩
    constructor
    · rintro ⟨hz, ht⟩
      have hz : ‖z‖ = 1 := hz
      have ht : 1 / 2 < |t| := ht
      refine ⟨by rw [caps, mem_ofPred_eq, capProfile_of_le_abs ht.le, hz, one_pow], fun h => ?_⟩
      exact ht.not_ge (abs_le.2 h.2)
    · rintro ⟨hz, h⟩
      have hz : ‖z‖ ^ 2 = capProfile t := hz
      have ht : 1 / 2 < |t| := by
        by_contra! ht
        refine h ⟨mem_closedBall_zero_iff.2 ?_, abs_le.1 ht⟩
        have := capProfile_le_three t
        nlinarith [norm_nonneg z]
      rw [capProfile_of_le_abs ht.le, pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero] at hz
      exact ⟨hz, ht⟩
  have hsub : ∀ {A A' K K' : Set (ℂ × ℝ)}, e ⁻¹' K = A → e ⁻¹' K' = A' → A \ B₀ ⊆ A' \ B₀ →
      K \ range e ⊆ K' \ range e → K \ e '' B₀ ⊆ K' \ e '' B₀ := by
    rintro _ _ K K' rfl rfl h1 h2 x ⟨hx, hxB⟩
    refine ⟨?_, hxB⟩
    by_cases hxe : x ∈ range e
    · obtain ⟨y, rfl⟩ := hxe
      exact (h1 ⟨hx, fun hy => hxB (mem_image_of_mem e hy)⟩).1
    · exact (h2 ⟨hx, hxe⟩).1
  obtain ⟨f₁, -⟩ := exists_isHomologyFinite_neck isHomologyFinite_ends
  obtain ⟨f₂, χ₂⟩ := exists_isHomologyFinite_neck (T := univ)
    ((isHomologyFinite_of_contractibleSpace (X := ℝ)).of_homeomorph (Homeomorph.Set.univ ℝ).symm)
  obtain ⟨f₃, χ₃⟩ := isHomologyFinite_caps
  rw [preimage_univ, inter_univ] at f₂ χ₂
  refine ⟨e '' B₀, image_subset_range e B₀, hB₀.image he.continuous,
    (hsub h h' hc.le hout.le).antisymm (hsub h' h hc.ge hout.ge), ?_, ?_, ?_, ?_⟩
  · rw [i]
    exact (f₂.of_homeomorph (hom _)).mono (by omega)
  · rw [i']
    exact (f₃.of_homeomorph (hom _)).mono (by omega)
  · rw [inter_right_comm, i, ← sdiff_eq, ← image_sdiff he.injective, hn]
    exact (f₁.of_homeomorph (hom _)).mono (by omega)
  · rw [i, i', ← eulerCharacteristic_eq_of_homeomorph (hom _),
      ← eulerCharacteristic_eq_of_homeomorph (hom _), χ₂, χ₃, zero_add]

/-- **The value of a surface with a neck in a window.** -/
theorem dottedValue_eq_add (hF : IsHypersurface F) (hFc : IsCompact F) (hF' : IsHypersurface F')
    (hFc' : IsCompact F') (he : IsOpenEmbedding e) (h : e ⁻¹' F = neck) (h' : e ⁻¹' F' = caps)
    (hout : F \ range e = F' \ range e) (hP : P.Finite) (hPe : e ⁻¹' P = ∅) {p q : ℂ × ℝ}
    (hp : p ∈ caps) (hp0 : 0 < p.2) (hq : q ∈ caps) (hq0 : q.2 < 0) :
    dottedValue F P = dottedValue F' (insert (e p) P) + dottedValue F' (insert (e q) P) := by
  have i : F ∩ range e = e '' neck := by rw [← h, image_preimage_eq_inter_range]
  have i' : F' ∩ range e = e '' caps := by rw [← h', image_preimage_eq_inter_range]
  obtain ⟨B, hBe, hB, hout', fA, fD, fI, hχ⟩ := exists_isCompact_core he h h' hout
  refine dottedValue_neck finrank_complex_prod_real hF hFc hF' hFc' he.isOpen_range hB.isClosed
    hBe hout' (i ▸ isConnected_neck.image e he.continuous.continuousOn)
    (D₀ := e '' (caps ∩ {q | 0 < q.2})) (D₁ := e '' (caps ∩ {q | q.2 < 0})) ?_
    (isConnected_upperCap.isPreconnected.image e he.continuous.continuousOn)
    (isConnected_lowerCap.isPreconnected.image e he.continuous.continuousOn)
    (mem_image_of_mem e ⟨hp, hp0⟩) (mem_image_of_mem e ⟨hq, hq0⟩) fA fD fI hχ hP ?_
  · rw [i', ← image_union, ← caps_eq_union]
  · rintro K hKP hKe x hx
    obtain ⟨y, rfl⟩ := hKe hx
    exact (notMem_empty y (hPe.le (show y ∈ e ⁻¹' P from hKP hx))).elim

/-- **The value of a surface with a sphere in a window.** -/
theorem dottedValue_eq_mul (hF : IsHypersurface F) (hFc : IsCompact F) (he : IsOpenEmbedding e)
    (h : e ⁻¹' F = sphere) :
    dottedValue F P = dotFactor 2 (P ∩ e '' sphere).ncard * dottedValue (F \ range e) P := by
  have i : F ∩ range e = e '' sphere := by rw [← h, image_preimage_eq_inter_range]
  have hK : IsCompact (e '' sphere) := isCompact_sphere.image he.continuous
  have hn : IsConnected (e '' sphere) := isConnected_sphere.image e he.continuous.continuousOn
  have hR : IsClosed (F \ range e) := hFc.isClosed.sdiff he.isOpen_range
  have hd : Disjoint (e '' sphere) (F \ range e) := disjoint_left.2 fun x hx hx' =>
    hx'.2 (image_subset_range e _ hx)
  have hU : F = e '' sphere ∪ F \ range e := by rw [← i, inter_union_sdiff]
  have hRs : IsHypersurface (F \ range e) :=
    (union_comm _ _ ▸ hU ▸ hF).left_of_union hK.isClosed hd.symm
  conv_lhs => rw [hU]
  rw [dottedValue_union hK.isClosed hR hd
      (by rw [pieces_of_isConnected hn]; exact finite_singleton _)
    (hRs.finite_pieces finrank_complex_prod_real (hFc.of_isClosed_subset hR sdiff_subset)),
    dottedValue_of_isConnected hn,
    ← eulerCharacteristic_eq_of_homeomorph (he.isEmbedding.homeomorphImage sphere),
    eulerCharacteristic_sphere]

end Window

/-! ### The evaluation -/

variable {M : Opens ℂ} {C D : Curve M} {k : Type*} [CommRing k]

/-- A surface between empty curves is compact. -/
theorem DottedSurface.isCompact (hC : C.carrier = ∅) (hD : D.carrier = ∅) (W : DottedSurface C D) :
    IsCompact W.carrier := by
  obtain ⟨K, hK, -, hWK⟩ := W.exists_isCompact
  obtain ⟨ε, hε, h⟩ := W.exists_collar
  refine (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset W.isClosed ?_
  rintro ⟨z, t⟩ hz
  refine ⟨(hWK hz).1, not_lt.1 fun ht => ?_, not_lt.1 fun ht => ?_⟩
  · have := ((h z t).1 (ht.trans hε)).1 hz
    rwa [hC] at this
  · have := ((h z t).2 (by linarith)).1 hz
    rwa [hD] at this

/-- Points that are joined in a surface lie in the same components. -/
theorem mem_iff_of_joinedIn {F K : Set (ℂ × ℝ)} {p q : ℂ × ℝ} (h : JoinedIn F p q)
    (hK : K ∈ pieces F) : p ∈ K ↔ q ∈ K := by
  obtain ⟨x, -, rfl⟩ := hK
  have key : ∀ {p q : ℂ × ℝ}, JoinedIn F p q → p ∈ connectedComponentIn F x →
      q ∈ connectedComponentIn F x := fun h hp => by
    rw [connectedComponentIn_eq hp]
    exact (isPreconnected_range h.somePath.continuous).subset_connectedComponentIn
      ⟨0, h.somePath.source⟩ (range_subset_iff.2 h.somePath_mem) ⟨1, h.somePath.target⟩
  exact ⟨key h, key h.symm⟩

/-- Sets that agree in a window and outside it are equal. -/
theorem eq_of_preimage_eq {X Y : Set (ℂ × ℝ)} {e : ℂ × ℝ → ℂ × ℝ} (h : e ⁻¹' X = e ⁻¹' Y)
    (h' : X \ range e = Y \ range e) : X = Y := by
  rw [← inter_union_sdiff X (range e), ← inter_union_sdiff Y (range e), h',
    ← image_preimage_eq_inter_range, ← image_preimage_eq_inter_range, h]

/-- A dot added in a window. -/
theorem eq_insert_of_preimage_eq {X Y : Set (ℂ × ℝ)} {e : ℂ × ℝ → ℂ × ℝ} (he : Injective e)
    {p : ℂ × ℝ} (hX : e ⁻¹' X = ∅) (hY : e ⁻¹' Y = {p}) (h : X \ range e = Y \ range e) :
    Y = insert (e p) X := by
  refine eq_of_preimage_eq (e := e) ?_ ?_
  · rw [hY, insert_eq, preimage_union, hX, union_empty, ← image_singleton, he.preimage_image]
  · rw [← h, insert_sdiff_of_mem _ (mem_range_self p)]

/-- **The value respects the relations.** -/
theorem linearCombination_dottedValue (hC : C.carrier = ∅) (hD : D.carrier = ∅)
    {x : DottedSurface C D →₀ k} (hx : Relation k x) :
    Finsupp.linearCombination k
      (fun W : DottedSurface C D => (dottedValue W.carrier W.dots : k)) x = 0 := by
  have hs : ∀ W : DottedSurface C D, IsHypersurface W.carrier := fun W => W.isSurfaceAt
  have hc := fun W : DottedSurface C D => W.isCompact hC hD
  have hf := fun W : DottedSurface C D => (hs W).finite_pieces finrank_complex_prod_real (hc W)
  cases hx with
  | isotopy W W' Θ hΘ hW hP =>
    obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
    let h : ℂ × ℝ ≃ₜ ℂ × ℝ :=
      { toFun := Θ 1
        invFun := Θ' 1
        left_inv := fun x => (hinv 1 x).1
        right_inv := fun x => (hinv 1 x).2
        continuous_toFun := (hΘ.contDiff 1).continuous
        continuous_invFun := (hΘ'.contDiff 1).continuous }
    have := dottedValue_image (F := W.carrier) (P := W.dots) h
    rw [show h '' W.carrier = W'.carrier from hW, show h '' W.dots = W'.dots from hP] at this
    simp [this]
  | dot W W' P p q hWW hpq hp hq hW hW' =>
    have hPf : P.Finite := W.finite_dots.subset (hW ▸ subset_insert p P)
    have : dottedValue W.carrier W.dots = dottedValue W'.carrier W'.dots := by
      rw [← hWW, hW, hW']
      refine dottedValue_congr fun K hK => ?_
      by_cases h : p ∈ K
      · rw [insert_inter_of_mem h, insert_inter_of_mem ((mem_iff_of_joinedIn hpq hK).1 h),
          ncard_insert_of_notMem (fun h => hp h.1) (hPf.inter_of_left K),
          ncard_insert_of_notMem (fun h => hq h.1) (hPf.inter_of_left K)]
      · rw [insert_inter_of_notMem h,
          insert_inter_of_notMem (mt (mem_iff_of_joinedIn hpq hK).2 h)]
    simp [this]
  | twoDots W p q hp hq hne hpq =>
    have hp' : p ∈ W.carrier := (W.dots_subset hp).1
    have hK : connectedComponentIn W.carrier p ∈ pieces W.carrier := mem_image_of_mem _ hp'
    have hpK : p ∈ connectedComponentIn W.carrier p := mem_connectedComponentIn hp'
    have : dottedValue W.carrier W.dots = 0 := by
      refine dottedValue_eq_zero (hf W) hK ?_
      rw [← ncard_pair hne]
      exact ncard_le_ncard (insert_subset_iff.2 ⟨⟨hp, hpK⟩, singleton_subset_iff.2
        ⟨hq, (mem_iff_of_joinedIn hpq hK).1 hpK⟩⟩) (W.finite_dots.inter_of_left _)
    simp [this]
  | neck W W₁ W₂ e he p q hp hq hW hW₁ hW₂ h₁ h₂ =>
    have hcar : W₁.carrier = W₂.carrier :=
      eq_of_preimage_eq (hW₁.1.trans hW₂.1.symm) (h₁.1.symm.trans h₂.1)
    have hd₁ := eq_insert_of_preimage_eq he.injective hW.2 hW₁.2 h₁.2
    have hd₂ := eq_insert_of_preimage_eq he.injective hW.2 hW₂.2 h₂.2
    have hp' : p ∈ caps := hW₁.1.le (W₁.dots_subset (hW₁.2.ge rfl)).1
    have hq' : q ∈ caps := hW₂.1.le (W₂.dots_subset (hW₂.2.ge rfl)).1
    have := dottedValue_eq_add (hs W) (hc W) (hs W₁) (hc W₁) he.isOpenEmbedding hW.1 hW₁.1 h₁.1
      W.finite_dots hW.2 hp' hp hq' hq
    rw [← hd₁, ← hd₂] at this
    simp [this, ← hcar]
  | sphere W e he hW =>
    have : dottedValue W.carrier W.dots = 0 := by
      rw [dottedValue_eq_mul (hs W) (hc W) he.isOpenEmbedding hW.1, ← image_preimage_inter,
        hW.2, empty_inter, image_empty, ncard_empty]
      simp [dotFactor]
    simp [this]
  | dottedSphere W W' e he p hW hW' h =>
    have : dottedValue W.carrier W.dots = dottedValue W'.carrier W'.dots := by
      have hp : p ∈ sphere := hW.1.le (W.dots_subset (hW.2.ge rfl)).1
      have hR : W'.carrier = W.carrier \ range e := by
        rw [h.1]
        refine (sdiff_eq_left.2 (disjoint_left.2 ?_)).symm
        rintro _ hx ⟨y, rfl⟩
        exact hW'.1.le hx
      rw [dottedValue_eq_mul (hs W) (hc W) he.isOpenEmbedding hW.1, ← image_preimage_inter,
        hW.2, singleton_inter_of_mem hp, image_singleton, ncard_singleton, ← hR]
      rw [show dotFactor 2 1 = 1 by simp [dotFactor], one_mul]
      refine dottedValue_congr fun K hK => congrArg ncard ?_
      have hKe : K ⊆ (range e)ᶜ := fun x hx => (hR.le (subset_of_mem_pieces hK hx)).2
      ext x
      refine and_congr_left fun hx => ?_
      exact ⟨fun hd => (h.2.le ⟨hd, hKe hx⟩).1, fun hd => (h.2.ge ⟨hd, hKe hx⟩).1⟩
    simp [this]

/-- **The evaluation** of the morphisms between empty curves. -/
def evaluation (k : Type*) [CommRing k] (hC : C.carrier = ∅) (hD : D.carrier = ∅) :
    Mor k C D →ₗ[k] k :=
  lift (fun W => (dottedValue W.carrier W.dots : k)) fun _ hx =>
    linearCombination_dottedValue hC hD hx

end FurtherNotions.AnnularCobordism
