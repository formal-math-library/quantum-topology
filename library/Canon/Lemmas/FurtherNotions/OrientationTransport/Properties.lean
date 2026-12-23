/-
Properties of the orientation transport.
-/
import Canon.Lemmas.FurtherNotions.OrientationTransport.Uniqueness

/-!
# Properties of the orientation transport

The orientation transport along paths of self-adjoint Fredholm operators is one for a constant path,
it is multiplicative under the concatenation of paths, and it does not change under homotopies with
fixed ends.

## Main results

* `FurtherNotions.OrientationTransport.isOrientationTransport_const_iff`: constant paths.
* `FurtherNotions.OrientationTransport.IsOrientationTransport.append`: concatenation.
* `FurtherNotions.OrientationTransport.isOrientationTransport_iff_of_homotopy`: homotopies.
-/

open Module Set Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace FurtherNotions.OrientationTransport

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] {j T : X →L[ℝ] 𝓗}
  {F : ℝ → X →L[ℝ] 𝓗} {α β γ : ℝ} {ε ε' : ℤ} {V : Submodule ℝ 𝓗} {n : ℕ}

/-- The orientation transport along a constant path is one. -/
theorem isOrientationTransport_const_iff (hαβ : α ≤ β) (h : IsSelfAdjointFredholm j T) :
    IsOrientationTransport j (fun _ => T) hαβ ε ↔ ε = 1 := by
  suffices key : IsOrientationTransport j (fun _ => T) hαβ 1 from
    ⟨fun h' => h'.unique key, fun h' => h' ▸ key⟩
  have hα := left_mem_Icc.2 hαβ
  have := h.completeSpace
  have hF : ContinuousOn (fun _ : ℝ => T) (Icc α β) := continuousOn_const
  obtain ⟨V, hfin, hV⟩ := exists_stabiliser hF fun _ _ => h
  obtain ⟨G, -, hG⟩ := exists_continuousOn_isFrame hαβ hF (fun _ _ => h) hV rfl
  obtain ⟨r, hr0, hr⟩ := (hG α hα).exists_hasFrameValue h (hV α hα) (finBasis ℝ V)
  have key := HasFrameValue.isOrientationTransport (G := fun _ => G α) hαβ hF (fun _ _ => h) hV
    continuousOn_const (fun _ _ => hG α hα) hr hr
  rwa [div_self hr0, sign_one] at key

/-- The orientation transport is multiplicative under the concatenation of paths. -/
theorem IsOrientationTransport.append {hαβ : α ≤ β} {hβγ : β ≤ γ}
    (h : IsOrientationTransport j F hαβ ε) (h' : IsOrientationTransport j F hβγ ε') :
    IsOrientationTransport j F (hαβ.trans hβγ) (ε * ε') := by
  have hun : Icc α γ = Icc α β ∪ Icc β γ := (Icc_union_Icc_eq_Icc hαβ hβγ).symm
  have hF : ContinuousOn F (Icc α γ) := by
    rw [hun]
    exact h.1.union_of_isClosed h'.1 isClosed_Icc isClosed_Icc
  have hreg : ∀ t ∈ Icc α γ, IsSelfAdjointFredholm j (F t) := by
    rw [hun]
    exact fun t ht => ht.elim (h.2.1 t) (h'.2.1 t)
  have := (hreg α (left_mem_Icc.2 (hαβ.trans hβγ))).completeSpace
  obtain ⟨δ, hδ⟩ := exists_isOrientationTransport (hαβ.trans hβγ) hF hreg
  obtain ⟨V, n, v, G, r, hV, hG, hr, -⟩ := hδ.exists_frame
  have hGf : ∀ t ∈ Icc α γ, IsFrame (F t) V (G t) := fun t ht =>
    (hr t ht).2.imp fun b ⟨_, hb, _⟩ => hb
  have hα := left_mem_Icc.2 (hαβ.trans hβγ)
  have hβ : β ∈ Icc α γ := ⟨hαβ, hβγ⟩
  have hγ := right_mem_Icc.2 (hαβ.trans hβγ)
  have h1 : Icc α β ⊆ Icc α γ := Icc_subset_Icc_right hβγ
  have h2 : Icc β γ ⊆ Icc α γ := Icc_subset_Icc_left hαβ
  have e1 := h.unique ((hr α hα).2.isOrientationTransport hαβ h.1 h.2.1 (fun t ht => hV t (h1 ht))
    (hG.mono h1) (fun t ht => hGf t (h1 ht)) (hr β hβ).2)
  have e2 := h'.unique ((hr β hβ).2.isOrientationTransport hβγ h'.1 h'.2.1
    (fun t ht => hV t (h2 ht)) (hG.mono h2) (fun t ht => hGf t (h2 ht)) (hr γ hγ).2)
  have e3 := (hr α hα).2.isOrientationTransport (hαβ.trans hβγ) hF hreg hV hG hGf (hr γ hγ).2
  rwa [e1, e2, ← SignType.coe_mul, ← sign_mul, mul_comm, div_mul_div_cancel₀ (hr β hβ).1]

/-- The scalar products of a pair with the vectors of a frame, in the Hilbert space. -/
def frameProducts (j : X →L[ℝ] 𝓗) (w : Fin n → X × V) : X × V →L[ℝ] (Fin n → ℝ) :=
  ∑ i, ContinuousLinearMap.toSpanSingleton ℝ (Pi.single i 1) ∘L
    (innerSL ℝ (j (w i).1) ∘L j ∘L ContinuousLinearMap.fst ℝ X V +
      innerSL ℝ (w i).2 ∘L ContinuousLinearMap.snd ℝ X V)

omit [CompleteSpace 𝓗] in
theorem frameProducts_apply (w : Fin n → X × V) (a : X × V) (i : Fin n) :
    frameProducts j w a i = ⟪j (w i).1, j a.1⟫ + ⟪(w i).2, a.2⟫ := by
  simp [frameProducts, Pi.single_apply, Finset.sum_add_distrib]

omit [CompleteSpace 𝓗] in
theorem continuous_frameProducts : Continuous (frameProducts j : (Fin n → X × V) → _) := by
  refine continuous_finsetSum _ fun i _ => continuous_const.clm_comp ?_
  refine Continuous.add ?_ ?_
  · exact ((innerSL ℝ).continuous.comp (by fun_prop)).clm_comp continuous_const
  · exact ((innerSL ℝ).continuous.comp (by fun_prop)).clm_comp continuous_const

omit [CompleteSpace 𝓗] in
/-- The stabilised operator and the products with a frame of its kernel. -/
theorem bijective_prod_frameProducts (hj : Function.Injective j)
    (hV : Function.Surjective (stabilised T V)) {w : Fin n → X × V} (hw : IsFrame T V w) :
    Function.Bijective ((stabilised T V).prod (frameProducts j w)) := by
  obtain ⟨b, hb⟩ := hw
  have h0 : ∀ a ∈ stabilisedKer T V, frameProducts j w a = 0 → a = 0 := fun a ha h => by
    have h1 : ∀ c ∈ stabilisedKer T V, ⟪j c.1, j a.1⟫ + ⟪c.2, a.2⟫ = 0 := fun c hc => by
      have h2 := congrArg (stabilisedKer T V).subtype (b.sum_repr ⟨c, hc⟩)
      rw [map_sum] at h2
      have h3 : ∑ i, b.repr ⟨c, hc⟩ i • w i = c := (Finset.sum_congr rfl fun i _ => by
        rw [map_smul, Submodule.subtype_apply, hb]).trans h2
      rw [← h3, Prod.fst_sum, Prod.snd_sum, map_sum, sum_inner, sum_inner, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      have h4 := congrFun h i
      rw [frameProducts_apply, Pi.zero_apply] at h4
      rw [Prod.smul_fst, Prod.smul_snd, map_smul, inner_smul_left, inner_smul_left, ← mul_add, h4,
        mul_zero]
    have h2 := h1 a ha
    have h3 : ⟪j a.1, j a.1⟫ = 0 ∧ ⟪a.2, a.2⟫ = 0 :=
      (add_eq_zero_iff_of_nonneg real_inner_self_nonneg real_inner_self_nonneg).1 h2
    exact Prod.ext (hj ((inner_self_eq_zero.1 h3.1).trans (map_zero j).symm))
      (inner_self_eq_zero.1 h3.2)
  have := Module.Finite.of_basis b
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha =>
    h0 a (congrArg Prod.fst ha) (congrArg Prod.snd ha), fun ⟨y, c⟩ => ?_⟩
  have h1 : Function.Surjective ((frameProducts j w : X × V →ₗ[ℝ] (Fin n → ℝ)).domRestrict
      (stabilisedKer T V)) := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
        rw [finrank_eq_of_basis b, finrank_fin_fun])).1
          ((injective_iff_map_eq_zero _).2 fun a ha => Subtype.ext (h0 a a.2 ha))
  obtain ⟨a, rfl⟩ := hV y
  obtain ⟨k, hk⟩ := h1 (c - frameProducts j w a)
  refine ⟨a + k, Prod.ext ?_ ?_⟩
  · change stabilised T V (a + k) = stabilised T V a
    rw [map_add, show stabilised T V k = 0 from k.2, add_zero]
  · change frameProducts j w (a + k) = c
    rw [map_add, show frameProducts j w k = c - frameProducts j w a from hk, add_sub_cancel]

omit [CompleteSpace 𝓗] in
/-- The frame of the kernel of a stabilised operator which is dual to given functionals. -/
theorem isFrame_inverse {m : X × V →L[ℝ] (Fin n → ℝ)} {g : (X × V) ≃L[ℝ] 𝓗 × (Fin n → ℝ)}
    (hg : (g : X × V →L[ℝ] 𝓗 × (Fin n → ℝ)) = (stabilised T V).prod m) :
    Function.Surjective (stabilised T V) ∧
      IsFrame T V fun i => ((stabilised T V).prod m).inverse (0, Pi.single i 1) := by
  have hS : ∀ a, g a = (stabilised T V a, m a) := fun a =>
    congrArg (fun f : X × V →L[ℝ] 𝓗 × (Fin n → ℝ) => f a) hg
  have hS0 : ∀ c, stabilised T V (g.symm (0, c)) = 0 ∧ m (g.symm (0, c)) = c := fun c => by
    have h2 := hS (g.symm (0, c))
    rw [g.apply_symm_apply] at h2
    exact ⟨(congrArg Prod.fst h2).symm, (congrArg Prod.snd h2).symm⟩
  refine ⟨fun y => ⟨g.symm (y, 0), ?_⟩, ?_⟩
  · have h2 := hS (g.symm (y, 0))
    rw [g.apply_symm_apply] at h2
    exact (congrArg Prod.fst h2).symm
  let f : stabilisedKer T V ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.ofBijective
    ((m : X × V →ₗ[ℝ] (Fin n → ℝ)) ∘ₗ (stabilisedKer T V).subtype)
    ⟨(injective_iff_map_eq_zero _).2 fun a ha => Subtype.ext (by
      have h2 : g a = 0 := (hS a).trans (Prod.ext_iff.2 ⟨LinearMap.mem_ker.1 a.2, (ha : m a = 0)⟩)
      exact g.injective (h2.trans (map_zero g).symm)),
      fun c => ⟨⟨g.symm (0, c), (hS0 c).1⟩, (hS0 c).2⟩⟩
  refine ⟨Basis.ofEquivFun f, fun i => ?_⟩
  have h2 : Basis.ofEquivFun f i = ⟨g.symm (0, Pi.single i 1), (hS0 _).1⟩ := by
    refine f.injective ?_
    rw [Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply]
    exact (hS0 _).2.symm
  rw [← hg, ContinuousLinearMap.inverse_equiv]
  exact congrArg Subtype.val h2

omit [CompleteSpace 𝓗] in
/-- Stabilised operators with further functionals depend continuously on the operators. -/
theorem continuousOn_prod_stabilised {I : Set ℝ} (hF : ContinuousOn F I)
    {m : ℝ → X × V →L[ℝ] (Fin n → ℝ)} (hm : ContinuousOn m I) :
    ContinuousOn (fun t => (stabilised (F t) V).prod (m t)) I := by
  have h : (fun t => (stabilised (F t) V).prod (m t)) = fun t =>
      ContinuousLinearMap.inl ℝ 𝓗 (Fin n → ℝ) ∘L stabilised (F t) V +
        ContinuousLinearMap.inr ℝ 𝓗 (Fin n → ℝ) ∘L m t := by
    funext t
    ext a <;> simp
  rw [h]
  exact (continuousOn_const.clm_comp (continuous_stabilised.comp_continuousOn hF)).add
    (continuousOn_const.clm_comp hm)

omit [CompleteSpace 𝓗] in
/-- Stabilised operators are as near to each other as the operators. -/
theorem norm_prod_stabilised_sub_le {S : X →L[ℝ] 𝓗} (m : X × V →L[ℝ] (Fin n → ℝ)) :
    ‖(stabilised S V).prod m - (stabilised T V).prod m‖ ≤ ‖S - T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a => ?_
  have h1 : ((stabilised S V).prod m - (stabilised T V).prod m) a = ((S - T) a.1, 0) := by
    simp [stabilised]
  rw [h1, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le a) (norm_nonneg _))

/-- Paths near to the path `F` with the same ends have the same orientation transport. -/
theorem IsOrientationTransport.exists_near {hαβ : α ≤ β} (h : IsOrientationTransport j F hαβ ε) :
    ∃ δ > 0, ∀ F' : ℝ → X →L[ℝ] 𝓗, ContinuousOn F' (Icc α β) →
      (∀ t ∈ Icc α β, IsSelfAdjointFredholm j (F' t)) → (∀ t ∈ Icc α β, ‖F' t - F t‖ < δ) →
        F' α = F α → F' β = F β → IsOrientationTransport j F' hαβ ε := by
  have hα := left_mem_Icc.2 hαβ
  have hβ := right_mem_Icc.2 hαβ
  have hF := h.1
  have hreg := h.2.1
  have := (hreg α hα).completeSpace
  obtain ⟨V, n, v, G, r, hV, hG, hr, -⟩ := h.exists_frame
  have hfin : FiniteDimensional ℝ V := Module.Finite.of_basis v
  have hcV : CompleteSpace V := FiniteDimensional.complete ℝ V
  let m : ℝ → X × V →L[ℝ] (Fin n → ℝ) := fun t => frameProducts j (G t)
  have hm : ContinuousOn m (Icc α β) := continuous_frameProducts.comp_continuousOn hG
  have hK : (fun t => (stabilised (F t) V).prod (m t)) '' Icc α β ⊆
      range ((↑) : ((X × V) ≃L[ℝ] 𝓗 × (Fin n → ℝ)) → X × V →L[ℝ] 𝓗 × (Fin n → ℝ)) := by
    rintro _ ⟨t, ht, rfl⟩
    have h1 := bijective_prod_frameProducts (hreg t ht).injective (hV t ht)
      ((hr t ht).2.imp fun b ⟨_, hb, _⟩ => hb)
    exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 h1.1)
      (LinearMap.range_eq_top.2 h1.2), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
  obtain ⟨δ, hδ, hδK⟩ := (isCompact_Icc.image_of_continuousOn (continuousOn_prod_stabilised hF
    hm)).exists_thickening_subset_open (ContinuousLinearEquiv.isOpen (𝕜 := ℝ)) hK
  have key : ∀ F' : ℝ → X →L[ℝ] 𝓗, ContinuousOn F' (Icc α β) → (∀ t ∈ Icc α β, ‖F' t - F t‖ < δ) →
      ContinuousOn (fun t i => ((stabilised (F' t) V).prod (m t)).inverse (0, Pi.single i 1) :
        ℝ → Fin n → X × V) (Icc α β) ∧ ∀ t ∈ Icc α β, Function.Surjective (stabilised (F' t) V) ∧
          IsFrame (F' t) V fun i => ((stabilised (F' t) V).prod (m t)).inverse
            (0, Pi.single i 1) := by
    intro F' hF' hd
    have h1 : ∀ t ∈ Icc α β, ∃ g : (X × V) ≃L[ℝ] 𝓗 × (Fin n → ℝ),
        (g : X × V →L[ℝ] 𝓗 × (Fin n → ℝ)) = (stabilised (F' t) V).prod (m t) := fun t ht =>
      hδK (Metric.mem_thickening_iff.2 ⟨_, mem_image_of_mem _ ht,
        (dist_eq_norm _ _).trans_lt ((norm_prod_stabilised_sub_le (m t)).trans_lt (hd t ht))⟩)
    refine ⟨continuousOn_pi.2 fun i t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨g, hg⟩ := h1 t ht
      have h2 := (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) g).continuousAt
      rw [hg] at h2
      exact (ContinuousAt.comp_continuousWithinAt (f := fun t => (stabilised (F' t) V).prod (m t))
        h2 (continuousOn_prod_stabilised hF' hm t ht)).clm_apply continuousWithinAt_const
    · obtain ⟨g, hg⟩ := h1 t ht
      exact isFrame_inverse hg
  have hF0 := key F hF fun t _ => by rwa [sub_self, norm_zero]
  obtain ⟨r₀, -, h₀⟩ := (hF0.2 α hα).2.exists_hasFrameValue (hreg α hα) (hV α hα) v
  obtain ⟨r₁, -, h₁⟩ := (hF0.2 β hβ).2.exists_hasFrameValue (hreg β hβ) (hV β hβ) v
  refine ⟨δ, hδ, fun F' hF' hreg' hd eα eβ => ?_⟩
  have hF1 := key F' hF' hd
  rw [h.unique (h₀.isOrientationTransport hαβ hF hreg hV hF0.1 (fun t ht => (hF0.2 t ht).2) h₁)]
  rw [← eα] at h₀
  rw [← eβ] at h₁
  exact h₀.isOrientationTransport hαβ hF' hreg' (fun t ht => (hF1.2 t ht).1) hF1.1
    (fun t ht => (hF1.2 t ht).2) h₁

/-- The orientation transport does not change under a homotopy with fixed ends. -/
theorem isOrientationTransport_iff_of_homotopy (hαβ : α ≤ β) {H : ℝ → ℝ → X →L[ℝ] 𝓗}
    (hH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Icc 0 1 ×ˢ Icc α β))
    (hreg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc α β, IsSelfAdjointFredholm j (H u t))
    (hα : ∀ u ∈ Icc (0 : ℝ) 1, H u α = H 0 α) (hβ : ∀ u ∈ Icc (0 : ℝ) 1, H u β = H 0 β) :
    IsOrientationTransport j (H 0) hαβ ε ↔ IsOrientationTransport j (H 1) hαβ ε := by
  have hsec : ∀ u ∈ Icc (0 : ℝ) 1, ContinuousOn (H u) (Icc α β) := fun u hu =>
    hH.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht => ⟨hu, ht⟩
  refine isPreconnected_Icc.induction₂ (fun u u' : ℝ => ∀ ε : ℤ,
    IsOrientationTransport j (H u) hαβ ε ↔ IsOrientationTransport j (H u') hαβ ε)
    (fun u hu => ?_) (fun _ _ _ _ _ _ h h' ε => (h ε).trans (h' ε)) (fun _ _ _ _ h ε => (h ε).symm)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) ε
  obtain ⟨δ, hδ⟩ := exists_isOrientationTransport hαβ (hsec u hu) (hreg u hu)
  obtain ⟨d, hd, hnear⟩ := hδ.exists_near
  have h1 : ∀ᶠ u' in 𝓝 u, ∀ t ∈ Icc α β, u' ∈ Icc (0 : ℝ) 1 → t ∈ Icc α β →
      ‖H u' t - H u t‖ < d := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have h2 : ContinuousWithinAt (fun p : ℝ × ℝ => ‖H p.1 p.2 - H u p.2‖) (Icc 0 1 ×ˢ Icc α β)
        (u, t) := ((hH.sub ((hsec u hu).comp continuousOn_snd fun p hp => hp.2)).norm) _ ⟨hu, ht⟩
    have h3 := h2.tendsto.eventually_lt_const (u := d) (by simpa using hd)
    rw [eventually_nhdsWithin_iff] at h3
    exact h3.mono fun p hp h h' => hp ⟨h, h'⟩
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with u' hu' hmem ε
  have h2 := hnear (H u') (hsec u' hmem) (hreg u' hmem) (fun t ht => hu' t ht hmem ht)
    ((hα u' hmem).trans (hα u hu).symm) ((hβ u' hmem).trans (hβ u hu).symm)
  exact ⟨fun h => h.unique hδ ▸ h2, fun h => h.unique h2 ▸ hδ⟩

end FurtherNotions.OrientationTransport
