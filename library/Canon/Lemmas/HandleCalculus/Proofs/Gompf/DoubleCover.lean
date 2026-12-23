/-
Double covers of open parts of a closed four-manifold: existence.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.CellRegular
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.EtaleDouble
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.RootCover

/-!
# Existence of double covers

Let `v` be a map from an open part `O` of a closed oriented four-manifold `M` to the circle, which
has no square root on the connected compact set `K` in `O`.  The cover of `K` by the square roots is
connected, and the cover of a neighbourhood of `K` is an open part of a connected closed oriented
four-manifold: the double of a compact region of the cover.

## Main results

* `HandleCalculus.Gompf.isLocalHomeomorph_rootCover`: the cover is a local homeomorphism.
* `HandleCalculus.Gompf.isPreconnected_rootCover`: connected parts of the cover.
* `HandleCalculus.Gompf.exists_rootCover`: the cover as a part of a closed four-manifold.
-/

open Set Function Topology
open HandleCalculus.Wall (ClosedFour TurnBounds)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

section Cover

variable {X : Type*} [TopologicalSpace X] {O K : Set X} {v : X → Circle}

/-- The cover by the square roots of a map to the circle is a local homeomorphism. -/
theorem isLocalHomeomorph_rootCover (hO : IsOpen O) (hv : ContinuousOn v O) :
    IsLocalHomeomorph fun q : {q : X × Circle // q.1 ∈ O ∧ q.2 ^ 2 = v q.1} => q.1.1 := by
  classical
  let C := {q : X × Circle // q.1 ∈ O ∧ q.2 ^ 2 = v q.1}
  refine .mk _ fun q₀ => ?_
  let w : X → ℂ := fun x => ((v x / v q₀.1.1 : Circle) : ℂ)
  let U : Set X := O ∩ w ⁻¹' Complex.slitPlane
  have hwc : ContinuousOn w O :=
    continuous_subtype_val.comp_continuousOn (hv.div' continuousOn_const)
  have hU : IsOpen U := hwc.isOpen_inter_preimage hO Complex.isOpen_slitPlane
  let s : X → Circle := fun x => q₀.1.2 * Circle.exp (Complex.arg (w x) / 2)
  have hs : ContinuousOn s U := continuousOn_const.mul (Circle.exp.continuous.comp_continuousOn
    (ContinuousOn.div_const (fun x hx => (Complex.continuousAt_arg hx.2).comp_continuousWithinAt
      ((hwc x hx.1).mono inter_subset_left)) 2))
  have hsv : ∀ x, s x ^ 2 = v x := fun x => by
    have h1 : Circle.exp (Complex.arg (w x)) = v x / v q₀.1.1 := Circle.exp_arg _
    rw [mul_pow, sq (Circle.exp _), ← Circle.exp_add, add_halves, h1, q₀.2.2, mul_div_cancel]
  let S : Set C := {q | q.1.1 ∈ U ∧ q.1.2 = s q.1.1}
  have hS : S = {q : C | q.1.1 ∈ U} ∩
      (fun q => ((q.1.2 / s q.1.1 : Circle) : ℂ).re) ⁻¹' Ioi 0 := by
    ext q
    refine and_congr_right fun hq => ⟨fun h => ?_, fun h => ?_⟩
    · rw [mem_preimage, h, div_self']
      simp
    · have h1 : ((q.1.2 / s q.1.1 : Circle) : ℂ) ^ 2 = 1 := by
        rw [← Circle.coe_pow, div_pow, q.2.2, hsv, div_self', Circle.coe_one]
      rcases sq_eq_one_iff.1 h1 with h2 | h2
      · exact div_eq_one.1 (Circle.coe_eq_one.1 h2)
      · rw [mem_preimage, h2] at h
        norm_num at h
  refine ⟨{ toFun := fun q => q.1.1
            invFun := fun x => if hx : x ∈ U then ⟨(x, s x), hx.1, hsv x⟩ else q₀
            source := S
            target := U
            map_source' := fun q hq => hq.1
            map_target' := fun x hx => ?_
            left_inv' := fun q hq => ?_
            right_inv' := fun x hx => ?_
            open_source := ?_
            open_target := hU
            continuousOn_toFun := (by fun_prop : Continuous fun q : C => q.1.1).continuousOn
            continuousOn_invFun := ?_ }, ?_, fun _ _ => rfl⟩
  · rw [dif_pos hx]
    exact ⟨hx, rfl⟩
  · rw [dif_pos hq.1]
    exact Subtype.ext (Prod.ext rfl hq.2.symm)
  · rw [dif_pos hx]
  · refine IsInducing.subtypeVal.continuousOn_iff.2
      ((continuousOn_id.prodMk hs).congr fun x hx => ?_)
    rw [comp_apply, dif_pos hx]
    rfl
  · have h1 : ContinuousOn (fun q : C => q.1.2 / s q.1.1) {q : C | q.1.1 ∈ U} :=
      ContinuousOn.div' (by fun_prop) (hs.comp (by fun_prop) fun q hq => hq)
    rw [hS]
    exact (Complex.continuous_re.comp_continuousOn (continuous_subtype_val.comp_continuousOn
      h1)).isOpen_inter_preimage (hU.preimage (by fun_prop)) isOpen_Ioi
  · have hw : w q₀.1.1 = 1 := by simp [w]
    refine ⟨⟨q₀.2.1, ?_⟩, ?_⟩
    · rw [mem_preimage, hw]
      exact Complex.one_mem_slitPlane
    · simp [s, hw]

/-- The square roots of a point of the circle. -/
theorem eq_or_eq_neg_of_sq_eq {r r' : Circle} (h : r' ^ 2 = r ^ 2) : r' = r ∨ r' = -r := by
  have h1 : (r' : ℂ) ^ 2 = (r : ℂ) ^ 2 := by rw [← Circle.coe_pow, h, Circle.coe_pow]
  exact (sq_eq_sq_iff_eq_or_eq_neg.1 h1).imp (fun h => Circle.ext h) fun h => Circle.ext h

/-- The cover over a compact set is compact. -/
theorem isCompact_rootCover [T2Space X] (hKc : IsCompact K) (hv : ContinuousOn v K) :
    IsCompact {q : X × Circle | q.1 ∈ K ∧ q.2 ^ 2 = v q.1} := by
  have h1 : IsClosed ((K ×ˢ univ) ∩ (fun q : X × Circle => q.2 ^ 2 / v q.1) ⁻¹' {1}) :=
    (ContinuousOn.div' (by fun_prop) (hv.comp (by fun_prop)
      fun q hq => hq.1)).preimage_isClosed_of_isClosed
      (hKc.isClosed.prod isClosed_univ) isClosed_singleton
  refine (hKc.prod isCompact_univ).of_isClosed_subset ?_ fun q hq => ⟨hq.1, trivial⟩
  convert h1 using 1
  ext q
  simp [div_eq_one]

/-- The cover over a connected compact set on which the map has no square root is connected. -/
theorem isPreconnected_rootCover [T2Space X] (hKc : IsCompact K) (hK : IsPreconnected K)
    (hv : ContinuousOn v K) (hr : ¬∃ r : X → Circle, ContinuousOn r K ∧ ∀ x ∈ K, r x ^ 2 = v x) :
    IsPreconnected {q : X × Circle | q.1 ∈ K ∧ q.2 ^ 2 = v q.1} := by
  set P := {q : X × Circle | q.1 ∈ K ∧ q.2 ^ 2 = v q.1}
  have hPc : IsCompact P := isCompact_rootCover hKc hv
  have heq : ∀ {x : X} {r r' : Circle}, (x, r) ∈ P → (x, r') ∈ P → r' = r ∨ r' = -r :=
    fun h h' => eq_or_eq_neg_of_sq_eq (h'.2.trans h.2.symm)
  have hex : ∀ x ∈ K, ∃ r : Circle, (x, r) ∈ P := fun x hx =>
    ⟨Circle.exp (Complex.arg (v x) / 2), hx, by
      rw [sq, ← Circle.exp_add, add_halves, Circle.exp_arg]⟩
  have key : ∀ U V : Set (X × Circle), IsClosed U → IsClosed V → P ⊆ U ∪ V → Disjoint U V →
      (P ∩ U).Nonempty → ∀ x ∈ K, ∃ r : Circle, (x, r) ∈ P ∩ U := by
    intro U V hU hV hUV hd ⟨q₀, hq₀⟩
    have h2 : ∀ {x : X} {r r' : Circle}, (x, r) ∈ P ∩ U →
        (x, r') ∈ P ∩ (V ∩ {q | (q.1, -q.2) ∈ V}) → False := fun h h' => by
      rcases heq h'.1 h.1 with rfl | rfl
      · exact disjoint_left.1 hd h.2 h'.2.1
      · exact disjoint_left.1 hd h.2 h'.2.2
    have h3 : K ⊆ Prod.fst '' (P ∩ U) ∪ Prod.fst '' (P ∩ (V ∩ {q | (q.1, -q.2) ∈ V})) := by
      intro x hx
      obtain ⟨r, hr⟩ := hex x hx
      have hr' : (x, -r) ∈ P := ⟨hx, by rw [neg_sq]; exact hr.2⟩
      rcases hUV hr with h | h
      · exact .inl ⟨_, ⟨hr, h⟩, rfl⟩
      · rcases hUV hr' with h' | h'
        · exact .inl ⟨_, ⟨hr', h'⟩, rfl⟩
        · exact .inr ⟨_, ⟨hr, h, h'⟩, rfl⟩
    rcases (isPreconnected_iff_subset_of_fully_disjoint_closed hKc.isClosed).1 hK _ _
      ((hPc.inter_right hU).image continuous_fst).isClosed
      ((hPc.inter_right (hV.inter (hV.preimage (by fun_prop)))).image continuous_fst).isClosed
      h3 (disjoint_left.2 fun x ⟨⟨_, r⟩, hr, hx⟩ ⟨⟨_, r'⟩, hr', hx'⟩ => by
        subst hx
        subst hx'
        exact h2 hr hr') with h1 | h1
    · intro x hx
      obtain ⟨⟨_, r⟩, hr, rfl⟩ := h1 hx
      exact ⟨r, hr⟩
    · obtain ⟨⟨x, r'⟩, hr', hx⟩ := h1 hq₀.1.1
      obtain rfl : x = q₀.1 := hx
      exact (h2 hq₀ hr').elim
  refine (isPreconnected_iff_subset_of_fully_disjoint_closed hPc.isClosed).2
    fun U V hU hV hUV hd => ?_
  by_contra! h
  obtain ⟨⟨q, hq, hqU⟩, q', hq', hqV⟩ := And.imp not_subset.1 not_subset.1 h
  have hr₁ := key V U hV hU (union_comm U V ▸ hUV) hd.symm ⟨q, hq, (hUV hq).resolve_left hqU⟩
  have hr₂ := key U V hU hV hUV hd ⟨q', hq', (hUV hq').resolve_right hqV⟩
  choose! r₁ hr₁ using hr₁
  choose! r₂ hr₂ using hr₂
  refine hr ⟨r₂, continuousOn_iff_isClosed.2 fun t ht => ⟨Prod.fst '' (P ∩ (U ∩ Prod.snd ⁻¹' t)),
    ((hPc.inter_right (hU.inter (ht.preimage continuous_snd))).image continuous_fst).isClosed, ?_⟩,
    fun x hx => (hr₂ x hx).1.2⟩
  ext x
  constructor
  · exact fun ⟨ht', hx⟩ => ⟨⟨(x, r₂ x), ⟨(hr₂ x hx).1, (hr₂ x hx).2, ht'⟩, rfl⟩, hx⟩
  · rintro ⟨⟨⟨_, r⟩, ⟨hr, hrU, hrt⟩, rfl⟩, hx⟩
    refine ⟨?_, hx⟩
    rcases heq (hr₂ _ hx).1 hr with h | h
    · exact h ▸ hrt
    · rcases heq (hr₂ _ hx).1 (hr₁ _ hx).1 with h' | h'
      · exact (disjoint_left.1 hd (hr₂ _ hx).2 (h' ▸ (hr₁ _ hx).2)).elim
      · exact (disjoint_left.1 hd hrU (h.trans h'.symm ▸ (hr₁ _ hx).2)).elim

end Cover

/-- **Existence of double covers** of a neighbourhood of a connected compact set, in connected
closed four-manifolds in which no turn bounds if none bounds in `M`. -/
theorem exists_rootCover {M : ClosedFour} {O K : Set M.carrier} (hO : IsOpen O) (hKO : K ⊆ O)
    (hKc : IsCompact K) (hK : IsConnected K) {v : M.carrier → Circle} (hv : ContinuousOn v O)
    (hr : ¬∃ r : M.carrier → Circle, ContinuousOn r K ∧ ∀ x ∈ K, r x ^ 2 = v x) :
    ∃ (Z : ClosedFour) (c : RootCover M Z), ConnectedSpace Z.carrier ∧ K ⊆ c.base ∧ c.base ⊆ O ∧
      c.value = v ∧
        ((∀ x : M.carrier, ¬TurnBounds univ x) → ∀ z : Z.carrier, ¬TurnBounds univ z) := by
  let C := {q : M.carrier × Circle // q.1 ∈ O ∧ q.2 ^ 2 = v q.1}
  let π : C → M.carrier := fun q => q.1.1
  obtain ⟨g, hg0, hg1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡∂ 4) (n := ⊤)
    hO.isClosed_compl hKc.isClosed (disjoint_compl_left_iff_subset.2 hKO)
  obtain ⟨c, ⟨hc0, hc1⟩, hc⟩ := Manifold.exists_regularValue_of_isOpen (I := 𝓡∂ 4) isOpen_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) g.contMDiff.contMDiffOn
    (isOpen_Ioo (a := (0 : ℝ)) (b := 1)) ⟨1 / 2, by norm_num⟩
  have hu : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ fun x => g x - c := g.contMDiff.sub contMDiff_const
  have hur : ∀ x, g x - c = 0 → Surjective (mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ) (fun x => g x - c) x) :=
    fun x hx w => by
      have h1 : HasMFDerivAt (𝓡∂ 4) 𝓘(ℝ, ℝ) (fun x => g x - c) x _ :=
        (g.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.sub (hasMFDerivAt_const c x)
      obtain ⟨y, hy⟩ := hc x trivial (sub_eq_zero.1 hx) w
      refine ⟨y, ?_⟩
      rw [h1.mfderiv]
      exact (sub_zero (G := ℝ) _).trans hy
  have hval : ∀ {A : Set M.carrier}, A ⊆ O → Subtype.val '' {q : C | q.1.1 ∈ A} =
      {q : M.carrier × Circle | q.1 ∈ A ∧ q.2 ^ 2 = v q.1} := fun hA => Set.ext fun q =>
    ⟨fun ⟨q', hq', e⟩ => e ▸ ⟨hq', q'.2.2⟩, fun hq => ⟨⟨q, hA hq.1, hq.2⟩, hq.1, rfl⟩⟩
  have hA : IsConnected {q : C | q.1.1 ∈ K} := by
    constructor
    · obtain ⟨x, hx⟩ := hK.nonempty
      exact ⟨⟨(x, Circle.exp (Complex.arg (v x) / 2)), hKO hx, by
        rw [sq, ← Circle.exp_add, add_halves, Circle.exp_arg]⟩, hx⟩
    · refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
      convert isPreconnected_rootCover hKc hK.isPreconnected (hv.mono hKO) hr using 1
      exact hval hKO
  have hgO : {x | 0 ≤ g x - c} ⊆ O := fun x hx => by
    by_contra hxO
    exact (sub_nonneg.1 ((hg0 hxO).symm ▸ hx : (0 : ℝ) ≤ (0 : M.carrier → ℝ) x - c)).not_gt hc0
  have hcpt : IsCompact {q : C | 0 ≤ g (π q) - c} := by
    refine IsInducing.subtypeVal.isCompact_iff.2 ?_
    convert isCompact_rootCover (isClosed_le continuous_const hu.continuous).isCompact
      (hv.mono hgO) using 1
    exact hval hgO
  obtain ⟨Z, p, B, j, hZ, hAB, hj, hpj, hjl, hjo, ht⟩ := exists_etaleDouble (π := π)
    (isLocalHomeomorph_rootCover hO hv) hu hur hcpt hA fun q hq => by
      rw [hg1 hq]
      exact sub_pos.2 hc1
  let σ : C → C := fun q => ⟨(q.1.1, -q.1.2), q.2.1, by rw [neg_sq]; exact q.2.2⟩
  have hσ : Continuous σ := Continuous.subtype_mk (by fun_prop) _
  let O' : Set M.carrier := π '' (B ∩ σ ⁻¹' B)
  have hO' : IsOpen O' := (isLocalHomeomorph_rootCover hO hv).isOpenMap _
    (B.isOpen.inter (B.isOpen.preimage hσ))
  have hO'O : O' ⊆ O := by
    rintro _ ⟨q, -, rfl⟩
    exact q.2.1
  have hmem : ∀ q : C, π q ∈ O' → q ∈ B := fun q ⟨q', hq', h⟩ => by
    rcases eq_or_eq_neg_of_sq_eq (r := q'.1.2) (r' := q.1.2)
      (q.2.2.trans ((congrArg v h).symm.trans q'.2.2.symm)) with h1 | h1
    · exact (Subtype.ext (Prod.ext h.symm h1) : q = q') ▸ hq'.1
    · exact (Subtype.ext (Prod.ext h.symm h1) : q = σ q') ▸ hq'.2
  let D := {q : M.carrier × Circle // q.1 ∈ O' ∧ q.2 ^ 2 = v q.1}
  let ι : D → B := fun q => ⟨⟨q.1, hO'O q.2.1, q.2.2⟩, hmem _ q.2.1⟩
  have hι : IsOpenEmbedding ι := by
    refine ⟨.of_comp (Continuous.subtype_mk (Continuous.subtype_mk (by fun_prop) _) _)
      (continuous_subtype_val.comp continuous_subtype_val) IsEmbedding.subtypeVal, ?_⟩
    convert hO'.preimage ((isLocalHomeomorph_rootCover hO hv).continuous.comp
      (continuous_subtype_val : Continuous fun b : B => b.1)) using 1
    exact subset_antisymm (range_subset_iff.2 fun q => q.2.1) fun b hb =>
      ⟨⟨b.1.1, hb, b.1.2.2⟩, rfl⟩
  refine ⟨Z, ⟨O', hO', v, hv.mono hO'O, j ∘ ι, hj.comp hι, p, fun q => hpj _, fun q => hjl _,
    fun q => hjo _⟩, hZ, fun x hx => ?_, hO'O, rfl, fun h z hz => (ht ⟨z, hz⟩).elim h⟩
  exact ⟨⟨(x, Circle.exp (Complex.arg (v x) / 2)), hKO hx, by
    rw [sq, ← Circle.exp_add, add_halves, Circle.exp_arg]⟩, ⟨hAB hx, hAB hx⟩, rfl⟩

end HandleCalculus.Gompf
