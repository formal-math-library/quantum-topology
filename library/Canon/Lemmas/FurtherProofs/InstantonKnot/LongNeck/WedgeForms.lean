/-
Products of forms on the halves of a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.HalfForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.ConnectionContinuity

/-!
# Products of forms on the halves of a long neck

A form on the connections on the left half and one on those on the right half have a product on the
connections on the whole.  If connections and variations converge on both halves, so do its values.

## Main definitions

* `FurtherProofs.InstantonKnot.LongNeck.leftSection`: sections over the left half.
* `FurtherProofs.InstantonKnot.LongNeck.wedge`: the product of forms on the halves.

## Main results

* `FurtherProofs.InstantonKnot.SectionForm.wedge_apply_of_eq_zero`: products if the first form
  does not see the last variations.
* `FurtherProofs.InstantonKnot.LongNeck.tendsto_wedge`: the limits of the values.
* `FurtherProofs.InstantonKnot.LongNeck.tendsto_wedge_zero`: the numbers of variations on the
  halves differ from the degrees.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold Equiv
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **Products of forms** if the first one does not see the last variations. -/
theorem SectionForm.wedge_apply_of_eq_zero {M V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k j : ℕ} {Ω : SectionForm M V k} {Ω' : SectionForm M V j} {A : M → V}
    {a : Fin (k + j) → M → V}
    (h : ∀ (b : Fin k → M → V) i m, b i = a (Fin.natAdd k m) → Ω A b = 0) :
    Ω.wedge Ω' A a = Ω A (a ∘ Fin.castAdd j) * Ω' A (a ∘ Fin.natAdd k) := by
  show LinearMap.mul' ℝ ℝ ((Ω A).domCoprod (Ω' A) (a ∘ finSumFinEquiv)) = _
  rw [AlternatingMap.domCoprod_apply, _root_.sum_apply, map_sum]
  refine (Finset.sum_eq_single (Quotient.mk'' 1 : Perm.ModSumCongr (Fin k) (Fin j))
    (fun σ _ hσ => ?_) fun h => (h (Finset.mem_univ _)).elim).trans ?_
  · induction σ using Quotient.inductionOn' with | _ σ
    rw [AlternatingMap.domCoprod.summand_mk'']
    obtain ⟨i, m, hm⟩ : ∃ i m, σ (.inl i) = .inr m := by
      by_contra! h1
      refine hσ (QuotientGroup.eq.2 ?_)
      rw [mul_one]
      refine inv_mem (Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl ?_)
      rintro _ ⟨i, rfl⟩
      cases h2 : σ (.inl i) with
      | inl m => exact mem_range_self m
      | inr m => exact (h1 i m h2).elim
    have h1 : Ω A (fun i => a (finSumFinEquiv (σ (.inl i)))) = 0 := h _ i m (by rw [hm]; rfl)
    simp [h1, MultilinearMap.domCoprod_apply]
  · rw [AlternatingMap.domCoprod.summand_mk'']
    simp [MultilinearMap.domCoprod_apply, Function.comp_def]

/-- Products of forms vanish if the first form sees only the variations with indices in `S`, the
second one only the others, and `S` has not as many elements as the first form has variables. -/
private theorem wedge_apply_eq_zero {M V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k j : ℕ}
    {Ω : SectionForm M V k} {Ω' : SectionForm M V j} {A : M → V} {a : Fin (k + j) → M → V}
    {S : Finset (Fin (k + j))} (hS : S.card ≠ k)
    (h : ∀ (b : Fin k → M → V) i, ∀ m ∉ S, b i = a m → Ω A b = 0)
    (h' : ∀ (b : Fin j → M → V) i, ∀ m ∈ S, b i = a m → Ω' A b = 0) : Ω.wedge Ω' A a = 0 := by
  rw [SectionForm.wedge_apply]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => mul_eq_zero_of_right _ ?_)
  by_contra! h0
  have h1 (i : Fin k) : σ (Fin.castAdd j i) ∈ S :=
    by_contra fun hi => left_ne_zero_of_mul h0 (h _ i _ hi rfl)
  have h2 (i : Fin j) : σ (Fin.natAdd k i) ∉ S :=
    fun hi => right_ne_zero_of_mul h0 (h' _ i _ hi rfl)
  refine hS ?_
  have h3 : S = Finset.univ.map ((Fin.castAddEmb j).trans σ.toEmbedding) := by
    ext m
    obtain ⟨m, rfl⟩ := σ.surjective m
    induction m using Fin.addCases with
    | left i => simp [h1]
    | right i =>
      simpa [h2] using fun x hx => (x.2.trans_le (Nat.le_add_right k i)).ne (congrArg Fin.val hx)
  rw [h3, Finset.card_map, Finset.card_univ, Fintype.card_fin]

namespace LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] {n : ℕ} {T' : MetricFrame I' L n} {T'' : MetricFrame I'' R n} {s : L → ℝ}
  {s' : R → ℝ} {k j : ℕ}

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M n} {r : ℝ} (X : LongNeck T' s T'' s' T r) (V : Type*) [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- Sections over the left half. -/
def leftSection : (M → V) →ₗ[ℝ] L → V where
  toFun f := PropertyP.toHalf X.left s r f
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' c _ := funext fun _ => smul_comm _ c _

variable {V}

theorem leftSection_apply (f : M → V) {x : L} (hx : s x ≤ r + 1) :
    X.leftSection V f x = f (X.left x) := PropertyP.toHalf_eq hx

/-- **Products of forms on the halves.** -/
def wedge (Ω' : SectionForm L V k) (Ω'' : SectionForm R V j) : SectionForm M V (k + j) :=
  (Ω'.comap (X.leftSection V)).wedge (Ω''.comap (X.swap.leftSection V))

/-- Forms which see only a part of the left half. -/
theorem comap_leftSection_eq {Ω' : SectionForm L V k} {K : Set L} (hΩ' : Ω'.SeesOnly K)
    (hK : ∀ x ∈ K, s x ≤ r + 1) {A : M → V} {a : Fin k → M → V} {A' : L → V} {a' : Fin k → L → V}
    (hA : ∀ x ∈ K, A (X.left x) = A' x) (ha : ∀ m, ∀ x ∈ K, a m (X.left x) = a' m x) :
    Ω'.comap (X.leftSection V) A a = Ω' A' a' :=
  hΩ' (fun x hx => (X.leftSection_apply A (hK x hx)).trans (hA x hx)) fun m x hx =>
    (X.leftSection_apply (a m) (hK x hx)).trans (ha m x hx)

end

variable {ι : Type*} {l : Filter ι} {r : ι → ℝ}

omit [ChartedSpace H' L] [IsManifold I' ∞ L] in
/-- In the end a compact set lies before each part of the neck. -/
theorem eventually_lt_of_isCompact (hr : Tendsto r l atTop) (hs : Continuous s) {K : Set L}
    (hK : IsCompact K) {c : ℝ} (hc : 0 < c) : ∀ᶠ i in l, ∀ x ∈ K, s x < c * r i := by
  obtain ⟨t, ht⟩ := hK.bddAbove_image hs.continuousOn
  filter_upwards [(hr.const_mul_atTop hc).eventually_gt_atTop t] with i hi x hx
  exact (ht (mem_image_of_mem s hx)).trans_lt hi

variable [FiniteDimensional ℝ E'] {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] {T : ∀ i, MetricFrame I (M i) n}

/-- The connections or variations `A i` on long necks converge to `a` on the left half, with all
derivatives on compact sets. -/
def HasSmoothLimit (l : Filter ι) (X : ∀ i, LongNeck T' s T'' s' (T i) (r i))
    (F' : QuaternionBundle T') (A : ∀ i, M i → PiLp 2 fun _ : Fin n => ℍ[ℝ])
    (a : L → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : Prop :=
  ∃ a' : ι → L → PiLp 2 fun _ : Fin n => ℍ[ℝ], (∀ i, F'.IsConnection (a' i)) ∧
    (∀ᶠ i in l, ∀ x, s x < r i / 2 → A i ((X i).left x) = a' i x) ∧ F'.forms.IsSmoothLimit l a' a

variable [FiniteDimensional ℝ E''] [BoundarylessManifold I' L] [BoundarylessManifold I'' R]
  [SigmaCompactSpace L] [SigmaCompactSpace R] {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {Ω' : SectionForm L (PiLp 2 fun _ : Fin n => ℍ[ℝ]) k}
  {Ψ' : SectionForm L (PiLp 2 fun _ : Fin n => ℍ[ℝ]) (k + 1)}
  {Ω'' : SectionForm R (PiLp 2 fun _ : Fin n => ℍ[ℝ]) j}
  {Ψ'' : SectionForm R (PiLp 2 fun _ : Fin n => ℍ[ℝ]) (j + 1)}
  {𝒟' : Set (L → PiLp 2 fun _ : Fin n => ℍ[ℝ])} {𝒟'' : Set (R → PiLp 2 fun _ : Fin n => ℍ[ℝ])}
  {A : ∀ i, M i → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {a : L → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  {b : R → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : ∀ i, Fin (k + j) → M i → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  {v' : Fin (k + j) → L → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  {v'' : Fin (k + j) → R → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

omit [FiniteDimensional ℝ E''] [BoundarylessManifold I'' R] [SigmaCompactSpace R] in
/-- **The values of a form on the left half.** -/
theorem HasSmoothLimit.tendsto_comap (hr : Tendsto r l atTop) (h : F'.forms.IsExtDeriv 𝒟' Ω' Ψ')
    {K : Set L} (hK : IsCompact K) (hΩ : Ω'.SeesOnly K) (hA : HasSmoothLimit l X F' A a)
    (ha : F'.IsConnection a) (h𝒟 : F'.IsNeighbourhood 𝒟' a)
    {u : ∀ i, Fin k → M i → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    {v : Fin k → L → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hu : ∀ m, HasSmoothLimit l X F' (fun i => u i m) (v m)) (hv : ∀ m, F'.IsConnection (v m)) :
    Tendsto (fun i => Ω'.comap ((X i).leftSection _) (A i) (u i)) l (𝓝 (Ω' a v)) := by
  obtain ⟨a', ha', hAa, hlim⟩ := hA
  choose u' hu' huu' hulim using hu
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hs : Continuous s := (X hl.nonempty.some).isNeckTime_left.contMDiff.continuous
  refine (QuaternionBundle.tendsto_of_isSmoothLimit h ha' ha (fun i m => hu' m i) hv hlim hulim
    h𝒟).congr' ?_
  filter_upwards [hr.eventually_gt_atTop 0, eventually_lt_of_isCompact hr hs hK one_half_pos, hAa,
    eventually_all.2 huu'] with i hi hiK h1 h2
  have h3 (x : L) (hx : x ∈ K) : s x < r i / 2 := by linarith [hiK x hx]
  exact ((X i).comap_leftSection_eq hΩ (fun x hx => by linarith [h3 x hx])
    (fun x hx => h1 x (h3 x hx)) fun m x hx => h2 m x (h3 x hx)).symm

variable (hr : Tendsto r l atTop) (h' : F'.forms.IsExtDeriv 𝒟' Ω' Ψ')
  (h'' : F''.forms.IsExtDeriv 𝒟'' Ω'' Ψ'') {K' : Set L} {K'' : Set R} (hK' : IsCompact K')
  (hK'' : IsCompact K'') (hΩ' : Ω'.SeesOnly K') (hΩ'' : Ω''.SeesOnly K'')
  (hAa : HasSmoothLimit l X F' A a) (hAb : HasSmoothLimit l (fun i => (X i).swap) F'' A b)
  (ha : F'.IsConnection a) (hb : F''.IsConnection b) (h𝒟' : F'.IsNeighbourhood 𝒟' a)
  (h𝒟'' : F''.IsNeighbourhood 𝒟'' b) (hu' : ∀ m, HasSmoothLimit l X F' (fun i => u i m) (v' m))
  (hu'' : ∀ m, HasSmoothLimit l (fun i => (X i).swap) F'' (fun i => u i m) (v'' m))
  (hv' : ∀ m, F'.IsConnection (v' m)) (hv'' : ∀ m, F''.IsConnection (v'' m))
include hr h' h'' hK' hK'' hΩ' hΩ'' hAa hAb ha hb h𝒟' h𝒟'' hu' hu'' hv' hv''

/-- The values of products of forms on the halves converge to that on the disjoint union. -/
private theorem tendsto_wedge_of_eq {c : ℝ}
    (hc : (Ω'.comap (.funLeft ℝ _ Sum.inl)).wedge (Ω''.comap (.funLeft ℝ _ Sum.inr)) (Sum.elim a b)
      (fun m => Sum.elim (v' m) (v'' m)) = c) :
    Tendsto (fun i => (X i).wedge Ω' Ω'' (A i) (u i)) l (𝓝 c) := by
  rw [← hc, SectionForm.wedge_apply]
  simp only [wedge, SectionForm.wedge_apply]
  exact (tendsto_finsetSum _ fun σ _ => ((hAa.tendsto_comap hr h' hK' hΩ' ha h𝒟'
    (fun m => hu' (σ (Fin.castAdd j m))) fun m => hv' _).mul (hAb.tendsto_comap hr h'' hK'' hΩ'' hb
      h𝒟'' (fun m => hu'' (σ (Fin.natAdd k m))) fun m => hv'' _)).const_mul _).const_mul _

/-- **The values of products of forms on the halves** converge if the connections and the variations
do so.  The last variations vanish on the left half in the limit. -/
theorem tendsto_wedge (hv : ∀ m, v' (Fin.natAdd k m) = 0) :
    Tendsto (fun i => (X i).wedge Ω' Ω'' (A i) (u i)) l
      (𝓝 (Ω' a (v' ∘ Fin.castAdd j) * Ω'' b (v'' ∘ Fin.natAdd k))) :=
  tendsto_wedge_of_eq hr h' h'' hK' hK'' hΩ' hΩ'' hAa hAb ha hb h𝒟' h𝒟'' hu' hu'' hv' hv''
    (SectionForm.wedge_apply_of_eq_zero fun c i m hc => (Ω' a).map_coord_zero i (by
      rw [hc]
      exact hv m))

/-- **The values of products of forms on the halves** tend to zero if, in the limit, the variations
with indices in `S` vanish on the right half and the others on the left half, and the number of the
elements of `S` is not the degree of the first form. -/
theorem tendsto_wedge_zero {S : Finset (Fin (k + j))} (hS : S.card ≠ k) (hv₁ : ∀ m ∉ S, v' m = 0)
    (hv₂ : ∀ m ∈ S, v'' m = 0) : Tendsto (fun i => (X i).wedge Ω' Ω'' (A i) (u i)) l (𝓝 0) :=
  tendsto_wedge_of_eq hr h' h'' hK' hK'' hΩ' hΩ'' hAa hAb ha hb h𝒟' h𝒟'' hu' hu'' hv' hv''
    (wedge_apply_eq_zero hS (fun c i m hm hc => (Ω' a).map_coord_zero i (by
      rw [hc]
      exact hv₁ m hm)) fun c i m hm hc => (Ω'' b).map_coord_zero i (by
        rw [hc]
        exact hv₂ m hm))

end LongNeck

end FurtherProofs.InstantonKnot
