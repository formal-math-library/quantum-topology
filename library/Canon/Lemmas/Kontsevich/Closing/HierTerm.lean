/-
The Kontsevich integral of the hierarchical closure of a string picture.
-/
import Canon.Lemmas.Kontsevich.Closing.HierSlab
import Canon.Lemmas.Kontsevich.Closing.MiddleLimit
import Canon.Lemmas.Kontsevich.Link.BridgeMorse
import Canon.Lemmas.Kontsevich.Link.Final
import Canon.Lemmas.Kontsevich.Link.PresentsCount
import Canon.Lemmas.Kontsevich.Plat.RealizeLink
import Canon.Lemmas.Kontsevich.RationalReduction
import Canon.Lemmas.StrandChord.ClosedPlat.NestConjugation
import Canon.Lemmas.StrandChord.KohnoDrinfeld

/-!
# The Kontsevich integral of the hierarchical closure

A string picture carried by the hierarchical data is the picture of a link whose Kontsevich
integral does not depend on the scale.  As the scale goes to zero it becomes the closure, every
string to its own circle, of the guarded words of the strings times the inverse zigzag cabled on
all strings times one zigzag on each string.

* `Kontsevich.Closing.integral_eq_of_isotopicB`: isotopic Morse links with the same maxima.
* `Kontsevich.Closing.integral_insert_eq`: the integral is constant along a carrier.
* `Kontsevich.Closing.integral_hierClosing`: the integral of a link that it presents.
-/

open Set Filter Topology KZAssociator StrandChord StrandChord.CompletedChordAlgebra
open scoped ContDiff

noncomputable section

namespace Kontsevich

namespace Closing

open ChordDiagram Invariance LinkInvariance Milnor Plat
open StrandChord.Plat StrandChord.ClosedPlat StrandChord.SlicedPlat Braid

variable {m : ℕ}

/-- Isotopic Morse links with the same numbers of maxima have one Kontsevich integral. -/
theorem integral_eq_of_isotopicB {k : ℕ} {L L' : Link3 k} (hL : L.IsMorse) (hL' : L'.IsMorse)
    (h : L.IsotopicB L')
    (hn : ∀ i, finalIntegral.numMaxima L i = finalIntegral.numMaxima L' i) :
    integral L = integral L' := by
  rw [integral_eq_foldr_ofMorse L, integral_eq_foldr_ofMorse L', ← finalIntegral_of_isMorse hL,
    ← finalIntegral_of_isMorse hL', finalIntegral_eq_of_isotopic h]
  simp only [hn]

/-- A carrier stays one along a change of the time. -/
theorem IsCarrier.comp {F : DatumFamily m} {π : Equiv.Perm (Fin m)} {p : Fin m → ℂ} {B : ℝ}
    {δ : ℝ → ℝ} {Λ : Set ℝ} (hF : IsCarrier F π p B δ Λ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hmem : ∀ s, φ s ∈ Λ) :
    IsCarrier ⟨fun j s => F.x j (φ s), fun t s => F.H t (φ s), fun j s => F.Z j (φ s), F.τ⟩ π p B
      (fun s => δ (φ s)) univ where
  plat s _ := hF.plat (φ s) (hmem s)
  perm := hF.perm
  smooth_x j := (hF.smooth_x j).comp hφ.contDiffOn fun s _ => hmem s
  smooth_H t := (hF.smooth_H t).comp hφ.contDiffOn fun s _ => hmem s
  smooth_Z j := (hF.smooth_Z j).comp ((hφ.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    fun q _ => ⟨hmem q.1, mem_univ _⟩
  smooth_δ := hF.smooth_δ.comp hφ.contDiffOn fun s _ => hmem s
  δ_pos s _ := hF.δ_pos (φ s) (hmem s)
  inner s _ := hF.inner (φ s) (hmem s)
  outer s _ := hF.outer (φ s) (hmem s)

variable {M : StringPicture m} {h : ℝ} {π : Equiv.Perm (Fin m)} {p : Fin m → ℂ} {B : ℝ}
  {F : DatumFamily m} {δ : ℝ → ℝ} {Λ : Set ℝ}

/-- The closed picture has on every component its returning edge. -/
theorem order_insert_ne_nil (i : Fin m) : (insertFamily M h π F δ).order i ≠ [] :=
  List.ne_nil_of_mem (mem_insertOrder.2 (show insertComp M.strand (Fin.natAdd M.c i) = i by
    simp [insertComp]))

/-- The pictures along a change of the time. -/
theorem pic_insert_comp (φ : ℝ → ℝ) (s : ℝ) :
    (insertFamily M h π
        ⟨fun j s => F.x j (φ s), fun t s => F.H t (φ s), fun j s => F.Z j (φ s), F.τ⟩
          fun s => δ (φ s)).pic s =
      (insertFamily M h π F δ).pic (φ s) := by
  unfold LinkPictureFamily.pic PictureFamily.pic insertFamily
  simp only [LinkPicture.mk.injEq, Picture.mk.injEq, heq_eq_eq, true_and, and_true]
  refine ⟨?_, ?_, ?_⟩ <;>
  · funext e
    induction e using Fin.addCases <;> simp only [Fin.addCases_left, Fin.addCases_right] <;> rfl

variable (hM : M.IsMorseLike h p) (hh : 0 < h) (hF : IsCarrier F π p B δ Λ)
  (hB : ∀ e t, M.Alive e t → ‖M.pos e t‖ ≤ B)

include hM hh hF hB in
/-- **The integral does not see the time in an interval.** -/
theorem integral_insert_eq (hΛ : Convex ℝ Λ) {u v : ℝ} (hu : u ∈ Λ) (hv : v ∈ Λ) {K K' : Link3 m}
    (hK : ((insertFamily M h π F δ).pic u).Presents K) (hKM : K.IsMorse)
    (hK' : ((insertFamily M h π F δ).pic v).Presents K') (hKM' : K'.IsMorse) :
    integral K = integral K' := by
  set φ : ℝ → ℝ := fun s => (1 - Real.smoothTransition s) • u + Real.smoothTransition s • v
  have hmem : ∀ s, φ s ∈ Λ := fun s => hΛ hu hv (sub_nonneg.2 (Real.smoothTransition.le_one s))
    (Real.smoothTransition.nonneg s) (sub_add_cancel _ _)
  have hφ : ContDiff ℝ ∞ φ := (((contDiff_const.sub Real.smoothTransition.contDiff).smul
    contDiff_const).add (Real.smoothTransition.contDiff.smul contDiff_const))
  have hC := hF.comp hφ hmem
  have h0 : φ 0 = u := by simp [φ]
  have h1 : φ 1 = v := by simp [φ]
  refine integral_eq_of_isotopicB hKM hKM' ?_ fun i => ?_
  · exact (isMorseLikeOn_insertFamily hM hh hC hB).isotopicB isOpen_univ (subset_univ _)
      order_insert_ne_nil
      (by rwa [pic_insert_comp φ, h0]) (by rwa [pic_insert_comp φ, h1]) hKM hKM'
  · unfold finalIntegral.numMaxima
    rw [hK.numCritical_eq, hK'.numCritical_eq]
    rfl

section Hier

variable {r : Fin m → ℝ} {ε₀ : ℝ} (hMr : M.IsMorseLike h fun i => (r i : ℂ))
  (hπ : StrictMono fun k => r (π.symm k)) (hr : ∀ i, |r i| ≤ B) (hε : ε₀ ≤ 1 / 2)
  (hεB : ε₀ * B < 1) (hB0 : 0 ≤ B)

/-- The model of the upper half: the model of the nesting times the holonomy of the ascending
strands. -/
def upperModel (h : IsAssociator ℂ kzAssociator) (r : Fin m → ℝ) (π : Equiv.Perm (Fin m))
    (u : ℝ) : CompletedChordAlgebra ℂ (Fin (2 * m)) :=
  nestModel h u * CompletedChordAlgebra.pull ℂ (evenPlaces m) (clusterHol (hierClosing r π) u)

/-- The model of the upper half begins with `1`. -/
theorem component_zero_upperModel (hA : IsAssociator ℂ kzAssociator) (u : ℝ) :
    GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (2 * m))) 0
      (upperModel hA r π u) = 1 := by
  unfold upperModel nestModel
  simp only [GradedCompletion.component_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  rw [expS_regGen_one, expS_regGen_one, GradedCompletion.component_zero_exp,
    StrandChord.BraidRep.component_zero_val_left_braidRep hA]
  unfold permute
  rw [CompletedChordAlgebra.component_pull, CompletedChordAlgebra.component_pull,
    GradedCompletion.component_zero_exp,
    show GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) 0
      (clusterHol (hierClosing r π) u) = 1 from component_zero_wordSeries_of_nil _ rfl]
  simp

/-- The value of the closing on the model of the middle. -/
theorem kappa_middleModel_upperModel (hA : IsAssociator ℂ kzAssociator)
    {first last : Fin m → Fin M.c}
    (hfirst : ∀ i, (strandList M.strand i).head? = some (first i))
    (hlast : ∀ i, (strandList M.strand i).getLast? = some (last i))
    (huf : ∀ i, M.up (first i) = false) (hul : ∀ i, M.up (last i) = false) (u : ℝ) (d : ℕ) :
    LinkInvariance.kappa ℂ ((insertFamily M h π (hierClosing r π) δ).pic 0)
        (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin (M.c + m))) d
          (middleModel M π first last (upperModel hA r π u))) =
      Space.toReduced ℂ m (ChordAlgebra.closures ℂ (id : Fin m → Fin m) (fun i => [i])
        (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) d
          (CompletedChordAlgebra.glue ℂ (strandPiece M.strand) M.up (guardedSeries M) *
            (CompletedChordAlgebra.pull ℂ (fun _ => some 0)
                (Ring.inverse (zigzag ℂ kzAssociator)) *
              (List.ofFn fun s : Fin m =>
                CompletedChordAlgebra.pull ℂ (beadOn s) (zigzag ℂ kzAssociator)).prod)))) := by
  refine (closures_insert hfirst hlast huf hul π (upperModel hA r π u)
    (Ring.inverse (upperModel hA r π u)) (guardedSeries M) d).trans ?_
  set G := CompletedChordAlgebra.glue ℂ (strandPiece M.strand) M.up (guardedSeries M) with hG
  have hG0 : GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) 0 G = 1 := by
    rw [hG, CompletedChordAlgebra.component_glue, guardedSeries, component_zero_wordSeries_of_nil,
      ChordAlgebra.glue_one (strandPiece_injective M.strand)]
    rw [if_pos (show M.IsGuarded ([] : List (Fin M.c × Fin M.c)).get from fun e j => j.elim0)]
    exact Picture.listIntegral_nil _
  have hcl : GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) 0
      (clusterHol (hierClosing r π) u) = 1 := component_zero_wordSeries_of_nil _ rfl
  have hpull : CompletedChordAlgebra.pull ℂ (fun a => (evenPlaces m a).map π.symm) G =
      CompletedChordAlgebra.pull ℂ (evenPlaces m)
        (CompletedChordAlgebra.pull ℂ (fun k => some (π.symm k)) G) := by
    rw [CompletedChordAlgebra.pull_pull]
    exact congrArg (fun f => CompletedChordAlgebra.pull ℂ f G)
      (funext fun a => Option.map_eq_bind)
  rw [hpull]
  refine nestCloseC_regularised_nest hA π.symm
    (fun j => ((2 * m - 1 - j.val : ℕ) : ℂ) * kzScalar * (Real.log u : ℂ)) hcl hG0 ?_ d
  unfold upperModel nestModel
  rw [expS_regGen_one, expS_regGen_one, show (braidRep hA (2 * m) (nestBraid (2 * m) m)).right =
      BraidGroup.toPerm (2 * m) (nestBraid (2 * m) m) from
    right_braidRepOfPair hA.isBraidingPair _ _]
  simp only [mul_neg]
  rw [show BraidGroup.toPerm (2 * m) (nestBraid (2 * m) m) = nestTop m by
    rw [nestTop, mk_nestWord]]

variable (hh : 0 < h) (hBM : ∀ e t, M.Alive e t → ‖M.pos e t‖ ≤ B) (hε0 : 0 < ε₀)

include hMr hπ hr hε hεB hB0 hh hBM hε0 in
/-- **The Kontsevich integral of the hierarchical closure of a string picture.** -/
theorem integral_hierClosing {u : ℝ} (hu : u ∈ Ioo 0 ε₀) {K : Link3 m}
    (hK : ((insertFamily M h π (hierClosing r π) fun v => v ^ m).pic u).Presents K)
    (hKM : K.IsMorse) (d : ℕ) :
    (integral K d : ReducedSpace ℂ m) =
      Space.toReduced ℂ m (ChordAlgebra.closures ℂ (id : Fin m → Fin m) (fun i => [i])
        (GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin m)) d
          (CompletedChordAlgebra.glue ℂ (strandPiece M.strand) M.up (guardedSeries M) *
            (CompletedChordAlgebra.pull ℂ (fun _ => some 0)
                (Ring.inverse (zigzag ℂ kzAssociator)) *
              (List.ofFn fun s : Fin m =>
                CompletedChordAlgebra.pull ℂ (beadOn s) (zigzag ℂ kzAssociator)).prod)))) := by
  classical
  have hA : IsAssociator ℂ kzAssociator := kzAssociator_isAssociator
  have hF := isCarrier_hierClosing hπ hr hε hεB hB0
  have hp : Function.Injective fun i : Fin m => (r i : ℂ) := fun a b hab => by
    have hinj := hπ.injective (a₁ := π a) (a₂ := π b) (by simpa using hab)
    exact π.injective hinj
  choose first hf1 hf2 using hMr.exists_isFirst
  choose last hl1 hl2 using hMr.exists_not_isTip
  have hhead : ∀ i, (strandList M.strand i).head? = some (first i) := fun i => by
    simpa only [hf2] using head?_strandList hMr (hf1 i)
  have hlast : ∀ i, (strandList M.strand i).getLast? = some (last i) := fun i => by
    simpa only [hl2] using getLast?_strandList hMr (hl1 i)
  have hfirst : ∀ x, M.IsFirst x ↔ first (M.strand x) = x := fun x =>
    ⟨fun hx => Option.some_injective _ ((hhead _).symm.trans (head?_strandList hMr hx)),
      fun hx => hx ▸ hf1 _⟩
  have hlast' : ∀ x, ¬ M.IsTip x ↔ last (M.strand x) = x := fun x =>
    ⟨fun hx => Option.some_injective _ ((hlast _).symm.trans (getLast?_strandList hMr hx)),
      fun hx => hx ▸ hl1 _⟩
  have hV : IsTempered (ChordAlgebra.degreePart ℂ (Fin (2 * m))) (upperModel hA r π) :=
    (isTempered_nestModel hA).mul
      (isTempered_pull _ (asympEq_dataHol_hierClosing hπ hr hε hεB hB0 hε0 hA).1)
  have hneg := wMem_negligible_term_sub_model hMr hh hF hBM hp
    (show ∀ᶠ v in 𝓝[>] (0 : ℝ), v ∈ Ioo 0 ε₀ from Ioo_mem_nhdsGT hε0)
    (q := fun v i => (hierBase (2 * m) v ((nestTop m).symm (odd (π i))) : ℂ))
    (fun v hv i s hs => by
      rw [hF.pos_eq_Z hv _ ⟨by linarith [hs.1], by linarith [hs.2]⟩]
      show upperStrand r π v (odd (π i)) |s| = _
      rw [upperStrand_of_le_quarter v _ (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
      simp)
    one_pos one_pos ?_ hfirst hf2 hlast' hl2 hV (component_zero_upperModel hA)
    (asympEq_dataHol_hierClosing hπ hr hε hεB hB0 hε0 hA).2
    (by
      filter_upwards [Ioo_mem_nhdsGT hε0] with v hv
      exact dataHol_hierClosing_lower hπ hr hε hεB hB0 hv)
    (fun s => 2 + (s : ℕ)) (fun _ _ _ => rfl) ?_ (C' := 1) (α' := 1) zero_le_one one_pos ?_ d
  rotate_left
  · filter_upwards [Ioo_mem_nhdsGT hε0] with v hv i
    rw [one_mul, Real.rpow_one, Complex.norm_real,
      Real.norm_of_nonneg (hierBase_pos hv.1 _).le]
    have := ((nestTop m).symm (odd (π i))).isLt
    have := le_nestTop_symm_odd (π i)
    calc v ^ m ≤ v ^ (2 * m - 1 - ((nestTop m).symm (odd (π i))).val + 1) :=
          pow_le_pow_of_le_one hv.1.le (by linarith [hv.2]) (by omega)
      _ = v * hierBase (2 * m) v ((nestTop m).symm (odd (π i))) := by
          rw [pow_succ']
          rfl
  · intro s s' hne
    rcases lt_or_gt_of_ne (fun h' => hne (Fin.ext h') : (s : ℕ) ≠ s') with h1 | h1
    · left
      have : ((s : ℕ) : ℝ) + 1 ≤ (s' : ℕ) := by exact_mod_cast h1
      linarith
    · right
      have : ((s' : ℕ) : ℝ) + 1 ≤ (s : ℕ) := by exact_mod_cast h1
      linarith
  · filter_upwards [Ioo_mem_nhdsGT hε0] with v hv a b hab s
    rw [one_mul, Real.rpow_one]
    refine norm_hierBase_sub_partner_le hv.1 (hv.2.le.trans hε) ?_ s
    have h1 : ((slot a : ℕ) : ℝ) + 1 ≤ (slot b : ℕ) := by linarith
    exact_mod_cast h1
  have hconst : ∀ᶠ v in 𝓝[>] (0 : ℝ),
      ((insertFamily M h π (hierClosing r π) fun v => v ^ m).pic v).term d =
        (integral K d : ReducedSpace ℂ m) := by
    filter_upwards [Ioo_mem_nhdsGT hε0] with v hv
    have hML := (isMorseLikeOn_insertFamily hMr hh hF hBM).pic hv
    obtain ⟨K', hK', hKM'⟩ := hML.exists_presents fun i => order_insert_ne_nil (h := h)
      (π := π) (F := hierClosing r π) (δ := fun v => v ^ m) i
    rw [integral_insert_eq hMr hh hF hBM (convex_Ioo 0 ε₀) hu hv hK hKM hK' hKM',
      ← hK'.integral_term_eq hML d]
    rfl
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ℓ => ?_)
  refine tendsto_nhds_unique (tendsto_const_nhds (f := 𝓝[>] (0 : ℝ))) ?_
  refine (tendsto_zero_of_mem_negligible (hneg ℓ)).congr' ?_
  filter_upwards [hconst] with v hv
  rw [hv]
  exact congrArg (fun x => ℓ (_ - x)) (kappa_middleModel_upperModel hA hhead hlast
    (fun i => (hMr.first _ (hf1 i)).1) (fun i => (hMr.last _ (hl1 i)).1) v d)

end Hier

end Closing

end Kontsevich

end
