/-
Isotopies of framed tangles side by side.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Joins

/-!
# Framed tangles side by side

## Main statements

* `FurtherTheorems.FramedCurves.isFamily_slide`: the row of a family may be stretched.
* `FurtherTheorems.FramedCurves.exists_isBeside`: framed tangles can be placed side by side, up to
  isotopy.
* `FurtherTheorems.FramedCurves.IsBeside.isIsotopic`: isotopic tangles side by side are isotopic.
-/

open Set Filter Topology HigherBord
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherTheorems

/-- Rescaling the normal vectors. -/
theorem IsFramedAt.smul {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : Set (E × ℝ)}
    {f : E × ℝ → ι → E} {y : E × ℝ} (h : IsFramedAt T f y) {c : E × ℝ → ι → ℝ} (hc : Continuous c)
    (h0 : ∀ j, c y j ≠ 0) : IsFramedAt T (fun z j => c z j • f z j) y where
  submersive := h.submersive
  continuousWithinAt := continuousWithinAt_pi.2 fun j =>
    ((continuous_apply j).comp hc).continuousWithinAt.smul
    (continuousWithinAt_pi.1 h.continuousWithinAt j)
  linearIndependent := h.linearIndependent.units_smul fun j => Units.mk0 _ (h0 j)
  inner_eq_zero j e he := by rw [real_inner_smul_left, h.inner_eq_zero j he, mul_zero]

namespace FramedCurves

variable {k : ℕ} {a b c d : List Bool} {T T' : Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ)}
  {f f' : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}

/-- Stretching the row. -/
def slide (γ δ : ℝ) (x : EuclideanSpace ℝ (Fin (k + 2))) : EuclideanSpace ℝ (Fin (k + 2)) :=
  x + (γ * x row + δ - x row) • along k

/-- The basis after stretching the row. -/
def slideFrame (γ : ℝ) (g : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))) (j : Fin (k + 1)) :
    EuclideanSpace ℝ (Fin (k + 2)) :=
  (if j = Fin.last k then γ⁻¹ else 1) • (g j + ((γ - 1) * g j row) • along k)

variable {γ δ : ℝ} {x : EuclideanSpace ℝ (Fin (k + 2))}

@[simp]
theorem slide_row : slide γ δ x row = γ * x row + δ := by simp [slide, along]

@[simp]
theorem slide_height : slide γ δ x height = x height := by
  simp [slide, along, height, row, (Fin.castSucc_ne_last _).symm]

@[simp]
theorem slide_depth (j : Fin k) : slide γ δ x (depth j) = x (depth j) := by
  have : (depth j : Fin (k + 2)) ≠ row := fun h =>
    (Fin.castSucc_lt_last j).ne (Fin.castSucc_injective _ h)
  simp [slide, along, this]

theorem slide_one : slide 1 0 x = x := by simp [slide]

theorem slideFrame_one (g : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))) : slideFrame 1 g = g := by
  funext j
  simp [slideFrame]

theorem slideFrame_signFrame (hγ : γ ≠ 0) (s : Bool) :
    slideFrame γ (signFrame s : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))) = signFrame s := by
  funext j
  induction j using Fin.lastCases with
  | last =>
    rw [slideFrame, if_pos rfl, signFrame_row, along, ← add_smul, smul_smul]
    congr 1
    simp
    field_simp
    ring
  | cast j =>
    have : (row : Fin (k + 2)) ≠ depth j := fun h =>
      (Fin.castSucc_lt_last j).ne' (Fin.castSucc_injective _ h)
    rw [slideFrame, if_neg (Fin.castSucc_ne_last j), signFrame_depth]
    simp [this]

theorem slide_eq_place (hγ : γ ≠ 0) {r : ℝ} :
    slide γ δ x = place r (slide γ δ x height) ↔ x = place ((r - δ) / γ) (x height) := by
  constructor <;> intro h
  · refine ext_coords (by simp) ?_ fun j => ?_
    · have := congrArg (fun z : EuclideanSpace ℝ (Fin (k + 2)) => z row) h
      simp only [slide_row, place_row] at this ⊢
      field_simp
      linarith
    · have := congrArg (fun z : EuclideanSpace ℝ (Fin (k + 2)) => z (depth j)) h
      simpa using this
  · refine ext_coords (by simp) ?_ fun j => ?_
    · have := congrArg (fun z : EuclideanSpace ℝ (Fin (k + 2)) => z row) h
      simp only [slide_row, place_row] at this ⊢
      rw [this]
      field_simp
      ring
    · have := congrArg (fun z : EuclideanSpace ℝ (Fin (k + 2)) => z (depth j)) h
      simpa using this

theorem isFramedAt_slide {γ δ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) (hδ : ContDiff ℝ ∞ δ)
    (h0 : ∀ u, γ u ≠ 0)
    {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ} (h : IsFramedAt T f (slide (γ y.2) (δ y.2) y.1, y.2)) :
    IsFramedAt {y | (slide (γ y.2) (δ y.2) y.1, y.2) ∈ T}
      (fun y => slideFrame (γ y.2) (f (slide (γ y.2) (δ y.2) y.1, y.2))) y := by
  let Ψ : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → EuclideanSpace ℝ (Fin (k + 2)) := fun y =>
    slide (γ y.2) (δ y.2) y.1
  have hr : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ => y.1 row :=
    (EuclideanSpace.proj (𝕜 := ℝ) row).contDiff.comp contDiff_fst
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_fst.add
    (((((hγ.comp contDiff_snd).mul hr).add (hδ.comp contDiff_snd)).sub hr).smul contDiff_const)
  have hd : ∀ (y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ) (w : EuclideanSpace ℝ (Fin (k + 2))),
      fderiv ℝ Ψ y (w, 0) = w + ((γ y.2 - 1) * w row) • along k := fun y w => by
    have h1 : HasDerivAt (fun t : ℝ => (y.1 + t • w, y.2)) (w, 0) 0 := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y.1
    have h2 : HasDerivAt (fun t : ℝ => Ψ (y.1 + t • w, y.2)) (fderiv ℝ Ψ y (w, 0)) 0 := by
      have := (hΨ.differentiable (by simp) (y.1 + (0 : ℝ) • w, y.2)).hasFDerivAt.comp_hasDerivAt 0
        h1
      simpa [Function.comp_def] using this
    refine h2.unique ?_
    have h3 : (fun t : ℝ => Ψ (y.1 + t • w, y.2)) =
        fun t => Ψ y + t • (w + ((γ y.2 - 1) * w row) • along k) := by
      funext t
      simp only [Ψ, slide, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      module
    rw [h3]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w + ((γ y.2 - 1) * w row) • along k)).const_add
      (Ψ y)
  have h1 := h.preimage hΨ contDiff_id fun w => ⟨w + (((γ y.2)⁻¹ - 1) * w row) • along k, 0,
    fun d F _ => by rw [Prod.mk_zero_zero, map_zero], ?_⟩
  · refine (h1.smul (c := fun z j => if j = Fin.last k then (γ z.2)⁻¹ else 1) ?_ fun j => ?_).congr
      isOpen_univ trivial rfl fun z _ => funext fun j => ?_
    · refine continuous_pi fun j => ?_
      split_ifs
      · exact (hγ.continuous.comp continuous_snd).inv₀ fun z => h0 _
      · exact continuous_const
    · split_ifs
      · exact inv_ne_zero (h0 _)
      · exact one_ne_zero
    · refine congrArg ((if j = Fin.last k then (γ z.2)⁻¹ else 1 : ℝ) • ·) (ext_inner_left ℝ fun w =>
        ?_)
      rw [ContinuousLinearMap.adjoint_inner_right]
      change _ = ⟪fderiv ℝ Ψ z (w, 0), f (Ψ z, z.2) j⟫
      rw [hd, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      simp only [along, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
        map_one, one_mul]
      simp
      ring
  · rw [hd, add_zero, add_assoc, ← add_smul]
    have h2 : (w + (((γ y.2)⁻¹ - 1) * w row) • along k) row = (γ y.2)⁻¹ * w row := by
      simp [along]
      ring
    have h3 : ((γ y.2)⁻¹ - 1) * w row + (γ y.2 - 1) * ((γ y.2)⁻¹ * w row) = 0 := by
      have := h0 y.2
      field_simp
      ring
    rw [h2, h3, zero_smul, add_zero]

theorem IsStandard.slide {S : Set (EuclideanSpace ℝ (Fin (k + 2)))}
    {g : EuclideanSpace ℝ (Fin (k + 2)) → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))} {s : Set ℝ}
    {w : List Bool} (h : IsStandard S g s w) (hγ : 0 < γ) :
    IsStandard {x | FramedCurves.slide γ δ x ∈ S}
      (fun x => slideFrame γ (g (FramedCurves.slide γ δ x))) s w := by
  obtain ⟨l, rfl, hp, hl⟩ := h
  refine ⟨l.map fun p => ((p.1 - δ) / γ, p.2), by simp, ?_, fun x hx => ⟨?_, ?_⟩⟩
  · rw [List.pairwise_map]
    exact hp.imp fun {p q} h => (div_lt_div_iff_of_pos_right hγ).2 (by linarith)
  · refine (hl _ (by simpa using hx)).1.trans ⟨fun ⟨p, hp, e⟩ =>
      ⟨_, List.mem_map_of_mem hp, (slide_eq_place hγ.ne').1 e⟩, fun ⟨_, hp, e⟩ => ?_⟩
    obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hp
    exact ⟨p, hp', (slide_eq_place hγ.ne').2 e⟩
  · simp only [List.forall_mem_map]
    intro p hp e
    have h1 := (hl _ (by simpa using hx)).2 p hp ((slide_eq_place hγ.ne').2 e)
    change slideFrame γ (g (FramedCurves.slide γ δ x)) = _
    rw [h1, slideFrame_signFrame hγ.ne']

theorem continuous_slide {γ δ : ℝ → ℝ} (hγ : Continuous γ) (hδ : Continuous δ) :
    Continuous fun y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ => (slide (γ y.2) (δ y.2) y.1, y.2) := by
  have hr : Continuous fun y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ => y.1 row := by fun_prop
  exact (continuous_fst.add (((((hγ.comp continuous_snd).mul hr).add (hδ.comp continuous_snd)).sub
    hr).smul continuous_const)).prodMk continuous_snd

/-- **Stretching the row.** -/
theorem isFamily_slide (h : IsFamily a b T f) {γ δ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hδ : ContDiff ℝ ∞ δ)
    (h0 : ∀ u, 0 < γ u) (hδ0 : ∀ u, δ u ≤ 0) (hδ1 : ∀ u, 1 ≤ γ u + δ u) :
    IsFamily a b {y | (slide (γ y.2) (δ y.2) y.1, y.2) ∈ T}
      (fun y => slideFrame (γ y.2) (f (slide (γ y.2) (δ y.2) y.1, y.2))) := by
  refine ⟨?_, fun y hy i => ?_, fun y hy => ?_, fun u => ?_, fun u => ?_⟩
  · exact h.isClosed.preimage (continuous_slide hγ.continuous hδ.continuous)
  · induction i using Fin.lastCases with
    | last =>
      have h1 := h.mem_Ioo _ hy (Fin.last k)
      have h2 : slide (γ y.2) (δ y.2) y.1 row = γ y.2 * y.1 row + δ y.2 := slide_row
      change slide (γ y.2) (δ y.2) y.1 row ∈ _ at h1
      rw [h2] at h1
      change y.1 row ∈ _
      have := hδ0 y.2
      have := hδ1 y.2
      constructor
      · exact (mul_pos_iff_of_pos_left (h0 y.2)).1 (by linarith [h1.1])
      · have :=
          (mul_pos_iff_of_pos_left (h0 y.2)).1 (show 0 < γ y.2 * (1 - y.1 row) by linarith [h1.2])
        linarith
    | cast j =>
      have h1 := h.mem_Ioo _ hy j.castSucc
      change slide (γ y.2) (δ y.2) y.1 (depth j) ∈ _ at h1
      rwa [slide_depth] at h1
  · exact isFramedAt_slide hγ hδ (fun u => (h0 u).ne') (h.framed _ hy)
  · have h1 := IsStandard.slide (δ := δ u) (h.bottom u) (h0 u)
    exact h1
  · have h1 := IsStandard.slide (δ := δ u) (h.top u) (h0 u)
    exact h1

open Classical in
/-- The bases of two families together. -/
def unionFrame (T : Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ))
    (f f' : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)))
    (y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ) : Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)) :=
  if y ∈ T then f y else f' y

theorem IsStandard.union {S S' S'' : Set (EuclideanSpace ℝ (Fin (k + 2)))}
    {g g' g'' : EuclideanSpace ℝ (Fin (k + 2)) → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}
    {s : Set ℝ}
    (h : IsStandard S g s a) (h' : IsStandard S' g' s c) {t : ℝ} (ht : t ∈ s)
    (hw : ∀ x ∈ S, ∀ y ∈ S', x row < y row) (hS : ∀ x, x ∈ S'' ↔ x ∈ S ∨ x ∈ S')
    (hg : ∀ x ∈ S, g'' x = g x) (hg' : ∀ x ∈ S', g'' x = g' x) : IsStandard S'' g'' s (a ++ c) := by
  obtain ⟨l, rfl, hp, hl⟩ := h
  obtain ⟨l', rfl, hp', hl'⟩ := h'
  refine ⟨l ++ l', by simp, List.pairwise_append.2 ⟨hp, hp', fun p hp q hq =>
    ?_⟩, fun x hx => ⟨?_, ?_⟩⟩
  · have := hw _ ((hl (place p.1 t) (by simpa using ht)).1.2 ⟨p, hp, by simp⟩) _
      ((hl' (place q.1 t) (by simpa using ht)).1.2 ⟨q, hq, by simp⟩)
    simpa using this
  · rw [hS, (hl x hx).1, (hl' x hx).1]
    simp only [List.mem_append, or_and_right, exists_or]
  · intro p hp e
    rcases List.mem_append.1 hp with hp | hp
    · rw [hg x ((hl x hx).1.2 ⟨p, hp, e⟩), (hl x hx).2 p hp e]
    · rw [hg' x ((hl' x hx).1.2 ⟨p, hp, e⟩), (hl' x hx).2 p hp e]

/-- **Two families side by side.** -/
theorem isFamily_union (h : IsFamily a b T f) (h' : IsFamily c d T' f')
    (hl : ∀ u x y, (x, u) ∈ T → (y, u) ∈ T' → x row < y row) :
    IsFamily (a ++ c) (b ++ d) (T ∪ T') (unionFrame T f f') := by
  have hdisj : ∀ y ∈ T', y ∉ T := fun y hy hy' => lt_irrefl _ (hl y.2 y.1 y.1 hy' hy)
  have hT : ∀ y ∈ T, unionFrame T f f' y = f y := fun y hy => if_pos hy
  have hT' : ∀ y ∈ T', unionFrame T f f' y = f' y := fun y hy => if_neg (hdisj y hy)
  refine ⟨h.isClosed.union h'.isClosed, fun y hy =>
    hy.elim (h.mem_Ioo y) (h'.mem_Ioo y), fun y hy => ?_,
    fun u => (h.bottom u).union (h'.bottom u) self_mem_Iic (fun x hx y hy => hl u x y hx hy)
      (fun x => Iff.rfl) (fun x hx => hT _ hx) fun x hx => hT' _ hx,
    fun u => (h.top u).union (h'.top u) self_mem_Ici (fun x hx y hy => hl u x y hx hy)
      (fun x => Iff.rfl) (fun x hx => hT _ hx) fun x hx => hT' _ hx⟩
  rcases hy with hy | hy
  · refine (h.framed y hy).congr h'.isClosed.isOpen_compl (fun h => hdisj y h hy) ?_ fun z hz =>
      hT z hz.1
    ext z
    simp +contextual [or_iff_left]
  · refine (h'.framed y hy).congr h.isClosed.isOpen_compl (hdisj y hy) ?_ fun z hz => hT' z hz.1
    ext z
    simp +contextual [or_iff_right]

/-- The set `S` with the bases `g` consists of `M`, pressed into the left half, and `N`, pressed
into the
right half. -/
def IsPair (S : Set (EuclideanSpace ℝ (Fin (k + 2))))
    (g : EuclideanSpace ℝ (Fin (k + 2)) → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)))
    (M : FramedCurves k a b) (N : FramedCurves k c d) : Prop :=
  ∀ x, (x ∈ S ↔ slide 2 0 x ∈ M.carrier ∨ slide 2 (-1) x ∈ N.carrier) ∧
    (slide 2 0 x ∈ M.carrier → g x = slideFrame 2 (M.frameAt (slide 2 0 x))) ∧
    (slide 2 (-1) x ∈ N.carrier → g x = slideFrame 2 (N.frameAt (slide 2 (-1) x)))

variable {M M' : FramedCurves k a b} {N N' : FramedCurves k c d}
    {L L' : FramedCurves k (a ++ c) (b ++ d)}

theorem IsPair.curves_eq (h : IsFamily (a ++ c) (b ++ d) T f)
    (h' : IsFamily (a ++ c) (b ++ d) T' f')
    {u u' : ℝ} (hj : IsPair {x | (x, u) ∈ T} (fun x => f (x, u)) M N)
    (hj' : IsPair {x | (x, u') ∈ T'} (fun x => f' (x, u')) M N) : h.curves u = h'.curves u' := by
  refine eq_of_carrier_eq (Set.ext fun x => (hj x).1.trans (hj' x).1.symm) fun x hx _ => ?_
  rcases (hj x).1.1 hx with h1 | h1
  · exact ((hj x).2.1 h1).trans ((hj' x).2.1 h1).symm
  · exact ((hj x).2.2 h1).trans ((hj' x).2.2 h1).symm

theorem unionFrame_left {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ} (hy : y ∈ T) :
    unionFrame T f f' y = f y :=
  if_pos hy

theorem unionFrame_right (hl : ∀ u x y, (x, u) ∈ T → (y, u) ∈ T' → x row < y row)
    {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ} (hy : y ∈ T') : unionFrame T f f' y = f' y :=
  if_neg fun hy' => lt_irrefl _ (hl y.2 y.1 y.1 hy' hy)

/-- **Families side by side.** -/
theorem exists_pair (hF : IsFamily a b T f) (hG : IsFamily c d T' f') :
    ∃ J j, IsFamily (a ++ c) (b ++ d) J j ∧ ∀ u,
      IsPair {x | (x, u) ∈ J} (fun x => j (x, u)) (hF.curves u) (hG.curves u) := by
  have h1 := isFamily_slide hF (γ := fun _ => 2) (δ := fun _ => 0) contDiff_const contDiff_const
    (fun _ => two_pos) (fun _ => le_rfl) fun _ => by norm_num
  have h2 := isFamily_slide hG (γ := fun _ => 2) (δ := fun _ => -1) contDiff_const contDiff_const
    (fun _ => two_pos) (fun _ => by norm_num) fun _ => by norm_num
  have hl : ∀ (u : ℝ) (x y : EuclideanSpace ℝ (Fin (k + 2))), (slide 2 0 x, u) ∈ T →
      (slide 2 (-1) y, u) ∈ T' → x row < y row := fun u x y hx hy => by
    have h3 : slide 2 0 x row < 1 := (hF.mem_Ioo _ hx (Fin.last k)).2
    have h4 : 0 < slide 2 (-1) y row := (hG.mem_Ioo _ hy (Fin.last k)).1
    rw [slide_row] at h3 h4
    linarith
  refine ⟨_, _, isFamily_union h1 h2 hl, fun u x => ⟨Iff.rfl, fun hx => ?_, fun hx => ?_⟩⟩
  · rw [hF.curves_frameAt hx]
    exact unionFrame_left (y := (x, u)) hx
  · rw [hG.curves_frameAt hx]
    have hx' : (x, u) ∈ {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ | (slide 2 (-1) y.1, y.2) ∈ T'} :=
      hx
    exact unionFrame_right hl hx'

theorem IsBeside.mem_iff {a' b' : List Bool} {L : FramedCurves k a' b'} (h : L.IsBeside M N) :
    (∀ x ∈ M.carrier, ∀ y ∈ N.carrier, x row < y row) ∧
    ∀ x, (x ∈ L.carrier ↔ x ∈ M.carrier ∨ x ∈ N.carrier) ∧
      (x ∈ M.carrier → L.frameAt x = M.frameAt x) ∧
      (x ∈ N.carrier → L.frameAt x = N.frameAt x) := by
  obtain ⟨r, hM, hN, h1, h2⟩ := h
  refine ⟨fun x hx y hy => (hM x hx).trans (hN y hy), fun x =>
    ⟨⟨fun hx => ?_, ?_⟩, fun hx => ?_, fun hx => ?_⟩⟩
  · rcases le_total (x row) r with h | h
    · exact .inl ((h1 x h).1.1 hx)
    · exact .inr ((h2 x h).1.1 hx)
  · rintro (hx | hx)
    · exact (h1 x (hM x hx).le).1.2 hx
    · exact (h2 x (hN x hx).le).1.2 hx
  · have hxL := (h1 x (hM x hx).le).1.2 hx
    rw [L.frameAt_eq hxL, M.frameAt_eq hx, (h1 x (hM x hx).le).2 hxL hx]
  · have hxL := (h2 x (hN x hx).le).1.2 hx
    rw [L.frameAt_eq hxL, N.frameAt_eq hx, (h2 x (hN x hx).le).2 hxL hx]

/-- **Tangles side by side are joined to the standard position.** -/
theorem IsBeside.exists_isPair (h : L.IsBeside M N) : ∃ T f, ∃ hT : IsFamily (a ++ c) (b ++ d) T f,
    IsPair {x | (x, 1) ∈ T} (fun x => f (x, 1)) M N ∧ L.IsIsotopic (hT.curves 1) := by
  set s := Real.smoothTransition
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff
  have hs0 : ∀ u, 0 ≤ s u := Real.smoothTransition.nonneg
  have e0 : s 0 = 0 := Real.smoothTransition.zero
  have e1 : s 1 = 1 := Real.smoothTransition.one
  obtain ⟨hlr, hL⟩ := h.mem_iff
  have h1 := isFamily_slide M.isFamily_still (γ := fun u => 1 + s u) (δ := fun _ => 0)
    (contDiff_const.add hs) contDiff_const (fun u => by linarith [hs0 u]) (fun _ => le_rfl)
    fun u => by linarith [hs0 u]
  have h2 := isFamily_slide N.isFamily_still (γ := fun u => 1 + s u) (δ := fun u => -s u)
    (contDiff_const.add hs) hs.neg (fun u => by linarith [hs0 u]) (fun u => by linarith [hs0 u])
    fun u => by linarith
  have hl : ∀ (u : ℝ) (x y : EuclideanSpace ℝ (Fin (k + 2))), slide (1 + s u) 0 x ∈ M.carrier →
      slide (1 + s u) (-s u) y ∈ N.carrier → x row < y row := fun u x y hx hy => by
    have h3 := hlr _ hx _ hy
    rw [slide_row, slide_row] at h3
    have := hs0 u
    exact lt_of_mul_lt_mul_left (by linarith) (show 0 ≤ 1 + s u by linarith)
  have hT := isFamily_union h1 h2 hl
  refine ⟨_, _, hT, fun x => ?_, hT.isIsotopic ⟨fun x => ?_, fun x hx => ?_⟩ (hT.has_curves 1)⟩
  · have e2 : 1 + s 1 = 2 := by rw [e1]; norm_num
    have h3 : ∀ x : EuclideanSpace ℝ (Fin (k + 2)), slide (1 + s 1) (-s 1) x = slide 2 (-1) x :=
      fun x => by
      rw [e2, e1]
    have h4 : ∀ x : EuclideanSpace ℝ (Fin (k + 2)), slide (1 + s 1) 0 x = slide 2 0 x := fun x => by
      rw [e2]
    refine ⟨?_, fun hx => ?_, fun hx => ?_⟩
    · rw [← h3, ← h4]
      rfl
    · rw [← h4] at hx ⊢
      refine (unionFrame_left (y := (x, 1)) hx).trans ?_
      simp only [e2]
    · rw [← h3] at hx ⊢
      have hx' : (x, (1 : ℝ)) ∈ {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ |
        (slide (1 + s y.2) (-s y.2) y.1, y.2) ∈ N.still} := hx
      refine (unionFrame_right hl hx').trans ?_
      simp only [e2]
  · refine (Iff.trans ?_ (hL x).1.symm)
    change slide (1 + s 0) 0 x ∈ M.carrier ∨ slide (1 + s 0) (-s 0) x ∈ N.carrier ↔ _
    simp [e0, slide_one]
  · have h3 : slide (1 + s 0) 0 x = x := by simp [e0, slide_one]
    have h4 : slide (1 + s 0) (-s 0) x = x := by simp [e0, slide_one]
    rw [← L.frameAt_eq hx]
    rcases (hL x).1.1 hx with hx | hx
    · rw [(hL x).2.1 hx]
      refine (unionFrame_left (y := (x, 0)) (by rwa [← h3] at hx)).trans ?_
      simp only [h3]
      simp [e0, slideFrame_one]
    · rw [(hL x).2.2 hx]
      have hx' : (x, (0 : ℝ)) ∈ {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ |
        (slide (1 + s y.2) (-s y.2) y.1, y.2) ∈ N.still} := by rwa [← h4] at hx
      refine (unionFrame_right hl hx').trans ?_
      simp only [h4]
      simp [e0, slideFrame_one]

/-- **Isotopic tangles side by side are isotopic.** -/
theorem IsBeside.isIsotopic (h : L.IsBeside M N) (h' : L'.IsBeside M' N') (hM : M.IsIsotopic M')
    (hN : N.IsIsotopic N') : L.IsIsotopic L' := by
  obtain ⟨T, f, hT, hTj, hL⟩ := h.exists_isPair
  obtain ⟨T', f', hT', hTj', hL'⟩ := h'.exists_isPair
  obtain ⟨A, p, hA, hA0, hA1⟩ := hM.exists_isFamily
  obtain ⟨B, q, hB, hB0, hB1⟩ := hN.exists_isFamily
  obtain ⟨J, j, hJ, hJu⟩ := exists_pair hA hB
  have h0 := hJu 0
  have h1 := hJu 1
  rw [hA.curves_eq_of_has hA0, hB.curves_eq_of_has hB0] at h0
  rw [hA.curves_eq_of_has hA1, hB.curves_eq_of_has hB1] at h1
  refine hL.trans (.trans ?_ hL'.symm)
  rw [IsPair.curves_eq hT hJ hTj h0, IsPair.curves_eq hT' hJ hTj' h1]
  exact hJ.isIsotopic (hJ.has_curves 0) (hJ.has_curves 1)

/-- **Tangles can be placed side by side, up to isotopy.** -/
theorem exists_isBeside (M : FramedCurves k a b) (N : FramedCurves k c d) :
    ∃ (L : FramedCurves k (a ++ c) (b ++ d)) (M' : FramedCurves k a b) (N' : FramedCurves k c d),
      M.IsIsotopic M' ∧ N.IsIsotopic N' ∧ L.IsBeside M' N' := by
  set s := Real.smoothTransition
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff
  have hs0 : ∀ u, 0 ≤ s u := Real.smoothTransition.nonneg
  have e0 : s 0 = 0 := Real.smoothTransition.zero
  have e1 : s 1 = 1 := Real.smoothTransition.one
  have h1 := isFamily_slide M.isFamily_still (γ := fun u => 1 + s u) (δ := fun _ => 0)
    (contDiff_const.add hs) contDiff_const (fun u => by linarith [hs0 u]) (fun _ => le_rfl)
    fun u => by linarith [hs0 u]
  have h2 := isFamily_slide N.isFamily_still (γ := fun u => 1 + s u) (δ := fun u => -s u)
    (contDiff_const.add hs) hs.neg (fun u => by linarith [hs0 u]) (fun u => by linarith [hs0 u])
    fun u => by linarith
  have hl1 : ∀ x ∈ (h1.curves 1).carrier, x row < 1 / 2 := fun x hx => by
    have h3 : slide (1 + s 1) 0 x row < 1 := (M.mem_Ioo _ hx (Fin.last k)).2
    rw [slide_row, e1] at h3
    linarith
  have hl2 : ∀ x ∈ (h2.curves 1).carrier, 1 / 2 < x row := fun x hx => by
    have h3 : 0 < slide (1 + s 1) (-s 1) x row := (N.mem_Ioo _ hx (Fin.last k)).1
    rw [slide_row, e1] at h3
    linarith
  have hK1 := (h1.curves 1).isFamily_still
  have hK2 := (h2.curves 1).isFamily_still
  have hl := fun (_ : ℝ) x y (hx : x ∈ (h1.curves 1).carrier) (hy : y ∈ (h2.curves 1).carrier) =>
    (hl1 x hx).trans (hl2 y hy)
  have hL := isFamily_union hK1 hK2 hl
  refine ⟨hL.curves 0, h1.curves 1, h2.curves 1,
    h1.isIsotopic ⟨fun x => ?_, fun x hx => ?_⟩ (h1.has_curves 1),
    h2.isIsotopic ⟨fun x => ?_, fun x hx => ?_⟩ (h2.has_curves 1),
    1 / 2, hl1, hl2, fun x hx => ⟨?_, fun h h' => ?_⟩, fun x hx => ⟨?_, fun h h' => ?_⟩⟩
  · change slide (1 + s 0) 0 x ∈ M.carrier ↔ _
    simp [e0, slide_one]
  · change slideFrame (1 + s 0) (M.frameAt (slide (1 + s 0) 0 x)) = _
    rw [← M.frameAt_eq hx]
    simp [e0, slide_one, slideFrame_one]
  · change slide (1 + s 0) (-s 0) x ∈ N.carrier ↔ _
    simp [e0, slide_one]
  · change slideFrame (1 + s 0) (N.frameAt (slide (1 + s 0) (-s 0) x)) = _
    rw [← N.frameAt_eq hx]
    simp [e0, slide_one, slideFrame_one]
  · exact or_iff_left fun h => absurd (hl2 x h) (not_lt.2 hx)
  · have h3 : (x, (0 : ℝ)) ∈ (h1.curves 1).still := h'
    exact (unionFrame_left (f := fun y => (h1.curves 1).frameAt y.1)
      (f' := fun y => (h2.curves 1).frameAt y.1) h3).trans ((h1.curves 1).frameAt_eq h')
  · exact or_iff_right fun h => absurd (hl1 x h) (not_lt.2 hx)
  · have h3 : (x, (0 : ℝ)) ∈ (h2.curves 1).still := h'
    exact (unionFrame_right (T := (h1.curves 1).still) (T' := (h2.curves 1).still)
      (f := fun y => (h1.curves 1).frameAt y.1)
      (f' := fun y => (h2.curves 1).frameAt y.1) hl h3).trans ((h2.curves 1).frameAt_eq h')

end FramedCurves

end FurtherTheorems
