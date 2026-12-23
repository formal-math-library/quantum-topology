/-
Lemmas only: sets between the sheets that the field against the directions does not leave.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.Field
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The inner cells

A small translation that on no axis moves towards a sheet nearby takes the points between the
sheets to such points.  Next to a sheet the field against the directions moves away from it, so
the curves along the field do not leave the points whose open box of a small radius lies between
the sheets.

## Main results

* `FloerLinks.Lattice.add_mem_openCells`: translations away from the sheets.
* `FloerLinks.Lattice.mem_innerCells_of_curve`: the inner cells are invariant.
-/

open Grid.Cubical Finset
open scoped ContDiff Topology

noncomputable section

namespace FloerLinks.Lattice

variable {sheets : Set Square} {R : Set Vertex} {v : Vertex} {o : Octant} {p z : ℝ × ℝ × ℝ}

/-- The set of cubes is closed under the steps across the squares off the sheets. -/
theorem mem_of_sameSector (hR : ∀ s : Square, s ∉ sheets → (s.cubeOn true ∈ R ↔ s.cubeOn false ∈ R))
    {o' : Octant} (h : SameSector sheets v o o') (ho : octantCube v o ∈ R) :
    octantCube v o' ∈ R := by
  induction h with
  | refl => exact ho
  | @tail a b _ hab ih =>
    obtain ⟨q, hq, rfl⟩ := hab
    have e₁ := cubeOn_octantFace v a q
    have e₂ := cubeOn_octantFace v (a.flip q) q
    rw [octantFace_flip, Octant.side_flip_self] at e₂
    rw [← e₂]
    rw [← e₁] at ih
    cases ha : a.side q <;> rw [ha] at ih
    exacts [(hR _ hq).2 ih, (hR _ hq).1 ih]

/-- Coordinates add. -/
theorem pointCoord_add (q : Plane) (p e : ℝ × ℝ × ℝ) :
    pointCoord q (p + e) = pointCoord q p + pointCoord q e := by
  cases q <;> rfl

/-- **Octants reached by a translation.**  If the translated point is strictly on the side of each
sheet that it could have crossed, its octants are in the sector of the first point. -/
theorem sameSector_of_translate {a b' : Octant} (hoa : SameSector sheets v o a)
    (hcross : ∀ q c, SameSector sheets v o c → IsExposed sheets v c q →
      c.side q = a.side q → a.side q ≠ b'.side q →
      (∀ r, a.side r = b'.side r → c.side r = a.side r) → False) :
    SameSector sheets v o b' := by
  have move : ∀ c q, SameSector sheets v o c → c.side q = a.side q →
      (∀ r, a.side r = b'.side r → c.side r = a.side r) →
      ∃ c', SameSector sheets v o c' ∧ c'.side q = b'.side q ∧
        (∀ r, r ≠ q → c'.side r = c.side r) ∧
        ∀ r, a.side r = b'.side r → c'.side r = a.side r := by
    intro c q hc hcq hmix
    by_cases hne : a.side q = b'.side q
    · exact ⟨c, hc, hcq.trans hne, fun _ _ => rfl, hmix⟩
    refine ⟨c.flip q, hc.trans (SameSector.flip fun hex => hcross q c hc hex hcq hne hmix), ?_,
      fun r hr => Octant.side_flip_of_ne _ hr, fun r hr => ?_⟩
    · rw [Octant.side_flip_self, hcq]
      cases hs : a.side q <;> cases hs' : b'.side q <;> simp_all
    · rw [Octant.side_flip_of_ne _ fun (e : r = q) => hne (e ▸ hr)]
      exact hmix r hr
  obtain ⟨c₁, hc₁, e₁, k₁, m₁⟩ := move a .yz hoa rfl fun r _ => rfl
  obtain ⟨c₂, hc₂, e₂, k₂, m₂⟩ := move c₁ .xz hc₁ (k₁ _ (by decide)) m₁
  obtain ⟨c₃, hc₃, e₃, k₃, -⟩ := move c₂ .xy hc₂ ((k₂ _ (by decide)).trans (k₁ _ (by decide))) m₂
  have : c₃ = b' := Octant.ext_side fun r => by
    cases r
    exacts [e₃, (k₃ _ (by decide)).trans e₂,
      ((k₃ _ (by decide)).trans (k₂ _ (by decide))).trans e₁]
  exact this ▸ hc₃

/-- **Translations away from the sheets.**  A small translation that on the axes near the planes of
a vertex does not move towards a sheet there keeps a point between the sheets. -/
theorem add_mem_openCells (hac : ∀ u, IsAcuteAt sheets u)
    (hR : ∀ s : Square, s ∉ sheets → (s.cubeOn true ∈ R ↔ s.cubeOn false ∈ R))
    (hp : p ∈ openCells sheets R) (hv : ∀ q, |pointCoord q p - normalCoord q v| ≤ 9 / 16)
    (ho : octantCube v o ∈ cubesAt p) {e : ℝ × ℝ × ℝ} (he : ∀ q, |pointCoord q e| < 1 / 8)
    (hsign : ∀ q b, SameSector sheets v o b → IsExposed sheets v b q →
      |pointCoord q p - normalCoord q v| ≤ 1 / 8 →
      (∀ r, 1 / 8 < |pointCoord r p - normalCoord r v| →
        (b.side r = true ↔ (normalCoord r v : ℝ) ≤ pointCoord r p)) →
      if b.side q then 0 ≤ pointCoord q e else pointCoord q e ≤ 0) :
    p + e ∈ openCells sheets R := by
  classical
  have hvp : IsNear v p := fun q => (hv q).trans_lt (by norm_num)
  have hve : IsNear v (p + e) := fun q => by
    rw [pointCoord_add]
    have := abs_add_le (pointCoord q p - normalCoord q v) (pointCoord q e)
    rw [show pointCoord q p + pointCoord q e - normalCoord q v =
      pointCoord q p - normalCoord q v + pointCoord q e by ring]
    linarith [hv q, he q]
  have key : ∀ b' : Octant, octantCube v b' ∈ cubesAt (p + e) → SameSector sheets v o b' := by
    intro b' hb'
    -- the octant at `p` that shares as much as possible with the new one
    let f : Plane → Bool := fun q => if pointCoord q p = normalCoord q v then b'.side q
      else decide ((normalCoord q v : ℝ) ≤ pointCoord q p)
    let a : Octant := (f .yz, f .xz, f .xy)
    have haside : ∀ q, a.side q = f q := fun q => by cases q <;> rfl
    have hb : ∀ q, if b'.side q then (normalCoord q v : ℝ) ≤ pointCoord q p + pointCoord q e
        else pointCoord q p + pointCoord q e ≤ normalCoord q v := fun q => by
      have h := hb' q
      rw [normalCoord_octantCube, pointCoord_add] at h
      cases hs : b'.side q <;>
        simp only [hs, if_true, Bool.false_eq_true, if_false, Int.cast_sub, Int.cast_one,
          sub_zero, sub_add_cancel] at h ⊢
      exacts [h.2, h.1]
    have ha : octantCube v a ∈ cubesAt p := fun q => by
      obtain ⟨h₁, h₂⟩ := abs_le.1 (hv q)
      rw [normalCoord_octantCube, haside]
      by_cases h : pointCoord q p = normalCoord q v
      · simp only [f, if_pos h]
        cases b'.side q <;>
          simp only [if_true, Bool.false_eq_true, if_false, Int.cast_sub, Int.cast_one,
              sub_zero] <;>
          constructor <;> linarith
      · simp only [f, if_neg h]
        by_cases hle : (normalCoord q v : ℝ) ≤ pointCoord q p
        · simp only [decide_eq_true hle, if_true, sub_zero]
          exact ⟨hle, by linarith⟩
        · simp only [decide_eq_false hle, Bool.false_eq_true, if_false, Int.cast_sub, Int.cast_one]
          exact ⟨by linarith, by linarith [not_le.1 hle]⟩
    have hoa := sameSector_of_pairwise hac hp.2 ho ha
    -- an axis on which the two differ is crossed by the translation
    have cross : ∀ q, a.side q ≠ b'.side q → |pointCoord q p - normalCoord q v| < 1 / 8 ∧
        if a.side q then pointCoord q e < 0 else 0 < pointCoord q e := fun q hne => by
      have h : pointCoord q p ≠ normalCoord q v := fun h => hne (by rw [haside]; exact if_pos h)
      rw [haside] at hne ⊢
      simp only [f, if_neg h] at hne ⊢
      have hb₁ := hb q
      obtain ⟨h₁, h₂⟩ := abs_lt.1 (he q)
      by_cases hle : (normalCoord q v : ℝ) ≤ pointCoord q p
      · have hlt : (normalCoord q v : ℝ) < pointCoord q p := hle.lt_of_ne' h
        simp only [decide_eq_true hle, ne_eq, Bool.true_eq, Bool.not_eq_true, if_true] at hne ⊢
        simp only [hne, Bool.false_eq_true, if_false] at hb₁
        exact ⟨by rw [abs_lt]; constructor <;> linarith, by linarith⟩
      · simp only [decide_eq_false hle, ne_eq, Bool.false_eq, Bool.not_eq_false] at hne ⊢
        simp only [hne, if_true] at hb₁
        have := not_le.1 hle
        exact ⟨by rw [abs_lt]; constructor <;> linarith, by simp; linarith⟩
    refine sameSector_of_translate hoa fun q c hc hex hcq hne hmix => ?_
    obtain ⟨hq, hlt⟩ := cross q hne
    have := hsign q c hc hex hq.le fun r hr => by
      have hra : c.side r = a.side r := hmix r (by_contra fun hn => (cross r hn).1.not_gt hr)
      have hpr : pointCoord r p ≠ normalCoord r v := fun h => by
        rw [h, sub_self, abs_zero] at hr; linarith
      rw [hra, haside]
      simp [f, hpr]
    rw [hcq] at this
    cases hs : a.side q <;>
      simp only [hs, if_true, Bool.false_eq_true, if_false] at hlt this <;> linarith
  refine ⟨fun c hc => ?_, fun c hc c' hc' _ => ?_⟩
  · obtain ⟨b, rfl⟩ := exists_octant_of_isNear hve hc
    exact mem_of_sameSector hR (key b hc) (hp.1 ho)
  · obtain ⟨b, rfl⟩ := exists_octant_of_isNear hve hc
    obtain ⟨b', rfl⟩ := exists_octant_of_isNear hve hc'
    exact (inSector_iff hac).2 ((key b hc).symm.trans (key b' hc'))

/-- The octants of a connected set between the sheets near a vertex are in one sector. -/
theorem sameSector_of_isPreconnected (hac : ∀ u, IsAcuteAt sheets u) {s : Set (ℝ × ℝ × ℝ)}
    (hs : IsPreconnected s) (hsub : s ⊆ openCells sheets R) (hv : ∀ y ∈ s, IsNear v y)
    (hp : p ∈ s) (ho : octantCube v o ∈ cubesAt p) (hz : z ∈ s) {b : Octant}
    (hb : octantCube v b ∈ cubesAt z) : SameSector sheets v o b := by
  by_contra hn
  let A : Set (ℝ × ℝ × ℝ) := {y | ∀ a, octantCube v a ∈ cubesAt y → SameSector sheets v o a}
  let B : Set (ℝ × ℝ × ℝ) := {y | ∀ a, octantCube v a ∈ cubesAt y → ¬SameSector sheets v o a}
  have hA : IsOpen A := isOpen_iff_eventually.2 fun y hy => by
    filter_upwards [eventually_cubesAt_subset y] with y' h a ha
    exact hy a (h ha)
  have hB : IsOpen B := isOpen_iff_eventually.2 fun y hy => by
    filter_upwards [eventually_cubesAt_subset y] with y' h a ha
    exact hy a (h ha)
  have hcov : s ⊆ A ∪ B := fun y hy => by
    obtain ⟨a, ha⟩ := exists_octantCube_mem (hv y hy)
    by_cases h : SameSector sheets v o a
    · exact .inl fun a' ha' => h.trans (sameSector_of_pairwise hac (hsub hy).2 ha ha')
    · exact .inr fun a' ha' h' => h (h'.trans (sameSector_of_pairwise hac (hsub hy).2 ha' ha))
  obtain ⟨y, hy, hyA, hyB⟩ := hs A B hA hB hcov
    ⟨p, hp, fun a ha => sameSector_of_pairwise hac (hsub hp).2 ho ha⟩
    ⟨z, hz, fun a ha h => hn (h.trans (sameSector_of_pairwise hac (hsub hz).2 ha hb))⟩
  obtain ⟨a, ha⟩ := exists_octantCube_mem (hv y hy)
  exact hyB a ha (hyA a ha)

/-- The points whose open box of radius `δ` lies between the sheets. -/
def innerCells (sheets : Set Square) (R : Set Vertex) (δ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | Metric.ball p δ ⊆ openCells sheets R}

/-- Inner cells are between the sheets. -/
theorem innerCells_subset {δ : ℝ} (hδ : 0 < δ) :
    innerCells sheets R δ ⊆ openCells sheets R := fun _ hp => hp (Metric.mem_ball_self hδ)

/-- The inner cells are closed. -/
theorem isClosed_innerCells (δ : ℝ) : IsClosed (innerCells sheets R δ) := by
  refine ⟨isOpen_iff_eventually.2 fun p hp => ?_⟩
  obtain ⟨z, hz, hzn⟩ := Set.not_subset.1 hp
  filter_upwards [(continuous_const.dist continuous_id).continuousAt.eventually
    (gt_mem_nhds (show dist z p < δ from hz))] with p' hp' h
  exact hzn (h hp')

/-- A coordinate is at most the norm. -/
theorem abs_pointCoord_le (q : Plane) (p : ℝ × ℝ × ℝ) : |pointCoord q p| ≤ ‖p‖ := by
  cases q
  exacts [(norm_snd_le p.2).trans (norm_snd_le p), (norm_fst_le p.2).trans (norm_snd_le p),
    norm_fst_le p]

/-- A curve along the field leaves no inner cells: it stays for a short time. -/
theorem eventually_mem_innerCells (hac : ∀ u, IsAcuteAt sheets u)
    (hR : ∀ s : Square, s ∉ sheets → (s.cubeOn true ∈ R ↔ s.cubeOn false ∈ R))
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 16) {γ : ℝ → ℝ × ℝ × ℝ} {k : ℝ → ℝ}
    (hk : ∀ t, 0 ≤ k t) (hγ : ∀ t, HasDerivAt γ (k t • collarField sheets (γ t)) t) {t : ℝ}
    (ht : γ t ∈ innerCells sheets R δ) : ∀ᶠ s in 𝓝[>] t, γ s ∈ innerCells sheets R δ := by
  classical
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun s => (hγ s).continuousAt
  set y := γ t with hy_def
  have hyU := innerCells_subset hδ ht
  set v := nearestVertex y
  obtain ⟨o, ho⟩ := exists_octantCube_mem (isNear_nearestVertex y)
  obtain ⟨d, hd⟩ := (hac v).exists_direction o
  let Q : Plane → Octant → Prop := fun q b => SameSector sheets v o b ∧
    IsExposed sheets v b q ∧ |pointCoord q y - normalCoord q v| < 1 / 4 ∧
    ∀ r, 1 / 4 ≤ |pointCoord r y - normalCoord r v| →
      (b.side r = true ↔ (normalCoord r v : ℝ) ≤ pointCoord r y)
  -- on these axes the field is at least a half in size, away from the sheet
  have hfield : ∀ q b, Q q b → ∀ᶠ s in 𝓝 t,
      if b.side q then 0 < pointCoord q (collarField sheets (γ s))
      else pointCoord q (collarField sheets (γ s)) < 0 := fun q b hQ => by
    have hval : pointCoord q (collarField sheets y) = -d q :=
      pointCoord_mixedField hac hyU.2 (isNear_nearestVertex y) ho ho hd hQ.1 hQ.2.1
        hQ.2.2.1 hQ.2.2.2
    have hcont : ContinuousAt (fun s => pointCoord q (collarField sheets (γ s))) t :=
      ((contDiff_pointCoord q).continuous.continuousAt.comp
        ((contDiffOn_collarField hac R).continuousOn.continuousAt
          ((isOpen_openCells sheets R).mem_nhds hyU))).comp hγc.continuousAt
    rw [hd.2 b q hQ.1 hQ.2.1] at hval
    cases hs : b.side q <;>
      simp only [hs, if_true, Bool.false_eq_true, if_false, Int.cast_neg, Int.cast_one,
        neg_neg] at hval ⊢
    · exact hcont.eventually (gt_mem_nhds (show pointCoord q (collarField sheets y) < 0 by
        linarith))
    · exact hcont.eventually (lt_mem_nhds (show 0 < pointCoord q (collarField sheets y) by
        linarith))
  have hall : ∀ᶠ s in 𝓝 t, ∀ i ∈ (planes ×ˢ (univ : Finset Octant)).filter (fun i => Q i.1 i.2),
      if i.2.side i.1 then 0 < pointCoord i.1 (collarField sheets (γ s))
      else pointCoord i.1 (collarField sheets (γ s)) < 0 :=
    (Finset.eventually_all _).2 fun i hi => hfield i.1 i.2 (mem_filter.1 hi).2
  obtain ⟨ε, hε, hgood⟩ := Metric.eventually_nhds_iff.1 (hall.and
    ((hγc.continuousAt.sub continuousAt_const).norm.eventually
      (gt_mem_nhds (show ‖γ t - y‖ < 1 / 8 by simp [hy_def]))))
  filter_upwards [Ioo_mem_nhdsGT (show t < t + ε by linarith)] with s hs
  intro x hx
  set e := γ s - y with he
  have hz : x - e ∈ Metric.ball y δ := by
    rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
    rwa [show x - e - y = x - γ s by rw [he]; abel]
  have hball : ∀ z ∈ Metric.ball y δ, ∀ q,
      |pointCoord q z - normalCoord q v| ≤ |pointCoord q y - normalCoord q v| + δ ∧
        |pointCoord q y - normalCoord q v| ≤ |pointCoord q z - normalCoord q v| + δ ∧
        |pointCoord q z - pointCoord q y| < δ := fun z hz q => by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h := (abs_pointCoord_le q (z - y)).trans_lt hz
    have e' : pointCoord q (z - y) = pointCoord q z - pointCoord q y := by cases q <;> rfl
    rw [e'] at h
    have h₁ := abs_sub_le (pointCoord q z) (pointCoord q y) (normalCoord q v)
    have h₂ := abs_sub_le (pointCoord q y) (pointCoord q z) (normalCoord q v)
    rw [abs_sub_comm (pointCoord q y) (pointCoord q z)] at h₂
    exact ⟨by linarith, by linarith, h⟩
  have hnear : ∀ z ∈ Metric.ball y δ, ∀ q, |pointCoord q z - normalCoord q v| ≤ 9 / 16 :=
    fun z hz q => by linarith [(hball z hz q).1, abs_sub_nearestVertex y q]
  obtain ⟨oz, hoz⟩ := exists_octantCube_mem (v := v) (p := x - e)
    fun q => (hnear _ hz q).trans_lt (by norm_num)
  have hsec := sameSector_of_isPreconnected hac (convex_ball y δ).isPreconnected ht
    (fun z hz q => (hnear z hz q).trans_lt (by norm_num)) (Metric.mem_ball_self hδ) ho hz hoz
  have hst : dist s t < ε := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hs.1)]; linarith [hs.2]
  rw [show x = x - e + e by abel]
  refine add_mem_openCells hac hR (ht hz) (hnear _ hz) hoz
    (fun q => (abs_pointCoord_le q e).trans_lt (hgood hst).2) fun q b hb hbe hq hfar => ?_
  have hQ : Q q b := ⟨hsec.trans hb, hbe,
    by linarith [(hball _ hz q).2.1], fun r hr => by
      obtain ⟨h₁, h₂, h₃⟩ := hball _ hz r
      rw [hfar r (by linarith)]
      obtain ⟨h₄, h₅⟩ := abs_lt.1 h₃
      rcases le_abs.1 hr with h | h <;> constructor <;> intro _ <;> linarith⟩
  have hmem : (q, b) ∈ (planes ×ˢ (univ : Finset Octant)).filter (fun i => Q i.1 i.2) :=
    mem_filter.2 ⟨mem_product.2 ⟨mem_planes q, mem_univ b⟩, hQ⟩
  have hder : ∀ r, HasDerivAt (fun r => pointCoord q (γ r))
      (k r * pointCoord q (collarField sheets (γ r))) r := fun r => by
    cases q
    exacts [(ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ
        (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt r (hγ r),
      (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ
          (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt r (hγ r),
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt r (hγ r)]
  have heq : pointCoord q e = pointCoord q (γ s) - pointCoord q y := by cases q <;> rfl
  obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope (fun r => pointCoord q (γ r)) _ hs.1
    ((contDiff_pointCoord q).continuous.comp hγc).continuousOn fun r _ => hder r
  have hct : dist c t < ε := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 hc.1)]; linarith [hc.2, hs.2]
  have hsgn := (hgood hct).1 (q, b) hmem
  have hmul : pointCoord q e = k c * pointCoord q (collarField sheets (γ c)) * (s - t) := by
    rw [heq, hce, div_mul_cancel₀ _ (sub_pos.2 hs.1).ne']
  cases hbs : b.side q <;> simp only [hbs, if_true, Bool.false_eq_true, if_false] at hsgn ⊢ <;>
    rw [hmul]
  · exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (hk c) hsgn.le)
      (sub_pos.2 hs.1).le
  · exact mul_nonneg (mul_nonneg (hk c) hsgn.le) (sub_pos.2 hs.1).le

/-- **The inner cells are invariant.**  A curve along the field that starts in the inner cells
within a ball, off which the field vanishes, stays there. -/
theorem mem_innerCells_of_curve (hac : ∀ u, IsAcuteAt sheets u)
    (hR : ∀ s : Square, s ∉ sheets → (s.cubeOn true ∈ R ↔ s.cubeOn false ∈ R))
    {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 16) {ρ₀ ρ : ℝ} (hρ : ρ₀ < ρ)
    (hzero : ∀ x, ρ₀ < ‖x‖ → collarField sheets x = 0) {γ : ℝ → ℝ × ℝ × ℝ} {k : ℝ → ℝ}
    (hk : ∀ t, 0 ≤ k t) (hγ : ∀ t, HasDerivAt γ (k t • collarField sheets (γ t)) t)
    (h₀ : γ 0 ∈ innerCells sheets R δ ∩ Metric.closedBall 0 ρ) {t : ℝ} (ht : 0 ≤ t) :
    γ t ∈ innerCells sheets R δ ∩ Metric.closedBall 0 ρ := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun s => (hγ s).continuousAt
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (s := γ ⁻¹' (innerCells sheets R δ ∩
    Metric.closedBall 0 ρ)) ((((isClosed_innerCells δ).inter Metric.isClosed_closedBall).preimage
      hγc).inter isClosed_Icc) h₀ (fun s hs => ?_) (Set.right_mem_Icc.2 ht)
  refine Filter.inter_mem (eventually_mem_innerCells hac hR hδ hδ₁ hk hγ hs.1.1) ?_
  rcases le_or_gt ‖γ s‖ ρ₀ with h | h
  · refine mem_nhdsWithin_of_mem_nhds ?_
    filter_upwards [hγc.norm.continuousAt.eventually (gt_mem_nhds (h.trans_lt hρ))] with r hr
    show γ r ∈ Metric.closedBall 0 ρ
    simpa using hr.le
  · obtain ⟨ε, hε, hout⟩ := Metric.eventually_nhds_iff.1
      (hγc.norm.continuousAt.eventually (lt_mem_nhds h))
    filter_upwards [Ioo_mem_nhdsGT (show s < s + ε by linarith)] with r hr
    have hconst := constant_of_has_deriv_right_zero (f := γ) (a := s) (b := r) hγc.continuousOn
      (fun u hu => by
        have hu' : dist u s < ε := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hu.1)]; linarith [hu.2, hr.2]
        simpa [hzero _ (hout hu')] using (hγ u).hasDerivWithinAt (s := Set.Ici u))
      r (Set.right_mem_Icc.2 hr.1.le)
    show γ r ∈ Metric.closedBall 0 ρ
    rw [hconst]
    exact hs.1.2

end FloerLinks.Lattice
