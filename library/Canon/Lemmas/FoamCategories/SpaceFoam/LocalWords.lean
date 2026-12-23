/-
Foams which differ by a local move are read as equivalent words.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.BoxWords
import Canon.Lemmas.FoamCategories.SpaceFoam.NaturalBox
import Canon.Lemmas.FoamCategories.SpaceFoam.SliceCuts

/-!
# Words of foams which differ by a local move

Two foams in natural position which differ only in an upright box, where the seams of both are
braids, have the same dots there and are read as equivalent words.

## Main results

* `FoamCat.SpaceFoam.ReadsOn.exists_dots`: the dots of a part of a foam.
* `FoamCat.SpaceFoam.IsBraidedOn.isBraid`: a braid of seams is read as a braid.
* `FoamCat.SpaceFoam.IsLocalMove.exists_reads`: foams which differ by a local move are read as
  equivalent words.
-/

open Set Filter Topology
open scoped ContDiff

namespace FoamCat.SpaceFoam

variable {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {F F' : SpaceFoam ι} {N : ℕ} {a b t t₀ t₁ : ℝ}
  {x y v w : List ℕ} {D : List Layer} {K : Set ℂ} {O : Finset ℕ}

/-! ### The nodes of a part of a foam -/

theorem ReadsOn.exists_isNodeAt {g : Node} (h : ReadsOn κ F a b t₀ x D t₁ y) (hg : g ∈ nodes D) :
    ∃ z ∈ Ioo a b ×ℂ Ioo t₀ t₁, F.IsNodeAt κ z g := by
  induction h with
  | nil h slice => simp [nodes] at hg
  | @cons t₀ t t' t₁ u v y g' D h₀ h₁ below node above rest ih =>
    rw [nodes_cons, List.mem_cons] at hg
    obtain rfl | hg := hg
    · obtain ⟨x, hx, hz, -⟩ := node
      exact ⟨⟨x, t⟩, ⟨hx, h₀, h₁.trans_le rest.le⟩, hz⟩
    · obtain ⟨z, hz, hz'⟩ := ih hg
      exact ⟨z, ⟨hz.1, (h₀.trans h₁).trans hz.2.1, hz.2.2⟩, hz'⟩

/-- The dots of a part of a foam. -/
theorem ReadsOn.exists_dots (h : ReadsOn κ F a b t₀ x D t₁ y) : ∃ S : List ι, S.Nodup ∧
    (∀ i, i ∈ S ↔ F.dot i ∈ Icc a b ×ℂ Icc t₀ t₁) ∧ S.map κ = dots D := by
  induction h with
  | nil h slice => exact ⟨[], .nil, fun i => by
      simpa using fun hi => (slice (F.dot i).im hi.2).dot_notMem i rfl hi.1, rfl⟩
  | @cons t₀ t t' t₁ u v y g' D h₀ h₁ below node above rest ih =>
    obtain ⟨S, hS, hS', hD⟩ := ih
    obtain ⟨x, hx, hz, hu, hv⟩ := node
    have key : ∀ i, F.dot i = ⟨x, t⟩ ∨ i ∈ S ↔ F.dot i ∈ Icc a b ×ℂ Icc t₀ t₁ := fun i => by
      rw [hS' i]
      constructor
      · rintro (hi | hi)
        · exact hi ▸ ⟨Ioo_subset_Icc_self hx, h₀.le, h₁.le.trans rest.le⟩
        · exact ⟨hi.1, (h₀.le.trans h₁.le).trans hi.2.1, hi.2.2⟩
      · rintro ⟨hi, hi₀, hi₁⟩
        rcases lt_trichotomy (F.dot i).im t with hlt | heq | hlt
        · exact ((below _ ⟨hi₀, hlt⟩).dot_notMem i rfl hi).elim
        · rcases lt_trichotomy (F.dot i).re x with hlt | heq' | hlt
          · exact (hu.dot_notMem i heq ⟨hi.1, hlt⟩).elim
          · exact .inl (Complex.ext heq' heq)
          · exact (hv.dot_notMem i heq ⟨hlt, hi.2⟩).elim
        · exact .inr ⟨hi, not_lt.1 fun h =>
            (above _ ⟨hlt, h.le⟩).dot_notMem i rfl hi, hi₁⟩
    have other : (∀ i, F.dot i ≠ ⟨x, t⟩) → dots ((u, g', v) :: D) = dots D → ∃ S : List ι, S.Nodup ∧
        (∀ i, i ∈ S ↔ F.dot i ∈ Icc a b ×ℂ Icc t₀ t₁) ∧ S.map κ = dots ((u, g', v) :: D) :=
      fun h h' => ⟨S, hS, fun i => by simpa [h i] using key i, hD.trans h'.symm⟩
    cases g' with
    | cup k => exact other hz.2.2.2.2 rfl
    | cap k => exact other hz.2.2.2.2 rfl
    | cross k l => exact other hz.2.2.2.2.2.2 rfl
    | dot b a j =>
      obtain ⟨-, i, hi, hκ, hi'⟩ := hz
      refine ⟨i :: S, List.nodup_cons.2 ⟨fun h => ?_, hS⟩, fun l => ?_, by simp [hκ, hD]⟩
      · have := ((hS' i).1 h).2.1
        rw [hi] at this
        exact this.not_gt h₁
      · rw [← key l, List.mem_cons]
        exact or_congr_left ⟨fun h => h ▸ hi, hi' l⟩

/-! ### The words of a box in which the seams are a braid -/

/-- An upright box is a rectangle. -/
theorem box_one (p : ℂ) (a b : ℝ) :
    box p 1 a b = Icc (p.re - a) (p.re + a) ×ℂ Icc (p.im - b) (p.im + b) := by
  ext z
  simp only [box, div_one, Complex.sub_re, Complex.sub_im, abs_le, mem_ofPred_eq,
    Complex.mem_reProdIm, mem_Icc]
  constructor <;> rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem isPreconnected_box (p : ℂ) (a b : ℝ) : IsPreconnected (box p 1 a b) := by
  rw [box_one]
  exact (((convex_Icc _ _).linear_preimage Complex.reLm).inter
    ((convex_Icc _ _).linear_preimage Complex.imLm)).isPreconnected

namespace IsBraidedOn

variable {A : Finset ℕ} {p z : ℂ} {α β : ℝ} (h : IsBraidedOn κ F A p 1 a b)
include h

theorem mem_of_gap_eq_zero (hz : z ∈ box p 1 a b) {k : ℕ} (hk : F.gap k z = 0) : k ∈ A :=
  by_contra fun h' => h.free k h' z hz hk

theorem pos_iff (hF : F.IsLeftDirected κ N) {m : ℕ} (hm : m ∉ A) (hz : z ∈ box p 1 a b) :
    0 < F.gap m z ↔ 0 < F.gap m p := by
  refine pos_iff_of_isPreconnected (isPreconnected_box p a b) (hF.smooth m).continuous.continuousOn
    (h.free m hm) hz ?_
  obtain ⟨h₁, h₂⟩ := hz
  simp [box, (abs_nonneg _).trans h₁, (abs_nonneg _).trans h₂]

/-- The strands of a slice of the box. -/
theorem mem_of_isSlice (hF : F.IsLeftDirected κ N) (hB : ∀ x ∈ Icc α β, (⟨x, t⟩ : ℂ) ∈ box p 1 a b)
    (hw : F.IsSlice (Icc α β) t w) {k : ℕ} (hk : k ∈ w) : k ∈ A ∧ 0 < k ∧ k < N := by
  obtain ⟨x, hx, h₀⟩ := hw.exists_gap_eq_zero hk
  exact ⟨h.mem_of_gap_eq_zero (hB x hx) h₀, hF.of_gap_eq_zero h₀⟩

/-- The strands have different colours. -/
theorem nodup_of_isSlice (hF : F.IsLeftDirected κ N)
    (hB : ∀ x ∈ Icc α β, (⟨x, t⟩ : ℂ) ∈ box p 1 a b) (hw : F.IsSlice (Icc α β) t w) : w.Nodup := by
  have hA := fun k hk => (h.mem_of_isSlice hF hB hw (k := k) hk).1
  obtain ⟨⟨L, rfl, hL, hL'⟩, -⟩ := isSlice_iff.1 hw
  have key : ∀ {x y k}, (x, k) ∈ L → (y, k) ∈ L → ¬x < y := fun {x y k} hx hy hxy => by
    have hx' := (hL' x k).2 hx
    have hy' := (hL' y k).2 hy
    have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => F.gap k ⟨x, t⟩) (dx (F.gap k) ⟨x, t⟩) x :=
      fun x => hasDerivAt_dx (z := ⟨x, t⟩) ((hF.smooth k).differentiable (by simp) _)
    obtain ⟨c, hc, h₀⟩ := exists_deriv_eq_zero hxy
      (fun y _ => (hd y).continuousAt.continuousWithinAt) (hx'.2.trans hy'.2.symm)
    exact h.seam k (hA k (List.mem_map.2 ⟨_, hx, rfl⟩)) ⟨c, t⟩
      (hB c ⟨hx'.1.1.trans hc.1.le, hc.2.le.trans hy'.1.2⟩) ((hd c).deriv.symm.trans h₀)
  refine (List.nodup_map_iff_inj_on (.of_map Prod.fst (hL.imp fun h => h.ne))).2 ?_
  rintro ⟨x, k⟩ hx ⟨y, l⟩ hy (rfl : k = l)
  rw [le_antisymm (not_lt.1 (key hy hx)) (not_lt.1 (key hx hy))]

/-- Open cuts separate any three strands. -/
theorem splits_of_length_eq_three (hx : ∀ k ∈ x, k ∈ A ∧ 0 < k ∧ k < N)
    (hO : ∀ m ∉ A, 0 < m → m < N → 0 < F.gap m p → m ∈ O) {l : List ℕ} (hl : l ⊆ x)
    (hl' : l.length = 3) (hd : l.Nodup) : Splits O x l := by
  have key : ∀ i ∈ l, ∀ j ∈ l, ∀ k ∈ l, i < j → j < k → Splits O x l := by
    intro i hi j hj k hk hij hjk
    obtain ⟨m, hm, him, hmk, hp⟩ := h.corner i (hx i (hl hi)).1 j (hx j (hl hj)).1 k
      (hx k (hl hk)).1 hij hjk
    have hmx : m ∉ x := fun h => hm (hx m h).1
    exact ⟨m, hO m hm (by omega) (hmk.trans (hx k (hl hk)).2.2) hp, hmx, fun h => hmx (hl h),
      ⟨i, hi, him⟩, k, hk, hmk⟩
  obtain ⟨i, j, k, rfl⟩ := List.length_eq_three.1 hl'
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨hij, hik⟩, hjk, -⟩ := hd
  rcases lt_or_gt_of_ne hij with h₁ | h₁ <;> rcases lt_or_gt_of_ne hjk with h₂ | h₂ <;>
    rcases lt_or_gt_of_ne hik with h₃ | h₃
  · exact key i (by simp) j (by simp) k (by simp) h₁ h₂
  · omega
  · exact key i (by simp) k (by simp) j (by simp) h₃ h₂
  · exact key k (by simp) i (by simp) j (by simp) h₃ h₁
  · exact key j (by simp) i (by simp) k (by simp) h₁ h₃
  · exact key j (by simp) k (by simp) i (by simp) h₂ h₃
  · omega
  · exact key k (by simp) j (by simp) i (by simp) h₂ h₁

/-- Some cut is open between two strands which cross each other in both directions. -/
theorem exists_of_isNodeAt (hF : F.IsLeftDirected κ N) {z z' : ℂ} (hz : z ∈ box p 1 a b)
    (hz' : z' ∈ box p 1 a b) {i j : ℕ} (hij : i < j) (h₁ : F.IsNodeAt κ z (.cross i j))
    (h₂ : F.IsNodeAt κ z' (.cross j i)) : ∃ m ∉ A, i < m ∧ m < j ∧ 0 < F.gap m p := by
  have hi := h.mem_of_gap_eq_zero hz h₁.1
  have hj := h.mem_of_gap_eq_zero hz h₁.2.1
  refine (h.touch i hi j hj hij).resolve_right fun h₃ => ?_
  have hc : ∀ k ∈ A, ContinuousOn (fun z => dt (F.gap k) z / dx (F.gap k) z) (box p 1 a b) :=
    fun k hk => (contDiff_dt (hF.smooth k)).continuous.continuousOn.div
      (contDiff_dx (hF.smooth k)).continuous.continuousOn (h.seam k hk)
  refine (((pos_iff_of_isPreconnected (isPreconnected_box p a b) ((hc j hj).sub (hc i hi))
    (fun w hw hw' => h₃ w hw ?_) hz hz').1 (sub_pos.2 h₁.2.2.2.2.1)).trans
    (sub_neg.2 h₂.2.2.2.2.1)).false
  exact (mul_comm _ _).trans
    ((div_eq_div_iff (h.seam j hj w hw) (h.seam i hi w hw)).1 (sub_eq_zero.1 hw'))

theorem isBraid (hF : F.IsLeftDirected κ N) {s t : ℝ} (hB : Icc α β ×ℂ Icc s t ⊆ box p 1 a b)
    (hD : ReadsOn κ F α β s x D t y) (hx : ∀ k ∈ x, k ∈ A ∧ 0 < k ∧ k < N)
    (hO : ∀ m ∉ A, 0 < m → m < N → 0 < F.gap m p → m ∈ O) : IsBraid O x D y where
  isPath := hD.isPath
  node g hg := by
    obtain ⟨z, hz, hz'⟩ := hD.exists_isNodeAt hg
    have hzB := hB ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
    cases g with
    | cup k => exact (h.seam k (h.mem_of_gap_eq_zero hzB hz'.1) z hzB hz'.2.1).elim
    | cap k => exact (h.seam k (h.mem_of_gap_eq_zero hzB hz'.1) z hzB hz'.2.1).elim
    | cross k l => exact .inl ⟨k, l, rfl⟩
    | dot b a j =>
      obtain ⟨-, i, rfl, hi, -⟩ := hz'
      exact .inr ⟨b, a, j, rfl, fun k hk => by simpa [hi] using h.dot i hzB k (hx k hk).1⟩
  once i j hi hj := by
    obtain ⟨z, hz, hz'⟩ := hD.exists_isNodeAt hi
    obtain ⟨w, hw, hw'⟩ := hD.exists_isNodeAt hj
    have hzB := hB ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
    have hwB := hB ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩
    have hiN := (hF.of_gap_eq_zero hz'.1).2
    have hjN := (hF.of_gap_eq_zero hz'.2.1).2
    rcases lt_trichotomy i j with hij | rfl | hij
    · obtain ⟨m, hm, him, hmj, hp⟩ := h.exists_of_isNodeAt hF hzB hwB hij hz' hw'
      exact ⟨m, hO m hm (by omega) (by omega) hp, fun h => hm (hx m h).1,
        by simp [him.ne', hmj.ne], ⟨i, by simp, him⟩, j, by simp, hmj⟩
    · exact hz'.2.2.2.2.1.false.elim
    · obtain ⟨m, hm, hjm, hmi, hp⟩ := h.exists_of_isNodeAt hF hwB hzB hij hw' hz'
      exact ⟨m, hO m hm (by omega) (by omega) hp, fun h => hm (hx m h).1,
        by simp [hjm.ne', hmi.ne], ⟨j, by simp, hjm⟩, i, by simp, hmi⟩

end IsBraidedOn

/-- **Two braids of seams** in the same box, which agree outside a part of it, are read there as
equivalent words. -/
theorem equivalent_of_isBraidedOn {A : Finset ℕ} {p : ℂ} {α β s t : ℝ} (hF : F.IsLeftDirected κ N)
    (hF' : F'.IsLeftDirected κ N) (h : IsBraidedOn κ F A p 1 a b) (h' : IsBraidedOn κ F' A p 1 a b)
    (hK : AgreeOutside F F' K) (hKB : K ⊆ Ioo α β ×ℂ Ioo s t)
    (hB : Icc α β ×ℂ Icc s t ⊆ box p 1 a b) (hαβ : α ≤ β) (hβ : β ≤ 1) (hw : IsWall F β s)
    {E E' : List Layer} (hv : F.IsSlice (Icc β 1) s v) (hE : ReadsOn κ F α β s w E t y)
    (hE' : ReadsOn κ F' α β s w E' t y) : Equivalent (openAt (F.openRight N) v) w y E E' := by
  have hs : ∀ x ∈ Icc α β, (⟨x, s⟩ : ℂ) ∈ box p 1 a b := fun x hx =>
    hB ⟨hx, left_mem_Icc.2 hE.le⟩
  have hO : ∀ m, 0 < m → m < N → 0 < F.gap m ⟨β, s⟩ → m ∈ openAt (F.openRight N) v :=
    fun m hm hm' => (hv.mem_openAt_iff hF.smooth hβ (fun _ _ _ => .rfl) hw.1 (hF.isWall (by simp)).1
      (hF.mem_openRight_iff ⟨hm, hm'⟩ s)).2
  have hβs := hs β (right_mem_Icc.2 hαβ)
  have hx := fun k hk => h.mem_of_isSlice hF hs hE.isSlice_left (k := k) hk
  have h₁ : ∀ m ∉ A, 0 < m → m < N → 0 < F.gap m p → m ∈ openAt (F.openRight N) v :=
    fun m hmA hm hm' hp => hO m hm hm' ((h.pos_iff hF hmA hβs).2 hp)
  have h₂ : ∀ m ∉ A, 0 < m → m < N → 0 < F'.gap m p → m ∈ openAt (F.openRight N) v :=
    fun m hmA hm hm' hp => hO m hm hm' (by
      rw [← hK.gap m ⟨β, s⟩ fun h => (hKB h).1.2.false]
      exact (h'.pos_iff hF' hmA hβs).2 hp)
  obtain ⟨S, hS, hS₁, hS₂⟩ := hE.exists_dots
  obtain ⟨S', hS', hS₁', hS₂'⟩ := hE'.exists_dots
  refine IsBraid.equivalent (h.nodup_of_isSlice hF hs hE.isSlice_left)
    (fun l hl hl' hd => h.splits_of_length_eq_three hx h₁ hl hl' hd) (h.isBraid hF hB hE hx h₁)
    (h'.isBraid hF' hB hE' hx h₂) ?_
  rw [← hS₂, ← hS₂']
  refine ((List.perm_ext_iff_of_nodup hS hS').2 fun i => ?_).map κ
  rw [hS₁, hS₁']
  have hKB' : K ⊆ Icc α β ×ℂ Icc s t := fun z hz =>
    ⟨Ioo_subset_Icc_self (hKB hz).1, Ioo_subset_Icc_self (hKB hz).2⟩
  obtain hi | ⟨hi, hi'⟩ := hK.dot i
  · rw [hi]
  · exact iff_of_true (hKB' hi) (hKB' hi')

/-- Near a vertical segment without seams all others are walls. -/
theorem IsLeftDirected.eventually_isWall [Finite ι] (hF : F.IsLeftDirected κ N) {J : Set ℝ}
    (hJ : IsCompact J) (h : ∀ t ∈ J, ∀ k, F.gap k ⟨a, t⟩ ≠ 0) :
    ∀ᶠ x in 𝓝[≠] a, ∀ t ∈ J, IsWall F x t := by
  have h₁ : ∀ᶠ x in 𝓝 a, ∀ t ∈ J, ∀ k, F.gap k ⟨x, t⟩ ≠ 0 :=
    hJ.eventually_forall_of_forall_eventually fun t ht =>
      (Complex.equivRealProdCLM.symm.continuous.tendsto' (a, t) ⟨a, t⟩ rfl).eventually
        ((hF.eventually_ne (S := ∅) fun k _ => h t ht k).mono fun w hw k => hw k (notMem_empty k))
  have h₂ : ∀ᶠ x in 𝓝[≠] a, x ∉ range fun i => (F.dot i).re :=
    nhdsNE_le_cofinite a (finite_range _).compl_mem_cofinite
  filter_upwards [h₁.filter_mono nhdsWithin_le_nhds, h₂] with x hx hx' t ht
  exact ⟨hx t ht, fun i hi => hx' ⟨i, by simp [hi]⟩⟩

/-- **Foams which differ by a local move** are read as equivalent words, when they are seen through
some motion of the plane. -/
theorem IsLocalMove.exists_reads [Finite ι] (h : IsLocalMove κ F F') (hF : F.IsLeftDirected κ N)
    (hF' : F'.IsLeftDirected κ N) (hG : F.IsGeneric) (hG' : F'.IsGeneric) :
    ∃ φ : ℂ ≃ₜ ℂ, IsPlaneMotion φ ∧ ∃ x y D D', (F.comp φ).Reads κ (-1) x D 1 y ∧
      (F'.comp φ).Reads κ (-1) x D' 1 y ∧ Equivalent (F.openRight N) x y D D' := by
  obtain ⟨φ, A, p, a, b, K, hφ, hn, hn', ha, hb, hbox, hA, hA', hK, hKbox, hgap, hdot⟩ :=
    h.exists_isNatural hF hF' hG hG'
  refine ⟨φ, hφ, ?_⟩
  rw [← openRight_comp hφ]
  have hF₁ := hF.comp hφ
  have hF₁' := hF'.comp hφ
  have hG₁ := hG.comp hF hφ
  have hG₁' := hG'.comp hF' hφ
  generalize F.comp φ = G at *
  generalize F'.comp φ = G' at *
  have hB := box_one p a b
  rw [hB, Complex.interior_reProdIm, interior_Icc, interior_Icc] at hKbox
  have hJ : ∀ {x}, |x - p.re| = a → ∀ t ∈ Icc (p.im - b) (p.im + b), ∀ k, G.gap k ⟨x, t⟩ ≠ 0 :=
    fun {x} hx t ht k hk => by
      have hz : (⟨x, t⟩ : ℂ) ∈ box p 1 a b := by
        simpa [box] using
          And.intro hx.le (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩ : |t - p.im| ≤ b)
      exact hA.side k (hA.mem_of_gap_eq_zero hz hk) _ hz (by simpa using hx) hk
  have hE : ∀ y, ∀ᶠ t in 𝓝[≠] y, ∀ x, ¬G.IsEvent ⟨x, t⟩ := fun y => by
    filter_upwards [nhdsNE_le_cofinite y ((hn.finite_isEvent hF₁ hG₁).image
      Complex.im).compl_mem_cofinite] with t ht x hx using ht ⟨_, hx, rfl⟩
  obtain ⟨α, ⟨hα, hαK⟩, hα₁, hα₂⟩ := ((((hF₁.eventually_isWall isCompact_Icc
    (hJ (x := p.re - a) (by simp [ha.le]))).filter_mono (nhdsGT_le_nhdsNE _)).and
    ((hK.eventually_forall_of_forall_eventually (P := fun x z => x < z.re) fun z hz =>
      continuous_fst.continuousAt.eventually_lt (by fun_prop) (hKbox hz).1.1).filter_mono
      nhdsWithin_le_nhds)).and (Ioo_mem_nhdsGT (sub_lt_self p.re ha))).exists
  obtain ⟨β, ⟨hβ, hβK⟩, hβ₁, hβ₂⟩ := ((((hF₁.eventually_isWall isCompact_Icc
    (hJ (x := p.re + a) (by simp [ha.le]))).filter_mono (nhdsLT_le_nhdsNE _)).and
    ((hK.eventually_forall_of_forall_eventually (P := fun x z => z.re < x) fun z hz =>
      ContinuousAt.eventually_lt (by fun_prop) continuous_fst.continuousAt
        (hKbox hz).1.2).filter_mono nhdsWithin_le_nhds)).and
    (Ioo_mem_nhdsLT (lt_add_of_pos_right p.re ha))).exists
  obtain ⟨s, ⟨hs, hsK⟩, hs₁, hs₂⟩ := ((((hE (p.im - b)).filter_mono (nhdsGT_le_nhdsNE _)).and
    ((hK.eventually_forall_of_forall_eventually (P := fun t z => t < z.im) fun z hz =>
      continuous_fst.continuousAt.eventually_lt (by fun_prop) (hKbox hz).2.1).filter_mono
      nhdsWithin_le_nhds)).and (Ioo_mem_nhdsGT (sub_lt_self p.im hb))).exists
  obtain ⟨t, ⟨ht, htK⟩, ht₁, ht₂⟩ := ((((hE (p.im + b)).filter_mono (nhdsLT_le_nhdsNE _)).and
    ((hK.eventually_forall_of_forall_eventually (P := fun t z => z.im < t) fun z hz =>
      ContinuousAt.eventually_lt (by fun_prop) continuous_fst.continuousAt
        (hKbox hz).2.2).filter_mono nhdsWithin_le_nhds)).and
    (Ioo_mem_nhdsLT (lt_add_of_pos_right p.im hb))).exists
  have hsub : Icc α β ×ℂ Icc s t ⊆ box p 1 a b := fun z hz => hB ▸
    ⟨Icc_subset_Icc hα₁.le hβ₂.le hz.1, Icc_subset_Icc hs₁.le ht₂.le hz.2⟩
  have hK' : K ⊆ Ioo α β ×ℂ Ioo s t := fun z hz => ⟨⟨hαK z hz, hβK z hz⟩, hsK z hz, htK z hz⟩
  have hst : s ≤ t := hs₂.le.trans ht₁.le
  have hαβ : α ≤ β := hα₂.le.trans hβ₁.le
  have h₀ := hbox ⟨α, s⟩ (hsub ⟨left_mem_Icc.2 hαβ, left_mem_Icc.2 hst⟩)
  have h₁ := hbox ⟨β, t⟩ (hsub ⟨right_mem_Icc.2 hαβ, right_mem_Icc.2 hst⟩)
  have hw : ∀ r ∈ Icc s t, IsWall G α r ∧ IsWall G β r := fun r hr =>
    have := Icc_subset_Icc hs₁.le ht₂.le hr
    ⟨hα r this, hβ r this⟩
  have hGG' : AgreeOutside G G' K := ⟨hK.isClosed, hgap, hdot⟩
  exact exists_reads_of_agreeOutside hF₁ hG₁ hn hF₁' hG₁' hn' hGG' hK' (abs_lt.1 h₀.1).1.le hαβ
    (abs_lt.1 h₁.1).2.le (abs_lt.1 h₀.2).1.le hst (abs_lt.1 h₁.2).2.le hw hs ht
    fun v w w₁ E E' hv hE hE' => equivalent_of_isBraidedOn hF₁ hF₁' hA hA' hGG' hK' hsub hαβ
      (abs_lt.1 h₁.1).2.le (hw s (left_mem_Icc.2 hst)).2 hv hE hE'

end FoamCat.SpaceFoam
