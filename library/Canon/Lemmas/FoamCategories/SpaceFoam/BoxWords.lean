/-
Words of foams which agree outside a box.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.NaturalPosition
import Canon.Lemmas.FoamCategories.SpaceFoam.Parts

/-!
# Words of foams which agree outside a box

A foam in natural position is read as a word.  When two foams agree outside an upright box without
seams in its sides, and the parts in the box are read as equivalent words, then so are the foams.

## Main definitions

* `FoamCat.SpaceFoam.AgreeOutside`: the foams agree outside a closed set.

## Main results

* `FoamCat.SpaceFoam.IsNatural.exists_reads`: foams in natural position are read as words.
* `FoamCat.SpaceFoam.exists_reads_of_agreeOutside`: foams which agree outside a box.
-/

open Set Filter Topology
open scoped ContDiff

namespace FoamCat.SpaceFoam

variable {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {F F' : SpaceFoam ι} {N : ℕ} {a b s t t₀ t₁ : ℝ}
  {x y u v w : List ℕ} {D : List Layer} {K : Set ℂ}

theorem IsWall.not_isEvent (h : IsWall F a t) : ¬F.IsEvent ⟨a, t⟩ := by
  rintro (⟨k, h₀, -⟩ | ⟨k, l, -, h₀, -⟩ | ⟨i, h₀⟩)
  exacts [h.1 k h₀, h.1 k h₀, h.2 i h₀]

theorem IsNatural.exists_isLayerOn (hn : F.IsNatural) (hF : F.IsLeftDirected κ N)
    (hg : F.IsGeneric) {x : ℝ} (hx : x ∈ Ioo a b) (h : F.IsEvent ⟨x, t⟩) :
    ∃ l, IsLayerOn κ F a b t l := by
  obtain ⟨g, hz⟩ := h.exists_isNodeAt hF hg hn
  have hne : ∀ y, y ≠ x → ¬F.IsEvent ⟨y, t⟩ := fun y hy hy' =>
    hy (congrArg Complex.re (hn.height _ _ hy' h rfl))
  obtain ⟨u, hu⟩ := hn.exists_isSlice hF (I := Ico a x) (t := t) fun y hy => hne y hy.2.ne
  obtain ⟨v, hv⟩ := hn.exists_isSlice hF (I := Ioc x b) (t := t) fun y hy => hne y hy.1.ne'
  exact ⟨(u, g, v), x, hx, hz, hu, hv⟩

/-- The part of a foam in natural position between two walls is read as a word. -/
theorem IsNatural.exists_readsOn [Finite ι] (hn : F.IsNatural) (hF : F.IsLeftDirected κ N)
    (hg : F.IsGeneric) (h : t₀ ≤ t₁) (ha : ∀ t ∈ Icc t₀ t₁, IsWall F a t)
    (hb : ∀ t ∈ Icc t₀ t₁, IsWall F b t) (h₀ : ∀ x ∈ Icc a b, ¬F.IsEvent ⟨x, t₀⟩)
    (h₁ : ∀ x ∈ Icc a b, ¬F.IsEvent ⟨x, t₁⟩) : ∃ x D y, ReadsOn κ F a b t₀ x D t₁ y := by
  have hfin : {z | F.IsEvent z ∧ z.re ∈ Ioo a b ∧ z.im ∈ Ioo t₀ t₁}.Finite :=
    (hn.finite_isEvent hF hg).subset fun z hz => hz.1
  refine hF.exists_readsOn h ha hb (hfin.toFinset.image Complex.im) (fun t ht => ?_)
    fun t ht ht' => hn.exists_isSlice hF fun x hx hxt => ht' ?_
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 ht
    obtain ⟨hz, hz₁, hz₂⟩ := (Finite.mem_toFinset _).1 hz
    exact ⟨hz₂.1, hz₂.2, hn.exists_isLayerOn hF hg hz₁ hz⟩
  · refine Finset.mem_image.2 ⟨⟨x, t⟩, (Finite.mem_toFinset _).2 ⟨hxt, ?_, ?_⟩, rfl⟩
    · exact ⟨hx.1.lt_of_ne fun h => (ha t ht).not_isEvent (h ▸ hxt),
        hx.2.lt_of_ne fun h => (hb t ht).not_isEvent (h ▸ hxt)⟩
    · exact ⟨ht.1.lt_of_ne fun h => h₀ x hx (h ▸ hxt), ht.2.lt_of_ne fun h => h₁ x hx (h ▸ hxt)⟩

/-! ### Foams which agree outside a closed set -/

/-- The foams `F` and `F'` agree outside the set `K`. -/
structure AgreeOutside (F F' : SpaceFoam ι) (K : Set ℂ) : Prop where
  isClosed : IsClosed K
  gap : ∀ k, ∀ z ∉ K, F'.gap k z = F.gap k z
  dot : ∀ i, F'.dot i = F.dot i ∨ F.dot i ∈ K ∧ F'.dot i ∈ K

namespace AgreeOutside

variable {z : ℂ} {g : Node} (h : AgreeOutside F F' K)
include h

theorem symm : AgreeOutside F' F K where
  isClosed := h.isClosed
  gap k z hz := (h.gap k z hz).symm
  dot i := (h.dot i).imp Eq.symm And.symm

theorem eventuallyEq (hz : z ∉ K) (k : ℕ) : F'.gap k =ᶠ[𝓝 z] F.gap k :=
  Filter.mem_of_superset (h.isClosed.isOpen_compl.mem_nhds hz) (h.gap k)

theorem dx_eventuallyEq (hz : z ∉ K) (k : ℕ) : dx (F'.gap k) =ᶠ[𝓝 z] dx (F.gap k) :=
  (h.eventuallyEq hz k).fderiv.mono fun w hw => by rw [dx, dx, hw]

theorem dot_eq_iff (hz : z ∉ K) (i : ι) : F'.dot i = z ↔ F.dot i = z := by
  obtain hi | ⟨h₁, h₂⟩ := h.dot i
  · rw [hi]
  · exact iff_of_false (fun h => hz (h ▸ h₂)) fun h => hz (h ▸ h₁)

theorem isNodeAt (hz : z ∉ K) (hg : F.IsNodeAt κ z g) : F'.IsNodeAt κ z g := by
  have h₀ := fun k => h.gap k z hz
  have h₁ : ∀ k, dx (F'.gap k) z = dx (F.gap k) z := fun k => (h.dx_eventuallyEq hz k).self_of_nhds
  have h₂ : ∀ k, dt (F'.gap k) z = dt (F.gap k) z := fun k => by
    rw [dt, dt, (h.eventuallyEq hz k).fderiv_eq]
  have h₃ : ∀ k, dx (dx (F'.gap k)) z = dx (dx (F.gap k)) z := fun k => by
    rw [dx, dx, (h.dx_eventuallyEq hz k).fderiv_eq]
  cases g <;> simpa only [IsNodeAt, h₀, h₁, h₂, h₃, ne_eq, h.dot_eq_iff hz] using hg

theorem isEvent (hz : z ∉ K) (he : F.IsEvent z) : F'.IsEvent z := by
  simpa only [IsEvent, h.gap _ z hz, (h.dx_eventuallyEq hz _).self_of_nhds, h.dot_eq_iff hz]
    using he

theorem isWall (hz : (⟨a, t⟩ : ℂ) ∉ K) (hw : IsWall F a t) : IsWall F' a t :=
  ⟨fun k => by rw [h.gap k _ hz]; exact hw.1 k, fun i hi => hw.2 i ((h.dot_eq_iff hz i).1 hi)⟩

theorem isSlice {I : Set ℝ} (hI : ∀ x ∈ I, (⟨x, t⟩ : ℂ) ∉ K) (hs : F.IsSlice I t w) :
    F'.IsSlice I t w := by
  obtain ⟨⟨xs, h₀, h₁, h₂⟩, h₃, h₄⟩ := hs
  refine ⟨⟨xs, h₀, h₁, fun x k => ?_⟩, fun x hx k hk => ?_, fun i hi hx => ?_⟩
  · rw [← h₂]
    exact and_congr_right fun hx => by rw [h.gap k _ (hI x hx)]
  · rw [(h.dx_eventuallyEq (hI x hx) k).self_of_nhds]
    exact h₃ x hx k ((h.gap k _ (hI x hx)).symm.trans hk)
  · have h₅ : F.dot i = F'.dot i :=
      (h.dot_eq_iff (z := F'.dot i) (by simpa [← hi] using hI _ hx) i).1 rfl
    exact h₄ i (by rw [h₅, hi]) (by rwa [h₅])

theorem isLayerOn {l : Layer} (hab : ∀ x ∈ Icc a b, (⟨x, t⟩ : ℂ) ∉ K)
    (hl : IsLayerOn κ F a b t l) : IsLayerOn κ F' a b t l := by
  obtain ⟨x, hx, h₀, h₁, h₂⟩ := hl
  exact ⟨x, hx, h.isNodeAt (hab x (Ioo_subset_Icc_self hx)) h₀,
    h.isSlice (fun y hy => hab y ⟨hy.1, hy.2.le.trans hx.2.le⟩) h₁,
    h.isSlice (fun y hy => hab y ⟨hx.1.le.trans hy.1.le, hy.2⟩) h₂⟩

theorem readsOn (hab : ∀ x ∈ Icc a b, ∀ t ∈ Icc t₀ t₁, (⟨x, t⟩ : ℂ) ∉ K)
    (hD : ReadsOn κ F a b t₀ x D t₁ y) : ReadsOn κ F' a b t₀ x D t₁ y := by
  induction hD with
  | nil h' slice => exact .nil h' fun t ht => h.isSlice (fun x hx => hab x hx t ht) (slice t ht)
  | cons h₀ h₁ below node above rest ih =>
    have h₂ := rest.le
    exact .cons h₀ h₁
      (fun s hs => h.isSlice (fun x hx => hab x hx s ⟨hs.1, hs.2.le.trans (h₁.le.trans h₂)⟩)
        (below s hs))
      (h.isLayerOn (fun x hx => hab x hx _ ⟨h₀.le, h₁.le.trans h₂⟩) node)
      (fun s hs => h.isSlice (fun x hx => hab x hx s ⟨h₀.le.trans hs.1.le, hs.2.trans h₂⟩)
        (above s hs))
      (ih fun x hx t ht => hab x hx t ⟨h₀.le.trans (h₁.le.trans ht.1), ht.2⟩)

end AgreeOutside

theorem ReadsOn.isSlice_right (h : ReadsOn κ F a b t₀ x D t₁ y) : F.IsSlice (Icc a b) t₁ y := by
  induction h with
  | nil h slice => exact slice _ (right_mem_Icc.2 h)
  | cons _ _ _ _ _ _ ih => exact ih

/-- A foam has no seams and no dots at the sides. -/
theorem IsLeftDirected.isWall (hF : F.IsLeftDirected κ N) (ha : 1 ≤ |a|) : IsWall F a t :=
  ⟨fun k => hF.side k ⟨a, t⟩ ha, fun i hi => ha.not_gt (by
    have := (hF.dot i _ _ _ rfl).2.2.1
    rwa [hi] at this)⟩

theorem IsSlice.of_subset {I J : Set ℝ} (h : F.IsSlice I t w) (hF : F.IsLeftDirected κ N)
    (hIJ : I ⊆ J) (hJ : ∀ x ∈ J, |x| < 1 → x ∈ I) : F.IsSlice J t w := by
  have hz : ∀ x ∈ J, ∀ k, F.gap k ⟨x, t⟩ = 0 → x ∈ I := fun x hx k hk =>
    hJ x hx (not_le.1 fun hx => hF.side k ⟨x, t⟩ hx hk)
  obtain ⟨⟨xs, h₀, h₁, h₂⟩, h₃, h₄⟩ := h
  refine ⟨⟨xs, h₀, h₁, fun x k => ?_⟩, fun x hx k hk => h₃ x (hz x hx k hk) k hk,
    fun i hi hx => h₄ i hi (hJ _ hx (hF.dot i _ _ _ rfl).2.2.1)⟩
  rw [← h₂]
  exact ⟨fun h => ⟨hz x h.1 k h.2, h.2⟩, fun h => ⟨hIJ h.1, h.2⟩⟩

/-- Between the heights `t₀` and `t₁` the whole foam is read. -/
theorem ReadsOn.reads (h : ReadsOn κ F (-1) 1 t₀ x D t₁ y) (hF : F.IsLeftDirected κ N) :
    F.Reads κ t₀ x D t₁ y := by
  have hs : ∀ {t w}, F.IsSlice (Icc (-1) 1) t w → F.IsSlice univ t w := fun h =>
    h.of_subset hF (subset_univ _) fun x _ hx => abs_le.1 hx.le
  induction h with
  | nil h slice => exact .nil h fun t ht => hs (slice t ht)
  | cons h₀ h₁ below node above rest ih =>
    obtain ⟨x, hx, h₂, h₃, h₄⟩ := node
    exact .cons h₀ h₁ (fun s h => hs (below s h)) ⟨x, h₂,
      h₃.of_subset hF (fun y hy => hy.2) fun y hy hy' => ⟨(abs_lt.1 hy').1.le, hy⟩,
      h₄.of_subset hF (fun y hy => hy.1) fun y hy hy' => ⟨hy, (abs_lt.1 hy').2.le⟩⟩
      (fun s h => hs (above s h)) ih

/-- **Foams in natural position are read as words.** -/
theorem IsNatural.exists_reads [Finite ι] (hn : F.IsNatural) (hF : F.IsLeftDirected κ N)
    (hg : F.IsGeneric) : ∃ x D y, F.Reads κ (-1) x D 1 y := by
  have he : ∀ {t : ℝ}, 1 ≤ |t| → ∀ x, ¬F.IsEvent ⟨x, t⟩ := fun ht x hx =>
    ht.not_gt (hF.abs_lt_one_of_isEvent hx).2
  obtain ⟨x, D, y, h⟩ := hn.exists_readsOn hF hg (a := -1) (b := 1) (t₀ := -1) (t₁ := 1)
    (by norm_num) (fun t _ => hF.isWall (by simp)) (fun t _ => hF.isWall (by simp))
    (fun x _ => he (by simp) x) (fun x _ => he (by simp) x)
  exact ⟨x, D, y, h.reads hF⟩

theorem IsNatural.not_isLayerOn (hn : F.IsNatural) {c : ℝ} {l l' : Layer}
    (h : IsLayerOn κ F a b t l) : ¬IsLayerOn κ F b c t l' := by
  obtain ⟨x, hx, h₀, -⟩ := h
  rintro ⟨y, hy, h₁, -⟩
  have := congrArg Complex.re (hn.height _ _ h₀.isEvent h₁.isEvent rfl)
  exact (hx.2.trans hy.1).ne this

variable {O : Finset ℕ} {α β p q : ℝ}

/-- The words of three parts of a foam side by side are combined to a word of the foam. -/
theorem IsNatural.exists_merge (hn : F.IsNatural) {a b c d : ℝ} {u u₁ v v₁ w w₁ : List ℕ}
    {L E R : List Layer} (hL : ReadsOn κ F a b t₀ u L t₁ u₁) (hE : ReadsOn κ F b c t₀ w E t₁ w₁)
    (hR : ReadsOn κ F c d t₀ v R t₁ v₁) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hb : ∀ t ∈ Icc t₀ t₁, IsWall F b t) (hc : ∀ t ∈ Icc t₀ t₁, IsWall F c t) :
    ∃ M, ReadsOn κ F a d t₀ (u ++ w ++ v) M t₁ (u₁ ++ w₁ ++ v₁) ∧
      Equivalent O (u ++ w ++ v) (u₁ ++ w₁ ++ v₁) (beside [] L (w ++ v) ++ beside u₁ E v ++
        beside (u₁ ++ w₁) R []) M := by
  obtain ⟨P, hP, hP'⟩ := hL.exists_merge (O := openAt O v) hE hab hbc hb
    fun _ _ _ => hn.not_isLayerOn
  obtain ⟨M, hM, hM'⟩ := hP.exists_merge (O := O) hR (hab.trans hbc) hcd hc
    fun _ _ _ => hn.not_isLayerOn
  refine ⟨M, hM, .trans ?_ hM'⟩
  have := (hP'.beside v []).append_right (z := u₁ ++ w₁ ++ v₁) (E := beside (u₁ ++ w₁) R [])
    (by simpa using hR.isPath.beside (u₁ ++ w₁) [])
  simpa [beside_beside] using this

/-- **Foams which agree outside a box** without seams in its sides are read as equivalent words when
the parts in the box are. -/
theorem exists_reads_of_agreeOutside [Finite ι] (hF : F.IsLeftDirected κ N) (hg : F.IsGeneric)
    (hn : F.IsNatural) (hF' : F'.IsLeftDirected κ N) (hg' : F'.IsGeneric) (hn' : F'.IsNatural)
    (h : AgreeOutside F F' K) (hK : K ⊆ Ioo α β ×ℂ Ioo p q) (hα : -1 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1)
    (hp : -1 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1)
    (hw : ∀ t ∈ Icc p q, IsWall F α t ∧ IsWall F β t) (hp₀ : ∀ x, ¬F.IsEvent ⟨x, p⟩)
    (hq₀ : ∀ x, ¬F.IsEvent ⟨x, q⟩)
    (hE : ∀ v w w₁ E E', F.IsSlice (Icc β 1) p v → ReadsOn κ F α β p w E q w₁ →
      ReadsOn κ F' α β p w E' q w₁ → Equivalent (openAt O v) w w₁ E E') :
    ∃ x y D D', F.Reads κ (-1) x D 1 y ∧ F'.Reads κ (-1) x D' 1 y ∧ Equivalent O x y D D' := by
  have h1 : ∀ t, IsWall F (-1) t := fun t => hF.isWall (by simp)
  have h2 : ∀ t, IsWall F 1 t := fun t => hF.isWall (by simp)
  have he : ∀ {t : ℝ}, 1 ≤ |t| → ∀ x, ¬F.IsEvent ⟨x, t⟩ := fun ht x hx =>
    ht.not_gt (hF.abs_lt_one_of_isEvent hx).2
  obtain ⟨x, D₁, y₁, hD₁⟩ := hn.exists_readsOn hF hg hp (fun t _ => h1 t) (fun t _ => h2 t)
    (fun x _ => he (by simp) x) (fun x _ => hp₀ x)
  obtain ⟨x₂, D₂, y, hD₂⟩ := hn.exists_readsOn hF hg hq (fun t _ => h1 t) (fun t _ => h2 t)
    (fun x _ => hq₀ x) (fun x _ => he (by simp) x)
  obtain ⟨u, L, u₁, hL⟩ := hn.exists_readsOn hF hg hpq (fun t _ => h1 t) (fun t ht => (hw t ht).1)
    (fun x _ => hp₀ x) (fun x _ => hq₀ x)
  obtain ⟨v, R, v₁, hR⟩ := hn.exists_readsOn hF hg hpq (fun t ht => (hw t ht).2) (fun t _ => h2 t)
    (fun x _ => hp₀ x) (fun x _ => hq₀ x)
  obtain ⟨w, E, w₁, hE₁⟩ := hn.exists_readsOn hF hg hpq (fun t ht => (hw t ht).1)
    (fun t ht => (hw t ht).2) (fun x _ => hp₀ x) (fun x _ => hq₀ x)
  have hKp : ∀ x, (⟨x, p⟩ : ℂ) ∉ K := fun x hx => (hK hx).2.1.false
  have hKq : ∀ x, (⟨x, q⟩ : ℂ) ∉ K := fun x hx => (hK hx).2.2.false
  have hKα : ∀ t, ∀ x ≤ α, (⟨x, t⟩ : ℂ) ∉ K := fun t x hxα hx => (hK hx).1.1.not_ge hxα
  have hKβ : ∀ t, ∀ x ≥ β, (⟨x, t⟩ : ℂ) ∉ K := fun t x hxβ hx => (hK hx).1.2.not_ge hxβ
  have hw' : ∀ t ∈ Icc p q, IsWall F' α t ∧ IsWall F' β t := fun t ht =>
    ⟨h.isWall (hKα t α le_rfl) (hw t ht).1, h.isWall (hKβ t β le_rfl) (hw t ht).2⟩
  obtain ⟨w', E', w₁', hE₁'⟩ := hn'.exists_readsOn hF' hg' hpq (fun t ht => (hw' t ht).1)
    (fun t ht => (hw' t ht).2) (fun x _ hx => hp₀ x (h.symm.isEvent (hKp x) hx))
    (fun x _ hx => hq₀ x (h.symm.isEvent (hKq x) hx))
  obtain rfl := (h.isSlice (fun x _ => hKp x) hE₁.isSlice_left).unique hE₁'.isSlice_left
  obtain rfl := (h.isSlice (fun x _ => hKq x) hE₁.isSlice_right).unique hE₁'.isSlice_right
  obtain ⟨M, hM, hM₁⟩ := hn.exists_merge (O := O) hL hE₁ hR hα hαβ hβ (fun t ht => (hw t ht).1)
    fun t ht => (hw t ht).2
  obtain ⟨M', hM', hM₁'⟩ := hn'.exists_merge (O := O)
    (h.readsOn (fun x hx t _ => hKα t x hx.2) hL) hE₁'
    (h.readsOn (fun x hx t _ => hKβ t x hx.1) hR) hα hαβ hβ (fun t ht => (hw' t ht).1)
    fun t ht => (hw' t ht).2
  obtain rfl := hD₁.isSlice_right.unique hM.isSlice_left
  obtain rfl := hM.isSlice_right.unique hD₂.isSlice_left
  have hMM : Equivalent O (u ++ w ++ v) (u₁ ++ w₁ ++ v₁) M M' := by
    refine hM₁.symm.trans (.trans ?_ hM₁')
    have h₁ := (hE v w w₁ E E' hR.isSlice_left hE₁ hE₁').beside v u₁
    have h₂ := (h₁.append_left (x := u ++ w ++ v) (D := beside [] L (w ++ v))
      (by simpa using hL.isPath.beside [] (w ++ v))).append_right (z := u₁ ++ w₁ ++ v₁)
      (E := beside (u₁ ++ w₁) R []) (by simpa using hR.isPath.beside (u₁ ++ w₁) [])
    simpa using h₂
  have hKD : ∀ x, ∀ t ≤ p, (⟨x, t⟩ : ℂ) ∉ K := fun x t ht hx => (hK hx).2.1.not_ge ht
  have hKD' : ∀ x, ∀ t ≥ q, (⟨x, t⟩ : ℂ) ∉ K := fun x t ht hx => (hK hx).2.2.not_ge ht
  refine ⟨x, y, D₁ ++ (M ++ D₂), D₁ ++ (M' ++ D₂),
    (hD₁.reads hF).append ((hM.reads hF).append (hD₂.reads hF)),
    ((h.readsOn (fun x _ t ht => hKD x t ht.2) hD₁).reads hF').append ((hM'.reads hF').append
      ((h.readsOn (fun x _ t ht => hKD' x t ht.1) hD₂).reads hF')),
    (hMM.append_right hD₂.isPath).append_left hD₁.isPath⟩

end FoamCat.SpaceFoam
