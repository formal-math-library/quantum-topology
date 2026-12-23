/-
Composites of surfaces between links.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Between
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Times

/-!
# Composites of surfaces

Two surfaces between links may be put one after the other.  Between them the surface stands still
for a while, so it is cut there, and its map of homology is the product of the two maps.

## Main result

* `FurtherProofs.Orbifold.Ground.LinkSlice.IsMap.exists_apply_eq`: composites.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {G : Ground Y} {a b c : ℝ}

section

variable {E E' : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)} {C C' C'' : ConeStructure (𝓡 3) Y}

/-- **Two surfaces one after the other.**  Between them the surface stands still for a while. -/
private theorem exists_append (hE : G.IsTrack E a b C C') (hE' : G.IsTrack E' b c C' C'') :
    ∃ E'' : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y),
      (∀ p : ℝ × Y, p.1 ≤ b + 1 → (p ∈ E''.zeros ↔ p ∈ E.zeros) ∧
        ∀ D : ConeStructure (𝓡 3) Y, p ∈ D.stillSet E → p ∈ D.stillSet E'') ∧
      ∀ p : ℝ × Y, b - 1 ≤ p.1 → ((p.1 + 2, p.2) ∈ E''.zeros ↔ p ∈ E'.zeros) ∧
        ∀ D : ConeStructure (𝓡 3) Y, p ∈ D.stillSet E' → (p.1 + 2, p.2) ∈ D.stillSet E'' := by
  have hφ := isLocalDiffeomorph_time (Y := Y) (θ := fun t => t - 2) (by fun_prop) fun t => by
    rw [deriv_sub_const_fun, deriv_id'']
    exact one_pos
  let E₂ := E'.comap hφ.contMDiff fun p =>
    ((hφ p).mfderivToContinuousLinearEquiv (by simp)).surjective
  have h2 {D : ConeStructure (𝓡 3) Y} {p : ℝ × Y} (h : (p.1 - 2, p.2) ∈ D.stillSet E') :
      p ∈ D.stillSet E₂ := by
    obtain ⟨k, l, hk, hl, h⟩ := h
    exact ⟨k, l, hk, hl, h.comp hφ.contMDiff⟩
  have h3 {p : ℝ × Y} (hp : b < p.1) (hp' : p.1 < b + 2) : p ∈ E.agreeSet E₂ := by
    have h4 := hE.late (show p ∈ _ from ⟨hp.le, trivial⟩)
    have h5 := h2 (hE'.early (show (p.1 - 2, p.2) ∈ _ from ⟨by
      show p.1 - 2 ≤ b
      linarith, trivial⟩))
    rw [ConeStructure.stillSet_eq surjective_mfderiv_snd] at h4 h5
    exact ConeStructure.mem_agreeSet_trans (ConeStructure.agreeSet_comm.le h4) h5
  let Z : Set (ℝ × Y) := {p | p.1 ≤ b + 1 ∧ p ∈ E.zeros ∨ b + 1 < p.1 ∧ p ∈ E₂.zeros}
  have hZ {p : ℝ × Y} (hp : p.1 < b + 2) : p ∈ Z ↔ p ∈ E.zeros := by
    rcases le_or_gt p.1 (b + 1) with h | h
    · exact ⟨fun h' => h'.elim And.right fun h' => absurd h'.1 h.not_gt, fun h' => .inl ⟨h, h'⟩⟩
    · rw [ConeStructure.mem_zeros_iff_of_mem_agreeSet (h3 (by linarith) hp)]
      exact ⟨fun h' => h'.elim (fun h' => absurd h'.1 h.not_ge) And.right, fun h' => .inr ⟨h, h'⟩⟩
  have hZ' {p : ℝ × Y} (hp : b < p.1) : p ∈ Z ↔ p ∈ E₂.zeros := by
    rcases le_or_gt p.1 (b + 1) with h | h
    · rw [← ConeStructure.mem_zeros_iff_of_mem_agreeSet (h3 hp (by linarith))]
      exact hZ (by linarith)
    · exact ⟨fun h' => h'.elim (fun h' => absurd h'.1 h.not_ge) And.right, fun h' => .inr ⟨h, h'⟩⟩
  have ho : IsOpen {p : ℝ × Y | p.1 < b + 2} := isOpen_lt continuous_fst continuous_const
  have ho' : IsOpen {p : ℝ × Y | b < p.1} := isOpen_lt continuous_const continuous_fst
  obtain ⟨E'', hE'', h4⟩ := ConeStructure.exists_agreeSet (Z := Z) (fun p => by
      rcases lt_or_ge p.1 (b + 2) with h | h
      · exact (E.isSubmanifoldAt p).congr (mem_of_superset (ho.mem_nhds h) fun q hq => (hZ hq).symm)
      · exact (E₂.isSubmanifoldAt p).congr (mem_of_superset (ho'.mem_nhds
          (show b < p.1 by linarith)) fun q hq => (hZ' hq).symm)) (C := ![E, E₂])
    (A := ![Iic (b + 1) ×ˢ univ, Ici (b + 1) ×ˢ univ])
    (O := ![{p | p.1 < b + 2}, {p | b < p.1}])
    (fun
      | 0 => isClosed_Iic.prod isClosed_univ
      | 1 => isClosed_Ici.prod isClosed_univ)
    (fun
      | 0 => ho
      | 1 => ho')
    (fun
      | 0 => fun p hp => (hp.1 : p.1 ≤ b + 1).trans_lt (add_lt_add_right one_lt_two b)
      | 1 => fun p hp => (lt_add_one b).trans_le hp.1)
    (fun
      | 0 => fun p hp => hZ hp
      | 1 => fun p hp => hZ' hp)
    (fun
      | 0, 0, h => (h rfl).elim
      | 0, 1, _ => fun p hp => h3 hp.2 hp.1
      | 1, 0, _ => fun p hp => ConeStructure.agreeSet_comm.le (h3 hp.1 hp.2)
      | 1, 1, h => (h rfl).elim)
    (by
      rw [show ⋃ k, (![Iic (b + 1) ×ˢ univ, Ici (b + 1) ×ˢ univ] : Fin 2 → Set (ℝ × Y)) k = univ
        from eq_univ_of_forall fun p => (le_total p.1 (b + 1)).elim
          (fun h => mem_iUnion.2 ⟨0, h, trivial⟩) fun h => mem_iUnion.2 ⟨1, h, trivial⟩,
        interior_univ, compl_univ]
      exact isCompact_empty)
  refine ⟨E'', fun p hp => ⟨?_, fun D hD => ?_⟩, fun p hp => ⟨?_, fun D hD => ?_⟩⟩
  · rw [hE'']
    exact hZ (by linarith)
  · exact ConeStructure.mem_stillSet_trans hD (h4 0 ⟨hp, trivial⟩)
  · rw [hE'', hZ' (show b < p.1 + 2 by linarith)]
    show (p.1 + 2 - 2, p.2) ∈ E'.zeros ↔ _
    rw [add_sub_cancel_right]
  · refine ConeStructure.mem_stillSet_trans (h2 ?_)
      (h4 1 ⟨show b + 1 ≤ p.1 + 2 by linarith, trivial⟩)
    show (p.1 + 2 - 2, p.2) ∈ _
    rwa [add_sub_cancel_right]

end

namespace Ground.LinkSlice

variable [ConnectedSpace Y] {K K' K'' : G.LinkSlice FloerSlice}

section

variable {E E₁ E₂ : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}

/-- The first part of a surface. -/
private theorem exists_isIsomorphism_early
    {X : Bordism (fun _ : Unit => K.slice) fun _ : Unit => K'.slice} (hab : a < b)
    (h1 : G.IsTrack E₁ a b K.link K'.link) (hJ : E₁.IsJoined (a - 1) (b + 1))
    (hX : X.IsSurface G (Ioo (a - 1) (b + 1) ×ˢ univ : Set (ℝ × Y))
      (fun _ => K.neck E₁ (a - 1) one_half_pos) fun _ => K'.neck E₁ (b + 1) one_half_pos)
    (hG : univ ×ˢ closure G.region ⊆ G.link.stillSet E)
    (hE : ∀ p : ℝ × Y, p.1 ≤ b + 1 → (p ∈ E.zeros ↔ p ∈ E₁.zeros))
    (hK : Iic a ×ˢ univ ⊆ K.link.stillSet E) (hK' : Icc b (b + 2) ×ˢ univ ⊆ K'.link.stillSet E) :
    ∃ L : Bordism (fun _ : Unit => K.slice) fun _ : Unit => K'.slice, L.IsSurface G
      (Ioo (a - 1) (b + 1) ×ˢ univ : Set (ℝ × Y)) (fun _ => K.neck E (a - 1) one_half_pos)
        (fun _ => K'.neck E (b + 1) one_half_pos) ∧ ∃ i V, X.IsIsomorphism L i V := by
  obtain ⟨θ, hθ, hθ', h2, h3⟩ := exists_time_lt (show b + 3 / 2 < b + 2 by linarith)
  have hm : StrictMono θ := strictMono_of_deriv_pos hθ'
  have h4 {p : ℝ × Y} (hp : b < p.1) : (θ p.1, p.2) ∈ K'.link.stillSet E :=
    hK' ⟨⟨(h2 b (by linarith)).symm.le.trans (hm hp).le, (h3 _).le⟩, trivial⟩
  refine h1.exists_isIsomorphism dvd_rfl hJ hG hX hθ hθ' (by linarith) (fun r hr => ?_)
    (fun r hr => ?_) (fun p => ?_) (fun p hp => ?_) fun p => h4
  · rw [h2 r (by linarith [(abs_le.1 hr).2]), add_sub_cancel]
  · rw [h2 r (by linarith [(abs_le.1 hr).2]), add_sub_cancel]
  · rcases le_or_gt p.1 (b + 1) with hp | hp
    · rw [h2 _ (by linarith)]
      exact (hE p hp).symm
    · have hp : b < p.1 := by linarith
      rw [ConeStructure.mem_zeros_iff_of_mem_stillSet (h4 hp),
        ConeStructure.mem_zeros_iff_of_mem_stillSet (h1.late ⟨hp.le, trivial⟩)]
  · rw [h2 _ (by linarith)]
    exact hK ⟨hp.le, trivial⟩

/-- The second part of a surface. -/
private theorem exists_isIsomorphism_late
    {X : Bordism (fun _ : Unit => K'.slice) fun _ : Unit => K''.slice} (hbc : b < c)
    (h1 : G.IsTrack E₂ b c K'.link K''.link) (hJ : E₂.IsJoined (b - 1) (c + 1))
    (hX : X.IsSurface G (Ioo (b - 1) (c + 1) ×ˢ univ : Set (ℝ × Y))
      (fun _ => K'.neck E₂ (b - 1) one_half_pos) fun _ => K''.neck E₂ (c + 1) one_half_pos)
    (hG : univ ×ˢ closure G.region ⊆ G.link.stillSet E)
    (hE : ∀ p : ℝ × Y, b - 1 ≤ p.1 → ((p.1 + 2, p.2) ∈ E.zeros ↔ p ∈ E₂.zeros))
    (hK' : Icc b (b + 2) ×ˢ univ ⊆ K'.link.stillSet E)
    (hK'' : Ici (c + 2) ×ˢ univ ⊆ K''.link.stillSet E) :
    ∃ R : Bordism (fun _ : Unit => K'.slice) fun _ : Unit => K''.slice, R.IsSurface G
      (Ioo (b + 1) (c + 3) ×ˢ univ : Set (ℝ × Y)) (fun _ => K'.neck E (b + 1) one_half_pos)
        (fun _ => K''.neck E (c + 3) one_half_pos) ∧ ∃ i V, X.IsIsomorphism R i V := by
  obtain ⟨θ, hθ, hθ', h2, h3⟩ := exists_time_gt (show b - 2 < b - 3 / 2 by linarith) 2
  have hm : StrictMono θ := strictMono_of_deriv_pos hθ'
  have h4 {p : ℝ × Y} (hp : p.1 < b) : (θ p.1, p.2) ∈ K'.link.stillSet E :=
    hK' ⟨⟨by linarith [h3 p.1], (hm hp).le.trans_eq (h2 b (by linarith))⟩, trivial⟩
  refine h1.exists_isIsomorphism dvd_rfl hJ hG hX hθ hθ' (by linarith) (fun r hr => ?_)
    (fun r hr => ?_) (fun p => ?_) (fun p => h4) fun p hp => ?_
  · rw [h2 r (by linarith [(abs_le.1 hr).1])]
    ring
  · rw [h2 r (by linarith [(abs_le.1 hr).1])]
    ring
  · rcases le_or_gt (b - 1) p.1 with hp | hp
    · rw [h2 _ (by linarith)]
      exact (hE p hp).symm
    · have hp : p.1 < b := by linarith
      rw [ConeStructure.mem_zeros_iff_of_mem_stillSet (h4 hp),
        ConeStructure.mem_zeros_iff_of_mem_stillSet (h1.early ⟨hp.le, trivial⟩)]
  · rw [h2 _ (by linarith)]
    exact hK'' ⟨show c + 2 ≤ p.1 + 2 by linarith, trivial⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  [ConnectedSpace Y] in
/-- An open set which contains all points at the time `b` contains them near this time. -/
private theorem exists_forall_abs_sub_lt {U : Set (ℝ × Y)} (hU : IsOpen U) (hb : {b} ×ˢ univ ⊆ U) :
    ∃ δ > 0, ∀ p : ℝ × Y, |p.1 - b| < δ → p ∈ U := by
  have h1 : ∀ᶠ t in 𝓝 b, ∀ y ∈ (univ : Set Y), (t, y) ∈ U :=
    isCompact_univ.eventually_forall_of_forall_eventually fun y _ => hU.mem_nhds (hb ⟨rfl, trivial⟩)
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  exact ⟨δ, hδ, fun p hp => h2 hp p.2 trivial⟩

/-- The whole surface. -/
private theorem exists_isIsomorphism_whole {E₃ : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)}
    {X : Bordism (fun _ : Unit => K.slice) fun _ : Unit => K''.slice} (hab : a < b) (hbc : b < c)
    (h1 : G.IsTrack E₁ a b K.link K'.link) (h2 : G.IsTrack E₂ b c K'.link K''.link)
    (h3 : G.IsTrack E₃ a c K.link K''.link) (hJ : E₃.IsJoined (a - 1) (c + 1))
    (hX : X.IsSurface G (Ioo (a - 1) (c + 1) ×ˢ univ : Set (ℝ × Y))
      (fun _ => K.neck E₃ (a - 1) one_half_pos) fun _ => K''.neck E₃ (c + 1) one_half_pos)
    (h13 : ∀ p : ℝ × Y, p.1 ≤ b → (p ∈ E₃.zeros ↔ p ∈ E₁.zeros))
    (h23 : ∀ p : ℝ × Y, b ≤ p.1 → (p ∈ E₃.zeros ↔ p ∈ E₂.zeros))
    (hG : univ ×ˢ closure G.region ⊆ G.link.stillSet E)
    (hE₁ : ∀ p : ℝ × Y, p.1 ≤ b + 1 → (p ∈ E.zeros ↔ p ∈ E₁.zeros))
    (hE₂ : ∀ p : ℝ × Y, b - 1 ≤ p.1 → ((p.1 + 2, p.2) ∈ E.zeros ↔ p ∈ E₂.zeros))
    (hK : Iic a ×ˢ univ ⊆ K.link.stillSet E) (hK'' : Ici (c + 2) ×ˢ univ ⊆ K''.link.stillSet E) :
    ∃ W : Bordism (fun _ : Unit => K.slice) fun _ : Unit => K''.slice, W.IsSurface G
      (Ioo (a - 1) (c + 3) ×ˢ univ : Set (ℝ × Y)) (fun _ => K.neck E (a - 1) one_half_pos)
        (fun _ => K''.neck E (c + 3) one_half_pos) ∧ ∃ i V, X.IsIsomorphism W i V := by
  obtain ⟨δ₁, hδ₁, h4⟩ := exists_forall_abs_sub_lt (K'.link.isOpen_stillSet E₁)
    ((prod_mono (singleton_subset_iff.2 self_mem_Ici) subset_rfl).trans h1.late)
  obtain ⟨δ₂, hδ₂, h5⟩ := exists_forall_abs_sub_lt (K'.link.isOpen_stillSet E₂)
    ((prod_mono (singleton_subset_iff.2 self_mem_Iic) subset_rfl).trans h2.early)
  obtain ⟨δ, hδ, h6, h7, h8, h9⟩ : ∃ δ > 0, δ < δ₁ ∧ δ < δ₂ ∧ δ < b - a ∧ δ < c - b := by
    obtain ⟨δ, hδ, h⟩ := exists_between (lt_min (lt_min hδ₁ hδ₂)
      (lt_min (sub_pos.2 hab) (sub_pos.2 hbc)))
    simp only [lt_min_iff] at h
    exact ⟨δ, hδ, h.1.1, h.1.2, h.2.1, h.2.2⟩
  have h4 {p : ℝ × Y} (hp : b - δ ≤ p.1) : p ∈ E₁.zeros ↔ p.2 ∈ K'.link.zeros := by
    refine ConeStructure.mem_zeros_iff_of_mem_stillSet ?_
    rcases le_total b p.1 with h | h
    · exact h1.late ⟨h, trivial⟩
    · exact h4 p (abs_lt.2 ⟨by linarith, by linarith⟩)
  have h5 {p : ℝ × Y} (hp : p.1 ≤ b + δ) : p ∈ E₂.zeros ↔ p.2 ∈ K'.link.zeros := by
    refine ConeStructure.mem_zeros_iff_of_mem_stillSet ?_
    rcases le_total p.1 b with h | h
    · exact h2.early ⟨h, trivial⟩
    · exact h5 p (abs_lt.2 ⟨by linarith, by linarith⟩)
  obtain ⟨θ, hθ, hθ', h10, h11⟩ := RibbonGraphB.exists_smooth_increasing_glue contDiff_id
    (g := fun t => t + 2) (by fun_prop) (fun t => by rw [deriv_id]; exact one_pos)
    (fun t => by rw [deriv_add_const, deriv_id'']; exact one_pos)
    (show b - δ < b + δ by linarith) (show b - δ < b + δ + 2 by linarith)
  have hm : StrictMono θ := strictMono_of_deriv_pos hθ'
  refine h3.exists_isIsomorphism dvd_rfl hJ hG hX hθ hθ' (by linarith) (fun r hr => ?_)
    (fun r hr => ?_) (fun p => ?_) (fun p hp => ?_) fun p hp => ?_
  · rw [h10 r (by linarith [(abs_le.1 hr).2]), add_sub_cancel]
    rfl
  · rw [h11 r (by linarith [(abs_le.1 hr).1])]
    ring
  · rcases le_total p.1 (b - δ) with hp | hp
    · rw [h10 _ hp, h13 p (by linarith)]
      exact (hE₁ p (by linarith)).symm
    rcases le_total (b + δ) p.1 with hp' | hp'
    · rw [h11 _ hp', h23 p (by linarith)]
      exact (hE₂ p (by linarith)).symm
    have h12 : p ∈ E₃.zeros ↔ p.2 ∈ K'.link.zeros := (le_total p.1 b).elim
      (fun h => (h13 p h).trans (h4 hp)) fun h => (h23 p h).trans (h5 hp')
    have h14 : b - δ ≤ θ p.1 := (h10 _ le_rfl).symm.le.trans (hm.monotone hp)
    have h15 : θ p.1 ≤ b + δ + 2 := (hm.monotone hp').trans_eq (h11 _ le_rfl)
    rw [h12]
    rcases le_total (θ p.1) (b + 1) with h | h
    · exact ((hE₁ (θ p.1, p.2) h).trans (h4 h14)).symm
    · have h16 := hE₂ (θ p.1 - 2, p.2) (show b - 1 ≤ θ p.1 - 2 by linarith)
      rw [sub_add_cancel] at h16
      exact (h16.trans (h5 (show θ p.1 - 2 ≤ b + δ by linarith))).symm
  · rw [h10 _ (by linarith)]
    exact hK ⟨hp.le, trivial⟩
  · rw [h11 _ (by linarith)]
    exact hK'' ⟨show c + 2 ≤ p.1 + 2 by linarith, trivial⟩

end

/-- **Composites.** -/
theorem IsMap.exists_apply_eq {D : Set (ℝ × Y)} {m : K.slice.homology →+ K'.slice.homology}
    {m' : K'.slice.homology →+ K''.slice.homology}
    {m'' : K.slice.homology →+ K''.slice.homology} (h : K.IsMap K' D a b m)
    (h' : K'.IsMap K'' D b c m') (h'' : K.IsMap K'' D a c m'') :
    ∃ s : ℤˣ, ∀ x, m' (m x) = s • m'' x := by
  obtain ⟨X₁, ⟨hab, E₁, hE₁, hJ₁, hD₁, hX₁⟩, hm⟩ := h
  obtain ⟨X₂, ⟨hbc, E₂, hE₂, hJ₂, hD₂, hX₂⟩, hm'⟩ := h'
  obtain ⟨X₃, ⟨hac, E₃, hE₃, hJ₃, hD₃, hX₃⟩, hm''⟩ := h''
  obtain ⟨E, h1, h2⟩ := exists_append hE₁ hE₂
  have h3 {p : ℝ × Y} (hp : b + 1 ≤ p.1) (C : ConeStructure (𝓡 3) Y)
      (h : (p.1 - 2, p.2) ∈ C.stillSet E₂) : p ∈ C.stillSet E := by
    have h4 := (h2 (p.1 - 2, p.2) (show b - 1 ≤ p.1 - 2 by linarith)).2 C h
    rwa [sub_add_cancel] at h4
  have hG : univ ×ˢ closure G.region ⊆ G.link.stillSet E := fun p hp => (le_total p.1 (b + 1)).elim
    (fun h => (h1 p h).2 _ (hE₁.region hp)) fun h => h3 h _ (hE₂.region ⟨trivial, hp.2⟩)
  have hK : Iic a ×ˢ univ ⊆ K.link.stillSet E := fun p hp =>
    (h1 p (by linarith [show p.1 ≤ a from hp.1])).2 _ (hE₁.early hp)
  have hK' : Icc b (b + 2) ×ˢ univ ⊆ K'.link.stillSet E := fun p hp => (le_total p.1 (b + 1)).elim
    (fun h => (h1 p h).2 _ (hE₁.late ⟨hp.1.1, trivial⟩))
    fun h => h3 h _ (hE₂.early ⟨show p.1 - 2 ≤ b by linarith [hp.1.2], trivial⟩)
  have hK'' : Ici (c + 2) ×ˢ univ ⊆ K''.link.stillSet E := fun p hp => by
    have h4 : c + 2 ≤ p.1 := hp.1
    exact h3 (by linarith) _ (hE₂.late ⟨show c ≤ p.1 - 2 by linarith, trivial⟩)
  have h13 (p : ℝ × Y) (hp : p.1 ≤ b) : p ∈ E₃.zeros ↔ p ∈ E₁.zeros := by
    rcases le_total p.1 a with h | h
    · rw [ConeStructure.mem_zeros_iff_of_mem_stillSet (hE₃.early ⟨h, trivial⟩),
        ConeStructure.mem_zeros_iff_of_mem_stillSet (hE₁.early ⟨h, trivial⟩)]
    · rw [hD₃ p ⟨h, hp.trans hbc.le⟩, hD₁ p ⟨h, hp⟩]
  have h23 (p : ℝ × Y) (hp : b ≤ p.1) : p ∈ E₃.zeros ↔ p ∈ E₂.zeros := by
    rcases le_total c p.1 with h | h
    · rw [ConeStructure.mem_zeros_iff_of_mem_stillSet (hE₃.late ⟨h, trivial⟩),
        ConeStructure.mem_zeros_iff_of_mem_stillSet (hE₂.late ⟨h, trivial⟩)]
    · rw [hD₃ p ⟨hab.le.trans hp, h⟩, hD₂ p ⟨hp, h⟩]
  obtain ⟨L, hL, _, _, hXL⟩ := exists_isIsomorphism_early hab hE₁ hJ₁ hX₁ hG
    (fun p hp => (h1 p hp).1) hK hK'
  obtain ⟨R, hR, _, _, hXR⟩ := exists_isIsomorphism_late hbc hE₂ hJ₂ hX₂ hG
    (fun p hp => (h2 p hp).1) hK' hK''
  obtain ⟨W, hW, _, _, hXW⟩ := exists_isIsomorphism_whole hab hbc hE₁ hE₂ hE₃ hJ₃ hX₃ h13 h23 hG
    (fun p hp => (h1 p hp).1) (fun p hp => (h2 p hp).1) hK hK''
  have h4 {N N' : G.LinkSlice FloerSlice} {s s' : ℝ} (h : s + 1 < s') :
      Disjoint (closure (N.neck E s one_half_pos).target)
        (closure (N'.neck E s' one_half_pos).target) := disjoint_left.2 fun p hp hp' => by
    linarith [(N.closure_target_neck E s one_half_pos hp).1.2,
      (N'.closure_target_neck E s' one_half_pos hp').1.1]
  have h6 : (Ioo (a - 1) (c + 3) ×ˢ univ : Set (ℝ × Y)) \
      (Ioo (a - 1) (b + 1) ×ˢ univ ∪ Ioo (b + 1) (c + 3) ×ˢ univ) =
        range fun y => K'.neck E (b + 1) one_half_pos (0, y) := by
    ext p
    constructor
    · rintro ⟨hp, hp'⟩
      have h7 : p.1 = b + 1 := le_antisymm
        (le_of_not_gt fun h => hp' (.inr ⟨⟨h, hp.1.2⟩, trivial⟩))
        (le_of_not_gt fun h => hp' (.inl ⟨⟨hp.1.1, h⟩, trivial⟩))
      refine ⟨K'.point.symm p.2, Prod.ext ?_ (K'.point.apply_symm_apply p.2)⟩
      show b + 1 + 1 / 2 * 0 = p.1
      rw [mul_zero, add_zero, h7]
    · rintro ⟨y, rfl⟩
      have h7 : b + 1 + 1 / 2 * (0 : ℝ) = b + 1 := by rw [mul_zero, add_zero]
      refine ⟨⟨⟨h7.ge.trans_lt' (by linarith), h7.le.trans_lt (by linarith)⟩, trivial⟩, ?_⟩
      rintro (h | h)
      · exact (h.1.2.trans_eq h7.symm).false
      · exact (h.1.1.trans_eq h7).false
  have h5 := hW.isMap_comp hL hR ((nonempty_Ioo.2 (by linarith)).prod univ_nonempty)
    ((nonempty_Ioo.2 (by linarith)).prod univ_nonempty)
    (prod_mono (Ioo_subset_Ioo le_rfl (by linarith)) subset_rfl)
    (prod_mono (Ioo_subset_Ioo (by linarith) le_rfl) subset_rfl)
    (disjoint_left.2 fun p hp hp' => lt_asymm hp.1.2 hp'.1.1) h6 hG
    (isNeck one_half_pos fun p hp => hK ⟨show p.1 ≤ a by linarith [hp.1.2], trivial⟩)
    (isNeck one_half_pos fun p hp => hK'' ⟨show c + 2 ≤ p.1 by linarith [hp.1.1], trivial⟩)
    (isNeck one_half_pos fun p hp => hK' ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, trivial⟩)
    (h4 (by linarith)) (h4 (by linarith)) (h4 (by linarith)) (hXL.isMap_iff.1 hm)
    (hXR.isMap_iff.1 hm')
  exact (hXW.exists_eq_smul hm'' h5).imp fun s hs x => DFunLike.congr_fun hs x

end Ground.LinkSlice

end FurtherProofs.Orbifold
